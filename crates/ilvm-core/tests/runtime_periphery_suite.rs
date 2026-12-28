use std::path::PathBuf;
use std::process::Command;

use ilvm_core::compile_source;
use ilvm_core::emit::rust::{RustAdapter, emit_rust, emit_rust_adapter};
use ilvm_core::emit::typescript::emit_typescript;

fn example_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

#[test]
fn test_rust_opaque_types_real_rustc_execution_and_zero_opaque_non_regression() {
    // 1. Non-opaque spec MUST NOT emit `OpaqueTypes` or `UnitOpaques` (zero-drift guarantee)
    let no_op_src = std::fs::read_to_string(example_path("codex_agent_harness.ilvm"))
        .expect("read codex_agent_harness.ilvm");
    let no_op_ir = compile_source(&no_op_src).expect("compile codex_agent_harness");
    let no_op_rs = emit_rust(&no_op_ir);
    assert!(!no_op_rs.contains("pub trait OpaqueTypes"));
    assert!(!no_op_rs.contains("pub struct UnitOpaques"));

    // 2. Opaque spec (`frontend_checkout_flow.ilvm`) compiles and executes under real `rustc`
    //    with BOTH default `UnitOpaques` (zero turbofish) AND custom non-Copy, non-Default Rust structs!
    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read frontend_checkout_flow.ilvm");
    let checkout_ir = compile_source(&checkout_src).expect("compile checkout");
    let checkout_rs = emit_rust(&checkout_ir);
    assert!(checkout_rs.contains("pub struct CartPayload;"));
    assert!(checkout_rs.contains("pub struct ReceiptData;"));
    assert!(checkout_rs.contains("pub trait OpaqueTypes"));
    assert!(checkout_rs.contains("pub struct UnitOpaques;"));

    let tmp_dir = std::env::temp_dir().join(format!(
        "ilvm_rust_opaque_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    std::fs::write(tmp_dir.join("checkout_v1.rs"), &checkout_rs).expect("write checkout_v1.rs");

    let main_rs = r#"
mod checkout_v1;
use checkout_v1::*;

// Non-Copy, non-Default, non-PartialEq real domain payloads!
#[derive(Debug, Clone)]
struct RealCart {
    sku: String,
    cents: u64,
}

#[derive(Debug, Clone)]
struct RealReceipt {
    charge_id: String,
    paid_cents: u64,
}

#[derive(Debug, Clone)]
struct HostOpaques;

impl OpaqueTypes for HostOpaques {
    type CartPayload = RealCart;
    type ReceiptData = RealReceipt;
}

struct RealCheckoutPort {
    saw_sku: Option<String>,
}

impl CheckoutFlowPort<HostOpaques> for RealCheckoutPort {
    fn execute(
        &mut self,
        effect: Effect<HostOpaques>,
        _state: &mut CheckoutFlow<HostOpaques>,
    ) -> EffectOutcome<HostOpaques> {
        match effect {
            Effect::ValidateCart { payload, token } => {
                assert_eq!(token.expose_for_authorized_effect(), "tok-redacted");
                self.saw_sku = Some(payload.sku.clone());
                EffectOutcome::ValidateCartOk(true)
            }
            Effect::ChargeCard { payload, .. } => EffectOutcome::ChargeCardOk(RealReceipt {
                charge_id: format!("ch_{}", payload.sku),
                paid_cents: payload.cents,
            }),
            Effect::PollChargeStatus { .. } => EffectOutcome::Rejected,
        }
    }
}

fn main() {
    // (a) Default UnitOpaques works with zero turbofish (backwards-compatible)
    let mut unit_m = Machine::new();
    let mut unit_port = InMemoryPort::new();
    let fin_unit = drive_with_port(
        &mut unit_m,
        Input::StartSubmitCheckout { submitted_cart: CartPayload },
        &mut unit_port,
        16,
    )
    .expect("unit drive ok");
    assert_eq!(fin_unit, Some(Ok(())));
    assert_eq!(unit_m.state.phase, CheckoutPhase::Succeeded);

    // (b) Strongly-typed non-Default, non-Copy host payloads flow end-to-end!
    let mut host_m = Machine::<HostOpaques>::with_opaques();
    let mut port = RealCheckoutPort { saw_sku: None };
    let cart = RealCart {
        sku: String::from("ergodox-ez"),
        cents: 32500,
    };
    let fin = drive_with_port(
        &mut host_m,
        Input::StartSubmitCheckout { submitted_cart: cart },
        &mut port,
        16,
    )
    .expect("host drive ok");
    assert_eq!(fin, Some(Ok(())));
    assert_eq!(host_m.state.phase, CheckoutPhase::Succeeded);
    assert_eq!(port.saw_sku.as_deref(), Some("ergodox-ez"));
    let receipt = host_m.state.receipt.as_ref().expect("receipt stored");
    assert_eq!(receipt.charge_id, "ch_ergodox-ez");
    assert_eq!(receipt.paid_cents, 32500);
    assert!(host_m.check_invariants().is_ok());

    println!("ILVM_RUST_OPAQUE_RUNTIME_OK");
}
"#;
    let main_path = tmp_dir.join("main.rs");
    let bin_path = tmp_dir.join(format!("test_bin{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&main_path, main_rs).expect("write main.rs");

    let compile = Command::new("rustc")
        .args([
            "--edition=2024",
            main_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run rustc");
    assert!(
        compile.status.success(),
        "rustc failed for Rust OpaqueTypes!\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run test_bin");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && stdout.contains("ILVM_RUST_OPAQUE_RUNTIME_OK"),
        "Rust OpaqueTypes execution failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn test_rust_tokio_adapter_codegen_and_real_rustc_execution_for_opaque_quorum_interrupts() {
    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read checkout");
    let checkout_ir = compile_source(&checkout_src).expect("compile checkout");
    let checkout_rs = emit_rust(&checkout_ir);
    let checkout_tokio_1 = emit_rust_adapter(&checkout_ir, RustAdapter::Tokio, None);
    let checkout_tokio_2 = emit_rust_adapter(&checkout_ir, RustAdapter::Tokio, None);
    assert_eq!(
        checkout_tokio_1, checkout_tokio_2,
        "Tokio adapter emission must be deterministic"
    );
    assert!(checkout_tokio_1.contains("use super::frontend_checkout_flow_v1::*;"));
    assert!(checkout_tokio_1.contains("pub trait CheckoutFlowAsyncPort"));
    assert!(checkout_tokio_1.contains("pub async fn drive_tokio_interruptible"));

    // Custom cross-ring `--core-import` path (e.g. Ring 3 importing Ring 1 core crate)
    let custom_import = emit_rust_adapter(
        &checkout_ir,
        RustAdapter::Tokio,
        Some("openma_core::generated::frontend_checkout_flow_v1"),
    );
    assert!(custom_import.contains("use openma_core::generated::frontend_checkout_flow_v1::*;"));

    let codex_src = std::fs::read_to_string(example_path("codex_agent_harness.ilvm"))
        .expect("read codex");
    let codex_ir = compile_source(&codex_src).expect("compile codex");
    let codex_rs = emit_rust(&codex_ir);
    let codex_tokio = emit_rust_adapter(&codex_ir, RustAdapter::Tokio, None);
    assert!(codex_tokio.contains("poll_next_branch"));
    assert!(codex_tokio.contains("pub enum InterruptSignal"));

    // Compile & execute BOTH generated `*_v1_tokio.rs` modules under real `rustc --edition 2024`
    // with a zero-dependency inline async executor + `tokio` shim verifying types, lifetimes,
    // `Send` bounds, concurrent quorum polling, Persist-Before-Effect hook abort, and interrupts!
    let tmp_dir = std::env::temp_dir().join(format!(
        "ilvm_rust_tokio_adapter_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    std::fs::write(tmp_dir.join("frontend_checkout_flow_v1.rs"), &checkout_rs).unwrap();
    std::fs::write(tmp_dir.join("frontend_checkout_flow_v1_tokio.rs"), &checkout_tokio_1).unwrap();
    std::fs::write(tmp_dir.join("codex_agent_harness_v1.rs"), &codex_rs).unwrap();
    std::fs::write(tmp_dir.join("codex_agent_harness_v1_tokio.rs"), &codex_tokio).unwrap();

    // Compile minimal external `tokio` rlib shim so generated `tokio::...` paths resolve identically to real Tokio
    let tokio_shim_rs = r#"
pub mod sync {
    pub mod mpsc {
        use std::collections::VecDeque;
        use std::sync::{Arc, Mutex};

        pub struct Sender<T>(Arc<Mutex<VecDeque<T>>>);
        pub struct Receiver<T>(Arc<Mutex<VecDeque<T>>>);

        pub fn channel<T>(_cap: usize) -> (Sender<T>, Receiver<T>) {
            let q = Arc::new(Mutex::new(VecDeque::new()));
            (Sender(q.clone()), Receiver(q))
        }

        impl<T> Sender<T> {
            pub fn try_send(&self, v: T) -> Result<(), T> {
                self.0.lock().unwrap().push_back(v);
                Ok(())
            }
        }

        impl<T> Receiver<T> {
            pub async fn recv(&mut self) -> Option<T> {
                core::future::poll_fn(|_cx| {
                    if let Some(v) = self.0.lock().unwrap().pop_front() {
                        core::task::Poll::Ready(Some(v))
                    } else {
                        core::task::Poll::Pending
                    }
                })
                .await
            }
        }
    }
}

#[macro_export]
macro_rules! select {
    (
        biased;
        Some($sig:ident) = $rx:expr, if $cond:expr => $b1:expr,
        $out:ident = $fut:expr => $b2:expr,
    ) => {{
        let mut f_rx = core::pin::pin!($rx);
        let mut f_main = core::pin::pin!($fut);
        core::future::poll_fn(|cx| {
            if $cond {
                if let core::task::Poll::Ready(Some($sig)) = f_rx.as_mut().poll(cx) {
                    return core::task::Poll::Ready($b1);
                }
            }
            if let core::task::Poll::Ready($out) = f_main.as_mut().poll(cx) {
                return core::task::Poll::Ready($b2);
            }
            core::task::Poll::Pending
        })
        .await
    }};
}
"#;
    let tokio_src_path = tmp_dir.join("tokio_shim.rs");
    let tokio_rlib_path = tmp_dir.join("libtokio.rlib");
    std::fs::write(&tokio_src_path, tokio_shim_rs).unwrap();
    let compile_tokio = Command::new("rustc")
        .args([
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=tokio",
            tokio_src_path.to_str().unwrap(),
            "-o",
            tokio_rlib_path.to_str().unwrap(),
        ])
        .output()
        .expect("compile tokio shim");
    assert!(
        compile_tokio.status.success(),
        "failed compiling tokio shim:\n{}",
        String::from_utf8_lossy(&compile_tokio.stderr)
    );

    let harness_rs = r#"
#![forbid(unsafe_code)]

mod frontend_checkout_flow_v1;
mod frontend_checkout_flow_v1_tokio;
mod codex_agent_harness_v1;
mod codex_agent_harness_v1_tokio;

use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Wake, Waker};
use std::sync::Arc;

struct NoopWake;
impl Wake for NoopWake {
    fn wake(self: Arc<Self>) {}
}

fn block_on_send<F: core::future::Future + Send>(fut: F) -> F::Output {
    let waker = Waker::from(Arc::new(NoopWake));
    let mut cx = Context::from_waker(&waker);
    let mut pinned = core::pin::pin!(fut);
    for _ in 0..1024 {
        if let Poll::Ready(v) = pinned.as_mut().poll(&mut cx) {
            return v;
        }
    }
    panic!("future did not settle within 1024 polls");
}

#[derive(Debug, Clone)]
struct MyCart(String);
#[derive(Debug, Clone)]
struct MyReceipt(String);
#[derive(Debug, Clone)]
struct MyOp;
impl frontend_checkout_flow_v1::OpaqueTypes for MyOp {
    type CartPayload = MyCart;
    type ReceiptData = MyReceipt;
}

struct AsyncCheckoutPort {
    calls: AtomicUsize,
}
impl frontend_checkout_flow_v1_tokio::CheckoutFlowAsyncPort<MyOp> for AsyncCheckoutPort {
    async fn execute<'a>(
        &'a self,
        effect: frontend_checkout_flow_v1::Effect<MyOp>,
        _state: &'a frontend_checkout_flow_v1::CheckoutFlow<MyOp>,
    ) -> frontend_checkout_flow_v1::EffectOutcome<MyOp> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        match effect {
            frontend_checkout_flow_v1::Effect::ValidateCart { .. } => {
                frontend_checkout_flow_v1::EffectOutcome::ValidateCartOk(true)
            }
            frontend_checkout_flow_v1::Effect::ChargeCard { payload, .. } => {
                frontend_checkout_flow_v1::EffectOutcome::ChargeCardOk(MyReceipt(format!(
                    "paid:{}",
                    payload.0
                )))
            }
            frontend_checkout_flow_v1::Effect::PollChargeStatus { .. } => {
                frontend_checkout_flow_v1::EffectOutcome::Rejected
            }
        }
    }
}

struct AsyncCodexPort {
    invoked: AtomicUsize,
}
impl codex_agent_harness_v1_tokio::AgentTurnAsyncPort for AsyncCodexPort {
    async fn execute<'a>(
        &'a self,
        effect: codex_agent_harness_v1::Effect,
        _state: &'a codex_agent_harness_v1::AgentTurn,
    ) -> codex_agent_harness_v1::EffectOutcome {
        self.invoked.fetch_add(1, Ordering::SeqCst);
        match effect {
            codex_agent_harness_v1::Effect::AuthSession { .. } => {
                codex_agent_harness_v1::EffectOutcome::AuthSessionOk
            }
            codex_agent_harness_v1::Effect::InvokeTool { .. } => {
                codex_agent_harness_v1::EffectOutcome::InvokeToolOk
            }
        }
    }
}

fn main() {
    // 1. Opaque async drive + transition hooks (Persist-Before-Effect!)
    let mut m = frontend_checkout_flow_v1::Machine::<MyOp>::with_opaques();
    let port = AsyncCheckoutPort { calls: AtomicUsize::new(0) };
    let transitions = AtomicUsize::new(0);
    let out = block_on_send(frontend_checkout_flow_v1_tokio::drive_tokio_with_hooks(
        &mut m,
        frontend_checkout_flow_v1::Input::StartSubmitCheckout {
            submitted_cart: MyCart(String::from("item_42")),
        },
        &port,
        |_machine, _effs| {
            transitions.fetch_add(1, Ordering::SeqCst);
            async { Ok(()) }
        },
        16,
        frontend_checkout_flow_v1::OnViolation::FailFast,
    ))
    .expect("drive_tokio_with_hooks ok");
    assert_eq!(out.finished, Some(Ok(())));
    assert_eq!(out.steps, 2);
    assert_eq!(transitions.load(Ordering::SeqCst), 3);
    assert_eq!(m.state.receipt.as_ref().unwrap().0, "paid:item_42");

    // 2. Persist-Before-Effect abort: if `on_transition` returns Err("fence_lost"),
    //    NO external effect is executed!
    let mut m_abort = frontend_checkout_flow_v1::Machine::<MyOp>::with_opaques();
    let port_abort = AsyncCheckoutPort { calls: AtomicUsize::new(0) };
    let abort_res = block_on_send(frontend_checkout_flow_v1_tokio::drive_tokio_with_hooks(
        &mut m_abort,
        frontend_checkout_flow_v1::Input::StartSubmitCheckout {
            submitted_cart: MyCart(String::from("blocked")),
        },
        &port_abort,
        |_machine, _effs| async { Err("fence_lost") },
        16,
        frontend_checkout_flow_v1::OnViolation::FailFast,
    ));
    assert_eq!(abort_res, Err("fence_lost"));
    assert_eq!(port_abort.calls.load(Ordering::SeqCst), 0, "effect MUST NOT run when persist hook fails");

    // 3. Interruptible drive: pre-queued `UserCancel` fires immediately at `@validate_cart`!
    let mut m_intr = frontend_checkout_flow_v1::Machine::<MyOp>::with_opaques();
    let port_intr = AsyncCheckoutPort { calls: AtomicUsize::new(0) };
    let (tx, mut rx) = tokio::sync::mpsc::channel(4);
    tx.try_send(frontend_checkout_flow_v1_tokio::InterruptSignal::UserCancel).unwrap();
    let intr_res = block_on_send(frontend_checkout_flow_v1_tokio::drive_tokio_interruptible(
        &mut m_intr,
        frontend_checkout_flow_v1::Input::StartSubmitCheckout {
            submitted_cart: MyCart(String::from("cancel_me")),
        },
        &port_intr,
        &mut rx,
        |_m, _e| async { Ok(()) },
        16,
        frontend_checkout_flow_v1::OnViolation::FailFast,
    ))
    .expect("interrupt handled cleanly");
    assert_eq!(intr_res.finished, Some(Err("cancelled_before_charge")));
    assert_eq!(m_intr.state.phase, frontend_checkout_flow_v1::CheckoutPhase::Cancelled);
    assert_eq!(port_intr.calls.load(Ordering::SeqCst), 0);

    // 4. Quorum(2 of 2) concurrent drive + interrupt on `codex_agent_harness`
    let mut cm = codex_agent_harness_v1::Machine::new();
    let cport = AsyncCodexPort { invoked: AtomicUsize::new(0) };
    let cout = block_on_send(codex_agent_harness_v1_tokio::drive_tokio(
        &mut cm,
        codex_agent_harness_v1::Input::StartRunTurn {
            req_mode: codex_agent_harness_v1::ApprovalMode::WorkspaceWrite,
        },
        &cport,
        16,
        codex_agent_harness_v1::OnViolation::FailFast,
    ))
    .expect("codex quorum drive ok");
    assert_eq!(cout.finished, Some(Ok(())));
    assert_eq!(cm.state.phase, codex_agent_harness_v1::TurnPhase::Completed);
    assert_eq!(cport.invoked.load(Ordering::SeqCst), 3);

    println!("ILVM_RUST_TOKIO_ADAPTER_OK");
}
"#;
    let harness_path = tmp_dir.join("harness.rs");
    let bin_path = tmp_dir.join(format!("tokio_test_bin{}", std::env::consts::EXE_SUFFIX));
    std::fs::write(&harness_path, harness_rs).unwrap();

    let compile = Command::new("rustc")
        .args([
            "--edition=2024",
            "--extern",
            &format!("tokio={}", tokio_rlib_path.to_str().unwrap()),
            harness_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("run rustc on tokio adapter");
    assert!(
        compile.status.success(),
        "rustc failed for RustAdapter::Tokio!\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run tokio_test_bin");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success() && stdout.contains("ILVM_RUST_TOKIO_ADAPTER_OK"),
        "RustAdapter::Tokio execution failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn test_ts_stateless_drive_async_and_stripped_esm_execution() {
    if Command::new("node").arg("--version").output().is_err() {
        return;
    }

    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read checkout");
    let checkout_ir = compile_source(&checkout_src).expect("compile checkout");
    let checkout_ts = emit_typescript(&checkout_ir);

    let codex_src = std::fs::read_to_string(example_path("codex_agent_harness.ilvm"))
        .expect("read codex");
    let codex_ir = compile_source(&codex_src).expect("compile codex");
    let codex_ts = emit_typescript(&codex_ir);

    let tmp_dir = std::env::temp_dir().join(format!(
        "ilvm_ts_drive_async_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    std::fs::write(tmp_dir.join("checkout_v1.ts"), &checkout_ts).unwrap();
    std::fs::write(tmp_dir.join("codex_v1.ts"), &codex_ts).unwrap();

    let driver_mjs = r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const dir = path.dirname(fileURLToPath(import.meta.url));

// Convert generated TS -> zero-dependency ESM (.mjs) via built-in Node type stripping!
for (const base of ["checkout_v1", "codex_v1"]) {
  const tsSrc = fs.readFileSync(path.join(dir, `${base}.ts`), "utf8");
  const mjsSrc = stripTypeScriptTypes(tsSrc, { mode: "strip" });
  fs.writeFileSync(path.join(dir, `${base}.mjs`), mjsSrc, "utf8");
}

const checkout = await import(pathToFileURL(path.join(dir, "checkout_v1.mjs")).href);
const codex = await import(pathToFileURL(path.join(dir, "codex_v1.mjs")).href);

// 1. Stateless driveAsync with opaque payloads + async Persist-Before-Effect onTransition hook
const transitions = [];
const res = await checkout.driveAsync(
  checkout.initialMachine(),
  { kind: "StartSubmitCheckout", submitted_cart: { sku: "k1", cents: 500 } },
  {
    async execute(eff) {
      if (eff.kind === "ValidateCart") return { kind: "ValidateCartOk", value: true };
      if (eff.kind === "ChargeCard") {
        return { kind: "ChargeCardOk", value: { chargeId: `ch_${eff.payload.sku}`, paidCents: eff.payload.cents } };
      }
      return { kind: "Ambiguous" };
    },
  },
  {
    onTransition: async (input, next) => {
      transitions.push(`${input.kind}->${next.state.phase}`);
    },
  },
);
assert.equal(res.finished?.ok, true);
assert.equal(res.steps, 2);
assert.equal(res.machine.state.phase, "Succeeded");
assert.equal(res.machine.state.receipt.chargeId, "ch_k1");
assert.equal(transitions.length, 3);

// 2. Concurrent quorum(2 of 2) via driveAsync + thrown port error -> Fail-Closed Ambiguous!
const qRes = await codex.driveAsync(
  codex.initialMachine(),
  { kind: "StartRunTurn", req_mode: "WorkspaceWrite" },
  {
    async execute(eff) {
      if (eff.kind === "AuthSession") return { kind: "AuthSessionOk" };
      if (eff.kind === "InvokeTool") {
        // Stagger branches so branch 1 resolves before branch 0 (out-of-order concurrency)
        await new Promise((r) => setTimeout(r, eff.tool === "ReadFile" ? 15 : 2));
        return { kind: "InvokeToolOk" };
      }
      return { kind: "Ambiguous" };
    },
  },
);
assert.equal(qRes.finished?.ok, true);
assert.equal(qRes.machine.state.phase, "Completed");

// 3. Thrown exception inside async port MUST fail-closed into `Ambiguous` -> `NeedsReconcile`!
const ambRes = await codex.driveAsync(
  codex.initialMachine(),
  { kind: "StartRunTurn", req_mode: "WorkspaceWrite" },
  {
    async execute(eff) {
      if (eff.kind === "AuthSession") throw new Error("network timeout");
      return { kind: "Ambiguous" };
    },
  },
);
assert.equal(ambRes.finished?.ok, false);
assert.equal(ambRes.machine.state.phase, "NeedsReconcile");

console.log("ILVM_TS_DRIVE_ASYNC_MJS_OK");
"#;
    let driver_path = tmp_dir.join("driver.mjs");
    std::fs::write(&driver_path, driver_mjs).unwrap();

    let out = Command::new("node")
        .arg(&driver_path)
        .output()
        .expect("run node driver.mjs");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("ILVM_TS_DRIVE_ASYNC_MJS_OK"),
        "TS driveAsync stripped ESM execution failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}
