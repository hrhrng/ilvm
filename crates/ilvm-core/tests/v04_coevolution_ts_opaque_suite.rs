use std::path::PathBuf;
use std::process::Command;

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::go::emit_go;
use ilvm_core::emit::java::emit_java;
use ilvm_core::emit::lean::emit_lean;
use ilvm_core::emit::quint::emit_quint;
use ilvm_core::emit::rust::emit_rust;
use ilvm_core::emit::tla::emit_tla;
use ilvm_core::emit::typescript::{TsAdapter, emit_ts_adapter, emit_typescript};
use ilvm_core::{check_source, compile_source, mutate_source};

fn example_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}

#[test]
fn test_opaque_wolper_data_independence_validation_and_zero_bfs_explosion() {
    // 1. Both `type T = opaque` and `opaque type T` parse, validate, and BFS-verify cleanly.
    let ok_src = r#"
        module opaque_syntax_ok version 1
        type PayloadA = opaque
        opaque type PayloadB
        type Phase = enum { Idle, Loaded }
        state Box {
            phase: Phase = Idle,
            a: option<PayloadA> = None,
            b: PayloadB = opaque(PayloadB),
        }
        effects {
            readonly fetch_a(x: PayloadB) -> PayloadA;
        }
        invariant INV_LOADED_HAS_A "Loaded implies a != None" {
            phase == Loaded => a != None
        }
        flow load() requires phase == Idle {
            @fetch
            let got = perform fetch_a(b) on {
                Rejected | Ambiguous => { return Err("failed"); }
            };
            a = Some(got);
            phase = Loaded;
            return Ok();
        }
    "#;
    let (_ir, report) = check_source(ok_src, &CheckConfig::default()).expect("check ok_src");
    assert!(report.is_ok(), "expected BFS pass: {report:#?}");

    // 2. Wolper Data Independence: forbid comparing opaque values directly (`E_OPAQUE_COMPARE`).
    let bad_cmp = r#"
        module bad_cmp version 1
        type Payload = opaque
        state S { x: Payload = opaque(Payload), y: Payload = opaque(Payload) }
        effects {}
        invariant INV_BAD "cannot compare opaque" { x == y }
    "#;
    let errs = compile_source(bad_cmp).expect_err("comparing two opaque values must be rejected");
    assert!(
        errs.iter().any(|e| e.code == "E_OPAQUE_COMPARE"),
        "expected E_OPAQUE_COMPARE, got: {errs:?}"
    );

    // 3. Wolper Data Independence: forbid opaque inside set<T>, map<K, V>, or idempotent(key) (`E_OPAQUE_KEY`).
    let bad_set = r#"
        module bad_set version 1
        type Payload = opaque
        state S { items: set<Payload> = {} }
        effects {}
    "#;
    let errs = compile_source(bad_set).expect_err("set<Opaque> must be rejected");
    assert!(
        errs.iter().any(|e| e.code == "E_OPAQUE_KEY"),
        "expected E_OPAQUE_KEY for set<Opaque>, got: {errs:?}"
    );

    let bad_map_key = r#"
        module bad_map_key version 1
        type Payload = opaque
        state S { m: map<Payload, bool> = {} }
        effects {}
    "#;
    let errs = compile_source(bad_map_key).expect_err("map<Opaque, _> must be rejected");
    assert!(
        errs.iter().any(|e| e.code == "E_OPAQUE_KEY"),
        "expected E_OPAQUE_KEY for map<Opaque, _>, got: {errs:?}"
    );

    let bad_idem = r#"
        module bad_idem version 1
        type Payload = opaque
        state S { ok: bool = false }
        effects {
            mutating idempotent(k) send(k: Payload) -> ();
        }
    "#;
    let errs = compile_source(bad_idem).expect_err("idempotent(opaque) must be rejected");
    assert!(
        errs.iter().any(|e| e.code == "E_OPAQUE_KEY"),
        "expected E_OPAQUE_KEY for idempotent(opaque), got: {errs:?}"
    );

    // 4. Golden frontend checkout flow: tiny finite state space (zero payload explosion) + 100% mutation score.
    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read frontend_checkout_flow.ilvm");
    let (checkout_ir, chk) =
        check_source(&checkout_src, &CheckConfig::default()).expect("check checkout");
    assert!(chk.is_ok(), "checkout must pass BFS: {chk:#?}");
    assert!(
        chk.states_explored <= 64,
        "opaque payloads must NOT explode BFS state space; got {}",
        chk.states_explored
    );
    let (_mut_ir, mut_report) =
        mutate_source(&checkout_src, &CheckConfig::default()).expect("mutate checkout");
    assert_eq!(
        mut_report.killed, mut_report.total_mutants,
        "expected 100% mutant kill rate on golden checkout spec: {mut_report:#?}"
    );

    // 5. All 7 backend/formal targets emit cleanly with opaque types.
    let rs = emit_rust(&checkout_ir);
    assert!(rs.contains("pub struct CartPayload;"));
    assert!(rs.contains("pub struct ReceiptData;"));
    let ts = emit_typescript(&checkout_ir);
    assert!(ts.contains("export interface OpaqueTypes"));
    assert!(ts.contains("CartPayload: unknown;"));
    assert!(ts.contains("ReceiptData: unknown;"));
    let go = emit_go(&checkout_ir);
    assert!(go.contains("type CartPayload = any"));
    let java = emit_java(&checkout_ir);
    assert!(java.contains("public static final class CartPayload"));
    let qnt = emit_quint(&checkout_ir);
    assert!(qnt.contains("type CartPayload = str"));
    let tla = emit_tla(&checkout_ir);
    assert!(tla.contains("---- MODULE frontend_checkout_flow_v1 ----"));
    assert!(tla.contains("INV_SETTLED_IRREVERSIBLE"));
    let lean = emit_lean(&checkout_ir);
    assert!(lean.contains("abbrev CartPayload := Unit"));
}

#[test]
fn test_first_class_ts_emitter_runtime_port_controller_observe_secret_and_migrate() {
    // Skip only if node is absent in an exotic CI environment.
    if Command::new("node").arg("--version").output().is_err() {
        return;
    }

    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read checkout");
    let checkout_ir = compile_source(&checkout_src).expect("compile checkout");
    let checkout_ts = emit_typescript(&checkout_ir);

    let mig_src = std::fs::read_to_string(example_path("sandbox_migrate_v2.ilvm"))
        .expect("read sandbox_migrate_v2");
    let mig_ir = compile_source(&mig_src).expect("compile migrate v2");
    let mig_ts = emit_typescript(&mig_ir);

    // Verify core TS has zero external imports (`import ... from`).
    assert!(
        !checkout_ts.contains("from \"react\"") && !checkout_ts.contains("from \"effect\""),
        "core TS emitter must stay zero-dependency"
    );

    let tmp_dir = std::env::temp_dir().join(format!(
        "ilvm_ts_coevolution_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("mkdir tmp");
    std::fs::write(tmp_dir.join("checkout_v1.ts"), &checkout_ts).expect("write checkout_v1.ts");
    std::fs::write(tmp_dir.join("migrate_v2.ts"), &mig_ts).expect("write migrate_v2.ts");

    let driver_ts = r#"
import assert from "node:assert/strict";
import util from "node:util";
import * as checkout from "./checkout_v1.ts";
import * as mig from "./migrate_v2.ts";

interface MyOpaques extends checkout.OpaqueTypes {
  CartPayload: { sku: string; cents: number };
  ReceiptData: { chargeId: string; paidCents: number };
}

// 1. Secret redaction across JSON.stringify, String(), and Node util.inspect
const init = checkout.initialState<MyOpaques>();
const dumped = JSON.stringify(init);
assert.ok(dumped.includes("<REDACTED>"), "JSON.stringify must redact Secret<T>");
assert.ok(!dumped.includes("tok-redacted"), "JSON.stringify must never leak secret value");
assert.equal(String(init.auth_token), "<REDACTED>");
assert.equal(util.inspect(init.auth_token), "<REDACTED>");
assert.equal(init.auth_token.exposeForAuthorizedEffect(), "tok-redacted");

// 2. Non-throwing tryStep vs backward-compatible throwing step
const bad = checkout.tryStep<MyOpaques>(checkout.initialMachine<MyOpaques>(), { kind: "StartResumeEditing" });
assert.equal(bad.ok, false);
if (!bad.ok) {
  assert.equal(bad.code, "PRECONDITION_FAILED");
}
assert.throws(() => checkout.step<MyOpaques>(checkout.initialMachine<MyOpaques>(), { kind: "StartResumeEditing" }));

// 3. Online RV monitor `observe` (step + monotonic + invariant enforcement)
const startObserved = checkout.observe<MyOpaques>(
  checkout.initialMachine<MyOpaques>(),
  { kind: "StartSubmitCheckout", submitted_cart: { sku: "kb", cents: 100 } },
  "FailFast"
);
assert.equal(startObserved.ok, true);
if (startObserved.ok) {
  assert.equal(startObserved.machine.state.phase, "Validating");
  assert.equal(startObserved.machine.state.attempt_seq, 1);
}
// Tampered machine with violated invariant must be caught by `observe` in FailFast mode
const corruptedMachine: checkout.Machine<MyOpaques> = {
  state: { ...checkout.initialState<MyOpaques>(), phase: "Editing", settled: true },
  activeFrame: null,
};
assert.throws(
  () =>
    checkout.observe<MyOpaques>(
      corruptedMachine,
      { kind: "StartSubmitCheckout", submitted_cart: { sku: "kb", cents: 100 } },
      "FailFast"
    ),
  /INV_SETTLED_IRREVERSIBLE/,
  "observe must reject invariant violation in FailFast mode"
);

// 4. Strongly typed opaque payloads end-to-end via InMemoryPort + synchronous driveWithPort
const myCart = { sku: "ergodox-ez", cents: 32500 };
const myReceipt = { chargeId: "ch_999", paidCents: 32500 };
const memPort = new checkout.InMemoryPort<MyOpaques>([
  { kind: "ValidateCartOk", value: true },
  { kind: "ChargeCardOk", value: myReceipt },
]);

const driven = checkout.driveWithPort<MyOpaques>(
  checkout.initialMachine<MyOpaques>(),
  { kind: "StartSubmitCheckout", submitted_cart: myCart },
  memPort,
  32,
  "FailFast"
);
assert.equal(driven.machine.state.phase, "Succeeded");
assert.deepEqual(driven.machine.state.receipt, myReceipt);
assert.equal(driven.machine.state.settled, true);
assert.equal(memPort.executed.length, 2);
assert.equal(memPort.executed[0].kind, "ValidateCart");
if (memPort.executed[0].kind === "ValidateCart") {
  assert.deepEqual(memPort.executed[0].payload, myCart);
  assert.equal(memPort.executed[0].token.exposeForAuthorizedEffect(), "tok-redacted");
}

// 5. Reactive zero-dep createController (getSnapshot / subscribe / dispatch / dispose)
let notifications = 0;
const asyncMemPort = new checkout.InMemoryPort<MyOpaques>([
  { kind: "ValidateCartOk", value: true },
  { kind: "ChargeCardOk", value: myReceipt },
]).asAsyncPort();
const ctrl = checkout.createController<MyOpaques>(asyncMemPort, { policy: "FailFast" });
const unsub = ctrl.subscribe(() => {
  notifications += 1;
});
const res = await ctrl.dispatch({ kind: "StartSubmitCheckout", submitted_cart: myCart });
assert.equal(res.ok, true);
assert.equal(ctrl.getSnapshot().state.phase, "Succeeded");
assert.deepEqual(ctrl.getSnapshot().state.receipt, myReceipt);
assert.ok(notifications >= 1, "controller must notify subscribers");
unsub();
ctrl.dispose();

// 6. AbortController mid-flight cancel during @validate_cart routes cleanly to Cancelled
let sawAbortSignal = false;
const slowPort: checkout.CheckoutFlowAsyncPort<MyOpaques> = {
  async execute(eff, _state, signal) {
    if (eff.kind === "ValidateCart") {
      return await new Promise((resolve) => {
        signal?.addEventListener(
          "abort",
          () => {
            sawAbortSignal = true;
            resolve({ kind: "Ambiguous" });
          },
          { once: true }
        );
      });
    }
    return { kind: "Ambiguous" };
  },
};
const ctrlCancel = checkout.createController<MyOpaques>(slowPort, { policy: "FailFast" });
const p = ctrlCancel.dispatch({ kind: "StartSubmitCheckout", submitted_cart: myCart });
await Promise.resolve();
const cancelStep = await ctrlCancel.dispatch({ kind: "InterruptUserCancel" });
assert.equal(cancelStep.ok, true);
await p;
assert.equal(sawAbortSignal, true, "InterruptUserCancel must trigger AbortController.abort()");
assert.equal(ctrlCancel.getSnapshot().state.phase, "Cancelled");
assert.equal(ctrlCancel.getSnapshot().state.receipt, null);
ctrlCancel.dispose();

// 7. Executable rolling-upgrade `migrateFromV1` lens on sandbox_migrate_v2 (Fail-Closed on unknown checkpoint)
const migrated = mig.migrateFromV1({
  state: mig.initialState() as unknown as Record<string, unknown>,
  activeFrame: { step: "v1_bump", target: "NodeB", old: "NodeA" },
});
assert.equal(migrated.activeFrame?.step, "v2_bump_v2");
assert.throws(
  () =>
    mig.migrateFromV1({
      state: mig.initialState() as unknown as Record<string, unknown>,
      activeFrame: { step: "v1_nonexistent" },
    }),
  /unmapped checkpoint/,
  "unmapped v1 checkpoint must fail-closed"
);

console.log("ILVM_TS_COEVOLUTION_RUNTIME_OK");
"#;

    let driver_path = tmp_dir.join("driver.ts");
    std::fs::write(&driver_path, driver_ts).expect("write driver.ts");

    let out = Command::new("node")
        .arg(&driver_path)
        .output()
        .expect("run node driver.ts");
    let _ = std::fs::remove_dir_all(&tmp_dir);

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("ILVM_TS_COEVOLUTION_RUNTIME_OK"),
        "Node runtime verification failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn test_ts_adapters_react_and_effect_codegen_and_determinism() {
    let checkout_src = std::fs::read_to_string(example_path("frontend_checkout_flow.ilvm"))
        .expect("read checkout");
    let ir = compile_source(&checkout_src).expect("compile checkout");

    let react1 = emit_ts_adapter(&ir, TsAdapter::React);
    let react2 = emit_ts_adapter(&ir, TsAdapter::React);
    assert_eq!(react1, react2, "React adapter emission must be deterministic");
    assert!(react1.contains("useSyncExternalStore"));
    assert!(react1.contains("createController"));
    assert!(react1.contains("from \"./frontend_checkout_flow_v1.ts\""));

    let effect1 = emit_ts_adapter(&ir, TsAdapter::Effect);
    let effect2 = emit_ts_adapter(&ir, TsAdapter::Effect);
    assert_eq!(effect1, effect2, "Effect adapter emission must be deterministic");
    assert!(effect1.contains("from \"effect\""));
    assert!(effect1.contains("Context.Tag"));
    assert!(effect1.contains("Fx.catchAll"));
    assert!(effect1.contains("Fx.tryPromise") || effect1.contains("Fx.suspend"));
    assert!(effect1.contains("observe("));

    let effect_v4_1 = emit_ts_adapter(&ir, TsAdapter::EffectV4);
    let effect_v4_2 = emit_ts_adapter(&ir, TsAdapter::EffectV4);
    assert_eq!(
        effect_v4_1, effect_v4_2,
        "Effect v4 adapter emission must be deterministic"
    );
    assert!(effect_v4_1.contains("from \"effect\""));
    assert!(effect_v4_1.contains("Context.Service"));
    assert!(effect_v4_1.contains("Fx.catch("));
    assert!(!effect_v4_1.contains("Context.Tag"));
    assert!(!effect_v4_1.contains("Fx.catchAll"));
    assert!(effect_v4_1.contains("observe("));
}
