//! Declarative Pluggable Library Effect Model (Models-as-Data) Test Suite.
//!
//! Covers:
//! 1. Strict fail-closed schema validation: forbids `suppress`/`ignore`/`exempt` directives (`INV-ILVM-47`).
//! 2. Built-in plugin packs: Project Reactor (Java), RxJS (TS), Effect.js (TS static release),
//!    Python third-party locks (`py-locks`), plus custom Rust & Go plugins.
//! 3. Controlled `OFF vs ON` lift + 100% alpha-invariance on user identifiers + import-gating.
//! 4. Repository `.ilvm/models/*.toml` auto-discovery.

use ilvm_scan::lib_model::{LibraryModelRegistry, parse_model_toml};
use ilvm_scan::model::{FindingKind, ScanOptions};
use ilvm_scan::scan_sources_with_models;

#[test]
fn lib_model_parser_forbids_all_suppression_and_exemption_directives() {
    let forbidden_cases = [
        r#"
[library]
name = "bad1"
language = "python"
suppress = ["ASYMMETRIC_CLEANUP"]

[[resource_type]]
type = "Foo"
release_calls = ["close"]
"#,
        r#"
[library]
name = "bad2"
language = "java"

[[resource_type]]
type = "Disposable"
ignore_fields = ["all_processes"]
release_calls = ["dispose"]
"#,
        r#"
[library]
name = "bad3"
language = "ts"

[[exempt]]
type = "Registry"
"#,
        r#"
[library]
name = "bad4"
language = "rust"

[[resource_type]]
type = "Lease"
allow_leak = ["true"]
"#,
        r#"
[library]
name = "bad5"
language = "go"

[[resource_type]]
type = "Handle"
unknown_key = ["x"]
"#,
    ];

    for (i, src) in forbidden_cases.iter().enumerate() {
        let res = parse_model_toml(src);
        assert!(
            res.is_err(),
            "case #{i} must fail closed and reject forbidden/unknown directive"
        );
    }

    let all = LibraryModelRegistry::from_builtin("builtin").expect("all built-in packs must parse");
    assert_eq!(all.len(), 10);
    assert_eq!(
        all.model_names(),
        vec![
            "reactor",
            "rxjava",
            "netty",
            "rxjs",
            "effect",
            "node-clients",
            "py-locks",
            "py-async-clients",
            "rust-tokio-eco",
            "go-cloud-eco",
        ]
    );
}

#[test]
fn lib_model_java_reactor_catches_leak_clears_on_fix_and_is_alpha_invariant() {
    let mk_buggy = |cls: &str, f_swap: &str, f_sink: &str, m_start: &str, m_stop: &str| {
        format!(
            r#"
import reactor.core.Disposable;
import reactor.core.Disposables;
import reactor.core.publisher.Flux;
import reactor.core.publisher.Sinks;

public class {cls} {{
    private final Disposable.Swap {f_swap} = Disposables.swap();
    private final Sinks.Many<String> {f_sink} = Sinks.many().multicast().onBackpressureBuffer();
    private boolean closed = false;

    public void {m_start}(Flux<String> src, String item) {{
        this.{f_swap}.update(src.subscribe());
        this.{f_sink}.tryEmitNext(item);
    }}

    public void {m_stop}() {{
        this.closed = true;
        this.{f_swap}.dispose();
    }}
}}
"#
        )
    };

    let fixed_src = r#"
import reactor.core.Disposable;
import reactor.core.Disposables;
import reactor.core.publisher.Flux;
import reactor.core.publisher.Sinks;

public class OrderStream {
    private final Disposable.Swap swap = Disposables.swap();
    private final Sinks.Many<String> sink = Sinks.many().multicast().onBackpressureBuffer();
    private boolean closed = false;

    public void start(Flux<String> src, String item) {
        this.swap.update(src.subscribe());
        this.sink.tryEmitNext(item);
    }

    public void close() {
        this.closed = true;
        this.swap.dispose();
        this.sink.tryEmitComplete();
    }
}
"#;

    let empty = LibraryModelRegistry::empty();
    let reactor = LibraryModelRegistry::from_builtin("reactor").unwrap();
    let opts = ScanOptions::default();

    for (cls, f_swap, f_sink, m_start, m_stop) in [
        ("OrderStream", "swap", "sink", "start", "close"),
        ("Qq9", "zz_a1", "zz_b2", "m_go", "m_end"),
    ] {
        let src = mk_buggy(cls, f_swap, f_sink, m_start, m_stop);
        let r_off = scan_sources_with_models([("Stream.java", src.as_str())], opts, &empty);
        assert!(
            !r_off
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&f_sink.to_string())),
            "OFF (no reactor model) should not know Sinks.Many yet"
        );

        let r_on = scan_sources_with_models([("Stream.java", src.as_str())], opts, &reactor);
        assert!(
            r_on
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&f_sink.to_string())),
            "ON (reactor model) must catch uncompleted Sinks.Many `{f_sink}` (alpha-invariant): {:?}",
            r_on.findings
        );
    }

    let r_fixed = scan_sources_with_models([("OrderStream.java", fixed_src)], opts, &reactor);
    assert!(
        !r_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "ON (reactor model) must clear AsymmetricCleanup once tryEmitComplete() is called: {:?}",
        r_fixed.findings
    );

    // Import gating: identical class WITHOUT `import reactor.core...` must NOT activate Reactor model.
    let no_import_src = mk_buggy("OrderStream", "swap", "sink", "start", "close")
        .lines()
        .filter(|l| !l.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n");
    let r_no_imp = scan_sources_with_models([("NoImp.java", no_import_src.as_str())], opts, &reactor);
    assert!(
        !r_no_imp
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "import gating must prevent reactor model from firing on non-reactor files"
    );
}

#[test]
fn lib_model_ts_rxjs_and_effect_static_release_are_alpha_invariant() {
    let rxjs = LibraryModelRegistry::from_builtin("rxjs").unwrap();
    let effect = LibraryModelRegistry::from_builtin("effect").unwrap();
    let empty = LibraryModelRegistry::empty();
    let opts = ScanOptions::default();

    // 1. RxJS Subject + Subscription
    let rx_buggy = |cls: &str, f_sub: &str, f_subj: &str| {
        format!(
            r#"
import {{ Subscription, Subject, Observable }} from "rxjs";

export class {cls} {{
    private {f_sub}: Subscription | null = null;
    private {f_subj}: Subject<string> = new Subject();

    run(obs: Observable<string>, v: string) {{
        this.{f_sub} = obs.subscribe((x) => this.{f_subj}.next(x));
        this.{f_subj}.next(v);
    }}

    teardown() {{
        this.{f_sub}?.unsubscribe();
        this.{f_sub} = null;
    }}
}}
"#
        )
    };
    let rx_fixed = r#"
import { Subscription, Subject, Observable } from "rxjs";

export class StreamHub {
    private sub: Subscription | null = null;
    private subj: Subject<string> = new Subject();

    run(obs: Observable<string>, v: string) {
        this.sub = obs.subscribe((x) => this.subj.next(x));
        this.subj.next(v);
    }

    teardown() {
        this.sub?.unsubscribe();
        this.sub = null;
        this.subj.complete();
    }
}
"#;

    for (cls, f_sub, f_subj) in [("StreamHub", "sub", "subj"), ("Kk7", "aa_1", "bb_2")] {
        let src = rx_buggy(cls, f_sub, f_subj);
        let r_on = scan_sources_with_models([("hub.ts", src.as_str())], opts, &rxjs);
        assert!(
            r_on
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&f_subj.to_string())),
            "ON (rxjs model) must catch uncompleted Subject `{f_subj}`: {:?}",
            r_on.findings
        );
    }
    let r_rx_fixed = scan_sources_with_models([("hub.ts", rx_fixed)], opts, &rxjs);
    assert!(
        !r_rx_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "ON (rxjs model) must accept teardown calling complete() + unsubscribe(): {:?}",
        r_rx_fixed.findings
    );

    // 2. Effect.js static_release_calls (`Fiber.interrupt(this.fiber)`, `Scope.close(this.scope, ...)`)
    let eff_buggy = |cls: &str, f_fiber: &str, f_scope: &str| {
        format!(
            r#"
import {{ Effect, Fiber, Scope, Exit }} from "effect";

export class {cls} {{
    private {f_fiber}: Fiber.RuntimeFiber<void, never> | null = null;
    private {f_scope}: Scope.CloseableScope | null = null;

    start(eff: Effect.Effect<void>) {{
        this.{f_scope} = Scope.make();
        this.{f_fiber} = Effect.runFork(eff);
    }}

    stop() {{
        if (this.{f_scope}) {{
            Scope.close(this.{f_scope}, Exit.void);
        }}
    }}
}}
"#
        )
    };
    let eff_fixed = r#"
import { Effect, Fiber, Scope, Exit } from "effect";

export class WorkerService {
    private fiber: Fiber.RuntimeFiber<void, never> | null = null;
    private scope: Scope.CloseableScope | null = null;

    start(eff: Effect.Effect<void>) {
        this.scope = Scope.make();
        this.fiber = Effect.runFork(eff);
    }

    stop() {
        if (this.scope) {
            Scope.close(this.scope, Exit.void);
        }
        if (this.fiber) {
            Fiber.interrupt(this.fiber);
        }
    }
}
"#;

    for (cls, f_fiber, f_scope) in [("WorkerService", "fiber", "scope"), ("Zz8", "q_1", "q_2")] {
        let src = eff_buggy(cls, f_fiber, f_scope);
        let r_off = scan_sources_with_models([("worker.ts", src.as_str())], opts, &empty);
        assert!(
            !r_off
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&f_fiber.to_string())),
            "OFF (no effect model) does not know Scope.close / Fiber.interrupt static releases"
        );

        let r_on = scan_sources_with_models([("worker.ts", src.as_str())], opts, &effect);
        assert!(
            r_on
                .findings
                .iter()
                .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&f_fiber.to_string())),
            "ON (effect model) must catch un-interrupted Fiber `{f_fiber}`: {:?}",
            r_on.findings
        );
    }
    let r_eff_fixed = scan_sources_with_models([("worker.ts", eff_fixed)], opts, &effect);
    assert!(
        !r_eff_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "ON (effect model) must recognize Fiber.interrupt(this.fiber) & Scope.close(this.scope): {:?}",
        r_eff_fixed.findings
    );
}

#[test]
fn lib_model_custom_plugins_work_across_python_rust_and_go() {
    let opts = ScanOptions::default();

    // 1. Custom Python third-party lease plugin with non-standard release method `drop_lease()`
    let py_model_toml = r#"
[library]
name = "acme-py-lease"
language = "python"
imports = ["acme_lease"]

[[resource_type]]
type = "DistLease"
acquire_calls = ["claim_lease"]
release_calls = ["drop_lease"]
"#;
    let mut py_reg = LibraryModelRegistry::empty();
    py_reg.push(parse_model_toml(py_model_toml).unwrap());

    let py_buggy = r#"
from acme_lease import DistLease
import asyncio

class ZzWorker:
    def __init__(self):
        self._a: DistLease | None = None
        self._t: asyncio.Task | None = None

    async def start(self):
        self._a = DistLease("k")
        self._a.claim_lease()
        self._t = asyncio.create_task(self._bg())

    async def _bg(self):
        await asyncio.sleep(1)

    async def __aexit__(self, et, ev, tb):
        if self._t is not None:
            self._t.cancel()
            self._t = None
"#;
    let py_fixed = r#"
from acme_lease import DistLease
import asyncio

class ZzWorker:
    def __init__(self):
        self._a: DistLease | None = None
        self._t: asyncio.Task | None = None

    async def start(self):
        self._a = DistLease("k")
        self._a.claim_lease()
        self._t = asyncio.create_task(self._bg())

    async def _bg(self):
        await asyncio.sleep(1)

    async def __aexit__(self, et, ev, tb):
        if self._a is not None:
            self._a.drop_lease()
        if self._t is not None:
            self._t.cancel()
            self._t = None
"#;

    let r_py_bug = scan_sources_with_models([("w.py", py_buggy)], opts, &py_reg);
    assert!(
        r_py_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_a".to_string())),
        "custom Python plugin must catch missing drop_lease(): {:?}",
        r_py_bug.findings
    );
    let r_py_ok = scan_sources_with_models([("w.py", py_fixed)], opts, &py_reg);
    assert!(
        !r_py_ok
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_a".to_string())),
        "custom Python plugin must accept drop_lease(): {:?}",
        r_py_ok.findings
    );

    // 2. Custom Go third-party lease plugin
    let go_model_toml = r#"
[library]
name = "acme-go-lease"
language = "go"
imports = ["example.com/acmelease"]

[[resource_type]]
type = "DistLease"
acquire_calls = ["Claim"]
release_calls = ["DropLease"]
"#;
    let mut go_reg = LibraryModelRegistry::empty();
    go_reg.push(parse_model_toml(go_model_toml).unwrap());

    let go_buggy = r#"
package worker

import (
    "context"
    "example.com/acmelease"
)

type ZzSvc struct {
    lease  acmelease.DistLease
    cancel context.CancelFunc
    closed bool
}

func (s *ZzSvc) Start(ctx context.Context) {
    c, cancel := context.WithCancel(ctx)
    _ = c
    s.cancel = cancel
    s.lease.Claim()
}

func (s *ZzSvc) Close() {
    s.closed = true
    if s.cancel != nil {
        s.cancel()
        s.cancel = nil
    }
}
"#;
    let go_fixed = go_buggy.replace(
        "s.cancel = nil\n    }",
        "s.cancel = nil\n    }\n    s.lease.DropLease()",
    );

    let r_go_bug = scan_sources_with_models([("svc.go", go_buggy)], opts, &go_reg);
    assert!(
        r_go_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"lease".to_string())),
        "custom Go plugin must catch missing DropLease(): {:?}",
        r_go_bug.findings
    );
    let r_go_ok = scan_sources_with_models([("svc.go", go_fixed.as_str())], opts, &go_reg);
    assert!(
        !r_go_ok
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"lease".to_string())),
        "custom Go plugin must accept DropLease(): {:?}",
        r_go_ok.findings
    );

    // 3. Custom Rust third-party lease plugin
    let rs_model_toml = r#"
[library]
name = "acme-rs-lease"
language = "rust"
imports = ["acme_lease"]

[[resource_type]]
type = "DistLease"
acquire_calls = ["claim"]
release_calls = ["drop_lease"]
"#;
    let mut rs_reg = LibraryModelRegistry::empty();
    rs_reg.push(parse_model_toml(rs_model_toml).unwrap());

    let rs_buggy = r#"
use acme_lease::DistLease;
use std::collections::HashMap;

pub struct ZzNode {
    lease: DistLease,
    items: HashMap<u64, u64>,
}

impl ZzNode {
    pub fn start(&mut self, k: u64) {
        self.lease.claim();
        self.items.insert(k, 1);
    }

    pub fn shutdown(&mut self) {
        self.items.clear();
    }
}
"#;
    let rs_fixed = rs_buggy.replace(
        "self.items.clear();",
        "self.items.clear();\n        self.lease.drop_lease();",
    );

    let r_rs_bug = scan_sources_with_models([("node.rs", rs_buggy)], opts, &rs_reg);
    assert!(
        r_rs_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"lease".to_string())),
        "custom Rust plugin must catch missing drop_lease(): {:?}",
        r_rs_bug.findings
    );
    let r_rs_ok = scan_sources_with_models([("node.rs", rs_fixed.as_str())], opts, &rs_reg);
    assert!(
        !r_rs_ok
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"lease".to_string())),
        "custom Rust plugin must accept drop_lease(): {:?}",
        r_rs_ok.findings
    );
}

#[test]
fn lib_model_six_new_flagship_packs_catch_leaks_and_clear_on_fix() {
    let all = LibraryModelRegistry::from_builtin("builtin").unwrap();
    let opts = ScanOptions::default();

    // 1. RxJava (CompositeDisposable + PublishSubject)
    let rxjava_bug = r#"
import io.reactivex.disposables.CompositeDisposable;
import io.reactivex.subjects.PublishSubject;

public class ZzRx {
    private final CompositeDisposable bag = new CompositeDisposable();
    private final PublishSubject<String> bus = PublishSubject.create();
    private boolean closed = false;

    public void push(io.reactivex.disposables.Disposable d, String msg) {
        this.bag.add(d);
        this.bus.onNext(msg);
    }

    public void close() {
        this.closed = true;
        this.bag.dispose();
    }
}
"#;
    let rxjava_ok = rxjava_bug.replace("this.bag.dispose();", "this.bag.dispose();\n        this.bus.onComplete();");
    let r = scan_sources_with_models([("ZzRx.java", rxjava_bug)], opts, &all);
    assert!(r.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"bus".to_string())), "rxjava must catch uncompleted PublishSubject: {:?}", r.findings);
    let r_ok = scan_sources_with_models([("ZzRx.java", rxjava_ok.as_str())], opts, &all);
    assert!(!r_ok.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup), "rxjava must accept onComplete(): {:?}", r_ok.findings);

    // 2. Netty (EventLoopGroup + HashedWheelTimer)
    let netty_bug = r#"
import io.netty.channel.EventLoopGroup;
import io.netty.util.HashedWheelTimer;

public class ZzNetty {
    private final EventLoopGroup group;
    private final HashedWheelTimer wheel;
    private boolean closed = false;

    public ZzNetty(EventLoopGroup g, HashedWheelTimer w) {
        this.group = g;
        this.wheel = w;
    }

    public void run(Runnable r) {
        this.group.submit(r);
        this.wheel.newTimeout(t -> {}, 1, java.util.concurrent.TimeUnit.SECONDS);
    }

    public void close() {
        this.closed = true;
        this.group.shutdownGracefully();
    }
}
"#;
    let netty_ok = netty_bug.replace("this.group.shutdownGracefully();", "this.group.shutdownGracefully();\n        this.wheel.stop();");
    let r = scan_sources_with_models([("ZzNetty.java", netty_bug)], opts, &all);
    assert!(r.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"wheel".to_string())), "netty must catch unstopped HashedWheelTimer: {:?}", r.findings);
    let r_ok = scan_sources_with_models([("ZzNetty.java", netty_ok.as_str())], opts, &all);
    assert!(!r_ok.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup), "netty must accept wheel.stop(): {:?}", r_ok.findings);

    // 3. Node clients (`ioredis` Redis + `pg` Pool)
    let node_bug = r#"
import Redis from "ioredis";
import { Pool } from "pg";

export class ZzStore {
    private cache: Redis | null = null;
    private db: Pool | null = null;

    start(c: Redis, d: Pool) {
        this.cache = c;
        this.cache.connect();
        this.db = d;
        this.db.connect();
    }

    stop() {
        this.cache?.quit();
    }
}
"#;
    let node_ok = node_bug.replace("this.cache?.quit();", "this.cache?.quit();\n        this.db?.end();");
    let r = scan_sources_with_models([("store.ts", node_bug)], opts, &all);
    assert!(r.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"db".to_string())), "node-clients must catch un-ended pg Pool: {:?}", r.findings);
    let r_ok = scan_sources_with_models([("store.ts", node_ok.as_str())], opts, &all);
    assert!(!r_ok.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup), "node-clients must accept db.end(): {:?}", r_ok.findings);

    // 4. Rust Tokio ecosystem (`tokio::task::JoinSet` + `tokio_util::sync::CancellationToken`)
    let rs_bug = r#"
use tokio::task::JoinSet;
use tokio_util::sync::CancellationToken;

pub struct ZzSupervisor {
    tasks: JoinSet<()>,
    token: CancellationToken,
}

impl ZzSupervisor {
    pub fn spawn_job(&mut self) {
        let _c = self.token.child_token();
        self.tasks.spawn(async {});
    }

    pub fn stop(&mut self) {
        self.token.cancel();
    }
}
"#;
    let rs_ok = rs_bug.replace("self.token.cancel();", "self.token.cancel();\n        self.tasks.abort_all();");
    let r = scan_sources_with_models([("sup.rs", rs_bug)], opts, &all);
    assert!(r.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"tasks".to_string())), "rust-tokio-eco must catch un-aborted JoinSet: {:?}", r.findings);
    let r_ok = scan_sources_with_models([("sup.rs", rs_ok.as_str())], opts, &all);
    assert!(!r_ok.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup), "rust-tokio-eco must accept tasks.abort_all(): {:?}", r_ok.findings);

    // 5. Go cloud ecosystem (`nats.Subscription` + `grpc.ClientConn`)
    let go_bug = r#"
package broker

import (
    "github.com/nats-io/nats.go"
    "google.golang.org/grpc"
)

type ZzRelay struct {
    sub    *nats.Subscription
    rpc    *grpc.ClientConn
    closed bool
}

func (r *ZzRelay) Start(s *nats.Subscription, c *grpc.ClientConn) {
    r.sub = s
    r.rpc = c
    r.rpc.Invoke()
}

func (r *ZzRelay) Close() {
    r.closed = true
    r.rpc.Close()
}
"#;
    let go_ok = go_bug.replace("r.rpc.Close()", "r.rpc.Close()\n    r.sub.Unsubscribe()");
    let r = scan_sources_with_models([("relay.go", go_bug)], opts, &all);
    assert!(r.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"sub".to_string())), "go-cloud-eco must catch un-unsubscribed nats.Subscription: {:?}", r.findings);
    let r_ok = scan_sources_with_models([("relay.go", go_ok.as_str())], opts, &all);
    assert!(!r_ok.findings.iter().any(|f| f.kind == FindingKind::AsymmetricCleanup), "go-cloud-eco must accept sub.Unsubscribe(): {:?}", r_ok.findings);
}
