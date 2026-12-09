#!/usr/bin/env python3
"""
Controlled Single-Variable OFF vs ON Ablation Benchmark for Issue #7:
  [Replay] Control-Plane Guided Data-Plane Replay Bridge for Real Repositories

Evaluates 14 unmodified data-plane defect classes (spanning the 13/32 identical-control-plane
ceiling from AGENT_LOOP_BENCHMARK.md across Rust, TypeScript/JS, Python, Go, and Java —
ZERO Clone/Hash/Eq/Model intrusion) + 14 fixed clean negative controls (28 live executions per mode):
  - OFF (`--no-replay-guided` / `ILVM_REPLAY_GUIDED=0`): Blind stateless prefix BFS + uniform
    random seeded DST using baseline default argument candidates only.
  - ON  (default / `ILVM_REPLAY_GUIDED=1`): Control-plane BFS state seeding + uncovered-target
    frontier priority + AST branch-threshold boundary synthesis (`c - 1, c, c + 1`, distinct keys
    `"k1"/"k2"`) + rare-state corpus-seeded DST.

Also verifies on every live ON run:
  1. Deterministic `--replay-seed` reproducibility (byte-identical failing JSONL across 2 runs).
  2. Exported `.jsonl` compatibility with both `ilvm trace check` and `ilvm trace cov`.
  3. Zero false positives on all 14 clean fixed negative controls.

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
ABLATION_OUT = HERE / "results" / "ablation" / "issue-7.json"

SEED = 12345
REPLAY_BUDGET = [
    "--replay-depth", "3",
    "--replay-runs", "96",
    "--replay-trials", "64",
    "--replay-steps", "10",
    "--replay-seed", str(SEED),
]


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if not p.exists():
            raise SystemExit(f"error: --ilvm-bin not found: {p}")
        return p
    for cand in [
        Path(os.environ.get("CARGO_TARGET_DIR", "")) / "release" / "ilvm",
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target" / "release" / "ilvm",
    ]:
        if str(cand) and cand.is_file():
            return cand
    raise SystemExit("error: release `ilvm` binary not found; build with `cargo build --release -p ilvm-cli`")


CASES = [
    # -----------------------------------------------------------------------
    # Rust (7 data-plane ceiling classes)
    # -----------------------------------------------------------------------
    {
        "id": "DP-01-h2-1002-window-overflow",
        "origin": "h2-1002 (window arithmetic behind multi-step handshake)",
        "lang": "rust",
        "filename": "h2_window.rs",
        "type": "H2FlowWindow",
        "module": "h2_flow_window",
        "buggy": r"""
pub struct RawSocket(u32);
const MAX_WINDOW: u32 = 65535;
pub struct H2FlowWindow {
    authed: bool, handshaked: bool, opened: bool, closed: bool,
    sock: Option<RawSocket>, window: u32,
}
impl H2FlowWindow {
    pub fn new() -> Self { Self { authed: false, handshaked: false, opened: false, closed: false, sock: None, window: 0 } }
    pub fn step_auth(&mut self) { if self.closed { return; } self.authed = true; }
    pub fn step_handshake(&mut self) { if self.closed || !self.authed { return; } self.handshaked = true; }
    pub fn step_open(&mut self) { if self.closed || !self.handshaked { return; } self.opened = true; self.sock = Some(RawSocket(1)); }
    pub fn release_capacity(&mut self, delta: u32) {
        if self.closed || !self.opened || delta == 0 { return; }
        self.window = self.window.saturating_add(delta);
        assert!(self.window <= MAX_WINDOW, "window overflow: {}", self.window);
    }
    pub fn close(&mut self) { self.closed = true; self.sock = None; }
}
""",
        "fixed": r"""
pub struct RawSocket(u32);
const MAX_WINDOW: u32 = 65535;
pub struct H2FlowWindow {
    authed: bool, handshaked: bool, opened: bool, closed: bool,
    sock: Option<RawSocket>, window: u32,
}
impl H2FlowWindow {
    pub fn new() -> Self { Self { authed: false, handshaked: false, opened: false, closed: false, sock: None, window: 0 } }
    pub fn step_auth(&mut self) { if self.closed { return; } self.authed = true; }
    pub fn step_handshake(&mut self) { if self.closed || !self.authed { return; } self.handshaked = true; }
    pub fn step_open(&mut self) { if self.closed || !self.handshaked { return; } self.opened = true; self.sock = Some(RawSocket(1)); }
    pub fn release_capacity(&mut self, delta: u32) -> Result<(), &'static str> {
        if self.closed || !self.opened { return Err("not open"); }
        if delta == 0 || delta > MAX_WINDOW - self.window { return Err("overflow"); }
        self.window += delta;
        assert!(self.window <= MAX_WINDOW);
        Ok(())
    }
    pub fn close(&mut self) { self.closed = true; self.sock = None; }
}
""",
    },
    {
        "id": "DP-02-libp2p-6714-partial-msg-map",
        "origin": "libp2p-6714 (unsubscribed peer partial-message state desync)",
        "lang": "rust",
        "filename": "partial_msg.rs",
        "type": "PartialMsgRouter",
        "module": "partial_msg_router",
        "buggy": r"""
use std::collections::{HashMap, HashSet};
pub struct PartialMsgRouter {
    started: bool, closed: bool,
    subscribed: HashSet<String>,
    partial_state: HashMap<String, u32>,
}
impl PartialMsgRouter {
    pub fn new() -> Self { Self { started: false, closed: false, subscribed: HashSet::new(), partial_state: HashMap::new() } }
    pub fn start(&mut self) { if self.closed { return; } self.started = true; }
    pub fn subscribe(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        self.subscribed.insert(peer);
    }
    pub fn on_partial(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        *self.partial_state.entry(peer).or_insert(0) += 1;
    }
    pub fn on_disconnect(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        // Bug: only cleans partial_state if peer was in subscribed!
        // With 2 distinct keys (k1 subscribed, k2 partial-only), disconnecting k2 leaks k2!
        if self.subscribed.remove(&peer) {
            self.partial_state.remove(&peer);
        }
        if !self.subscribed.is_empty() {
            assert!(!self.partial_state.contains_key(&peer), "unsubscribed peer `{peer}` leaked partial state");
        }
    }
    pub fn close(&mut self) { self.closed = true; self.subscribed.clear(); self.partial_state.clear(); }
}
""",
        "fixed": r"""
use std::collections::{HashMap, HashSet};
pub struct PartialMsgRouter {
    started: bool, closed: bool,
    subscribed: HashSet<String>,
    partial_state: HashMap<String, u32>,
}
impl PartialMsgRouter {
    pub fn new() -> Self { Self { started: false, closed: false, subscribed: HashSet::new(), partial_state: HashMap::new() } }
    pub fn start(&mut self) { if self.closed { return; } self.started = true; }
    pub fn subscribe(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        self.subscribed.insert(peer);
    }
    pub fn on_partial(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        *self.partial_state.entry(peer).or_insert(0) += 1;
    }
    pub fn on_disconnect(&mut self, peer: String) {
        if self.closed || !self.started || peer.is_empty() { return; }
        self.subscribed.remove(&peer);
        self.partial_state.remove(&peer);
        assert!(!self.partial_state.contains_key(&peer));
    }
    pub fn close(&mut self) { self.closed = true; self.subscribed.clear(); self.partial_state.clear(); }
}
""",
    },
    {
        "id": "DP-03-libp2p-6710-peer-ip-eviction",
        "origin": "libp2p-6710 (2-key map/index stale eviction)",
        "lang": "rust",
        "filename": "peer_score.rs",
        "type": "PeerScoreTable",
        "module": "peer_score_table",
        "buggy": r"""
use std::collections::HashMap;
pub struct PeerScoreTable {
    closed: bool,
    scores: HashMap<String, u32>,
    order: Vec<String>,
}
impl PeerScoreTable {
    pub fn new() -> Self { Self { closed: false, scores: HashMap::new(), order: Vec::new() } }
    pub fn add_peer(&mut self, peer: String) {
        if self.closed || peer.is_empty() { return; }
        if self.scores.insert(peer.clone(), 1).is_none() { self.order.push(peer); }
    }
    pub fn remove_peer(&mut self, peer: String) {
        if self.closed || peer.is_empty() { return; }
        if self.scores.remove(&peer).is_some() {
            // Bug: pops tail instead of removing `peer` -> stale key when 2 distinct keys exist!
            self.order.pop();
            for k in &self.order {
                assert!(self.scores.contains_key(k), "stale key `{k}` left in order");
            }
        }
    }
    pub fn close(&mut self) { self.closed = true; self.scores.clear(); self.order.clear(); }
}
""",
        "fixed": r"""
use std::collections::HashMap;
pub struct PeerScoreTable {
    closed: bool,
    scores: HashMap<String, u32>,
    order: Vec<String>,
}
impl PeerScoreTable {
    pub fn new() -> Self { Self { closed: false, scores: HashMap::new(), order: Vec::new() } }
    pub fn add_peer(&mut self, peer: String) {
        if self.closed || peer.is_empty() { return; }
        if self.scores.insert(peer.clone(), 1).is_none() { self.order.push(peer); }
    }
    pub fn remove_peer(&mut self, peer: String) {
        if self.closed || peer.is_empty() { return; }
        if self.scores.remove(&peer).is_some() {
            self.order.retain(|k| k != &peer);
            for k in &self.order { assert!(self.scores.contains_key(k)); }
        }
    }
    pub fn close(&mut self) { self.closed = true; self.scores.clear(); self.order.clear(); }
}
""",
    },
    {
        "id": "DP-04-quinn-3023-deep-packet-limit",
        "origin": "quinn-3023 (5-step QUIC handshake + packet counter threshold)",
        "lang": "rust",
        "filename": "quic_conn.rs",
        "type": "QuicConnState",
        "module": "quic_conn_state",
        "buggy": r"""
pub struct PathHandle(u32);
const MAX_RETRY_PACKETS: u32 = 128;
pub struct QuicConnState {
    s1: bool, s2: bool, s3: bool, s4: bool, closed: bool,
    path: Option<PathHandle>,
    packets: u32,
}
impl QuicConnState {
    pub fn new() -> Self { Self { s1: false, s2: false, s3: false, s4: false, closed: false, path: None, packets: 0 } }
    pub fn client_hello(&mut self) { if self.closed { return; } self.s1 = true; }
    pub fn server_hello(&mut self) { if self.closed || !self.s1 { return; } self.s2 = true; }
    pub fn verify_cert(&mut self) { if self.closed || !self.s2 { return; } self.s3 = true; }
    pub fn finish_handshake(&mut self) { if self.closed || !self.s3 { return; } self.s4 = true; self.path = Some(PathHandle(1)); }
    pub fn finish_packet(&mut self, count: u32) {
        if self.closed || !self.s4 || count == 0 { return; }
        self.packets = self.packets.saturating_add(count);
        assert!(self.packets <= MAX_RETRY_PACKETS, "packet limit exceeded: {}", self.packets);
    }
    pub fn close(&mut self) { self.closed = true; self.path = None; }
}
""",
        "fixed": r"""
pub struct PathHandle(u32);
const MAX_RETRY_PACKETS: u32 = 128;
pub struct QuicConnState {
    s1: bool, s2: bool, s3: bool, s4: bool, closed: bool,
    path: Option<PathHandle>,
    packets: u32,
}
impl QuicConnState {
    pub fn new() -> Self { Self { s1: false, s2: false, s3: false, s4: false, closed: false, path: None, packets: 0 } }
    pub fn client_hello(&mut self) { if self.closed { return; } self.s1 = true; }
    pub fn server_hello(&mut self) { if self.closed || !self.s1 { return; } self.s2 = true; }
    pub fn verify_cert(&mut self) { if self.closed || !self.s2 { return; } self.s3 = true; }
    pub fn finish_handshake(&mut self) { if self.closed || !self.s3 { return; } self.s4 = true; self.path = Some(PathHandle(1)); }
    pub fn finish_packet(&mut self, count: u32) -> Result<(), &'static str> {
        if self.closed || !self.s4 { return Err("not established"); }
        if count == 0 || count > MAX_RETRY_PACKETS - self.packets { return Err("limit"); }
        self.packets += count;
        assert!(self.packets <= MAX_RETRY_PACKETS);
        Ok(())
    }
    pub fn close(&mut self) { self.closed = true; self.path = None; }
}
""",
    },
    {
        "id": "DP-05-rustls-3440-ticket-lifetime",
        "origin": "rustls-3440 (session ticket lifetime boundary)",
        "lang": "rust",
        "filename": "ticket_store.rs",
        "type": "TicketStore",
        "module": "ticket_store",
        "buggy": r"""
pub struct TicketKey(u32);
const MAX_LIFETIME_SECS: u32 = 86400;
pub struct TicketStore {
    initialized: bool, closed: bool, key: Option<TicketKey>, last_ttl: u32,
}
impl TicketStore {
    pub fn new() -> Self { Self { initialized: false, closed: false, key: None, last_ttl: 0 } }
    pub fn init(&mut self) { if self.closed { return; } self.initialized = true; self.key = Some(TicketKey(7)); }
    pub fn store_ticket(&mut self, lifetime_secs: u32) {
        if self.closed || !self.initialized || lifetime_secs == 0 { return; }
        // Bug: forgets to clamp/reject tickets exceeding MAX_LIFETIME_SECS=86400!
        self.last_ttl = lifetime_secs;
        assert!(self.last_ttl <= MAX_LIFETIME_SECS, "invalid ticket lifetime {}", self.last_ttl);
    }
    pub fn close(&mut self) { self.closed = true; self.key = None; }
}
""",
        "fixed": r"""
pub struct TicketKey(u32);
const MAX_LIFETIME_SECS: u32 = 86400;
pub struct TicketStore {
    initialized: bool, closed: bool, key: Option<TicketKey>, last_ttl: u32,
}
impl TicketStore {
    pub fn new() -> Self { Self { initialized: false, closed: false, key: None, last_ttl: 0 } }
    pub fn init(&mut self) { if self.closed { return; } self.initialized = true; self.key = Some(TicketKey(7)); }
    pub fn store_ticket(&mut self, lifetime_secs: u32) -> Result<(), &'static str> {
        if self.closed || !self.initialized { return Err("closed"); }
        if lifetime_secs == 0 || lifetime_secs > MAX_LIFETIME_SECS { return Err("bad ttl"); }
        self.last_ttl = lifetime_secs;
        assert!(self.last_ttl <= MAX_LIFETIME_SECS);
        Ok(())
    }
    pub fn close(&mut self) { self.closed = true; self.key = None; }
}
""",
    },
    {
        "id": "DP-06-tower-874-ready-cache-stale",
        "origin": "tower-874 (ReadyCache 2-key promotion & eviction consistency)",
        "lang": "rust",
        "filename": "ready_cache.rs",
        "type": "ReadyCacheModel",
        "module": "ready_cache_model",
        "buggy": r"""
use std::collections::{HashMap, HashSet};
pub struct ReadyCacheModel {
    armed: bool, closed: bool,
    pending: HashSet<String>,
    ready: HashMap<String, u32>,
}
impl ReadyCacheModel {
    pub fn new() -> Self { Self { armed: false, closed: false, pending: HashSet::new(), ready: HashMap::new() } }
    pub fn arm(&mut self) { if self.closed { return; } self.armed = true; }
    pub fn push_pending(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        self.pending.insert(key);
    }
    pub fn promote(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        if self.pending.remove(&key) {
            self.ready.insert(key, 1);
        }
    }
    pub fn evict_ready(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        if self.ready.remove(&key).is_some() && !self.pending.is_empty() {
            // Bug: clears wrong set when pending has a second key!
            let stale = self.pending.iter().next().cloned();
            if let Some(sk) = stale {
                self.ready.insert(sk.clone(), 0);
                assert!(!self.pending.contains(&sk) || !self.ready.contains_key(&sk), "key `{sk}` in both pending and ready!");
            }
        }
    }
    pub fn close(&mut self) { self.closed = true; self.pending.clear(); self.ready.clear(); }
}
""",
        "fixed": r"""
use std::collections::{HashMap, HashSet};
pub struct ReadyCacheModel {
    armed: bool, closed: bool,
    pending: HashSet<String>,
    ready: HashMap<String, u32>,
}
impl ReadyCacheModel {
    pub fn new() -> Self { Self { armed: false, closed: false, pending: HashSet::new(), ready: HashMap::new() } }
    pub fn arm(&mut self) { if self.closed { return; } self.armed = true; }
    pub fn push_pending(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        self.ready.remove(&key);
        self.pending.insert(key);
    }
    pub fn promote(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        if self.pending.remove(&key) { self.ready.insert(key, 1); }
    }
    pub fn evict_ready(&mut self, key: String) {
        if self.closed || !self.armed || key.is_empty() { return; }
        self.ready.remove(&key);
        for k in &self.pending { assert!(!self.ready.contains_key(k)); }
    }
    pub fn close(&mut self) { self.closed = true; self.pending.clear(); self.ready.clear(); }
}
""",
    },
    {
        "id": "DP-07-tokio-8529-semaphore-permits",
        "origin": "tokio-8529 (semaphore permit accounting boundary)",
        "lang": "rust",
        "filename": "sem_permits.rs",
        "type": "PermitLedger",
        "module": "permit_ledger",
        "buggy": r"""
pub struct WaitQueue(u32);
const MAX_PERMITS: u32 = 1024;
pub struct PermitLedger {
    active: bool, closed: bool, waitq: Option<WaitQueue>, permits: u32,
}
impl PermitLedger {
    pub fn new() -> Self { Self { active: false, closed: false, waitq: None, permits: 0 } }
    pub fn activate(&mut self) { if self.closed { return; } self.active = true; self.waitq = Some(WaitQueue(1)); }
    pub fn add_permits(&mut self, n: u32) {
        if self.closed || !self.active || n == 0 { return; }
        self.permits = self.permits.saturating_add(n);
        assert!(self.permits <= MAX_PERMITS, "permit cap overflow: {}", self.permits);
    }
    pub fn close(&mut self) { self.closed = true; self.waitq = None; }
}
""",
        "fixed": r"""
pub struct WaitQueue(u32);
const MAX_PERMITS: u32 = 1024;
pub struct PermitLedger {
    active: bool, closed: bool, waitq: Option<WaitQueue>, permits: u32,
}
impl PermitLedger {
    pub fn new() -> Self { Self { active: false, closed: false, waitq: None, permits: 0 } }
    pub fn activate(&mut self) { if self.closed { return; } self.active = true; self.waitq = Some(WaitQueue(1)); }
    pub fn add_permits(&mut self, n: u32) -> Result<(), &'static str> {
        if self.closed || !self.active { return Err("closed"); }
        if n == 0 || n > MAX_PERMITS - self.permits { return Err("cap"); }
        self.permits += n;
        assert!(self.permits <= MAX_PERMITS);
        Ok(())
    }
    pub fn close(&mut self) { self.closed = true; self.waitq = None; }
}
""",
    },
    # -----------------------------------------------------------------------
    # TypeScript / JavaScript (3 data-plane ceiling classes)
    # -----------------------------------------------------------------------
    {
        "id": "DP-08-openai-node-2745-stream-quota",
        "origin": "openai-node-2745 (stream buffer/chunk quota boundary + @ilvm-invariant)",
        "lang": "javascript",
        "filename": "stream_quota.mjs",
        "type": "StreamQuota",
        "module": "stream_quota",
        "buggy": r"""
import assert from 'node:assert';
const MAX_CHUNKS = 4096;
// @ilvm-invariant INV_CLOSED_CLEAN "Closed stream must drop buffer": closed => !has_buffer
export class StreamQuota {
    constructor() { this.armed = false; this.closed = false; this.buffer = null; this.chunks = 0; }
    arm() { if (this.closed) return; this.armed = true; this.buffer = { ok: true }; }
    pushChunks(n) {
        if (this.closed || !this.armed || typeof n !== 'number' || n <= 0) return;
        this.chunks += n;
        assert.ok(this.chunks <= MAX_CHUNKS, `chunk overflow: ${this.chunks}`);
    }
    close() { this.closed = true; this.buffer = null; }
}
""",
        "fixed": r"""
import assert from 'node:assert';
const MAX_CHUNKS = 4096;
// @ilvm-invariant INV_CLOSED_CLEAN "Closed stream must drop buffer": closed => !has_buffer
export class StreamQuota {
    constructor() { this.armed = false; this.closed = false; this.buffer = null; this.chunks = 0; }
    arm() { if (this.closed) return; this.armed = true; this.buffer = { ok: true }; }
    pushChunks(n) {
        if (this.closed || !this.armed || typeof n !== 'number' || n <= 0) return;
        if (this.chunks + n > MAX_CHUNKS) throw new Error('quota');
        this.chunks += n;
        assert.ok(this.chunks <= MAX_CHUNKS);
    }
    close() { this.closed = true; this.buffer = null; }
}
""",
    },
    {
        "id": "DP-09-undici-6211-origin-pool-keys",
        "origin": "undici-6211 (2-origin client eviction consistency)",
        "lang": "javascript",
        "filename": "origin_pool.mjs",
        "type": "OriginPool",
        "module": "origin_pool",
        "buggy": r"""
import assert from 'node:assert';
export class OriginPool {
    constructor() { this.closed = false; this.clients = new Map(); this.keys = []; }
    connect(origin) {
        if (this.closed || typeof origin !== 'string' || origin.length === 0) return;
        if (!this.clients.has(origin)) { this.clients.set(origin, 1); this.keys.push(origin); }
    }
    dropOrigin(origin) {
        if (this.closed || typeof origin !== 'string' || origin.length === 0) return;
        if (this.clients.delete(origin)) {
            this.keys.pop();
            for (const k of this.keys) {
                assert.ok(this.clients.has(k), `stale origin ${k}`);
            }
        }
    }
    close() { this.closed = true; this.clients.clear(); this.keys = []; }
}
""",
        "fixed": r"""
import assert from 'node:assert';
export class OriginPool {
    constructor() { this.closed = false; this.clients = new Map(); this.keys = []; }
    connect(origin) {
        if (this.closed || typeof origin !== 'string' || origin.length === 0) return;
        if (!this.clients.has(origin)) { this.clients.set(origin, 1); this.keys.push(origin); }
    }
    dropOrigin(origin) {
        if (this.closed || typeof origin !== 'string' || origin.length === 0) return;
        if (this.clients.delete(origin)) {
            this.keys = this.keys.filter((k) => k !== origin);
            for (const k of this.keys) assert.ok(this.clients.has(k));
        }
    }
    close() { this.closed = true; this.clients.clear(); this.keys = []; }
}
""",
    },
    {
        "id": "DP-10-socketio-5540-polling-payload",
        "origin": "socketio-5540 (multi-step upgrade + payload threshold 16384)",
        "lang": "javascript",
        "filename": "polling_frame.mjs",
        "type": "PollingTransport",
        "module": "polling_transport",
        "buggy": r"""
import assert from 'node:assert';
const MAX_PAYLOAD = 16384;
export class PollingTransport {
    constructor() { this.upgraded = false; this.closed = false; this.req = null; this.bytes = 0; }
    open() { if (this.closed) return; this.req = { open: true }; }
    upgrade() { if (this.closed || !this.req) return; this.upgraded = true; }
    onPayload(size) {
        if (this.closed || !this.upgraded || typeof size !== 'number' || size <= 0) return;
        this.bytes += size;
        assert.ok(this.bytes <= MAX_PAYLOAD, `payload exceeded: ${this.bytes}`);
    }
    close() { this.closed = true; this.req = null; }
}
""",
        "fixed": r"""
import assert from 'node:assert';
const MAX_PAYLOAD = 16384;
export class PollingTransport {
    constructor() { this.upgraded = false; this.closed = false; this.req = null; this.bytes = 0; }
    open() { if (this.closed) return; this.req = { open: true }; }
    upgrade() { if (this.closed || !this.req) return; this.upgraded = true; }
    onPayload(size) {
        if (this.closed || !this.upgraded || typeof size !== 'number' || size <= 0) return;
        if (this.bytes + size > MAX_PAYLOAD) throw new Error('payload too large');
        this.bytes += size;
        assert.ok(this.bytes <= MAX_PAYLOAD);
    }
    close() { this.closed = true; this.req = null; }
}
""",
    },
    # -----------------------------------------------------------------------
    # Python (2 data-plane ceiling classes)
    # -----------------------------------------------------------------------
    {
        "id": "DP-11-mcp-py-batch-window",
        "origin": "mcp-py (multi-step session + MAX_BATCH=256 overflow)",
        "lang": "python",
        "filename": "mcp_batch.py",
        "type": "McpBatchQueue",
        "module": "mcp_batch_queue",
        "buggy": r"""
MAX_BATCH = 256
class McpBatchQueue:
    def __init__(self):
        self.authed = False
        self.ready = False
        self.closed = False
        self.stream = None
        self.pending = 0
    def auth(self):
        if self.closed: return
        self.authed = True
    def open(self):
        if self.closed or not self.authed: return
        self.ready = True
        self.stream = object()
    def enqueue(self, n: int):
        if self.closed or not self.ready or n <= 0: return
        self.pending += n
        assert self.pending <= MAX_BATCH, f"batch overflow: {self.pending}"
    def close(self):
        self.closed = True
        self.stream = None
""",
        "fixed": r"""
MAX_BATCH = 256
class McpBatchQueue:
    def __init__(self):
        self.authed = False
        self.ready = False
        self.closed = False
        self.stream = None
        self.pending = 0
    def auth(self):
        if self.closed: return
        self.authed = True
    def open(self):
        if self.closed or not self.authed: return
        self.ready = True
        self.stream = object()
    def enqueue(self, n: int):
        if self.closed or not self.ready or n <= 0: return
        if self.pending + n > MAX_BATCH: raise ValueError("batch cap")
        self.pending += n
        assert self.pending <= MAX_BATCH
    def close(self):
        self.closed = True
        self.stream = None
""",
    },
    {
        "id": "DP-12-aiohttp-py-header-keys",
        "origin": "aiohttp (2-distinct-key header index desync)",
        "lang": "python",
        "filename": "header_cache.py",
        "type": "HeaderCache",
        "module": "header_cache",
        "buggy": r"""
class HeaderCache:
    def __init__(self):
        self.closed = False
        self.entries = {}
        self.order = []
    def put(self, key: str):
        if self.closed or not key: return
        if key not in self.entries:
            self.entries[key] = 1
            self.order.append(key)
    def delete(self, key: str):
        if self.closed or not key: return
        if key in self.entries:
            del self.entries[key]
            self.order.pop()
            for k in self.order:
                assert k in self.entries, f"stale header key {k}"
    def close(self):
        self.closed = True
        self.entries.clear()
        self.order.clear()
""",
        "fixed": r"""
class HeaderCache:
    def __init__(self):
        self.closed = False
        self.entries = {}
        self.order = []
    def put(self, key: str):
        if self.closed or not key: return
        if key not in self.entries:
            self.entries[key] = 1
            self.order.append(key)
    def delete(self, key: str):
        if self.closed or not key: return
        if key in self.entries:
            del self.entries[key]
            self.order = [k for k in self.order if k != key]
            for k in self.order:
                assert k in self.entries
    def close(self):
        self.closed = True
        self.entries.clear()
        self.order.clear()
""",
    },
    # -----------------------------------------------------------------------
    # Go (1 data-plane ceiling class)
    # -----------------------------------------------------------------------
    {
        "id": "DP-13-k8s-go-credit-limiter",
        "origin": "k8s-go (multi-step arming + maxCredit=1000 boundary + multi-return)",
        "lang": "go",
        "filename": "limiter.go",
        "type": "CreditLimiter",
        "module": "credit_limiter",
        "buggy": r"""
package limiter

import "errors"

const maxCredit = 1000

type CreditLimiter struct {
	armed  bool
	closed bool
	res    *int
	credit int
}

func NewCreditLimiter() *CreditLimiter { return &CreditLimiter{} }
func (c *CreditLimiter) Arm() {
	if c.closed { return }
	c.armed = true
	v := 1
	c.res = &v
}
func (c *CreditLimiter) Grant(n int) (int, error) {
	if c.closed || !c.armed { return 0, errors.New("not armed") }
	if n <= 0 { return c.credit, nil }
	c.credit += n
	if c.credit > maxCredit { panic("credit limit exceeded") }
	return c.credit, nil
}
func (c *CreditLimiter) Close() { c.closed = true; c.res = nil }
""",
        "fixed": r"""
package limiter

import "errors"

const maxCredit = 1000

type CreditLimiter struct {
	armed  bool
	closed bool
	res    *int
	credit int
}

func NewCreditLimiter() *CreditLimiter { return &CreditLimiter{} }
func (c *CreditLimiter) Arm() {
	if c.closed { return }
	c.armed = true
	v := 1
	c.res = &v
}
func (c *CreditLimiter) Grant(n int) (int, error) {
	if c.closed || !c.armed { return 0, errors.New("not armed") }
	if n <= 0 || c.credit+n > maxCredit { return c.credit, errors.New("cap") }
	c.credit += n
	return c.credit, nil
}
func (c *CreditLimiter) Close() { c.closed = true; c.res = nil }
""",
    },
    # -----------------------------------------------------------------------
    # Java (1 data-plane ceiling class)
    # -----------------------------------------------------------------------
    {
        "id": "DP-14-java-pool-slot-cache",
        "origin": "java-pool (multi-step open + MAX_SLOTS=512 boundary)",
        "lang": "java",
        "filename": "SlotPool.java",
        "type": "SlotPool",
        "module": "slot_pool",
        "buggy": r"""
public class SlotPool {
    private static final int MAX_SLOTS = 512;
    private boolean opened = false;
    private boolean closed = false;
    private Object handle = null;
    private int used = 0;

    public SlotPool() {}
    public void open() {
        if (this.closed) return;
        this.opened = true;
        this.handle = new Object();
    }
    public void allocate(int n) {
        if (this.closed || !this.opened || n <= 0) return;
        this.used += n;
        assert this.used <= MAX_SLOTS : "slot overflow: " + this.used;
    }
    public void close() {
        this.closed = true;
        this.handle = null;
    }
}
""",
        "fixed": r"""
public class SlotPool {
    private static final int MAX_SLOTS = 512;
    private boolean opened = false;
    private boolean closed = false;
    private Object handle = null;
    private int used = 0;

    public SlotPool() {}
    public void open() {
        if (this.closed) return;
        this.opened = true;
        this.handle = new Object();
    }
    public void allocate(int n) {
        if (this.closed || !this.opened || n <= 0) return;
        if (this.used + n > MAX_SLOTS) throw new IllegalStateException("cap");
        this.used += n;
        assert this.used <= MAX_SLOTS;
    }
    public void close() {
        this.closed = true;
        this.handle = null;
    }
}
""",
    },
]


def parse_replay_line(stdout: str) -> dict:
    info = {
        "verdict": "UNKNOWN",
        "runs": 0,
        "states": 0,
        "targets_covered": 0,
        "targets_total": 0,
        "guided": None,
        "msg": "",
    }
    for line in stdout.splitlines():
        s = line.strip()
        if s.startswith("[REPLAY-VIOLATION]"):
            info["verdict"] = "VIOLATION"
            info["msg"] = s
        elif s.startswith("[REPLAY-OK]"):
            info["verdict"] = "OK"
            info["msg"] = s
        elif s.startswith("[REPLAY-ERROR]"):
            info["verdict"] = "ERROR"
            info["msg"] = s
        else:
            continue
        m_runs = re.search(r"runs=(\d+)", s)
        m_st = re.search(r"states=(\d+)", s)
        m_tgt = re.search(r"targets=(\d+)/(\d+)", s)
        m_g = re.search(r"guided=(\d+)", s)
        if m_runs:
            info["runs"] = int(m_runs.group(1))
        if m_st:
            info["states"] = int(m_st.group(1))
        if m_tgt:
            info["targets_covered"] = int(m_tgt.group(1))
            info["targets_total"] = int(m_tgt.group(2))
        if m_g:
            info["guided"] = int(m_g.group(1))
    return info


def run_case(
    ilvm_bin: Path,
    case: dict,
    variant: str,
    guided: bool,
    tmp_root: Path,
    verify_jsonl: bool = False,
) -> dict:
    case_dir = tmp_root / f"{case['id']}_{variant}_{'on' if guided else 'off'}"
    src_dir = case_dir / "src"
    out_dir = case_dir / "out"
    src_dir.mkdir(parents=True, exist_ok=True)
    src_file = src_dir / case["filename"]
    src_file.write_text(case[variant], encoding="utf-8")

    cmd = [
        str(ilvm_bin),
        "fsm-check",
        str(src_file),
        "--type",
        case["type"],
        "--emit-replay",
        str(out_dir),
        "--run-replay",
        *REPLAY_BUDGET,
    ]
    if not guided:
        cmd.append("--no-replay-guided")

    env = os.environ.copy()
    env["ILVM_REPLAY_GUIDED"] = "1" if guided else "0"

    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    ms = round((time.perf_counter() - t0) * 1000.0, 1)
    parsed = parse_replay_line(res.stdout)

    trace_check_ok = None
    trace_cov_ok = None
    deterministic_ok = None
    if verify_jsonl:
        spec_file = out_dir / f"{case['module']}.ilvm"
        jsonl_name = f"{case['module']}_failing.jsonl" if parsed["verdict"] == "VIOLATION" else f"{case['module']}_trace.jsonl"
        jsonl_file = out_dir / jsonl_name
        if spec_file.is_file() and jsonl_file.is_file():
            tc = subprocess.run(
                [str(ilvm_bin), "trace", "check", str(spec_file), str(jsonl_file)],
                capture_output=True,
                text=True,
            )
            trace_check_ok = tc.returncode == 0
            tcov = subprocess.run(
                [str(ilvm_bin), "trace", "cov", str(spec_file), str(jsonl_file)],
                capture_output=True,
                text=True,
            )
            trace_cov_ok = tcov.returncode == 0
            if variant == "buggy" and parsed["verdict"] == "VIOLATION":
                out_dir2 = case_dir / "out2"
                cmd2 = [
                    str(ilvm_bin),
                    "fsm-check",
                    str(src_file),
                    "--type",
                    case["type"],
                    "--emit-replay",
                    str(out_dir2),
                    "--run-replay",
                    *REPLAY_BUDGET,
                ]
                subprocess.run(cmd2, capture_output=True, text=True, env=env)
                jsonl_file2 = out_dir2 / jsonl_name
                if jsonl_file2.is_file():
                    deterministic_ok = jsonl_file.read_text(encoding="utf-8") == jsonl_file2.read_text(encoding="utf-8")
                else:
                    deterministic_ok = False

    return {
        "id": case["id"],
        "origin": case["origin"],
        "lang": case["lang"],
        "variant": variant,
        "guided": guided,
        "verdict": parsed["verdict"],
        "runs": parsed["runs"],
        "states": parsed["states"],
        "targets_covered": parsed["targets_covered"],
        "targets_total": parsed["targets_total"],
        "ms": ms,
        "trace_check_ok": trace_check_ok,
        "trace_cov_ok": trace_cov_ok,
        "deterministic_ok": deterministic_ok,
    }


def summarize_mode(buggy_rows: list[dict], fixed_rows: list[dict]) -> dict:
    tp = sum(1 for r in buggy_rows if r["verdict"] == "VIOLATION")
    fp = sum(1 for r in fixed_rows if r["verdict"] == "VIOLATION")
    errs = sum(1 for r in buggy_rows + fixed_rows if r["verdict"] not in ("VIOLATION", "OK"))
    n_pos = len(buggy_rows)
    n_neg = len(fixed_rows)
    rec = round(100.0 * tp / max(1, n_pos), 1)
    spec = round(100.0 * (n_neg - fp) / max(1, n_neg), 1)
    prec = round(100.0 * tp / max(1, tp + fp), 1) if (tp + fp) else 100.0
    bal = round(0.5 * (rec + spec), 1)
    avg_ms = round(sum(r["ms"] for r in buggy_rows) / max(1, n_pos), 1)
    avg_runs_tp = round(
        sum(r["runs"] for r in buggy_rows if r["verdict"] == "VIOLATION") / max(1, tp), 1
    ) if tp else None
    total_states = sum(r["states"] for r in buggy_rows)
    tc_pass = sum(1 for r in buggy_rows + fixed_rows if r["trace_check_ok"] is True)
    tc_total = sum(1 for r in buggy_rows + fixed_rows if r["trace_check_ok"] is not None)
    tcov_pass = sum(1 for r in buggy_rows + fixed_rows if r["trace_cov_ok"] is True)
    tcov_total = sum(1 for r in buggy_rows + fixed_rows if r["trace_cov_ok"] is not None)
    det_pass = sum(1 for r in buggy_rows if r["deterministic_ok"] is True)
    det_total = sum(1 for r in buggy_rows if r["deterministic_ok"] is not None)
    return {
        "tp": tp,
        "fp": fp,
        "errors": errs,
        "total_pos": n_pos,
        "total_neg": n_neg,
        "recall_pct": rec,
        "specificity_pct": spec,
        "precision_pct": prec,
        "balanced_accuracy_pct": bal,
        "avg_buggy_ms": avg_ms,
        "avg_runs_to_violation": avg_runs_tp,
        "total_discovered_states": total_states,
        "trace_check_valid": f"{tc_pass}/{tc_total}" if tc_total else None,
        "trace_cov_valid": f"{tcov_pass}/{tcov_total}" if tcov_total else None,
        "deterministic_seed_replay": f"{det_pass}/{det_total}" if det_total else None,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="ILVM Issue #7 Guided Replay OFF vs ON Ablation")
    parser.add_argument("--ilvm-bin", default=None)
    parser.add_argument("--out", default=str(ABLATION_OUT))
    args = parser.parse_args()

    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)
    t_start = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="ilvm_issue7_eval_") as tmp:
        tmp_root = Path(tmp)
        off_buggy = [run_case(ilvm_bin, c, "buggy", False, tmp_root, False) for c in CASES]
        off_fixed = [run_case(ilvm_bin, c, "fixed", False, tmp_root, False) for c in CASES]
        on_buggy = [run_case(ilvm_bin, c, "buggy", True, tmp_root, True) for c in CASES]
        on_fixed = [run_case(ilvm_bin, c, "fixed", True, tmp_root, True) for c in CASES]

    wall = round(time.perf_counter() - t_start, 2)
    off_sum = summarize_mode(off_buggy, off_fixed)
    on_sum = summarize_mode(on_buggy, on_fixed)

    commit = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    report = {
        "issue": 7,
        "title": "Control-Plane Guided Data-Plane Replay Bridge (OFF vs ON Ablation)",
        "commit": commit,
        "seed": SEED,
        "budget": {
            "replay_depth": 3,
            "replay_runs": 96,
            "replay_trials": 64,
            "replay_steps": 10,
        },
        "wall_seconds": wall,
        "summary": {
            "off_blind_replay": off_sum,
            "on_guided_replay": on_sum,
            "delta": {
                "tp": on_sum["tp"] - off_sum["tp"],
                "fp": on_sum["fp"] - off_sum["fp"],
                "recall_pct": round(on_sum["recall_pct"] - off_sum["recall_pct"], 1),
                "specificity_pct": round(on_sum["specificity_pct"] - off_sum["specificity_pct"], 1),
                "balanced_accuracy_pct": round(
                    on_sum["balanced_accuracy_pct"] - off_sum["balanced_accuracy_pct"], 1
                ),
            },
        },
        "cases": {
            "off_buggy": off_buggy,
            "off_fixed": off_fixed,
            "on_buggy": on_buggy,
            "on_fixed": on_fixed,
        },
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"=== ILVM ISSUE #7 GUIDED REPLAY ABLATION (wall={wall}s) ===")
    print(
        f"  OFF (Blind Replay) : TP={off_sum['tp']:2d}/{off_sum['total_pos']} ({off_sum['recall_pct']:5.1f}% Rec) | "
        f"FP={off_sum['fp']:2d}/{off_sum['total_neg']} ({off_sum['specificity_pct']:5.1f}% Spec) | "
        f"BalAcc={off_sum['balanced_accuracy_pct']:5.1f}% | avg={off_sum['avg_buggy_ms']}ms"
    )
    print(
        f"  ON  (Guided Replay): TP={on_sum['tp']:2d}/{on_sum['total_pos']} ({on_sum['recall_pct']:5.1f}% Rec) | "
        f"FP={on_sum['fp']:2d}/{on_sum['total_neg']} ({on_sum['specificity_pct']:5.1f}% Spec) | "
        f"BalAcc={on_sum['balanced_accuracy_pct']:5.1f}% | avg={on_sum['avg_buggy_ms']}ms | "
        f"avg_runs_to_bug={on_sum['avg_runs_to_violation']} | "
        f"trace_check={on_sum['trace_check_valid']} | trace_cov={on_sum['trace_cov_valid']} | det={on_sum['deterministic_seed_replay']}"
    )
    print()
    for ob, nb, nf in zip(off_buggy, on_buggy, on_fixed):
        print(
            f"  {nb['id']:36s} [{nb['lang']:10s}] OFF={ob['verdict']:9s} -> ON={nb['verdict']:9s} "
            f"(runs={nb['runs']:3d}, states={nb['states']:2d}, tc={nb['trace_check_ok']}, cov={nb['trace_cov_ok']}, det={nb['deterministic_ok']}, clean_fp={nf['verdict']})"
        )
    print(f"\nWrote ablation snapshot: {out_path}")


if __name__ == "__main__":
    main()
