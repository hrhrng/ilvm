# ILVM Repository Engineering & Bug-Verification Rules

## 1. Real-Runtime Verification Gate (No Eyeballing / No Unverified Bug Claims)

Static analysis (`ilvm fsm-scan --ast`), abstract model checking (`ilvm fsm-check`), and manual code inspection ONLY produce **bug candidates (suspects)** — NEVER "confirmed bugs".

Before labeling any finding in an external or internal codebase as a **confirmed bug** or recommending/filing an upstream Issue or PR, you MUST satisfy ALL of the following gates:

1. **Real-Runtime Execution (Mandatory)**:
   - **Frontend / Browser / UI Libraries** (React Hooks, Vue Composables, DOM, timers, IME, WebSocket, ErrorBoundary, routers, terminal emulators): MUST build or load the **real target library** and reproduce the failure in a **real browser** (e.g., real React/Vue app via dev server + `preview_*` / Playwright) AND run the project's native test suite. Never claim a frontend bug is confirmed based solely on static code reading or mocked unit-test assumptions.
   - **Backend / Systems Libraries** (Rust, Go, Java, Python, Node): MUST compile and execute a concrete reproducer against the real runtime (`--verify-repro` or native integration test).
2. **Legitimate Public-API Trigger**:
   - The reproduction MUST use legitimate public APIs and realistic user/runtime flows (e.g., browser-spec synchronous `new WebSocket(...)` throw, network abort, unmount/remount, ErrorBoundary retry).
   - Reject "static-analysis pedantry" that only triggers by calling private methods, mutating internal fields via mocks, or violating documented preconditions (e.g., passing out-of-contract negative arguments and catching to reuse a corrupted object).
3. **Upstream Duplicate, Contribution-Policy & Etiquette Gate (Mandatory — No Skipping)**:
   - Search upstream open and closed Issues/PRs for duplicates before drafting or filing.
   - **Read all upstream contribution rules BEFORE drafting or opening any Issue/PR**: inspect `CONTRIBUTING.md` / `.github/CONTRIBUTING.md`, `.github/ISSUE_TEMPLATE/*`, `.github/PULL_REQUEST_TEMPLATE.md`, and any AI/PR policy files.
   - **Respect Issue-first / assignment / linked-issue rules strictly**: if a repo requires opening an Issue, getting maintainer sign-off/assignment, or linking an Issue before a PR (e.g., for outside contributors or non-trivial behavioral changes), NEVER skip ahead and open a cold PR — file a clean Issue first (or stop if the repo only accepts production-incident issues).
   - **Never fabricate production workloads or user incidents**: be 100% honest about how a bug was reproduced (minimal local reproduction / code review). If a maintainer asks for real production workload reports only, respect that boundary and do not file synthetic issues.
   - Verify any proposed fix makes the **real reproduction** pass (red -> green) AND keeps the repository's existing test suite green (including lint/format/typecheck required by the target repo's `CONTRIBUTING.md`).
   - Write Issue/PR descriptions matching the repo's template and from the technical/user failure perspective (symptom, root cause, minimal real reproduction, minimal fix) — NEVER dump raw static-analyzer warnings or promote tools inside upstream Issues/PRs.
4. **Honest Status Labeling**:
   - Until real-runtime reproduction succeeds, explicitly label items as **"Candidate / Unverified (static analysis only)"**, never "Confirmed / Ready to file".

## 2. ILVM Workspace Core Guardrails

- `crates/ilvm-core`: strictly pure, zero I/O, zero external dependencies, `#![forbid(unsafe_code)]`.
- `crates/ilvm-scan`: `#![forbid(unsafe_code)]`, zero identifier wordlists (100% alpha-invariant on user identifiers; only standard language/Web/framework APIs are permitted).
- Preserve `INV-ILVM-24` byte-for-byte zero drift on `crates/ilvm-cli/src/cegar_verifier_v1/` and pass `ilvm ledger-check spec/invariants.md --root . --require-prefix INV-ILVM` + `ilvm fsm-scan crates/ilvm-core/src --purity-check`.
- Generated TypeScript core modules must have zero external imports and remain runnable directly under `node` (`--experimental-strip-types`).
