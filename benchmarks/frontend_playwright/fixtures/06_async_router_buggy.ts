// Case 6 (BUGGY): Async browser router forgets post-await `ac.signal.aborted` / `destroyed` guard & `try/finally`.
export interface RouteView {
  path: string;
}

export function createBrowserRouter() {
  let controller: AbortController | null = null;
  let activeRoute: RouteView | null = null;
  let destroyed = false;

  // @ilvm-invariant: destroyed => !has_activeroute
  async function navigate(path: string, loader: (s: AbortSignal) => Promise<RouteView>) {
    if (destroyed) return;
    controller?.abort();
    const ac = new AbortController();
    controller = ac;
    const loaded = await loader(ac.signal);
    // BUG: no `if (ac.signal.aborted || destroyed) return;` and no `try/finally` rollback!
    activeRoute = loaded;
    controller = null;
  }

  function destroy() {
    destroyed = true;
    controller?.abort();
    controller = null;
    activeRoute = null;
  }

  function snapshot() {
    return { activeRoute, destroyed, hasController: controller !== null };
  }

  return { navigate, destroy, snapshot };
}
