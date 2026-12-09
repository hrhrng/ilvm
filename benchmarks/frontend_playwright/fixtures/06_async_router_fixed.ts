// Case 6 (FIXED): Async browser router checks `ac.signal.aborted || destroyed` after `await` + `try/finally` cleanup.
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
    try {
      const loaded = await loader(ac.signal);
      if (ac.signal.aborted) return;
      activeRoute = loaded;
    } finally {
      if (controller === ac) {
        controller = null;
      }
    }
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
