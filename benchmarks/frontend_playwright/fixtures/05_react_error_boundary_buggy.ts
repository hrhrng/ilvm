// Case 5 (BUGGY): React 18 ErrorBoundary `reset()` clears `hasError` without clearing `lastError` -> torn recovery state!
const ReactLib = (globalThis as any).React;
const BaseComponent = ReactLib.Component;

interface BoundaryState {
  hasError: boolean;
  lastError: Error | null;
  retryTimer: number | null;
}

export class RecoveryBoundary extends BaseComponent {
  // @ilvm-invariant: haserror => has_lasterror
  // @ilvm-invariant: has_lasterror => haserror
  state: BoundaryState = {
    hasError: false,
    lastError: null as Error | null,
    retryTimer: null as number | null,
  };

  static getDerivedStateFromError(error: Error) {
    return { hasError: true, lastError: error };
  }

  scheduleRetry(): void {
    this.setState({
      retryTimer: window.setTimeout(() => this.reset(), 30),
    });
  }

  reset(): void {
    // BUG: forgets to clear `lastError` and `retryTimer`!
    this.setState({ hasError: false });
  }

  componentWillUnmount(): void {
    if (this.state.retryTimer !== null) {
      window.clearTimeout(this.state.retryTimer);
      this.setState({ retryTimer: null });
    }
  }

  render() {
    if (this.state.hasError) {
      return ReactLib.createElement("div", { id: "eb-fallback" }, `Error: ${this.state.lastError?.message ?? ""}`);
    }
    return ReactLib.createElement(
      "div",
      { id: "eb-ok", "data-stale-error": this.state.lastError ? this.state.lastError.message : "none" },
      this.props.children
    );
  }
}
