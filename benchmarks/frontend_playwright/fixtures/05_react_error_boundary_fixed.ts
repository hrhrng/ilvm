// Case 5 (FIXED): React 18 ErrorBoundary `reset()` atomically clears `hasError`, `lastError`, and `retryTimer`.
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
    if (this.state.retryTimer !== null) {
      window.clearTimeout(this.state.retryTimer);
    }
    this.setState({ hasError: false, lastError: null, retryTimer: null });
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
