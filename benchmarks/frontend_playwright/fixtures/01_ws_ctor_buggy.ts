// Case 1 (BUGGY): Synchronous WHATWG `new WebSocket(url)` throw leaves `connecting = true` wedged.
export class LiveWsClient {
  private connecting = false;
  private socket: WebSocket | null = null;
  private closed = false;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string): WebSocket | null {
    if (this.closed || this.connecting) return this.socket;
    this.connecting = true;
    // BUG: WHATWG WebSocket throws synchronously on invalid URL before assignment completes!
    this.socket = new WebSocket(url);
    return this.socket;
  }

  close(): void {
    this.closed = true;
    this.socket?.close();
    this.socket = null;
    this.connecting = false;
  }

  isConnecting(): boolean {
    return this.connecting;
  }

  hasSocket(): boolean {
    return this.socket !== null;
  }
}
