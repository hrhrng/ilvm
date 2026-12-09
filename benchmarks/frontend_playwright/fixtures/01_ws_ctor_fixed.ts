// Case 1 (FIXED): Rolls back `connecting` in `catch` when synchronous `new WebSocket(url)` throws.
export class LiveWsClient {
  private connecting = false;
  private socket: WebSocket | null = null;
  private closed = false;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string): WebSocket | null {
    if (this.closed || this.connecting) return this.socket;
    this.connecting = true;
    try {
      this.socket = new WebSocket(url);
    } catch (err) {
      this.connecting = false;
      throw err;
    }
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
