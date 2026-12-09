// Case 3 (BUGGY): React 18 <StrictMode> `useEffect` opens `new WebSocket` without cleanup -> leaks 2 sockets!
const ReactLib = (globalThis as any).React;
const { useState, useEffect, useRef } = ReactLib;

export function useLiveTicker(wsUrl: string) {
  const [lastMsg, setLastMsg] = useState<string | null>(null);
  const wsRef = useRef<WebSocket | null>(null);

  useEffect(() => {
    const ws = new WebSocket(wsUrl);
    wsRef.current = ws;
    ws.onmessage = (ev: MessageEvent) => {
      setLastMsg(String(ev.data));
    };
    // BUG: no cleanup returned -> React StrictMode mount/unmount/mount leaks open WebSockets!
  }, [wsUrl]);

  return { lastMsg };
}

export function LiveTicker(props: { wsUrl: string }) {
  const { lastMsg } = useLiveTicker(props.wsUrl);
  return ReactLib.createElement("div", { id: "ticker-out" }, lastMsg ?? "waiting");
}
