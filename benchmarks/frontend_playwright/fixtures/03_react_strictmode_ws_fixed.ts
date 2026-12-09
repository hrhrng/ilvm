// Case 3 (FIXED): React 18 <StrictMode> `useEffect` closes WebSocket in returned cleanup -> 0 leaked sockets!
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
    return () => {
      ws.close();
      wsRef.current = null;
    };
  }, [wsUrl]);

  return { lastMsg };
}

export function LiveTicker(props: { wsUrl: string }) {
  const { lastMsg } = useLiveTicker(props.wsUrl);
  return ReactLib.createElement("div", { id: "ticker-out" }, lastMsg ?? "waiting");
}
