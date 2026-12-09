// Case 2 (BUGGY): React 18 `useEffect` inner async IIFE overwrites state with stale fetch response.
const ReactLib = (globalThis as any).React;
const { useState, useEffect } = ReactLib;

export function useProfileLoader(profileId: string, delayMs: number) {
  const [data, setData] = useState<string | null>(null);
  const [loading, setLoading] = useState(false);

  useEffect(() => {
    setLoading(true);
    (async () => {
      const res = await fetch(`/api/profile?id=${encodeURIComponent(profileId)}&delay=${delayMs}`);
      const text = await res.text();
      // BUG: no cancellation guard after `await` — slow prior response clobbers newer selection!
      setData(text);
      setLoading(false);
    })();
  }, [profileId, delayMs]);

  return { data, loading };
}

export function ProfileViewer(props: { profileId: string; delayMs: number }) {
  const { data, loading } = useProfileLoader(props.profileId, props.delayMs);
  return ReactLib.createElement(
    "div",
    { id: "profile-out", "data-loading": String(loading) },
    data ?? "empty"
  );
}
