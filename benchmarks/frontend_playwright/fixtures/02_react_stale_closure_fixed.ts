// Case 2 (FIXED): React 18 `useEffect` cleanup toggles cancellation flag checked after `await`.
const ReactLib = (globalThis as any).React;
const { useState, useEffect } = ReactLib;

export function useProfileLoader(profileId: string, delayMs: number) {
  const [data, setData] = useState<string | null>(null);
  const [loading, setLoading] = useState(false);

  useEffect(() => {
    let active = true;
    setLoading(true);
    (async () => {
      const res = await fetch(`/api/profile?id=${encodeURIComponent(profileId)}&delay=${delayMs}`);
      const text = await res.text();
      if (!active) return;
      setData(text);
      setLoading(false);
    })();
    return () => {
      active = false;
    };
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
