// Case 4 (BUGGY): Vue 3 composable arms `window.setInterval` inside `watchEffect` without `onScopeDispose`.
const VueLib = (globalThis as any).Vue;
const { ref, watchEffect } = VueLib;

export function useHeartbeatPoller(onTick: () => void) {
  const running = ref(false);
  const timer = ref<number | null>(null);

  const stop = () => {
    if (timer.value !== null) {
      window.clearInterval(timer.value);
      timer.value = null;
    }
    running.value = false;
  };

  const start = () => {
    if (timer.value !== null) return;
    running.value = true;
    timer.value = window.setInterval(() => {
      onTick();
    }, 20);
  };

  // BUG: watchEffect starts a repeating timer, but no onScopeDispose / onWatcherCleanup stops it when scope disposes!
  watchEffect(() => {
    start();
  });

  return { running, start, stop };
}
