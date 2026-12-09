// Case 4 (FIXED): Vue 3 composable registers `onScopeDispose(() => stop())` so scope teardown clears timer.
const VueLib = (globalThis as any).Vue;
const { ref, watchEffect, onScopeDispose } = VueLib;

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

  watchEffect(() => {
    start();
  });

  onScopeDispose(() => {
    stop();
  });

  return { running, start, stop };
}
