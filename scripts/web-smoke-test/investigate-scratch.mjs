import { chromium } from 'playwright';

const [, , BASE, CHAPTER, EXERCISE_NAME, SOLUTION_JSON] = process.argv;
const { readFileSync } = await import('node:fs');
const data = JSON.parse(readFileSync(SOLUTION_JSON, 'utf8'));
const exercise = data.exercises.find((e) => e.name === EXERCISE_NAME);

const browser = await chromium.launch();
const page = await browser.newPage();

await page.addInitScript(() => {
  const OrigWorker = window.Worker;
  window.Worker = new Proxy(OrigWorker, {
    construct(target, args) {
      const w = new target(...args);
      const realAdd = w.addEventListener.bind(w);
      w.addEventListener = (type, listener, opts) => {
        if (type === 'message') {
          const wrapped = (e) => {
            try {
              const d = e.data;
              const msgs = d?.result?.messages || d?.messages;
              if (msgs) console.log('[FULL ANSWER]', JSON.stringify(msgs));
            } catch {}
            return listener(e);
          };
          return realAdd(type, wrapped, opts);
        }
        return realAdd(type, listener, opts);
      };
      Object.defineProperty(w, 'onmessage', { set(fn) { w.addEventListener('message', fn); } });
      return w;
    },
  });
});

page.on('console', (msg) => {
  const t = msg.text();
  if (t.startsWith('[FULL ANSWER]') || t.includes('[sfl-lean]')) console.log(t);
});
page.on('pageerror', (err) => console.log('[pageerror]', err));

await page.goto(`${BASE}/${CHAPTER}/`, { waitUntil: 'load' });

const box = page.locator('.exercise').filter({ has: page.locator('.exercise-name', { hasText: EXERCISE_NAME }) }).first();
await box.waitFor({ state: 'visible', timeout: 15000 });
await box.locator('button.sfl-try').first().click();
const textarea = box.locator('textarea.sfl-input');
await textarea.waitFor({ state: 'visible', timeout: 15000 });

const TERMINAL_RE = /^(✓|No errors|Not finished yet:|\d+ errors?$|\d+ error,|Lean could not check this\.)/;
async function waitDone(timeoutMs) {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    const status = await box.locator('.sfl-status').first().textContent().catch(() => null);
    if (status && TERMINAL_RE.test(status)) return status;
    await new Promise((r) => setTimeout(r, 300));
  }
  throw new Error('timed out');
}
console.log('=== waiting for initial (sorry) check ===');
await waitDone(240000);

console.log('=== typing real solution ===');
await textarea.fill(exercise.code);
await textarea.press('Control+Enter');
await new Promise((r) => setTimeout(r, 500));
const status = await waitDone(60000);
console.log('FINAL STATUS:', status);

await browser.close();
