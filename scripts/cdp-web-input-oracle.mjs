// Test oracle: derive the expected displayed position from native test inputs,
// independent of the page, its self-check, and the observed positions.
const CONFIGS = new Map([
  ['100-2', Object.freeze({ min: 0, max: 100, step: 2 })],
  ['152-1', Object.freeze({ min: 0, max: 152, step: 1 })],
]);
const DIRECTION = new Map([['btnL', -1], ['btnR', 1], ['btnBoth', 0]]);

export function parseConfig(name) {
  if (!CONFIGS.has(name)) throw new Error(`unknown config ${name}; expected 100-2 or 152-1`);
  return CONFIGS.get(name);
}

function verifyTick(name, index, btn, x, observed) {
  if (observed?.btn !== btn || observed?.x !== x) {
    throw new Error(`${name} ${index}: expected ${btn} at x=${x}; got ` +
      `${observed?.btn} at x=${observed?.x}`);
  }
}

export async function observeCase(config, name, steps, clickBtn) {
  let x = config.min;
  verifyTick(name, 'reset', 'btnReset', x, await clickBtn('btnReset'));
  const ticks = [];
  for (const [i, btn] of steps.entries()) {
    if (!DIRECTION.has(btn)) throw new Error(`${name} tick ${i + 1}: unknown button ${btn}`);
    x = Math.max(config.min, Math.min(config.max, x + config.step * DIRECTION.get(btn)));
    const observed = await clickBtn(btn);
    verifyTick(name, `tick ${i + 1}`, btn, x, observed);
    ticks.push(observed);
  }
  return { event: 'case', name, steps, final_x: ticks.length ? x : null, ticks };
}
