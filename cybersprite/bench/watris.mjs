// Run only the four pinned fixtures in a synchronous, time-limited child.
import { createHash } from 'node:crypto';
import { check, compare, host, load, requireFresh } from './watris-host.mjs';

const active = [
  64, 129, 1, 129, 1, 129, 1, 129, 64, 129, 1, 129, 64, 33, 129, 33,
  1, 33, 1, 33, 129, 33, 1, 33, 129, 17, 1, 17, 129, 33, 1, 33, 129,
  33, 1, 33, 1, 33, 129, 17, 129, 17, 1, 17, 1, 17, 129,
  ...Array(49).fill(1),
];

function instantiate(module, dirty = false) {
  const h = host();
  if (dirty) h.ram[6800] = 1;
  else requireFresh(h.ram);
  const game = new WebAssembly.Instance(module, { env: h.env }).exports;
  return { h, game };
}

function difference(a, b) {
  return a.reduce((n, byte, i) => n + Number(byte !== b[i]), 0);
}

function trace(files, inputs) {
  const runs = files.map(file => instantiate(file.module));
  const ref = runs[0].h;
  const memory = createHash('sha256');
  const calls = createHash('sha256');
  const counts = { blit: 0, rect: 0, text: 0, tone: 0, diskr: 0, diskw: 0 };
  let checkpoints = 0;
  function checkpoint() {
    for (const { h } of runs.slice(1)) compare(ref, h);
    memory.update(ref.ram);
    calls.update(JSON.stringify(ref.calls) + '\n');
    for (const [name] of ref.calls) counts[name]++;
    for (const { h } of runs) h.calls.length = 0;
    checkpoints++;
  }

  checkpoint();
  for (const { game } of runs) game.start();
  check(ref.calls.some(([name, , n]) => name === 'diskr' && n === 4), 'missing disk read');
  checkpoint();
  // Only the original zero segment, excluding all host registers and stack.
  const state = ref.ram.subarray(6800, 7072);
  const initial = Buffer.from(state);
  for (const pad of inputs) {
    for (const { h, game } of runs) {
      h.ram[0x16] = pad;
      game.update();
    }
    checkpoint();
  }
  const changed = difference(initial, state);
  check(changed > 0 && counts.blit && counts.rect && counts.text, 'inactive trace');
  return {
    frames: inputs.length, checkpoints,
    input_sha256: createHash('sha256').update(Buffer.from(inputs)).digest('hex'),
    memory_sha256: memory.digest('hex'), calls_sha256: calls.digest('hex'), counts,
    changed_state_bytes: changed,
    final_disk_u32: ref.disk.readUInt32LE(),
    board: Buffer.from(ref.ram.subarray(6832, 7032)),
  };
}

function replay(dir) {
  const files = load(dir);
  const [original, pilot, normal, binaryen] = files.map(f => f.info);
  check(active.length === 96 && !active.includes(0), 'invalid schedule');
  const { board: idleBoard, ...idle } = trace(files, Array(active.length).fill(0));
  const { board: playedBoard, ...played } = trace(files, active);
  const boardBytes = difference(idleBoard, playedBoard);
  check(boardBytes > 0 && played.counts.tone && played.counts.diskw &&
    played.final_disk_u32 === 40 && idle.final_disk_u32 === 1, 'missing game effects');

  // Negative control only. Never start or update a nonfresh instance.
  const dirty = files.map(({ module }) => instantiate(module, true).h.ram[6800]);
  check(dirty.join() === '0,1,0,1', 'unexpected dirty memory result');
  return {
    schema: 'sloprove-wasm-v1', workload: 'watris', pass: 'elide-zero-active-v1',
    input_sha256: original.sha256, output_sha256: pilot.sha256,
    input_bytes: original.bytes, output_bytes: pilot.bytes,
    assumptions: { fresh_zero: true },
    binaryen_oz: { normal, zero_filled_memory: binaryen },
    checks: {
      all_four_equal: true, idle, active: played, differing_final_board_bytes: boardBytes,
      dirty_byte_6800: Object.fromEntries(files.map(({ name }, i) => [name, dirty[i]])),
    },
    proof_scope: 'Empirical pinned replay only. No Lean proof, rendering, playback or timing.',
  };
}

check(process.argv.length === 3 && process.argv[2] === '--fresh-zero', 'expected --fresh-zero');
console.log(JSON.stringify(replay(process.env.SLOPROVE_WASM_FIXTURES), null, 2));
