"use strict";

// Run from the repository root with node product/nes/smoke.js.
const assert = require("node:assert/strict");
const {readFileSync} = require("node:fs");
const vm = require("node:vm");
const {inspectNES, inspectNESFile} = require("./inspect.js");

const fixture = new Uint8Array(24592);
fixture.set(Buffer.from("4e45531a010100000000000000000000", "hex"));
const schema = "nes-layout-v1";
let accepted = 0;
let refused = 0;

async function check(bytes, expected) {
  const original = bytes.slice();
  assert.deepEqual(inspectNES(bytes), expected);
  assert.deepEqual(bytes, original);
  assert.deepEqual(await inspectNESFile(new Blob([bytes])), expected);
  if (expected.status === "accepted") accepted++;
  else refused++;
}

function reject(bytes, reason) {
  return check(bytes, {schema, status: "refused", input_bytes: bytes.length, reason});
}

// Exercise the classic scripts and real change handler with Node Files.
// The DOM stand-in cannot check browser permissions, rendering or the native dialog.
async function checkPage() {
  const nodes = {};
  const document = {
    createElement() { return {}; },
    querySelector(selector) {
      return nodes[selector] ??= {
        dataset: {}, querySelector: document.querySelector,
        addEventListener(name, handler) { this[name] = handler; }
      };
    }
  };
  const rows = [];
  document.querySelector("table").tBodies = [{
    replaceChildren() { rows.length = 0; },
    insertRow() {
      const cells = [];
      rows.push(cells);
      return {
        append(cell) { cells.push(cell); },
        insertCell() { const cell = {}; cells.push(cell); return cell; }
      };
    }
  }];
  const page = vm.createContext({document, Blob});
  for (const name of ["inspect.js", "page.js"]) {
    vm.runInContext(readFileSync(__dirname + "/" + name, "utf8"), page, {filename: name});
  }
  const picker = nodes["#rom"];
  const report = () => JSON.parse(nodes.pre.textContent);
  function select(bytes) {
    picker.files = [new File([bytes], "fixture.nes")];
    return picker.change();
  }
  assert.equal(nodes.fieldset.disabled, false);
  await select(fixture);
  assert.deepEqual(report(), inspectNES(fixture));
  assert.equal(nodes.table.hidden, false);
  assert.deepEqual(rows[2].map(cell => cell.textContent), ["CHR ROM", "16,400", "24,592", "8,192"]);
  await select(fixture.subarray(0, 24591));
  assert.equal(report().reason, "truncated");
  assert.equal(nodes.table.hidden, true);
  assert.equal(rows.length, 0);
  const other = fixture.slice();
  other[6] = 0x10;
  await select(other);
  assert.equal(report().reason, "unsupported_mapper");
  assert.match(nodes["#message"].textContent, /mapper 0/);

  let finish;
  const pending = new Promise(resolve => { finish = resolve; });
  picker.files = [{size: fixture.length, slice: () => ({arrayBuffer: () => pending})}];
  const slow = picker.change();
  await nodes["#short"].click();
  finish(fixture.slice(0, 16).buffer);
  await slow;
  assert.deepEqual(report(), inspectNES(fixture.subarray(0, 24591)));
  await nodes["#complete"].click();
  assert.deepEqual(report(), inspectNES(fixture));
}

async function run() {
  // Independent byte positions, including an empty CHR range at EOF.
  for (const [p, c, total, chrStart] of [
    [1, 1, 24592, 16400], [1, 0, 16400, 16400],
    [2, 1, 40976, 32784], [2, 0, 32784, 32784]
  ]) {
    for (const flags of [0, 1, 2, 3]) {
      const storage = new Uint8Array(total + 2);
      const bytes = storage.subarray(1, total + 1);
      bytes.set(fixture.subarray(0, 16));
      bytes.set([p, c, flags], 4);
      if (flags) bytes.fill(0xff, 16);
      await check(bytes, {
        schema, status: "accepted", input_bytes: total, mapper: 0,
        mirroring: [1, 3].includes(flags) ? "vertical" : "horizontal",
        battery: flags >= 2,
        prg: {offset: 16, length: chrStart - 16},
        chr: {offset: chrStart, length: total - chrStart}
      });
      await reject(bytes.subarray(0, total - 1), "truncated");
      await reject(storage.subarray(1), "trailing_bytes");
    }
  }

  for (const length of [0, 3, 15, 16, 16399, 16400]) {
    await reject(fixture.subarray(0, length), "truncated");
  }
  for (const [index, value, reason] of [
    [0, 0, "bad_magic"], [1, 0, "bad_magic"], [2, 0, "bad_magic"], [3, 0, "bad_magic"],
    [4, 0, "unsupported_prg"], [4, 3, "unsupported_prg"], [5, 2, "unsupported_chr"],
    [6, 4, "trainer"], [6, 8, "four_screen"], [6, 0x10, "unsupported_mapper"],
    [7, 0x10, "unsupported_mapper"], [7, 8, "nes2"], [7, 0x89, "nes2"],
    [7, 1, "unsupported_flags"], [7, 2, "unsupported_flags"],
    [7, 4, "unsupported_flags"], [7, 12, "unsupported_flags"]
  ]) {
    const bytes = fixture.slice();
    bytes[index] = value;
    await reject(bytes, reason);
  }
  for (let index = 8; index < 16; index++) {
    const bytes = fixture.slice();
    bytes[index] = 1;
    await reject(bytes, "extended_header");
  }

  // Only a header read is allowed, even for a very large selection.
  const size = 2 ** 33 + 24592;
  const large = await inspectNESFile({
    size,
    slice(start, end) {
      assert.deepEqual([start, end], [0, 16]);
      return new Blob([fixture.subarray(start, end)]);
    }
  });
  assert.deepEqual(large, {schema, status: "refused", input_bytes: size, reason: "trailing_bytes"});
  for (const slice of [() => new Blob([]), () => { throw new Error("unreadable"); }]) {
    assert.deepEqual(await inspectNESFile({size, slice}),
      {schema, status: "refused", input_bytes: size, reason: "read_error"});
  }
  assert.throws(() => inspectNES(fixture.buffer), TypeError);
  await checkPage();
  console.log(`PASS NES — ${accepted} accepted, ${refused} refused via bytes and Blob, bounded reads, errors and page handlers checked`);
}

run().catch(error => {
  console.error(error);
  process.exitCode = 1;
});
