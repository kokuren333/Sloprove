"use strict";

const reasons = {
  bad_magic: "Check that this is an uncompressed .nes file with an iNES header.",
  nes2: "NES 2.0 uses a different header. Choose an iNES 1.0 file.",
  unsupported_flags: "Console or format flags in header byte 7 are outside this profile.",
  extended_header: "Bytes 8–15 must be zero. Extensions and ambiguous headers are excluded.",
  unsupported_mapper: "Only mapper 0 is supported.",
  trainer: "The header declares a 512-byte trainer. Trainers are unsupported.",
  four_screen: "Four-screen layouts are unsupported.",
  unsupported_prg: "The header must declare 16 or 32 KiB of PRG ROM.",
  unsupported_chr: "The header must declare zero or 8 KiB of CHR ROM.",
  truncated: "The header or declared payload is incomplete. Check your original file.",
  trailing_bytes: "The file continues past the declared payload. Extra data is unsupported.",
  read_error: "Could not read the header. Select a readable local file and try again."
};

const picker = document.querySelector("#rom");
const heading = document.querySelector("#status");
const message = document.querySelector("#message");
const table = document.querySelector("table");
const details = document.querySelector("details");
const count = new Intl.NumberFormat("en");

function segment(name, {offset, length}) {
  const row = table.tBodies[0].insertRow();
  const label = document.createElement("th");
  label.scope = "row";
  label.textContent = name;
  row.append(label);
  for (const n of [offset, offset + length, length]) row.insertCell().textContent = count.format(n);
}

let selection = 0;
async function show(file, source) {
  const current = ++selection;
  heading.dataset.status = "";
  heading.textContent = file ? "Reading header…" : "Ready to inspect";
  message.textContent = "";
  table.hidden = details.hidden = true;
  table.tBodies[0].replaceChildren();
  details.querySelector("pre").textContent = "";
  if (!file) return;

  const report = await inspectNESFile(file);
  // A slower read must never replace a newer choice.
  if (current !== selection) return;
  heading.dataset.status = report.status;
  const verdict = report.status === "accepted" ? "Accepted" : "Refused";
  heading.textContent = `${verdict} · ${source} · ${count.format(report.input_bytes)} bytes`;
  details.querySelector("pre").textContent = JSON.stringify(report, null, 2);
  details.hidden = false;
  if (report.status === "refused") {
    message.textContent = reasons[report.reason];
    return;
  }

  message.textContent = `Mapper ${report.mapper} · ${report.mirroring} mirroring · battery flag ${report.battery ? "on" : "off"}`;
  if (!report.chr.length) message.textContent += " · no CHR ROM";
  segment("Header", {offset: 0, length: 16});
  segment("PRG ROM", report.prg);
  segment("CHR ROM", report.chr);
  table.hidden = false;
}

function example(length) {
  picker.value = "";
  const bytes = new Uint8Array(length);
  bytes.set([0x4e, 0x45, 0x53, 0x1a, 1, 1]);
  return show(new Blob([bytes]), "example");
}

picker.addEventListener("change", () => show(picker.files[0], "local file"));
document.querySelector("#complete").addEventListener("click", () => example(24592));
document.querySelector("#short").addEventListener("click", () => example(24591));
if (typeof inspectNESFile === "function") {
  document.querySelector("fieldset").disabled = false;
  show(null);
} else {
  heading.textContent = "Keep inspect.js beside this page and reload.";
}
