"use strict";

// Classic script for file:// pages, also usable from Node without a build.
(function (api) {
  const headerBytes = 16;

  function refuse(input_bytes, reason) {
    return {schema: "nes-layout-v1", status: "refused", input_bytes, reason};
  }

  function layout(header, size) {
    const reject = reason => refuse(size, reason);
    if (header.length < headerBytes) return reject("truncated");
    if (header[0] !== 0x4e || header[1] !== 0x45 ||
        header[2] !== 0x53 || header[3] !== 0x1a) return reject("bad_magic");

    const [prgBanks, chrBanks, flags6, flags7] = header.subarray(4, 8);
    if ((flags7 & 0x0c) === 0x08) return reject("nes2");
    if (flags7 & 0x0f) return reject("unsupported_flags");
    if (header.subarray(8, 16).some(byte => byte !== 0)) return reject("extended_header");
    const mapper = (flags7 & 0xf0) | (flags6 >> 4);
    if (mapper !== 0) return reject("unsupported_mapper");
    if (flags6 & 4) return reject("trainer");
    if (flags6 & 8) return reject("four_screen");
    if (prgBanks !== 1 && prgBanks !== 2) return reject("unsupported_prg");
    if (chrBanks > 1) return reject("unsupported_chr");

    const prg = {offset: headerBytes, length: prgBanks * 16384};
    const chr = {offset: prg.offset + prg.length, length: chrBanks * 8192};
    const end = chr.offset + chr.length;
    if (size < end) return reject("truncated");
    if (size > end) return reject("trailing_bytes");
    return {
      schema: "nes-layout-v1", status: "accepted", input_bytes: size, mapper,
      mirroring: flags6 & 1 ? "vertical" : "horizontal",
      battery: Boolean(flags6 & 2), prg, chr
    };
  }

  api.inspectNES = function (bytes) {
    if (!(bytes instanceof Uint8Array)) throw new TypeError("Expected a Uint8Array");
    return layout(bytes.subarray(0, headerBytes), bytes.length);
  };

  api.inspectNESFile = async function (file) {
    const size = file.size;
    let buffer;
    try {
      buffer = await file.slice(0, headerBytes).arrayBuffer();
    } catch {
      return refuse(size, "read_error");
    }
    if (buffer.byteLength !== Math.min(size, headerBytes)) return refuse(size, "read_error");
    return layout(new Uint8Array(buffer), size);
  };
})(typeof module === "object" ? module.exports : globalThis);
