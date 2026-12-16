import { writeFileSync } from 'node:fs';
const prefix = '0061736d0100000001060160017f017f0302010007050101660000';
const code = {
  ref: '0a0c010a00200020006c4101710b',
  opt: '0a0901070020004101710b',
  wrong: '0a0901070020004100710b',
  larger: '0a0d010b00200020006c410171010b',
};
for (const [name, suffix] of Object.entries(code)) {
  writeFileSync(new URL(`./${name}.wasm`, import.meta.url), Buffer.from(prefix + suffix, 'hex'));
}
