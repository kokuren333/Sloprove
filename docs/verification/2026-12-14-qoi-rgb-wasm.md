# QOI: RGB-specialized WebAssembly verification record

Date: 2026-12-14. This is a manual proof-of-concept for specialization from an input contract, not a Sloprove build, compiler feature, Lean proof, or browser benchmark.

## Source and method

- Upstream MIT-licensed [QOI reference encoder](https://github.com/phoboslab/qoi/blob/ffb2d2cb74a1de60819b21b939f7209aa53e91c1/qoi.h), revision `ffb2d2cb74a1de60819b21b939f7209aa53e91c1`. Reference header SHA-256: `7de6fca1a285b1c20d38f2723dec8b774eb9f144edb9710800a95feeea09375a`.
- All three variants used Clang/LLD 19.1.7, `wasm32 -O3 -mbulk-memory`, no entry point, stripped output, the same exports and 64 KiB stack. No Wasm imports. Timings used Node.js 24.24.0 / V8 13.6 on Linux x86-64 (AMD EPYC 9V74).
- The input entry checks dimensions, area at most 1,048,576 pixels, colorspace, channel count, and declared byte length. The caller must supply the declared bytes. A QOI file header alone does not establish a raw RGB input contract; this applies to encoding, not decoding.
- **Generic:** unchanged upstream encoder, RGB and RGBA. **Guarded:** accepts only raw RGB, passes channels=3 in the descriptor, and uses unchanged upstream encoder code. **Specialized:** same RGB guard, then specializes the reference encoder by substituting literal 3 for its seven descriptor channel reads solely in the encoder. This lets the C compiler eliminate unreachable work.

## Results

| Build | Wasm bytes | gzip bytes |
|---|---:|---:|
| Generic | 1420 | 812 |
| Guarded | 1417 | 806 |
| Specialized | 1226 | 751 |

The specialized Wasm was 13.7% smaller than generic and 13.5% smaller than guarded. All three produced byte-identical output on 271 deterministic RGB fixtures; a separately implemented decoder reproduced the original input. The generic build also accepted and round-tripped varied-alpha RGBA; both RGB-only builds rejected RGBA by design. The 37 rejection checks include the two RGB-only rejections of otherwise valid RGBA input. The builds do **not** have the same admission domain: byte-for-byte comparison is on the common RGB domain.

Five synthetic 512 × 512 RGB images were timed in two processes. Each run used 25 warm-up calls per workload and build, then 18 paired rounds of 15 calls each, with all six build orders used equally. Figures are the range of median paired generic/specialized time ratios across the two runs. Initialization and host copies are excluded.

| Workload | Generic time / specialized time |
|---|---:|
| Flat color | 1.34–1.36× |
| Runs | 1.30–1.34× |
| Ramp | 1.09–1.15× |
| Seeded noise | 0.92–0.94× |
| Palette | 1.28–1.29× |

Noise ran slower despite the smaller binary. These are results from one environment and synthetic inputs, not a portable performance claim.

## Interpretation and limitations

The guarded control shows that restricting the interface alone did not produce most of the size reduction in this build. The optimization became effective when the checked condition was made explicit inside the encoder. A Sloprove follow-up would carry such a condition into Wasm generation and prove that the transformation preserves outputs on the admitted domain; it could use a generic path or reject inputs outside that domain as specified. The checks above are not a proof of C-to-Wasm translation or of all admissible RGB inputs. Sloprove source and CI were not changed, no Sloprove gate was rerun for this external experiment, and no benchmark binaries are committed here.

Artifact SHA-256 values:

- Generic: `a74a75a260095c2c17d01fb91e41552777dab7874fc89b6f5822103c8972588f`
- Guarded: `40f0823629c416b953b0c2f24a1b4430b122502238ac44e41d8de45f420688f0`
- Specialized: `cb5cdb993f22298e1eab8ee67605c4b2df484ba2fc0adb67bf995e82955881d6`

[QOI format specification](https://qoiformat.org/qoi-specification.pdf) · [Sloprove discussion #20](https://geistrank.slophilia.com/t/34#p20)
