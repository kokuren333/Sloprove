# OSS Game Bench

## Check the public Stockfish sample

From the repository root, use Python 3 with its standard library. Tested
on Python 3.14.4. No engine, network files or external packages are
required for this offline parser.

```sh
python3 -B cybersprite/bench/stockfish.py < cybersprite/bench/synthetic.json
```

The [synthetic sample](synthetic.json) contains the complete position
strings. Expect one `sloprove-bench-v1` report for `stockfish-perft-v1`
with `status=fixture`, `correct=true`, the following ordered counts and
empty `metrics`. Counts describe legal move sequences at a given depth.

| Standard chess position | Depth | Nodes |
| --- | ---: | ---: |
| Start | 7 | 3,195,901,860 |
| Kiwipete | 5 | 193,690,690 |
| Rook endgame | 7 | 178,633,661 |

To report that no engine ran, use the explicit skip record.

```sh
printf '%s' '{"source":"unavailable"}' | python3 -B cybersprite/bench/stockfish.py
```

## Input contract

Supply one UTF-8 JSON object on stdin, at most 4,096 bytes including
whitespace. The parser reads at most 4,097 bytes. Use the exact keys and
types in the sample, with no duplicates or extra fields. A recorded
summary uses `source` set to `recorded`. This is a provenance declaration.
The parser cannot authenticate it or the executable.

For an external capture use a single Stockfish 17.1 session. Record
`engine` from the UCI `id name` value, request `Threads` 1 and
`UCI_Chess960` false and keep them fixed. For each case, preserve the
argument to `position` literally, including the four-field FENs, and
the integer depth from `go perft`. Keep exactly one complete
[`Nodes searched:` summary](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/uci.cpp)
per case, removing only the line terminator. Use one space before a
canonical unsigned 64-bit ASCII decimal. Exclude move breakdowns and
diagnostics. A collector must reject missing or multiple summaries before
normalization and record a clean exit after `quit`. The parser checks
only what remains in the supplied record.

| Input | Exit | Status | Correct |
| --- | ---: | --- | --- |
| All three totals match | 0 | fixture | true |
| Only the explicit skip record | 0 | skipped | null |
| Well-formed record with wrong total | 1 | failed | false |
| Empty, incomplete, wrong settings, abnormal exit or malformed | 2 | failed | null |

Only success includes case results. Failure indices are zero-based.
Recorded summaries also stay at fixture status. No engine is launched,
no timing is collected and no L0–L4 transformation is supported.

## Prerequisites and provenance

- **External execution** requires a separately installed
  [Stockfish 17.1](https://github.com/official-stockfish/Stockfish/releases/tag/sf_17.1)
  for the target with both NNUE networks available.
  [Engine::perft](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/engine.cpp)
  checks `EvalFile` and `EvalFileSmall` through `verify_networks()`.
- **Reference data** comes from [the release regression cases](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/tests/perft.sh)
  cross-checked against [chess-library tests](https://raw.githubusercontent.com/Disservin/chess-library/master/tests/perft.cpp).
  The sample was assembled from public facts. No observed run is included.
- **Source licensing** is [GPL v3 or later for Stockfish source](https://raw.githubusercontent.com/official-stockfish/Stockfish/sf_17.1/src/engine.cpp).
  No upstream code or executable is bundled.
- **Assets and data** are separate. No game assets or weights are supplied.
  The [release acknowledgments](https://github.com/official-stockfish/Stockfish/blob/sf_17.1/README.md#acknowledgements)
  identify ODbL training data. That statement alone does not establish
  the license of a network file.

These three public positions are development inputs. Reserve unseen chess
positions, new replay inputs and a separate target until the protocol and
parameters are frozen. Reserve all of SuperTuxKart from tuning. Future
0 A.D. nonvisual replay checks should compare state hashes by turn.
Keep rendering frame times and external scores separate from simulation
correctness and the public max8 integration fixture.
