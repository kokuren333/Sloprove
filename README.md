# Sloprove

A research platform for checking programs before execution. The first milestone is a reproducible Lean build of the language, virtual machine, proofs and regression suite.

## Verification

Use the toolchain pinned in `lean-toolchain`. Run `VERIFY_NO_CACHE=1 bash scripts/verify.sh` from the repository root.

## Scope

This snapshot retains the original Lean namespaces to preserve proof dependencies. See [verification status](spec/STATUS.json) and [trust boundary](spec/TRUST_BOUNDARY.md). References to historical research notes and issue numbers refer to the upstream archive.

The RV64 experiment is tracked separately. This baseline makes no claim of full runtime boot or hardware validation.

## Origin

Derived from AxiomOS at `92e28fd667df41350761e5e1b04bed7361b56515` under [Apache-2.0](LICENSE). The migration excludes development history and research logs. Account references in research commentary were replaced with role labels. Local scratch paths were shortened. The generated status index reflects these edits.

## Historical references

The upstream snapshot retains six historical documents outside this source tree: VM, KERNEL, ANTITHESIS, B-CRITERIA, C-CRITERIA and RESEARCH under `spec/`. Historical verification entries describe the versions named in those entries. Re-run the gate for this checkout. Two test filenames and associated test identifiers use neutral names.
