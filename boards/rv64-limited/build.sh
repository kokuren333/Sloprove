#!/bin/bash
set -euo pipefail
D=$(cd "$(dirname "$0")"; pwd)
S=$(realpath "$D/../..")
unset PYTHONOPTIMIZE
export LC_ALL=C
mkdir "$1"
cd "$1"
P=$(lean --print-prefix)
lean --version | grep '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
(cd "$S/src"; sha256sum -c "$D/product.sha256")
export LEAN_PATH=$PWD
mkdir AxiomLang AxiomVM
while read -r m; do
 cp "$S/src/$m.lean" "$m.lean"
 lean -o "$m.olean" -c "${m##*/}.c" "$m.lean"
done < "$D/modules"
cp "$S/tests/SessionAdmissionTrace.lean" .
lean SessionAdmissionTrace.lean
cp "$D/Probe.lean" .
lean -c Probe.c Probe.lean
export D
bash "$D/std.sh"
python3 "$D/hooks.py" > hooks.diff
cp "$D/board.c" "$D/runtime.c" .
bash "$D/cc.sh" *.c
bash "$D/link.sh"
echo "0ab277e203e18f70c3186fa4c91ea81e3df1e13739cdefeacaec4710c710336d  board.elf" | sha256sum -c -
bash "$D/host.sh" >host.uart
cmp host.uart "$D/expected.uart"
python3 -I "$D/boot.py" board.elf boot
