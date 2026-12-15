#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
core=$(realpath "${1:?supply binjgb source checkout}")
dest=${2:-../.lake/romlab}
test "$(git -C "$core" rev-parse HEAD)" = 666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447
git -C "$core" diff --quiet HEAD -- src LICENSE
mkdir -p "$dest"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
{ cat ../tests/RomLabLogic.lean; echo '#eval IO.println RomLab.table'; } | lean -DwarningAsError=true --stdin > "$work/table"
python3 - "$core" "$work" <<'PY'
from pathlib import Path
import sys
src,dest=map(Path,sys.argv[1:])
s=(src/'src/emulator.c').read_text()
for i,k in enumerate(['AND','XOR','OR']):
 old=f'{k}_N; break;'
 assert s.count(old)==1
 s=s.replace(old,'{ u8 imm=READ_N; RA=slp_logic('+str(i)+',RA,imm); '+k+'_FLAGS; } break;')
(dest/'emulator.c').write_text('extern int slp_logic(int,int,int);\n'+s)
PY
emcc -O3 -DNDEBUG -I"$core/src" bridge.c "$work/emulator.c" "$core"/src/{memory,common,joypad,options}.c -sALLOW_TABLE_GROWTH=1 -sEXPORTED_RUNTIME_METHODS=addFunction -sSINGLE_FILE=1 -sMODULARIZE=1 -sEXPORT_NAME=RomCore -sENVIRONMENT=web,worker -sFILESYSTEM=0 -sINITIAL_MEMORY=33554432 -o "$work/core.js"
python3 -B pack.py "$core" "$work" "$dest"
