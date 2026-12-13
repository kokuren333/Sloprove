#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
case "$1" in
  rv64|rv64-limited) ;;
  *) exit 2;;
esac
K=$PWD/kernel/rv64
R=$PWD/.lake/build/ir
out=$PWD/.lake/$1
mkdir "$out"  # refuse stale outputs
P=$(lean --print-prefix)
lean --version | grep -F '4.36.0,'
clang --version | head -1
ld.lld --version
archive=()
if [[ -n ${2:-} ]]; then
    [[ $1 == rv64 && -f $2 ]]
    cp "$2" "$out/runtime.a"
    archive=(runtime.a)
fi
cd "$out"
while read -r m; do
    cp "$R/$m.c" "${m//\//_}.c"
done < "$K/modules"
cp "$K/boot.c" .
opts=()
stdlib=(Init/Prelude Init/Data/List/Basic Init/Data/Int/Basic Init/GetElem)
if [[ $1 == rv64-limited ]]; then
    opts=(-DLIMITED)
    cp "$K/limited.c" .
else
    stdlib+=(Init)
fi
for m in "${stdlib[@]}"; do
    lean -R "$P/src/lean" -c "${m//\//_}.c" "$P/src/lean/$m.lean"
done
sha256sum *.c "${archive[@]}" > inputs.sha256
for f in *.c; do
    clang -ffile-prefix-map="$P"=LEAN --target=riscv64-unknown-elf \
      -march=rv64imac -mabi=lp64 -mcmodel=medany -O2 -fno-jump-tables \
      -ffreestanding -I"$P/include" -isystem "$P/include/clang" \
      "${opts[@]}" -S -emit-llvm "$f" -o "$f.ll"
    python3 "$K/rv.py" "$f.ll"
done
sha256sum *.o > objects.sha256
ld.lld --no-relax --gc-sections --no-undefined --error-limit=0 \
    -T "$K/virt.ld" *.o "${archive[@]}" -Map=image.map -o image.elf 2>link.err || {
    sed -n 's/^ld.lld: error: undefined symbol: //p' link.err | sort -u > unresolved
    cat link.err >&2
    exit 1
}
nm -u image.elf > unresolved
test ! -s unresolved
readelf -h -lW -A image.elf > headers
size -A image.elf > sizes
sha256sum image.elf > image.sha256
