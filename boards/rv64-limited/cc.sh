set -eu
P=$(lean --print-prefix)
for src; do
 clang -ffile-prefix-map="$P"=LEAN --target=riscv64-unknown-elf -march=rv64imac -mabi=lp64 -mcmodel=medany -O2 -fno-jump-tables -ffreestanding -I"$P/include" -isystem "$P/include/clang" -S -emit-llvm "$src" -o "$src.ll"
 python3 "$D/rv.py" "$src.ll"
done
