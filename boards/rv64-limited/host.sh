set -eu
export P=$(lean --print-prefix)
printf '%s\n' *.c | xargs -P 4 -n1 sh -c 'gcc -ffile-prefix-map="$P"=LEAN -I"$P/include" -DHOST -O2 -fno-jump-tables -ffunction-sections -fdata-sections -c "$0" -o "$0.host.o"'
gcc -Wl,--gc-sections *.host.o -o host
./host
