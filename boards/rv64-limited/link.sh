set -eu
ld.lld --no-relax --gc-sections --no-undefined -T "$D/virt.ld" *.c.ll.o -Map=board.map -o board.elf
nm -u board.elf > undefined.txt
test ! -s undefined.txt
readelf -h -l -A board.elf > headers.txt
size -A board.elf > size.txt
sha256sum board.elf > board.sha256
