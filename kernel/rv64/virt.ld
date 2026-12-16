OUTPUT_ARCH(riscv)
ENTRY(_start)
SECTIONS {
 . = 0x80000000;
 .text : { KEEP(*(.text.boot)) *(.text .text.*) }
 .rodata : { *(.rodata .rodata.* .srodata*) }
 . = ALIGN(4096);
 .data : { *(.data .data.* .sdata*) }
 .bss (NOLOAD) : { . = ALIGN(16); __zero = .; *(.bss .bss.* .sbss* COMMON) . = ALIGN(16); __end = .; }
 .stack (NOLOAD) : { . += 65536; __top = .; }
 ASSERT(__top < 0x88000000, "virt RAM exceeded")
}
