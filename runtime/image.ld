ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { *(.text.init) *(.text*) }
  .rodata : { *(.rodata*) *(.srodata*) }
  .data : { *(.data*) *(.sdata*) }
  image_end = .;
  . = ALIGN(16);
  bss_start = .;
  .bss (NOLOAD) : { *(.bss*) *(.sbss*) *(COMMON) }
  . = ALIGN(16);
  bss_end = .;
  . += 4096;
  stack_top = .;
  ASSERT(stack_top - 0x80000000 <= 16384, "guest memory budget exceeded")
  /DISCARD/ : { *(.eh_frame*) *(.comment*) }
}
