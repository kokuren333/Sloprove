/* RV64 LP64. Check the incoming int before calling the linked block.
   Return the two observed XLEN words as a C struct in a0 and a1. */
.text
.macro observe target, sentinel
.balign 4
.globl probe_\target
.type probe_\target, @function
probe_\target:
  sext.w t0, a0
  bne a0, t0, 1f
  addi sp, sp, -16
  sd ra, 8(sp)
  li a1, \sentinel
  call \target
  ld ra, 8(sp)
  addi sp, sp, 16
  ret
1:
  li a0, -1
  li a1, 0
  ret
.size probe_\target, .-probe_\target
.endm

observe original, 101
observe compact, -103
