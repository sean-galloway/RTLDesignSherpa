/* SPDX-License-Identifier: MIT
 * Link script for the C kernels of test_gyrfalcon_vs_peregrine: one
 * image at the TB reset address (0x8000_0000), crt0 first, a 16 KiB
 * stack after the data.  The whole image stays well inside the TB
 * memory (MEM_WORDS 64 Ki words = 256 KiB). */
OUTPUT_ARCH(riscv)
ENTRY(_start)
SECTIONS
{
  . = 0x80000000;
  .text   : { *(.text.init) *(.text .text.*) }
  .rodata : { *(.rodata .rodata.* .srodata .srodata.*) }
  .data   : { *(.data .data.* .sdata .sdata.*) }
  .tohost : { *(.tohost) }
  .bss    : { *(.bss .bss.* .sbss .sbss.* COMMON) }
  . = ALIGN(16);
  . += 0x4000;
  _stack_top = .;
}
