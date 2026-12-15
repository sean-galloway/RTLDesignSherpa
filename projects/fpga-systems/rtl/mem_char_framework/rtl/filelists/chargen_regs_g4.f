# Filelist for the FOUR-SLOT chargen_regs regblock (WR_GEN/RD_GEN 0..3).
#
# Same module name, same addresses, as chargen_regs.f -- generated from
# chargen_regs_g4.rdl, which is chargen_regs.rdl with CHARGEN_GEN_SLOTS = 4.
# A build takes this file INSTEAD of chargen_regs.f, never with it, and only
# when it builds at most four injectors per direction: char_engine_block stops
# elaboration if NUM_GEN exceeds the slot count. Why it exists (slots 4..7 are
# ~3.4k LUT the host can never reach on a four-injector board) is in
# chargen_regs.rdl, "SLOT COUNT IS A BUILD CHOICE". Regenerate with the
# command in chargen_regs_g4.rdl's header.
#
# The .vlt is the eight-slot block's waiver; it names the module, not the
# file, so it covers this one too (see chargen_regs.f for why it is first).

$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/chargen_regs.vlt
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/generated/chargen_regs_g4/rtl/chargen_regs_pkg.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/generated/chargen_regs_g4/rtl/chargen_regs.sv

-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/apb4_to_peakrdl.f
