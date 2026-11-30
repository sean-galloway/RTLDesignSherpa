# ==============================================================================
# COMMON-RV32I - Master Filelist
# ==============================================================================
#
# Purpose: the compile closure for every module this area owns: the RV32I
# ISA vocabulary (rv32i_pkg) and the three combinational blocks kestrel and
# gatling both instantiate -- decode, immediate generator, ALU -- plus the
# rv32_* blocks peregrine and gyrfalcon share (common-rv32i TASK-004): the
# CSR file and its package, the M unit, the predictor, the I$, the CLINT,
# the uncached port and the AXI4 arbiter.  Every module-declaring .sv under
# rtl/ is reachable from the lists below.
#
# `-f` includes each block's own filelist; never hand-list sources here.
# ==============================================================================

-f $RV32I_COMMON_ROOT/rtl/filelists/rv32i_pkg.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_alu.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_imm_gen.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_decode.f
-f $RV32I_COMMON_ROOT/rtl/filelists/rv32_csr_pkg.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_csr.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_mdu.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_bpred.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_icache.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_clint.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_uc_axi.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_axi4_arb.f
