# Filelist for gyrfalcon_core
# Location: projects/components/riscv-ip/gyrfalcon-rv32ima/rtl/filelists/top/gyrfalcon_core.f
#
# The out-of-order core (riscv-ip/gyrfalcon-rv32ima TASK-001).  The shared
# decode / imm_gen / ALU and the CSR file are common-rv32i's.

-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f
-f $REPO_ROOT/rtl/cdc/filelists/reset_sync.f
-f $GYRFALCON_ROOT/rtl/filelists/gyrfalcon_pkg.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_decode.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_imm_gen.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32i_alu.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_csr.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_mdu.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_bpred.f
-f $GYRFALCON_ROOT/rtl/filelists/fub/gyrfalcon_rename.f
-f $GYRFALCON_ROOT/rtl/filelists/fub/gyrfalcon_rob.f
-f $GYRFALCON_ROOT/rtl/filelists/fub/gyrfalcon_rs.f
-f $GYRFALCON_ROOT/rtl/filelists/fub/gyrfalcon_lsu.f
-f $GYRFALCON_ROOT/rtl/filelists/fub/gyrfalcon_prf.f

$GYRFALCON_ROOT/rtl/top/gyrfalcon_core.sv
