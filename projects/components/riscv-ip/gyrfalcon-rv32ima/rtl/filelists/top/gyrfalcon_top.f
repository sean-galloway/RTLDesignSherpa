# Filelist for gyrfalcon_top (the cached build, TASK-001 stage 5)
# Location: projects/components/riscv-ip/gyrfalcon-rv32ima/rtl/filelists/top/gyrfalcon_top.f

-f $GYRFALCON_ROOT/rtl/filelists/top/gyrfalcon_core.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_icache.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_clint.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_uc_axi.f
-f $RV32I_COMMON_ROOT/rtl/filelists/fub/rv32_axi4_arb.f

# D$: amber (cache-ip/amber-mesi-l1), its own complete closure
-f $AMBER_ROOT/rtl/filelists/amber_top.f

$GYRFALCON_ROOT/rtl/top/gyrfalcon_top.sv
