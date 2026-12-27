#!/bin/bash
# run.sh <tag> <tree> <script>
A=/tmp/claude-1000/s/803370488658/scratchpad/mc058/asap7; tag=$1; T=$2; scr=$3
source $T/env_python >/dev/null 2>&1; export REPO_ROOT=$T
G="-G HOST_AXI_DATA_WIDTH=64 -G ROW_WIDTH=13 -G COL_WIDTH=10 -G DFI_RATE=2 -G DRAM_BEAT_WIDTH=64 -G DRAM_BL=4 -G HAS_LPDDR2=0 -G DFI_CDC_EN=0 -G RD_RET_DEPTH=64"
cd $A && python3 $A/$scr --root $T --top granite_top_geared --filelist projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_top_geared.f --out $A/$tag $G > $A/$tag.out 2>&1
echo "[$(date +%T)] $tag rc=$?" >> $A/progress.log
