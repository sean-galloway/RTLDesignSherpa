# Filelist for char_host_axil_port.sv -- the pumice char perf suite's TB-only
# host port (dv/tests/perf/test_pumice_char_perf.py).
#
# It DEFINES `module uart_axil_bridge` (same ports as the converters' UART
# bridge) so ddr2_char_harness elaborates unchanged with the AXIL host bus
# driven by the RDS-DV AXIL4 master BFM instead of a UART. It is never -f
# included next to the real bridge: the test resolves the harness TB's own
# filelist (ddr2_char_uart_tb_top.f), removes the real uart_axil_bridge.sv
# from that closure, and adds this list. Not for synthesis.
$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/dv/tb/char_host_axil_port.sv
