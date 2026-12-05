# monbus_tally_axil -- AXIL wrapper around monbus_pkt_tally, with its control
# registers in a generated regblock (tally_regs.rdl) rather than hardcoded
# localparam offsets.
# The ports past the 3-beat ingest, the registers and the tally are
# monbus_tally_lanes_axil (one lane).
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/monbus_tally_lanes_axil.f
$REPO_ROOT/projects/components/utility-ip/misc/rtl/monbus_tally_axil.sv
