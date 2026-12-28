<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# axi4ace_slave_rd

An AXI4 + ACE read slave module that buffers AR and R channels while carrying the ACE `ARSNOOP[3:0]`, `ARDOMAIN[1:0]` and `ARBAR[1:0]` address fields from the slave interface to the backend, the 4-bit ACE `RRESP` back, and the manager's `RACK` through to the backend.

## Overview

The `axi4ace_slave_rd` module is the ACE extension of `axi4_slave_rd`. It receives AXI4 read requests with the ACE `ARSNOOP[3:0]`, `ARDOMAIN[1:0]` and `ARBAR[1:0]` fields on the `s_axi_*` interface, buffers them, and presents them on the `fub_axi_*` backend interface. Read data returns with the 4-bit ACE `RRESP`, and the `RACK` the manager drives on `s_axi_rack` is forwarded to `fub_axi_rack`. It is a transport module: it does not generate read data or interpret snoop encodings.

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| SKID_DEPTH_AR | int | 2 | Address channel skid buffer depth in entries (2..8 inclusive) |
| SKID_DEPTH_R | int | 4 | Read data channel skid buffer depth in entries (2..8 inclusive) |
| AXI_ID_WIDTH | int | 8 | AXI transaction ID width |
| AXI_ADDR_WIDTH | int | 32 | AXI address bus width |
| AXI_DATA_WIDTH | int | 32 | AXI data bus width |
| AXI_USER_WIDTH | int | 1 | AXI user signal width |
| AXI_WSTRB_WIDTH | int | AXI_DATA_WIDTH/8 | Write strobe width (unused, kept for naming consistency) |
| AW | int | AXI_ADDR_WIDTH | Short alias for address width |
| DW | int | AXI_DATA_WIDTH | Short alias for data width |
| IW | int | AXI_ID_WIDTH | Short alias for ID width |
| SW | int | AXI_WSTRB_WIDTH | Short alias for strobe width |
| UW | int | AXI_USER_WIDTH | Short alias for user width |
| ARSize | int | IW+AW+8+3+2+1+4+3+4+4+UW+4+2+2 | Packed AR skid payload width |
| RSize | int | IW+DW+4+1+UW | Packed R skid payload width |

## Ports

### Module Declaration

```systemverilog
module axi4ace_slave_rd #(
    parameter int SKID_DEPTH_AR     = 2,
    parameter int SKID_DEPTH_R      = 4,

    parameter int AXI_ID_WIDTH      = 8,
    parameter int AXI_ADDR_WIDTH    = 32,
    parameter int AXI_DATA_WIDTH    = 32,
    parameter int AXI_USER_WIDTH    = 1,
    parameter int AXI_WSTRB_WIDTH   = AXI_DATA_WIDTH / 8,
    // Short params and calculations
    parameter int AW       = AXI_ADDR_WIDTH,
    parameter int DW       = AXI_DATA_WIDTH,
    parameter int IW       = AXI_ID_WIDTH,
    /* verilator lint_off UNUSEDPARAM */
    parameter int SW       = AXI_WSTRB_WIDTH,
    /* verilator lint_on UNUSEDPARAM */
    parameter int UW       = AXI_USER_WIDTH,
    parameter int ARSize   = IW+AW+8+3+2+1+4+3+4+4+UW+4+2+2,
    parameter int RSize    = IW+DW+4+1+UW
)
(
    // Global Clock and Reset
    input  logic aclk,
    input  logic aresetn,

    // Slave AXI Interface (Input Side)
    // Read address channel (AR)
    input  logic [IW-1:0]                s_axi_arid,
    input  logic [AW-1:0]                s_axi_araddr,
    input  logic [7:0]                   s_axi_arlen,
    input  logic [2:0]                   s_axi_arsize,
    input  logic [1:0]                   s_axi_arburst,
    input  logic                         s_axi_arlock,
    input  logic [3:0]                   s_axi_arcache,
    input  logic [2:0]                   s_axi_arprot,
    input  logic [3:0]                   s_axi_arqos,
    input  logic [3:0]                   s_axi_arregion,
    input  logic [UW-1:0]                s_axi_aruser,
    input  logic [3:0]                   s_axi_arsnoop,
    input  logic [1:0]                   s_axi_ardomain,
    input  logic [1:0]                   s_axi_arbar,
    input  logic                         s_axi_arvalid,
    output logic                         s_axi_arready,

    // Read data channel (R)
    output logic [IW-1:0]                s_axi_rid,
    output logic [DW-1:0]                s_axi_rdata,
    output logic [3:0]                   s_axi_rresp,      // [3]=IsShared [2]=PassDirty (IHI 0022H D2.1.3)
    output logic                         s_axi_rlast,
    output logic [UW-1:0]                s_axi_ruser,
    output logic                         s_axi_rvalid,
    input  logic                         s_axi_rready,

    // ACE read acknowledge (IHI 0022H D2.3.1): driven by the manager after
    // it accepts each RLAST beat, passed through to the backend
    input  logic                         s_axi_rack,

    // Master AXI Interface (Output Side to memory or backend)
    // Read address channel (AR)
    output logic [IW-1:0]                fub_axi_arid,
    output logic [AW-1:0]                fub_axi_araddr,
    output logic [7:0]                   fub_axi_arlen,
    output logic [2:0]                   fub_axi_arsize,
    output logic [1:0]                   fub_axi_arburst,
    output logic                         fub_axi_arlock,
    output logic [3:0]                   fub_axi_arcache,
    output logic [2:0]                   fub_axi_arprot,
    output logic [3:0]                   fub_axi_arqos,
    output logic [3:0]                   fub_axi_arregion,
    output logic [UW-1:0]                fub_axi_aruser,
    output logic [3:0]                   fub_axi_arsnoop,
    output logic [1:0]                   fub_axi_ardomain,
    output logic [1:0]                   fub_axi_arbar,
    output logic                         fub_axi_arvalid,
    input  logic                         fub_axi_arready,

    // Read data channel (R)
    input  logic [IW-1:0]                fub_axi_rid,
    input  logic [DW-1:0]                fub_axi_rdata,
    input  logic [3:0]                   fub_axi_rresp,      // [3]=IsShared [2]=PassDirty (IHI 0022H D2.1.3)
    input  logic                         fub_axi_rlast,
    input  logic [UW-1:0]                fub_axi_ruser,
    input  logic                         fub_axi_rvalid,
    output logic                         fub_axi_rready,

    // ACE read acknowledge, forwarded from s_axi_rack
    output logic                         fub_axi_rack,

    // Status outputs for clock gating
    output logic                         busy
);
```

### Clock and Reset

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| aclk | 1 | Input | AXI clock |
| aresetn | 1 | Input | AXI active-low reset |

### Slave AXI Interface (Input Side)

#### Read Address Channel (AR)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| s_axi_arid | AXI_ID_WIDTH | Input | Read address ID |
| s_axi_araddr | AXI_ADDR_WIDTH | Input | Read address |
| s_axi_arlen | 8 | Input | Burst length, AXI-encoded: beats - 1 |
| s_axi_arsize | 3 | Input | Transfer size (bytes per beat) |
| s_axi_arburst | 2 | Input | Burst type (FIXED, INCR, WRAP) |
| s_axi_arlock | 1 | Input | Lock type (atomic access) |
| s_axi_arcache | 4 | Input | Cache attributes |
| s_axi_arprot | 3 | Input | Protection attributes |
| s_axi_arqos | 4 | Input | Quality of Service |
| s_axi_arregion | 4 | Input | Region identifier |
| s_axi_aruser | AXI_USER_WIDTH | Input | User-defined signals |
| s_axi_arsnoop | 4 | Input | ACE read transaction type |
| s_axi_ardomain | 2 | Input | ACE shareability domain (ARDOMAIN): 00 Non-shareable, 01 Inner, 10 Outer, 11 System |
| s_axi_arbar | 2 | Input | ACE barrier type (ARBAR): 00 normal, 01 memory barrier, 10 normal ignoring barriers, 11 synchronization barrier |
| s_axi_arvalid | 1 | Input | Read address valid |
| s_axi_arready | 1 | Output | Read address ready |

#### Read Data Channel (R)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| s_axi_rid | AXI_ID_WIDTH | Output | Read data ID |
| s_axi_rdata | AXI_DATA_WIDTH | Output | Read data |
| s_axi_rresp | 4 | Output | ACE read response: [1:0] OKAY/EXOKAY/SLVERR/DECERR, [2] PassDirty, [3] IsShared |
| s_axi_rlast | 1 | Output | Last read transfer in burst |
| s_axi_ruser | AXI_USER_WIDTH | Output | User-defined signals |
| s_axi_rvalid | 1 | Output | Read data valid |
| s_axi_rready | 1 | Input | Read data ready |

### Master AXI Interface (Output Side - FUB)

#### Read Address Channel (AR)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| fub_axi_arid | AXI_ID_WIDTH | Output | Read address ID |
| fub_axi_araddr | AXI_ADDR_WIDTH | Output | Read address |
| fub_axi_arlen | 8 | Output | Burst length, AXI-encoded: beats - 1 |
| fub_axi_arsize | 3 | Output | Transfer size (bytes per beat) |
| fub_axi_arburst | 2 | Output | Burst type (FIXED, INCR, WRAP) |
| fub_axi_arlock | 1 | Output | Lock type (atomic access) |
| fub_axi_arcache | 4 | Output | Cache attributes |
| fub_axi_arprot | 3 | Output | Protection attributes |
| fub_axi_arqos | 4 | Output | Quality of Service |
| fub_axi_arregion | 4 | Output | Region identifier |
| fub_axi_aruser | AXI_USER_WIDTH | Output | User-defined signals |
| fub_axi_arsnoop | 4 | Output | ACE read transaction type |
| fub_axi_ardomain | 2 | Output | ACE shareability domain (ARDOMAIN): 00 Non-shareable, 01 Inner, 10 Outer, 11 System |
| fub_axi_arbar | 2 | Output | ACE barrier type (ARBAR): 00 normal, 01 memory barrier, 10 normal ignoring barriers, 11 synchronization barrier |
| fub_axi_arvalid | 1 | Output | Read address valid |
| fub_axi_arready | 1 | Input | Read address ready |

#### Read Data Channel (R)
| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| fub_axi_rid | AXI_ID_WIDTH | Input | Read data ID |
| fub_axi_rdata | AXI_DATA_WIDTH | Input | Read data |
| fub_axi_rresp | 4 | Input | ACE read response: [1:0] OKAY/EXOKAY/SLVERR/DECERR, [2] PassDirty, [3] IsShared |
| fub_axi_rlast | 1 | Input | Last read transfer in burst |
| fub_axi_ruser | AXI_USER_WIDTH | Input | User-defined signals |
| fub_axi_rvalid | 1 | Input | Read data valid |
| fub_axi_rready | 1 | Output | Read data ready |

### ACE Acknowledge

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| s_axi_rack | 1 | Input | RACK from the upstream manager: a one-cycle pulse after the last read data beat (RLAST) handshake |
| fub_axi_rack | 1 | Output | `s_axi_rack` forwarded to the backend unchanged |

### Status Interface

| Port | Width | Direction | Description |
|------|-------|-----------|-------------|
| busy | 1 | Output | Module activity indicator for clock gating |

## Functional Description

### Block diagram

![axi4ace_slave_rd block diagram](../../assets/rtl-amba/graphviz/axi4ace_slave_rd.png)

The axi4 read slave's layout (see `axi4_slave_rd`) plus what ACE adds. AR, with `arsnoop`, `ardomain` and `arbar`, drops down the left through its skid buffer to the backend. R, with the 4-bit `rresp` (IsShared, PassDirty), climbs the right. RACK has no payload and no handshake: it is a wire from `s_axi_rack` to `fub_axi_rack`, drawn dashed down the far right.

### Dual Buffer Design

The module buffers AR from the slave side to the backend and R from the backend back to the slave side:

1. **AR Channel Buffer**: Receives `s_axi_ar*` and presents `fub_axi_ar*`, including `ARSNOOP`, `ARDOMAIN` and `ARBAR`
2. **R Channel Buffer**: Receives `fub_axi_r*` and presents `s_axi_r*`, including all four `RRESP` bits

### RACK Forwarding

```systemverilog
assign fub_axi_rack = s_axi_rack;
```

`RACK` has no payload and no handshake of its own, so it is a wire. The manager raises it only after the `RLAST` beat has left the R skid, so the backend always sees it after it handed that beat over (IHI 0022H §D3.3).

### Busy Signal Generation

```systemverilog
assign busy = (int_ar_count > 0) || (int_r_count > 0) ||
                s_axi_arvalid || fub_axi_rvalid;
```

## ACE Notes

- `ARSNOOP[3:0]`, `ARDOMAIN[1:0]` and `ARBAR[1:0]` are carried straight through from `s_axi_ar*` to `fub_axi_ar*`
- `RRESP[3:2]` (IsShared, PassDirty) is carried from `fub_axi_rresp` to `s_axi_rresp` unchanged
- The module does not generate `RACK`; the upstream manager drives `s_axi_rack`, and the module forwards it to `fub_axi_rack`
- IDs (`ARID`/`RID`) are carried end-to-end; the module performs no ID matching
- `AXI_WSTRB_WIDTH` is present only for naming consistency with the write slave and is unused

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 352 |
| Combinational cells | 2591 |
| Area excluding SRAMs | 347.03 um^2 (sequential 128.30, combinational 218.73) |
| Memories built from flops | 2x78 (2R3W, async read), 4x46 (5R6W, async read) |

: axi4ace_slave_rd ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **axi4ace_slave_rd_monlite**: Lite-monitor wrapper for this core
- **axi4ace_master_rd**: Complementary ACE read master
- **axi4_slave_rd**: AXI4-only base module
- **gaxi_skid_buffer**: Underlying buffer infrastructure

## References

- Arm. *AMBA AXI and ACE Protocol Specification*, ARM IHI 0022H.c, Jan. 2021, Part D "AMBA ACE and ACE-Lite Protocol Specification". [developer.arm.com/documentation/ihi0022/h](https://developer.arm.com/documentation/ihi0022/h/) -- §D2.1 "Changes to existing AXI channels" (`ARSNOOP`, `ARDOMAIN`, `ARBAR`, the 4-bit `RRESP`), §D3.1 Tables D3-2, D3-5 and D3-7 (domain and barrier encodings and their permitted combinations), §D3.2 read data channel signaling (Table D3-14, `RRESP[3:2]` = IsShared, PassDirty), §D3.3 "Read acknowledge signaling" (`RACK`). The base valid/ready handshake is Part A §A3.2. Citation only.
- Carloni, L.P., McMillan, K.L., Sangiovanni-Vincentelli, A.L. "Theory of Latency-Insensitive Design." *IEEE Trans. Computer-Aided Design of Integrated Circuits and Systems*, 20(9), Sept. 2001. DOI: [10.1109/43.945302](https://doi.org/10.1109/43.945302) -- the valid/ready channel discipline behind the `gaxi_skid_buffer` queues: a buffered stage may stall or add latency without changing what the endpoints compute.
- Maaref, M. *Architecting and Building High-Speed SoCs*, Packt, 2022, ch. 3 "Basic and Advanced On-Chip Busses and Interconnects", sections "ARM AMBA interconnect protocols suite" (ACE) and "Data sharing and coherency challenges" -- textbook treatment (secondary source).
- Indexed in `rtl/amba/references/README.md` (local PDF: `LatencyInsensitiveDesign__Carloni2001.pdf`)

---

## Navigation

- **[← Back to ACE Index](README.md)**
- **[← Back to rtl-amba Index](../index.md)**
- **[← Back to Main Documentation Index](../../index.md)**
