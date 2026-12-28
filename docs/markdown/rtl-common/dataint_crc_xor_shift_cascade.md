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

# dataint_crc_xor_shift_cascade

## Overview

Eight instances of `dataint_crc_xor_shift`, chained back to back so a full byte of data gets chewed through in a single combinational operation. Byte in, updated CRC out — no clock involved.

### Module Declaration

```systemverilog
module dataint_crc_xor_shift_cascade #(
    parameter int CRC_WIDTH = 32
) (
    input  [CRC_WIDTH-1:0] block_input,
    input  [CRC_WIDTH-1:0] poly,
    input  [          7:0] data_input,
    output [CRC_WIDTH-1:0] block_output
);
```

## Parameters

| Parameter | Default | Description |
|-----------|---------|-------------|
| `CRC_WIDTH` | 32 | Width of the CRC register and polynomial |

## Ports

| Port | Direction | Width | Description |
|------|-----------|-------|-------------|
| `block_input` | Input | CRC_WIDTH | Initial CRC state for the byte |
| `poly` | Input | CRC_WIDTH | CRC polynomial |
| `data_input` | Input | 8 | 8-bit data byte to process |
| `block_output` | Output | CRC_WIDTH | Final CRC state after processing 8 bits |

## Functional Description

### Block diagram

![dataint_crc_xor_shift_cascade block diagram](../assets/rtl-common/graphviz/dataint_crc_xor_shift_cascade.png)

The CRC state runs straight down the center through eight chained
`dataint_crc_xor_shift` bit-steps, drawn as the first stage, the six middle
stages and the last stage. The data byte enters from the left, most significant
bit first: stage 0 folds `data_input[7]` and stage 7 folds `data_input[0]`.
The polynomial goes unchanged to all eight stages, as its legend says. The last
stage's state is `block_output`.

### Cascade Operation

Eight CRC calculation stages, chained end to end:
1. **Stage 0**: Processes the MSB of the data byte against the initial CRC state
2. **Stages 1-6**: Each processes the next data bit against the previous stage's output
3. **Stage 7**: Processes the LSB and produces the final result

### Data Bit Ordering

Data bits run MSB to LSB:
- `data_input[7]` is processed first
- `data_input[0]` is processed last
- This matches typical serial transmission order

### Architecture Overview

```
block_input → [Stage 0] → [Stage 1] → ... → [Stage 7] → block_output
              data[7]     data[6]           data[0]
```

### Generate Block Structure

The cascade is built from a parameterized generate block:

```systemverilog
generate
    for (i = 0; i < 8; i++) begin : gen_xor_shift_cascade
        if (i == 0) begin : gen_xor_shift_0
            // First stage uses block_input
            dataint_crc_xor_shift #(.CRC_WIDTH(CRC_WIDTH)) stage (
                .stage_input(block_input),
                .poly(poly),
                .new_bit(data_input[7-i]),
                .stage_output(w_cascade[i])
            );
        end else begin : gen_xor_shift_N
            // Subsequent stages chain previous output
            dataint_crc_xor_shift #(.CRC_WIDTH(CRC_WIDTH)) stage (
                .stage_input(w_cascade[i-1]),
                .poly(poly),
                .new_bit(data_input[7-i]),
                .stage_output(w_cascade[i])
            );
        end
    end
endgenerate
```

### Intermediate Signals

- **`w_cascade[0:7]`**: Array holding intermediate CRC states
- **Fixed Width**: Each element is `CRC_WIDTH` bits wide
- **Sequential Chain**: Each stage feeds the next

### Key Features

- **Parallel Byte Processing**: 8 bits in one combinational operation, no clock required — suitable for high-speed applications
- **Bit Order Handling**: MSB-first processing (network byte order), with the bit index calculated as `data_input[7-i]`, matching standard CRC bit processing order
- **Scalable Architecture**: Easy to modify for different byte sizes; generate blocks enable clean scaling, parameterized for different CRC widths

## Timing Characteristics

### Combinational Delay

Total delay is the sum of 8 CRC stage delays:
- Each stage: ~2-3 gate delays
- Total cascade: ~16-24 gate delays
- May require pipelining for very high frequencies

Do that math against your clock period before you promise timing closure — 24 gate levels is not free at 400 MHz.

### Critical Path

The critical path runs through all 8 stages:

```
block_input → Stage0 → Stage1 → ... → Stage7 → block_output
```

## Usage Examples

### Basic Usage

```systemverilog
dataint_crc_xor_shift_cascade #(
    .CRC_WIDTH(16)
) crc_byte_processor (
    .block_input(current_crc_state),
    .poly(16'h1021),           // CRC-16-CCITT
    .data_input(data_byte),
    .block_output(updated_crc_state)
);
```

### Multi-Byte Processing

```systemverilog
// Process 4 bytes (32 bits) of data
wire [CRC_WIDTH-1:0] stage_output[0:3];

genvar i;
generate
    for (i = 0; i < 4; i++) begin : gen_multi_byte
        dataint_crc_xor_shift_cascade #(.CRC_WIDTH(CRC_WIDTH)) cascade (
            .block_input(i == 0 ? initial_crc : stage_output[i-1]),
            .poly(polynomial),
            .data_input(data_bytes[i]),
            .block_output(stage_output[i])
        );
    end
endgenerate

assign final_crc = stage_output[3];
```

## Design Notes

### Performance Optimization

For high-frequency operation:
- Consider adding pipeline registers between cascades
- Balance latency vs. throughput requirements
- You may need to pipeline within the 8-stage cascade

For area:
- Each stage requires ~CRC_WIDTH XOR gates
- Total area scales with CRC_WIDTH × 8
- Consider time-multiplexed alternatives for area-critical applications

### Integration with the CRC System

This module is used by `dataint_crc` for:
- Processing data in byte-sized chunks
- Building wider data processing capability
- Maintaining processing efficiency

On the interface with the parent module:
- Multiple cascade instances handle wide data
- Cascade selection allows intermediate results
- Enables flexible data width support

### Applications

- High-speed packet processing
- Real-time data integrity checking
- Communication protocol implementations
- Storage system error detection
- Building block for wider CRC processors

<!-- asap7-area:begin (generated by bin/asap7_area_sweep.py) -->
## ASAP7 Area

Default parameters, synthesized flat with yosys-slang to the ASAP7 RVT TT library at commit `ae51a748f`. SRAMs priced as fakeram7 macros; method in `vault/handbook/asic/sram-size-estimation.md`.

| Measure | Value |
|---|---|
| SRAM macro area | 0.00 um^2 |
| Flip-flop cells | 0 |
| Combinational cells | 552 |
| Area excluding SRAMs | 52.20 um^2 (sequential 0.00, combinational 52.20) |

: dataint_crc_xor_shift_cascade ASAP7 area at default parameters
<!-- asap7-area:end -->

## Related Modules

- **`dataint_crc_xor_shift`**: Single-bit processing building block
- **`dataint_crc`**: Parent CRC calculation module
- Used together to create flexible CRC calculation systems

## Testing

**No dedicated testbench for this module.** It has no
`val/**/test_dataint_crc_xor_shift_cascade.py`; it is exercised indirectly, through the
tests of the modules that instantiate it:

- `dataint_crc` -- `val/common/test_dataint_crc.py`

Indirect coverage exercises this module only in the configurations its parents elaborate. A parameter or mode no parent uses is untested.

## References

- Peterson, W.W., Brown, D.T. "Cyclic Codes for Error Detection." *Proceedings of the IRE*, 49(1), Jan. 1961. DOI: [10.1109/JRPROC.1961.287814](https://doi.org/10.1109/JRPROC.1961.287814) — cyclic-code shift-register division, unrolled here eight times per byte.
- Albertengo, G., Sisto, R. "Parallel CRC Generation." *IEEE Micro*, 10(5), Oct. 1990. DOI: [10.1109/40.60527](https://doi.org/10.1109/40.60527) — the k-bits-per-clock CRC derivation; this module unrolls the serial step directly instead of precomputing the transition matrix.
- Campobello, G., Patanè, G., Russo, M. "Parallel CRC Realization." *IEEE Transactions on Computers*, 52(10), Oct. 2003. DOI: [10.1109/TC.2003.1234528](https://doi.org/10.1109/TC.2003.1234528) — later general parallel-CRC formulation for arbitrary k and polynomial.
- Moon, T.K. *Error Correction Coding*, 2nd ed., Wiley, 2021, ch. 4 "Cyclic Codes, Rings, and Polynomials" (Sec. 4.9 hardware background, Sec. 4.13 Binary CRC Codes) (textbook treatment; secondary source).
- Indexed in `rtl/common/references/README.md`.

---

## Navigation

- **[← Back to rtl-common Index](index.md)**
- **[← Back to Main Documentation Index](../index.md)**
