// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: merlin_fig_tb
// Purpose: Trace harness for the merlin HAS/MAS figures.  Runs merlin_core
//          inside the DV memory wrapper (merlin_tb_top) and prints one line
//          per clock cycle, sampled at the falling edge (every register
//          holds its value for the cycle, every combinational net has
//          settled).  gen_merlin_figures.py builds it with Verilator, runs
//          one short program per figure and draws the cycle grids and
//          waveforms from the printed trace, so every figure cell is a
//          value the RTL produced.
//
//          Plusargs: +imem=<hex>  +cycles=<n>  +wait_at=<cycle> +wait_len=<n>
//
// Not part of any filelist and not a DV test: documentation tooling only.

`timescale 1ns / 1ps

module merlin_fig_tb;
    logic clk = 1'b0;
    logic rst_n = 1'b0;
    logic mem_wait = 1'b0;
    always #5 clk = ~clk;

    int cyc = 0;
    int ncyc = 40;
    int wait_at = -1;
    int wait_len = 0;

    merlin_tb_top dut (
        .clk(clk), .rst_n(rst_n), .mem_wait(mem_wait),
        .halt(), .halt_cause(), .dmem_req(), .dmem_addr(), .dmem_wstrb(),
        .dmem_wdata(), .rvfi_valid(), .rvfi_order(), .rvfi_pc_rdata(),
        .rvfi_pc_wdata(), .rvfi_insn(), .rvfi_trap(), .rvfi_rs1_addr(),
        .rvfi_rs2_addr(), .rvfi_rs1_rdata(), .rvfi_rs2_rdata(),
        .rvfi_rd_addr(), .rvfi_rd_wdata(), .rvfi_mem_addr(),
        .rvfi_mem_rmask(), .rvfi_mem_wmask(), .rvfi_mem_rdata(),
        .rvfi_mem_wdata(), .tb_mem_we(1'b0), .tb_mem_addr('0),
        .tb_mem_wdata('0));

    // the falling edge: sample the cycle
    always @(negedge clk) begin
        if (rst_n) begin
            $display("CYC %0d pc=%h ifid=%0d:%h idex=%0d:%h exmem=%0d:%h memwb=%0d:%h stall_lu=%0d stall_ldbr=%0d ex_flush=%0d halt_now=%0d halt=%0d halt_cause=%0h rvfi_valid=%0d rvfi_trap=%0d rvfi_pc=%h mem_wait=%0d dmem_req=%0d dmem_addr=%h dmem_wstrb=%h dmem_wdata=%h dmem_rdata=%h fwd_a=%0d fwd_b=%0d id_fwd_a=%0d id_fwd_b=%0d wb_wen=%0d wb_rd=%0d wb_data=%h imem_next=%h arst=%0d",
                cyc,
                dut.u_merlin_core.pc,
                dut.u_merlin_core.if_id_q.valid, dut.u_merlin_core.if_id_q.pc,
                dut.u_merlin_core.id_ex_q.valid, dut.u_merlin_core.id_ex_q.pc,
                dut.u_merlin_core.ex_mem_q.valid, dut.u_merlin_core.ex_mem_q.pc,
                dut.u_merlin_core.mem_wb_q.valid, dut.u_merlin_core.mem_wb_q.pc,
                dut.u_merlin_core.stall_lu, dut.u_merlin_core.stall_ldbr,
                dut.u_merlin_core.ex_flush, dut.u_merlin_core.halt_now,
                dut.u_merlin_core.halt, dut.u_merlin_core.halt_cause,
                dut.u_merlin_core.rvfi_valid, dut.u_merlin_core.rvfi_trap,
                dut.u_merlin_core.rvfi_pc_rdata, mem_wait,
                dut.u_merlin_core.dmem_req, dut.u_merlin_core.dmem_addr,
                dut.u_merlin_core.dmem_wstrb, dut.u_merlin_core.dmem_wdata,
                dut.u_merlin_core.dmem_rdata,
                dut.u_merlin_core.ex_fwd_a, dut.u_merlin_core.ex_fwd_b,
                dut.u_merlin_core.id_fwd_a, dut.u_merlin_core.id_fwd_b,
                dut.u_merlin_core.wb_rd_wen_eff, dut.u_merlin_core.wb_rd_addr,
                dut.u_merlin_core.wb_rd_wdata,
                dut.u_merlin_core.imem_addr_next, dut.u_merlin_core.w_aresetn);
        end
    end

    // mem_wait is driven between edges, as a memory system would drive it
    always @(posedge clk) begin
        if (rst_n) begin
            cyc <= cyc + 1;
            mem_wait <= (wait_at >= 0) && (cyc + 1 >= wait_at) && (cyc + 1 < wait_at + wait_len);
        end
    end

    initial begin
        void'($value$plusargs("cycles=%d", ncyc));
        void'($value$plusargs("wait_at=%d", wait_at));
        void'($value$plusargs("wait_len=%d", wait_len));
        repeat (2) @(posedge clk);
        rst_n = 1'b1;
        repeat (ncyc) @(posedge clk);
        $finish;
    end
endmodule : merlin_fig_tb
