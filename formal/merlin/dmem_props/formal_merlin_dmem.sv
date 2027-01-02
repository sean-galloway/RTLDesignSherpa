// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: formal_merlin_dmem
// Purpose: data-memory consistency for merlin_core, which the riscv-formal
//          set does not check (merlin-rv32i TASK-006).  One solver-chosen
//          word is modelled twice: mem_q as the data port writes it (MEM
//          stage), arch_q as the retired RVFI stores write it (WB).
//
//          * every retired load of that word returns arch_q, so loads and
//            stores take effect in program order;
//          * once halted, mem_q equals arch_q, so no store that never
//            retired (squashed behind a trap or a flush) reached memory.
//
//          mem_wait is unbounded: both are safety properties.
//
// Documentation: projects/components/riscv-ip/merlin-rv32i/PRD.md
// Subsystem: riscv-ip/merlin-rv32i

`timescale 1ns / 1ps

module formal_merlin_dmem (
    input logic clk
);

    (* anyseq *)   logic        mem_wait;
    (* anyseq *)   logic [31:0] imem_rdata;
    (* anyseq *)   logic [31:0] dmem_free;
    (* anyconst *) logic [29:0] mon_word;      // the watched word address
    (* anyconst *) logic [31:0] init_word;

    logic rst_n = 1'b0;
    always @(posedge clk) rst_n <= 1'b1;

    logic        halt, dmem_req, rvfi_valid, rvfi_trap;
    logic [31:0] dmem_addr, dmem_wdata, dmem_rdata;
    logic [3:0]  dmem_wstrb, rvfi_mem_rmask, rvfi_mem_wmask;
    logic [31:0] rvfi_mem_addr, rvfi_mem_rdata, rvfi_mem_wdata;

    merlin_core u_core (
        .clk            (clk),
        .rst_n          (rst_n),
        .mem_wait       (mem_wait),
        .imem_addr      (),
        .imem_addr_next (),
        .imem_rdata     (imem_rdata),
        .dmem_req       (dmem_req),
        .dmem_addr      (dmem_addr),
        .dmem_rdata     (dmem_rdata),
        .dmem_wstrb     (dmem_wstrb),
        .dmem_wdata     (dmem_wdata),
        .halt           (halt),
        .halt_cause     (),
        .rvfi_valid     (rvfi_valid),
        .rvfi_order     (),
        .rvfi_pc_rdata  (),
        .rvfi_pc_wdata  (),
        .rvfi_insn      (),
        .rvfi_trap      (rvfi_trap),
        .rvfi_rs1_addr  (),
        .rvfi_rs2_addr  (),
        .rvfi_rs1_rdata (),
        .rvfi_rs2_rdata (),
        .rvfi_rd_addr   (),
        .rvfi_rd_wdata  (),
        .rvfi_mem_addr  (rvfi_mem_addr),
        .rvfi_mem_rmask (rvfi_mem_rmask),
        .rvfi_mem_wmask (rvfi_mem_wmask),
        .rvfi_mem_rdata (rvfi_mem_rdata),
        .rvfi_mem_wdata (rvfi_mem_wdata)
    );

    // Port-side memory: byte writes, registered write-first read that holds
    // while no request is presented (the merlin_tb_top contract).
    logic        port_hit;
    logic        rd_hit;
    logic [31:0] mem_q, mem_next, rd_q;

    assign port_hit = dmem_req && (dmem_addr[31:2] == mon_word);

    always_comb begin
        mem_next = mem_q;
        for (int b = 0; b < 4; b++)
            if (port_hit && dmem_wstrb[b]) mem_next[8*b +: 8] = dmem_wdata[8*b +: 8];
    end

    always @(posedge clk) begin
        if (!rst_n) begin
            mem_q  <= init_word;
            rd_hit <= 1'b0;
        end else begin
            mem_q <= mem_next;
            if (dmem_req) begin
                rd_hit <= port_hit;
                rd_q   <= mem_next;
            end
        end
    end

    assign dmem_rdata = rd_hit ? rd_q : dmem_free;

    // Retire-side memory and the checks.
    logic        ret_hit;
    logic [31:0] arch_q;
    logic        seen_store, seen_load_after_store;

    assign ret_hit = rvfi_valid && !rvfi_trap && (rvfi_mem_addr[31:2] == mon_word);

    always @(posedge clk) begin
        if (!rst_n) begin
            arch_q                <= init_word;
            seen_store            <= 1'b0;
            seen_load_after_store <= 1'b0;
        end else begin
            if (ret_hit) begin
                for (int b = 0; b < 4; b++) begin
                    if (rvfi_mem_rmask[b])
                        assert (rvfi_mem_rdata[8*b +: 8] == arch_q[8*b +: 8]);
                    if (rvfi_mem_wmask[b])
                        arch_q[8*b +: 8] <= rvfi_mem_wdata[8*b +: 8];
                end
                if (|rvfi_mem_wmask) seen_store <= 1'b1;
                if (seen_store && |rvfi_mem_rmask) seen_load_after_store <= 1'b1;
            end
            if (halt)
                a_no_unretired_store: assert (mem_q == arch_q);
            c_load_after_store: cover (seen_load_after_store);
            c_halt_after_store: cover (halt && seen_store);
        end
    end

endmodule : formal_merlin_dmem
