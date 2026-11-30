# gatling_mas — micro-architecture spec

Index: `gatling_mas_index.md`; build with `../generate_mas_pdf.sh --rev <v>`.
Covers the rotation, the context register files, the per-context memory
system, halts and run control, the Xcell unit and the tetrad wrapper, the
common-rv32i blocks as gatling instantiates them (their internals are the
common-rv32i MAS), verification and the board result. The decision tables
are the workbook `../gatling_signal_contracts.xlsx`
(`../gen_gatling_contracts_kmaps.py`).
