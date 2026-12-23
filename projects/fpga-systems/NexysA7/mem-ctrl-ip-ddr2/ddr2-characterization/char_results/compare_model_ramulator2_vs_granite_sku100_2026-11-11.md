# Ramulator 2 DDR2 model beside the measured granite sku100_2026-11-09 and LiteDRAM hx100_2026-10-31 cells

> **Superseded (status 2026-12-20).** A dated record; current figures are in `compare_three_way_2026-12-22.md` beside this file. Granite has run the per-bank FIFO store again since 2026-12-18 (959490acf), with the close-page sibling hold and per-cell host tuning.

Cells are write / read MB/s at the 100 MHz MC clock (DDR2-400 x16 peak 800 MB/s), bandwidth = bytes moved over the
cycles from the first beat in to the last response out, the board host's definition. Model columns are the
Ramulator GenericDDR controller (FR-FCFS) on the DDR2 class at the part's timings (DDR2_MT47H64M16_400_CL3):

- `closed32`: FR-FCFS, close after one column access (auto-precharge), 32-deep queues
- `open32`: FR-FCFS, open page, 32-deep read and write queues, AllBank refresh
- `open32_mc2`: as open32 with every timing constraint rounded up to 2 CK (MC-cycle granular, as the RTL counts)
- `open32_noref`: as open32 without refresh
- `open8`: as open32 with 8-deep queues (granite's seam depth)

| scenario | model closed32 | model open32 | model open32_mc2 | model open32_noref | model open8 | granite defaults | granite open_page | granite close_page | LiteDRAM | granite best / model best |
|---|---|---|---|---|---|---|---|---|---|---|
| incremental_bl4 | 235 / 298 | 781 / 783 | 780 / 783 | 800 / 800 | 781 / 783 | 772 / 773 | 772 / 775 | 80 / 89 | 746 / 756 | 775 / 800 = 0.97x |
| incremental_bl8 | 235 / 298 | 781 / 783 | 780 / 783 | 800 / 800 | 781 / 783 | 772 / 773 | 772 / 775 | 80 / 89 | 746 / 756 | 775 / 800 = 0.97x |
| incremental_bl16 | 235 / 298 | 781 / 783 | 779 / 783 | 800 / 800 | 781 / 783 | 772 / 773 | 772 / 775 | 80 / 89 | 746 / 756 | 775 / 800 = 0.97x |
| row_major_bl4 | 210 / 262 | 781 / 783 | 780 / 783 | 800 / 800 | 781 / 783 | 775 / 778 | 775 / 778 | 78 / 87 | 766 / 776 | 778 / 800 = 0.97x |
| row_major_bl8 | 210 / 262 | 781 / 783 | 780 / 783 | 800 / 800 | 781 / 783 | 775 / 778 | 775 / 778 | 78 / 87 | 766 / 776 | 778 / 800 = 0.97x |
| row_major_bl16 | 210 / 262 | 781 / 783 | 780 / 783 | 800 / 800 | 781 / 783 | 775 / 778 | 775 / 778 | 78 / 87 | 766 / 776 | 778 / 800 = 0.97x |
| col_major_bl4 | 209 / 261 | 329 / 447 | 284 / 392 | 337 / 457 | 329 / 447 | 283 / 389 | 283 / 389 | 82 / 92 | 279 / 388 | 389 / 457 = 0.85x |
| col_major_bl8 | 209 / 261 | 465 / 570 | 418 / 521 | 474 / 582 | 465 / 570 | 416 / 520 | 416 / 520 | 80 / 90 | 409 / 518 | 520 / 582 = 0.89x |
| col_major_bl16 | 209 / 261 | 583 / 660 | 543 / 626 | 595 / 674 | 583 / 660 | 541 / 623 | 541 / 623 | 79 / 88 | 534 / 621 | 623 / 674 = 0.92x |
| col_major_interleaved_bl4 | 771 / 718 | 780 / 781 | 780 / 781 | 800 / 800 | 781 / 782 | 617 / 615 | 615 / 619 | 236 / 259 | 241 / 246 | 619 / 800 = 0.77x |
| col_major_interleaved_bl8 | 665 / 699 | 781 / 782 | 780 / 781 | 800 / 800 | 781 / 782 | 684 / 686 | 688 / 688 | 175 / 229 | 368 / 372 | 688 / 800 = 0.86x |
| col_major_interleaved_bl16 | 681 / 679 | 781 / 783 | 779 / 782 | 800 / 800 | 781 / 783 | 721 / 729 | 729 / 730 | 121 / 160 | 500 / 507 | 730 / 800 = 0.91x |
| mixed_bl8 | 210 / 210 | 337 / 337 | 327 / 327 | 345 / 345 | 295 / 295 | 251 / 283 | 263 / 330 | 48 / 48 | 159 / 159 | 330 / 345 = 0.96x |
| row_thrash_bl8 | 709 / 668 | 779 / 743 | 779 / 781 | 800 / 800 | 781 / 782 | 688 / 688 | 688 / 688 | 175 / 229 | 364 / 368 | 688 / 800 = 0.86x |
| random_bl8 | 659 / 663 | 767 / 760 | 770 / 773 | 786 / 778 | 709 / 746 | 628 / 657 | 635 / 661 | 149 / 190 | 383 / 397 | 661 / 786 = 0.84x |

Model row statistics (read pass, per scenario): hits / misses / conflicts, and the read latency the
controller saw (MC cycles, command accept to data return; the board's rd_avg_latency_cyc includes the
AXI and host path).

| scenario | closed32 rd hits/miss/conf | open32 rd hits/miss/conf | open32_mc2 rd hits/miss/conf | open32_noref rd hits/miss/conf | open8 rd hits/miss/conf | closed32 rd lat | open32 rd lat | open32_mc2 rd lat | open32_noref rd lat | open8 rd lat |
|---|---|---|---|---|---|---|---|---|---|---|
| incremental_bl4 | 130265/131875/0 | 260731/1409/0 | 260729/1411/0 | 261116/8/1016 | 260765/1375/0 | 88.8 | 34.8 | 34.8 | 7.0 | 10.4 |
| incremental_bl8 | 260527/263753/0 | 521459/2821/0 | 521457/2823/0 | 522232/8/2040 | 521529/2751/0 | 88.8 | 34.9 | 34.9 | 7.0 | 10.4 |
| incremental_bl16 | 521053/527507/0 | 1042917/5643/0 | 1042920/5640/0 | 1044464/8/4088 | 1043058/5502/0 | 88.8 | 34.9 | 34.9 | 7.0 | 10.4 |
| row_major_bl4 | 130865/131275/0 | 261796/344/0 | 261796/344/0 | 262139/1/0 | 261796/344/0 | 100.8 | 34.8 | 34.6 | 4.5 | 10.4 |
| row_major_bl8 | 261729/262551/0 | 523593/687/0 | 523592/688/0 | 524279/1/0 | 523593/687/0 | 100.8 | 34.9 | 34.6 | 4.5 | 10.4 |
| row_major_bl16 | 523459/525101/0 | 1047186/1374/0 | 1047185/1375/0 | 1048559/1/0 | 1047186/1374/0 | 100.8 | 34.9 | 34.7 | 4.5 | 10.4 |
| col_major_bl4 | 130660/131480/0 | 196168/438/65534 | 196261/687/65192 | 196605/1/65534 | 196168/438/65534 | 101.0 | 59.9 | 67.8 | 58.7 | 16.9 |
| col_major_bl8 | 261318/262962/0 | 458274/473/65533 | 457716/1031/65533 | 458745/1/65534 | 458274/473/65533 | 101.0 | 47.3 | 51.4 | 46.6 | 13.7 |
| col_major_bl16 | 522634/525926/0 | 981720/1306/65534 | 981595/1717/65248 | 983025/1/65534 | 981720/1306/65534 | 101.0 | 41.1 | 43.0 | 40.6 | 12.0 |
| col_major_interleaved_bl4 | 86524/175616/0 | 130172/66448/65520 | 130379/66240/65521 | 196605/8/65527 | 195749/2410/63981 | 37.8 | 35.1 | 35.5 | 7.0 | 10.4 |
| col_major_interleaved_bl8 | 165771/358509/0 | 455315/5390/63575 | 455233/5435/63612 | 458745/8/65527 | 457601/5389/61290 | 39.0 | 34.9 | 35.0 | 7.0 | 10.4 |
| col_major_interleaved_bl16 | 321427/727133/0 | 978991/10915/58654 | 978903/11008/58649 | 983025/8/65527 | 981136/10913/56511 | 40.2 | 34.9 | 35.0 | 7.0 | 10.4 |
| mixed_bl8 | 452248/571752/0 | 707257/147206/169537 | 737736/122625/163639 | 708934/147683/167383 | 767998/2/256000 | 120.3 | 64.9 | 66.2 | 63.0 | 20.1 |
| row_thrash_bl8 | 323723/700277/0 | 688752/207255/127993 | 704573/191433/127994 | 896000/4/127996 | 893764/5148/125088 | 40.9 | 36.9 | 35.0 | 7.0 | 10.4 |
| random_bl8 | 321310/702690/0 | 763885/148054/112061 | 780387/131547/112066 | 769365/137713/116922 | 902773/12299/108928 | 41.2 | 36.0 | 35.4 | 35.2 | 10.7 |
