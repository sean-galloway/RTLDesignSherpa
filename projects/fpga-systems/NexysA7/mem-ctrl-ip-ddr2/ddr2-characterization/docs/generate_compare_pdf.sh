#!/usr/bin/env bash
# Build the LiteDRAM / granite / pumice comparison PDF (and DOCX) into the IP
# group docs folder (../../docs), from the markdown record in ../char_results. Same pipeline,
# fonts and title header as generate_guide_pdf.sh.
#
#   ./generate_compare_pdf.sh
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(git -C "${SCRIPT_DIR}" rev-parse --show-toplevel)"
DOC="compare_three_way"
OUTPUT_BASENAME="LiteDRAM_granite_pumice_Comparison_2026-12-18"
# Deliverables live in the IP group docs/ (<board>/<ip group>/docs, Micro Architect 2026-12-18)
OUT_DIR="${SCRIPT_DIR}/../../docs"

cd "${SCRIPT_DIR}"
echo "Generating ${OUTPUT_BASENAME}.pdf from ${DOC}/${DOC}_index.md"

python3 "${REPO_ROOT}/bin/md_to_docx.py" \
  "${DOC}/${DOC}_index.md" "${OUT_DIR}/${OUTPUT_BASENAME}.docx" \
  --style "${DOC}/${DOC}_styles.yaml" \
  --title-page "ddr2_char_guide/title.md" \
  --expand-index \
  --skip-index-content \
  --toc \
  --number-sections \
  --pdf \
  --lot \
  --lof \
  --narrow-margins \
  --assets-dir "../char_results" \
  --pdf-engine=lualatex \
  --mainfont "Noto Serif" \
  --monofont "Noto Sans Mono" \
  --sansfont "Noto Sans" \
  --mathfont "Noto Serif" \
  --quiet

echo "Done: ${OUTPUT_BASENAME}.docx and ${OUTPUT_BASENAME}.pdf"
