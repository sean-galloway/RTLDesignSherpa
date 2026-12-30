#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# diorite (DDR4 perf-efficient) Micro-Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_diorite_mas_pdf.sh [--rev <version>] [--help]
#
# Example:
#   ./generate_diorite_mas_pdf.sh --rev 0.1
#
# This script builds the diorite MAS document
# (DOCX and PDF) from Markdown sources using md_to_docx.py.
# ------------------------------------------------------------

# Default values
REV="0.1"
ASSETS="diorite_mas/assets"
# Chapters and figures shared by every MAS that builds the same plane with the
# same parameter values (the Micro Architect, 2026-12-27); linked from the
# index as ../shared_mas/...
SHARED_ASSETS="shared_mas/assets"
MAS_INDEX="diorite_mas/diorite_mas_index.md"

# Detect repository root (docs -> mem-ctrl-ip -> components -> projects -> repo root)
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../../../.." && pwd)"

# ------------------------------------------------------------
# Parse command line arguments
# ------------------------------------------------------------
show_help() {
  cat <<EOF
Usage: $0 [OPTIONS]

Options:
  -r, --rev <version>    Set document revision (default: ${REV})
  -h, --help             Show this help message and exit

Example:
  $0 --rev 0.1

Description:
  This script generates a DOCX and PDF version of the diorite MAS
  by invoking the md_to_docx.py converter. It stitches together the Markdown
  chapters, applies page breaks, and includes assets for images and diagrams.
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    -r|--rev)
      REV="${2:-}"
      if [[ -z "$REV" ]]; then
        echo "Error: Missing value for --rev" >&2
        exit 1
      fi
      shift 2
      ;;
    -h|--help)
      show_help
      exit 0
      ;;
    *)
      echo "Error: Unknown argument '$1'" >&2
      echo "Use '$0 --help' for usage."
      exit 1
      ;;
  esac
done

# ------------------------------------------------------------
# Build filenames dynamically
# ------------------------------------------------------------
OUTPUT_BASENAME="MAS_ddr4-perf-efficient-diorite_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

# ------------------------------------------------------------
# Run converter
# ------------------------------------------------------------
echo "------------------------------------------------------------"
echo " Generating diorite (DDR4 perf-efficient) Micro-Architecture Specification"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${MAS_INDEX}"
echo "  Assets:      ${ASSETS}"
echo "  Shared:      ${SHARED_ASSETS}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "  Repo Root:   ${REPO_ROOT}"
echo "------------------------------------------------------------"

STYLE_SRC="diorite_mas/diorite_mas_styles.yaml"

# Build-time styles copy: stamp today's date and the requested revision
# onto the title page (the checked-in YAML holds placeholders only).
BUILD_STYLE="${STYLE_SRC%.yaml}.build.yaml"
sed -e "s/^  date: .*/  date: \"$(date +'%B %-d, %Y')\"/" \
    -e "s/\(Specification\) [0-9][0-9.]*\"/\1 ${REV}\"/" \
    "${STYLE_SRC}" > "${BUILD_STYLE}"
trap 'rm -f "${BUILD_STYLE}"' EXIT

# The shared chapters (shared_mas) label their figures and tables PC.n / OC.n
# in the source; the book's own chapter numbers are substituted in a temporary
# copy so the lists of figures and tables pick them up.
PC_CHAPTER=19   # shared_mas/ch_perf_counters in the diorite book
OC_CHAPTER=20   # shared_mas/ch_ocelus_plane
AX_CHAPTER=7    # shared_mas/ch_axi4_plane (the single axi4-plane)
SB_CHAPTER=8    # shared_mas/ch_store_bank_fifo
XI1_CHAPTER=14  # shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md
XI2_CHAPTER=15  # shared_mas/ch_xddr4_init_refresh/02_xddr4_refresh_zq.md
DC_CHAPTER=16   # shared_mas/ch_dfi_4p0_plane
XT_CHAPTER=17   # shared_mas/ch_xddr4_training_plane
SR_CHAPTER=25   # shared_mas/ch_sched_registers, the last chapter of the diorite book
BUILD_TREE=".build_diorite_mas"
rm -rf "${BUILD_TREE}"
trap 'rm -f "${BUILD_STYLE}"; rm -rf "${BUILD_TREE}"' EXIT
for book in shared_mas diorite_mas; do
  mkdir -p "${BUILD_TREE}/${book}"
  ln -s "../../${book}/assets" "${BUILD_TREE}/${book}/assets"
done
(cd diorite_mas && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/diorite_mas")
(cd shared_mas && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/shared_mas")
# prefixes common to every shared chapter
find "${BUILD_TREE}/shared_mas" -name '*.md' -exec sed -i \
  -e "s/\bSR\.\([0-9]\)/${SR_CHAPTER}.\1/g" \
  -e "s/\bPC\.\([0-9]\)/${PC_CHAPTER}.\1/g" \
  -e "s/\bOC\.\([0-9]\)/${OC_CHAPTER}.\1/g" \
  -e "s/\bSB\.\([0-9]\)/${SB_CHAPTER}.\1/g" \
  -e "s/\bAX\.\([0-9]\)/${AX_CHAPTER}.\1/g" \
  -e "s/\bDC\.\([0-9]\)/${DC_CHAPTER}.\1/g" \
  -e "s/\bXT\.\([0-9]\)/${XT_CHAPTER}.\1/g" {} +
# The two XI files are two book chapters but one numbering run (the second
# file continues the first): figures XI.1-3 and tables XI.1-9 are defined in
# the first file, figures XI.4-6 and tables XI.10-15 in the second. Map by
# number, in both files, so cross-references between the files stay right.
for f in "${BUILD_TREE}"/shared_mas/ch_xddr4_init_refresh/0[12]_*.md; do
  perl -pi -e "s/\bFigure XI\.([4-6])\b/Figure ${XI2_CHAPTER}.\$1/g; s/\bTable XI\.(1[0-5])\b/Table ${XI2_CHAPTER}.\$1/g; s/\bXI\.([0-9]+)/${XI1_CHAPTER}.\$1/g" "$f"
done
# The book's own chapters cite those shared tables and figures by their
# shared prefix (for example "Table XI.2", "Table DC.1"): rewrite them the
# same way, or the PDF carries a prefix that is defined nowhere.
find "${BUILD_TREE}/diorite_mas" -name '*.md' -exec sed -i \
  -e "s/\bDC\.\([0-9]\)/${DC_CHAPTER}.\1/g" \
  -e "s/\bXT\.\([0-9]\)/${XT_CHAPTER}.\1/g" {} +
find "${BUILD_TREE}/diorite_mas" -name '*.md' -exec perl -pi -e "s/\bFigure XI\.([4-6])\b/Figure ${XI2_CHAPTER}.\$1/g; s/\bTable XI\.(1[0-5])\b/Table ${XI2_CHAPTER}.\$1/g; s/\bXI\.([0-9]+)/${XI1_CHAPTER}.\$1/g" {} +
BUILD_INDEX="${BUILD_TREE}/${MAS_INDEX}"

python3 "${REPO_ROOT}/bin/md_to_docx.py" \
  "${BUILD_INDEX}" "${OUTPUT_DOCX}" \
  --style "${BUILD_STYLE}" \
  --expand-index \
  --skip-index-content \
  --toc \
  --number-sections \
  --title-page \
  --pdf \
  --lof \
  --lot \
  --pagebreak \
  --narrow-margins \
  --pdf-engine=lualatex \
  --mainfont "Noto Serif" \
  --monofont "Noto Sans Mono" \
  --sansfont "Noto Sans" \
  --mathfont "Noto Serif" \
  --assets-dir "${ASSETS}" \
  --assets-dir "${ASSETS}/images" \
  --assets-dir "${ASSETS}/graphviz" \
  --assets-dir "${ASSETS}/puml" \
  --assets-dir "${ASSETS}/wavedrom" \
  --assets-dir "${SHARED_ASSETS}" \
  --assets-dir "${SHARED_ASSETS}/graphviz" \
  --quiet


echo
echo "Done: Generated ${OUTPUT_DOCX} and ${OUTPUT_PDF}"
