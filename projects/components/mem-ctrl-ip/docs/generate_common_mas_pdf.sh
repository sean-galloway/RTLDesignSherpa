#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# common-ip Micro-Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_common_mas_pdf.sh [--rev <version>] [--help]
#
# Example:
#   ./generate_common_mas_pdf.sh --rev 0.1
#
# This script builds the common-ip MAS document
# (DOCX and PDF) from Markdown sources using md_to_docx.py.
# ------------------------------------------------------------

# Default values
REV="0.1"
ASSETS="common_mas/assets"
# Chapters and figures shared by every MAS that builds the same plane with the
# same parameter values (the Micro Architect, 2026-12-27); linked from the
# index as ../shared_mas/...
SHARED_ASSETS="shared_mas/assets"
MAS_INDEX="common_mas/common_mas_index.md"

# Detect repository root (go up from docs/ to repo root: docs -> bridge -> fabric-gen-ip -> components -> projects -> root)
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
  This script generates a DOCX and PDF version of the common-ip MAS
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
OUTPUT_BASENAME="MAS_common-ip_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

# ------------------------------------------------------------
# Run converter
# ------------------------------------------------------------
echo "------------------------------------------------------------"
echo " Generating common-ip Micro-Architecture Specification"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${MAS_INDEX}"
echo "  Assets:      ${ASSETS}"
echo "  Shared:      ${SHARED_ASSETS}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "  Repo Root:   ${REPO_ROOT}"
echo "------------------------------------------------------------"

STYLE_SRC="common_mas/common_mas_styles.yaml"

# Build-time styles copy: stamp today's date and the requested revision
# onto the title page (the checked-in YAML holds placeholders only).
BUILD_STYLE="${STYLE_SRC%.yaml}.build.yaml"
sed -e "s/^  date: .*/  date: \"$(date +'%B %-d, %Y')\"/" \
    -e "s/\(Specification\) [0-9][0-9.]*\"/\1 ${REV}\"/" \
    "${STYLE_SRC}" > "${BUILD_STYLE}"
trap 'rm -f "${BUILD_STYLE}"' EXIT

# ------------------------------------------------------------
# Build tree: shared-chapter table and figure numbers
# ------------------------------------------------------------
# Every plane chapter of this book lives under shared_mas/ and is included by
# the controller books too, at a different chapter number in each, so table
# and figure numbers there carry a two-letter prefix that the build replaces
# with this book's chapter number.
# Chapter numbers are the book's own H1 order: the index is chapter 1 and each
# markdown file the index includes is one chapter (confirmed against the
# built PDF's table of contents).
AX_CHAPTER=5    # shared_mas/ch_axi4_plane
SC_CHAPTER=6    # shared_mas/ch_store_cam
SB_CHAPTER=7    # shared_mas/ch_store_bank_fifo
SP_CHAPTER=8    # shared_mas/ch_scheduler_plane/01_scheduler_plane.md
IN_CHAPTER=9    # shared_mas/ch_init_plane
XI1_CHAPTER=10  # shared_mas/ch_xddr4_init_refresh/01_xddr4_init_mode.md
TR_CHAPTER=11   # shared_mas/ch_training_plane_ddr2
TG_CHAPTER=12   # shared_mas/ch_training_plane_shell
RS_CHAPTER=13   # shared_mas/ch_ras_plane
DA_CHAPTER=14   # shared_mas/ch_dfi_2p1_plane
DB_CHAPTER=15   # shared_mas/ch_dfi_3p1_plane
DC_CHAPTER=16   # shared_mas/ch_dfi_4p0_plane
PC_CHAPTER=17   # shared_mas/ch_perf_counters
OC_CHAPTER=18   # shared_mas/ch_ocelus_plane
SR_CHAPTER=19   # shared_mas/ch_sched_registers
CV_CHAPTER=20   # shared_mas/ch_scheduler_plane/02_convergence_proposed.md
BUILD_TREE=".build_common_mas"
rm -rf "${BUILD_TREE}"
trap 'rm -f "${BUILD_STYLE}"; rm -rf "${BUILD_TREE}"' EXIT
for book in common_mas shared_mas granite_mas gabbro_mas pumice_mas scoria_mas andesite_mas; do
  mkdir -p "${BUILD_TREE}/${book}"
  ln -s "../../${book}/assets" "${BUILD_TREE}/${book}/assets"
done
(cd common_mas && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/common_mas")
(cd shared_mas && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/shared_mas")
SED_ARGS=()
for p in AX SC SB SP IN TR TG RS DA DB DC PC OC SR CV; do
  v="${p}_CHAPTER"
  SED_ARGS+=(-e "s/\\b${p}\\.\\([0-9]\\)/${!v}.\\1/g")
done
# Only the first XI file (init and mode registers) is in this book: figures
# XI.1-3 and tables XI.1-9. The second file's numbers (XI.4-6, XI.10-15) have
# no chapter here; a citation of them is mapped to the first chapter so no
# bare prefix survives, and is reported by the post-build check if it occurs.
XI_PERL="s/\\bXI\\.([0-9]+)/${XI1_CHAPTER}.\$1/g"
# Shared chapters and the book's own chapters (which cite shared tables and
# figures by prefix too) get the same rewrite.
for d in shared_mas common_mas; do
  find "${BUILD_TREE}/${d}" -name '*.md' -exec sed -i "${SED_ARGS[@]}" {} +
  find "${BUILD_TREE}/${d}" -name '*.md' -exec perl -pi -e "${XI_PERL}" {} +
done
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
  --assets-dir "${SHARED_ASSETS}/wavedrom" \
  --quiet


echo
echo "Done: Generated ${OUTPUT_DOCX} and ${OUTPUT_PDF}"
