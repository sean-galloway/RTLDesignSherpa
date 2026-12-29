#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# pumice (DDR2 research) Micro-Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_pumice_mas_pdf.sh [--rev <version>] [--help]
#
# Example:
#   ./generate_pumice_mas_pdf.sh --rev 0.1
#
# This script builds the pumice MAS document
# (DOCX and PDF) from Markdown sources using md_to_docx.py.
# ------------------------------------------------------------

# Default values
REV="0.1"
ASSETS="pumice_mas/assets"
# Chapters and figures shared by every MAS that builds the same plane with the
# same parameter values (the Micro Architect, 2026-12-27); linked from the
# index as ../shared_mas/...
SHARED_ASSETS="shared_mas/assets"
MAS_INDEX="pumice_mas/pumice_mas_index.md"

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
  This script generates a DOCX and PDF version of the pumice MAS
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
OUTPUT_BASENAME="MAS_ddr2-research-pumice_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

# ------------------------------------------------------------
# Run converter
# ------------------------------------------------------------
echo "------------------------------------------------------------"
echo " Generating pumice (DDR2 research) Micro-Architecture Specification"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${MAS_INDEX}"
echo "  Assets:      ${ASSETS}"
echo "  Shared:      ${SHARED_ASSETS}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "  Repo Root:   ${REPO_ROOT}"
echo "------------------------------------------------------------"

STYLE_SRC="pumice_mas/pumice_mas_styles.yaml"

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
# The performance-counter and Ocelus chapters are shared with the granite and gabbro books
# and sit at a different chapter number in each book, so their table and
# figure numbers are written "PC.n" / "OC.n" in the Markdown (captions and
# references alike). The
# list of figures only picks up a caption whose number is numeric, so the
# build runs on a copy of the Markdown in which the prefix is this book's
# chapter number. The copy keeps the directory layout (so the index's
# ../shared_mas links resolve) and links the asset directories back to the
# real ones (so every image path resolves as it does in the source tree).
PC_CHAPTER=12   # shared_mas/ch_perf_counters in the pumice book
OC_CHAPTER=15   # shared_mas/ch_ocelus_plane in the pumice book
AX_CHAPTER=7    # shared_mas/ch_axi4_plane (the single axi4-plane)
TR_CHAPTER=12   # shared_mas/ch_training_plane_ddr2 in the pumice book
SC_CHAPTER=9    # shared_mas/ch_store_cam in the pumice book
SR_CHAPTER=19   # shared_mas/ch_sched_registers, the last chapter of the pumice book
BUILD_TREE=".build_pumice_mas"
rm -rf "${BUILD_TREE}"
trap 'rm -f "${BUILD_STYLE}"; rm -rf "${BUILD_TREE}"' EXIT
for book in pumice_mas shared_mas granite_mas gabbro_mas; do
  mkdir -p "${BUILD_TREE}/${book}"
  ln -s "../../${book}/assets" "${BUILD_TREE}/${book}/assets"
done
(cd pumice_mas && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/pumice_mas")
(cd shared_mas  && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/shared_mas")
find "${BUILD_TREE}/shared_mas" -name '*.md' -exec sed -i \
  -e "s/\bSR\.\([0-9]\)/${SR_CHAPTER}.\1/g" \
  -e "s/\bPC\.\([0-9]\)/${PC_CHAPTER}.\1/g" \
  -e "s/\bOC\.\([0-9]\)/${OC_CHAPTER}.\1/g" \
  -e "s/\bTR\.\([0-9]\)/${TR_CHAPTER}.\1/g" \
  -e "s/\bSC\.\([0-9]\)/${SC_CHAPTER}.\1/g" \
  -e "s/\bAX\.\([0-9]\)/${AX_CHAPTER}.\1/g" {} +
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
