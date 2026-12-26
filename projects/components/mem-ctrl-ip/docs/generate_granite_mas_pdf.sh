#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# granite (DDR2 perf-efficient) Micro-Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_granite_mas_pdf.sh [--rev <version>] [--help]
#
# Example:
#   ./generate_granite_mas_pdf.sh --rev 0.1
#
# This script builds the granite MAS document
# (DOCX and PDF) from Markdown sources using md_to_docx.py.
# ------------------------------------------------------------

# Default values
REV="0.1"
ASSETS="granite_mas/assets"
MAS_INDEX="granite_mas/granite_mas_index.md"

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
  This script generates a DOCX and PDF version of the granite MAS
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
OUTPUT_BASENAME="MAS_ddr2-perf-efficient-granite_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

# ------------------------------------------------------------
# Run converter
# ------------------------------------------------------------
echo "------------------------------------------------------------"
echo " Generating granite (DDR2 perf-efficient) Micro-Architecture Specification"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${MAS_INDEX}"
echo "  Assets:      ${ASSETS}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "  Repo Root:   ${REPO_ROOT}"
echo "------------------------------------------------------------"

STYLE_SRC="granite_mas/granite_mas_styles.yaml"

# Build-time styles copy: stamp today's date and the requested revision
# onto the title page (the checked-in YAML holds placeholders only).
BUILD_STYLE="${STYLE_SRC%.yaml}.build.yaml"
sed -e "s/^  date: .*/  date: \"$(date +'%B %-d, %Y')\"/" \
    -e "s/\(Specification\) [0-9][0-9.]*\"/\1 ${REV}\"/" \
    "${STYLE_SRC}" > "${BUILD_STYLE}"
trap 'rm -f "${BUILD_STYLE}"' EXIT

python3 "${REPO_ROOT}/bin/md_to_docx.py" \
  "${MAS_INDEX}" "${OUTPUT_DOCX}" \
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
  --quiet


echo
echo "Done: Generated ${OUTPUT_DOCX} and ${OUTPUT_PDF}"
