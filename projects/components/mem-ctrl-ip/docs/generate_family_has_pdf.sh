#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# mem-ctrl-ip Family Hardware Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_family_has_pdf.sh [--rev <version>] [--help]
#
# Example:
#   ./generate_family_has_pdf.sh --rev 0.1
#
# This script builds the mem-ctrl-ip family HAS document
# (DOCX and PDF) from Markdown sources using md_to_docx.py.
# ------------------------------------------------------------

# Default values
REV="0.1"
ASSETS="family_has/assets"
# This book includes no shared_mas chapter, so it builds straight from the
# source tree (no PC / OC renumbering build tree).
HAS_INDEX="family_has/family_has_index.md"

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
  This script generates a DOCX and PDF version of the mem-ctrl-ip family HAS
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
OUTPUT_BASENAME="HAS_mem-ctrl-family_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

# ------------------------------------------------------------
# Run converter
# ------------------------------------------------------------
echo "------------------------------------------------------------"
echo " Generating mem-ctrl-ip Family Hardware Architecture Specification"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${HAS_INDEX}"
echo "  Assets:      ${ASSETS}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "  Repo Root:   ${REPO_ROOT}"
echo "------------------------------------------------------------"

STYLE_SRC="family_has/family_has_styles.yaml"

# Build-time styles copy: stamp today's date and the requested revision
# onto the title page (the checked-in YAML holds placeholders only).
BUILD_STYLE="${STYLE_SRC%.yaml}.build.yaml"
sed -e "s/^  date: .*/  date: \"$(date +'%B %-d, %Y')\"/" \
    -e "s/\(Specification\) [0-9][0-9.]*\"/\1 ${REV}\"/" \
    "${STYLE_SRC}" > "${BUILD_STYLE}"
trap 'rm -f "${BUILD_STYLE}"' EXIT

# The build runs on a throwaway copy of the Markdown.
BUILD_TREE=".build_family_has"
rm -rf "${BUILD_TREE}"
trap 'rm -f "${BUILD_STYLE}"; rm -rf "${BUILD_TREE}"' EXIT
mkdir -p "${BUILD_TREE}/family_has"
ln -s "../../family_has/assets" "${BUILD_TREE}/family_has/assets"
(cd family_has && find . -name '*.md' -print0 | cpio -0pdm --quiet "../${BUILD_TREE}/family_has")
BUILD_INDEX="${BUILD_TREE}/${HAS_INDEX}"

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
  --quiet


echo
echo "Done: Generated ${OUTPUT_DOCX} and ${OUTPUT_PDF}"
