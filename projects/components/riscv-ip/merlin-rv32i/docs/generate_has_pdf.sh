#!/usr/bin/env bash
set -euo pipefail

# ------------------------------------------------------------
# MERLIN-RV32I Hardware Architecture Specification PDF Generator
# ------------------------------------------------------------
# Usage:
#   ./generate_has_pdf.sh [--rev <version>] [--help]
#
# Builds MERLIN_HAS_v<rev>.docx and .pdf in this directory from
# merlin_has/merlin_has_index.md with bin/md_to_docx.py. --style routes
# the PDF through LibreOffice, so the lists of tables, figures and
# waveforms come from merlin_has_styles.yaml, not from CLI flags.
# Modeled on kestrel-rv32i/docs/generate_has_pdf.sh. May be invoked from
# any directory. Pipeline mechanics: vault/handbook/authoring/doc-generation.md.
#
# Regenerate what the chapters reference first:
#   python3 gen_merlin_figures.py                          (cycle grids, waveforms)
#   merlin_has/assets/graphviz/regenerate_all_graphviz.sh (block diagrams, grids)
# Never run two book builds at once (shared LibreOffice profile).
# ------------------------------------------------------------

REV="0.1"
BOOK="merlin_has"
STEM="MERLIN_HAS"
TITLE="MERLIN-RV32I Hardware Architecture Specification"

ASSETS="${BOOK}/assets"
INDEX="${BOOK}/${BOOK}_index.md"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
RTLDS_ROOT="${RTLDS_ROOT:-$(git -C "${SCRIPT_DIR}" rev-parse --show-toplevel)}"
MD2DOCX="${RTLDS_ROOT}/bin/md_to_docx.py"

if [[ ! -f "${MD2DOCX}" ]]; then
  echo "Error: md_to_docx.py not found at ${MD2DOCX}" >&2
  echo "Set RTLDS_ROOT to the RTLDesignSherpa repo root." >&2
  exit 1
fi

check_python_module() {
  local module="$1"
  local pip_name="$2"
  if ! python3 -c "import ${module}" 2>/dev/null; then
    echo "Error: required Python module '${module}' is not installed." >&2
    echo "Install with: pip install --user ${pip_name}" >&2
    exit 1
  fi
}

check_python_module docx python-docx
check_python_module yaml PyYAML

if ! command -v pandoc >/dev/null 2>&1; then
  echo "Error: 'pandoc' not found in PATH." >&2
  exit 1
fi

if ! command -v soffice >/dev/null 2>&1 && ! command -v libreoffice >/dev/null 2>&1; then
  echo "Error: LibreOffice ('soffice' or 'libreoffice') not found in PATH." >&2
  exit 1
fi

show_help() {
  cat <<HELP
Usage: $0 [OPTIONS]

Options:
  -r, --rev <version>    Set document revision (default: ${REV})
  -h, --help             Show this help message and exit

Environment:
  RTLDS_ROOT    Path to the RTLDesignSherpa repo root
HELP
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

OUTPUT_BASENAME="${STEM}_v${REV}"
OUTPUT_DOCX="${OUTPUT_BASENAME}.docx"
OUTPUT_PDF="${OUTPUT_BASENAME}.pdf"

cd "${SCRIPT_DIR}"

echo "------------------------------------------------------------"
echo " Generating ${TITLE}"
echo "------------------------------------------------------------"
echo "  Version:     ${REV}"
echo "  Input:       ${INDEX}"
echo "  Output:      ${OUTPUT_DOCX} (and ${OUTPUT_PDF})"
echo "------------------------------------------------------------"

# Every image a chapter references must exist as a PNG: a missing one is
# dropped from the PDF without an error.
missing=0
while IFS= read -r ref; do
  if [[ ! -f "${BOOK}/${ref#../}" ]]; then
    echo "Error: missing image ${ref}" >&2
    missing=1
  fi
done < <(grep -ohE '\]\(\.\./assets/[^)]+\.png\)' "${BOOK}"/ch*/*.md | sed -E 's/^\]\(//; s/\)$//')
if [[ ${missing} -ne 0 ]]; then
  exit 1
fi

# Build-time styles copy: stamp today's date and the requested revision
# onto the title page (vault/handbook/authoring/spec-doc-standards.md,
# "Page layout"); the checked-in YAML keeps its own values.
STYLE_SRC="${BOOK}/${BOOK}_styles.yaml"
BUILD_STYLE="${SCRIPT_DIR}/${STYLE_SRC%.yaml}.build.yaml"
sed -e "s/^  date: .*/  date: \"$(date +'%B %-d, %Y')\"/" \
    -e "s/\(Specification\) [0-9][0-9.]*\"/\1 ${REV}\"/" \
    "${STYLE_SRC}" > "${BUILD_STYLE}"
cleanup() { rm -f -- "${BUILD_STYLE}"; }
trap cleanup EXIT

python3 "${MD2DOCX}" \
  "${INDEX}" "${OUTPUT_DOCX}" \
  --style "${BUILD_STYLE}" \
  --expand-index \
  --skip-index-content \
  --toc \
  --number-sections \
  --title-page \
  --pdf \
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
  --assets-dir "${ASSETS}/wavedrom" \
  --quiet

echo
echo "Done: Generated ${OUTPUT_DOCX} and ${OUTPUT_PDF}"
