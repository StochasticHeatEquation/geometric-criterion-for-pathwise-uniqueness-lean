#!/usr/bin/env bash
set -euo pipefail
# Usage: LEAN_BIN=/path/to/lean-4.37.0-linux/bin/lean bash verification/run-cold.sh SOURCE RECEIPTS
# Work directory is RECEIPTS.work, fresh and separate from the source.
[[ $# = 2 ]] || { echo 'Usage: run-cold.sh SOURCE RECEIPTS' >&2; exit 2; }
: "${LEAN_BIN:?Set LEAN_BIN to the stock Lean 4.37.0 executable}"
args=()
if [[ -n ${LEAN_MEMORY_BUDGET_GIB:-} ]]; then args+=(--memory-budget-gib "$LEAN_MEMORY_BUDGET_GIB"); fi
exec python3 "$1/verification/run-cold.py" "$1" "$2.work" --receipts "$2" --lean "$LEAN_BIN" --jobs "${LEAN_JOBS:-22}" "${args[@]}"
