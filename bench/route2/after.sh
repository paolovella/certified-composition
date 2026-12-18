#!/usr/bin/env bash
# ROUTE2-01 step 4 for (d) and (e): the real gate, three times, on a cache of its own.
#   1. cold: build, export, the six checks scheduled; an entry is written
#   2. warm: the same tree; a hit
#   3. a comment added to an l-core program module and built: the export's bytes should not change, so a hit
# Prints each run's seconds and last lines. The comment is removed at the end, whatever happens.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
export EXPORT_CHECK_CACHE="${1:?cache dir}"
f=l-core/LCore/Slice2/AddBytes.lean
trap 'git checkout -- "$f"' EXIT
one() {
  local t; t=$(date +%s)
  bash tools/gate/export-check.sh > "$EXPORT_CHECK_CACHE.out" 2>&1; local rc=$?
  echo "$1: exit $rc, $(( $(date +%s) - t )) s"; grep -E 'cache hit|cached as|REJECTS|all kernels' "$EXPORT_CHECK_CACHE.out"
}
one cold
one warm
echo "-- a comment that changes no declaration" >> "$f"
( cd l-core && lake build >/dev/null 2>&1 ) || echo "l-core did not build"
one comment
