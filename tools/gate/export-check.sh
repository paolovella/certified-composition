#!/usr/bin/env bash
# Gate route 2 (P0-02): export the root workspace and replay the export through every kernel the
# toolchain bundles, each run directly.
#
#   tools/gate/export-check.sh [EXPORT.ndjson]   (run from anywhere; exports if no file is given)
#
# Why not `lake check --paranoid`: Lean 4.35's Lake runs nanoda with `num_threads: 4` and a cleared
# environment, and on conf-typing nanoda's worker threads overflow their stacks whatever
# RUST_MIN_STACK says. One thread with an unlimited main stack checks it (S-435, P0-02 Log). Route 1
# (`lake check` from the repo root, in its sandbox) stays the primary gate; this route adds the
# five external kernels.
#
# Limit, stated where the gate is: an accepted export shows the export is well-typed with the
# allowed axioms. It does not show the export is this project. Here the export is built by this
# script from the checked-out tree, outside the sandbox.
#
# Scheduling (ROUTE2-01 (d)): at most EXPORT_CHECK_JOBS checks at once (default: the CPU count),
# started longest first, the next as one finishes. Six side by side on 4 CPUs took 491 s where the
# slowest alone took 299 s; scheduled, 357 s (bench/route2/). Every check still reads the whole export.
#
# The cache (ROUTE2-01 (e)): once all seven checks accept an export, an entry is written under a key,
# the sha256 of the export's bytes, of the six checker binaries, of export-axioms.py and of this
# script (which holds the settings). A run whose key has an entry naming all seven as accepting runs
# none of them. A refusal is never written, nor is a run restricted by EXPORT_CHECK_ONLY.
# EXPORT_CHECK_NOCACHE=1 checks in full and writes nothing.
#   Trusted base, stated where the gate is: the cache lives in $EXPORT_CHECK_CACHE (default
#   ~/.cache/certified-composition/export-check), outside the tree, so no commit can carry an entry.
#   Whoever can write that directory can forge an acceptance for one key. The runner's filesystem
#   was already trusted, since it holds the toolchain. A scheduled adversary runs with NOCACHE.
#
# EXPORT_CHECK_BIN replaces the bundled checkers by stand-ins; only the cache witness
# (tools/gate/export-cache-witness.sh) sets it. With it set, the last line says "stand-in", so the
# ci step, which requires "all kernels accept", cannot pass on stand-ins.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
gate="$PWD/tools/gate"
standin=""
if [ -n "${EXPORT_CHECK_BIN:-}" ]; then bin="$EXPORT_CHECK_BIN"; standin="stand-in "
else bin="$(lake env printenv LEAN_SYSROOT 2>/dev/null || dirname "$(dirname "$(elan which lean)")")/bin"; fi
[ -x "$bin/leanchecker-paranoid" ] || { echo "export-check: ABSENT: bundled checkers not found in $bin"; exit 2; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
exp="${1:-}"
if [ -z "$exp" ]; then
  exp="$tmp/export.ndjson"
  lake build >/dev/null 2>&1 || { echo "export-check: root workspace does not build"; exit 1; }
  lake env leanexport CertifiedComposition > "$exp" || { echo "export-check: leanexport failed"; exit 1; }
fi
cat > "$tmp/nanoda.json" <<EOF
{"export_file_path": "$exp", "use_stdin": false,
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": false, "num_threads": 1,
 "nat_extension": true, "string_extension": true, "print_success_message": true}
EOF
# EXPORT_CHECK_ONLY="axioms nanoda" restricts the run to those checks; only the refused witness
# (tools/gate/witness.sh) uses it, and the real gate never sets it.
only="${EXPORT_CHECK_ONLY:-}"
# The checks, longest first (the order of their times alone, bench/route2/whole.tsv).
order=(lean4lean paranoid nanoda lean con-leche con-ron axioms)
cmd() {  # cmd NAME: run one check in the foreground; its verdict is its exit code
  case "$1" in
    axioms)    python3 "$gate/export-axioms.py" "$exp" ;;
    lean)      "$bin/leanchecker" --silent --from-export "$exp" ;;
    paranoid)  "$bin/leanchecker-paranoid" --silent --from-export "$exp" ;;
    lean4lean) "$bin/lean4lean" --import "$exp" ;;
    nanoda)    bash -c 'ulimit -s unlimited && exec "$0" "$1"' "$bin/nanoda_bin" "$tmp/nanoda.json" ;;
    con-leche) "$bin/con-leche" "$exp" ;;
    con-ron)   "$bin/con-ron" "$exp" ;;
  esac
}
names=()
for name in "${order[@]}"; do
  if [ -n "$only" ] && [[ " $only " != *" $name "* ]]; then continue; fi
  names+=("$name")
done

# The cache key. Every input that can change a verdict is in it; the settings are in this script.
cache="${EXPORT_CHECK_CACHE:-$HOME/.cache/certified-composition/export-check}"
usecache=1
[ "${EXPORT_CHECK_NOCACHE:-0}" = 1 ] && usecache=0
[ -n "$only" ] && usecache=0
key=""
if [ "$usecache" = 1 ]; then
  {
    echo "export $(sha256sum < "$exp" | cut -d' ' -f1)"
    for f in leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
      echo "$f $(sha256sum < "$bin/$f" | cut -d' ' -f1)"
    done
    echo "export-axioms.py $(sha256sum < "$gate/export-axioms.py" | cut -d' ' -f1)"
    echo "export-check.sh $(sha256sum < "$gate/export-check.sh" | cut -d' ' -f1)"
  } > "$tmp/manifest"
  key=$(sha256sum < "$tmp/manifest" | cut -d' ' -f1)
  entry="$cache/$key"
  # A hit: the entry holds this manifest, then exactly one "accepts NAME" line per check.
  if [ -f "$entry" ] &&
     [ "$(head -n 9 "$entry")" = "$(cat "$tmp/manifest")" ] &&
     [ "$(tail -n +10 "$entry")" = "$(printf 'accepts %s\n' "${order[@]}")" ]; then
    echo "export-check: cache hit $key"
    for name in "${order[@]}"; do echo "export-check: $name accepts (cached)"; done
    echo "export-check: all ${standin}kernels accept"
    exit 0
  fi
fi

# A miss: the checks, at most $jobs at a time, longest first.
jobs="${EXPORT_CHECK_JOBS:-$(nproc 2>/dev/null || echo 1)}"
[[ "$jobs" =~ ^[1-9][0-9]*$ ]] || { echo "export-check: EXPORT_CHECK_JOBS must be a positive integer, not '$jobs'"; exit 2; }
running=0
for name in "${names[@]}"; do
  if [ "$running" -ge "$jobs" ]; then wait -n; running=$((running - 1)); fi
  ( cmd "$name" > "$tmp/$name.log" 2>&1; echo $? > "$tmp/$name.rc" ) &
  running=$((running + 1))
done
wait
fail=0
for name in "${names[@]}"; do
  rc=$(cat "$tmp/$name.rc" 2>/dev/null || echo "no verdict")
  if [ "$rc" = 0 ]; then echo "export-check: $name accepts"
  else echo "export-check: $name REJECTS (exit $rc): $(tail -1 "$tmp/$name.log")"; fail=1; fi
done
if [ "$fail" = 0 ] && [ -z "$only" ]; then
  if [ "$usecache" = 1 ]; then  # written whole, then moved, so a reader never sees half an entry
    mkdir -p "$cache" &&
      { cat "$tmp/manifest"; printf 'accepts %s\n' "${order[@]}"; } > "$cache/.$key.$$" &&
      mv "$cache/.$key.$$" "$cache/$key" && echo "export-check: cached as $key"
  fi
  echo "export-check: all ${standin}kernels accept"
fi
exit "$fail"
