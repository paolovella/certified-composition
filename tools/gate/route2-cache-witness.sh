#!/usr/bin/env bash
# Accepted and refused witnesses for route 2's cache (ROUTE2-01). The real export-check.sh runs on a
# tiny export with stub checkers, found through a stub `lake` on PATH, so nothing in the gate has a
# hook for tests. Each stub logs that it ran, and refuses an export that contains "refuse-<name>".
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/path" "$tmp/root/bin" "$tmp/root/lib/lean"
printf '#!/bin/sh\necho "%s"\n' "$tmp/root" > "$tmp/path/lake"
for k in leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
  printf '#!/bin/sh\necho %s >> "%s/calls"\n! grep -q "refuse-%s" "%s/e"\n' "$k" "$tmp" "$k" "$tmp" > "$tmp/root/bin/$k"
done
echo lib > "$tmp/root/lib/lean/libx.so"
chmod +x "$tmp/path/lake" "$tmp"/root/bin/*
pass=0; bad=0
# expect NAME RC KERNELS_RUN [VAR=value]: run the check, compare its verdict and how many kernels ran
expect() {
  local name=$1 rc=$2 n=$3 got ran; shift 3
  : > "$tmp/calls"
  env PATH="$tmp/path:$PATH" ROUTE2_CACHE="$tmp/cache" "$@" bash tools/gate/export-check.sh "$tmp/e" > "$tmp/out" 2>&1
  got=$?; ran=$(wc -l < "$tmp/calls")
  if [ "$got" = "$rc" ] && [ "$ran" = "$n" ]; then echo "ok: $name"; pass=$((pass+1))
  else echo "WRONG: $name: exit $got (want $rc), $ran kernels ran (want $n)"; tail -3 "$tmp/out"; bad=$((bad+1)); fi
}
echo one > "$tmp/e"
expect "a partial run checks what it is asked to"          0 1 EXPORT_CHECK_ONLY=nanoda
expect "a partial run stored nothing: full check"          0 6
expect "the same export again: a hit"                      0 0
expect "cache off: full check"                             0 6 ROUTE2_CACHE=off
echo two > "$tmp/e"
expect "another export: full check"                        0 6
echo one > "$tmp/e"; echo "# new build" >> "$tmp/root/bin/con-ron"
expect "a changed checker: full check"                     0 6
echo lib2 > "$tmp/root/lib/lean/libx.so"
expect "a changed Lean library: full check"                0 6
for f in "$tmp"/cache/*; do echo garbage > "$f"; done
expect "entries that do not name their key: full check"    0 6
echo refuse-lean4lean > "$tmp/e"
expect "one kernel refuses: refused"                       1 6
expect "a refusal is not cached: checked and refused again" 1 6
echo '{"in":1,"str":{"pre":0,"str":"planted"}}' > "$tmp/e"; echo '{"axiom":{"name":1}}' >> "$tmp/e"
expect "a planted axiom: refused"                          1 6
# The two places that run a PR's code turn the cache off.
if grep -qF 'ROUTE2_CACHE=off bash tools/ci.sh "$mode"' tools/gate/base-gate.sh &&
   grep -qF '[ "$HEAVY" = 1 ] && export ROUTE2_CACHE=off' tools/ci.sh; then
  echo "ok: the gate and the heavy runner turn the cache off"; pass=$((pass+1))
else echo "WRONG: the gate or the heavy runner may use the cache"; bad=$((bad+1)); fi
echo "route 2 cache witnesses: $pass passed, $bad failed"
[ "$bad" = 0 ]
