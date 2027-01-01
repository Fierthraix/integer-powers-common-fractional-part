#!/usr/bin/env bash
set -euo pipefail
root="${LEAN_POOL_ROOT:-/tmp/lean-josh-ueD5ui}"
export LEAN_NUM_THREADS=2 LC_ALL=C.UTF-8
if [[ -z "${LEAN_BIN:-}" ]]; then
  LEAN_BIN="$root/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
  MATHLIB_LEAN_PATH=$(tr ':' '\n' < "$root/leanpath" | grep -v '/pool/.lake/build/' | paste -sd:)
fi
export LEAN_PATH="$PWD/${LOCAL_BUILD:-build}:${MATHLIB_LEAN_PATH:?}"
exec timeout 120s "$LEAN_BIN" -j2 -DwarningAsError=true "$@"
