#!/usr/bin/env bash
# Build the project and record the environment, the build log, the axioms used
# and a kernel re-check of the compiled module.
#
# Run from the repository root after `lake update` (which also fetches the
# prebuilt Mathlib files) has finished.
set -u
export PATH="$HOME/.elan/bin:$PATH"
MOD="${1:-A325498}"

if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  echo "Prebuilt Mathlib files are missing: run 'lake exe cache get' first."
  exit 1
fi

mkdir -p logs
ENV="logs/$MOD-environment.txt"
{
  echo "date_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "os: $(. /etc/os-release 2>/dev/null; echo "${PRETTY_NAME:-unknown}") ($(uname -srm))"
  echo "lean: $(lean --version)"
  echo "lake: $(lake --version)"
  echo "mathlib_rev: $(python3 -c 'import json;print([p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"]=="mathlib"][0])')"
  echo "source_sha256: $(sha256sum "OeisProofs/$MOD.lean")"
} > "$ENV" 2>&1

lake build 2>&1 | tee "logs/$MOD-build.log"
echo "lake_build_exit: ${PIPESTATUS[0]}" >> "$ENV"

# Re-elaborate the file on its own; its last line prints the axioms used.
lake env lean "OeisProofs/$MOD.lean" > "logs/$MOD-axioms.txt" 2>&1
echo "lean_file_exit: $?" >> "$ENV"

# Replay the compiled module through the Lean kernel checker, if available.
if command -v leanchecker >/dev/null 2>&1 || [ -x "$(dirname "$(lake env which lean 2>/dev/null)")/leanchecker" ]; then
  lake env leanchecker "OeisProofs.$MOD" > "logs/$MOD-leanchecker.txt" 2>&1
  echo "leanchecker_exit: $?" >> "$ENV"
else
  echo "leanchecker_exit: not available" >> "$ENV"
fi

cat "$ENV"
echo CHECK_DONE
