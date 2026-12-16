#!/usr/bin/env bash
# Mirror the Lynx library's built Lean artifacts into the dump wrapper's build
# dir, so the language server (and `lake build dump`) resolve `import Lynx…`
# without rebuilding Lynx. Run after any pin bump recompiles Lynx.
#
#   scripts/leanlsp-mirror.sh [worktree=/tmp/proof-work/ash_strangler]
set -euo pipefail
ROOT="${1:-/tmp/proof-work/ash_strangler}"
SRC="$ROOT/deps/lynx/Lean/.lake/build/lib/lean"
DST="$ROOT/.lake/build/lib/lean"
# The dump wrapper builds these itself; Lynx's build dir must not clobber them.
DUMP_OWNED="Elixir Erlang UuidTables"
[ -d "$SRC" ] || { echo "no Lynx build at $SRC — run the laws once first" >&2; exit 1; }
mkdir -p "$DST"
for entry in "$SRC"/*; do
  name=$(basename "$entry")
  skip=""
  for owned in $DUMP_OWNED; do [ "$name" = "$owned" ] && skip=1; done
  [ -n "$skip" ] && continue
  rm -rf "$DST/$name"
  cp -rL "$entry" "$DST/$name"
done
echo "mirrored Lynx artifacts into $DST"
