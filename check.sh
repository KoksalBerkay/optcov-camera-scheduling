#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}
"$LEAN" --version
"$LEAN" -DwarningAsError=true -t 0 OptCOVCore.lean
python3 check.py
