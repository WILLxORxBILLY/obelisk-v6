#!/usr/bin/env bash
# The full gate now lives in tools/check.sh; this path is kept so `bash scripts/check.sh` works.
exec bash "$(dirname "$0")/../tools/check.sh" "$@"
