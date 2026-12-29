#!/bin/bash
#SBATCH --account=yushilingroup
#SBATCH --partition=cpu
#SBATCH --job-name=fg-issue-dry
#SBATCH --ntasks=1
#SBATCH --nodes=1
#SBATCH --cpus-per-task=1
#SBATCH --time=00:05:00
#SBATCH --output=fg-%j.log
set -euo pipefail
umask 077
unset HTTP_PROXY HTTPS_PROXY ALL_PROXY http_proxy https_proxy all_proxy NO_PROXY no_proxy
export PATH=/usr/bin:/bin PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1
W=$(mktemp -d "${TMPDIR:-/tmp}/fg-issue-preview.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
export HOME="$W" TMPDIR="$W" CODEX_HOME="$W/unused"
python_exe=$1
shift
"$python_exe" -I -B tools/formal_geyser/preview.py "$@"
