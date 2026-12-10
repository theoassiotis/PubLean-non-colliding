#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
[[ $(uname -s) == Linux ]]
command -v bwrap >/dev/null
bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
case "${1:-}" in
  '') configs=(comparators/{Collision,Doob,Limits}/config.json) ;;
  --independent) configs=(comparators/Collision/nanoda.json) ;;
  *) echo "Usage: $0 [--independent]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]]
mkdir -p .lake/release-verification
logs=$(mktemp -d .lake/release-verification/comparator.XXXXXX)
for config in "${configs[@]}"; do
  name=$(basename "$(dirname "$config")")
  status=0
  timeout "${COMPARATOR_TIMEOUT:-45m}" lake comparator --config "$config" > "$logs/$name.log" 2>&1 || status=$?
  printf '%s\t%s\n' "$name" "$status" | tee -a "$logs/status.tsv"
  tail -n 10 "$logs/$name.log"
  (( status == 0 )) || exit "$status"
done
