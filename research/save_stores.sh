#!/bin/bash
# save_stores.sh OUT SECONDS SCRIPT:SLICE ... : runs each PureMathBridge/SCRIPT.wls strictly on SLICE, saves its stores as
# OUT/SCRIPT-1.wxf and so on (BRIDGE_SAVE in BridgeChecks.wl), and checks them again in a new kernel. SECONDS limits each of
# the two. A script that fails leaves the others to run, and the exit code is 1. The environment is the bridge scripts', with
# LOADER, optionally, a script that loads what PureMath needs and then the script it is given.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/logs" && out=$(cd "$1" && pwd) || exit 2; limit=$2; shift 2; bad=0
for a in "$@"; do
    name=${a%%:*} slice=${a#*:} start=$(date +%s)
    BRIDGE_SAVE=$out/$name timeout -k 10 "$limit" wolframscript -file ${LOADER:+"$LOADER"} "$here/PureMathBridge/$name.wls" "$slice" > "$out/logs/$name.log" 2>&1; saved=$?
    middle=$(date +%s); again=skipped
    if [ $saved = 0 ]; then timeout -k 10 "$limit" wolframscript -file "$here/RecheckStores.wls" "$out/$name-index.json" > "$out/logs/$name-again.log" 2>&1; again=$?; fi
    [ "$saved$again" = 00 ] || bad=1
    echo "STORES $name  save exit $saved $((middle - start))s  recheck exit $again $(($(date +%s) - middle))s  bytes $(cat "$out/$name"-[0-9]*.{wxf,tte} 2>/dev/null | wc -c)"
    grep -hE 'constants|saved|PROBLEM|FAILED|ALL ' "$out/logs/$name.log" "$out/logs/$name-again.log" 2>/dev/null | cut -c1-300
done
exit $bad
