#!/bin/bash
# shared_stores.sh OUT SECONDS SLICE SCRIPT ... : one shared base for the bridge scripts, OUT/shared-1.wxf, from SLICE, which
# merge_slices.py makes, and what each PureMathBridge/SCRIPT.wls adds to it, OUT/SCRIPT-1.wxf and so on, with the slice
# OUT/SCRIPT-extra.wxf under it where there is one. Then a new kernel imports SLICE again and checks all of the additions over
# it, and the last step writes OUT/shared-1.tte. SECONDS limits each step. LOADER is as in save_stores.sh.
# With OUT/native-extra.wxf the scripts are over the native layer, OUT/native-1.wxf, which NativeLayer.wls makes first.
# With OUT/puremath-extra.wxf too, merge_slices.py's of all the OUT/SCRIPT-extra.wxf, and every script saved, ComposeStores.wls
# puts them together in one store, OUT/composed-index.json, in the order given: a script goes after those it repeats parts of.
# What has its index in OUT is done and not run again, so a run that was stopped goes on where it was; files without an index
# are moved to OUT/incomplete. OUT/rechecked.sha256 has the files that passed the check in a new kernel; an index is checked
# there again only if it or one of its files is not as it was then.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/logs" && out=$(cd "$1" && pwd) || exit 2; limit=$2 slice=$3; shift 3; bad=0 saved=()
run() { local log=$1 start; shift; start=$(date +%s); timeout -k 10 "$limit" wolframscript -file "$@" > "$out/logs/$log.log" 2>&1; local e=$?
    echo "RUN $log exit $e $(($(date +%s) - start))s"; grep -hE '^(checked|read|saved|correspondences|composed|PROBLEM|FAILED|SAVING|ALL )|::' "$out/logs/$log.log" | cut -c1-300; return $e; }
aside() { local f; for f in "$out/$1"-[0-9]*.* "$out/$1-index.json"; do [ -e "$f" ] || continue; mkdir -p "$out/incomplete" && mv -n "$f" "$out/incomplete/$(date +%s)-$(basename "$f")"; done; }
# the files of an index, and whether all of them are as they were when they passed the last step
files() { (cd "$out" && ls "$1-index.json" "$1"-*.wxf 2>/dev/null | grep -v -e '-extra\.wxf$'); }
passed() { local f; [ -s "$out/$1-index.json" ] || return 1; for f in $(files "$1"); do (cd "$out" && sha256sum "$f") | grep -qxFf - "$out/rechecked.sha256" 2>/dev/null || return 1; done; }
if [ -s "$out/shared-index.json" ]; then echo "DONE BEFORE shared"; else
    aside shared; BRIDGE_SAVE=$out/shared run shared ${LOADER:+"$LOADER"} "$here/SharedBase.wls" "$slice" || exit 1
fi
under=$out/shared-index.json
if [ -e "$out/native-extra.wxf" ]; then
    under=$out/native-index.json
    if [ -s "$under" ]; then echo "DONE BEFORE native"; else
        aside native; BRIDGE_EXTRA=$out/native-extra.wxf BRIDGE_SAVE=$out/native run native ${LOADER:+"$LOADER"} "$here/NativeLayer.wls" "$out/shared-index.json" || exit 1
    fi
    saved+=("$under")
fi
for name in "$@"; do
    if [ -s "$out/$name-index.json" ]; then echo "DONE BEFORE $name"; saved+=("$out/$name-index.json"); continue; fi
    aside "$name"
    if [ -e "$out/$name-extra.wxf" ]; then export BRIDGE_EXTRA=$out/$name-extra.wxf; else unset BRIDGE_EXTRA; fi
    if BRIDGE_SAVE=$out/$name run "$name" ${LOADER:+"$LOADER"} "$here/PureMathBridge/$name.wls" "$under"; then saved+=("$out/$name-index.json"); else bad=1; fi
done
echo "SAVED ${#saved[@]}, the native layer included, of $# scripts"
if [ -e "$out/puremath-extra.wxf" ] && [ $bad -eq 0 ]; then
    if [ -s "$out/composed-index.json" ]; then echo "DONE BEFORE composed"; else
        for f in "$out"/composed-*; do [ -e "$f" ] && mkdir -p "$out/incomplete" && mv -n "$f" "$out/incomplete/$(date +%s)-$(basename "$f")"; done
        BRIDGE_EXTRA=$out/puremath-extra.wxf MIXED=$here/PureMathBridge/Mixed.wl BRIDGE_SAVE=$out/composed run composed ${LOADER:+"$LOADER"} "$here/ComposeStores.wls" "${saved[@]:1}" "$under" || bad=1
    fi
    [ ! -s "$out/composed-index.json" ] || saved+=("$out/composed-index.json")
fi
todo=()
for f in "${saved[@]}"; do name=$(basename "$f" -index.json); if passed "$name"; then echo "CHECKED AGAIN BEFORE $name"; else todo+=("$f"); fi; done
if [ ${#todo[@]} -gt 0 ]; then
    if BASE_SLICE=$slice run recheck "$here/RecheckStores.wls" "${todo[@]}"; then
        for f in "${todo[@]}"; do (cd "$out" && files "$(basename "$f" -index.json)" | xargs sha256sum) >> "$out/rechecked.sha256"; done
    else bad=1; fi
fi
[ -e "$out/shared-1.tte" ] || run shared-tte "$here/SharedTTE.wls" "$out/shared-index.json" || bad=1
exit $bad
