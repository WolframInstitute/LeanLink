#!/bin/bash
# LeanLink's test files on Wolfram Compute Services, through kernel-pods/wbatch-run.wls: HEAD's committed files, all test
# files at once, each in a fresh kernel (run_tests.wls). A job's machine starts empty and cannot become root, so the job
# installs what the tests need: the Lean toolchain, the served TypeTheory, Git and Mathlib.
#
#     bash batch_tests.sh <new output folder> [File.wlt ...]       every file in LeanLink/Tests by default
#
# It costs Service Credits (a full run about 55, in 8 minutes with the wait for a machine); wbatch-run.wls caps a job
# and a day, and keeps the record. In the output folder: results.tsv (file, exit status, seconds, tests passed), logs/,
# setup.log, job.json. The exit status is 0 only when every file passed. The Linux-x86-64 library is the one build.sh
# left in LeanLink/LibraryResources, as in pod_release.sh, and must come from HEAD's Native.
#
# LEANLINK_BATCH_CLASS (Memory16x128), LEANLINK_BATCH_MINUTES (20, the job's limit), LEANLINK_BATCH_FILE_SECONDS (600),
# LEANLINK_BATCH_PARALLEL (the machine's processors), LEANLINK_BATCH_ACCOUNT (wolframinstitute),
# LEANLINK_BATCH_TYPETHEORY (0.102.0; also 0.101.0, 0.100.0, 0.99.0), LEANLINK_BATCH_MATHLIB=0 (no Git and Mathlib: the tests of an
# installed Mathlib are then left out) and KERNEL_PODS (~/src/wolfram/kernel-pods).
#
#     bash batch_tests.sh inside File.wlt ...                      what the job runs
set -uo pipefail
typetheory_version=${LEANLINK_BATCH_TYPETHEORY:-0.102.0}
typetheory=https://www.wolframcloud.com/obj/wolframinstitute/Paclets/WolframInstitute__TypeTheory-$typetheory_version.paclet
case $typetheory_version in
	0.99.0) typetheory_sha=d42900c02a1c79239b7953acd699b5740f2a1b3510190ce03b88e2c141a19533 ;;
	0.100.0) typetheory_sha=f4e17f78bd98738415db22a17db077690d0848b66bf6632f3dc12fde78485717 ;;
	0.101.0) typetheory_sha=000f4271d03814a26489390685e9ded7c50aeeffa198fd09b49ca627885be6b3 ;;
	0.102.0) typetheory_sha=09b9b352b9a7de0825e6a317daff20ec03b3ef5c0e2974c62ebdae326b50a123 ;;
	*) echo "batch_tests: no checksum here for TypeTheory $typetheory_version" >&2; exit 2 ;;
esac

# ---------------------------------------------------------------- in the job
# Git from Ubuntu's own packages, unpacked without root: apt-get checks their signatures, as an installation does
install_git() {
	local apt=$work/apt deb
	mkdir -p "$apt/lists/partial" "$apt/cache/archives/partial" "$work/git"
	apt_get() { apt-get -qq -o Dir::State::lists="$apt/lists" -o Dir::Cache="$apt/cache" -o Debug::NoLocking=true -o APT::Install-Recommends=false -o Acquire::Languages=none "$@"; }
	apt_get update && apt_get -y install --download-only git || return 1
	for deb in "$apt"/cache/archives/*.deb; do dpkg-deb -x "$deb" "$work/git" || return 1; done
	mkdir -p "$work/bin"
	cat > "$work/bin/git" <<-EOF
		#!/bin/sh
		export GIT_EXEC_PATH="$work/git/usr/lib/git-core" GIT_TEMPLATE_DIR="$work/git/usr/share/git-core/templates"
		LD_LIBRARY_PATH="$work/git/usr/lib/x86_64-linux-gnu:$work/git/lib/x86_64-linux-gnu\${LD_LIBRARY_PATH:+:\$LD_LIBRARY_PATH}" exec "$work/git/usr/bin/git" "\$@"
	EOF
	chmod +x "$work/bin/git"
	git --version && git ls-remote https://github.com/leanprover-community/mathlib4 HEAD
}

install_lean() {
	curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain "$(cat "$tree/Native/lean-toolchain")" --no-modify-path && lean --version && lake --version &&
		(cd "$tree/Native" && lake build LeanLink)
}

install_typetheory() {
	curl -sSfL -o "$work/typetheory.zip" "$typetheory" && echo "$typetheory_sha  $work/typetheory.zip" | sha256sum -c &&
		wolframscript -code "Length[ExtractArchive[\"$work/typetheory.zip\", \"$work/typetheory\", CreateIntermediateDirectories -> True]]" < /dev/null &&
		mv "$work"/typetheory/*TypeTheory* "$TYPETHEORY_DIR" && test -f "$TYPETHEORY_DIR/PacletInfo.wl" && adopt_library
}

# TypeTheory takes its compiled kernel only in the Wolfram version that built it, 15.0.1, and the service has 15.0.0, where
# proofs by bv_decide are then too deep or too slow. The library loads there and passes the same tests, so this job's copy
# says that it is for the version that runs; setup.log says so too
adopt_library() {
	local version have library=$TYPETHEORY_DIR/LibraryResources/Linux-x86-64
	version=$(wolframscript -code 'First[StringSplit[$Version]]' < /dev/null | tail -1)
	[ ! -f "$library/TypeTheoryKernel-Wolfram-$version.json" ] || return 0
	have=$(ls "$library" | sed -n 's/^TypeTheoryKernel-Wolfram-\(.*\)\.json$/\1/p' | head -1)
	[ -n "$have" ] && [ "${version%.*}" = "${have%.*}" ] || { echo "typetheory: no compiled kernel for Wolfram $version" >> "$out/setup.log"; return 0; }
	sed "s/\"$have\"/\"$version\"/" "$library/TypeTheoryKernel-Wolfram-$have.json" > "$library/TypeTheoryKernel-Wolfram-$version.json"
	echo "typetheory: its compiled kernel for Wolfram $have, used in $version" >> "$out/setup.log"
}

install_mathlib() {
	cat > "$work/mathlib.wls" <<-EOF
		PacletDirectoryLoad["$tree/LeanLink"];
		Needs["Wolfram\`LeanLink\`"];
		Print[Short[InstallMathlib[], 3]];
		Print[MathlibInstallation[]["Status"], " ", MathlibInstallation[]["Revision"]];
		Exit[If[MathlibInstallation[]["Status"] === "Ready", 0, 1]]
	EOF
	wolframscript -file "$work/mathlib.wls" < /dev/null
}

# A line for the service's log of the job too, which process 1 writes: a job that is stopped returns none of its files
note() { echo "$SECONDS s: $*" | tee -a "$out/progress.log" > /proc/1/fd/1 2> /dev/null || true; }

# timed name command...: its output to setup-<name>.log, its time and exit status to setup.log
timed() {
	local name=$1 start=$SECONDS status=0
	shift
	note "$name starts"
	"$@" > "$out/logs/setup-$name.log" 2>&1 || status=$?
	note "$name: exit $status"
	echo "$name: exit $status, $((SECONDS - start)) s" >> "$out/setup.log"
	return "$status"
}

# A file stops at LEANLINK_BATCH_FILE_SECONDS, and in any case two minutes before the job's own limit, since a job that
# reaches it returns no files; what was running is then in <file>.processes
suite() {
	local stem=${1%.wlt} start=$SECONDS status=0 log watch left=$((${LEANLINK_BATCH_MINUTES:-20} * 60 - 120 - SECONDS))
	[ "$left" -lt "${LEANLINK_BATCH_FILE_SECONDS:-600}" ] || left=${LEANLINK_BATCH_FILE_SECONDS:-600}
	[ "$left" -gt 15 ] || left=15
	log=$out/logs/$stem.log
	mkdir -p "$work/tmp/$stem"
	note "$stem starts"
	(sleep $((left - 5)); ps -eo pid,ppid,stat,etimes,time,rss,wchan:20,args > "$out/logs/$stem.processes") & watch=$!
	TMPDIR=$work/tmp/$stem timeout -k 10 "$left" wolframscript -file "$tree/run_tests.wls" "$1" > "$log" 2>&1 < /dev/null || status=$?
	{ pkill -P "$watch"; kill "$watch"; wait "$watch"; } 2> /dev/null
	printf '%s\t%s\t%s\t%s\n' "$1" "$status" "$((SECONDS - start))" "$(grep -m1 -oE '[0-9]+/[0-9]+ passed' "$log" | cut -d' ' -f1)" >> "$out/results.tsv"
	note "$stem: exit $status, $(grep -m1 passed "$log")"
}

inside() {
	work=${WBATCH_WORKDIR:?} out=${WBATCH_OUTDIR:?} tree=$WBATCH_WORKDIR/tree
	export ELAN_HOME=$work/elan TYPETHEORY_DIR=$work/TypeTheory LC_ALL=C.UTF-8
	export PATH="$work/bin:$ELAN_HOME/bin:$PATH"
	mkdir -p "$out/logs"
	exec 2>&1
	echo "tree $(cat "$tree/.commit"), TypeTheory $typetheory_version, $(nproc) processors, $(free -g | awk '/^Mem/{print $2}') GB" | tee "$out/setup.log"
	timed typetheory install_typetheory & local typetheory_job=$!
	local git_job= mathlib=
	if [ "${LEANLINK_BATCH_MATHLIB:-1}" = 1 ]; then timed git install_git & git_job=$!; fi
	timed lean install_lean || { cat "$out/setup.log"; tail -20 "$out/logs/setup-lean.log"; return 3; }
	wait "$typetheory_job" || { cat "$out/setup.log"; tail -20 "$out/logs/setup-typetheory.log"; return 3; }
	if [ -n "$git_job" ]; then
		# without it the other files still say something, so they run, but the job fails
		wait "$git_job" && timed mathlib install_mathlib || mathlib=failed
	fi
	local tests=$SECONDS file
	: > "$out/results.tsv"
	for file in "$@"; do
		while [ "$(jobs -rp | wc -l)" -ge "${LEANLINK_BATCH_PARALLEL:-$(nproc)}" ]; do wait -n; done
		suite "$file" &
	done
	wait
	echo "tests: $((SECONDS - tests)) s; peak memory of the job $(cat /sys/fs/cgroup/memory.peak 2> /dev/null || echo unknown) bytes" >> "$out/setup.log"
	cat "$out/setup.log"
	sort "$out/results.tsv"
	[ -z "$mathlib" ] || { echo "no Mathlib: see logs/setup-git.log and logs/setup-mathlib.log"; return 1; }
	[ "$(wc -l < "$out/results.tsv")" = $# ] && awk -F'\t' '$2 != 0 || $4 == "" {bad = 1} END {exit bad}' "$out/results.tsv"
}

if [ "${1:-}" = inside ]; then shift; inside "$@"; exit; fi

# ---------------------------------------------------------------- on the Mac

die() { echo "batch_tests: $*" >&2; exit 2; }
repo=$(cd "$(dirname "$0")" && pwd)
kp=${KERNEL_PODS:-$HOME/src/wolfram/kernel-pods}
[ $# -gt 0 ] || die "name a new output folder"
out=$1; shift
mkdir "$out" || die "the output folder must be new"
out=$(cd "$out" && pwd)
cd "$repo" || exit 2
shim=LeanLink/LibraryResources/Linux-x86-64
[ -f "$shim/libLeanLinkShim.so" ] || die "no Linux library: run build.sh"
# the longest files first, so that none of them starts last
long="TacticStep TypeTheoryBridge TacticTransfer TacticDecisions TacticReplay NativeAPI TacticGoals"
if [ $# = 0 ]; then
	all=$(git ls-tree --name-only HEAD LeanLink/Tests/ | sed -n 's#.*/\(.*\)\.wlt$#\1#p')
	set -- $({ echo "$long" | tr ' ' '\n'; echo "$all"; } | awk 'NR == FNR {have[$0]; next} ($0 in have) && !seen[$0]++ {print $0 ".wlt"}' <(echo "$all") -)
fi
for file in "$@"; do git cat-file -e "HEAD:LeanLink/Tests/$file" 2> /dev/null || die "HEAD has no LeanLink/Tests/$file"; done
commit=$(git rev-parse HEAD)
git archive --format=tar.gz -o "$out/tree.tar.gz" --prefix="tree/$shim/" --add-file="$shim/libLeanLinkShim.so" \
	--add-virtual-file="tree/.commit:$commit" --prefix=tree/ HEAD LeanLink Native run_tests.wls || die "git archive failed"
name=leanlink-$(echo "$commit" | cut -c1-9)-$(date -u +%m%d%H%M%S)
minutes=${LEANLINK_BATCH_MINUTES:-20}
echo "$name: $# test files of $commit"
batch() { memcap --cap-gb 2 --timeout $((minutes * 60 + 3600)) -- wolframscript -f "$kp/wbatch-run.wls" --account "${LEANLINK_BATCH_ACCOUNT:-wolframinstitute}" --class "${LEANLINK_BATCH_CLASS:-Memory16x128}" --poll-sec 20 --fetch-out "$out" --out-json "$out/job.json" "$@" >> "$out/job.log" 2>&1; }
batch --timeout-min "$minutes" --name "$name" --tarball "$out/tree.tar.gz" --input "$repo/batch_tests.sh" \
	--cmd "LEANLINK_BATCH_TYPETHEORY=$typetheory_version LEANLINK_BATCH_MATHLIB=${LEANLINK_BATCH_MATHLIB:-1} LEANLINK_BATCH_PARALLEL=${LEANLINK_BATCH_PARALLEL:-} LEANLINK_BATCH_MINUTES=$minutes LEANLINK_BATCH_FILE_SECONDS=${LEANLINK_BATCH_FILE_SECONDS:-600} bash batch_tests.sh inside $*"
status=$?
# the runner's kernel can crash here while the job goes on: attach to the job again, never submit it twice
for try in 1 2 3 4 5; do
	if ! grep -q 'Submitted in' "$out/job.log" || grep -qE 'WBATCH SUMMARY|Status -> (Terminated|Failed)' "$out/job.log"; then break; fi
	echo "attaching to $name again ($try)" | tee -a "$out/job.log"
	sleep 5
	batch --attach "$name"
	status=$?
done
tail -60 "$out/job.log"
# the runner's own status says only that the job ran: every file asked for must be here, and must have passed
echo "batch_tests: runner's exit status $status; output in $out"
[ "$status" = 0 ] && [ -f "$out/results.tsv" ] && [ "$(wc -l < "$out/results.tsv")" -eq $# ] && awk -F'\t' '$2 != 0 || $4 == "" {bad = 1} END {exit bad}' "$out/results.tsv"
