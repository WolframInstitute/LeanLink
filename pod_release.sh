#!/bin/sh
# LeanLink's release on a pod, as the user set it on 2026-11-28: the documentation, the archive and the
# publishing run in the Wolfram 15.0 container (w15, kernel-pods/pod-w15.sh) on lane slots held for them
# (kernel-pods/w15-slots.sh); the Mac builds only the shims (build.sh). Each run is a fresh container that keeps
# only /work, so everything a release reuses lives in one folder on the pod, ~/LeanLink-release, the run's /work:
#
#     tree/        the commit being released (git archive of HEAD) with the shims the Mac built
#     elan/        ELAN_HOME: the Lean toolchain
#     userbase/    $UserBaseDirectory (WOLFRAM_USERBASE): the Mathlib installation, PacletPage and TypeTheory
#     docs-cache/  LEANLINK_DOCS_CACHE: the documentation's pages and example results (see pacletpage.wl)
#     pins/        the exact PacletPage the pages are built with (pacletpage.wl's $pacletPageVersion, from its
#                  tag in PACLETPAGE_REPO), and TypeTheory when TYPETHEORY_PIN names an unpacked release
#     logs/        each run's output
#
# On the Mac, in this checkout:
#
#     sh pod_release.sh sync                  HEAD's committed files and LeanLink/LibraryResources to tree/
#     sh pod_release.sh setup                 git, PacletPage, TypeTheory, the Lean toolchain and Mathlib
#     sh pod_release.sh test                  every file in LeanLink/Tests, with no network
#     sh pod_release.sh docs                  build_docs.wls --per-page
#     sh pod_release.sh dry-run               release.wls --dry-run
#     sh pod_release.sh release <env file>    release.wls as wolframinstitute: the resource and the site
#     sh pod_release.sh submit <env file>     submit.wls as nikm: the Paclet Repository
#     sh pod_release.sh stop                  ends the queued or running step, here and on the pod
#
# A step runs on the credentialed W15 slot of a pod, in w15-slots.sh's priority queue: wl-build34's slot 1 (the
# default; its slot 0 is the dev lanes') or wl-build12's slot 0 (its slot 1 is the lander's), LEANLINK_POD=wl-build12.
# Each pod keeps its own ~/LeanLink-release, so a release stays on one pod from docs to submit (release and submit
# publish what docs and dry-run built there); a pod without the folder needs sync and setup first (about 5 minutes,
# 11 GB), and its documentation cache starts empty. Tell DevOps when a step starts and ends. setup, test, docs and dry-run
# need no account; release and submit run one at a time, one run per account across both slots, with DevOps told
# first. Their env file is on the Mac and holds the
# line WOLFRAM_PASSWORD=<the account's password>, as the wolfram-cloud-account skill's env-password.wls writes it:
# w15-slots.sh copies it to the pod only once the slot is held, w15 mounts it read-only and deletes it, and every
# line of the run's output is redacted of it. Caps: 13 GB, 18000 s at most, the bridge network (none for test).
#
#     sh pod_release.sh inside <step>          what the container runs, with W15_SH=1
#
# LEANLINK_POD (wl-build34), LEANLINK_SLOTS (the pod's credentialed slot), LEANLINK_POD_DIR (LeanLink-release) and
# KERNEL_PODS (~/src/wolfram/kernel-pods) change where it runs; LEANLINK_IMAGE runs it in another w15 image (W15_IMAGE),
# and LEANLINK_NICE at that niceness. LEANLINK_MIN_DISK and LEANLINK_MIN_MEMORY, in GiB, are what must be free as the slot is
# taken: with less the container, and so the login, is not started.
set -u
pod=${LEANLINK_POD:-wl-build34}
case "$pod" in
	wl-build12 | 10) slots=${LEANLINK_SLOTS:-0-0} ;;
	*) slots=${LEANLINK_SLOTS:-1-1} ;;
esac
dir=${LEANLINK_POD_DIR:-LeanLink-release}
kp=${KERNEL_PODS:-$HOME/src/wolfram/kernel-pods}
repo=$(cd "$(dirname "$0")" && pwd)
pacletpage_resource=https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/PacletPage
typetheory_resource=https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/TypeTheory
# the converter's LaTeX and mermaid parser, which PacletPage declares (1.9.13+) and the image lacks: without it a page
# converts with neither, and says so only in a message
parser_resource=https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/Wolfram/Parser

# ---------------------------------------------------------------- in the container
# The places that outlive the run, then the step, its output kept in logs/ and its exit status kept through tee.

inside_env() {
	export ELAN_HOME=/work/elan WOLFRAM_USERBASE=/work/userbase LEANLINK_DOCS_CACHE=/work/docs-cache PACLETPAGE_PARALLEL=1
	export PATH="$ELAN_HOME/bin:$PATH"
	mkdir -p "$ELAN_HOME" "$WOLFRAM_USERBASE" "$LEANLINK_DOCS_CACHE" /work/logs
	# what sync pinned is what builds the pages, whatever the user base has
	if [ -f /work/pins/PacletPage/PacletInfo.wl ]; then export PACLETPAGE_DIR=/work/pins/PacletPage; fi
	if [ -f /work/pins/TypeTheory/PacletInfo.wl ]; then export TYPETHEORY_DIR=/work/pins/TypeTheory; fi
}

# The password, from the secret file w15 mounted, read as text and never run as shell
secret_password() {
	[ -r "${W15_SECRET_FILE:-}" ] || { echo "pod_release: no secret file (W15_SECRET_FILE)"; return 1; }
	WOLFRAM_PASSWORD=$(sed -n 's/^WOLFRAM_PASSWORD=//p' "$W15_SECRET_FILE" | head -1)
	[ -n "$WOLFRAM_PASSWORD" ] || { echo "pod_release: the secret file has no WOLFRAM_PASSWORD line"; return 1; }
	export WOLFRAM_PASSWORD
}

# every line with the password in it, as <redacted>, each line passed on as it comes: perl, since the image's awk
# (mawk) reads a pipe a block at a time, which held a run's log back and lost it when the run was stopped
redact() {
	perl -pe 'BEGIN { $| = 1; $s = $ENV{WOLFRAM_PASSWORD} // "" } s/\Q$s\E/<redacted>/g if length $s'
}

step_setup() {
	if ! command -v git > /dev/null; then
		echo "== git, for Lake and Mathlib's cache tool (apt-get, this container only)"
		apt-get update -qq > /dev/null && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq --no-install-recommends git ca-certificates > /dev/null || return 1
	fi
	git --version
	cat > /tmp/setup.wl << EOF
Print["kernel: ", \$Version, "; user base: ", \$UserBaseDirectory];
Print["PacletPage: ", If[StringQ[Environment["PACLETPAGE_DIR"]], PacletObject[File[Environment["PACLETPAGE_DIR"]]]["Version"] <> " pinned", PacletInstall[ResourceObject["$pacletpage_resource"]]["Version"]]];
Print["TypeTheory: ", If[StringQ[Environment["TYPETHEORY_DIR"]], PacletObject[File[Environment["TYPETHEORY_DIR"]]]["Version"] <> " pinned", PacletInstall[ResourceObject["$typetheory_resource"]]["Version"]]];
Print["Wolfram/Parser: ", PacletInstall[ResourceObject["$parser_resource"]]["Version"]];
PacletDirectoryLoad["/work/tree/LeanLink"];
Quiet[Needs["Wolfram\`LeanLink\`"]];
Print["LeanLink: ", PacletObject["Wolfram/LeanLink"]["Version"], " from ", PacletObject["Wolfram/LeanLink"]["Location"]];
Print["toolchain: ", Short[InstallLeanToolchain[], 3]];
Print["Mathlib: ", Short[InstallMathlib[], 3]];
Print["Mathlib status: ", MathlibInstallation[]["Status"], " in ", MathlibInstallation[]["Directory"]];
Print["Mathlib revision: ", Lookup[SelectFirst[Import[FileNameJoin[{MathlibInstallation[]["Directory"], "lake-manifest.json"}], "RawJSON"]["packages"], #["name"] === "mathlib" &, <||>], "rev"]];
Print["import: ", With[{env = LeanImport["Mathlib.Data.Nat.Choose.Basic", "ProjectDir" -> MathlibInstallation[]["Directory"]]}, {Head[env], If[Head[env] === LeanEnvironment, {Length[First[env]], KeyExistsQ[First[env], "Nat.choose"]}, env]}]];
EOF
	wolframscript -file /tmp/setup.wl
}

# Every test file, one at a time, each in a fresh kernel, on a copy of the tree in the container: the tests build Native, and
# /work/tree stays as sync left it. The container has no network. It fails unless every file ran and passed; results and logs are in logs/test-<commit>-<time>/
step_test() {
	copy=/tmp/test-tree results=/work/logs/test-$(cat /work/tree/.commit)-$(date -u +%Y%m%dT%H%M%SZ)
	mkdir -p "$copy" "$results" && tar -C /work/tree --exclude=./LeanLink/build --exclude=./LeanLink/Documentation -cf - . | tar -C "$copy" -xf - || return 1
	(cd "$copy/Native" && lean --version && lake build LeanLink) || return 1
	count=0 bad=0
	for file in "$copy"/LeanLink/Tests/*.wlt; do
		name=$(basename "$file") start=$(date +%s) code=0
		count=$((count + 1))
		timeout -k 10 1200 wolframscript -file "$copy/run_tests.wls" "$name" > "$results/$name.log" 2>&1 < /dev/null || code=$?
		passed=$(grep -m1 -oE '[0-9]+/[0-9]+ passed' "$results/$name.log" | cut -d' ' -f1)
		printf '%s\t%s\t%s\t%s\n' "$name" "$code" "$(($(date +%s) - start))" "$passed" | tee -a "$results/results.tsv"
		if [ "$code" -ne 0 ] || [ -z "$passed" ]; then bad=$((bad + 1)); tail -40 "$results/$name.log"; fi
	done
	echo "test: $count files, $bad failed"
	[ "$count" -gt 0 ] && [ "$bad" -eq 0 ]
}

step_docs() {
	wolframscript -code 'Print["Wolfram/Parser: ", StringRiffle[#["Version"] & /@ PacletFind["Wolfram/Parser"], ", "] /. "" -> "none (run setup)"]' || return 1
	cd /work/tree && wolframscript -file build_docs.wls --per-page
}

step_dry_run() { cd /work/tree && wolframscript -f release.wls --per-page --dry-run; }

step_release() { export WOLFRAM_ID=wolframinstitute@wolframinstitute.org; cd /work/tree && wolframscript -f release.wls --per-page; }

step_submit() { export WOLFRAM_ID=nikm@wolfram.com; cd /work/tree && wolframscript -file submit.wls; }

inside() {
	inside_env
	# LEANLINK_NICE: the step and everything it starts run at that niceness, on a slot shared with lanes
	if [ -n "${LEANLINK_NICE:-}" ]; then renice -n "$LEANLINK_NICE" -p $$ > /dev/null || return 1; fi
	log=/work/logs/$1-$(date -u +%Y%m%dT%H%M%SZ).log
	echo "== $1 at $(date -u +%H:%M:%SZ), tree $(cat /work/tree/.commit 2> /dev/null), log logs/$(basename "$log")"
	case "$1" in
		setup | test | docs | dry-run) ;;
		# the password is read here, before the pipe, so that redact, a process of its own, has it too
		release | submit) secret_password || return 1 ;;
		*) echo "pod_release: no step $1"; return 2 ;;
	esac
	st=/tmp/pod_release.status
	{ "step_$(echo "$1" | tr - _)"; echo $? > "$st"; } 2>&1 | redact | tee "$log"
	status=$(cat "$st")
	echo "== $1 done at $(date -u +%H:%M:%SZ), exit $status"
	return "$status"
}

# ---------------------------------------------------------------- on the Mac

# A run's processes go in a process group of their own, named in this file, so that stop ends all of them: a lockf
# waiting for the slot outlived its killed parent and took the slot an hour later (2026-11-28)
group_file=/tmp/pod_release-LeanLink-$pod.pgid

# A step in the container on held slots of the pod: <step> <slots> <timeout> [env file]
on_pod() {
	network=bridge; [ "$1" != test ] || network=none
	floor="disk=\$(df -B1 --output=avail / | tail -1); memory=\$(awk '/^MemAvailable/ {print \$2 * 1024}' /proc/meminfo); echo \"free as the slot is taken: disk \$disk, memory \$memory bytes\"; [ \$((disk >> 30)) -ge ${LEANLINK_MIN_DISK:-0} ] && [ \$((memory >> 30)) -ge ${LEANLINK_MIN_MEMORY:-0} ] || { echo 'pod_release: below the floor, not started'; exit 3; }"
	command="$floor; cd ~/$dir && ${LEANLINK_IMAGE:+W15_IMAGE=$LEANLINK_IMAGE }${LEANLINK_NICE:+W15_ENV=LEANLINK_NICE=$LEANLINK_NICE }W15_SH=1 W15_MEM=13g W15_TIMEOUT=$3 W15_NETWORK=$network ~/bin/w15 tree/pod_release.sh inside $1"
	if [ -f "$group_file" ] && kill -0 -- "-$(cat "$group_file")" 2> /dev/null; then
		echo "pod_release: a run is queued or running (process group $(cat "$group_file")); sh pod_release.sh stop ends it"
		exit 2
	fi
	[ -z "${4:-}" ] || [ -f "$4" ] || { echo "pod_release: no env file $4"; exit 2; }
	set -m
	if [ -n "${4:-}" ]; then
		W15_SLOTS_SECRET=$4 sh "$kp/w15-slots.sh" "$pod" "$2" LeanLink "$command" &
	else
		env -u W15_SLOTS_SECRET sh "$kp/w15-slots.sh" "$pod" "$2" LeanLink "$command" &
	fi
	job=$!
	echo "$job" > "$group_file"
	wait "$job"; status=$?
	rm -f "$group_file"
	return "$status"
}

# Ends the run: its process group here, w15's container on the pod that has the run's folder as /work (w15 deletes
# the run's secret file when it ends), and a slot holder file the run left naming LeanLink and a process gone
stop_run() {
	if [ -f "$group_file" ]; then
		group=$(cat "$group_file")
		kill -TERM -- "-$group" 2> /dev/null; sleep 3; kill -KILL -- "-$group" 2> /dev/null
		rm -f "$group_file"
		echo "pod_release: ended process group $group"
	else
		echo "pod_release: no run recorded in $group_file"
	fi
	POD_HOST=$pod sh "$kp/pod.sh" "for c in \$(sudo docker ps -q --filter name=^w15-); do sudo docker inspect -f '{{.Name}} {{range .Mounts}}{{.Source}} {{end}}' \$c | grep -q \" \$HOME/$dir \" && sudo docker kill \$c > /dev/null && echo \"pod_release: killed the container \$c\"; done; ls ~/.w15-secret-* 2> /dev/null | sed 's/^/pod_release: a secret file is still on the pod (w15-slots deletes its own): /'"
	for holder in /tmp/wk-pod*-lane.*.lock.holder; do
		[ -f "$holder" ] || continue
		read -r pid _ _ owner < "$holder"
		[ "$owner" = LeanLink ] && ! kill -0 "$pid" 2> /dev/null && rm -f "$holder" && echo "pod_release: removed the stale $holder"
	done
}

# The pinned PacletPage, as its tag has it, and the TypeTheory release TYPETHEORY_PIN names, to pins/ on the pod:
# <stage directory> <pod address>
sync_pins() {
	version=$(sed -n 's/^\$pacletPageVersion = "\(.*\)"$/\1/p' "$repo/pacletpage.wl")
	[ -n "$version" ] || { echo "pod_release: no \$pacletPageVersion in pacletpage.wl"; return 1; }
	mkdir -p "$1/.pins/PacletPage" || return 1
	git -C "${PACLETPAGE_REPO:-$HOME/src/wolfram/PacletPage}" archive "v$version" | tar -x -C "$1/.pins/PacletPage" || { echo "pod_release: no PacletPage v$version in PACLETPAGE_REPO"; return 1; }
	if [ -n "${TYPETHEORY_PIN:-}" ]; then
		[ -f "$TYPETHEORY_PIN/PacletInfo.wl" ] || { echo "pod_release: TYPETHEORY_PIN has no PacletInfo.wl"; return 1; }
		mkdir -p "$1/.pins/TypeTheory" && cp -R "$TYPETHEORY_PIN/." "$1/.pins/TypeTheory/" || return 1
	fi
	POD_HOST=$pod sh "$kp/pod.sh" "mkdir -p ~/$dir/pins" || return 1
	rsync -a --delete \
		-e "ssh -i $HOME/.ssh/primeintellect_ed25519 -o UserKnownHostsFile=$kp/pod_known_hosts -o StrictHostKeyChecking=yes -o BatchMode=yes -o LogLevel=ERROR" \
		"$1/.pins/" "$2:$dir/pins/" || return 1
	POD_HOST=$pod sh "$kp/pod.sh" "cd ~/$dir/pins && grep -H -m1 '\"Version\"' */PacletInfo.wl"
}

# HEAD's committed files, which are what is released, and the shims the Mac built: the documentation and the
# archive the pod built are kept, since a later step uses them (submit, the archive release built)
sync_tree() {
	cd "$repo" || exit 1
	commit=$(git rev-parse --short HEAD)
	[ -z "$(git status --porcelain --untracked-files=no)" ] || echo "pod_release: uncommitted changes stay here; the pod gets $commit"
	ls LeanLink/LibraryResources/*/libLeanLinkShim.* > /dev/null 2>&1 || { echo "pod_release: no shims in LeanLink/LibraryResources; run build.sh"; exit 1; }
	stage=$(mktemp -d)
	trap 'rm -rf "$stage"' EXIT
	git archive HEAD | tar -x -C "$stage" || exit 1
	mkdir -p "$stage/LeanLink/LibraryResources"
	for d in LeanLink/LibraryResources/*/; do
		mkdir -p "$stage/$d" && cp "$d"libLeanLinkShim.* "$stage/$d" || exit 1
	done
	echo "$commit" > "$stage/.commit"
	addr=$(sh "$kp/pod-addr.sh" "$pod") || exit 2
	POD_HOST=$pod sh "$kp/pod.sh" "mkdir -p ~/$dir/tree" || exit 1
	rsync -a --delete --exclude /LeanLink/build/ --exclude /LeanLink/Documentation/ --exclude /LeanLink/ResourceDefinition.nb \
		-e "ssh -i $HOME/.ssh/primeintellect_ed25519 -o UserKnownHostsFile=$kp/pod_known_hosts -o StrictHostKeyChecking=yes -o BatchMode=yes -o LogLevel=ERROR" \
		"$stage/" "$addr:$dir/tree/" || exit 1
	sync_pins "$stage" "$addr" || exit 1
	POD_HOST=$pod sh "$kp/pod.sh" "cd ~/$dir/tree && echo \"tree \$(cat .commit): \$(find . -type f | wc -l) files, \$(ls LeanLink/LibraryResources | tr '\n' ' ')\""
}

case "${1:-}" in
	inside) shift; inside "$@" ;;
	sync) sync_tree ;;
	setup) on_pod setup "$slots" 18000 ;;
	test) on_pod test "$slots" 7200 ;;
	docs) on_pod docs "$slots" 18000 ;;
	dry-run) on_pod dry-run "$slots" 3600 ;;
	release) on_pod release "$slots" 7200 "${2:?usage: pod_release.sh release <env file>}" ;;
	submit) on_pod submit "$slots" 3600 "${2:?usage: pod_release.sh submit <env file>}" ;;
	stop) stop_run ;;
	*) sed -n '2,38p' "$0"; exit 2 ;;
esac
