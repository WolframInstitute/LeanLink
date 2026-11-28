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
#     logs/        each run's output
#
# On the Mac, in this checkout:
#
#     sh pod_release.sh sync                  HEAD's committed files and LeanLink/LibraryResources to tree/
#     sh pod_release.sh setup                 git, PacletPage, TypeTheory, the Lean toolchain and Mathlib
#     sh pod_release.sh docs                  build_docs.wls --per-page
#     sh pod_release.sh dry-run               release.wls --dry-run
#     sh pod_release.sh release <env file>    release.wls as wolframinstitute: the resource and the site
#     sh pod_release.sh submit <env file>     submit.wls as nikm: the Paclet Repository
#
# Every step runs on slot 1 of wl-build34, first come first served with the pod's other long runs (DevOps,
# 2026-11-28: slot 0 is the dev lanes'); tell DevOps when one starts and ends. setup, docs and dry-run need no
# account; release and submit run one at a time, with DevOps told first. Their env file is on the Mac and holds the
# line WOLFRAM_PASSWORD=<the account's password>, as the wolfram-cloud-account skill's env-password.wls writes it:
# w15-slots.sh copies it to the pod only once the slot is held, w15 mounts it read-only and deletes it, and every
# line of the run's output is redacted of it. Caps: 13 GB, 18000 s at most, the bridge network.
#
#     sh pod_release.sh inside <step>          what the container runs, with W15_SH=1
#
# LEANLINK_POD (wl-build34), LEANLINK_POD_DIR (LeanLink-release) and KERNEL_PODS (~/src/wolfram/kernel-pods)
# change where it runs.
set -u
pod=${LEANLINK_POD:-wl-build34}
dir=${LEANLINK_POD_DIR:-LeanLink-release}
kp=${KERNEL_PODS:-$HOME/src/wolfram/kernel-pods}
repo=$(cd "$(dirname "$0")" && pwd)
pacletpage_resource=https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/PacletPage
typetheory_resource=https://www.wolframcloud.com/obj/wolframinstitute/DeployedResources/Paclet/WolframInstitute/TypeTheory

# ---------------------------------------------------------------- in the container
# The places that outlive the run, then the step, its output kept in logs/ and its exit status kept through tee.

inside_env() {
	export ELAN_HOME=/work/elan WOLFRAM_USERBASE=/work/userbase LEANLINK_DOCS_CACHE=/work/docs-cache PACLETPAGE_PARALLEL=1
	export PATH="$ELAN_HOME/bin:$PATH"
	mkdir -p "$ELAN_HOME" "$WOLFRAM_USERBASE" "$LEANLINK_DOCS_CACHE" /work/logs
}

# The password, from the secret file w15 mounted, read as text and never run as shell
secret_password() {
	[ -r "${W15_SECRET_FILE:-}" ] || { echo "pod_release: no secret file (W15_SECRET_FILE)"; return 1; }
	WOLFRAM_PASSWORD=$(sed -n 's/^WOLFRAM_PASSWORD=//p' "$W15_SECRET_FILE" | head -1)
	[ -n "$WOLFRAM_PASSWORD" ] || { echo "pod_release: the secret file has no WOLFRAM_PASSWORD line"; return 1; }
	export WOLFRAM_PASSWORD
}

# every line with the password in it, as <redacted>
redact() {
	awk 'BEGIN { s = ENVIRON["WOLFRAM_PASSWORD"]; n = length(s) }
		{ line = $0; out = ""; while (n > 0 && (i = index(line, s)) > 0) { out = out substr(line, 1, i - 1) "<redacted>"; line = substr(line, i + n) } print out line; fflush() }'
}

step_setup() {
	if ! command -v git > /dev/null; then
		echo "== git, for Lake and Mathlib's cache tool (apt-get, this container only)"
		apt-get update -qq > /dev/null && DEBIAN_FRONTEND=noninteractive apt-get install -y -qq --no-install-recommends git ca-certificates > /dev/null || return 1
	fi
	git --version
	cat > /tmp/setup.wl << EOF
Print["kernel: ", \$Version, "; user base: ", \$UserBaseDirectory];
Print["PacletPage: ", PacletInstall[ResourceObject["$pacletpage_resource"]]["Version"]];
Print["TypeTheory: ", PacletInstall[ResourceObject["$typetheory_resource"]]["Version"]];
PacletDirectoryLoad["/work/tree/LeanLink"];
Quiet[Needs["Wolfram\`LeanLink\`"]];
Print["LeanLink: ", PacletObject["Wolfram/LeanLink"]["Version"], " from ", PacletObject["Wolfram/LeanLink"]["Location"]];
Print["toolchain: ", Short[InstallLeanToolchain[], 3]];
Print["Mathlib: ", Short[InstallMathlib[], 3]];
Print["Mathlib status: ", MathlibInstallation[]["Status"], " in ", MathlibInstallation[]["Directory"]];
EOF
	wolframscript -file /tmp/setup.wl
}

step_docs() { cd /work/tree && wolframscript -file build_docs.wls --per-page; }

step_dry_run() { cd /work/tree && wolframscript -file release.wls --dry-run; }

step_release() { export WOLFRAM_ID=wolframinstitute@wolframinstitute.org; cd /work/tree && wolframscript -file release.wls; }

step_submit() { export WOLFRAM_ID=nikm@wolfram.com; cd /work/tree && wolframscript -file submit.wls; }

inside() {
	inside_env
	log=/work/logs/$1-$(date -u +%Y%m%dT%H%M%SZ).log
	echo "== $1 at $(date -u +%H:%M:%SZ), tree $(cat /work/tree/.commit 2> /dev/null), log logs/$(basename "$log")"
	case "$1" in
		setup | docs | dry-run) ;;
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

# A step in the container on held slots of the pod: <step> <slots> <timeout> [env file]
on_pod() {
	command="cd ~/$dir && W15_SH=1 W15_MEM=13g W15_TIMEOUT=$3 W15_NETWORK=bridge ~/bin/w15 tree/pod_release.sh inside $1"
	if [ -n "${4:-}" ]; then
		[ -f "$4" ] || { echo "pod_release: no env file $4"; exit 2; }
		W15_SLOTS_SECRET=$4 sh "$kp/w15-slots.sh" "$pod" "$2" LeanLink "$command"
	else
		env -u W15_SLOTS_SECRET sh "$kp/w15-slots.sh" "$pod" "$2" LeanLink "$command"
	fi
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
	POD_HOST=$pod sh "$kp/pod.sh" "cd ~/$dir/tree && echo \"tree \$(cat .commit): \$(find . -type f | wc -l) files, \$(ls LeanLink/LibraryResources | tr '\n' ' ')\""
}

case "${1:-}" in
	inside) shift; inside "$@" ;;
	sync) sync_tree ;;
	setup) on_pod setup 1-1 18000 ;;
	docs) on_pod docs 1-1 18000 ;;
	dry-run) on_pod dry-run 1-1 3600 ;;
	release) on_pod release 1-1 7200 "${2:?usage: pod_release.sh release <env file>}" ;;
	submit) on_pod submit 1-1 3600 "${2:?usage: pod_release.sh submit <env file>}" ;;
	*) sed -n '2,30p' "$0"; exit 2 ;;
esac
