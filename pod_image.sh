#!/bin/sh
# Build Native/image/Dockerfile on a pod, in a W15 slot of its priority queue (kernel-pods/w15-slots.sh), as a local
# image only: nothing is pushed and no other tag changes.
#
#     sh pod_image.sh [toolchain]       leanprover/lean4:v4.37.0 by default
#
# The image is wolframinstitute/wolfram:15.0-lean-<version>. The build runs pinned to the slot's processors (W15_CPUSET,
# else LEANLINK_CPUS) under a memory cap and a time limit: LEANLINK_POD (wl-build34), LEANLINK_SLOTS (1-1), IMAGE_MEM (12g),
# IMAGE_TIMEOUT (3600 s). Tell DevOps when it starts and ends.
set -eu
toolchain=${1:-leanprover/lean4:v4.37.0}
version=${toolchain##*:}
pod=${LEANLINK_POD:-wl-build34}
slots=${LEANLINK_SLOTS:-1-1}
cpus=${LEANLINK_CPUS:-4-7}
mem=${IMAGE_MEM:-12g}
limit=${IMAGE_TIMEOUT:-3600}
kp=${KERNEL_PODS:-$HOME/src/wolfram/kernel-pods}
repo=$(cd "$(dirname "$0")" && pwd)
tag="wolframinstitute/wolfram:15.0-lean-$version"
case "$version" in v[0-9]*.[0-9]*.[0-9]*) ;; *) echo "pod_image: not a release toolchain: $toolchain"; exit 2 ;; esac
host=$(sh "$kp/pod-addr.sh" "$pod")
context="LeanLink-image-$version"
# the recipe goes to its own folder; the build reads nothing else
ssh -o ConnectTimeout=20 -o LogLevel=ERROR "$host" "mkdir -p $context && cat > $context/Dockerfile" < "$repo/Native/image/Dockerfile"
# the legacy builder applies --cpuset-cpus and --memory to every step; BuildKit ignores them
cmd="cd $context && sudo docker image inspect $tag > /dev/null 2>&1 && { echo 'pod_image: $tag exists already'; exit 3; }; DOCKER_BUILDKIT=0 timeout $limit sudo docker build --force-rm --cpuset-cpus \${W15_CPUSET:-$cpus} --memory $mem --memory-swap $mem --build-arg LEAN_TOOLCHAIN=$toolchain -t $tag . && sudo docker image inspect $tag --format '{{.Id}} {{.Size}}' && sudo docker run --rm --cpuset-cpus \${W15_CPUSET:-$cpus} --memory $mem $tag bash -lc 'lean --version && lake --version'"
W15_SLOTS_PRIORITY=5 sh "$kp/w15-slots.sh" "$pod" "$slots" LeanLink "$cmd"
