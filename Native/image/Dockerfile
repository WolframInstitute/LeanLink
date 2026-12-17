# Wolfram 15.0 with one Lean toolchain: the image LeanLink's pod runs use to import Lean projects built with that
# toolchain. It carries no LeanLink: a run loads the LeanLink it tests or uses explicitly (PacletDirectoryLoad, or
# the paclet installed in its own user base), so an image never selects a LeanLink version by accident.
#
#     docker build --build-arg LEAN_TOOLCHAIN=leanprover/lean4:v4.37.0 -t wolframinstitute/wolfram:15.0-lean-v4.37.0 .
#
# pod_image.sh builds it on a pod in a W15 slot.
FROM wolframinstitute/wolfram:15.0

ARG LEAN_TOOLCHAIN
ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

# git: Lake clones a project's git dependencies
RUN test -n "$LEAN_TOOLCHAIN" \
    && apt-get update && apt-get install -y --no-install-recommends git \
    && rm -rf /var/lib/apt/lists/* \
    && curl -sSfL https://elan.lean-lang.org/elan-init.sh \
        | sh -s -- -y --default-toolchain "$LEAN_TOOLCHAIN" --no-modify-path \
    && elan toolchain install "$LEAN_TOOLCHAIN" \
    && elan default "$LEAN_TOOLCHAIN" \
    && chmod -R a+rX /opt/elan \
    && ln -s /opt/elan /root/.elan \
    && printf 'export ELAN_HOME=/opt/elan\ncase ":$PATH:" in *:/opt/elan/bin:*) ;; *) export PATH=/opt/elan/bin:$PATH;; esac\n' \
        > /etc/profile.d/elan.sh

# the toolchain asked for, its library, and a proof it checks (elan-init only names the default; the install above
# downloads it)
RUN TCDIR="$(echo "$LEAN_TOOLCHAIN" | sed 's|/|--|; s|:|---|')" \
    && ls /opt/elan/toolchains \
    && test -x "/opt/elan/toolchains/$TCDIR/bin/lean" \
    && test -f "/opt/elan/toolchains/$TCDIR/lib/lean/Init.olean" \
    && lean --version | grep -F "version ${LEAN_TOOLCHAIN##*:v}," \
    && lake --version \
    && cd /tmp && printf 'theorem t : 1 = 1 := rfl\n' > t.lean && lean t.lean && rm t.lean

LABEL org.wolframinstitute.lean-toolchain=$LEAN_TOOLCHAIN
