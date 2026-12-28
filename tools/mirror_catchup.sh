#!/usr/bin/env bash
# Bring a seeded mirror producer up to main in small steps, so the next
# `mirror_snapshot.sh --incremental` only has a short fetch left to make.
#
#   bash tools/mirror_snapshot.sh --seed      # base + chain from R2, no GitHub
#   bash tools/mirror_catchup.sh              # this script
#   bash tools/mirror_snapshot.sh --incremental
#
# One small GitHub fetch lists main's commits (no trees or blobs, into a scratch
# repository that borrows the producer's objects). Then the producer fetches every
# OMA_MIRROR_CATCHUP_STEP-th first-parent commit of main in turn, by SHA, so no
# single answer carries the whole gap. A refused or failed step is retried after
# a pause; the run stops when OMA_MIRROR_CATCHUP_BUDGET seconds are spent. Work
# already fetched stays in incremental.git. Exit 0: at main; 3: stopped after at least one good
# step (main points at the last one); 1: no progress.
# It publishes nothing: --incremental builds and publishes the bundle as usual.
#
# Bundle mode (OMA_MIRROR_CATCHUP_BUNDLE_URL, _SHA256, _TIP all set): no GitHub read at all. The catch-up comes
# as one Git bundle from the published tip, made elsewhere from a full copy of main: downloaded over https
# (size capped by OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB, default 2048, with 4 x that free), its SHA-256 checked,
# `git bundle verify`ed against the producer, objects fsck'ed, its head must be _TIP and _TIP must descend from
# the producer's main. That _TIP is a commit of the repository's main is checked by the caller (mirror-catchup.yml,
# over REST), since this script reads nothing from GitHub in this mode. Exit 4: main is
# _TIP (mirror-catchup.yml then publishes the link without a fetch of main, fetched_at kept); 1: nothing changed.
set +xv
set -euo pipefail
umask 077
: "${OMA_MIRROR_STATE:?run mirror_snapshot.sh --seed first, with the same OMA_MIRROR_STATE}"
: "${OMA_MIRROR_CATCHUP_STEP:=1000}" "${OMA_MIRROR_CATCHUP_BUDGET:=7200}" "${OMA_MIRROR_CATCHUP_TRY_SECONDS:=600}"
: "${OMA_MIRROR_CATCHUP_TRIES:=4}" "${OMA_MIRROR_CATCHUP_PAUSE:=60}"
: "${OMA_MIRROR_CATCHUP_URL:=https://github.com/lefttosolve2/open-math-agents}"
[[ $OMA_MIRROR_CATCHUP_STEP =~ ^[1-9][0-9]{0,5}$ ]] || { echo 'OMA_MIRROR_CATCHUP_STEP must be 1-999999 commits' >&2; exit 1; }
[[ $OMA_MIRROR_CATCHUP_BUDGET =~ ^[1-9][0-9]{0,5}$ ]] || { echo 'OMA_MIRROR_CATCHUP_BUDGET must be 1-999999 seconds' >&2; exit 1; }
[[ $OMA_MIRROR_CATCHUP_TRY_SECONDS =~ ^[1-9][0-9]{0,4}$ ]] || { echo 'OMA_MIRROR_CATCHUP_TRY_SECONDS must be 1-99999' >&2; exit 1; }
[[ $OMA_MIRROR_CATCHUP_TRIES =~ ^[1-9]$ ]] || { echo 'OMA_MIRROR_CATCHUP_TRIES must be 1-9' >&2; exit 1; }
[[ $OMA_MIRROR_CATCHUP_PAUSE =~ ^(0|[1-9][0-9]{0,3})$ ]] || { echo 'OMA_MIRROR_CATCHUP_PAUSE must be 0-9999 seconds' >&2; exit 1; }
[[ $OMA_MIRROR_CATCHUP_URL =~ ^(https://github\.com/lefttosolve2/open-math-agents|file:///[^[:space:]]+)$ ]] || {
  echo 'OMA_MIRROR_CATCHUP_URL must be the repository on GitHub (file:// only for tests)' >&2; exit 1;
}
url=$OMA_MIRROR_CATCHUP_URL
repo=$OMA_MIRROR_STATE/incremental.git
[[ -d $repo ]] || { echo 'oma-mirror-catchup: incremental.git is missing; run mirror_snapshot.sh --seed first' >&2; exit 1; }
# The same lock as mirror_snapshot.sh: never step a repository a producer is using.
exec 9> "$OMA_MIRROR_STATE/lock"
flock -n 9 || { echo 'oma-mirror-catchup: mirror producer already running; stopping' >&2; exit 1; }
[[ $(git -C "$repo" rev-parse --is-bare-repository) == true && ! -f $repo/shallow ]] || { echo 'oma-mirror-catchup: incremental.git must be bare and complete' >&2; exit 1; }
[[ ! -f $repo/objects/info/alternates && -z $(git -C "$repo" config --get-regexp 'remote\..*\.(promisor|partialclonefilter)' || true) ]] || {
  echo 'oma-mirror-catchup: incremental.git must not borrow or filter objects' >&2; exit 1;
}
# A killed run cannot clean up; the lock proves these scratch directories and partial packs are its leftovers.
rm -rf -- "$OMA_MIRROR_STATE"/catchup.*
rm -f -- "$repo"/objects/pack/tmp_pack_* "$repo"/objects/pack/tmp_idx_*
work=$(mktemp -d "$OMA_MIRROR_STATE/catchup.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 124' TERM INT HUP
start=$SECONDS

# Credentials as in mirror_snapshot.sh: never inherited; the read-only token enters Git only through this 600 file.
for name in ${!GIT_TRACE@}; do unset "$name"; done
unset GIT_CURL_VERBOSE GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS GIT_ASKPASS SSH_ASKPASS
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL="$work/gitconfig" GIT_TERMINAL_PROMPT=0
printf '[credential]\n\thelper =\n[core]\n\taskPass =\n' > "$GIT_CONFIG_GLOBAL"
chmod 600 "$GIT_CONFIG_GLOBAL"
github_token=${OMA_MIRROR_GITHUB_TOKEN:-}
unset OMA_MIRROR_GITHUB_TOKEN
if [[ -n $github_token ]]; then
  [[ ! $github_token =~ [[:space:][:cntrl:]] ]] || { echo 'invalid GitHub token: whitespace/control characters' >&2; exit 1; }
  auth=$(printf 'x-access-token:%s' "$github_token" | base64 | tr -d '\n')
  printf '[http "https://github.com/lefttosolve2/open-math-agents"]\n\textraHeader = Authorization: Basic %s\n' "$auth" >> "$GIT_CONFIG_GLOBAL"
  unset auth
elif [[ ${OMA_MIRROR_ANON:-0} != 1 && -z ${OMA_MIRROR_CATCHUP_BUNDLE_URL:-} ]]; then
  echo 'oma-mirror-catchup: set OMA_MIRROR_GITHUB_TOKEN (read-only), or OMA_MIRROR_ANON=1' >&2; exit 1
fi
unset github_token

left() { echo "$(( OMA_MIRROR_CATCHUP_BUDGET - (SECONDS - start) ))"; }
# fetch_try NAME GIT-ARGS...: one bounded try after another, with doubling pauses, inside the run's budget.
fetch_try() {
  local name=$1 try=0 pause=$OMA_MIRROR_CATCHUP_PAUSE budget rc t0 wait
  shift
  while (( try < OMA_MIRROR_CATCHUP_TRIES )); do
    try=$(( try + 1 ))
    budget=$(left); (( budget <= OMA_MIRROR_CATCHUP_TRY_SECONDS )) || budget=$OMA_MIRROR_CATCHUP_TRY_SECONDS
    (( budget > 5 )) || { echo "oma-mirror-catchup: budget spent before $name" >&2; return 1; }
    t0=$SECONDS; rc=0
    timeout -k 5 "$budget" git "$@" 2> "$work/err" || rc=$?
    tries=$try
    (( rc != 0 )) || return 0
    # A killed try leaves its partial pack behind.
    rm -f -- "$repo"/objects/pack/tmp_pack_* "$repo"/objects/pack/tmp_idx_*
    echo "oma-mirror-catchup: $name try=$try rc=$rc seconds=$(( SECONDS - t0 )) why=$(tail -c 300 "$work/err" | tr '\n\r' '  ')" >&2
    (( try < OMA_MIRROR_CATCHUP_TRIES )) || break
    wait=$(( pause + RANDOM % (pause / 4 + 1) ))
    (( $(left) > wait + 5 )) || break
    sleep "$wait"
    pause=$(( pause * 2 ))
  done
  echo "oma-mirror-catchup: $name failed after $try tries; incremental.git keeps what was fetched" >&2
  return 1
}

from=$(git -C "$repo" rev-parse --verify refs/heads/main^{commit})
if [[ -n ${OMA_MIRROR_CATCHUP_BUNDLE_URL:-} ]]; then
  burl=$OMA_MIRROR_CATCHUP_BUNDLE_URL bsum=${OMA_MIRROR_CATCHUP_BUNDLE_SHA256:-} btip=${OMA_MIRROR_CATCHUP_BUNDLE_TIP:-}
  : "${OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB:=2048}"
  [[ $burl =~ ^(https://[^[:space:][:cntrl:]]+|file:///[^[:space:]]+)$ ]] || { echo 'oma-mirror-catchup: the bundle URL must be https (file:// only for tests)' >&2; exit 1; }
  [[ $bsum =~ ^[0-9a-f]{64}$ && $btip =~ ^[0-9a-f]{40}$ ]] || { echo 'oma-mirror-catchup: a bundle needs its SHA-256 (64 hex) and tip (40 hex)' >&2; exit 1; }
  [[ $OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB =~ ^[1-9][0-9]{0,5}$ ]] || { echo 'OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB must be 1-999999' >&2; exit 1; }
  [[ $btip != "$from" ]] || { echo "oma-mirror-catchup: the producer is already at $btip; nothing to import" >&2; exit 1; }
  max=$(( OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB * 1048576 ))
  # Room for the download, its pack in incremental.git, and the link that --incremental then builds and checks.
  free=$(( $(df -Pk "$OMA_MIRROR_STATE" | awk 'NR == 2 {print $4}') * 1024 ))
  (( free >= 4 * max )) || { echo "oma-mirror-catchup: $(( free / 1048576 )) MiB free, under 4 x the bundle cap of $OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB MiB; nothing changed" >&2; exit 1; }
  b=$work/catchup.bundle t0=$SECONDS
  # The URL may be signed: it goes to curl in a 600 config file, never argv, and curl's own messages (which can
  # quote it) are dropped. No globbing (-g). Only https, also after redirects. Transient errors only are retried.
  [[ $burl != *[\\\"]* ]] || { echo 'oma-mirror-catchup: the bundle URL may not contain a backslash or a double quote' >&2; exit 1; }
  printf 'url = "%s"\n' "$burl" > "$work/curl.url"; chmod 600 "$work/curl.url"
  unset burl OMA_MIRROR_CATCHUP_BUNDLE_URL
  curl -sfLg --proto =https,file --proto-redir =https --connect-timeout 30 --max-filesize "$max" \
    --retry 5 --retry-max-time 1800 --max-time "$(left)" -o "$b" -K "$work/curl.url" 2> /dev/null || {
    echo "oma-mirror-catchup: the bundle could not be downloaded (curl exit $?); nothing changed" >&2; exit 1; }
  rm -f "$work/curl.url"
  size=$(wc -c < "$b" | tr -d ' ')
  (( size <= max )) || { echo "oma-mirror-catchup: the bundle is $size bytes, over the cap; nothing changed" >&2; exit 1; }
  got=$(sha256sum "$b" | cut -d' ' -f1)
  [[ $got == "$bsum" ]] || { echo "oma-mirror-catchup: bundle sha256 $got, expected $bsum; nothing changed" >&2; exit 1; }
  # Its prerequisites must all be in the producer (the published tip), and the expected tip must be one of its heads.
  GIT_NO_LAZY_FETCH=1 git -C "$repo" bundle verify -q "$b" 2> "$work/err" || {
    echo "oma-mirror-catchup: git bundle verify failed: $(tail -c 300 "$work/err" | tr '\n\r' '  '); nothing changed" >&2; exit 1; }
  ref=$(git -C "$repo" bundle list-heads "$b" | awk -v t="$btip" '$1 == t && $2 ~ /^refs\// {print $2; exit}')
  [[ -n $ref ]] || { echo "oma-mirror-catchup: $btip is not a head of the bundle; nothing changed" >&2; exit 1; }
  # Git checks that everything the tip reaches is present (the fetch's connectivity check); objects are named by their hash.
  GIT_NO_LAZY_FETCH=1 git -C "$repo" -c gc.auto=0 -c maintenance.auto=false -c fetch.fsckObjects=true \
    fetch -q --no-tags --no-write-fetch-head "$b" "+$ref:refs/catchup/tip" 2> "$work/err" || {
    git -C "$repo" update-ref -d refs/catchup/tip 2> /dev/null || true
    echo "oma-mirror-catchup: the bundle's objects failed the fetch checks: $(tail -c 300 "$work/err" | tr '\n\r' '  '); nothing changed" >&2; exit 1; }
  [[ $(git -C "$repo" rev-parse --verify refs/catchup/tip^{commit}) == "$btip" ]] || { git -C "$repo" update-ref -d refs/catchup/tip; exit 1; }
  GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$from" "$btip" || {
    git -C "$repo" update-ref -d refs/catchup/tip
    echo "oma-mirror-catchup: $btip does not descend from the producer's main $from; nothing changed" >&2; exit 1; }
  behind=$(GIT_NO_LAZY_FETCH=1 git -C "$repo" rev-list --count --first-parent "$from..$btip")
  git -C "$repo" update-ref refs/heads/main "$btip" "$from"
  git -C "$repo" update-ref -d refs/catchup/tip
  rm -f -- "$b"
  echo "oma-mirror-catchup: result=bundle from=$from tip=$btip first-parent=$behind bytes=$size seconds=$(( SECONDS - t0 )); next: the link is published without a fetch of main"
  exit 4
fi
# 1. main's commits since `from`, without trees or blobs, in a scratch repository borrowing the producer's objects.
git init -q --bare "$work/graph.git"
git -C "$repo" rev-parse --path-format=absolute --git-path objects > "$work/graph.git/objects/info/alternates"
git -C "$work/graph.git" update-ref refs/heads/have "$from"
# Git filters a fetch only from a promisor remote. This scratch repository is the only one marked so.
git -C "$work/graph.git" remote add origin "$url"
git -C "$work/graph.git" config remote.origin.promisor true
git -C "$work/graph.git" config remote.origin.partialclonefilter tree:0
git -C "$work/graph.git" config extensions.partialClone origin
tries=0
fetch_try list -C "$work/graph.git" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
  fetch -q --no-tags --no-write-fetch-head --filter=tree:0 origin +refs/heads/main:refs/heads/main
main=$(git -C "$work/graph.git" rev-parse --verify refs/heads/main^{commit})
GIT_NO_LAZY_FETCH=1 git -C "$work/graph.git" merge-base --is-ancestor "$from" "$main" || {
  echo 'oma-mirror-catchup: the producer is not behind main (older or divergent main); stopping' >&2; exit 1;
}
GIT_NO_LAZY_FETCH=1 git -C "$work/graph.git" rev-list --first-parent --reverse "$from..$main" > "$work/first-parent"
behind=$(wc -l < "$work/first-parent" | tr -d ' ')
awk -v n="$OMA_MIRROR_CATCHUP_STEP" 'NR % n == 0' "$work/first-parent" > "$work/steps"
[[ $behind == 0 || $(tail -1 "$work/steps" 2>/dev/null) == "$main" ]] || printf '%s\n' "$main" >> "$work/steps"
total=$(wc -l < "$work/steps" | tr -d ' ')
echo "oma-mirror-catchup: from=$from main=$main first-parent=$behind steps=$total step=$OMA_MIRROR_CATCHUP_STEP"
rm -rf "$work/graph.git"

# 2. Each step by SHA into the producer, which then points main at it (only forward).
i=0; have=$from
while read -r sha; do
  i=$(( i + 1 )); t0=$SECONDS; tries=0
  [[ $sha =~ ^[0-9a-f]{40}$ ]] || exit 1
  fetch_try "step $i/$total" -C "$repo" -c protocol.version=2 -c gc.auto=0 -c maintenance.auto=false \
    fetch -q --no-tags --no-write-fetch-head "$url" "$sha" || {
    # Exit 3: stopped after at least one good step (mirror-catchup.yml then publishes that partial link).
    (( i > 1 )) && exit 3; exit 1;
  }
  GIT_NO_LAZY_FETCH=1 git -C "$repo" cat-file -e "$sha^{commit}"
  GIT_NO_LAZY_FETCH=1 git -C "$repo" merge-base --is-ancestor "$have" "$sha"
  git -C "$repo" update-ref refs/heads/main "$sha" "$have"
  have=$sha
  echo "oma-mirror-catchup: step=$i/$total tip=$sha tries=$tries seconds=$(( SECONDS - t0 ))"
done < "$work/steps"
echo "oma-mirror-catchup: result=ok tip=$have steps=$total seconds=$(( SECONDS - start )); next: mirror_snapshot.sh --incremental"
