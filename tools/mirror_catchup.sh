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
elif [[ ${OMA_MIRROR_ANON:-0} != 1 ]]; then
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
