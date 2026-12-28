#!/usr/bin/env bash
# .github/merger-repush "on": a group push that GitHub refused with "fatal error in commit_refs", main read again and
# unmoved, is sent once more, the same commits, after a pause (tools/git_merge.sh push_group_again). Real
# tools/git_merge.sh and tools/merger_spacing.sh on local repositories, with two workers in one group (four in accept);
# only the floor of 91 s in the fixture's copy of merger_spacing.sh is cut to 2 s, and the reads after a failed push
# pause 0.3 s instead of 4 and 8. What happens during the pause is staged by a "sleep" of its own length (7 s), so no
# case depends on timing.
# In every case each file is on main exactly once and at most one push is added to a group.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
cases="accept twice before before-top during crossed during-top after lane lane-during blocked short absent off expired malformed"
if [[ -z ${CASE:-} ]]; then
  # The switch's own words.
  root=$(mktemp -d); mkdir -p "$root/base/.github"
  eval "$(sed -n '/^group_again_wait() {/,/^}/p' "$here/tools/git_merge.sh")"
  far=$(( $(date +%s) + 600 )); past=$(( far - 700 ))
  try() {  # $1 the line, $2 the pause it gives ("": off)
    local got; printf '%s' "$1" > "$root/base/.github/merger-repush"
    got=$(GITHUB_WORKSPACE=$root group_again_wait) || got=""
    [[ $got == "$2" ]] || { echo "test_git_merge_repush: '$1' reads as '$got', not '$2'" >&2; exit 1; }
  }
  try $'on\n' 10; try on 10; try "on $far" 10; try "on $far 5" 5; try "on $far 30"$'\n' 30
  for line in "" $'\n' off "off $far" On yes "on 12" "on 10 $far" "on $past" "on $past 10" "on $far 4" "on $far 31" "on $far 07" \
      "on $far 0" "on $far -9" "on $far ten" "on $far 7.5" "on $far 10 x" "on x" $'on\r'; do try "$line" ""; done
  rm "$root/base/.github/merger-repush"
  if GITHUB_WORKSPACE=$root group_again_wait; then echo "test_git_merge_repush: on without a file" >&2; exit 1; fi
  rm -rf "$root"
  # The second push is the first one's command, word for word.
  [[ $(grep -oE 'OUT=\$\(OMA_ORDINARY_GROUP_TURN=1 writer_transport_group .*' "$here/tools/git_merge.sh" | sort | uniq -c | awk '{print $1}') == 2 ]] ||
    { echo "test_git_merge_repush: the two group pushes are not the same command" >&2; exit 1; }
  echo "test_git_merge_repush (switch): ok"
  for c in $cases; do CASE=$c bash "$0"; done; exit
fi
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
real_git=$(command -v git) real_sleep=$(command -v sleep)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset OMA_MERGE_ALONE OMA_VERDICT_T0 || :
out="$fixture/merger_out.txt"
mkdir -p "$fixture/bin"
cat > "$fixture/act.sh" <<EOF
land_first() {  # the push that was "refused" reaches main after all
  local -a old; mapfile -d '' -t old < "$fixture/argv"
  local rc=0; ( cd "\$(cat "$fixture/cwd")" && "$real_git" "\${old[@]}" ) > "$fixture/late.log" 2>&1 || rc=\$?
  echo "\$rc" > "$fixture/late.rc"
}
lane() {  # another writer's landing on the main of this moment
  "$real_git" -C "$fixture/other" fetch -q origin main && "$real_git" -C "$fixture/other" reset -q --hard FETCH_HEAD &&
    echo other > "$fixture/other/proofs/other.lean" && "$real_git" -C "$fixture/other" add -A &&
    "$real_git" -C "$fixture/other" commit -qm "[site] other" &&
    "$real_git" -C "$fixture/other" push -q "file://$fixture/origin.git" HEAD:refs/heads/main && : > "$fixture/lane"
}
refuse() {
  echo " ! [remote rejected] HEAD -> main (\$1)" >&2
  echo "error: failed to push some refs to 'https://github.com/o/r'" >&2
  exit 1
}
EOF
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  [[ \$a == push ]] || continue
  source "$fixture/act.sh"
  printf '%s %s %s\n' "\$(date +%s)" "\${@: -1}" "\$(cat "$fixture/clock")" >> "$fixture/pushes"
  case \$(wc -l < "$fixture/pushes"):$CASE in
    1:*) printf '%s\n' "\$PWD" > "$fixture/cwd"; printf '%s\0' "\$@" > "$fixture/argv"; refuse "fatal error in commit_refs" ;;
    2:twice) refuse "fatal error in commit_refs" ;;
    2:after)
      ( until grep -q "writer requeue" "$out"; do "$real_sleep" 0.2; done; land_first ) > /dev/null 2>&1 7>&- 8>&- 9>&- < /dev/null &
      refuse "fatal error in commit_refs" ;;
    2:during) land_first ;;
    2:crossed) land_first; refuse "cannot lock ref 'refs/heads/main': is at 1111111111111111111111111111111111111111 but expected 2222222222222222222222222222222222222222" ;;
    2:during-top) land_first; lane ;;
    2:lane-during) lane ;;
  esac
  break
done
exec "$real_git" "\$@"
EOF
cat > "$fixture/bin/sleep" <<EOF
#!/usr/bin/env bash
case \$1 in
  4|8) exec "$real_sleep" 0.3 ;;
  7) source "$fixture/act.sh"; date +%s >> "$fixture/pauses"
     case $CASE in
       accept) exec "$real_sleep" 7 ;;
       before) land_first ;;
       before-top) land_first; lane ;;
       lane) lane ;;
       blocked) : > "$fixture/writer-block-main" ;;
     esac ;;
  *) exec "$real_sleep" "\$@" ;;
esac
EOF
chmod +x "$fixture/bin/git" "$fixture/bin/sleep"
git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
sed -e 's/gap > 91 ? gap : 91/gap > 2 ? gap : 2/' -e 's/last + 91/last + 2/g' "$here/tools/merger_spacing.sh" > "$fixture/seed/tools/merger_spacing.sh"
! grep -qE '(last \+|\?|:) 91' "$fixture/seed/tools/merger_spacing.sh" || { echo "the fixture's floor was not cut" >&2; exit 1; }
gap=15; echo "$gap" > "$fixture/seed/.github/merger-push-gap"
now=$(date +%s)
echo "on $((now + 900))" > "$fixture/seed/.github/merger-failed-clock"
case $CASE in
  absent) ;;
  off) echo off > "$fixture/seed/.github/merger-repush" ;;
  expired) echo "on $((now - 5)) 7" > "$fixture/seed/.github/merger-repush" ;;
  malformed) echo "on $((now + 900)) 7 7" > "$fixture/seed/.github/merger-repush" ;;
  *) echo "on $((now + 900)) 7" > "$fixture/seed/.github/merger-repush" ;;
esac
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git clone -q "file://$fixture/origin.git" "$fixture/other"
members="11 12"; [[ $CASE != accept ]] || members="11 12 13 14"
: > "$out"; echo "$((now - 500))" > "$fixture/clock"
for p in $members; do
  git -C "$fixture/seed" checkout -q -b "pr$p" main
  echo "theorem t$p : True := trivial" > "$fixture/seed/proofs/p$p.lean"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm "p$p"
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$p/head"
  mkdir -p "$fixture/work_$p"
  git clone -q "file://$fixture/origin.git" "$fixture/work_$p/base"
done
ln -s "work_11/base" "$fixture/base"   # (the dispatcher's own checkout, for the switches)
# The workers wait behind the main lock until all have asked, so that one push carries them all.
exec 6> /tmp/oma-git-merge-main.lock; flock -w 60 6 || { echo "main lock busy" >&2; exit 1; }
[[ $CASE != short ]] || export OMA_VERDICT_T0=$((now - 940))
declare -A pid=()
for p in $members; do
  ( cd "$fixture/work_$p" && exec env PATH="$fixture/bin:$PATH" GITHUB_WORKSPACE="$fixture" OMA_WRITER_SPACING=1 \
      OMA_WRITER_CLOCK="$fixture/clock" REPO=o/r PR="$p" HEAD_SHA="$(git -C "$fixture/seed" rev-parse "pr$p")" \
      FPATH="proofs/p$p.lean" MODE=new TITLE="p$p" \
      timeout -k 2 150 bash "$here/tools/git_merge.sh" > "$fixture/out.$p" 2> "$fixture/gm.$p" 6>&- ) &
  pid[$p]=$!
done
bad() {
  echo "test_git_merge_repush ($CASE): $*" >&2; tail -n +1 "$fixture"/gm.* "$fixture"/out.* "$out" "$fixture/pushes" >&2 || :
  local p; for p in $members; do kill "${pid[$p]}" 2>/dev/null || :; done; exit 1
}
for (( i = 0; ; i++ )); do
  asked=("$Q"/req/[0-9]*); [[ ! -e ${asked[0]} || ${#asked[@]} != $(wc -w <<< "$members") ]] || break
  (( i < 300 )) || bad "the requests were not queued"; sleep 0.2
done
flock -u 6; exec 6>&-
rcs=""
for p in $members; do rc=0; wait "${pid[$p]}" || rc=$?; rcs+="$rc "; done
for p in $members; do
  n=$(git --git-dir="$fixture/origin.git" log --first-parent --format=%H main -- "proofs/p$p.lean" | wc -l)
  [[ $n == 1 || $CASE == blocked && $n == 0 ]] || bad "p$p is on main $n times"
done
on_main() {  # every worker was given its own commit, and that commit is on main
  local p sha
  for p in $members; do
    sha=$(cat "$fixture/out.$p")
    [[ $sha =~ ^[0-9a-f]{40}$ && $(git --git-dir="$fixture/origin.git" log --first-parent --format=%H main -- "proofs/p$p.lean") == "$sha" ]] ||
      bad "#$p was given '$sha'"
  done
}
lines() { [[ $(grep -c "$1" "$out" || :) == "$2" ]] || bad "'$1' logged $(grep -c "$1" "$out" || :) times, not $2"; }
said() {
  lines "group push again:" 1
  grep -qE "^[0-9:]{8} group push again: $1, requests=[24], slot=[0-9]+$" "$out" || bad "not logged: $1"
}
count() { [[ $(wc -l < "$fixture/pushes") == "$1" ]] || bad "$(wc -l < "$fixture/pushes") pushes, not $1"; }
commits() { [[ $(cat "$fixture"/gm.* | grep -c '^group commit: ') == "$1" ]] || bad "not $1 group commits"; }
at() { sed -n "$1p" "$fixture/pushes" | cut -d' ' -f"$2"; }
same() { [[ $(at 1 2) == "$(at 2 2)" ]] || bad "the second push is not the same commit"; }
all_ok() { [[ $rcs =~ ^(0 )+$ ]] || bad "exit codes $rcs"; on_main; }
kept() { grep -q "writer requeue: 2/2 kept for the next paced group, .*reason=$1" "$out" || bad "not kept: $1"; }
gap_after() {  # the next group's push, number $2, came a whole gap after push $1
  (( $(at "$2" 1) >= $(at "$1" 1) + gap - 1 )) || bad "push $2 came $(( $(at "$2" 1) - $(at "$1" 1) )) s after push $1"
}
read -r stamp < "$fixture/clock"
failed='group push failed: rc=1 kind=commit-refs main=unmoved'
case $CASE in
  accept)
    all_ok; count 2; same; commits 1; said "accepted after 7 s"; lines "$failed requests=4" 1; lines "writer requeue" 0
    grep -q '^group commit: 4 merges in one push .* pushed-again ' "$fixture"/gm.* || bad "no group commit line"
    lines "group push stages: requests=4 rc=0" 1
    (( $(at 2 1) >= $(at 1 1) + 7 )) || bad "no pause"
    # The clock is the second push's own, as after any push that went through, and it was shut while that push ran.
    (( stamp >= $(at 2 1) && stamp <= $(date +%s) )) || bad "clock $stamp"
    (( $(at 2 3) >= $(at 2 1) + 155 )) || bad "the clock was open during the second push"
    read -r start end < "$fixture/clock.ordinary"
    [[ $end == "$stamp" ]] && (( start >= $(at 1 1) + 7 )) || bad "the push's own start is not the second's"
    [[ ! -e $fixture/clock.before ]] || bad "a clock to give back is left"
    # And the first push, should it still arrive: nothing.
    was=$(git --git-dir="$fixture/origin.git" rev-parse main); source "$fixture/act.sh"; land_first
    [[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$was" ]] || bad "the first push moved main afterwards" ;;
  twice)
    all_ok; count 3; same; commits 1; said "refused again after 7 s"; lines "$failed requests=2" 2; kept transport-base-confirmed
    lines "writer requeue" 1; gap_after 2 3 ;;
  before|before-top)
    all_ok; count 1; commits 1; said "not needed, the first push landed late"; lines "group push failed" 0; lines "writer requeue" 0
    (( stamp >= $(at 1 1) + 155 )) || bad "clock $stamp was given back" ;;
  during)
    all_ok; count 2; same; commits 1; said "accepted after 7 s"; lines "$failed" 1; lines "writer requeue" 0 ;;
  crossed|during-top)
    all_ok; count 2; same; commits 1; said "refused after 7 s, but these commits are on main"; lines "group push failed" 1; lines "writer requeue" 0
    (( stamp >= $(at 2 1) + 155 )) || bad "clock $stamp was given back" ;;
  after)
    said "refused again after 7 s"; same; lines "$failed" 2; kept transport-base-confirmed
    [[ $(cat "$fixture/late.rc") == 0 ]] || bad "the late landing was not staged"
    [[ $(git --git-dir="$fixture/origin.git" rev-list --count --merges main) == 2 ]] || bad "merged more than once"
    [[ $rcs =~ ^([023]\ )+$ ]] || bad "exit codes $rcs" ;;
  lane)
    all_ok; count 2; commits 1; said "not sent, main moved meanwhile"; lines "$failed" 1; kept transport-base-confirmed; gap_after 1 2 ;;
  lane-during)
    all_ok; count 3; same; commits 1; said "refused again after 7 s"; lines "$failed" 1; lines "main=moved" 1; kept transport-main-moved ;;
  blocked)
    count 1; said "not sent, the turn is another writer's"; lines "$failed" 1
    [[ $rcs == "3 3 " ]] || bad "exit codes $rcs"
    (( stamp <= $(at 1 1) && stamp >= $(at 1 1) - 3 )) || bad "clock $stamp is not the first push's start" ;;
  short)
    all_ok; count 2; [[ ! -e $fixture/pauses ]] || bad "it paused"
    said "not sent, this worker has too little time left"; lines "$failed" 1; kept transport-base-confirmed; gap_after 1 2 ;;
  absent|off|expired|malformed)
    all_ok; count 2; lines "group push again" 0; [[ ! -e $fixture/pauses ]] || bad "it paused"
    lines "$failed" 1; kept transport-base-confirmed; gap_after 1 2 ;;
esac
case $CASE in before-top|during-top|lane|lane-during)
  [[ -e $fixture/lane ]] && git --git-dir="$fixture/origin.git" cat-file -e main:proofs/other.lean || bad "the other writer's file is not on main" ;;
esac
echo "test_git_merge_repush ($CASE): ok (${rcs% })"
