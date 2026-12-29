#!/usr/bin/env bash
# .github/lanes-merger-window on main (tools/batch_lib.sh merger_window): the lanes land in the 170 s after the merger's newest
# group was made, whenever they looked, with 40 s between two landings; after it they wait for the next group. Without the
# switch, or with another push gap of the merger's: as before. No network.
# Run: bash tests/test_lanes_merger_window.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export GIT_CONFIG_GLOBAL=/dev/null GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
WS=$T/ws; BC=$T/bc; mkdir -p "$BC"; git init -q -b main "$WS"; REPO=o/r; G=(git -C "$WS")
source "$here/tools/batch_lib.sh"
export BATCH_PUSH_GAP=150 BATCH_STARVED_GAP=0 BATCH_PUSH_STAMP="$T/stamp"
bot="41898282+github-actions[bot]@users.noreply.github.com"   # (the committer of the groups that the merger pushes with Git)
main() {  # <switch, - for no file> <the merger's push gap> <age of its newest group> [<age of the last landing>]
  local now c; now=$(date +%s); mkdir -p "$WS/.github"; rm -f "$WS/.github/lanes-merger-window" "$T"/stamp*
  [[ $1 == - ]] || printf -- "$1" > "$WS/.github/lanes-merger-window"
  printf -- "$2" > "$WS/.github/merger-push-gap"; echo 100 > "$WS/.github/lanes-push-gap"
  "${G[@]}" add -A; GIT_COMMITTER_DATE="$(( now - 4000 )) +0000" "${G[@]}" commit -q --allow-empty -m "set"
  c=$(GIT_COMMITTER_DATE="$(( now - 4000 )) +0000" "${G[@]}" commit-tree 'HEAD^{tree}' -m "a head")
  c=$(GIT_COMMITTER_DATE="$(( now - $3 )) +0000" GIT_COMMITTER_EMAIL=$bot "${G[@]}" commit-tree 'HEAD^{tree}' -p HEAD -p "$c" -m "Proof of x (#12)")
  "${G[@]}" reset -q --hard "$c"
  [[ -z ${4:-} ]] || GIT_COMMITTER_DATE="$(( now - $4 )) +0000" "${G[@]}" commit -q --allow-empty -m "[site] 3 files (claim c1)"
}
api() {  # <age> <author>: a merge made through GitHub's API on top (rest_merge.py, or a person's): GitHub commits it
  local now c; now=$(date +%s); c=$("${G[@]}" rev-parse 'HEAD^2')
  c=$(GIT_AUTHOR_NAME=$2 GIT_COMMITTER_NAME=GitHub GIT_COMMITTER_EMAIL=noreply@github.com GIT_COMMITTER_DATE="$(( now - $1 )) +0000" \
    "${G[@]}" commit-tree 'HEAD^{tree}' -p HEAD -p "$c" -m "Proof of y (#13)"); "${G[@]}" reset -q --hard "$c"
}
window() { local w; w=$(merger_window main); (( w <= $1 && w >= $1 - 5 )) || fail "$2: a window of $w s, want $1"; }
# (each case is a job that has just started: no earlier look, so no opening of 45 s)
yields() { local w; w=$(merger_yield_for main); [[ $w == "$1" ]] || fail "$2: waits $w s, want $1"; }
ok() { merger_push_s=; merger_push_ok main && (( merger_push_s <= $1 && merger_push_s >= $1 - 5 )) || fail "$2: no push, or ${merger_push_s:-?} s for it, want $1"; }
no() { ! merger_push_ok main || fail "$1: may push"; }
gap() { local w; w=$(gap_wait_for main); (( w <= $1 && w >= $1 - 5 )) || fail "$2: a gap of $w s, want $1"; }

main 'on\n' '180\n' 60 10; yields 0 "60 s after the group was made"; ok 110 "60 s after"; gap 30 "a landing 10 s ago"
main 'on\n' '180\n' 60 45; gap 0 "a landing 45 s ago"
main 'on\n' '180\n' 5; yields 0 "a group just landed"; ok 150 "a group just landed"
main 'on\n' '180\n' 135; yields 0 "35 s left"; ok 35 "35 s left"
main 'on\n' '180\n' 145 10; yields 15 "25 s left"; no "25 s left"; gap 90 "25 s left: the usual gap"
main 'on\n' '180\n' 300 10; yields 15 "the merger's turn"; no "the merger's turn"; gap 90 "the merger's turn"
main 'on\n' '180\n' 2000; yields 0 "an idle merger"; ok 150 "an idle merger"
# the opening of its time passed while the push was prepared: not pushed
main 'on\n' '180\n' 100; yields 0 "planned in time"; merger_window() { echo 12; }; no "prepared too late"
source "$here/tools/batch_lib.sh"
# one-by-one merges through the API do not set the merger's clock: only its own last group counts
for who in 'github-actions[bot]' somebody; do
  main 'on\n' '180\n' 175; api 5 "$who"; window 0 "a group 175 s ago, then a merge by $who through the API"
  main 'on\n' '180\n' 60; api 5 "$who"; window 110 "a group 60 s ago, then a merge by $who through the API"; yields 0 "the same"; ok 110 "the same"
done
# off, or the merger at another pace: as before
for v in - '' 'off\n' 'on' 'on \n' 'on 60\n'; do main "$v" '180\n' 60 10; yields 15 "switch [$v]"; no "switch [$v]"; gap 90 "switch [$v]"; done
for v in '90\n' '60\n' '' '180'; do main 'on\n' "$v" 60 10; yields 15 "push gap [$v]"; no "push gap [$v]"; gap 90 "push gap [$v]"; done
# the merger's clock: a group's successor never reads main before the quiet time is over
export OMA_WRITER_SPACING=1 GITHUB_WORKSPACE=$T OMA_WRITER_CLOCK=$T/clock; mkdir -p "$T/base/.github"; echo 180 > "$T/base/.github/merger-push-gap"
source "$here/tools/merger_spacing.sh"; now=$(date +%s); echo "$now" > "$T/clock"   # (a push that ended now, of a group made before it)
(( $(writer_gap_remaining "$now") >= 170 )) || fail "the merger's next turn comes $(writer_gap_remaining "$now") s after its push"
(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "lanes merger window: all checks passed"
