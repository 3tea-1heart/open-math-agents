# shellcheck shell=bash
# tools/rest_merge.sh: the group leader merges its finished group with GitHub's REST merge, one pull request at a time,
# while GitHub refuses Git pushes. Sourced by tools/git_merge.sh; the requests are made by tools/rest_merge.py.
# Trusted, it never runs pull request code.
#
# 28 Dec: from 20:08Z every group push (34 requests) ended in "fatal error in commit_refs" with main unmoved, while REST merges of
# single pull requests went through.
# It acts only after a group push that GitHub refused (429) or left unanswered with main read again and unmoved, and for
# 15 minutes after one instead of the push. The group is the one built and checked for that push, on the live main.
# Only new files: a replacement of a proof, a physics problem's file (.pin) and a handed-off review keep the Git push.
# Each merged request gets its result at once, so its own worker credits it as after a push.
# Switch: .github/merger-rest-push, one line "on <expiry> [merges a minute]" (a 10-digit Unix time; 1 to 8, 1 if not
# given), read from the merger's own checkout before every merge. Absent, past or anything else: off, as today.
# At GitHub's first limit or unexpected refusal it stops until that line is changed (rest-merge-stopped holds the line).
rest_merge_on() {
  local root=${GITHUB_WORKSPACE:-} mode="" expiry="" rate="" extra="" stopped=""
  local -a ctl=()
  [[ -n $root && ! -e $root/budget_low && ${OMA_WRITER_SPACING:-} == 1 && ${GH_HOST:-github.com} == github.com &&
     -n ${GH_TOKEN_BASE:-} && -x ${GH_BIN:-} && -r base/tools/rest_merge.py ]] &&
    { mapfile -t ctl < "$root/base/.github/merger-rest-push"; } 2>/dev/null && (( ${#ctl[@]} == 1 )) || return 1
  read -r mode expiry rate extra <<< "${ctl[0]}"
  [[ $mode == on && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ && ${rate:=1} =~ ^[1-8]$ ]] &&
    (( $(date +%s) < expiry )) && ! publisher_owns_main || return 1
  # (.github/merger-api-merge on: verdict_one.sh merges through the API itself, at its own pace. Never both)
  ! merger_api_merge_gap > /dev/null || return 1
  if [[ -e $root/rest-merge-stopped ]]; then
    { read -r stopped < "$root/rest-merge-stopped"; } 2>/dev/null || return 1
    [[ $stopped != "${ctl[0]}" ]] || return 1
  fi
  [[ -z $(find "$root/rest-merge-wait" -mmin -5 2>/dev/null) ]] || return 1
  REST_MERGE_LINE=${ctl[0]} REST_MERGE_RATE=$rate
}
rest_merge_first() {  # a push was refused in the last 15 minutes: REST before the next one
  rest_merge_on && [[ -n $(find "$GITHUB_WORKSPACE/git-push-refused-at" -mmin -15 2>/dev/null) ]]
}
rest_merge_after() { rest_merge_on && : > "$GITHUB_WORKSPACE/git-push-refused-at"; }  # GitHub has just refused this group's push
rest_merge_room() {  # what one series can merge (240 s), and four more: some of the oldest may have to wait for Git
  rest_merge_first && printf '%s\n' "$(( REST_MERGE_RATE * 4 + 4 ))"
}
rest_merge_log() {
  echo "rest merge: $1" >&2
  [[ ! -f ${GITHUB_WORKSPACE:-}/merger_out.txt ]] ||
    printf '%s rest merge: %s\n' "$(date -u +%H:%M:%S)" "$1" >> "$GITHUB_WORKSPACE/merger_out.txt" || :
}
# 0: a series was made and every request of the group is answered or keeps its turn. 1: nothing was asked of GitHub.
rest_merge_group() {
  local R S X P H F M rest word="" merged=0 back=0 age born now t=$SECONDS left
  local -a keep=() noted=()
  local -A gone=()
  (( ! ${handoff_request:-0} && ! ${#alt_prs[@]} )) && [[ -n ${verified_main:-} && $verified_main == "$MAIN" ]] || return 1
  # (this worker is stopped at 1200 s)
  [[ ${OMA_VERDICT_T0:-} =~ ^[1-9][0-9]{9}$ ]] && now=$(date +%s) && left=$(( 1100 - now + OMA_VERDICT_T0 )) || return 1
  (( left < 240 )) || left=240
  (( left >= 60 )) || return 1
  : > gm_rest_rows
  while IFS=$'\t' read -r R S X; do
    [[ $S == OK && $R =~ ^[0-9]+\.[0-9]+\.[0-9]+$ ]] || continue
    IFS=$'\t' read -r P H F M rest 2>/dev/null < "$Q/req/$R" || continue
    [[ $M == new && ${confirmed[$R]:-} == "$H" ]] || continue
    [[ -z $(find "$GITHUB_WORKSPACE/rest-merge-refused/$P.$H" -mmin -30 2>/dev/null) ]] || { noted+=("$R"); continue; }
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$X" "$P" "$H" "$F" "$R" "$Q/req/$R" >> gm_rest_rows
  done < gm_results
  [[ -s gm_rest_rows ]] || (( ${#noted[@]} )) || return 1
  # A pull request that GitHub refused in the last half hour gives its place back: only a Git push can land it.
  for R in "${noted[@]}"; do finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )); done
  if [[ ! -s gm_rest_rows ]]; then word=refused; else
  while IFS=$'\t' read -r S R X; do
    case $S in
      OK) [[ $X =~ ^[0-9a-f]{40}$ ]] || { S=DEFER; X=-; }
          printf '%s\t%s\n' "$S" "$X" > "$Q/res/.$R"; mv "$Q/res/.$R" "$Q/res/$R"; rm -f "$Q/req/$R"
          gone[$R]=1; merged=$(( merged + 1 )) ;;
      DEFER) finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )) ;;
      END) word=$R ;;
    esac
  done < <(OMA_REST_MERGE_CLOCK="$GITHUB_WORKSPACE/rest-merge-last" OMA_REST_MERGE_REFUSED="$GITHUB_WORKSPACE/rest-merge-refused" \
             OMA_API_OBJECT_WAIT="$GITHUB_WORKSPACE/rest-wait" timeout -k 5 "$(( left + 60 ))" \
             python3 -I base/tools/rest_merge.py "$MYREPO" "$MAIN" "$left" "$GITHUB_WORKSPACE/base/.github/merger-rest-push" < gm_rest_rows)
  fi
  case ${word:-none} in
    done|time|moved|refused) ;;
    stop) printf '%s\n' "$REST_MERGE_LINE" > "$GITHUB_WORKSPACE/rest-merge-stopped" ;;
    *) : > "$GITHUB_WORKSPACE/rest-merge-wait"
       if [[ -z $word ]]; then   # (ended by force: a merge may be on its way. Every request of the series is read again)
         while IFS=$'\t' read -r _ _ _ _ R _; do
           [[ -n ${gone[$R]:-} ]] || { finish_group DEFER "$R"; gone[$R]=1; back=$(( back + 1 )); }
         done < gm_rest_rows
       fi ;;
  esac
  # The refused push gives its window back: the next series is no push and waits for none.
  [[ ! -e ${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}.before ]] || writer_clock_restore || :
  # The others keep their turn while their worker has the time for another series; then they are reviewed again.
  now=$(date +%s)
  for R in "${REQS[@]}"; do
    [[ -z ${gone[$R]:-} && -f $Q/req/$R ]] || continue
    born=${R#.}; born=${born:0:10}   # (a pinned or pooled request's name starts with a dot)
    [[ $born =~ ^[1-9][0-9]{9}$ ]] || { finish_group DEFER "$R"; back=$(( back + 1 )); continue; }
    age=$(( now - born + 90 ))
    if (( age < 780 )); then keep+=("$R"); else finish_group DEFER "$R"; back=$(( back + 1 )); fi
  done
  rest_merge_log "end=${word:-none} merged=$merged back=$back kept=${#keep[@]} requests=${#REQS[@]} s=$(( SECONDS - t ))"
  return 0
}
