#!/usr/bin/env bash
# .github/site-ax-stop.sh: may a site lane use the new checking server (docs/checking-boxes.md, "A new box on one site lane")?
# Used by the lanes SITE_AX_LANE names only (tools/site_lane.sh, tools/site_batch.sh check_only_stop). On GitHub these say no:
#   .github/site-ax-lane-stop on main       the stop: written at the server's first wrong verdict, with what happened
#                                           (to every lane)
#   refs/tags/oma-site-ax/in-use-<lane>     that lane's hold: made before a run sends its first file, taken away at that
#                                           run's end once no stop is left to write. GitHub makes a ref once only, so one
#                                           run of a lane at a time has it. A stop that could not be written, or a run
#                                           that died, leaves it there: that lane is off until a person deletes it
#   refs/tags/oma-site-ax/in-use            to every lane too: made by a run whose stop could not be written on main (and,
#                                           before there was a hold for each lane, by the one run that used the server)
# and .github/site-ax-replay on main must be there: the replay's summary, these four lines and nothing else:
#   files=<1000 or more>  wrong=0  rerun_alone=<files run again alone after a memory limit>  date=<YYYY-MM-DD>
# GitHub's REST API only, with the job's own token (contents: write, as for the lane's landings): no git fetch.
#   read <seen>               0: may be used. 1: stopped. 3: no good summary. 5: the tag that stops every lane is there.
#                             2: not known, taken as no. (<seen>: the
#                             summary already read, so that it is read once. .github is listed, so that a 404 for want
#                             of access is never read as "no stop")
#   hold <file> <lane>        0: this run has the hold (<file>). 1: it is there already. 2: not known, taken as no
#   write <text> [<hold file>] 0: the stop is on main (<text>.saved says so). 1: it is not: with <hold file>, the tag that
#                             stops every lane is made at once, not only at the run's end (free tries both again)
#   every                     (a landing's own look, tools/site_batch.sh ax_tag_ok: the stop itself it reads in the main
#                             it lands on) 0: the tag that stops every lane is not there. 5: it is. 2: not known
#   free <file> <text> <lane> a run's end: writes the stop if <text> is there, then takes the hold away. 0: done. 1: the
#                             stop is not on main (the hold stays), the tag that stops every lane is there. 4: nor is
#                             that tag: only this lane is off. 2: the hold could not be taken away
# (Beside the stop and the summary, not in tools/: a change there makes the merger copy every slot's tools again)
set -uo pipefail
stop=site-ax-lane-stop replay=site-ax-replay all=oma-site-ax/in-use r=repos/${REPO:-}
nap() { sleep "$(( $1 * ${AX_STOP_PAUSE:-3} ))"; }
# (GitHub's message for a call that failed, kept beside: said on stderr, the lane's log, when the answer is 2, not known;
# 27 Dec, site-5 run 52176773934: "could not be read" at all three claims, and nothing said why)
# (no temporary file to be had: GitHub's words are not kept, every call as before, Neon r1 P1)
errf=$(mktemp 2>/dev/null) && [[ -f $errf && -w $errf ]] || errf=""
trap 'c=$?; if [[ -n $errf ]]; then if (( c == 2 )) && [[ -s $errf ]]; then tail -n 3 "$errf" | sed "s/^/site-ax-stop.sh ${1:-}: GitHub said: /" >&2; fi; rm -f "$errf" "$errf.one"; fi; exit $c' EXIT
api() {
  local e c a w=""
  if [[ -z $errf ]]; then timeout -k 5 20 gh api "$@" 2>/dev/null; return; fi
  timeout -k 5 20 gh api "$@" 2> "$errf.one" && return 0
  c=$?; e=$(cat "$errf.one" 2>/dev/null); rm -f "$errf.one"
  for a in "$@"; do [[ $a != repos/* ]] || { w=${a%%\?*}; break; }; done
  printf '%s: %s\n' "${w#"$r/"}" "$(tr '\n' ' ' <<< "${e:-no answer (exit $c)}" | cut -c1-300)" >> "$errf" 2>/dev/null
  return $c
}
list() { l=$(api "$r/contents/.github?ref=main" --jq '.[] | "\(.sha) \(.name)"') && [[ -n $l ]]; }
has() { [[ $'\n'$l$'\n' =~ $'\n'([0-9a-f]{40})" $1"$'\n' ]]; }   # (its blob: BASH_REMATCH[1])
summary() {   # <file>: the replay's summary, in its one form
  local n a d
  n=$(sed -n '1s/^files=\([1-9][0-9]\{3,6\}\)$/\1/p' "$1"); a=$(sed -n '3s/^rerun_alone=\(0\|[1-9][0-9]\{0,6\}\)$/\1/p' "$1")
  d=$(sed -n '4s/^date=\(20[0-9][0-9]-[0-9][0-9]-[0-9][0-9]\)$/\1/p' "$1")
  [[ -n $n && -n $a && -n $d ]] && (( a <= n )) && [[ $(date -u -d "$d" +%F 2>/dev/null) == "$d" && ! $d > $(date -u +%F) ]] &&
    printf 'files=%s\nwrong=0\nrerun_alone=%s\ndate=%s\n' "$n" "$a" "$d" | cmp -s - "$1"
}
look() {
  local b
  list || return 2
  ! has "$stop" || return 1
  has "$replay" || return 3
  b=${BASH_REMATCH[1]}; [[ $(cat "$1" 2>/dev/null) != "$b" ]] || return 0
  api -H "Accept: application/vnd.github.raw" "$r/git/blobs/$b" > "$1.text" || return 2
  summary "$1.text" || return 3
  printf '%s\n' "$b" > "$1"
}
write() {
  local t
  [[ ! -e $1.saved ]] || return 0
  for t in 1 2 3; do
    if api -X PUT "$r/contents/.github/$stop" -f branch=main -f content="$(base64 -w0 "$1")" \
      -f message="Site lane: stop the new checking server"$'\n\n'"See .github/$stop." > /dev/null ||
      { list && has "$stop"; }; then : > "$1.saved"; return 0; fi   # (refused because it is there already: stopped)
    (( t == 3 )) || nap "$t"
  done
  return 1
}
lane() { [[ ${1:-} =~ ^site-[0-9]$ ]] || { echo "site-ax-stop.sh: '${1:0:20}' is not a site lane" >&2; exit 2; }; tag=$all-$1; }
holder() {   # [<tag>]: $h: whose the hold (or that tag) is. 0: read. 1: there is none. 2: not known
  h=$(timeout -k 5 20 gh api "$r/git/ref/tags/${1:-$tag}" --jq .object.sha 2>&1) && [[ $h =~ ^[0-9a-f]{40}$ ]] && return 0
  [[ $h != *"HTTP 404"* ]] || return 1
  [[ -z $errf ]] || printf 'git/ref/tags/%s: %s\n' "${1:-$tag}" "$(tr '\n' ' ' <<< "${h:-no answer}" | cut -c1-300)" >> "$errf" 2>/dev/null
  return 2
}
# (the summary and no stop: then the tag that stops every lane, which must be known not to be there)
may() { look "$1" || return; holder "$all"; case $? in 0) return 5 ;; 1) return 0 ;; *) return 2 ;; esac; }
# everyone <file>: the stop could not be written: the tag that stops every lane, on this run's own tag object (its message
# names the run). 0: it is there
everyone() {
  local s t c
  s=$(cat "$1" "$1.asked" 2>/dev/null | grep -E '^[0-9a-f]{40}$' | tail -n 1); [[ -n $s ]] || return 1
  for t in 1 2 3; do
    api "$r/git/refs" -f ref="refs/tags/$all" -f sha="$s" > /dev/null; c=$?
    (( c )) && { holder "$all"; c=$?; }   # (refused because it is there already, or the answer lost)
    (( c )) || return 0
    (( t == 3 )) || nap "$t"
  done
  return 1
}
case ${1:-} in
  read) for t in 1 2 3; do may "$2"; c=$?; (( c == 2 && t < 3 )) || exit "$c"; nap "$t"; done ;;
  hold)
    lane "${3:-}"
    # (the tag objects of this run's own, one a line in <file>.asked: whose the hold is stays known when an answer is lost;
    # every one this run made is kept, since a ref asked for and answered "not there" may still be made, Neon r1 P1)
    s=$(tail -n 1 "$2.asked" 2>/dev/null)
    for t in 1 2 3; do
      # (the tag on main's tip as GitHub has it now, read just before. 27 Dec: GitHub refused the job's token the ref on
      # one run's own commit, 21126e28 (site-5 run 52176773934: 403 "Resource not accessible by integration"), while a
      # ref on main's tip, and on two other commits whose workflows also differ from main's, was made: the rule is not
      # fully known, main's tip passed. Unreadable: the run's own commit, as before. What it points at is read by
      # nobody: the hold is whose tag object it is)
      o=""; [[ -n $s ]] || o=$(api "$r/git/ref/heads/main" --jq .object.sha); [[ $o =~ ^[0-9a-f]{40}$ ]] || o=${GITHUB_SHA:-}
      [[ -n $s ]] || s=$(api "$r/git/tags" -f tag="$tag" -f object="$o" -f type=commit --jq .sha \
        -f message="Lane $3, run ${GITHUB_RUN_ID:-?} attempt ${GITHUB_RUN_ATTEMPT:-?}, $(date -u +%FT%TZ): this run uses the new checking server. Left here after the run's end: its stop could not be written, or the run died. Read that run's log, then delete this tag (docs/checking-boxes.md).")
      if [[ $s =~ ^[0-9a-f]{40}$ ]]; then
        grep -qxF "$s" "$2.asked" 2>/dev/null || printf '%s\n' "$s" >> "$2.asked" || exit 2
        if api "$r/git/refs" -f ref="refs/tags/$tag" -f sha="$s" > /dev/null; then { printf '%s\n' "$s" > "$2" && rm -f "$2.asked"; } || exit 2; exit 0; fi
        holder; c=$?
        if (( c == 0 )); then
          grep -qxF "$h" "$2.asked" || { rm -f "$2.asked"; exit 1; }   # (another run's)
          { printf '%s\n' "$h" > "$2" && rm -f "$2.asked"; } || exit 2; exit 0
        fi
        # (no hold there: the next try makes a new tag object on main's tip as it is then, rather than asking again for a
        # ref on the same commit; this one stays in <file>.asked, so that a ref made late on it is still known as ours)
        if (( c == 1 )); then s=""; fi
      else s=""; fi
      (( t == 3 )) || nap "$t"
    done
    exit 2 ;;
  write)
    write "$2" && exit 0; [[ -n ${3:-} ]] || exit 1
    # (this runs beside the lane: the run's end may write the stop meanwhile and look for the tag before it is made. So
    # <text>.saved is looked at before the tag is made and again after: the stop on main, no tag of this run stays)
    [[ ! -e $2.saved ]] || exit 0
    s=$(cat "$3" "$3.asked" 2>/dev/null | grep -E '^[0-9a-f]{40}$'); everyone "$3"
    [[ -e $2.saved ]] || exit 1
    if [[ -n $s ]] && holder "$all" && grep -qxF "$h" <<< "$s"; then api -X DELETE "$r/git/refs/tags/$all" > /dev/null; fi
    exit 0 ;;
  every)
    # (a 404 for want of access is never read as "no tag": main's own ref must be readable with it)
    for t in 1 2; do
      holder "$all"
      case $? in 0) exit 5 ;; 1) [[ ! $(api "$r/git/ref/heads/main" --jq .object.sha) =~ ^[0-9a-f]{40}$ ]] || exit 0 ;; esac
      (( t == 2 )) || nap "$t"
    done
    exit 2 ;;
  free)
    lane "${4:-}"
    if [[ -e $3 ]] && ! write "$3"; then if everyone "$2"; then exit 1; fi; exit 4; fi
    s=$(cat "$2" "$2.asked" 2>/dev/null | grep -E '^[0-9a-f]{40}$'); [[ -n $s ]] || exit 0
    # (the stop is on main now: the tag an earlier try of this run made in its place goes, never another run's. Not known
    # or not taken away: it stays, and the server is off until a person deletes it)
    if [[ -e $3 ]] && holder "$all" && grep -qxF "$h" <<< "$s"; then api -X DELETE "$r/git/refs/tags/$all" > /dev/null; fi
    for t in 1 2 3; do   # (never another run's hold: only one of this run's tag objects)
      holder; c=$?
      if (( c == 0 )) && grep -qxF "$h" <<< "$s"; then api -X DELETE "$r/git/refs/tags/$tag" > /dev/null; c=$?; elif (( c < 2 )); then c=0; fi
      (( c )) || { rm -f "$2" "$2.asked"; exit 0; }
      (( t == 3 )) || nap "$t"
    done
    exit 2 ;;
  *) echo "usage: site-ax-stop.sh read <seen> | hold <file> <lane> | write <text> [<hold file>] | every | free <file> <text> <lane>" >&2; exit 2 ;;
esac
