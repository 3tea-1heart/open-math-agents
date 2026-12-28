#!/usr/bin/env bash
# 28 Dec: the loop's group landings wait through BATCH_LAND_REFUSED_SECONDS of main refused, in a row AND in all (a read
# of main in between counts nothing back), and never past the loop's deadline (tools/batch_lib.sh land_pause with
# LAND_TOTAL_MAX / LAND_DEADLINE; tools/batch_pr.sh land_group / --land-group). Unset: as before.
set -u
cd "$(dirname "$0")/.."
fail=0; ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
eval "$(sed -n '/^_map_throttled() {/,/^}/p;/^git_wait() {/,/^}/p;/^_sob_n() {/,/^}/p;/^land_pause() {/,/^}/p' tools/batch_lib.sh)"
eval "$(grep '^_land_epoch() {' tools/batch_lib.sh)"
echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" > "$T/err"
# streak: refusals in a row until land_pause gives up; returns the waits it allowed and their sum
streak() { local n=0 sum=0; while land_pause "$T/err"; do n=$(( n + 1 )); sum=$(( sum + LAND_PAUSE )); (( n < 100 )) || break; done; echo "$n $sum"; }
( unset LAND_REFUSED_SECONDS LAND_TOTAL_MAX LAND_DEADLINE; LAND_REFUSED=0 LAND_WAITED=0; read -r n s <<< "$(streak)"; (( s <= 600 && n >= 3 )) ) &&
  ok "unset: gives up after about 600 s in a row, as before" || bad "default streak"
# the reviewers' case: reads of main between streaks set LAND_WAITED back to 0; the total must still stop it
streak_total() {  # $1 streaks of 3 refusals each, a read of main after each; prints waits allowed in all and their sum
  local k i n=0 sum=0 gave=0
  for (( k = 0; k < $1 && ! gave; k++ )); do
    LAND_REFUSED=0 LAND_WAITED=0
    for (( i = 0; i < 3; i++ )); do
      if land_pause "$T/err"; then n=$(( n + 1 )); sum=$(( sum + LAND_PAUSE )); else gave=1; break; fi
    done
  done
  echo "$n $sum $gave"
}
( LAND_REFUSED_SECONDS=1800 LAND_TOTAL_MAX=1800 LAND_WAITED_ALL=0; unset LAND_DEADLINE; read -r n s g <<< "$(streak_total 20)"; (( g == 1 && s <= 1800 )) ) &&
  ok "1800 in all: reads of main between streaks don't start it over" || bad "total cap"
( LAND_REFUSED_SECONDS=1800 LAND_WAITED_ALL=0; unset LAND_TOTAL_MAX LAND_DEADLINE; read -r n s g <<< "$(streak_total 20)"; (( g == 0 && s > 1800 )) ) &&
  ok "(without the total, 20 streaks sleep past 1800 s: the reviewers' P1 reproduced)" || bad "repro"
( LAND_REFUSED_SECONDS=1800 LAND_TOTAL_MAX=1800 LAND_WAITED_ALL=0 LAND_DEADLINE=$(( $(date +%s) + 100 )); LAND_REFUSED=0 LAND_WAITED=0
  read -r n s <<< "$(streak)"; (( n == 1 && s <= 95 )) ) && ok "no wait that would end past LAND_DEADLINE: it gives up instead" || bad "deadline"
( LAND_DEADLINE=junk LAND_REFUSED=0 LAND_WAITED=0 LAND_TOTAL_MAX=0; unset LAND_REFUSED_SECONDS; read -r n s <<< "$(streak)"; (( n >= 3 && s <= 600 )) ) &&
  ok "garbage deadline: none (as before)" || bad "junk deadline"
( echo "fatal: couldn't find remote ref" > "$T/other"; LAND_TOTAL_MAX=10 LAND_WAITED_ALL=99; land_pause "$T/other" && [[ $LAND_PAUSE == 5 ]] ) &&
  ok "not a refusal: 5 s, never given up" || bad "non-refusal"
# wiring
grep -q 'local by=0; (( ${end:-0} > 0 )) && by=$(( end + 10#$after - 3000 ))' tools/batch_pr.sh &&
  grep -q 'BATCH_LAND_DEADLINE=$by bash "$0" --land-group "${group\[@\]}"' tools/batch_pr.sh && ok "the loop passes its deadline to each landing" || bad "loop wiring"
grep -q 'LAND_REFUSED_SECONDS=$(_sob_n "$BATCH_LAND_REFUSED_SECONDS" 600 0 3600); LAND_TOTAL_MAX=$LAND_REFUSED_SECONDS' tools/batch_pr.sh &&
  grep -q 'export LAND_DEADLINE; LAND_DEADLINE=$(_land_epoch "${BATCH_LAND_DEADLINE:-}")' tools/batch_pr.sh &&
  awk '/LAND_WAITED_ALL=0$/{w=NR} /^    members=\(\); merged=0; attempts=0;/{m=NR} END{exit !(w && m && w < m)}' tools/batch_pr.sh &&
  ok "--land-group: 1800 in a row and in all, deadline exported to its members' runs" || bad "land-group wiring"
grep -q "BATCH_LAND_REFUSED_SECONDS: \${{ vars.BATCH_LAND_REFUSED_SECONDS || '1800' }}" .github/workflows/batch-pr.yml &&
  ! grep -q '^ *LAND_REFUSED_SECONDS:' .github/workflows/batch-pr.yml && ok "batch-pr.yml: 1800 for the loop's landings only" || bad "yml"
(( fail == 0 )) && echo "batch land refused: all checks passed"
exit $fail
