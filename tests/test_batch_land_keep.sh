#!/usr/bin/env bash
# 28 Dec: BATCH_LAND_KEEP: a [batch] group whose landing could not read main (every fetch refused, nothing pushed) is
# kept, checked, for its next try instead of being left open and checked again from scratch (tools/batch_pr.sh
# land_group / --land-group exit 11, tools/batch_lib.sh land_keep_ok, in_group).
set -u
cd "$(dirname "$0")/.."
fail=0; ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
eval "$(sed -n '/^land_keep_ok() {/,/^}/p;/^in_group() {/,/^}/p' tools/batch_lib.sh)"
now=$(date +%s)
( unset BATCH_LAND_KEEP; ! land_keep_ok 0 0 ) && ok "unset: off" || bad "unset not off"
( BATCH_LAND_KEEP=0; ! land_keep_ok 0 0 ) && ok "0: off" || bad "0 not off"
( BATCH_LAND_KEEP=junk; ! land_keep_ok 0 0 ) && ok "junk: off" || bad "junk not off"
( BATCH_LAND_KEEP=3; land_keep_ok 0 0 && land_keep_ok 2 "$now" && ! land_keep_ok 3 "$now" ) && ok "3: three kept tries, not a fourth" || bad "try count"
( BATCH_LAND_KEEP=3 BATCH_LAND_KEEP_MINUTES=120; ! land_keep_ok 1 $(( now - 7201 )) && land_keep_ok 1 $(( now - 7000 )) ) &&
  ok "no kept try 120 minutes after the first refusal" || bad "age cap"
( BATCH_LAND_KEEP=08; land_keep_ok 7 0 ) && ok "leading zero read as decimal" || bad "leading zero"
in_group 5 3 5 9 && ! in_group 5 3 50 9 && ! in_group 5 && ok "in_group: whole numbers only" || bad "in_group"
# --- the loop's land_group: exit 11 with keep allowed keeps the group; any other end, or the last call, clears it
eval "$(sed -n '/^    land_group() {/,/^    }/p' tools/batch_pr.sh | sed 's/^    //')"
cat > "$T/fake" <<'SH'
echo "$BATCH_LAND_KEEP_OK $*" >> "$CALLS"
exit "$RC"
SH
run() {  # $1 rc of --land-group, $2 BATCH_LAND_KEEP, $3 tries so far, $4 'last' or '', $5 the loop's end (default: in 1 h)
  ( set -- "$@"; export CALLS=$T/calls RC=$1 BATCH_LAND_KEEP=$2; : > "$CALLS"; end=${5:-$(( $(date +%s) + 3600 ))}
    group=(4 7); group_since=1; keep_tries=$3; keep_first=0
    bash() { command bash "$T/fake" "${@:2}"; }
    land_group $4 2>/dev/null
    echo "${#group[@]} $keep_tries $(<"$CALLS")" )
}
[[ $(run 11 3 0 "") == "2 1 1 --land-group 4 7" ]] && ok "refused main, keep on: group kept, try counted" || bad "kept: $(run 11 3 0 "")"
[[ $(run 11 0 0 "") == "0 0 0 --land-group 4 7" ]] && ok "keep off: told so, group cleared as before" || bad "off: $(run 11 0 0 "")"
[[ $(run 11 3 3 "") == "0 0 0 --land-group 4 7" ]] && ok "tries used up: not allowed, cleared" || bad "used up: $(run 11 3 3 "")"
[[ $(run 0 3 0 "") == "0 0 1 --land-group 4 7" ]] && ok "landed (or any other end): cleared" || bad "landed: $(run 0 3 0 "")"
[[ $(run 11 3 0 last) == "0 0 0 --land-group 4 7" ]] && ok "the job's last landing: never kept" || bad "last: $(run 11 3 0 last)"
[[ $(run 11 3 0 "" $(( $(date +%s) - 1 ))) == "0 0 0 --land-group 4 7" ]] && ok "after the loop's end: never kept (reviewer P1)" || bad "past end: $(run 11 3 0 "" $(( $(date +%s) - 1 )))"
# --- wiring
grep -A1 '^      LAND_REFUSED=0 LAND_WAITED=0$' tools/batch_pr.sh | grep -q '^      main_read=1$' && ok "main_read set by every read of main in the landing" || bad "main_read wiring"
grep -q 'if (( ! main_read && ! merged && ! lost && ! lanes )) && \[\[ ${BATCH_LAND_KEEP_OK:-0} == 1 \]\]; then' tools/batch_pr.sh &&
  ok "--land-group keeps only when main was never read (so nothing planned or pushed), and the loop allows it" || bad "keep condition wiring"
awk '/main could not be read \(refused\); kept for the next try/{k=NR} /group of \$\{#@\}: \$\{#members\[@\]\} landed in one push/{l=NR} END{exit !(k && l && k < l)}' tools/batch_pr.sh &&
  ok "kept before any member is reported (no PUSH_FAILED, no resume)" || bad "keep placement"
grep -q 'in_group "$n" "${group\[@\]}" && continue' tools/batch_pr.sh && ok "a kept member is never checked again meanwhile" || bad "skip wiring"
# a kept group, even full, waits BATCH_GROUP_WAIT from its last try (their review): the loop's trigger, as written
trig=$(grep -A1 'full or not, it waits BATCH_GROUP_WAIT from its last try' tools/batch_pr.sh | tail -1 | sed -E 's/^ *if (.*); then$/\1/')
fires() { ( group=($(seq 1 "$1")); keep_tries=$2; group_since=$3; BATCH_GROUP_MAX=8; BATCH_GROUP_WAIT=300; eval "$trig" ) && echo yes || echo no; }
now=$(date +%s)
[[ $(fires 8 0 $now) == yes && $(fires 8 1 $now) == no && $(fires 9 2 $now) == no && $(fires 8 1 $(( now - 301 ))) == yes && $(fires 3 0 $now) == no && $(fires 3 1 $(( now - 301 ))) == yes ]] &&
  ok "full group lands at once; a kept group, full or not, only BATCH_GROUP_WAIT after its last try" || bad "trigger: $(fires 8 0 $now) $(fires 8 1 $now) $(fires 9 2 $now) $(fires 8 1 $(( now - 301 ))) $(fires 3 0 $now) $(fires 3 1 $(( now - 301 )))"
grep -q '^    land_group last$' tools/batch_pr.sh && ok "the job's end lands as before" || bad "last wiring"
grep -q "BATCH_LAND_KEEP: \${{ vars.BATCH_LAND_KEEP || '0' }}" .github/workflows/batch-pr.yml && ok "batch-pr.yml: off by default" || bad "yml wiring"
(( fail == 0 )) && echo "batch land keep: all checks passed"
exit $fail
