#!/usr/bin/env bash
# Final save early (tools/merger_loop.sh, switch .github/merger-final-save-early): off, the job ends exactly as before;
# on, the dispatcher leaves its loop once admissions have stopped and nothing runs, no tally pass starts that could run
# at END, and before the final save the pollers' background writers end (or are stopped) and the last ledger lines go,
# so the final save is the last write. With the loop's own code: its functions, its early-exit block and everything after
# the main loop, run with stubs that log their calls.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
loop="$repo/tools/merger_loop.sh"
T=$(mktemp -d); trap 'kill $(jobs -p) 2>/dev/null || :; rm -rf "$T"' EXIT
fail() { echo "FAIL: $*" >&2; exit 1; }
fns=$(for f in final_save_early_on final_save_idle final_save_tally_late poll_on final_save_snapshot final_save_live final_save_quiet restart_procs restart_kill restart_log proc_start_token; do
  awk "/^$f\\(\\) \\{/,/^\\}/" "$loop"; done)
for f in final_save_early_on final_save_idle final_save_tally_late final_save_quiet restart_kill; do
  grep -q "^$f() {" <<< "$fns" || fail "$f not found"
done
block=$(awk '/^  # Final save early \(switch \.github\/merger-final-save-early, above\)/ { on = 1 } on { print } on && /^  fi$/ { exit }' "$loop")
grep -q 'break' <<< "$block" || fail "early-exit block not found"
last_done=$(grep -n '^done$' "$loop" | tail -n 1 | cut -d: -f1)
tail_lines=$(tail -n +"$(( last_done + 1 ))" "$loop")
grep -q 'time is up' <<< "$tail_lines" || fail "shutdown not found"
grep -q '! final_save_tally_late "\$NOW"; then' "$loop" || fail "the tally pass is not gated"
# the gate sits on the tally pass's own condition
grep -B1 '! final_save_tally_late "\$NOW"; then' "$loop" | grep -q 'proposal_vote.py' || fail "gate not on the tally pass"

ROOT=$T/root; mkdir -p "$ROOT/base/.github" "$ROOT/base/tools"; cd "$ROOT"
eval "$fns"
declare -A FSE_TREE=(); FSE_LIVE=()
NOW=$(date -u +%s); END=$(( NOW + 100 )); declare -A SPID=() SYNC_PIDS=(); WRITER_PID=""; WRITER_CREDIT_PID=""
backlog_pass_pid() { [[ -e $ROOT/backlog-running ]] && echo 1; }
on() { echo "use $(( $(date -u +%s) + 3600 ))" > "$ROOT/base/.github/merger-final-save-early"; }
off() { rm -f "$ROOT/base/.github/merger-final-save-early"; }

# 1. the switch
off; ! final_save_early_on || fail "on without a file"
for line in "use" "use 123" "use $(( NOW + 60 )) x" "use $(( NOW - 1 ))" "on $(( NOW + 60 ))"; do
  echo "$line" > "$ROOT/base/.github/merger-final-save-early"; ! final_save_early_on || fail "on with '$line'"
done
printf 'use %s' "$(( NOW + 60 ))" > "$ROOT/base/.github/merger-final-save-early"; final_save_early_on || fail "off without a newline"
on; final_save_early_on || fail "off with a good line"
echo "ok 1 switch: absent, malformed, expired: off"

# 2. the tally pass: none that could run at the loop's end (up to 180 s before END; its bound 1560 s, and 60)
on; END=$(( NOW + 1799 )); final_save_tally_late "$NOW" || fail "tally allowed 1799 s before END"
END=$(( NOW + 1801 )); ! final_save_tally_late "$NOW" || fail "tally skipped 1801 s before END"
off; END=$(( NOW + 10 )); ! final_save_tally_late "$NOW" || fail "tally skipped with the switch off"
# the pollers' loops: until END; past it while on (so none ends by itself before the shutdown lists its children)
[[ $(grep -c '^  while poll_on; do' "$loop") == 3 ]] || fail "not every poller loop uses poll_on"
off; END=$(( NOW - 5 )); ! poll_on || fail "pollers past END while off"
END=$(( NOW + 5 )); poll_on || fail "pollers stopped before END"
on; END=$(( NOW - 5 )); poll_on || fail "pollers stopped at END while on"
echo "ok 2 tally: not started within 1800 s of END while on; pollers kept past END while on; as before while off"

# 3. idle: a live slot, slot copy, writer, credit writer or backlog pass keeps the loop going
END=$(( NOW + 100 )); on; final_save_idle || fail "nothing runs, not idle"
sleep 30 & live=$!; ( exit 0 ) & dead=$!; wait "$dead" || :
SPID[3]=$dead; final_save_idle || fail "a finished slot counted"
SPID[4]=$live; ! final_save_idle || fail "a running slot not counted"; SPID=()
SYNC_PIDS[2]=$live; ! final_save_idle || fail "a slot copy not counted"; SYNC_PIDS=()
WRITER_PID=$live; ! final_save_idle || fail "the durable writer not counted"; WRITER_PID=""
WRITER_CREDIT_PID=$live; ! final_save_idle || fail "the credit writer not counted"; WRITER_CREDIT_PID=""
touch "$ROOT/backlog-running"; ! final_save_idle || fail "a backlog pass not counted"; rm -f "$ROOT/backlog-running"
echo "ok 3 idle only with no slot, slot copy, writer or backlog pass"

# 4. the early exit (the loop's own block)
exits() { local out; out=$(for _ in 1; do eval "$block"; echo stayed; done 2>&1); [[ $out != *stayed* ]]; }
: > "$ROOT/merger_out.txt"
on; END=$(( $(date -u +%s) + 100 )); exits || fail "idle after admissions stopped: no early exit"
grep -q "final save early: no review" "$ROOT/merger_out.txt" || fail "no log line"
END=$(( $(date -u +%s) + 400 )); ! exits || fail "left the loop while reviews may still be admitted"
END=$(( $(date -u +%s) + 100 )); SPID[1]=$live; ! exits || fail "left the loop with a review running"; SPID=()
off; ! exits || fail "left the loop with the switch off"
echo "ok 4 early exit: only after admissions stop, with nothing running, while on"

# 5. quiet: background writers left by the pollers end before the final save; one that runs on is stopped
mkdir -p "$ROOT/base/tools"
printf 'import sys, time, pathlib\ntime.sleep(float(sys.argv[1]))\npathlib.Path(sys.argv[2]).write_text("done")\n' > "$ROOT/base/tools/credit_retries.py"
cp "$ROOT/base/tools/credit_retries.py" "$ROOT/base/tools/review_vote.py"
( python3 "$ROOT/base/tools/credit_retries.py" 2 "$T/credit.done" & ) ; t0=$SECONDS
sleep 0.3; final_save_quiet
[[ -e $T/credit.done ]] && (( SECONDS - t0 < 10 )) || fail "did not wait for the credit retry"
( python3 "$ROOT/base/tools/review_vote.py" 60 "$T/tally.done" & ); sleep 0.3; t0=$SECONDS
MERGER_FINAL_QUIET_WAIT=1 final_save_quiet
(( SECONDS - t0 < 15 )) || fail "waited past its bound"
! pgrep -f -- "$ROOT/base/tools/review_vote.py" > /dev/null || fail "the tally still runs after the quiet"
[[ ! -e $T/tally.done ]] || fail "tally finished?"
grep -q "stopped before the final save" "$ROOT/merger_out.txt" || fail "no stop line"
t0=$SECONDS; final_save_quiet; (( SECONDS - t0 < 3 )) || fail "waited with nothing running"
# a poller with an unnamed writer (a wrapper shell, as the tally's or the retry tick's) and a long sleep
( sh -c 'sleep 2; echo done > "$1"' sh "$T/wrapper.done" & sleep 900 & wait ) & poller=$!
sleep 0.3; t0=$SECONDS
psleep=$(ps -e -o pid=,ppid=,comm= | awk -v p="$poller" '$2 == p && $3 ~ /sleep$/ {print $1}')
[[ -n $psleep ]] || fail "test setup: no poller sleep"
final_save_snapshot "$poller"; wait "$poller" 2>/dev/null || :
! kill -0 "$poller" 2>/dev/null || fail "the poller was not ended"
final_save_quiet
[[ -e $T/wrapper.done ]] || fail "did not wait for the poller's wrapper"
(( SECONDS - t0 < 10 )) || fail "waited for the poller's sleep"
! kill -0 "$psleep" 2>/dev/null || fail "the poller's sleep was left"
FSE_TREE=()
# a tally wrapper whose poller has already gone (found by its lock file's name, as flock -n "$ROOT/proposals.lock" shows it)
( exec -a "flock -n $ROOT/proposals.lock sh" sh -c 'sleep 2; echo done > "$1"' sh "$T/orphan.done" & ); sleep 0.3; t0=$SECONDS
final_save_quiet; [[ -e $T/orphan.done ]] || fail "did not wait for an orphaned tally wrapper"
echo "ok 5 quiet: waits for the pollers' writers (named or under a poller), stops one past its bound, ends sleeps"

# 6. the shutdown (everything after the main loop): order and last write
run() {  # $1 name, $2 switch on|off
  local R="$T/$1"; mkdir -p "$R/base/tools" "$R/base/.github"
  printf 'echo "ledger $1" >> "%s/calls.log"\n' "$R" > "$R/base/tools/ledger_post.sh"
  [[ $2 == on ]] && echo "use $(( $(date -u +%s) + 3600 ))" > "$R/base/.github/merger-final-save-early"
  : > "$R/calls.log"; : > "$R/merger_out.txt"
  {
    echo 'set -uo pipefail'
    echo "$fns"
    cat <<STUBS
ROOT="$R"; cd "\$ROOT"
END=\$(( \$(date -u +%s) + 100 )); QL=(done-row kept-row); QI=1; LATE_RESTART=0
c() { echo "\$*" >> "\$ROOT/calls.log"; }
stop_pollers() { c stop_pollers; }
backlog_pass_request_stop() { c backlog_pass_request_stop; }
request_durable_writer_stop() { c request_durable_writer_stop; }
wait_durable_writer() { c wait_durable_writer; }
final_drain() { c final_drain; }
backlog_pass_stop() { c "backlog_pass_stop \$1"; }
state_save() { c "state_save \$(awk 'NF' queue.tsv | tr '\n' ' ')"; }
merger_hz1_summary() { c hz1_summary; }
# the pollers: slow_poll with a tally wrapper that ends 2 s later; the ledger loop
( sh -c 'sleep 2; echo tally-end >> "\$1"' sh "\$ROOT/calls.log" & sleep 300 & wait ) & SPPID=\$!
( sleep 300 ) & FPID=\$!; ( sleep 300 ) & PNPID=\$!
sleep 300 & LLOOP=\$!
STUBS
    echo "$tail_lines"
    echo 'kill -0 "$LLOOP" 2>/dev/null && c "ledger loop alive" || c "ledger loop stopped"'
    echo 'for p in "$FPID" "$SPPID" "$PNPID" "$LLOOP"; do pkill -P "$p" 2>/dev/null; kill "$p" 2>/dev/null; done; :'
  } > "$R/harness.sh"
  timeout 60 bash "$R/harness.sh" > "$R/out" 2>&1 || fail "$1 harness: $(tail -3 "$R/out")"
  sleep 2.5   # (the tally, when it was not waited for)
}
run off off
expected_off="stop_pollers
backlog_pass_request_stop
request_durable_writer_stop
wait_durable_writer
final_drain
backlog_pass_stop final drain
state_save kept-row
ledger once"
got=$(grep -v -e '^tally-end$' -e '^ledger loop' "$T/off/calls.log" | sed '/^hz1_summary$/d' | sed 's/ *$//')
[[ $got == "$expected_off" ]] || { diff <(echo "$expected_off") <(echo "$got") | cat -A >&2; fail "switch off: order changed"; }
! sed -n '1,/^state_save/p' "$T/off/calls.log" | grep -q '^tally-end$' || fail "off: the save waited for the tally"
echo "ok 6 switch off: the shutdown is as before (no wait for the tally, the ledger after the save)"

run on on
expected_on="stop_pollers
backlog_pass_request_stop
request_durable_writer_stop
wait_durable_writer
final_drain
backlog_pass_stop final drain
tally-end
ledger once
state_save kept-row"
got=$(grep -v '^ledger loop' "$T/on/calls.log" | sed '/^hz1_summary$/d' | sed 's/ *$//')
[[ $got == "$expected_on" ]] || fail "switch on: order: $got"
grep -q '^ledger loop stopped$' "$T/on/calls.log" || fail "ledger loop still running at the end"
[[ $(grep -v -e '^hz1_summary$' -e '^ledger loop' "$T/on/calls.log" | tail -1 | sed 's/ *$//') == "state_save kept-row" ]] || fail "a write after the final save"
echo "ok 7 switch on: the tally pass ends and the last ledger lines go before the final save, nothing after it"
echo "all passed"
