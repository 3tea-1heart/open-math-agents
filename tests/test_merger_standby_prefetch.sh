#!/usr/bin/env bash
# Standby prefetch (tools/merger_standby_prefetch.sh, switch .github/merger-standby-prefetch): off, nothing is read or
# touched and the standby sleeps 60 s as before; on, main and merger-state are read on standby into standby-prefetch/
# (base/ untouched), read again at the takeover, the first refresh takes main from there, and state_load still reads
# the live merger-state from GitHub (a checkpoint saved after the prefetch is the one restored); a failed read at the
# takeover, or a read still running then, leaves the takeover's own reads as before.
set -euo pipefail
REPO_DIR=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export GIT_CONFIG_GLOBAL="$T/gitconfig"
git config --file "$GIT_CONFIG_GLOBAL" init.defaultBranch main
git init -q --bare -b main "$T/origin.git"
git init -q "$T/seed"; echo a > "$T/seed/a"; git -C "$T/seed" add a; git -C "$T/seed" commit -qm one
advance() { echo "$1" > "$T/seed/a"; git -C "$T/seed" commit -qam "$1"; git -C "$T/seed" push -q "$T/origin.git" HEAD:main 2>/dev/null; git -C "$T/seed" rev-parse HEAD; }
save_state() {  # $1 queue line: a checkpoint as state_save makes it (one root commit, force-pushed)
  local d=$T/st f tree c; rm -rf "$d"; mkdir -p "$d"
  printf '%s\n' "$1" > "$d/queue.tsv"; : > "$d/done.list"; date -u +%s > "$d/saved"
  tree=$(for f in queue.tsv done.list saved; do printf '100644 blob %s\t%s\n' "$(git -C "$T/seed" hash-object -w "$d/$f")" "$f"; done | git -C "$T/seed" mktree)
  c=$(git -C "$T/seed" commit-tree "$tree" -m "merger state")
  git -C "$T/seed" push -q --force "$T/origin.git" "$c:refs/heads/merger-state" 2>/dev/null; echo "$c"
}
one=$(advance first); s1=$(save_state "q1")
ROOT=$T/root; mkdir -p "$ROOT/done" "$ROOT/remerge"; git clone -q --depth 1 -b main "file://$T/origin.git" "$ROOT/base" 2>/dev/null
mkdir -p "$ROOT/base/tools" "$ROOT/base/.github"; date -u +%s > "$ROOT/base_gc_at"
git -C "$ROOT/base" config core.excludesFile "$T/exclude"; printf 'tools/\n.github/\n' > "$T/exclude"
cp "$REPO_DIR/tools/merger_standby_prefetch.sh" "$ROOT/base/tools/"
printf 'import subprocess\nprint(subprocess.check_output(["git","--git-dir","%s","rev-parse","main"],text=True).strip()+"\\trefs/heads/main")\n' "$T/origin.git" > "$ROOT/base/tools/verify_writer_head.py"
# origin answers after $T/delay seconds, or fails ($T/broken); every read of it is counted
mkdir "$T/bin"; real=$(command -v git)
cat > "$T/bin/git" <<S
#!/usr/bin/env bash
if [[ " \$* " == *" fetch "* && ( " \$* " == *"$T/origin.git"* || " \$* " == *" origin "* ) ]]; then
  echo x >> "$T/reads"; sleep "\$(cat "$T/delay")"; [[ ! -e "$T/broken" ]] || { echo "fatal: The requested URL returned error: 429" >&2; exit 128; }
fi
exec $real "\$@"
S
chmod +x "$T/bin/git"; export PATH="$T/bin:$PATH"; echo 0 > "$T/delay"; : > "$T/reads"
reads() { wc -l < "$T/reads"; }
# the loop's own functions and its takeover glue, as they stand in merger_loop.sh
for f in refresh main_prefetch_drop state_load iso; do awk "/^$f\\(\\) \\{/,/^\\}/" "$REPO_DIR/tools/merger_loop.sh"; done > "$T/fns.sh"
# (from the line that hands the prefetched main to the first refresh, that refresh, and what follows it to its closing fi)
awk '/^if \[\[ -n \$\{STANDBY_MAIN_DIR:-\} \]\]; then MAIN_PREFETCHED=/ { on = 1 } on { print } on && /^fi$/ { exit }' "$REPO_DIR/tools/merger_loop.sh" > "$T/glue.sh"
[[ $(grep -c '^refresh   # LAST_REFRESH' "$T/glue.sh") == 1 && $(tail -n 1 "$T/glue.sh") == fi && $(wc -l < "$T/glue.sh") -le 8 ]] ||
  fail "takeover glue not found in merger_loop.sh"
# the lines from tracked_credit_intent down to the first refresh, which the other tests cut out and run, are whole statements
awk '/^tracked_credit_intent\(\) \{/ { on = 1 } /^refresh   #/ { exit } on { print }' "$REPO_DIR/tools/merger_loop.sh" > "$T/worker.sh"
[[ -s $T/worker.sh ]] && bash -n "$T/worker.sh" || fail "the first refresh stands inside an unfinished block"
cat >> "$T/fns.sh" <<'S'
review_tools_rev() { return 1; }
use_reviewed_checkout_revision() { :; }
load_held_batch_rows() { :; }
load_manual_pr_holds() { :; }
api_refs_on() { return 0; }
S
cd "$ROOT"
source "$T/fns.sh"
source "$ROOT/base/tools/merger_standby_prefetch.sh"
MAIN_PREFETCHED="" MAIN_PREFETCHED_AT=0 END=$(( $(date -u +%s) + 3600 )) ORDER_ROWS=$ROOT/review-rows CREDIT_RETRY_FILE=$ROOT/credit_retry.txt
: > "$ROOT/queue.tsv"; : > "$ROOT/rejected.txt"; : > "$CREDIT_RETRY_FILE"
NOW=$(date -u +%s)
tick_wait() { standby_prefetch_tick "$ROOT" "$1"; [[ -z $STANDBY_PF_PID ]] || wait "$STANDBY_PF_PID" || return 1; STANDBY_PF_PID=""; }

# off: no file, malformed, expired: nothing read, nothing written, 60 s naps
for line in "" "use" "use 12345" "use $(( NOW + 600 )) x" "use $(( NOW - 1 ))" "off $(( NOW + 600 ))"; do
  if [[ -n $line ]]; then echo "$line" > "$ROOT/base/.github/merger-standby-prefetch"; else rm -f "$ROOT/base/.github/merger-standby-prefetch"; fi
  STANDBY_PF_LAST=0; standby_prefetch_tick "$ROOT" "$NOW"
  [[ -z $STANDBY_PF_PID && ! -e $ROOT/standby-prefetch && $(reads) == 0 ]] || fail "read with '$line'"
  [[ $(standby_prefetch_nap "$ROOT" 100) == 60 ]] || fail "short nap with '$line'"
  standby_prefetch_takeover "$ROOT" > "$T/out"
  [[ ! -s $T/out && -z $STANDBY_MAIN_DIR && -z $STANDBY_STATE_REF ]] || fail "takeover did something with '$line'"
done
[[ -z $(git -C "$ROOT/base" for-each-ref refs/oma) && $(git -C "$ROOT/base" rev-parse HEAD) == "$one" ]] || fail "base touched while off"
echo "ok 1 switch absent, malformed or expired: nothing read or touched, 60 s naps"

echo "use $(( NOW + 3600 ))" > "$ROOT/base/.github/merger-standby-prefetch"
two=$(advance two); s2=$(save_state "q2"); before_base=$(ls -R "$ROOT/base/.git" | sha1sum)
STANDBY_PF_LAST=0; tick_wait "$NOW" || fail "standby read failed"
[[ $(git --git-dir="$ROOT/standby-prefetch" rev-parse refs/heads/main) == "$two" ]] || fail "main not read on standby"
[[ $(git --git-dir="$ROOT/standby-prefetch" rev-parse refs/heads/merger-state) == "$s2" ]] || fail "state not read on standby"
[[ $(ls -R "$ROOT/base/.git" | sha1sum) == "$before_base" ]] || fail "base/.git written on standby"
n=$(reads); standby_prefetch_tick "$ROOT" $(( NOW + 60 )); [[ -z $STANDBY_PF_PID && $(reads) == "$n" ]] || fail "read again before 300 s"
[[ $(standby_prefetch_nap "$ROOT" 299) == 15 && $(standby_prefetch_nap "$ROOT" -40) == 15 && $(standby_prefetch_nap "$ROOT" 300) == 60 &&
   $(standby_prefetch_nap "$ROOT" -300) == 60 ]] || fail "naps"
echo "ok 2 on standby: main and merger-state read into standby-prefetch/, base untouched, every 300 s, 15 s naps near the end"

# the old merger goes on: main moves and it saves a newer checkpoint before the takeover
three=$(advance three); s3=$(save_state "q3")
standby_prefetch_takeover "$ROOT" > "$T/out"; grep -q "read again at the takeover" "$T/out" || fail "takeover read: $(cat "$T/out")"
[[ $STANDBY_MAIN_DIR == "$ROOT/standby-prefetch" && $STANDBY_STATE_REF == 1 ]] || fail "takeover result"
[[ $(git -C "$ROOT/base" rev-parse refs/oma/standby-state) == "$s3" ]] || fail "newer checkpoint not read at the takeover"
# and saves one more after the takeover's read (a late save): state_load must restore that one
s4=$(save_state "q4")
source "$T/glue.sh" > "$T/out" 2>&1
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$three" && $(cat "$ROOT/base/a") == three ]] || fail "base not at the takeover's main"
[[ -z $MAIN_PREFETCHED && -z $STANDBY_MAIN_DIR && ! -e $ROOT/standby-prefetch ]] || fail "prefetch not dropped after the refresh"
n=$(reads); state_load > "$T/out" || fail "state_load: $(cat "$T/out")"
(( $(reads) == n + 1 )) || fail "state_load did not read merger-state from GitHub"
[[ $(cat "$ROOT/queue.tsv") == q4 ]] || fail "restored '$(cat "$ROOT/queue.tsv")', not the latest checkpoint"
git -C "$ROOT/base" fsck --connectivity-only > /dev/null 2>&1 || fail "base borrows objects that are gone"
echo "ok 3 takeover: main and state read again, main taken from there, the checkpoint saved after it is the one restored"

# a failed read at the takeover: everything dropped, the takeover's own reads as before
: > "$ROOT/queue.tsv"; git -C "$ROOT/base" update-ref -d refs/oma/standby-state
STANDBY_PF_LAST=0; tick_wait "$NOW" || fail "second standby read"
five=$(advance five); : > "$T/broken"
standby_prefetch_takeover "$ROOT" > "$T/out"; grep -q "takeover's read failed; main and the saved state are read from GitHub as before" "$T/out" || fail "failure line: $(cat "$T/out")"
[[ -z $STANDBY_MAIN_DIR && -z $STANDBY_STATE_REF && ! -e $ROOT/standby-prefetch && -z $(git -C "$ROOT/base" for-each-ref refs/oma/standby-state) ]] || fail "failure left something"
rm -f "$T/broken"
if [[ -n ${STANDBY_MAIN_DIR:-} ]]; then fail "glue would take a prefetch"; fi
source "$T/glue.sh" > "$T/out" 2>&1
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$five" ]] || fail "today's refresh did not read main"
echo "ok 4 a failed read at the takeover: nothing kept, main read from GitHub as before"

# read at the takeover, but refresh() cannot take it from there: read from GitHub at once (as in the loop: no set -e)
STANDBY_PF_LAST=0; tick_wait "$NOW" || fail "standby read before a bad copy"
bad=$(advance bad); standby_prefetch_takeover "$ROOT" > "$T/out"; [[ $STANDBY_MAIN_DIR == "$ROOT/standby-prefetch" ]] || fail "takeover before a bad copy"
rm -rf "$ROOT/standby-prefetch/objects" "$ROOT/standby-prefetch/refs"; n=$(reads)
set +e; source "$T/glue.sh" > "$T/out" 2>&1; set -e
grep -q "standby prefetch: main not taken (code 2), read from GitHub" "$T/out" || fail "no line for a main not taken: $(cat "$T/out")"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$bad" && $(reads) == $(( n + 1 )) ]] || fail "main not read from GitHub after a bad copy"
[[ -z $MAIN_PREFETCHED && -z $STANDBY_MAIN_DIR && ! -e $ROOT/standby-prefetch ]] || fail "a bad copy was kept"
git -C "$ROOT/base" update-ref -d refs/oma/standby-state; STANDBY_STATE_REF=""
echo "ok 4b a prefetched main that cannot be taken: dropped, main read from GitHub"

# a read still running at the takeover: stopped, no lock file left, read again
STANDBY_PF_LAST=0; tick_wait "$NOW" || fail "third standby read"
six=$(advance six); echo 30 > "$T/delay"; STANDBY_PF_LAST=0; standby_prefetch_tick "$ROOT" "$NOW"
n=$(reads); for _ in {1..100}; do (( $(reads) > n )) && break; sleep 0.1; done; (( $(reads) > n )) || fail "the slow read never started"
echo 0 > "$T/delay"; t0=$SECONDS
standby_prefetch_takeover "$ROOT" > "$T/out"; grep -q "read again at the takeover" "$T/out" || fail "after a stopped read: $(cat "$T/out")"
(( SECONDS - t0 < 15 )) || fail "the takeover waited for the running read"
[[ -z $STANDBY_PF_PID && $(git --git-dir="$ROOT/standby-prefetch" rev-parse refs/heads/main) == "$six" ]] || fail "not read again"
[[ -z $(find "$ROOT/standby-prefetch" -name '*.lock') ]] || fail "lock files left"
echo "ok 5 a read still running at the takeover: stopped and read again"

# a half-made repository (stopped during its init) is never used as it is; leaving from standby keeps nothing
rm -rf "$ROOT/standby-prefetch"; mkdir -p "$ROOT/standby-prefetch.new/objects"
STANDBY_PF_LAST=0; tick_wait "$NOW" || fail "read after a half-made init"
[[ -s $ROOT/standby-prefetch/objects/info/alternates && ! -e $ROOT/standby-prefetch.new ]] || fail "repository without its alternate"
echo 30 > "$T/delay"; STANDBY_PF_LAST=0; standby_prefetch_tick "$ROOT" "$NOW"; sleep 0.3; echo 0 > "$T/delay"
standby_prefetch_abandon "$ROOT"
[[ -z $STANDBY_PF_PID && ! -e $ROOT/standby-prefetch ]] || fail "leaving from standby kept the prefetch"
echo "ok 6 a half-made init is redone whole; leaving from standby stops the read and keeps nothing"
echo "all passed"
