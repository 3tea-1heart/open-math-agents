#!/usr/bin/env bash
# tools/site_batch.sh --sweep with .github/site-credit-sweep on main: the same state and due time for every file as with
# the switch off (each landing commit's own scan), over a main with merges, landings off its first-parent line, files
# rewritten, moved, removed and added again, equal dates and dates out of order; the switch off, absent, malformed,
# expired or not readable is one call, as before; call after call, no file's credit sent or recorded twice; a sweep cut
# in the middle leaves its files due and nothing claimed; a site that answers no credit stops it.
# Writes only in a new folder of its own ($fx); its stub commands are new files there, called by a PATH of one command.
# Run: bash tests/test_site_credit_sweep.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d "${TMPDIR:-/tmp}/site-credit-sweep.XXXXXX") && [[ -d $fx && $fx == /*/site-credit-sweep.?????? ]] || { echo "no folder to test in" >&2; exit 1; }
readonly fx here
SITE_PID=""
trap '[[ -z $SITE_PID ]] || kill "$SITE_PID" 2>/dev/null; rm -rf -- "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_GLOBAL=/dev/null
export REPO=o/r SITE_OIDC=test-oidc SITE_MAIN_RETRY_SECONDS=0
unset BATCH_MAIN_REF SITE_CREDIT_NEW_STATEMENT_HOURS SITE_DEADLINE OMA_CREDIT_BATCH PUBLISHER_CLI OMA_WRITER_PG_URL SITE_SPLIT HOLD_HOURS SITE_SWEEP_MAX_SECONDS

# --- the site: owed gives at most <limit> files due (its order: due time, then number); credit records them as
# lib/submitstore.ts does (held: until due; owed, withheld: two hours; ok, refused: never again)
cat > "$fx/site.py" <<'SITE_PY'
import calendar, http.server, json, os, sys, time
D = sys.argv[1]
def rd(n, d=""):
    try:
        return open(os.path.join(D, n)).read().strip()
    except OSError:
        return d
def log(n, o):
    with open(os.path.join(D, n), "a") as f:
        f.write(json.dumps(o) + "\n")
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def send(self, code, o):
        b = json.dumps(o).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        self.send(200, {"live": True})
    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        down = rd("down") == "1"
        no = json.loads(rd("refuse", "[]")); why = {"ok": False, "error": rd("error", "unknown_problem")}
        if self.path == "/api/verdict/batch":
            log("batches.log", [i["receipt"] for i in b["items"]])
            one = {"status": 503, "body": {"error": "desk_unavailable"}} if down else {"status": 200, "body": {"ok": True}}
            return self.send(200, {"ok": True, "results": [{"index": i, **({"status": 409, "body": why} if it["receipt"] in no and not down else one)}
                                                           for i, it in enumerate(b["items"])]})
        if self.path == "/api/verdict":
            log("sent.log", b["receipt"])
            if down:
                return self.send(503, {"error": "desk_unavailable"})
            if b["receipt"] in no:
                return self.send(409, why)
            return self.send(200, {"ok": True})
        a = b.get("action"); log("actions.log", a)
        rows = json.loads(rd("rows.json", "[]")); now = time.time()
        if a == "owed":
            due = sorted((r for r in rows if r["credit"] in ("owed", "held", "withheld") and r.get("due", 0) <= now),
                         key=lambda r: (r.get("due", 0), r["seq"]))
            return self.send(200, {"ok": True, "files": [{k: r[k] for k in ("seq", "path", "landedSha", "state")} for r in due[:b["limit"]]]})
        if a == "credit":
            log("credits.log", b["results"])
            by = {r["seq"]: r for r in rows}
            if rd("forget") != "1":
                for c in b["results"]:
                    r = by[c["seq"]]; r["credit"] = c["credit"]
                    r["due"] = calendar.timegm(time.strptime(c["due"], "%Y-%m-%dT%H:%M:%SZ")) if "due" in c else now + 7200
                with open(os.path.join(D, "rows.tmp"), "w") as f:
                    json.dump(rows, f)
                os.replace(os.path.join(D, "rows.tmp"), os.path.join(D, "rows.json"))
            return self.send(200, {"ok": True})
        self.send(400, {"error": "unexpected"})
s = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H)
with open(os.path.join(D, "port.tmp"), "w") as f:
    f.write(str(s.server_port))
os.replace(os.path.join(D, "port.tmp"), os.path.join(D, "port"))
s.serve_forever()
SITE_PY
S="$fx/site"; mkdir "$S"
python3 -I "$fx/site.py" "$S" & SITE_PID=$!
for _ in $(seq 1 100); do [[ -s $S/port ]] && break; sleep 0.1; done
[[ -s $S/port ]] || { echo "the test's site did not start" >&2; exit 1; }
OMA_SITE="http://127.0.0.1:$(< "$S/port")"; export OMA_SITE

mkdir -p "$fx/repo/tools"; cp "$here"/tools/{site_batch.sh,batch_lib.sh,credit_batch.py} "$fx/repo/tools/" || exit 1
O="$fx/origin.git"; W="$fx/seed"; NOW=$(date +%s)
g() { git -C "$W" "$@"; }
at() { GIT_COMMITTER_DATE="@$1 +0000" GIT_AUTHOR_DATE="@$1 +0000" git -C "$W" "${@:2}"; }   # <epoch> <git command>
put() { mkdir -p "$W/$(dirname "$1")"; printf '%s\n' "$2" > "$W/$1"; }
ci() { g add -A; at "$1" commit -q --allow-empty -m c; }                                   # <epoch>
new_main() { rm -rf -- "${fx:?}/origin.git" "${fx:?}/seed" "${fx:?}/ws"; git init -q --bare -b main "$O"; git --git-dir="$O" config uploadpack.allowFilter true; git init -q -b main "$W"; }
push() { g push -q "file://$O" main && { [[ -d $fx/ws ]] || git clone -q --filter=blob:none --no-checkout "file://$O" "$fx/ws" 2>/dev/null; }; }
switch() {   # <the switch's content, or "-": no file>, on main, dated now; the job's checkout has the same
  local f="$W/.github/site-credit-sweep" r="$fx/repo/.github/site-credit-sweep"
  mkdir -p "$fx/repo/.github"; rm -f -- "${fx:?}/repo/.github/site-credit-sweep"
  if [[ $1 == - ]]; then g rm -q -f --ignore-unmatch .github/site-credit-sweep; else put .github/site-credit-sweep "$1"; g add .github; cp "$f" "$r"; fi
  at "$NOW" commit -q --allow-empty -m switch; push
}
clear_site() { rm -f -- "${S:?}"/{actions,batches,sent,credits}.log "${S:?}"/{down,refuse,forget,error}; rm -rf -- "${fx:?}/bc"; }
sweep() { RC=0; WS="$fx/ws" BC="$fx/bc" bash "$fx/repo/tools/site_batch.sh" --sweep > "$fx/out" 2> "$fx/err" || RC=$?; return "$RC"; }
rows() { jq -Rsc 'split("\n") | map(select(length > 0) | split(" ")) | map({seq: (.[0] | tonumber), path: .[1], landedSha: .[2], state: "landed", credit: "owed"})' > "$S/rows.json"; }
states() { jq -r '.[] | "\(.seq) \(.credit) \(.due // "")"' "$S/credits.log" 2>/dev/null | sort -n; }
calls() { grep -c '"owed"' "$S/actions.log"; }
several() { grep -q 'credit sweep: [0-9]* calls' "$fx/err"; }
stub() { mkdir -p "$fx/stub-$1" && cat > "$fx/stub-$1/$1" && chmod +x "$fx/stub-$1/$1"; }   # <command>: a new file, from stdin
CURL=$(command -v curl); GIT=$(command -v git)

# --- 1. The same states and due times, whatever main looks like: a fixed set of the hard cases, then main at random
H=3600; HOLD=$(( 48 * H )); b=$(( NOW - 90 * H ))
new_main; list="$fx/list"; : > "$list"; seq=0
owe() { seq=$(( seq + 1 )); echo "$seq $1 ${2:-$(g rev-parse HEAD)}" >> "$list"; }   # <path> [<commit>]
put README x; ci $(( b - 400 * H ))
put statements/old.lean x; put statements/removed.lean x; put statements/moved.lean x; ci $(( b - 300 * H ))
put statements/edge.lean x; ci "$b"
put proofs/edge.lean x; ci $(( b + HOLD )); owe proofs/edge.lean                     # 1: 48 h to the second: in the window
put proofs/edge2.lean x; put statements/edge2.lean x; ci $(( b + HOLD )); owe proofs/edge2.lean; owe statements/edge2.lean   # 2, 3: one commit
put statements/same.lean x; ci $(( b + HOLD ))
put proofs/same.lean x; ci $(( b + HOLD )); owe proofs/same.lean                     # 4: two commits of the same second
put statements/old.lean rewritten; ci $(( b + HOLD + 60 ))
put proofs/old.lean x; ci $(( b + HOLD + 120 )); owe proofs/old.lean                 # 5: rewritten, not added
g mv statements/moved.lean statements/moved2.lean; ci $(( b + HOLD + 180 ))
put proofs/moved2.lean x; put proofs/moved.lean x; ci $(( b + HOLD + 240 )); owe proofs/moved2.lean; owe proofs/moved.lean   # 6, 7: moved: added under its new name
g rm -q statements/removed.lean; ci $(( b + HOLD + 300 )); put statements/removed.lean y; ci $(( b + HOLD + 360 ))
put proofs/removed.lean x; ci $(( b + HOLD + 420 )); owe proofs/removed.lean         # 8: removed, added again
put reductions/old.R1.lean x; ci $(( b + HOLD + 480 )); owe reductions/old.R1.lean
put proofs/old.R1.H1.lean x; put reductions/old.R1.H2.R3.lean x; ci $(( b + HOLD + 540 )); owe proofs/old.R1.H1.lean; owe reductions/old.R1.H2.R3.lean
# a merge: its files reach main at its own date, not the branch's; the branch's commits are off the first-parent line
g checkout -q -b side HEAD~3; put statements/side.lean x; ci $(( b + 10 * H )); put proofs/side.lean x; ci $(( b + 11 * H )); off=$(g rev-parse HEAD)
g checkout -q main; at $(( b + HOLD + 700 )) merge -q --no-ff -m merge side; owe proofs/side.lean; owe proofs/side.lean "$off"
put proofs/side.R1.H1.lean x; put reductions/side.R1.lean x; ci $(( b + HOLD + 760 )); owe proofs/side.R1.H1.lean
# dates out of order: a commit dated long before stops the scan there, though the ones behind it are younger
put statements/hidden.lean x; ci $(( b + HOLD + 800 )); put data/x x; ci $(( b - 200 * H )); put proofs/hidden.lean x; ci $(( b + HOLD + 860 )); owe proofs/hidden.lean
put statements/late.lean x; ci $(( b + HOLD + 5000 )); put proofs/late.lean x; ci $(( b + HOLD + 900 )); owe proofs/late.lean   # its statement dated after it
owe proofs/none.lean "$(g rev-list --max-parents=0 HEAD)"   # main's first commit
owe proofs/gone.lean 1111111111111111111111111111111111111111
RANDOM=${SEED:-7}; t=$(( NOW - 80 * H )); ids=()
for (( n = 0; n < 180; n++ )); do
  t=$(( t + (RANDOM % 4 ? RANDOM % 2400 : 0) )); d=$t; (( RANDOM % 25 )) || d=$(( t - 60 * H ))   # (a quarter of the same second; one in 25 dated 60 h before)
  id="r$(( RANDOM % 60 ))"; ids+=("$id"); q=${ids[RANDOM % ${#ids[@]}]}
  case $(( RANDOM % 10 )) in
    0|1) put "statements/$id.lean" "$RANDOM"; ci "$d" ;;
    2|3) p="reductions/$q.R$(( RANDOM % 3 + 1 )).lean"; put "$p" "$RANDOM"; ci "$d"; owe "$p" ;;
    4|5|6) put "proofs/$q.lean" "$RANDOM"; ci "$d"; owe "proofs/$q.lean" ;;
    7) p="proofs/$q.R$(( RANDOM % 3 + 1 )).H1.lean"; put "$p" "$RANDOM"; ci "$d"; owe "$p" ;;
    8) mapfile -t fs < <(g ls-files statements reductions); f=${fs[RANDOM % ${#fs[@]}]}
       if (( RANDOM % 2 )); then g rm -q "$f"; else g mv "$f" "statements/m$n.lean"; fi; ci "$d" ;;
    9) g checkout -q -B side "HEAD~$(( RANDOM % 5 + 1 ))"; put "statements/s$n.lean" "$RANDOM"; put "proofs/s$n.lean" "$RANDOM"; ci $(( d - RANDOM )); off=$(g rev-parse HEAD)
       g checkout -q main; at "$d" merge -q --no-ff -m merge side || fail "1: the fixture's merge"; owe "proofs/s$n.lean"; owe "proofs/s$n.lean" "$off" ;;
  esac
done
total=$(wc -l < "$list")
(( total > 100 && total < 200 )) || fail "1: $total files, wanted 100 to 199 (one call)"
line=$(g rev-list --first-parent main | sed '$d')
for h in 48 130 0; do   # (HOLD_HOURS: more or fewer files still held)
  switch off; rows < "$list"; clear_site; HOLD_HOURS=$h sweep || fail "1, off: $(tail -3 "$fx/err")"
  states > "$fx/off"; ! several || fail "1: several calls with the switch off"
  switch on; rows < "$list"; clear_site; HOLD_HOURS=$h sweep || fail "1, on: $(tail -3 "$fx/err")"
  states > "$fx/on"; several && ! grep -q 'once for all' "$fx/err" || fail "1: not one scan for all: $(tail -3 "$fx/err")"
  cmp -s "$fx/off" "$fx/on" || fail "1: not the same states, HOLD_HOURS=$h: $(diff "$fx/off" "$fx/on" | head -20)"
  [[ $(wc -l < "$fx/on") == "$total" ]] || fail "1: $(wc -l < "$fx/on") states for $total files"
  held=$(grep -c held "$fx/on"); echo "HOLD_HOURS=$h: $held of $total files held" >&2
  (( h < 48 || held > 10 )) || fail "1: HOLD_HOURS=$h: only $held files held: the due times are hardly tried"
  ! compgen -G "$fx/bc/sweep.*" > /dev/null || fail "1: the sweep's own files are left behind"
  for f in "$fx"/bc/added.*.at; do   # (a scan of its own: only for a landing off main's line, or main's first commit)
    [[ -e $f ]] || continue
    f=${f%.at}; ! grep -qx "${f##*added.}" <<< "$line" || fail "1: ${f##*added.} is on main's line and was scanned alone"
  done
done
want() { local s; s=$(awk -v s="$1" '$1 == s { print $2 }' "$fx/on"); [[ $s == "$2" ]] || fail "1: file $1 is '$s', not $2"; }
switch on; rows < "$list"; clear_site; HOLD_HOURS=100 sweep; states > "$fx/on"
want 1 held; want 2 held; want 3 ok; want 4 held; want 5 ok; want 6 held; want 7 ok; want 8 held
[[ $(awk '$1 == 1 { print $3 }' "$fx/on") == "$(date -u -d "@$(( b + 100 * H ))" +%Y-%m-%dT%H:%M:%SZ)" ]] || fail "1: the due time of file 1: $(head -1 "$fx/on")"

# --- 2. Call after call: 450 files due, three calls; each file's credit sent once and recorded once; also with credit_batch.py
new_main; put README x; put statements/a.lean x; ci $(( NOW - 500 * H )); put proofs/a.lean x; ci $(( NOW - 100 * H )); c=$(g rev-parse HEAD)
many() { local i; for (( i = 1; i <= $1; i++ )); do echo "$i proofs/a$i.lean $c"; done | rows; }
switch on
for batch in 0 1; do
  many 450; clear_site; OMA_CREDIT_BATCH=$batch sweep || fail "2 (batch $batch): $(tail -3 "$fx/err")"
  [[ $(calls) == 3 ]] || fail "2 (batch $batch): $(calls) calls: $(tail -3 "$fx/err")"
  states | awk '{ print $1, $2 }' | cmp -s - <(seq 1 450 | sed 's/$/ ok/') || fail "2 (batch $batch): $(states | head -3)"
  if (( batch )); then jq -r '.[]' "$S/batches.log"; else cat "$S/sent.log"; fi | sort -n | cmp -s - <(seq 1 450) || fail "2 (batch $batch): a credit sent twice, or not sent"
done
# the site gives the same files again (it lost their states): none is sent again, and the sweep ends
many 200; clear_site; echo 1 > "$S/forget"; sweep || fail "2, given again: $(tail -3 "$fx/err")"
[[ $(calls) == 2 && $(wc -l < "$S/sent.log") == 200 && $(states | wc -l) == 200 ]] || fail "2: given again: $(calls) calls, $(wc -l < "$S/sent.log") credits sent"
# a landing the sweep's main does not have: put back two hours by the first call (as before), left due by the next ones
{ for (( i = 1; i <= 200; i++ )); do echo "$i proofs/a$i.lean $c"; done; echo "201 proofs/new.lean 2222222222222222222222222222222222222222"; } | rows
clear_site; sweep || fail "2, landed since: $(tail -3 "$fx/err")"
[[ $(states | wc -l) == 200 && $(jq -c '.[] | select(.seq == 201) | [.credit, .due]' "$S/rows.json") == '["owed",null]' ]] || fail "2: landed since main was read: $(states | tail -1)"

# --- 3. The switch: anything but "on" (or "on <a later time>") is one call, as before (credit_batch.py: quicker)
for v in - off "" On "on 123" "on $(( NOW - 10 ))" "on $(( NOW + 900 )) x" $'on\noff' once "on $(( NOW + 900 ))0"; do
  switch "$v"; many 201; clear_site; OMA_CREDIT_BATCH=1 sweep || fail "3 ('$v'): $(tail -3 "$fx/err")"
  [[ $(calls) == 1 && $(states | wc -l) == 200 ]] && ! several || fail "3 ('$v'): $(calls) calls"
done
switch "on $(( $(date +%s) + 900 ))"; many 201; clear_site; OMA_CREDIT_BATCH=1 sweep; [[ $(calls) == 2 ]] || fail "3: on, with a later time: $(calls) calls"
# edited since the job started (its blob is not here, and the job's copy is another): off, and nothing fetched for it
switch on; echo off > "$fx/repo/.github/site-credit-sweep"; many 201; clear_site; OMA_CREDIT_BATCH=1 sweep; [[ $(calls) == 1 ]] || fail "3: read though it is not here"
switch off; echo on > "$fx/repo/.github/site-credit-sweep"; many 201; clear_site; OMA_CREDIT_BATCH=1 sweep; [[ $(calls) == 1 ]] || fail "3: on in the job's copy only"

# --- 4. Cut in the middle of the second call: nothing claimed, its files still due; the next sweep takes them all
switch on; many 450; clear_site
stub curl <<STUB_CURL
#!/usr/bin/env bash
if [[ " \$* " == *"/api/verdict "* && -s "$S/sent.log" ]] && (( \$(wc -l < "$S/sent.log") >= 260 )); then
  read -r pg < "$fx/pg"; [[ \$pg =~ ^[1-9][0-9]{2,}\$ ]] && kill -KILL -- "-\$pg"
fi
exec "$CURL" "\$@"
STUB_CURL
# (setsid: the sweep and all it started, in a process group of their own, cut together as a job's end does)
rc=0; WS="$fx/ws" BC="$fx/bc" PATH="$fx/stub-curl:$PATH" setsid --wait bash -c 'echo $$ > "$1/pg"; exec bash "$1/repo/tools/site_batch.sh" --sweep' _ "$fx" > /dev/null 2> "$fx/err" || rc=$?
(( rc == 137 || rc == 9 )) || fail "4: not cut (exit $rc)"
[[ $(states | wc -l) == 200 ]] || fail "4: $(states | wc -l) states recorded before the cut, wanted the first call's 200"
[[ $(jq '[.[] | select(.credit == "owed" and .due == null)] | length' "$S/rows.json") == 250 ]] || fail "4: files not left due"
[[ $(sort -u "$S/actions.log" | tr '\n' ' ') == '"credit" "owed" ' ]] || fail "4: asked of the site: $(sort -u "$S/actions.log")"
sweep || fail "4, next: $(tail -3 "$fx/err")"
[[ $(jq '[.[] | select(.credit != "ok")] | length' "$S/rows.json") == 0 ]] || fail "4: files left behind"
! compgen -G "$fx/bc/sweep.*" > /dev/null || fail "4: the cut sweep's files are left behind"

# --- 5. It stops: a site that answers no credit, no time left, past the deadline. Refused files count as before
many 450; clear_site; echo 1 > "$S/down"; sweep; [[ $(calls) == 1 && $(states | awk '$2 == "owed"' | wc -l) == 200 ]] || fail "5: the site is down: $(calls) calls"
many 201; clear_site; OMA_CREDIT_BATCH=1 SITE_SWEEP_MAX_SECONDS=0 sweep; [[ $(calls) == 1 ]] || fail "5: no time: $(calls) calls"
many 201; clear_site; OMA_CREDIT_BATCH=1 SITE_DEADLINE=$(( $(date +%s) - 5 )) sweep; [[ $(calls) == 1 ]] || fail "5: past the deadline: $(calls) calls"
many 201; clear_site; echo '[3, 201]' > "$S/refuse"; sweep; [[ $(states | awk '$2 == "refused" { print $1 }' | tr '\n' ' ') == "3 201 " ]] || fail "5: refused: $(states | grep -v ok)"

# --- 6. Main's additions cannot be read once for all: each landing commit's own scan, the same states
stub git <<STUB_GIT
#!/usr/bin/env bash
[[ " \$* " != *" diff-tree --stdin "* ]] || exit 128
exec "$GIT" "\$@"
STUB_GIT
many 3; clear_site; PATH="$fx/stub-git:$PATH" sweep || fail "6: $(tail -3 "$fx/err")"
grep -q 'could not be read once for all' "$fx/err" && [[ $(states | awk '$2 == "ok"' | wc -l) == 3 && -f $fx/bc/added.$c ]] || fail "6: $(tail -3 "$fx/err")"

# --- 7. SITE_CREDIT_NEW_STATEMENT_HOURS: the site does not know a problem whose statement is on main and newer than that:
# owed, asked again; anything else as before. One by one and with credit_batch.py, one call and several
h=3600; new_main; put README x; put statements/old.lean x; ci $(( NOW - 500 * h )); put statements/hold.lean x; ci $(( NOW - 50 * h ))
put statements/a-c2.lean x; ci $(( NOW - 47 * h )); put statements/b-c2.lean x; ci $(( NOW - 3 * h )); put statements/gone-c2.lean x; ci $(( NOW - 2 * h ))
put statements/old.lean rewritten; for p in old hold old.R1.H1 none; do put "proofs/$p.lean" x; done; put reductions/b-c2.R1.lean x; ci $(( NOW - h )); c=$(g rev-parse HEAD)
g rm -q statements/gone-c2.lean; ci "$NOW"
# 1 to 3: new statements and one taken away since; 4: rewritten, not new; 5: 50 h old; 6: no statement; 7: a step of an old
# one; 8: accepted; 9: a new statement's reduction (HOLD_HOURS=1: sent now)
new_rows() { printf '%s\n' "1 statements/a-c2.lean $c" "2 statements/b-c2.lean $c" "3 statements/gone-c2.lean $c" "4 proofs/old.lean $c" \
  "5 proofs/hold.lean $c" "6 proofs/none.lean $c" "7 proofs/old.R1.H1.lean $c" "8 statements/b-c2.lean $c" "9 reductions/b-c2.R1.lean $c" | rows; }
refused_as() {   # <case> <the variable> <the site's error> <the receipts wanted owed>
  new_rows; clear_site; echo '[1, 2, 3, 4, 5, 6, 7, 9]' > "$S/refuse"; echo "$3" > "$S/error"
  HOLD_HOURS=1 OMA_CREDIT_BATCH=$batch SITE_CREDIT_NEW_STATEMENT_HOURS=$2 sweep || fail "7, $1 (batch $batch): $(tail -3 "$fx/err")"
  got=$(states | awk '$2 == "owed" { printf "%s ", $1 }')
  [[ $got == "$4" && $(states | awk '$2 == "refused"' | wc -l) == $(( 8 - $(wc -w <<< "$4") )) && $(states | grep -c '^8 ok') == 1 ]] ||
    fail "7, $1 (batch $batch): owed '$got', wanted '$4': $(states | tr '\n' ',')"
}
for v in off on; do
  switch "$v"
  for batch in 0 1; do
    refused_as "off" 0 unknown_problem ""; ! compgen -G "$fx/bc/new-statements.*" > /dev/null && [[ ! -e $fx/bc/credit-paths ]] || fail "7: off, and something is read or kept"
    refused_as "not set" "" unknown_problem ""
    for bad in 048 1000 -5 48h on; do refused_as "'$bad' is off" "$bad" unknown_problem ""; done
    refused_as "48 h" 48 unknown_problem "1 2 9 "
    refused_as "72 h" 72 unknown_problem "1 2 5 9 "
    refused_as "2 h: too old" 2 unknown_problem ""
    refused_as "another refusal" 48 bad_request ""
  done
done
# asked again once the site knows them: credited, once
batch=1; refused_as "before the site's update" 48 unknown_problem "1 2 9 "
jq -c 'map(.due = 0)' "$S/rows.json" > "$fx/rows" && cp "$fx/rows" "$S/rows.json"; rm -f -- "${S:?}"/{refuse,credits.log,batches.log}
OMA_CREDIT_BATCH=1 HOLD_HOURS=1 SITE_CREDIT_NEW_STATEMENT_HOURS=48 sweep || fail "7, after: $(tail -3 "$fx/err")"
[[ $(states | awk '{ printf "%s %s ", $1, $2 }') == "1 ok 2 ok 9 ok " && $(jq -c . "$S/batches.log") == "[1,2,9]" ]] || fail "7: after the site's update: $(states | tr '\n' ',')"
# main cannot be read: owed, never refused for that (3 and 6 have no statement on main: refused)
stub git <<STUB_GIT2
#!/usr/bin/env bash
[[ " \$* " != *" --since="*" -- statements "* || " \$* " == *" reductions "* ]] || exit 128
exec "$GIT" "\$@"
STUB_GIT2
for batch in 0 1; do PATH="$fx/stub-git:$PATH" refused_as "history not readable" 48 unknown_problem "1 2 4 5 7 9 "; done
stub git <<STUB_GIT3
#!/usr/bin/env bash
[[ " \$* " != *" ls-tree "*" statements/"* || " \$* " == *"^1 "* ]] || exit 128   # (main's, not the landing's parent)
exec "$GIT" "\$@"
STUB_GIT3
for batch in 0 1; do PATH="$fx/stub-git:$PATH" refused_as "tree not readable" 48 unknown_problem "1 2 3 4 5 6 7 9 "; done

# --- 8. The time a proof waited (.github/credit-wait.tsv) does not use up the hours. "hold" (5) is 50 h old, "old" (4 and 7)
# far older. The file's changes on main are dated 40 h ago unless said
waits() { mkdir -p "$W/.github"; printf '# x\n%s' "${2:+$2$'\n'}" > "$W/.github/credit-wait.tsv"; ci "$1"; push; }   # <epoch> <line>
new_main; put README x; put statements/old.lean x; ci $(( NOW - 500 * h )); put statements/hold.lean x; ci $(( NOW - 50 * h ))
for p in statements/a-c2 statements/b-c2 proofs/old proofs/hold proofs/old.R1.H1 proofs/none reductions/b-c2.R1; do put "$p.lean" x; done; ci $(( NOW - 47 * h )); c=$(g rev-parse HEAD)
waits $(( NOW - 40 * h )) $'hold\t'"$(( NOW + 9 * h ))"$'\tr'
for batch in 0 1; do
  new_rows; clear_site; echo '[1, 2, 3, 4, 5, 6, 7, 9]' > "$S/refuse"; HOLD_HOURS=1 OMA_CREDIT_BATCH=$batch SITE_CREDIT_NEW_STATEMENT_HOURS=24 sweep || fail "8: $(tail -3 "$fx/err")"
  [[ $(states | awk '$2 == "held" { printf "%s ", $1 }') == "5 " && $(states | awk '$2 == "owed"' | wc -l) == 0 ]] || fail "8, waiting (batch $batch): $(states | tr '\n' ',')"
done
waits $(( NOW - 39 * h )) $'hold\t'"$(( NOW - 23 * h ))"$'\tr'
for batch in 0 1; do refused_as "its line expired 23 h ago" 24 unknown_problem "5 "; refused_as "and 23 h is more than 22" 22 unknown_problem ""; done
waits $(( NOW - 5 * h )) ""
for batch in 0 1; do refused_as "the file changed 5 h ago" 24 unknown_problem "4 5 7 "; refused_as "and 5 h is more than 4" 4 unknown_problem ""; refused_as "off" 0 unknown_problem ""; done
# the site knows the problem then: credited
batch=1; refused_as "the file changed 5 h ago" 24 unknown_problem "4 5 7 "
jq -c 'map(.due = 0)' "$S/rows.json" > "$fx/rows" && cp "$fx/rows" "$S/rows.json"; rm -f -- "${S:?}"/{refuse,credits.log,batches.log}
OMA_CREDIT_BATCH=1 HOLD_HOURS=1 SITE_CREDIT_NEW_STATEMENT_HOURS=24 sweep || fail "8, after: $(tail -3 "$fx/err")"
[[ $(states | awk '{ printf "%s %s ", $1, $2 }') == "4 ok 5 ok 7 ok " ]] || fail "8: after the site's update: $(states | tr '\n' ',')"

if (( FAILS )); then echo "test_site_credit_sweep: $FAILS failed" >&2; exit 1; fi
echo "test_site_credit_sweep: all passed"
