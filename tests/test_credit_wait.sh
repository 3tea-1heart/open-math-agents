#!/usr/bin/env bash
# tools/site_batch.sh credit_wait (.github/credit-wait.tsv on main): the credit of a listed problem's proofs and steps is
# held two hours at a time and nothing is sent; once the line is gone or expired the very same credit is sent, one by one
# and with credit_batch.py; a file with its header only, or none, changes nothing; unreadable, the proofs wait.
# Writes only in a new folder of its own ($fx). Run: bash tests/test_credit_wait.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d "${TMPDIR:-/tmp}/credit-wait.XXXXXX") && [[ -d $fx && $fx == /*/credit-wait.?????? ]] || { echo "no folder to test in" >&2; exit 1; }
readonly fx here
SITE_PID=""
trap '[[ -z $SITE_PID ]] || kill "$SITE_PID" 2>/dev/null; rm -rf -- "${fx:?}"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_GLOBAL=/dev/null
export REPO=o/r SITE_OIDC=test-oidc SITE_MAIN_RETRY_SECONDS=0 LANES_REST=0
unset BATCH_MAIN_REF SITE_DEADLINE OMA_CREDIT_BATCH PUBLISHER_CLI OMA_WRITER_PG_URL SITE_SPLIT HOLD_HOURS SITE_SWEEP_MAX_SECONDS

# the site: owed gives rows.json, sent.log has each credit received (without its token), credits.log the states recorded
cat > "$fx/site.py" <<'SITE_PY'
import http.server, json, os, sys
D = sys.argv[1]
def log(n, o):
    with open(os.path.join(D, n), "a") as f:
        f.write(json.dumps(o, sort_keys=True) + "\n")
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass
    def send(self, o):
        b = json.dumps(o).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        self.send({"live": True})
    def do_POST(self):
        b = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        b.pop("oidc", None)
        if self.path == "/api/verdict/batch":
            for i in b["items"]:
                log("sent.log", i)
            return self.send({"results": [{"index": i, "status": 200, "body": {"ok": True}} for i in range(len(b["items"]))]})
        if self.path == "/api/verdict":
            log("sent.log", b)
            return self.send({"ok": True})
        if b.get("action") == "owed":
            return self.send({"ok": True, "files": json.load(open(os.path.join(D, "rows.json")))})
        for r in b.get("results", []):
            log("credits.log", r)
        self.send({"ok": True})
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
O="$fx/origin.git"; W="$fx/seed"; NOW=$(date +%s); h=3600; LATER=$(( NOW + 86400 )); F=.github/credit-wait.tsv
GIT=$(command -v git)
g() { git -C "$W" "$@"; }
ci() { g add -A; GIT_COMMITTER_DATE="@$1 +0000" GIT_AUTHOR_DATE="@$1 +0000" g commit -q --allow-empty -m c; }   # <epoch>
put() { mkdir -p "$W/$(dirname "$1")"; printf '%s\n' x > "$W/$1"; }
git init -q --bare -b main "$O"; git --git-dir="$O" config uploadpack.allowFilter true; git init -q -b main "$W"
put README; ci $(( NOW - 900 * h ))
for p in statements/{a,ab,b} reductions/{a.R1,a.R1.H1.R2}; do put "$p.lean"; done; ci $(( NOW - 500 * h ))
put statements/new.lean; ci $(( NOW - 9 * h ))
for p in proofs/{a,a.R1.H1,a.R1.H1.R2.H1,b,ab,new}; do put "$p.lean"; done; put reductions/a.R2.lean; ci $(( NOW - 7 * h )); c=$(g rev-parse HEAD)
n=0; for p in proofs/{a,a.R1.H1,a.R1.H1.R2.H1,b,ab}.lean statements/a.lean reductions/a.R2.lean proofs/new.lean; do n=$(( n + 1 )); echo "$n $p"; done |
  jq -Rsc --arg c "$c" 'split("\n") | map(select(length > 0) | split(" ") | {seq: (.[0] | tonumber), path: .[1], landedSha: $c, state: "landed"})' > "$S/rows.json"

# waits <what> <lines...>: the file on main has these lines ("-": no file; "/", "@": a folder, a link in its place); then the sweep
on_main() {
  rm -rf -- "${W:?}/$F"; mkdir -p "$W/.github"
  case ${1:-} in -) ;; /) mkdir "$W/$F"; echo x > "$W/$F/x" ;; @) ln -s ../README "$W/$F" ;; *) printf '%s\n' "$@" > "$W/$F" ;; esac
  ci "$NOW"; g push -q -f "file://$O" main
}
clear_site() { rm -f -- "${S:?}"/{sent,credits}.log; rm -rf -- "${fx:?}/bc"; }
sweep() {
  [[ -d $fx/ws ]] || git clone -q --filter=blob:none --no-checkout "file://$O" "$fx/ws" 2>/dev/null
  WS="$fx/ws" BC="$fx/bc" OMA_CREDIT_BATCH=$batch bash "$fx/repo/tools/site_batch.sh" --sweep > "$fx/out" 2> "$fx/err" || fail "$what (batch $batch): $(tail -3 "$fx/err")"
}
held() { jq -r 'select(.credit == "held") | .seq' "$S/credits.log" 2>/dev/null | sort -n | tr '\n' ' '; }
sent() { jq -r .receipt "$S/sent.log" 2>/dev/null | sort -n | tr '\n' ' '; }
# want <the receipts held> <the receipts sent>; what is sent is, each time, what is sent without the file
want() {
  [[ $(held) == "$1" && $(sent) == "$2" ]] || fail "$what (batch $batch): held '$(held)', sent '$(sent)'; wanted '$1', '$2'"
  [[ $(jq -s length "$S/credits.log") == 8 && $(jq -r .credit "$S/credits.log" | sort -u | tr '\n' ' ') == "held ok " ]] || fail "$what (batch $batch): $(cat "$S/credits.log")"
  [[ -z $(sort "$S/sent.log" 2>/dev/null | comm -23 - "$fx/plain.$batch") ]] || fail "$what (batch $batch): not the credit sent without the file: $(cat "$S/sent.log")"
  # two hours from now; receipt 8 keeps its own time (its statement 48 hours old)
  jq -s -e --argjson a "$(date +%s)" --argjson own $(( NOW + 39 * h )) 'all(.[]; select(.credit == "held") | (.due | fromdate) as $d |
    if .seq == 8 then $d == $own else $d > $a + 7100 and $d <= $a + 7200 end)' "$S/credits.log" > /dev/null || fail "$what (batch $batch): due: $(cat "$S/credits.log")"
}
ALL="1 2 3 4 5 6 7 "
says() {   # <errors> <warnings> on the run's page
  [[ $(grep -c '^::error title=Credit waits::' "$fx/err") == "$1" && $(grep -c '^::warning title=Credit waits::' "$fx/err") == "$2" ]] ||
    fail "$what (batch $batch): wanted $1 errors and $2 warnings: $(grep '^::' "$fx/err")"
}
# the real file, whatever it names: each line is empty, a # line, or <problem id> TAB <10 digits> TAB <reason>
if [[ ! -f $here/$F || -L $here/$F ]]; then fail "$F is not a plain file"
else bad=$(grep -nvP "^(#.*|[A-Za-z0-9_.'-]+\t[0-9]{10}\t[^\t]+)?\$" "$here/$F" | cut -d: -f1 | tr '\n' ' '); [[ -z $bad ]] || fail "$F: not a problem id, 10 digits and a reason, separated by tabs: line $bad"; fi
for batch in 0 1; do
  what="no file"; on_main -; clear_site; sweep; sort "$S/sent.log" > "$fx/plain.$batch"; want "8 " "$ALL"
  [[ $(jq -r .mergedAt "$fx/plain.$batch" | sort -u) == "$(date -u -d "@$(( NOW - 7 * h ))" +%Y-%m-%dT%H:%M:%SZ)" ]] || fail "the credits carry the landing's time"
  what="header only"; on_main $'# problem id\tend (epoch seconds)\treason'; clear_site; sweep; want "8 " "$ALL"; says 0 0
  what="a line"; on_main "# x" "" $'a\t'"$LATER"$'\tto be read again'; clear_site; sweep; want "1 2 3 8 " "4 5 6 7 "; says 0 0
  what="the line gone"; on_main "# x"; clear_site; sweep; want "8 " "$ALL"
  what="expired"; on_main $'a\t'"$(( NOW - 1 ))"$'\tr'; clear_site; sweep; want "8 " "$ALL"
  what="one expired, one not"; on_main $'a\t'"$(( NOW - 1 ))"$'\tr' $'a\t'"$LATER"$'\tr'; clear_site; sweep; want "1 2 3 8 " "4 5 6 7 "
  what="written another way"; on_main $'proofs/a.R1.H1.lean\t'"$LATER"$'\tr\r' "  b $LATER r"; clear_site; sweep; want "1 2 3 4 8 " "5 6 7 "
  what="held already"; on_main $'new\t'"$LATER"$'\tr'; clear_site; sweep; want "8 " "$ALL"
  for end in "" soon 0 "${LATER}000" "-$LATER"; do
    what="an end that cannot be read ('$end')"; on_main "a"$'\t'"$end"$'\tr'; clear_site; sweep; want "1 2 3 8 " "4 5 6 7 "; says 0 1
  done
  what="no such statement"; on_main "# x" $'nowhere\t'"$LATER"$'\tr' $'a\t'"$LATER"$'\tr'; clear_site; sweep; want "1 2 3 8 " "4 5 6 7 "; says 0 1
  grep -q '^::warning .*: line 2: no such statement' "$fx/err" && ! grep -q '^::.*nowhere' "$fx/err" || fail "$what (batch $batch): $(grep '^::' "$fx/err")"
  what="a folder in its place"; on_main /; clear_site; sweep; want "1 2 3 4 5 8 " "6 7 "; says 1 0
  what="a link in its place"; on_main @; clear_site; sweep; want "1 2 3 4 5 8 " "6 7 "; says 1 0
  # on main and not readable: the proofs wait, one read for all; then readable: the same credits
  what="not readable"; on_main $'b\t'"$LATER"$'\tr'; oid=$(g rev-parse "HEAD:$F"); mkdir -p "$fx/stub"
  cat > "$fx/stub/git" <<STUB_GIT
#!/usr/bin/env bash
if [[ " \$* " == *" cat-file "*" $oid "* ]]; then echo x >> "$fx/reads"; exit 128; fi
exec "$GIT" "\$@"
STUB_GIT
  chmod +x "$fx/stub/git"; : > "$fx/reads"; clear_site; PATH="$fx/stub:$PATH" sweep; want "1 2 3 4 5 8 " "6 7 "; says 1 0
  (( $(wc -l < "$fx/reads") <= 2 )) || fail "$what (batch $batch): read $(wc -l < "$fx/reads") times"
  what="readable again"; clear_site; sweep; want "4 8 " "1 2 3 5 6 7 "
  what="main's tree not readable"
  cat > "$fx/stub/git" <<STUB_GIT2
#!/usr/bin/env bash
[[ " \$* " != *" ls-tree "*" $F "* ]] || exit 128
exec "$GIT" "\$@"
STUB_GIT2
  clear_site; PATH="$fx/stub:$PATH" sweep; want "1 2 3 4 5 8 " "6 7 "; says 1 0
  # the job's own copy of the file is used when it is main's: nothing is read for it; another one is not
  what="the job's copy"; mkdir -p "$fx/repo/.github"; cp "$W/$F" "$fx/repo/$F"
  cat > "$fx/stub/git" <<STUB_GIT3
#!/usr/bin/env bash
[[ " \$* " != *" cat-file "*" $oid "* ]] || exit 128
exec "$GIT" "\$@"
STUB_GIT3
  clear_site; PATH="$fx/stub:$PATH" sweep; want "4 8 " "1 2 3 5 6 7 "
  what="an older copy"; echo "# none" > "$fx/repo/$F"; clear_site; sweep; want "4 8 " "1 2 3 5 6 7 "
  rm -rf -- "${fx:?}/repo/.github"
done

if (( FAILS )); then echo "test_credit_wait: $FAILS failed" >&2; exit 1; fi
echo "test_credit_wait: all passed"
