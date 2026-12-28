#!/usr/bin/env bash
# The group leader merges a finished group with GitHub's REST merge, one by one, while Git pushes are refused
# (tools/rest_merge.sh, tools/rest_merge.py; switch .github/merger-rest-push). The whole of tools/git_merge.sh runs here,
# against a Git origin whose pushes are refused and a small API server on that same origin. No network. The spool, the
# locks and the clock are the test's own.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); SERVER=""
trap '[[ -z $SERVER ]] || kill "$SERVER" 2>/dev/null || :; rm -rf -- "$T"' EXIT
fail() { echo "FAIL: $*" >&2; tail -n 25 "$T"/gm.*.log "$T/ws/merger_out.txt" "$T/calls" >&2 2>/dev/null || :; exit 1; }
real_git=$(command -v git)
gh() { command gh "$@"; }; export -f gh   # (the merger's own is a function too)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t TZ=UTC T real_git
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
O=$T/origin.git
mkdir -p "$T/bin"

# --- GitHub's API, for the few requests made: on the origin itself. $T/fault: what goes wrong, one word a line.
cat > "$T/server.py" <<'P'
import base64, datetime, http.server, json, os, re, subprocess, sys
T, O = os.environ["T"], os.environ["T"] + "/origin.git"
def git(*a, data=None, env=None, ok=True):
    r = subprocess.run([os.environ["real_git"], "--git-dir", O, *a], input=data, capture_output=True, env={**os.environ, **(env or {})})
    if ok and r.returncode: raise ValueError(r.stderr)
    return r.stdout.decode().strip() if ok else r.returncode
def fault(word):
    """Once for each line of $T/fault."""
    try: lines = open(T + "/fault").read().split("\n")
    except OSError: return False
    if word not in lines: return False
    lines.remove(word); open(T + "/fault", "w").write("\n".join(lines)); return True
def stamp(p):
    t = datetime.datetime.fromisoformat(p["date"].replace("Z", "+00:00"))
    return f"{p['name']} <{p['email']}> {int(t.timestamp())} +0000"
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def say(self, code, body):
        data = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(data))); self.send_header("X-RateLimit-Remaining", "14000")
        self.end_headers(); self.wfile.write(data)
    def do(self):
        body = json.loads(self.rfile.read(int(self.headers.get("Content-Length") or 0)) or "null")
        token = self.headers.get("Authorization", "").removeprefix("token ")
        path = self.path.removeprefix("/repos/o/r/")
        open(T + "/calls", "a").write(f"{self.command} {path} {token}\n")
        main = git("rev-parse", "refs/heads/main")
        if path == "/graphql" or path == "graphql":
            repo = {"nameWithOwner": "o/r", "main": {"name": "main", "target": {"__typename": "Commit", "oid": main}}}
            for n in sorted(set(re.findall(r"number:(\d+)", body["query"]))):
                head = git("rev-parse", f"refs/pull/{n}/head")
                repo[f"p{n}"] = {"number": int(n), "state": "OPEN", "isDraft": False, "baseRefName": "main", "headRefOid": head,
                                 "headRefName": f"b{n}", "headRef": {"name": f"b{n}", "target": {"__typename": "Commit", "oid": head}}}
            return self.say(200, {"data": {"repository": repo}})
        if self.command == "GET" and path == "git/ref/heads/main":
            if fault("unread"): return self.say(502, {})
            return self.say(200, {"ref": "refs/heads/main", "object": {"type": "commit", "sha": main}})
        if self.command == "GET" and path.startswith("compare/"):
            a, b = path[8:].split("...")
            c = git("rev-list", "--reverse", f"{a}..{b}").split()
            return self.say(200, {"status": "ahead", "behind_by": 0, "base_commit": {"sha": a}, "total_commits": len(c), "commits": [{"sha": x} for x in c]})
        if self.command == "GET" and path.startswith("pulls/"):
            n = path[6:]
            head, done = git("rev-parse", f"refs/pull/{n}/head"), merged.get(n)
            return self.say(200, {"number": int(n), "state": "closed" if done else "open", "draft": False, "base": {"ref": "main"},
                                  "head": {"sha": head}, "changed_files": 2 if fault("two" + n) else 1, "merged": bool(done), "merge_commit_sha": done})
        if self.command == "GET" and path.startswith("commits/"):
            if fault("unproven"): return self.say(502, {})
            c = path[8:]
            rows = [r.split("\t") for r in git("diff-tree", "-r", "--raw", "--no-abbrev", f"{c}^1", c).split("\n") if r]
            return self.say(200, {"sha": c, "parents": [{"sha": p} for p in git("log", "-1", "--format=%P", c).split()],
                "author": {"login": "github-actions[bot]"}, "committer": {"login": "web-flow"},
                "commit": {"message": git("log", "-1", "--format=%B", c), "verification": {"verified": True}},
                "files": [{"filename": r[1], "status": {"A": "added", "M": "modified"}[r[0].split()[4]], "sha": r[0].split()[3]} for r in rows]})
        if self.command == "PUT" and path.startswith("pulls/") and path.endswith("/merge"):
            n = path[6:-6]
            head = git("rev-parse", f"refs/pull/{n}/head")
            if token != "job": return self.say(500, {})
            if fault("limit"): return self.say(403, {"message": "You have exceeded a secondary rate limit."})
            if fault("denied" + n): return self.say(403, {"message": "Resource not accessible by integration"})
            if fault("base"): return self.say(405, {"message": "Base branch was modified. Review and try the merge again."})
            if fault("same" + n): move(n); main = git("rev-parse", "refs/heads/main")
            if fault("race"): move(); main = git("rev-parse", "refs/heads/main")
            if body["sha"] != head: return self.say(409, {"message": "Head branch was modified. Review and try the merge again."})
            if n in merged: return self.say(405, {"message": "Pull Request is not mergeable"})
            if fault("lostbefore"): return self.say(502, {})
            if fault("other"):   # another writer lands the same head as its own commit, and our answer is lost
                c = git("commit-tree", git("merge-tree", "--write-tree", main, head).split("\n")[0], "-p", main, "-p", head, "-m", "[batch] x (#99)")
                git("update-ref", "refs/heads/main", c, main); merged[n] = c
                return self.say(502, {})
            env = {"GIT_COMMITTER_NAME": "GitHub", "GIT_COMMITTER_EMAIL": "noreply@github.com", "GIT_AUTHOR_NAME": "github-actions[bot]"}
            tree = git("merge-tree", "--write-tree", main, head).split("\n")[0]
            c = git("commit-tree", tree, "-p", main, "-p", head, "-m", body["commit_title"] + "\n\n" + body["commit_message"], env=env)
            git("update-ref", "refs/heads/main", c, main); merged[n] = c
            if fault("lostafter"): return self.say(502, {})
            return self.say(200, {"sha": c, "merged": True, "message": "Pull Request successfully merged"})
        if path == "/reset": merged.clear(); return self.say(200, {})
        self.say(404, {})
    do_GET = do_POST = do_PUT = do
merged = {}
def move(same=None):
    """Another writer's landing on main."""
    env = {"GIT_INDEX_FILE": T + "/move.index"}
    n = str(len(git("rev-list", "main").split()))
    git("read-tree", "main", env=env)
    blob = git("hash-object", "-w", "--stdin", data=n.encode())
    path = f"proofs/other{n}.lean"
    if same: blob, path = git("rev-parse", f"refs/pull/{same}/head:proofs/p{same}.lean"), f"proofs/p{same}.lean"
    git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
    c = git("commit-tree", git("write-tree", env=env), "-p", "main", "-m", "[site] 1 files (claim c1)")
    git("update-ref", "refs/heads/main", c)
s = http.server.HTTPServer(("127.0.0.1", 0), H)
open(T + "/port.tmp", "w").write(str(s.server_port)); os.rename(T + "/port.tmp", T + "/port")
s.serve_forever()
P
# --- gh api, as much of it as is used.
cat > "$T/bin/gh" <<'P'
#!/usr/bin/env python3
import http.client, os, subprocess, sys
a = sys.argv[1:]
assert a.pop(0) == "api"
method, body, show, path, query = "GET", None, False, None, None
while a:
    x = a.pop(0)
    if x == "-i": show = True
    elif x == "--hostname": assert a.pop(0) == "github.com"
    elif x == "-X": method = a.pop(0)
    elif x == "--input": assert a.pop(0) == "-"; body = sys.stdin.buffer.read(); method = "POST" if method == "GET" else method
    elif x == "--jq": query = a.pop(0)
    elif x.startswith("-"): sys.exit(1)
    else: path = x
c = http.client.HTTPConnection("127.0.0.1", int(open(os.environ["T"] + "/port").read()))
c.request(method, "/" + path, body, {"Authorization": "token " + os.environ.get("GH_TOKEN", "")})
r = c.getresponse(); data = r.read()
if query and r.status < 300: data = subprocess.run(["jq", "-r", query], input=data, stdout=subprocess.PIPE).stdout
if show:
    print(f"HTTP/2.0 {r.status} x"); [print(f"{k}: {v}") for k, v in r.getheaders()]; print()
sys.stdout.flush(); sys.stdout.buffer.write(data)
if r.status >= 300: print(f"gh: secret-looking words (HTTP {r.status})", file=sys.stderr); sys.exit(1)
P
# --- Git: every push is refused ($T/push: how), and the origin has GitHub's name.
cat > "$T/bin/git" <<'P'
#!/usr/bin/env bash
[[ $* != "-C base remote get-url origin" ]] || { echo https://github.com/o/r; exit; }
for a in "$@"; do [[ $a == push ]] || continue
  read -r how < "$T/push"; echo "$how" >> "$T/pushes"
  case $how in
    429) echo "error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429" >&2; exit 128 ;;
    late) "$real_git" "$@" > /dev/null 2>&1; echo "fatal: the remote end hung up unexpectedly" >&2; exit 128 ;;
    refs) echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    site) c=$("$real_git" -c user.name=t -c user.email=t@t --git-dir="$T/origin.git" commit-tree 'main^{tree}' -p main -m "[site] 1 files (claim c1)")
      "$real_git" --git-dir="$T/origin.git" update-ref refs/heads/main "$c"
      echo " ! [remote rejected] main -> main (fatal error in commit_refs)" >&2; exit 1 ;;
    rule) echo " ! [remote rejected] main (repository rule violations found)" >&2; exit 1 ;;
  esac; done
exec "$real_git" "$@"
P
chmod +x "$T/bin/gh" "$T/bin/git"
python3 "$T/server.py" & SERVER=$!
for _ in {1..50}; do [[ -s $T/port ]] && break; sleep 0.1; done

# --- main, four pull requests from an older main, and four worker slots.
git init -q --bare -b main "$O"; git init -q -b main "$T/seed"; cd "$T/seed"
mkdir -p tools .github data proofs reductions
for f in merger_spacing.sh verify_writer_head.py group_commits.py prooflen.py proved_ahead.py api_objects.py rest_merge.sh rest_merge.py; do
  [[ ! -e $here/tools/$f ]] || cp "$here/tools/$f" tools/; done
echo '{"pairs": []}' > data/twins.json; echo 180 > .github/merger-push-gap; echo on > .github/merger-api-refs
echo "use 56 4102444800" > .github/merger-group-build   # (groups of four: tools/group_commits.py, as on the merger)
echo base > proofs/base.lean; echo x > reductions/x.lean
git add -A; git commit -qm base; old=$(git rev-parse HEAD)
echo two > proofs/two.lean; git add -A; git commit -qm two; START=$(git rev-parse HEAD)
git push -q "$O" main
for n in 11 12 13 14; do
  git checkout -q -b "pr$n" "$old"; echo "theorem t$n : True := trivial" > "proofs/p$n.lean"
  git add -A; git commit -qm "p$n"; git push -q "$O" "HEAD:refs/pull/$n/head"
done
cd "$T"
# (its own spool and locks: another run on this machine is not touched)
mkdir -p "$T/own/tools" "$T/own/data"; cp "$T/seed/data/twins.json" "$T/own/data/"; cp "$here/tools/proved_ahead.py" "$T/own/tools/"
sed "s#/tmp/oma-#$T/oma-#g" "$here/tools/git_merge.sh" > "$T/own/tools/git_merge.sh"

setup() {  # $1 the push's answer, $2 the switch's line, then faults
  git --git-dir="$O" update-ref refs/heads/main "$START"; GH_TOKEN=x "$T/bin/gh" api reset > /dev/null
  for n in 11 12 13 14; do git --git-dir="$O" update-ref "refs/pull/$n/head" "$(git -C seed rev-parse "pr$n")"; done
  rm -rf "$T/ws" "$T"/gm.*.log "$T"/oma-* "$T"/out.*; mkdir -p "$T/ws"
  git clone -q "$O" "$T/ws/base"
  [[ -z $2 ]] || printf '%s\n' "$2" > "$T/ws/base/.github/merger-rest-push"
  : > "$T/ws/merger_out.txt"; : > "$T/calls"; : > "$T/pushes"; echo "$1" > "$T/push"; printf '%s\n' "${@:3}" > "$T/fault"
  echo $(( $(date +%s) - 1000 )) > "$T/clock"
}
far=4102444800
run() {  # the pull requests, a worker each, together; results in rc.<n> and out.<n>
  local n pids=(); began=$(date +%s)
  exec 5> "$T/oma-git-merge-main.lock"; flock 5   # (the group waits here until all are in the spool)
  for n in "$@"; do
    mkdir -p "$T/ws/work_$n"; [[ -e $T/ws/work_$n/base ]] || git clone -q "$O" "$T/ws/work_$n/base"
    # (no wait between two merges, but where the pace is what is tested)
    [[ -n ${PACE:-} ]] || sed -i 's#^    space = 60 / .*#    space = 0#' "$T/ws/work_$n/base/tools/rest_merge.py"
    ( cd "$T/ws/work_$n" && exec 5>&- && rc=0 && env -u GIT_AUTHOR_NAME -u GIT_AUTHOR_EMAIL -u GIT_COMMITTER_NAME -u GIT_COMMITTER_EMAIL PATH="$T/bin:$PATH" GITHUB_WORKSPACE="$T/ws" OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=1 \
        MERGER_THROTTLE_PAUSE=0 MERGER_THROTTLE_RETRIES=1 OMA_REST_MERGE_PAUSE=0 OMA_WRITER_CLOCK="$T/clock" OMA_VERDICT_T0="$(date +%s)" \
        OMA_CATALOGUE_PIN="$([[ ${PIN:-} != "$n" ]] || echo "content/physics/problems/x.json=$(printf 'a%.0s' {1..40})")" \
        GH_TOKEN=app GH_TOKEN_BASE=job GH_BIN="$T/bin/gh" OMA_CREDIT_INTENT="$T/ws/intent.$n" OMA_LOCAL_NEGOTIATE=0 \
        REPO=o/r PR="$n" HEAD_SHA="$(git -C "$T/seed" rev-parse "pr$n")" FPATH="proofs/p$n.lean" MODE=new TITLE="Proof é $n" \
        timeout "${LIMIT:-100}" bash "$T/own/tools/git_merge.sh" > "$T/out.$n" 2> "$T/gm.$n.log" || rc=$?; echo "$rc" > "$T/rc.$n" ) & pids+=($!)
  done
  for _ in {1..100}; do [[ $(find "$T/oma-merge-spool/req" -type f \( -name '[0-9]*' -o -name '.[0-9]*.pin' \) 2>/dev/null | wc -l) == "$#" ]] && break; sleep 0.1; done
  flock -u 5; exec 5>&-
  wait "${pids[@]}"
}
puts() { grep -c '^PUT' "$T/calls" || :; }
landed() {  # each once, as its own commit: two parents, the second its head, its one file, and the commit its worker names
  local n c
  for n in "$@"; do
    c=$(git --git-dir="$O" log --first-parent --format='%H %P %cn %s' main | grep " (#$n)\$") || fail "$what: #$n is not on main"
    [[ $(wc -l <<< "$c") == 1 ]] || fail "$what: #$n is there twice"
    read -r c _ second name _ <<< "$c"
    [[ $second == "$(git -C seed rev-parse "pr$n")" && $name == GitHub &&
       $(git --git-dir="$O" diff-tree -r --name-status "$c^1" "$c") == $'A\tproofs/p'$n.lean ]] || fail "$what: #$n's commit"
    [[ $(cat "rc.$n") == 0 && $(cat "out.$n") == "$c" ]] || fail "$what: #$n's worker said $(cat "rc.$n") $(cat "out.$n")"
  done
}
nothing() { [[ $(git --git-dir="$O" rev-parse main) == "$START" ]] || fail "$what: main moved"; }
quiet() { ! grep -rqE 'secret-looking|\bjob\b|token app|exceeded' "$T"/gm.*.log "$T/ws/merger_out.txt" || fail "$what: GitHub's words or a token in a log"; }
again() { echo $(( $(date +%s) - 1000 )) > "$T/clock"; rm -f "$T"/clock.*; rm -rf "$T"/ws/work_*; : > "$T/calls"; : > "$T/pushes"; }

for how in 429 refs; do
  what="refused push ($how)"; setup $how "on $far 8"; run 11 12 13 14; landed 11 12 13 14; quiet
  [[ $(puts) == 4 && $(wc -l < pushes) == 1 ]] || fail "$what: calls"
  ! grep '^PUT' calls | grep -qv ' job$' || fail "$what: merged with the App's token"
done
echo "ok 1 a group whose Git push is refused is merged one by one: each once, each worker with its own commit"

what="the next group"; setup 429 "on $far 8"; run 11 12; landed 11 12; again; run 13 14; landed 11 12 13 14
[[ ! -s pushes && $(puts) == 2 ]] || fail "$what: Git was asked first"
echo "ok 2 the next group goes through REST at once"

what="ref failure while a site lane moved main"; setup site "on $far 8"; run 11 12 13; landed 11 12 13
[[ $(puts) == 3 && $(wc -l < pushes) == 1 ]] && grep -q 'kind=commit-refs main=moved' ws/merger_out.txt || fail "$what"
echo "ok 2b the same when another writer moved main during the failed push: the next turn goes through REST"

for line in "" off on "on 1600000000" "use $far" "on $far 0" "on $far 9" "on $far 2 x" "on $far"$'\n'"off" "ON $far"; do
  what="switch '$line'"; setup 429 "$line"; run 11
  nothing; [[ $(cat rc.11) == 3 && $(puts) == 0 ]] || fail "$what"
done
what="a rule's refusal"; setup rule "on $far 8"; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: went on through REST"
echo "ok 3 off without a valid switch, and after a refusal by a rule: today's answer, no merge"

what="secondary limit"; setup 429 "on $far 8" limit; run 11 12 13; nothing; quiet
[[ $(puts) == 1 && $(cat ws/rest-merge-stopped) == "on $far 8" ]] || fail "$what: asked again"
again; run 11 12; nothing; [[ $(puts) == 0 ]] || fail "$what: asked again by the next group"
echo "on $far 1" > ws/base/.github/merger-rest-push; again; run 11; landed 11
echo "ok 4 the first limit stops it until the switch is written anew"

what="lost answer, merged"; setup 429 "on $far 8" lostafter; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what: sent again"
what="lost answer, not merged"; setup 429 "on $far 8" lostbefore; run 11 12 13
[[ $(puts) == 3 && $(cat rc.1[123] | sort | tr -d '\n') == 003 ]] || fail "$what: $(cat rc.1[123])"
echo "ok 5 a lost answer is looked for on the pull request, not sent again"

what="base modified"; setup 429 "on $far 8" base; run 11 12; landed 11 12; [[ $(puts) == 3 ]] || fail "$what"
what="main moves under a merge"; setup 429 "on $far 8" race; run 11 12 13; landed 11 12 13; [[ $(puts) == 3 ]] || fail "$what"
grep -q 'end=moved merged=1' ws/merger_out.txt || fail "$what: the series went on on an unchecked main"
echo "ok 6 main moved: the series ends, the others are built and checked again on the new main"

what="one pull request refused"; setup 429 "on $far 8" denied12; LIMIT=20 run 11 12 13; landed 11 13
[[ -e ws/rest-merge-refused/12.$(git -C seed rev-parse pr12) && $(grep -c '^PUT pulls/12' calls) == 1 ]] || fail "$what"
what="refused ones do not stay in front"; setup 429 "on $far 8" denied11 denied12 denied13; run 11 12 13 14; landed 14
[[ $(cat rc.1[123] | sort -u) == 3 && ! -e ws/rest-merge-wait ]] || fail "$what: $(cat rc.1[123])"
again; run 11 12 13; [[ $(puts) == 0 && ! -s pushes && $(cat rc.1[123] | sort -u) == 3 ]] || fail "$what: asked again"
what="two files"; setup 429 "on $far 8" two12; run 11 12 13; landed 11 13; [[ $(cat rc.12) == 3 && $(puts) == 2 ]] || fail "$what"
echo "ok 7 a pull request that GitHub refuses, or that has another file, stays out; the others land"

what="unproven"; setup 429 "on $far 8" unproven unproven unproven unproven unproven unproven; run 11
[[ $(cat rc.11) == 3 ]] || fail "$what: credited unread"
# its next review: the closed pull request, the saved intent, one credit line
( set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=11 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse pr11)
  : > fault; credit_intent=$T/ws/intent.11 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api repos/o/r/pulls/11 > pr.json; recover_late_credit )
[[ $(cat credit_retry) == "11 $(git -C seed rev-parse pr11) $(git --git-dir="$O" rev-parse main)" ]] || fail "$what: not credited later"
echo "ok 8 a merge that could not be read again is credited by the next review, once"

what="the same file landed first"; setup 429 "on $far 8" same11; run 11 12; landed 12
[[ $(cat rc.11) == 3 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: credited"
( set +e; cd "$T"; eval "$(sed -n '/^recover_late_credit() {/,/^}/p' "$here/tools/verdict_one.sh")"
  gh() { GH_TOKEN=app "$T/bin/gh" "$@"; }; export -f gh; export PATH="$T/bin:$PATH" REPO=o/r PR=11 HEAD_SHA; HEAD_SHA=$(git -C seed rev-parse pr11)
  credit_intent=$T/ws/intent.11 CREDIT_RETRY_FILE=$T/credit_retry; rm -f credit_retry; gh api repos/o/r/pulls/11 > pr.json; recover_late_credit )
[[ ! -e credit_retry ]] || fail "$what: credited by the next review"
echo "ok 8b an empty merge (the same file landed first) gives no credit, now or later"

what="the same head as another writer's commit"; setup 429 "on $far 8" other; run 11 12; landed 12
[[ $(cat rc.11) != 0 && ! -s out.11 ]] && grep -q 'end=moved merged=0 back=1 kept=1' ws/merger_out.txt || fail "$what: #11's worker said $(cat rc.11) $(cat out.11)"
echo "ok 8d a head that another writer landed as its own commit is not credited as this pull request's merge"

what="a pinned request in the group"; setup 429 "on $far 8"; PIN=13 LIMIT=25 run 11 12 13; landed 11 12
! grep -q 'syntax error' gm.*.log && [[ $(puts) == 2 && $(cat rc.13) != 0 ]] || fail "$what"
echo "ok 8e a pinned request waits for Git, the others are merged and their leader ends as it should"

what="with merger-api-merge on"; setup 429 "on $far 8"; echo "use 60 $far" > ws/base/.github/merger-api-merge; run 11; nothing; [[ $(puts) == 0 ]] || fail "$what"
echo "ok 8c never beside the switch merger-api-merge"

what="the pace"; setup 429 "on $far 8"; PACE=1 run 11 12 13; landed 11 12 13
(( $(cat ws/rest-merge-last) - began >= 14 )) || fail "$what: three merges in $(( $(cat ws/rest-merge-last) - began )) s"
echo "ok 9 no more merges a minute than the switch says"
echo "test_rest_merge: ok"
