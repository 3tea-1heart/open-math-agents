#!/usr/bin/env bash
# The sole publisher's push answers its own question (push.negotiate) as git_merge.sh's group push does (known_commits,
# 21 Dec: GitHub left that question open to the push limit). A local HTTP git server leaves it unanswered, as GitHub
# did: a chain of merges of five pull requests must land at once, with a pack that carries none of the heads' objects.
# With OMA_LOCAL_NEGOTIATE=0 the push asks as before and waits.
set -euo pipefail
unset OMA_LOCAL_NEGOTIATE GIT_CONFIG_COUNT GIT_CONFIG_PARAMETERS http_proxy HTTP_PROXY https_proxy HTTPS_PROXY all_proxy ALL_PROXY || :
export no_proxy=127.0.0.1 NO_PROXY=127.0.0.1
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d); server=""
cleanup() { [[ -z $server ]] || kill "$server" 2>/dev/null || :; rm -rf "$fixture"; }
trap cleanup EXIT
die() { echo "test_writer_publish_negotiate: $1" >&2; cat "$fixture/server.log" >&2 2>/dev/null || :; exit 1; }
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t

cat > "$fixture/server.py" <<'PY'
import gzip, http.server, os, subprocess, sys, time
root = sys.argv[1]
backend = subprocess.check_output(['git', '--exec-path'], text=True).strip() + '/git-http-backend'

class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'

    def log_message(self, *args):
        pass

    def body(self):
        if self.headers.get('Transfer-Encoding', '').lower() != 'chunked':
            return self.rfile.read(int(self.headers.get('Content-Length') or 0))
        data = b''
        while size := int(self.rfile.readline().split(b';')[0], 16):
            data += self.rfile.read(size)
            self.rfile.readline()
        self.rfile.readline()
        return data

    def answer(self):
        data = self.body()
        path, _, query = self.path.partition('?')
        zipped = self.headers.get('Content-Encoding', '')
        plain = gzip.decompress(data) if zipped == 'gzip' else data
        asked = path.endswith('/git-upload-pack') and b'wait-for-done' in plain
        with open(root + '/server.log', 'a') as log:
            log.write(f"{'negotiation' if asked else path.rsplit('/', 1)[1]} {len(data)}\n")
        if asked:
            time.sleep(600)
        env = dict(os.environ, GIT_PROJECT_ROOT=root, GIT_HTTP_EXPORT_ALL='1', PATH_INFO=path, QUERY_STRING=query,
                   REQUEST_METHOD=self.command, CONTENT_TYPE=self.headers.get('Content-Type', ''),
                   CONTENT_LENGTH=str(len(data)), HTTP_CONTENT_ENCODING=zipped, REMOTE_USER='t',
                   REMOTE_ADDR='127.0.0.1', GIT_PROTOCOL=self.headers.get('Git-Protocol', ''))
        head, _, rest = subprocess.run([backend], input=data, env=env, stdout=subprocess.PIPE).stdout.partition(b'\r\n\r\n')
        fields = [line.partition(': ')[::2] for line in head.decode().split('\r\n')]
        self.send_response(int(dict(fields).get('Status', '200').split()[0]))
        for name, value in fields:
            if name != 'Status':
                self.send_header(name, value)
        self.send_header('Content-Length', str(len(rest)))
        self.end_headers()
        self.wfile.write(rest)

    do_GET = do_POST = answer

server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Handler)
server.daemon_threads = True
with open(root + '/port.new', 'w') as port:
    port.write(str(server.server_port))
os.rename(root + '/port.new', root + '/port')
server.serve_forever()
PY

git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/proofs"
for i in $(seq 400); do echo "theorem f$i : True := trivial -- $RANDOM" > "$fixture/seed/proofs/f$i.lean"; done
seed() { git -C "$fixture/seed" "$@"; }
seed add -A && seed commit -qm old
for n in 11 12 13 14 15; do
  seed checkout -q -b "pr$n" main
  head -c 30000 /dev/urandom | base64 > "$fixture/seed/proofs/p$n.lean"
  seed add -A && seed commit -qm "p$n"
  seed push -q "file://$fixture/origin.git" "HEAD:refs/pull/$n/head"
done
seed checkout -q main
for i in $(seq 50); do echo "theorem f$i : True := by trivial -- $RANDOM" > "$fixture/seed/proofs/f$i.lean"; done
seed add -A && seed commit -qm new && seed push -q "file://$fixture/origin.git" main
seed checkout -q --orphan journal && seed rm -rqf . && echo r > "$fixture/seed/receipt" && seed add receipt && seed commit -qm journal
seed push -q "file://$fixture/origin.git" HEAD:refs/heads/merger-writer-receipts
seed checkout -q --orphan owner && seed rm -rqf . && echo o > "$fixture/seed/owner" && seed add owner && seed commit -qm owner
seed push -q "file://$fixture/origin.git" HEAD:refs/heads/merger-writer-owner
seed checkout -q -f main
git -C "$fixture/origin.git" config http.receivepack true
git -C "$fixture/origin.git" config receive.hideRefs refs/pull   # (as on GitHub: a push is not told about them)
python3 -I "$fixture/server.py" "$fixture" 2> "$fixture/python.log" & server=$!
for _ in $(seq 100); do [[ -s $fixture/port ]] && break; sleep 0.1; done
url=http://127.0.0.1:$(cat "$fixture/port")/origin.git

# The publisher's repository: main and the heads, fetched before the server starts holding questions.
repo=$fixture/repo; root=$fixture/root; mkdir -p "$root"
git clone -q --bare "file://$fixture/origin.git" "$repo"
git -C "$repo" config remote.origin.url "$url"
git -C "$repo" fetch -q "file://$fixture/origin.git" 'refs/pull/*/head:refs/oma-publisher/pull/*'
main=$(git -C "$repo" rev-parse main); tip=$main; members=""
for n in 11 12 13 14 15; do
  head=$(git -C "$repo" rev-parse "refs/oma-publisher/pull/$n")
  tree=$(git -C "$repo" merge-tree --write-tree "$tip" "$head")
  tip=$(git -C "$repo" commit-tree "$tree" -p "$tip" -p "$head" -m "Merge #$n")
  members+="{\"id\": $n, \"head\": \"$head\", \"merge\": \"$tip\"},"
done
members+='{"id": 99, "head": "'$(printf 'f%.0s' $(seq 40))'", "merge": "'$tip'"},'   # (a head not here: left out)
# A [site]-like row: its head is here (from the mirror, say) but not on the server, and not a parent of its commit.
local_only=$(git -C "$repo" commit-tree "$(git -C "$repo" rev-parse "$main^{tree}")" -m "staged only here")
members+='{"id": 98, "head": "'$local_only'", "merge": "'$tip'"}'
journal=$(git -C "$repo" rev-parse merger-writer-receipts); owner=$(git -C "$repo" rev-parse merger-writer-owner)
journal_after=$(git -C "$repo" commit-tree "$(git -C "$repo" rev-parse "$journal^{tree}")" -p "$journal" -m receipt)
owner_after=$(git -C "$repo" commit-tree "$(git -C "$repo" rev-parse "$owner^{tree}")" -p "$owner" -m owner)
plan_of() {  # journal_before owner_after
  printf '{"main_before": "%s", "main_after": "%s", "journal_before": %s, "journal_after": "%s", "owner_before": "%s", "owner_after": "%s", "members": [%s]}' \
    "$main" "$tip" "$1" "$journal_after" "$owner" "$2" "$members"
}
plan=$(plan_of "\"$journal\"" "$owner_after")
options() {
  python3 -I -c 'import json, sys; sys.path.insert(0, sys.argv[1] + "/tools"); import writer_publish as w
print("\0".join(w.known_answer(sys.argv[2], sys.argv[3], json.loads(sys.argv[4]))), end="")' \
    "$here" "$repo" "$root" "${1:-$plan}"
}
mapfile -d '' -t opts < <(options)
(( ${#opts[@]} == 10 )) || die "no local answer (${#opts[@]} options)"
grep -q "ACK $main" "$root/publish-known.answer" || die "main not named"
for n in 11 12 13 14 15; do grep -q "ACK $(git -C "$repo" rev-parse "refs/oma-publisher/pull/$n")" "$root/publish-known.answer" || die "head $n not named"; done
! grep -q 'ACK ffff' "$root/publish-known.answer" || die "a head that is not here was named"
! grep -q "ACK $local_only" "$root/publish-known.answer" || die "a head that is not a parent of its commit was named"

: > "$fixture/server.log"; start=$(date +%s)
timeout 60 git -C "$repo" "${opts[@]}" -c push.negotiate=true push -q --atomic origin "$tip:refs/heads/main" \
    "$journal_after:refs/heads/merger-writer-receipts" "$owner_after:refs/heads/merger-writer-owner" ||
  die "the chain did not land while the question was left open"
took=$(( $(date +%s) - start ))
[[ $(git --git-dir="$fixture/origin.git" rev-parse main) == "$tip" ]] || die "main did not move"
! grep -q '^negotiation' "$fixture/server.log" || die "the push asked the server"
bytes=$(awk '$1 == "git-receive-pack" {print $2}' "$fixture/server.log" | sort -n | tail -1)
(( bytes < 60000 )) || die "the pack carried the heads' objects ($bytes bytes)"
(( took < 30 )) || die "took ${took} s"

# Off: the push asks the server, which does not answer.
git -C "$repo" update-ref refs/heads/x "$main"
off=$(OMA_LOCAL_NEGOTIATE=0 options | tr '\0' ' ')
[[ -z $off ]] || die "OMA_LOCAL_NEGOTIATE=0 still answered"
next=$(git -C "$repo" commit-tree "$(git -C "$repo" rev-parse "$tip^{tree}")" -p "$tip" -m next)
if timeout 10 git -C "$repo" -c push.negotiate=true push -q origin "$next:refs/heads/main" 2>/dev/null; then
  die "without the answer the push did not wait (the server does not hold its question: this test proves nothing)"
fi
# A ref new on the server (no before tip) would need a second round: no answer (reviewers' P1, Dec 27).
[[ -z $(options "$(plan_of null "$owner_after")" | tr '\0' ' ') ]] || die "answered with no journal before tip"
# A pushed tip that reaches no named commit (an owner rewritten as a new root): the check sees it, no answer.
root_owner=$(git -C "$repo" commit-tree "$(git -C "$repo" rev-parse "$owner^{tree}")" -m "new root")
[[ -z $(options "$(plan_of "\"$journal\"" "$root_owner")" | tr '\0' ' ') ]] || die "answered for a tip that reaches nothing named"
# A push URL of its own keeps the old way.
git -C "$repo" config remote.origin.pushurl "$url"
[[ -z $(options | tr '\0' ' ') ]] || die "answered with a push URL of its own"
git -C "$repo" config --unset remote.origin.pushurl
echo "test_writer_publish_negotiate: ok (pushed in ${took} s, pack ${bytes} bytes)"
