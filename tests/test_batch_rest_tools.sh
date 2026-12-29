#!/usr/bin/env bash
# batch-pr.yml "Main's tools, data and .github (no git)" (id co_rest): its own Python block, run against a local repository
# through a stub gh (REST commits/main and git/blobs, GraphQL trees as GitHub gives them: mode as a number, text null for a
# binary file). Checks: every file of tools, data and .github, the same bytes and executable bits as Git's, a symlink kept, a
# binary file read as its raw blob; .github/batch-map-rest-main on main (batch_lib.sh reads it from a checkout's Git tree), off with the mirror, a folder GraphQL does not give, or a blob that is not its id: exit 1 and the workspace as
# it was (all or none), the checkouts then run (co1's if); vars.BATCH_REST_TOOLS=0 turns it off. Run: bash tests/test_batch_rest_tools.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
T=${KEEP_T:-$(mktemp -d)} || exit 1; [[ -n ${KEEP_T:-} ]] || trap 'rm -rf "$T"' EXIT
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1 HOME="$T/home"
mkdir -p "$T/home" "$T/bin"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$T" <<'PY' || { echo "FAIL: the workflow"; exit 1; }
import sys, yaml
steps = yaml.safe_load(open(sys.argv[1]))["jobs"]["batch"]["steps"]; ids = [s.get("id") for s in steps]; s = dict(zip(ids, steps))
r = s["co_rest"]; assert ids.index("co_rest") == ids.index("co1") - 1 and r["continue-on-error"] is True and r["if"] == "${{ (vars.BATCH_REST_TOOLS || '1') != '0' && env.OMA_MIRROR_URL == '' }}"
assert s["co1"]["if"] == "${{ steps.co_rest.outcome != 'success' }}" and s["co2"]["if"] == "${{ steps.co1.outcome == 'failure' }}"
assert "git " not in r["run"].replace("git blob", "").replace("git/blobs", "") and r["env"] == {"GH_TOKEN": "${{ github.token }}"}
open(sys.argv[2] + "/step.sh", "w").write(r["run"])
PY
R=$T/repo; git init -q -b main "$R"; mkdir -p "$R/tools/sub/deep" "$R/data" "$R/.github/workflows" "$R/other"
echo 'echo hi' > "$R/tools/a.sh"; chmod +x "$R/tools/a.sh"; echo 'x = 1' > "$R/tools/sub/deep/b.py"; printf '\x00\x01\xff' > "$R/data/bin.dat"
echo '{"a": "é"}' > "$R/data/c.json"; echo 'name: w' > "$R/.github/workflows/w.yml"; ln -s ../tools/a.sh "$R/.github/link"; echo no > "$R/other/x"
git -C "$R" add -A; git -C "$R" commit -qm c; C=$(git -C "$R" rev-parse HEAD)
cat > "$T/bin/gh" <<STUB
#!/usr/bin/env bash
exec python3 -I "$T/gh.py" "$R" "$T" "\$@"
STUB
cat > "$T/gh.py" <<'PY'
import base64, json, os, subprocess, sys
R, T, args = sys.argv[1], sys.argv[2], sys.argv[3:]
g = lambda *a: subprocess.run(["git", "-C", R, *a], capture_output=True, check=True).stdout
open(T + "/gh.calls", "a").write(" ".join(args) + "\n")
if os.path.exists(T + "/down"): sys.exit(1)
if args[1].endswith("/commits/main"): print(json.dumps({"sha": g("rev-parse", "main").decode().strip()})); sys.exit()
if args[1].startswith("repos/") and "/git/blobs/" in args[1]:
    o = args[1].rsplit("/", 1)[1]; data = g("cat-file", "blob", o)
    if os.path.exists(T + "/badblob"): data += b"x"
    print(json.dumps({"content": base64.b64encode(data).decode()})); sys.exit()
if args[1] == "graphql":
    e = json.load(sys.stdin)["variables"]["e"]
    if os.path.exists(T + "/nodir") and e.endswith(open(T + "/nodir").read().strip()): print(json.dumps({"data": {"repository": {"object": None}}})); sys.exit()
    ents = []
    for line in g("ls-tree", e).decode().splitlines():
        meta, nm = line.split("\t"); mode, kind, o = meta.split()
        obj = {"oid": o}
        if kind == "blob":
            data = g("cat-file", "blob", o); binary = b"\0" in data
            obj.update(text=None if binary else data.decode(), isBinary=binary, isTruncated=False)
            if os.path.exists(T + "/badtext") and not binary: obj["text"] += "x"
        ents.append({"name": nm, "type": kind, "mode": int(mode, 8), "object": obj})
    print(json.dumps({"data": {"repository": {"object": {"entries": ents}}}})); sys.exit()
sys.exit(2)
PY
chmod +x "$T/bin/gh"
run() { rm -rf "$T/ws" "$T/rt" "$T/gh.calls"; mkdir -p "$T/ws/tools" "$T/rt"; echo old > "$T/ws/tools/old"; RC=0
  (cd "$T/ws" && PATH="$T/bin:$PATH" GITHUB_REPOSITORY=o/r GITHUB_WORKSPACE="$T/ws" RUNNER_TEMP="$T/rt" GH_TOKEN=secret-token bash -e "$T/step.sh") > "$T/out" 2>&1 || RC=$?; }
same() { local d; for d in tools data .github; do diff -r --no-dereference "$R/$d" "$T/ws/$d" > /dev/null || return 1; done; }
run; (( RC == 0 )) && same && [[ -x $T/ws/tools/a.sh && ! -x $T/ws/data/c.json && -L $T/ws/.github/link && ! -e $T/ws/other && ! -e $T/ws/tools/old && ! -e $T/rt/oma-rest-tools ]] && grep -q "files of main $C" "$T/out" || fail "a read ($RC $(cat "$T/out"))"
grep -q "git/blobs/$(git -C "$R" rev-parse HEAD:data/bin.dat)" "$T/gh.calls" || fail "the binary file not read as its raw blob"
touch "$T/badtext"; run; (( RC == 0 )) && same || fail "a text that is not its blob: the raw blob ($RC $(cat "$T/out"))"; rm "$T/badtext"
echo on > "$R/.github/batch-map-rest-main"; git -C "$R" add -A; git -C "$R" commit -qm switch
run; (( RC != 0 )) && [[ -f $T/ws/tools/old && ! -e $T/ws/.github ]] && grep -q 'batch-map-rest-main is on main' "$T/out" || fail "batch-map-rest-main on main: the checkouts, not REST ($RC $(cat "$T/out"))"
git -C "$R" rm -q .github/batch-map-rest-main; git -C "$R" commit -qm off
for bad in "nodir:tools/sub/deep" "nodir:.github" "badblob:" "down:"; do
  k=${bad%%:*}; echo "${bad#*:}" > "$T/$k"; [[ $k == badblob ]] && touch "$T/badtext"
  run; (( RC != 0 )) && [[ -f $T/ws/tools/old && ! -e $T/ws/data && ! -e $T/ws/.github ]] || fail "$bad: not all or none ($RC $(ls -R "$T/ws"))"
  rm -f "$T/$k" "$T/badtext"
done
! grep -q secret-token "$T/out" || fail "the token in the log"
(( FAILS == 0 )) && echo "test_batch_rest_tools: all passed" || { echo "test_batch_rest_tools: $FAILS failure(s)"; exit 1; }
