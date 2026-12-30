#!/usr/bin/env bash
# .github/review_tools_rev_notice.sh: a notice when a change moves review_tools_rev (every slot copied again), none for a
# change of exempt files only; the base's tools folder from the repository or rebuilt from the REST API; never a failure.
set -euo pipefail
cd "$(dirname "$0")/.."
REPO_ROOT=$PWD
SCRIPT=$REPO_ROOT/.github/review_tools_rev_notice.sh
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1
unset GITHUB_SHA GITHUB_REPOSITORY
NOTICE="This change refreshes every review slot (review_tools_rev changes): merge it at a hand-over."

R=$T/remote; mkdir -p "$R/tools/sub"; git init -q "$R"
cp "$REPO_ROOT/tools/merger_workers.sh" "$R/tools/"
echo a > "$R/tools/merger_turn.py"; echo a > "$R/tools/merger_standby.sh"; echo a > "$R/tools/sub/deep.py"; echo a > "$R/README.md"
git -C "$R" add -A; git -C "$R" commit -qm base; BASE=$(git -C "$R" rev-parse HEAD)
echo b > "$R/tools/merger_standby.sh"; git -C "$R" commit -qam exempt; EXEMPT=$(git -C "$R" rev-parse HEAD)
echo b > "$R/tools/merger_turn.py"; git -C "$R" commit -qam turn; TURN=$(git -C "$R" rev-parse HEAD)
echo b > "$R/tools/sub/deep.py"; git -C "$R" commit -qam deep; DEEP=$(git -C "$R" rev-parse HEAD)

run() {  # $1 dir, rest: args; prints the summary file's content; the exit status must be 0
  local d=$1; shift; : > "$T/summary"
  (cd "$d" && GITHUB_STEP_SUMMARY=$T/summary bash "$SCRIPT" "$@" > "$T/out" 2>&1) || fail "exit status $? ($*)"
  cat "$T/summary"
}
rev_direct() {  # the merger's own function, sourced from the file, on a checkout of $1
  rm -rf "$T/co"; git clone -q "$R" "$T/co"; git -C "$T/co" checkout -q --detach "$1"
  ( eval "$(awk '/^REVIEW_TOOLS_EXEMPT="/,/"$/' "$REPO_ROOT/tools/merger_workers.sh")"
    eval "$(awk '/^review_tools_rev\(\) \{/,/^\}$/' "$REPO_ROOT/tools/merger_workers.sh")"
    review_tools_rev "$T/co" )
}

# 1-2: an exempt file alone: no notice; merger_turn.py: the notice
[[ -z $(run "$R" "$EXEMPT") ]] || fail "notice for a change of an exempt file only"
grep -q "base ${BASE:0:12}" "$T/out" || fail "the base is not the first parent"
[[ $(run "$R" "$TURN") == "$NOTICE" ]] || fail "no notice for a merger_turn.py change"
[[ $(run "$R" "$DEEP" "$TURN") == "$NOTICE" ]] || fail "no notice for a change in a subfolder of tools"
echo "ok 1 exempt only: no notice; merger_turn.py or a subfolder: the notice"

# 3: the digests are the merger's own
[[ $(GITHUB_SHA=$TURN run "$R") == "$NOTICE" ]] || fail "GITHUB_SHA not used"
grep -q "\-> $(rev_direct "$TURN" | cut -c1-12) (head" "$T/out" || fail "head digest differs from review_tools_rev"
grep -q "review_tools_rev $(rev_direct "$EXEMPT" | cut -c1-12) (base" "$T/out" || fail "base digest differs from review_tools_rev"
echo "ok 2 the digests are review_tools_rev's, read from tools/merger_workers.sh"

# 4: the base not in the repository (a depth-1 copy): rebuilt from the REST API (a stand-in for gh, served from $R)
git clone -q --depth 1 "file://$R" "$T/shallow"   # (main's last commit: DEEP, whose parent TURN is not copied)
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'PY'
#!/usr/bin/env python3
import json, subprocess, sys, os
a = sys.argv[1:]
if os.environ.get("GH_STUB_FAIL"): sys.exit(1)
assert a[0] == "api"; path = a[1]; R = os.environ["GH_STUB_REPO"]
def git(*x): return subprocess.run(["git", "-C", R] + list(x), check=True, capture_output=True, text=True).stdout
p = path.split("?")[0].split("/")
if p[3:5] == ["git", "commits"]:
    out = {"tree": {"sha": git("rev-parse", p[5] + "^{tree}").strip()}}
elif p[3:5] == ["git", "trees"]:
    rec = "recursive=1" in path
    rows = git("ls-tree", *(["-r", "-t"] if rec else []), p[5]).splitlines()
    out = {"truncated": False, "tree": [dict(zip(("mode", "type", "sha"), r.split("\t")[0].split()), path=r.split("\t")[1]) for r in rows]}
else: sys.exit(1)
if "--jq" in a:
    assert a[a.index("--jq") + 1] == ".tree.sha"; print(out["tree"]["sha"])
else: print(json.dumps(out))
PY
chmod +x "$T/bin/gh"
git -C "$T/shallow" cat-file -e "$TURN^{tree}" 2>/dev/null && fail "the depth-1 copy has the base"
export GH_STUB_REPO=$R
[[ $(PATH=$T/bin:$PATH GITHUB_REPOSITORY=o/r run "$T/shallow") == "$NOTICE" ]] || fail "API base: no notice"
grep -q "review_tools_rev $(rev_direct "$TURN" | cut -c1-12) (base ${TURN:0:12})" "$T/out" || fail "API base digest differs"
git -C "$R" checkout -q -b side "$EXEMPT"; echo c > "$R/tools/merger_standby.sh"; git -C "$R" commit -qam exempt2; E2=$(git -C "$R" rev-parse HEAD)
rm -rf "$T/shallow"; git clone -q --depth 1 --branch side "file://$R" "$T/shallow"
[[ -z $(PATH=$T/bin:$PATH GITHUB_REPOSITORY=o/r run "$T/shallow") ]] || fail "API base: notice for an exempt-only change"
grep -q "base ${EXEMPT:0:12}" "$T/out" || fail "API base: wrong base"
echo "ok 3 a base not in the repository: its tools folder rebuilt from the REST API, the same digests"

# 5: never a failure, never a notice it cannot back
[[ -z $(PATH=$T/bin:$PATH GH_STUB_FAIL=1 GITHUB_REPOSITORY=o/r run "$T/shallow") ]] || fail "notice with the API failing"
grep -q "could not be read" "$T/out" || fail "API failure not said"
[[ -z $(run "$T/shallow") ]] || fail "notice without GITHUB_REPOSITORY"
[[ -z $(run "$R" "$BASE") ]] || fail "notice for a root commit"
mkdir -p "$T/none"; [[ -z $(run "$T/none") ]] || fail "notice outside a repository"
git -C "$R" checkout -q -b nofile "$TURN"; git -C "$R" rm -q tools/merger_workers.sh; git -C "$R" commit -qm nofile
[[ -z $(run "$R" HEAD) ]] || fail "notice without tools/merger_workers.sh"
[[ -z $(run "$R" no-such-commit) ]] || fail "notice for an unknown commit"
echo "ok 4 never fails: API down, no repository, root commit, no merger_workers.sh, unknown commit"
# 5: .github/merger-full-tools-refresh (review_tools_rev gives nothing: the merger takes the tools folder's id), read from
# the folder even where the base's contents are not copied (the shared read's parents are blobless)
git -C "$R" checkout -q -b refresh "$EXEMPT"
mkdir -p "$R/.github"; echo on > "$R/.github/merger-full-tools-refresh"; git -C "$R" add -A; git -C "$R" commit -qm marker; MK=$(git -C "$R" rev-parse HEAD)
git -C "$R" rm -q .github/merger-full-tools-refresh; git -C "$R" commit -qm unmark; UN=$(git -C "$R" rev-parse HEAD)
[[ $(run "$R" "$UN") == "$NOTICE" ]] || fail "no notice when the full refresh switch goes (tools id -> digest)"
git -C "$R" config uploadpack.allowFilter true
rm -rf "$T/blobless"; git clone -q --filter=blob:none --no-checkout --branch refresh "file://$R" "$T/blobless"
GIT_NO_LAZY_FETCH=1 git -C "$T/blobless" cat-file -e "$MK:.github/merger-full-tools-refresh" 2>/dev/null && fail "the blobless copy has the switch's content"
git -C "$T/blobless" config --unset remote.origin.promisor; git -C "$T/blobless" remote remove origin
# (the head's own contents are there in the shared read: here, merger_workers.sh of the head only)
git -C "$R" cat-file blob "$UN:tools/merger_workers.sh" | git -C "$T/blobless" hash-object -w --stdin > /dev/null
[[ $(run "$T/blobless" "$UN") == "$NOTICE" ]] || fail "blobless base: the full refresh switch was not seen"
echo "ok 5 the full refresh switch: the merger's fallback, read from the folder (blobless base too)"

# 6: a pull request's merge: compared with its first parent (main), not with the pull request's head
git -C "$R" checkout -q -b pr "$EXEMPT"; echo pr > "$R/tools/merger_turn.py"; git -C "$R" commit -qam pr; PR=$(git -C "$R" rev-parse HEAD)
git -C "$R" checkout -q -b mainline "$EXEMPT"; echo x > "$R/README.md"; git -C "$R" commit -qam other
git -C "$R" merge -q --no-edit "$PR"; MG=$(git -C "$R" rev-parse HEAD)
[[ $(run "$R" "$MG") == "$NOTICE" ]] && grep -q "base $(git -C "$R" rev-parse "$MG^1" | cut -c1-12)" "$T/out" || fail "merge not compared with its first parent"
echo "ok 6 a merge commit: compared with its first parent"

# 7: a comment after the list's closing quote does not change what is read
git -C "$R" checkout -q -b comment "$EXEMPT"
python3 - "$R/tools/merger_workers.sh" <<'PYC'
import sys; p = sys.argv[1]; s = open(p).read()
i = s.index('REVIEW_TOOLS_EXEMPT="'); j = s.index('"', i + 21)
open(p, "w").write(s[:j + 1] + "   # a note" + s[j + 1:])
PYC
git -C "$R" commit -qam comment; CM=$(git -C "$R" rev-parse HEAD)
echo d > "$R/tools/merger_standby.sh"; git -C "$R" commit -qam exempt3; E3=$(git -C "$R" rev-parse HEAD)
[[ -z $(run "$R" "$E3") ]] || fail "a comment after the list broke the reading"
grep -q "not compared" "$T/out" && fail "a comment after the list: not compared"
echo "ok 7 a comment after the list's closing quote: the list still read"
# 8: the step in test.yml (merger core, right after the step that opens the shared files), run as written: nothing under
# tools/ changed: no notice and the script is not even read; a tools/ change: the notice; never a failure
python3 -I - "$REPO_ROOT/.github/workflows/test.yml" "$T/step.sh" <<'PYS' || fail "the notice step in test.yml"
import sys, yaml
J = yaml.safe_load(open(sys.argv[1]))["jobs"]
found = [(j, i) for j in J for i, s in enumerate(J[j].get("steps", [])) if ".github/review_tools_rev_notice.sh" in str(s.get("run", ""))]
assert found and [j for j, _ in found] == ["merger_core"], found
i = found[0][1]; steps = J["merger_core"]["steps"]
assert i == 2 and "sha256sum" in steps[1]["run"], i   # (after the shared files are opened)
assert "permissions" not in J["merger_core"] and len(J["batch_scope"]["steps"]) == 2
st = steps[i]
assert st.get("continue-on-error") is True and "|| true" in st["run"] and "if" not in st, st
assert set(st) == {"name", "continue-on-error", "timeout-minutes", "env", "run"}, st
open(sys.argv[2], "w").write(st["run"])
PYS
step() {  # $1 dir, $2 commit: the step's summary
  : > "$T/summary"
  (cd "$1" && GITHUB_SHA=$2 RUNNER_TEMP=$T GITHUB_STEP_SUMMARY=$T/summary bash -e "$T/step.sh" > "$T/out" 2>&1) || fail "the step failed ($2)"
  cat "$T/summary"
}
git -C "$R" checkout -q -b step "$EXEMPT"; mkdir -p "$R/.github"; cp "$SCRIPT" "$R/.github/review_tools_rev_notice.sh"
git -C "$R" add -A; git -C "$R" commit -qm script; S0=$(git -C "$R" rev-parse HEAD)
echo y > "$R/README.md"; git -C "$R" commit -qam readme; S1=$(git -C "$R" rev-parse HEAD)
rm -f "$T/notice.sh"; [[ -z $(step "$R" "$S1") && ! -e $T/notice.sh ]] || fail "step: ran for a change outside tools/"
echo z > "$R/tools/merger_turn.py"; git -C "$R" commit -qam turn2; S2=$(git -C "$R" rev-parse HEAD)
[[ $(step "$R" "$S2") == "$NOTICE" ]] || fail "step: no notice for a tools/ change"
mkdir -p "$T/empty"; [[ -z $(step "$T/empty" "$S2") ]] || fail "step: notice without a repository"
echo "ok 8 the merger core's notice step as written: skipped outside tools/, the notice for tools/, never a failure"
echo "all passed"
