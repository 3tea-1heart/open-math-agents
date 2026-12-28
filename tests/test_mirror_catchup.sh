#!/usr/bin/env bash
# tools/mirror_catchup.sh against a local bare origin (file://): steps by SHA, retries, budget, resume, refusals.
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d) || exit 1
trap 'rm -rf "$T"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REAL_GIT=$(command -v git) FX=$T
G() { "$REAL_GIT" -c user.name=t -c user.email=t@t -c init.defaultBranch=main "$@"; }

# Origin: main with 23 first-parent commits, some of them merges of a side commit (as the merger lands them).
G init -q "$T/work"
for i in $(seq 1 23); do
  if (( i % 5 == 0 )); then
    G -C "$T/work" checkout -q -b side
    echo "side $i" > "$T/work/side-$i.lean"; G -C "$T/work" add -A; G -C "$T/work" commit -q -m "side $i"
    G -C "$T/work" checkout -q main
    G -C "$T/work" merge -q --no-ff -m "merge $i" side; G -C "$T/work" branch -q -D side
  else
    echo "proof $i" > "$T/work/p-$i.lean"; G -C "$T/work" add -A; G -C "$T/work" commit -q -m "c $i"
  fi
done
G clone -q --bare "$T/work" "$T/origin.git"
G -C "$T/origin.git" config uploadpack.allowFilter true
G -C "$T/origin.git" config uploadpack.allowReachableSHA1InWant true
MAIN=$(G -C "$T/origin.git" rev-parse main)
FROM=$(G -C "$T/origin.git" rev-parse main~20)   # 20 first-parent commits behind

seed() {  # what mirror_snapshot.sh --seed leaves: a bare, complete repo whose main is the published tip
  rm -rf "$T/state"; mkdir -p "$T/state"
  G init -q --bare "$T/state/incremental.git"
  G -C "$T/state/incremental.git" fetch -q "$T/origin.git" "$1"
  G -C "$T/state/incremental.git" update-ref refs/heads/main "$1"
}
# A git that counts fetches, fails the ones listed in FAIL_FETCHES (1-based), and records argv and config.
mkdir -p "$T/bin"
cat > "$T/bin/git" <<'GIT'
#!/usr/bin/env bash
case " $* " in *' fetch '*) ;; *) exec "$REAL_GIT" "$@" ;; esac
n=$(cat "$FX/n" 2>/dev/null || echo 0); n=$((n + 1)); echo "$n" > "$FX/n"
echo "fetch $n $*" >> "$FX/calls"
grep -h extraHeader "$GIT_CONFIG_GLOBAL" >> "$FX/headers" 2>/dev/null || true
for f in ${FAIL_FETCHES:-}; do
  [[ $f == "$n" ]] && { echo 'error: RPC failed; HTTP 429 curl 22 The requested URL returned error: 429' >&2; exit 128; }
done
exec "$REAL_GIT" "$@"
GIT
cat > "$T/bin/sleep" <<'SLEEP'
#!/usr/bin/env bash
echo "sleep $*" >> "$FX/calls"
SLEEP
chmod +x "$T/bin/"*
run() {
  rm -f "$T/n" "$T/calls" "$T/headers"; RC=0
  env PATH="$T/bin:$PATH" OMA_MIRROR_STATE="$T/state" OMA_MIRROR_CATCHUP_URL="file://$T/origin.git" \
    OMA_MIRROR_ANON=1 OMA_MIRROR_CATCHUP_STEP=4 OMA_MIRROR_CATCHUP_PAUSE=8 "$@" \
    bash "$ROOT/tools/mirror_catchup.sh" > "$T/log" 2>&1 || RC=$?
}
inc() { "$REAL_GIT" -C "$T/state/incremental.git" "$@"; }

# 1. Behind by 20: one listing fetch, then 5 step fetches (every 4th first-parent commit; the 20th is main).
seed "$FROM"; run
[[ $RC == 0 ]] || fail "catch-up: $(cat "$T/log")"
[[ $(inc rev-parse main) == "$MAIN" ]] || fail 'main not reached'
[[ $(grep -c '^fetch ' "$T/calls") == 6 ]] || fail "expected 1 listing + 5 steps: $(cat "$T/calls")"
grep -q -- '--filter=tree:0' <(head -1 "$T/calls") || fail 'listing fetch is not commits-only'
[[ $(grep -c -- '--filter' "$T/calls") == 1 ]] || fail 'a step fetch was filtered'
grep -q "first-parent=20 steps=5 step=4" "$T/log" || fail "plan line: $(cat "$T/log")"
for s in 1 2 3 4 5; do grep -q "step=$s/5 tip=" "$T/log" || fail "step $s not logged"; done
expect=$(G -C "$T/origin.git" rev-list --first-parent --reverse "$FROM..$MAIN" | awk 'NR % 4 == 0')
got=$(grep -oE 'fetch [2-9] .* [0-9a-f]{40}$' "$T/calls" | grep -oE '[0-9a-f]{40}$')
[[ $got == "$expect" ]] || fail "step SHAs differ: $got"
[[ -z $(inc config --get-regexp 'remote\..*\.(promisor|partialclonefilter)') && ! -f $T/state/incremental.git/objects/info/alternates ]] || fail 'producer became filtered or borrowing'
[[ ! -f $T/state/incremental.git/shallow ]] || fail 'producer became shallow'
inc fsck --connectivity-only --no-dangling >/dev/null 2>&1 || fail 'producer is not connected'
[[ -z $(ls -d "$T/state"/catchup.* 2>/dev/null) ]] || fail 'scratch left behind'
grep -q 'result=ok' "$T/log" || fail 'no result line'

# 2. Already current: listing only, no steps.
run
[[ $RC == 0 && $(grep -c '^fetch ' "$T/calls") == 1 ]] || fail "current producer fetched steps: $(cat "$T/calls")"
grep -q 'first-parent=0 steps=0' "$T/log" || fail 'current plan line'

# 3. A refused step is retried after a pause, then the run goes on.
seed "$FROM"; run FAIL_FETCHES=3
[[ $RC == 0 && $(inc rev-parse main) == "$MAIN" ]] || fail "retry: $(cat "$T/log")"
grep -q 'step 2/5 try=1 rc=128 .*429' "$T/log" || fail 'refusal not logged'
grep -qE '^sleep (8|9|10)$' "$T/calls" || fail "pause not taken: $(cat "$T/calls")"
grep -q 'step=2/5 tip=.* tries=2' "$T/log" || fail 'tries not counted'

# 4. A step that keeps failing stops the run (exit 3: progress made) but keeps what was fetched; a rerun resumes there.
seed "$FROM"; run FAIL_FETCHES='2 3' OMA_MIRROR_CATCHUP_TRIES=2
[[ $RC == 1 && $(inc rev-parse main) == "$FROM" ]] || fail "failed first step: rc=$RC (want 1, no progress)"
seed "$FROM"; run FAIL_FETCHES='4 5 6 7' OMA_MIRROR_CATCHUP_TRIES=4
[[ $RC == 3 ]] || fail "persistent refusal after progress: rc=$RC (want 3)"
grep -q 'step 3/5 failed after 4 tries' "$T/log" || fail "give-up line: $(cat "$T/log")"
STEP2=$(G -C "$T/origin.git" rev-list --first-parent --reverse "$FROM..$MAIN" | sed -n 8p)
[[ $(inc rev-parse main) == "$STEP2" ]] || fail 'progress before the failed step was lost'
grep -c '^sleep' "$T/calls" | grep -qx 3 || fail 'expected 3 pauses for 4 tries'
run
[[ $RC == 0 && $(inc rev-parse main) == "$MAIN" ]] || fail "resume: $(cat "$T/log")"
grep -q 'first-parent=12 steps=3' "$T/log" || fail "resume plan: $(cat "$T/log")"

# 5. The budget bounds the run: no try starts with 5 s or less left, and no pause outlasts it.
seed "$FROM"; run FAIL_FETCHES='2 3 4 5' OMA_MIRROR_CATCHUP_BUDGET=12 OMA_MIRROR_CATCHUP_PAUSE=20
[[ $RC == 1 ]] || fail 'budget did not stop the run'
! grep -q '^sleep' "$T/calls" || fail 'paused past the budget'
[[ $(inc rev-parse main) == "$FROM" ]] || fail 'budget run moved main'
seed "$FROM"; run OMA_MIRROR_CATCHUP_BUDGET=5
[[ $RC == 1 && ! -f $T/calls ]] || fail 'a fetch started with 5 s or less left'
grep -q 'budget spent before list' "$T/log" || fail 'budget message'

# 6. Refusals before any fetch: no repo, older/divergent producer, a filtered or borrowing producer, a held lock, bad input.
rm -rf "$T/state"; mkdir -p "$T/state"; run
[[ $RC == 1 && ! -f $T/calls ]] || fail 'ran without a seeded repo'
grep -q 'run mirror_snapshot.sh --seed first' "$T/log" || fail 'missing-repo message'
seed "$MAIN"; G -C "$T/work" checkout -q -b fork main~3; echo x > "$T/work/x.lean"; G -C "$T/work" add -A; G -C "$T/work" commit -q -m fork
G -C "$T/state/incremental.git" fetch -q "$T/work" fork; inc update-ref refs/heads/main "$(G -C "$T/work" rev-parse fork)"
run
[[ $RC == 1 ]] && grep -q 'not behind main' "$T/log" || fail "divergent producer accepted: $(cat "$T/log")"
[[ $(grep -c '^fetch ' "$T/calls") == 1 ]] || fail 'divergent producer fetched steps'
seed "$FROM"; inc config remote.origin.promisor true; run
[[ $RC == 1 && ! -f $T/calls ]] || fail 'filtered producer accepted'
seed "$FROM"; echo /nowhere > "$T/state/incremental.git/objects/info/alternates"; run
[[ $RC == 1 && ! -f $T/calls ]] || fail 'borrowing producer accepted'
seed "$FROM"; ( exec 9> "$T/state/lock"; flock 9; run; echo "$RC" > "$T/lockrc" )
[[ $(cat "$T/lockrc") == 1 && ! -f $T/calls ]] || fail 'ran while the producer lock was held'
for bad in OMA_MIRROR_CATCHUP_STEP=0 OMA_MIRROR_CATCHUP_STEP=1x OMA_MIRROR_CATCHUP_BUDGET=-1 OMA_MIRROR_CATCHUP_TRIES=10 \
    OMA_MIRROR_CATCHUP_URL=https://github.com/other/repo OMA_MIRROR_CATCHUP_URL=http://github.com/lefttosolve2/open-math-agents; do
  seed "$FROM"; run "$bad"
  [[ $RC == 1 && ! -f $T/calls ]] || fail "accepted $bad"
done
seed "$FROM"; rm -f "$T/n" "$T/calls"; RC=0
env PATH="$T/bin:$PATH" OMA_MIRROR_STATE="$T/state" OMA_MIRROR_CATCHUP_URL="file://$T/origin.git" bash "$ROOT/tools/mirror_catchup.sh" > "$T/log" 2>&1 || RC=$?
[[ $RC == 1 && ! -f $T/calls ]] || fail 'ran anonymously without OMA_MIRROR_ANON=1'

# 7. The token reaches Git only through the private config file, scoped to the repository URL, never argv.
seed "$FROM"; run OMA_MIRROR_ANON=0 OMA_MIRROR_GITHUB_TOKEN=ghs_synthetic123
[[ $RC == 0 ]] || fail "token run: $(cat "$T/log")"
want=$(printf 'x-access-token:%s' ghs_synthetic123 | base64 | tr -d '\n')
grep -q "Authorization: Basic $want" "$T/headers" || fail 'token header missing from the private config'
! grep -q ghs_synthetic123 "$T/calls" "$T/log" || fail 'token leaked into argv or the log'
seed "$FROM"; run OMA_MIRROR_ANON=0 "OMA_MIRROR_GITHUB_TOKEN=bad token"
[[ $RC == 1 && ! -f $T/calls ]] || fail 'token with whitespace accepted'

# 8. mirror_snapshot.sh: hz1's --incremental slot is unchanged; only an explicit, valid slot widens it.
mkdir -p "$T/tbin"
printf '#!/usr/bin/env bash\necho "$*" > "%s/timeout-args"\n' "$T" > "$T/tbin/timeout"; chmod +x "$T/tbin/timeout"
PATH="$T/tbin:$PATH" bash "$ROOT/tools/mirror_snapshot.sh" --incremental >/dev/null 2>&1
[[ $(cat "$T/timeout-args") == "-k 5 890 bash "*"--incremental --within-slot" ]] || fail "default slot changed: $(cat "$T/timeout-args")"
PATH="$T/tbin:$PATH" OMA_MIRROR_INCREMENTAL_SLOT=3600 bash "$ROOT/tools/mirror_snapshot.sh" --incremental >/dev/null 2>&1
[[ $(cat "$T/timeout-args") == "-k 5 3610 bash "*"--incremental --within-slot" ]] || fail 'catch-up slot not applied'
PATH="$T/tbin:$PATH" OMA_MIRROR_INCREMENTAL_SLOT=3600 bash "$ROOT/tools/mirror_snapshot.sh" --seed >/dev/null 2>&1
[[ $(cat "$T/timeout-args") == "-k 5 10790 bash "*"--seed --within-slot" ]] || fail 'slot variable leaked into --seed'
rm -f "$T/timeout-args"
for bad in 0 5 abc 100000 '880 '; do
  rc=0; PATH="$T/tbin:$PATH" OMA_MIRROR_INCREMENTAL_SLOT="$bad" bash "$ROOT/tools/mirror_snapshot.sh" --incremental >/dev/null 2>&1 || rc=$?
  [[ $rc == 2 && ! -f $T/timeout-args ]] || fail "slot '$bad' accepted"
done

# 10. Bundle mode: one bundle from the published tip, no GitHub read; exit 4 with main at its tip.
G -C "$T/origin.git" bundle create -q "$T/ok.bundle" "$FROM..main" 2>/dev/null
SUM=$(sha256sum "$T/ok.bundle" | cut -d' ' -f1)
brun() { run OMA_MIRROR_ANON=0 OMA_MIRROR_CATCHUP_URL=https://github.com/lefttosolve2/open-math-agents "$@"; }
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN"
[[ $RC == 4 && $(inc rev-parse main) == "$MAIN" ]] || { fail "bundle: rc=$RC"; cat "$T/log" >&2; }
[[ ! -s $T/calls ]] || ! grep -q github "$T/calls" || fail 'bundle: read GitHub'
grep -q "result=bundle from=$FROM tip=$MAIN first-parent=20" "$T/log" || fail 'bundle: log line'
[[ -z $(inc for-each-ref refs/catchup) ]] || fail 'bundle: scratch ref left'
inc fsck --connectivity-only --no-dangling "$MAIN" >/dev/null 2>&1 || fail 'bundle: incomplete'
grep -q "ok.bundle" "$T/log" && fail 'bundle: URL printed'
# wrong checksum, tip not a head, prerequisite missing (older producer), a tip off main's line: nothing changes
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="${SUM//?/0}" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN"
[[ $RC == 1 && $(inc rev-parse main) == "$FROM" ]] && grep -q 'bundle sha256' "$T/log" || fail "bundle: bad sha rc=$RC"
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$(G -C "$T/origin.git" rev-parse main~1)"
[[ $RC == 1 && $(inc rev-parse main) == "$FROM" ]] && grep -q 'not a head of the bundle' "$T/log" || fail "bundle: tip not head rc=$RC"
OLDER=$(G -C "$T/origin.git" rev-parse main~22)
seed "$OLDER"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN"
[[ $RC == 1 && $(inc rev-parse main) == "$OLDER" ]] && grep -q 'bundle verify failed' "$T/log" || fail "bundle: missing prerequisite rc=$RC"
G -C "$T/work" checkout -q -b off "$FROM"; echo off > "$T/work/off.lean"; G -C "$T/work" add -A; G -C "$T/work" commit -q -m off
G -C "$T/work" bundle create -q "$T/off.bundle" "$FROM..off" 2>/dev/null; OFF=$(G -C "$T/work" rev-parse off); G -C "$T/work" checkout -q main
seed "$MAIN"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/off.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$(sha256sum "$T/off.bundle" | cut -d' ' -f1)" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$OFF"
[[ $RC == 1 && $(inc rev-parse main) == "$MAIN" ]] && grep -q 'does not descend' "$T/log" || fail "bundle: divergent rc=$RC"
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="http://example.invalid/x.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN"
[[ $RC == 1 ]] && grep -q 'must be https' "$T/log" || fail "bundle: http accepted rc=$RC"
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP=""
[[ $RC == 1 && $(inc rev-parse main) == "$FROM" ]] || fail "bundle: missing tip accepted rc=$RC"
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN" OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB=1
[[ $RC == 4 ]] || fail "bundle: small bundle under 1 MiB cap rc=$RC"
# a cap the disk cannot hold 4 times: refused before any download; a failed download never prints the URL
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/ok.bundle" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN" OMA_MIRROR_CATCHUP_BUNDLE_MAX_MB=999999
[[ $RC == 1 && $(inc rev-parse main) == "$FROM" ]] && grep -q 'under 4 x the bundle cap' "$T/log" || fail "bundle: disk check rc=$RC"
seed "$FROM"; brun OMA_MIRROR_CATCHUP_BUNDLE_URL="file://$T/none.bundle?sig=S3CR3T[1]" OMA_MIRROR_CATCHUP_BUNDLE_SHA256="$SUM" OMA_MIRROR_CATCHUP_BUNDLE_TIP="$MAIN"
[[ $RC == 1 ]] && grep -q 'could not be downloaded' "$T/log" && ! grep -q S3CR3T "$T/log" || { fail "bundle: URL leak or rc=$RC"; cat "$T/log" >&2; }

# 9. The workflow: manual only, guarded, seed -> catch-up -> --incremental, no base rebuild, read-only token.
python3 -I - "$ROOT/.github/workflows/mirror-catchup.yml" <<'PY' || fail 'workflow shape'
import sys, yaml
w = yaml.safe_load(open(sys.argv[1]))
on = w.get('on', w.get(True))
assert set(on) == {'workflow_dispatch'}, on
assert w['permissions'] == {'contents': 'read'}
assert w['concurrency']['group'] == 'mirror-base'
(job,) = w['jobs'].values()
assert job['if'].startswith("${{ github.repository == 'lefttosolve2/open-math-agents' && "), job['if']
steps = job['steps']; runs = [s.get('run', '') for s in steps]
idx = lambda k: [i for i, r in enumerate(runs) if k in r]
(seed_i,), (catch_i,) = idx('--seed'), idx('bash tools/mirror_catchup.sh')
full_i, part_i = idx('--incremental')
assert seed_i < catch_i < full_i < part_i, runs
assert steps[seed_i]['timeout-minutes'] <= 120 and steps[seed_i]['timeout-minutes'] >= 90
assert steps[catch_i]['id'] == 'catchup' and '(( rc == 0 || rc == 3 || rc == 4 ))' in runs[catch_i]
# bundle inputs reach the script through its environment only, never the script text
assert {'bundle_url', 'bundle_sha256', 'bundle_tip'} <= set(on['workflow_dispatch']['inputs'])
assert steps[catch_i]['env']['OMA_MIRROR_CATCHUP_BUNDLE_URL'] == '${{ inputs.bundle_url }}'
assert not any('inputs.' in r for r in runs), 'no input in a run script'
(tip_i,) = [i for i, st in enumerate(steps) if 'compare/$TIP...$OMA_MAIN_SHA' in st.get('run', '')]
assert tip_i < seed_i and steps[tip_i]['if'] == "${{ inputs.bundle_url != '' }}" and steps[tip_i]['env']['TIP'] == '${{ inputs.bundle_tip }}'
assert "(( most >= 36 * 1024 * 1024 ))" in ''.join(runs)
assert '[[ $CATCHUP_RC == 4 ]]' in runs[part_i] and steps[part_i]['env']['CATCHUP_RC'] == '${{ steps.catchup.outputs.rc }}'
assert steps[full_i]['if'] == "${{ steps.catchup.outputs.rc == '0' }}" and 'OMA_MIRROR_CATCHUP_PARTIAL' not in steps[full_i]['env']
assert steps[part_i]['if'] == "${{ steps.catchup.outputs.rc == '3' || steps.catchup.outputs.rc == '4' }}" and steps[part_i]['env']['OMA_MIRROR_CATCHUP_PARTIAL'] == '1'
assert runs[part_i].rstrip().endswith('exit 1'), 'a partial run must fail'
assert all(steps[i]['env']['OMA_MIRROR_CATCHUP_PUBLISH'] == '1' for i in (full_i, part_i))
assert job['timeout-minutes'] >= steps[seed_i]['timeout-minutes'] + 125 + 60 and job['timeout-minutes'] <= 360
assert not any('--base' in r or '--publish-dir' in r for r in runs)
seed = next(s for s in job['steps'] if '--seed' in s.get('run', ''))
assert 'OMA_MIRROR_GITHUB_TOKEN' not in seed.get('env', {}), 'seed must not read GitHub'
# No Git read of the repository itself (GitHub refuses those, HTTP 429): no checkout, the four files over REST at one commit.
assert not any('checkout' in s.get('uses', '') for s in steps), 'no actions/checkout'
(read_i,) = idx('contents/tools/$f?ref=$main')
assert read_i < seed_i and all(f in runs[read_i] for f in ('mirror_catchup.sh', 'mirror_snapshot.sh', 'mirror_artifact.py', 'mirror_manifest.py'))
PY

(( FAILS == 0 )) && echo 'test_mirror_catchup: ok' || { echo "test_mirror_catchup: $FAILS failure(s)" >&2; exit 1; }
