#!/usr/bin/env bash
# .github/merger-failed-clock "on": after a group push that failed with main confirmed unmoved, the next turn counts from
# the start of that push (tools/git_merge.sh failed_push_clock). Real tools/git_merge.sh and tools/merger_spacing.sh on
# local repositories; only the floor of 91 s in the fixture's copy of merger_spacing.sh is cut to 2 s.
# on: the group is built and pushed again after the gap, once. off, expired, malformed: the clock stays at start + 160 s.
# late: the "failed" push lands after the checks, before the next build. during: it lands just before the next push.
# In both the file is on main exactly once.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
if [[ -z ${CASE:-} ]]; then
  for c in on off expired malformed late during; do CASE=$c bash "$0"; done; exit
fi
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset OMA_MERGE_ALONE || :
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  [[ \$a == push ]] || continue
  if [[ ! -e "$fixture/failed" ]]; then
    date +%s > "$fixture/failed"
    if [[ $CASE == late ]]; then
      ( sleep 16; "$real_git" "\$@" > "$fixture/late.log" 2>&1; echo \$? > "$fixture/late.rc" ) > /dev/null 2>&1 7>&- 8>&- 9>&- < /dev/null &
    elif [[ $CASE == during ]]; then
      printf '%s\n' "\$PWD" > "$fixture/cwd"; printf '%s\0' "\$@" > "$fixture/argv"
    fi
    echo " ! [remote rejected] HEAD -> main (fatal error in commit_refs)" >&2
    echo "error: failed to push some refs to 'https://github.com/o/r'" >&2
    exit 1
  fi
  date +%s >> "$fixture/pushes"
  if [[ $CASE == during && ! -e "$fixture/late.rc" ]]; then
    mapfile -d '' -t old < "$fixture/argv"
    ( cd "\$(cat "$fixture/cwd")" && "$real_git" "\${old[@]}" > "$fixture/late.log" 2>&1; echo \$? > "$fixture/late.rc" )
  fi
  break
done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"
git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
sed -e 's/gap > 91 ? gap : 91/gap > 2 ? gap : 2/' -e 's/last + 91/last + 2/g' "$here/tools/merger_spacing.sh" > "$fixture/seed/tools/merger_spacing.sh"
! grep -qE '(last \+|\?|:) 91' "$fixture/seed/tools/merger_spacing.sh" || { echo "the fixture's floor was not cut" >&2; exit 1; }
gap=20; [[ $CASE != late ]] || gap=40
echo "$gap" > "$fixture/seed/.github/merger-push-gap"
now=$(date +%s)
case $CASE in
  off) ;;
  expired) echo "on $((now - 5))" > "$fixture/seed/.github/merger-failed-clock" ;;
  malformed) echo "on 12" > "$fixture/seed/.github/merger-failed-clock" ;;
  *) echo "on $((now + 600))" > "$fixture/seed/.github/merger-failed-clock" ;;
esac
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git -C "$fixture/seed" checkout -q -b pr11 main
echo "theorem t11 : True := trivial" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p11
git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/11/head"
mkdir -p "$fixture/work_1"
git clone -q "file://$fixture/origin.git" "$fixture/work_1/base"
: > "$fixture/work_1/merger_out.txt"
echo "$((now - 500))" > "$fixture/clock"
head=$(git -C "$fixture/seed" rev-parse pr11)
limit=100; case $CASE in off|expired|malformed) limit=35 ;; esac
rc=0
( cd "$fixture/work_1" && exec env PATH="$fixture/bin:$PATH" GITHUB_WORKSPACE="$fixture/work_1" OMA_WRITER_SPACING=1 \
    OMA_WRITER_CLOCK="$fixture/clock" REPO=o/r PR=11 HEAD_SHA=$head FPATH=proofs/p11.lean MODE=new TITLE=p11 \
    timeout -k 2 "$limit" bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.log" ) || rc=$?
bad() { echo "test_git_merge_failed_clock ($CASE): $*" >&2; cat "$fixture/gm.log" "$fixture/work_1/merger_out.txt" >&2; exit 1; }
[[ -e $fixture/failed ]] || bad "the failure was not staged"
grep -q 'group push failed: rc=1 kind=commit-refs main=unmoved requests=1' "$fixture/work_1/merger_out.txt" || bad "no unmoved failure logged"
failed=$(cat "$fixture/failed"); read -r stamp < "$fixture/clock"
landed=$(git --git-dir="$fixture/origin.git" log --format=%H main -- proofs/p11.lean | wc -l)
said="the next turn counts from this push's start, 160 s earlier"
case $CASE in
  off|expired|malformed)
    ! grep -q "$said" "$fixture/gm.log" || bad "the clock was moved"
    [[ ! -e $fixture/pushes && $landed == 0 ]] || bad "pushed before the old turn"
    (( stamp >= failed + 158 && stamp <= failed + 160 )) || bad "clock $stamp is not the failed push's own stamp ($failed)" ;;
  on)
    grep -q "$said" "$fixture/gm.log" || bad "the clock was not moved"
    [[ $rc == 0 && $landed == 1 ]] || bad "rc=$rc landed=$landed"
    read -r again < "$fixture/pushes"
    (( again >= failed + gap - 1 && again <= failed + gap + 25 )) || bad "second push $((again - failed)) s after the first" ;;
  late|during)
    grep -q "$said" "$fixture/gm.log" || bad "the clock was not moved"
    [[ -e $fixture/late.rc && $(cat "$fixture/late.rc") == 0 ]] || bad "the late landing was not staged"
    [[ $landed == 1 ]] || bad "the file landed $landed times"
    [[ $(git --git-dir="$fixture/origin.git" rev-list --count --merges main) == 1 ]] || bad "merged more than once"
    [[ $rc == 0 || $rc == 2 || $rc == 3 ]] || bad "rc=$rc" ;;
esac
echo "test_git_merge_failed_clock ($CASE): ok (rc=$rc)"
