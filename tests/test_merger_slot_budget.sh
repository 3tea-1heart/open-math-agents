#!/usr/bin/env bash
# review_slot_budget (tools/merger_workers.sh): with sparse slot copies the disk holds more review slots than the
# full-copy estimate; sparse slots count at their measured size + 25%, others at a full copy, existing slots' space
# is theirs, 3 GB + three refreshing copies stay free, never above MAX_TRIAL_SLOTS; off or unreadable: no answer.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
ROOT=$(mktemp -d); trap 'rm -rf "$ROOT"' EXIT
source "$repo/tools/merger_workers.sh"
B="$ROOT/base"; mkdir -p "$B/proofs" "$B/.github"
NOW=$(date -u +%s); policy="$B/.github/merger-sparse-slots"
# du is stubbed: base 1400 MB of which proofs 600 MB, existing slots as given in SLOT_MB
du() {
  local arg last="${!#}"
  if [[ $last == "$B" ]]; then
    for arg in "$@"; do [[ $arg == "--exclude=$B/proofs" ]] && { printf '800\t%s\n' "$B"; return; }; done
    printf '1400\t%s\n' "$B"; return
  fi
  printf '%s\t%s\n' "${SLOT_MB[${last##*_}]:-0}" "$last"
}
declare -A SLOT_MB=()
MAX_TRIAL_SLOTS=56

# Fallback must return 1 without printing a slot count. A bare ! does not enforce this under set -e.
expect_no_budget() {
  local rc=0
  { review_slot_budget "$B" "$2" "$3" || rc=$?; } > "$ROOT/budget.out"
  if [[ $rc != 1 || -s $ROOT/budget.out ]]; then
    echo "$1: expected no budget and exit 1, got '$(cat "$ROOT/budget.out")' and exit $rc" >&2
    exit 1
  fi
}

echo "use 54 $(( NOW + 3600 ))" > "$policy"
# fresh runner, 51,450 MB free, full copy 1,420 MB: (800+20)*5/4 = 1,025 MB per sparse slot
# avail = 51450 - 3072 - 3*1420 = 44118 -> 43 slots (the full-copy estimate gave 34)
[[ $(review_slot_budget "$B" 51450 1420) == 43 ]]
# slots beyond the sparse limit cost a full copy: limit 10 -> 10 sparse (10,250) + 23 full (32,660) = 42,910 -> 33
echo "use 10 $(( NOW + 3600 ))" > "$policy"; [[ $(review_slot_budget "$B" 51450 1420) == 33 ]]
echo "use 54 $(( NOW + 3600 ))" > "$policy"
# existing slots' space counts as theirs (restart on a busy runner): 40 slots of 1,000 MB, 10,000 MB free
for s in $(seq 1 40); do mkdir -p "$ROOT/base_$s"; SLOT_MB[$s]=1000; done
# avail = 10000 + 40000 - 3072 - 4260 = 42668 -> 41
[[ $(review_slot_budget "$B" 10000 1420) == 41 ]]
rm -rf "$ROOT"/base_*; SLOT_MB=()
# never above MAX_TRIAL_SLOTS
[[ $(review_slot_budget "$B" 500000 1420) == 56 ]]
MAX_TRIAL_SLOTS=48; [[ $(review_slot_budget "$B" 500000 1420) == 48 ]]; MAX_TRIAL_SLOTS=56
# too little room: no answer (the full-copy estimate applies)
expect_no_budget "insufficient space" 7000 1420
# off, expired, malformed, unreadable sizes: no answer
rm "$policy"
expect_no_budget "missing policy" 51450 1420
echo "use 54 $(( NOW - 1 ))" > "$policy"
expect_no_budget "expired policy" 51450 1420
echo "use 54 $(( NOW + 3600 )) x" > "$policy"
expect_no_budget "malformed policy" 51450 1420
echo "use 54 $(( NOW + 3600 ))" > "$policy"
expect_no_budget "unknown free space" unknown 1420
expect_no_budget "no sparse savings" 51450 800     # a "sparse" copy no smaller than a full one
echo "slot budget: sparse sizes, mixed slots, existing slots, ceiling and fallbacks passed."

# A cold checkout with a real, immutable 10 MiB pack. A full copy costs 100
# MiB and a sparse copy 24 MiB before the normal per-slot growth allowance.
du() { printf '24\t%s\n' "${!#}"; }
mkdir -p "$B/.git/objects/pack"
pack=pack-1111111111111111111111111111111111111111.pack
dd if=/dev/urandom of="$B/.git/objects/pack/$pack" bs=1048576 count=10 status=none
shares="$B/.github/merger-pack-slots"
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
echo "use 48 $(( NOW + 3600 ))" > "$shares"
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
echo "use 48 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_linkable_pack_mib "$B") == 10 ]]
[[ $(review_slot_budget "$B" 5452 100) == 46 ]]
echo "use 42 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_slot_budget "$B" 5452 100) == 42 ]]
ln() { return 1; }
[[ $(review_slot_budget "$B" 5452 100) == 37 ]]
unset -f ln
expect_no_budget "pack reserve" 3200 100
# Restarted in place with 20 slots: what they hold (24 MiB each, 10 of them the shared pack) is theirs, so the count is
# the cold runner's. 22 Dec: 46 slots at a run's start, 39 after its restart, and 39 until the run ended.
for s in {1..20}; do
  mkdir -p "$ROOT/base_$s/.git/objects/pack"
  ln "$B/.git/objects/pack/$pack" "$ROOT/base_$s/.git/objects/pack/$pack"
done
echo "use 48 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_slot_budget "$B" "$(( 5452 - 20 * 14 ))" 100) == 46 ]]
rm -rf "$ROOT"/base_*
rm "$shares"
# Even after the trial expires, six old links must never be counted as six
# additional reclaimable packs on a warm restart.
for s in {1..6}; do
  mkdir -p "$ROOT/base_$s/.git/objects/pack"
  ln "$B/.git/objects/pack/$pack" "$ROOT/base_$s/.git/objects/pack/$pack"
done
[[ $(review_slot_budget "$B" 4300 100) == 18 ]]
echo "slot budget: observed links, independent limits, reserve, failed links and warm restart passed."

# Cold runner at production scale. Price 1920 MiB of sparse data, of
# which 960 is immutable. 960 private + 256 growth costs 1216 vs 1440.
rm -rf "$ROOT"/base_*
du() { printf '1900\t%s\n' "${!#}"; }
review_linkable_pack_mib() { echo 960; }
echo "use 54 $(( NOW + 3600 )) budget" > "$shares"
[[ $(review_slot_budget "$B" 83194 5557) == 51 ]]
# Exactly 50 prices must fit after the three full copies, 3 GiB and retired pack.
boundary=$(( 3072 + 3 * 5557 + 960 + 50 * 1216 ))
[[ $(review_slot_budget "$B" "$boundary" 5557) == 50 ]]
[[ $(review_slot_budget "$B" "$(( boundary - 1 ))" 5557) == 49 ]]
# A larger private tree still gets the full 25 percent growth allowance.
review_linkable_pack_mib() { echo 640; }
[[ $(review_slot_budget "$B" 83194 5557) == 39 ]]
# Inconsistent du and pack measurements cannot authorize extra slots.
review_linkable_pack_mib() { echo 2300; }
[[ $(review_slot_budget "$B" 83194 5557) == 26 ]]
review_linkable_pack_mib() { return 1; }
[[ $(review_slot_budget "$B" 83194 5557) == 26 ]]
# merger-sparse-reserve: the three refreshing copies are priced as sparse ones, and no slot beyond the sparse limit is
# promised. 22 Dec's sizes: a 7,181 MB copy of main, 34 GB free.
review_linkable_pack_mib() { echo 960; }
[[ $(review_slot_budget "$B" 34000 7181) == 6 ]]
echo on > "$B/.github/merger-sparse-reserve"
boundary=$(( 3072 + 3 * 2400 + 960 + 20 * 1216 ))
[[ $(review_slot_budget "$B" "$boundary" 7181) == 20 ]]
[[ $(review_slot_budget "$B" "$(( boundary - 1 ))" 7181) == 19 ]]
[[ $(review_slot_budget "$B" 500000 7181) == 54 ]]
echo "use 40 $(( NOW + 3600 ))" > "$policy"; [[ $(review_slot_budget "$B" 500000 7181) == 40 ]]
rm "$B/.github/merger-sparse-reserve"; [[ $(review_slot_budget "$B" 500000 7181) == 56 ]]
echo "slot budget: shared pack growth, cold reserve boundary and link failure passed."

# merger-shared-reserve, at 28 Dec's sizes: a 13,970 MB copy of main, 3,918 without proofs/, a 2,330 MB pack. A sparse
# copy's price is 4,922, a slot's with the shared pack 2,010 (its own files, 1,608, and what they may grow by).
du() { printf '3918\t%s\n' "${!#}"; }
review_linkable_pack_mib() { echo 2330; }
echo "use 54 $(( NOW + 3600 ))" > "$policy"; echo on > "$B/.github/merger-sparse-reserve"
shared="$B/.github/merger-shared-reserve"
slots() { review_slot_budget "$B" "$1" "${2:-13970}"; }
# (the boundary where the disk at its fullest decides: 3 GB, one copy's price, main's copy of $2 MB, two packs, the writer's)
fullest() { echo $(( 3072 + 4922 + $2 + 2 * 2330 + ${3:-4922} + $1 * 2010 )); }
[[ $(slots 80300) == 29 && $(slots 88300) == 33 ]]
for what in "" "use $(( NOW - 1 ))" "use $(( NOW + 3600 )) x" on "use soon"; do
  printf '%s\n' "$what" > "$shared"
  [[ $(slots 80300) == 29 && $(slots 88300) == 33 ]] || { echo "shared reserve: '$what' is on" >&2; exit 1; }
done
echo "use $(( NOW + 3600 ))" > "$shared"
# Main's copy is too large at these sizes: room for its hourly copy is all there is, so no slot is added (30 and 35 when
# a slot was counted there without what it may grow by, on a disk whose lowest that day was 9.5 GB).
[[ $(slots 80300) == 29 && $(slots 88300) == 33 ]] || { echo "shared reserve: $(slots 80300) and $(slots 88300) slots, not 29 and 33" >&2; exit 1; }
# A smaller copy of main (6,000 MB), the writer's checkout there already (its room is not kept twice): the fullest disk
# decides, each slot at its full price.
mkdir "$ROOT/writer-sparse"
for n in 30 35; do
  [[ $(slots "$(fullest $n 6000 0)" 6000) == "$n" && $(slots "$(( $(fullest $n 6000 0) - 1 ))" 6000) == $(( n - 1 )) ]] || { echo "shared reserve: not $n slots at its boundary" >&2; exit 1; }
done
# (the writer's checkout not there: its room is kept, and the count is the one without the switch)
rmdir "$ROOT/writer-sparse"; [[ $(slots "$(fullest 30 6000 0)" 6000) == $(( ($(fullest 30 6000 0) - 3072 - 3 * 4922 - 2330) / 2010 )) ]]
# Enough disk for main's copy whatever the count (a small pack, a small full copy): the three copies at the slots' price
# decide. A slot is 4,297 then: 4,922 less the 500 MB pack and a quarter of it.
mkdir "$ROOT/writer-sparse"; review_linkable_pack_mib() { echo 500; }
boundary=$(( 3072 + 3 * 4297 + 500 + 20 * 4297 ))
[[ $(slots "$boundary" 4950) == 20 && $(slots "$(( boundary - 1 ))" 4950) == 19 ]]
rmdir "$ROOT/writer-sparse"; review_linkable_pack_mib() { echo 2330; }
# Never fewer slots than without the switch, on any disk, and the limits still hold.
for free in $(seq 20000 3700 160000); do for whole in 13970 6000; do
  with=$(slots "$free" "$whole" || echo 0); mv "$shared" "$shared.off"; without=$(slots "$free" "$whole" || echo 0); mv "$shared.off" "$shared"
  (( with >= without && with <= 54 )) || { echo "shared reserve: $free MB free, $with slots with it and $without without" >&2; exit 1; }
done; done
[[ $(slots 500000) == 54 ]]
echo "use 32 $(( NOW + 3600 )) budget" > "$shares"; [[ $(slots 88300) == 32 ]]
# Without shared packs nothing changes: the copies are not smaller than their price.
rm "$shares"; with=$(slots 88300); rm "$shared"; [[ $(slots 88300) == "$with" ]]
echo "slot budget: shared reserve, the disk at its fullest and its switch passed."
