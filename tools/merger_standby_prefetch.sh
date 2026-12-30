# Standby prefetch (switch .github/merger-standby-prefetch, "use <expiry>", a 10-digit Unix time; no file, anything
# else or a past expiry: off, and the standby and the takeover do exactly what they did before).
# A new merger job waits on standby until the running merger ends, then reads main (refresh) and the saved state
# (state_load: a depth-1 fetch of merger-state) from GitHub. 27 Dec 21:19Z: 4.6 min from the takeover to the restored
# state, with six 429s on those reads. On standby the runner is idle, so this reads main and merger-state every
# MERGER_STANDBY_PREFETCH_EVERY (300) seconds into a private bare repository, standby-prefetch/ (base/'s objects
# borrowed through an alternate, base/ itself never written: the standby slot copies copy it meanwhile).
# Nothing read here is trusted at the takeover. There, one more read of both refs into standby-prefetch/ fetches only
# what changed since the last one; then
#   - main: refresh() takes it from standby-prefetch/ (its MAIN_PREFETCHED path, the dispatcher's own background read),
#     stamped with the time that last read began, after GitHub's API has named the live main as before;
#   - merger-state: it becomes refs/oma/standby-state in base/, only so that state_load's own fetch from GitHub, which
#     is unchanged and always reads the live branch, has those objects as a "have" and receives only what changed. A
#     checkpoint the old merger saved after the prefetch (it always saves one at its end) is read then, as today. The
#     ref is deleted after state_load.
# The durable writer's restore inputs (configure_durable_writer's ls-remote of merger-writer-owner, writer_admission.py
# restore's store reads and journal files) are not read here: each is a live read the takeover must make after the old
# merger has stopped writing, so a copy read on standby would have to be read again anyway.
# Any failure (a read on standby, the takeover's read, the local copy into base/): standby-prefetch/ and the ref are
# removed and the takeover reads main and the state from GitHub exactly as before. Nothing here writes to main, to
# merger-state or to the store: only fetches into standby-prefetch/, and at the takeover one local fetch into base/.
# Also while on: the standby looks for the end of the running merger every 15 s instead of 60 once it is due within
# 300 s, until 300 s past it (one Actions API list call each: at most 40 a hand-over).
STANDBY_PF_PID="" STANDBY_PF_LAST=0 STANDBY_MAIN_DIR="" STANDBY_MAIN_AT=0 STANDBY_STATE_REF=""

standby_prefetch_on() {  # $1 root, $2 now: 0 while the switch is on
  local mode="" expiry="" extra=""
  { read -r mode expiry extra < "$1/base/.github/merger-standby-prefetch"; } 2>/dev/null || [[ -n $mode ]] || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] && (( $2 < expiry ))
}

standby_prefetch_nap() {  # $1 root, $2 seconds left (the standby's estimate): how long the standby sleeps
  # (only near the expected end: an old merger still draining long past it is looked for every 60 s again)
  if standby_prefetch_on "$1" "$(date -u +%s)" && [[ $2 =~ ^-?[0-9]+$ ]] && (( $2 < 300 && $2 > -300 )); then echo 15; else echo 60; fi
}

standby_prefetch_fetch() {  # $1 root, $2 the prefetch repository, $3 time limit (s): one read of main and merger-state
  local root=$1 dir=$2 limit=$3 head objects config shallow url
  head=$(git -C "$root/base" rev-parse --verify 'HEAD^{commit}') &&
    objects=$(git -C "$root/base" rev-parse --path-format=absolute --git-path objects) &&
    config=$(git -C "$root/base" rev-parse --path-format=absolute --git-path config) &&
    shallow=$(git -C "$root/base" rev-parse --path-format=absolute --git-path shallow) &&
    url=$(git -C "$root/base" config --get remote.origin.url) || return 1
  if [[ ! -d $dir/objects ]]; then
    # as main_prefetch_fetch (merger_loop.sh): all of base's cuts, and base's refs not read through the alternate; made
    # aside and moved in whole, so a read stopped half-way never leaves a repository without its alternate
    rm -rf -- "$dir" "$dir.new"
    { git init -q --bare "$dir.new" && printf '%s\n' "$objects" > "$dir.new/objects/info/alternates" &&
      { cat "$shallow" 2>/dev/null; printf '%s\n' "$head"; } | sort -u > "$dir.new/shallow" &&
      git --git-dir="$dir.new" update-ref refs/heads/have "$head" && mv -T "$dir.new" "$dir"; } || { rm -rf -- "$dir.new"; return 1; }
  fi
  # (the included checkout config carries the checkout's credentials and sets core.bare=false: as main_prefetch_fetch)
  timeout -k 10 "$limit" git --git-dir="$dir" -c include.path="$config" -c core.bare=true -c gc.auto=0 \
    -c core.alternateRefsCommand=true fetch -q --no-tags --no-write-fetch-head --depth 1 "$url" \
    +refs/heads/main:refs/heads/main +refs/heads/merger-state:refs/heads/merger-state
}

standby_prefetch_tree() {  # $1 pid: it and all its descendants, one a line
  ps -e -o pid=,ppid= 2>/dev/null | awk -v root="$1" '
    { pid[NR] = $1; parent[NR] = $2 }
    END { keep[root] = 1
      do { added = 0; for (i = 1; i <= NR; i++) if (!(pid[i] in keep) && (parent[i] in keep)) { keep[pid[i]] = 1; added = 1 } } while (added)
      for (p in keep) print p }'
}

standby_prefetch_tick() {  # $1 root, $2 now: from the standby loop; starts a background read when one is due
  local dir=$1/standby-prefetch every=${MERGER_STANDBY_PREFETCH_EVERY:-300}
  standby_prefetch_on "$1" "$2" || return 0
  [[ $every =~ ^[1-9][0-9]{1,4}$ ]] || every=300
  if [[ -n $STANDBY_PF_PID ]]; then
    kill -0 "$STANDBY_PF_PID" 2>/dev/null && return 0
    wait "$STANDBY_PF_PID" 2>/dev/null && echo "merger: standby prefetch: main and the saved state read" ||
      echo "merger: standby prefetch: read failed (the takeover reads from GitHub as before if the next one fails too)"
    STANDBY_PF_PID=""
  fi
  (( $2 - STANDBY_PF_LAST >= 10#$every )) || return 0
  STANDBY_PF_LAST=$2
  standby_prefetch_fetch "$1" "$dir" 120 > /dev/null 2>&1 & STANDBY_PF_PID=$!
}

standby_prefetch_drop() {  # $1 root, $2 why: back to the takeover's own reads
  rm -rf -- "$1/standby-prefetch" "$1/standby-prefetch.new"
  git -C "$1/base" update-ref -d refs/oma/standby-state 2>/dev/null || :
  STANDBY_MAIN_DIR="" STANDBY_MAIN_AT=0 STANDBY_STATE_REF=""
  [[ -z ${2:-} ]] || echo "merger: standby prefetch: $2; main and the saved state are read from GitHub as before"
}

standby_prefetch_stop() {  # $1 root: a read still running is stopped and its lock files go; 1 if it could not be stopped
  local dir=$1/standby-prefetch pid t p=0
  local -a tree=()
  [[ -n $STANDBY_PF_PID ]] || return 0
  mapfile -t tree < <(standby_prefetch_tree "$STANDBY_PF_PID")
  kill -TERM "${tree[@]}" 2>/dev/null || :
  for (( t = 0; t < 25; t++ )); do
    p=0; for pid in "${tree[@]}"; do [[ $(ps -o stat= -p "$pid" 2>/dev/null) == [^Z]* ]] && { p=1; break; }; done
    (( p )) || break; sleep 0.2
  done
  (( ! p )) || kill -KILL "${tree[@]}" 2>/dev/null || :
  for (( t = 0; t < 25; t++ )); do
    p=0; for pid in "${tree[@]}"; do [[ $(ps -o stat= -p "$pid" 2>/dev/null) == [^Z]* ]] && { p=1; break; }; done
    (( p )) || break; sleep 0.2
  done
  # (reaped only once it has ended: a process stuck in uninterruptible I/O must not hold the takeover)
  [[ $(ps -o stat= -p "$STANDBY_PF_PID" 2>/dev/null) == [^Z]* ]] || wait "$STANDBY_PF_PID" 2>/dev/null || :
  STANDBY_PF_PID=""
  (( ! p )) || return 1
  rm -f -- "$dir/shallow.lock" "$dir/packed-refs.lock" "$dir"/refs/heads/*.lock
}

standby_prefetch_abandon() {  # $1 root: the job leaves from standby (another merger runs): nothing kept
  [[ -n $STANDBY_PF_PID || -d $1/standby-prefetch ]] || return 0
  standby_prefetch_stop "$1" || :
  rm -rf -- "$1/standby-prefetch" "$1/standby-prefetch.new"
}

standby_prefetch_takeover() {  # $1 root: after the standby loop; on success sets STANDBY_MAIN_DIR for the first refresh
  local root=$1 dir=$1/standby-prefetch at
  [[ -n $STANDBY_PF_PID || -d $dir ]] || return 0   # (off, or never read: nothing to do, nothing touched)
  standby_prefetch_stop "$root" || { standby_prefetch_drop "$root" "a read on standby could not be stopped"; return 0; }
  [[ -d $dir/objects ]] || { standby_prefetch_drop "$root"; return 0; }
  standby_prefetch_on "$root" "$(date -u +%s)" || { standby_prefetch_drop "$root"; return 0; }
  at=$(date -u +%s)
  if ! standby_prefetch_fetch "$root" "$dir" 90 > /dev/null 2>&1; then
    standby_prefetch_drop "$root" "the takeover's read failed"; return 0
  fi
  if ! timeout -k 10 60 git -C "$root/base" fetch -q --no-tags --no-write-fetch-head --depth 1 "file://$dir" \
       +refs/heads/merger-state:refs/oma/standby-state > /dev/null 2>&1; then
    standby_prefetch_drop "$root" "the saved state could not be copied into base"; return 0
  fi
  STANDBY_MAIN_DIR=$dir STANDBY_MAIN_AT=$at STANDBY_STATE_REF=1
  echo "merger: standby prefetch: main and the saved state read again at the takeover in $(( $(date -u +%s) - at ))s (only what changed)"
}
