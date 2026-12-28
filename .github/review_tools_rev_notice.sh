#!/usr/bin/env bash
# A notice, never a failure: does this change refresh every review slot? The merger copies its checkout into each slot
# again when review_tools_rev (tools/merger_workers.sh) changes: a digest of tools/ without the files listed in
# REVIEW_TOOLS_EXEMPT. That list and the function are read from tools/merger_workers.sh of the commit under test (no copy
# here), and the merger's own fallback is kept (merger_loop.sh: the tools folder's id when the function gives nothing).
# (Kept in .github/, not tools/: a change to this script must not move review_tools_rev itself.)
#   review_tools_rev_notice.sh [HEAD [BASE]]    in a repository; HEAD defaults to $GITHUB_SHA, else HEAD; BASE to HEAD's
#                                               first parent (a pull request's merge: main as GitHub merged it; a push: HEAD^)
# The base's tools folder comes from the repository when it is there, else from the REST API (GH_TOKEN, GITHUB_REPOSITORY,
# four requests through gh), rebuilt into a scratch repository and checked against GitHub's own folder id.
# Writes one line to $GITHUB_STEP_SUMMARY (or standard output) when the two digests differ. Always exits 0.
set -uo pipefail
export GIT_NO_LAZY_FETCH=1 GIT_TERMINAL_PROMPT=0   # (a missing folder is read from the API, never fetched by Git itself)

main() {
  local head=${1:-${GITHUB_SHA:-HEAD}} base=${2:-} code tmp a b
  head=$(git rev-parse --verify -q "$head^{commit}") || { echo "review tools notice: no commit $head"; return 0; }
  if [[ -z $base ]]; then
    base=$(git cat-file commit "$head" 2>/dev/null | sed '/^$/,$d' | sed -n 's/^parent //p' | head -n 1)
    [[ $base =~ ^[0-9a-f]{40}$ ]] || { echo "review tools notice: $head has no parent: nothing to compare"; return 0; }
  fi
  # REVIEW_TOOLS_EXEMPT="..." (to its closing quote) and review_tools_rev() { ... } (to the first line "}"), as written
  # (the list ends at the first line with a second double quote; whatever follows it on that line is dropped)
  code=$(git show "$head:tools/merger_workers.sh" 2>/dev/null | awk '
    /^REVIEW_TOOLS_EXEMPT="/ && !e && !done { e = 1; first = 1 }
    e { line = first ? substr($0, 22) : $0; first = 0; i = index(line, "\"")
        if (i) { print substr($0, 1, length($0) - length(line) + i); e = 0; done = 1 } else print; next }
    /^review_tools_rev\(\) \{/ { f = 1 }
    f { print; if (/^\}$/) f = 0 }')
  REVIEW_TOOLS_EXEMPT=""
  eval "$code" 2>/dev/null && [[ -n $REVIEW_TOOLS_EXEMPT && $REVIEW_TOOLS_EXEMPT != *'review_tools_rev'* ]] &&
    declare -F review_tools_rev > /dev/null || {
    echo "review tools notice: REVIEW_TOOLS_EXEMPT or review_tools_rev not read from tools/merger_workers.sh: not compared"; return 0; }
  tmp=$(mktemp -d) || return 0
  a=$(rev_of "$head" "$tmp/head") && b=$(rev_of "$base" "$tmp/base") || {
    echo "review tools notice: the base's tools folder could not be read: not compared"; rm -rf "$tmp"; return 0; }
  rm -rf "$tmp"
  echo "review tools notice: review_tools_rev ${b:0:12} (base ${base:0:12}) -> ${a:0:12} (head ${head:0:12})"
  if [[ $a != "$b" ]]; then
    echo "This change refreshes every review slot (review_tools_rev changes): merge it at a hand-over." >> "${GITHUB_STEP_SUMMARY:-/dev/stdout}"
  fi
}

# rev_of COMMIT DIR: the merger's TOOLS_REV for that commit (merger_loop.sh), from a scratch repository in DIR whose HEAD
# holds only the commit's tools folder (and its .github/merger-full-tools-refresh, which review_tools_rev looks for)
rev_of() {
  local commit=$1 dir=$2 tools refresh=0
  git init -q "$dir" || return 1
  git rev-parse --git-path objects > /dev/null && echo "$(cd "$(git rev-parse --git-path objects)" && pwd)" > "$dir/.git/objects/info/alternates"
  if tools=$(git rev-parse -q --verify "$commit:tools" 2>/dev/null) && git ls-tree -r "$tools" > /dev/null 2>&1; then
    # (the folder only: a blobless copy of the base has the name without its content)
    [[ -n $(git ls-tree --full-tree "$commit" -- .github/merger-full-tools-refresh 2>/dev/null) ]] && refresh=1
  else
    tools=$(api_tools "$commit" "$dir") || return 1
    [[ -e $dir/refresh ]] && refresh=1
  fi
  [[ $tools =~ ^[0-9a-f]{40}$ ]] || return 1
  local root c
  root=$(printf '040000 tree %s\ttools\n' "$tools" | git -C "$dir" mktree --missing) || return 1
  c=$(GIT_AUTHOR_NAME=n GIT_AUTHOR_EMAIL=n@n GIT_COMMITTER_NAME=n GIT_COMMITTER_EMAIL=n@n \
      git -C "$dir" commit-tree "$root" -m tools < /dev/null) || return 1
  git -C "$dir" update-ref --no-deref HEAD "$c" || return 1
  if (( refresh )); then mkdir -p "$dir/.github" && : > "$dir/.github/merger-full-tools-refresh"; fi
  review_tools_rev "$dir" || git -C "$dir" rev-parse HEAD:tools 2>/dev/null
}

api() { gh api "$@" 2>/dev/null; }

# api_tools COMMIT DIR: the commit's tools folder from the REST API, every subfolder rebuilt in DIR's repository with
# git mktree (contents not needed: --missing); each rebuilt folder must have GitHub's id. Prints the tools folder's id.
api_tools() {
  local commit=$1 dir=$2 repo=${GITHUB_REPOSITORY:-} root tools gh_dir json
  [[ -n $repo ]] && command -v gh > /dev/null && command -v jq > /dev/null || return 1
  root=$(api "repos/$repo/git/commits/$commit" --jq .tree.sha) && [[ $root =~ ^[0-9a-f]{40}$ ]] || return 1
  json=$(api "repos/$repo/git/trees/$root") || return 1
  tools=$(jq -r '.tree[] | select(.path == "tools" and .type == "tree") | .sha' <<< "$json") && [[ $tools =~ ^[0-9a-f]{40}$ ]] || return 1
  gh_dir=$(jq -r '.tree[] | select(.path == ".github" and .type == "tree") | .sha' <<< "$json")
  if [[ $gh_dir =~ ^[0-9a-f]{40}$ ]]; then
    json=$(api "repos/$repo/git/trees/$gh_dir") || return 1
    [[ -z $(jq -r '.tree[] | select(.path == "merger-full-tools-refresh") | .path' <<< "$json") ]] || : > "$dir/refresh"
  fi
  json=$(api "repos/$repo/git/trees/$tools?recursive=1") || return 1
  [[ $(jq -r .truncated <<< "$json") == false ]] || return 1
  local -A kids=() want=()
  local path mode type sha d name built
  want[.]=$tools
  while IFS=$'\t' read -r path mode type sha; do
    [[ $path == */* ]] && d=${path%/*} || d=.
    name=${path##*/}
    kids[$d]+="$mode $type $sha"$'\t'"$name"$'\n'
    [[ $type != tree ]] || want[$path]=$sha
  done < <(jq -r '.tree[] | [.path, .mode, .type, .sha] | @tsv' <<< "$json")
  # deepest folders first; each must come out with GitHub's id
  while IFS= read -r d; do
    built=$(printf '%s' "${kids[$d]:-}" | git -C "$dir" mktree --missing) || return 1
    [[ $built == "${want[$d]}" ]] || return 1
  done < <(for d in "${!want[@]}"; do n=${d//[!\/]/}; [[ $d == . ]] && n=-1 || n=${#n}; echo "$n $d"; done | sort -rn | cut -d' ' -f2-)
  echo "$tools"
}

main "$@" || :
exit 0
