#!/usr/bin/env python3
"""Say whether two or more files of a pull request would be in Git's list, proven over REST against one read of main.

28 Dec: while GitHub refuses Git reads, verdict_one.sh lists a pull request's files through the REST API. That list
compares the head with the pull request's merge base, not today's main, so with two or more files the review ends
"file list read through the REST API (merge base, not main): no verdict, retried later" for as long as Git reads are
refused. Measured (merger-state vlog, 00:54-01:07Z 28 Dec): 45 of 47 such pull requests were real multi-file pull
requests (a proof with its statement, several proofs) none of whose files main has: Git's list rejects them ("must add
exactly one file"), the REST list only cannot prove it.

This proves it, or says nothing. Main's ref is read ONCE (M); the head is compared with M (compare/M...HEAD: files
against the merge base of M and the head, the base Git's merge uses). A file that list shows "added" is not in that
merge base; when M's own trees (read at M, each answer 200 and not truncated) prove M has no entry at its path either,
the merge adds it, so it is in Git's list. Two or more such files: Git's list rejects the pull request for its file
count, so the REST list may too. Only "added" files count (a modified file can merge to main's bytes: never counted);
a 404, a failed or truncated read, a path that is there, or anything unexpected leaves the file uncounted. Nothing is
dropped, no status is changed, the list is never rewritten: this only ever leads to that rejection, never to an
accept or a landing.

Usage: rest_landed.py FILES_JSON HEAD_SHA REPO
Prints "rest landed: checked against main: N files are new to main (...)" (verdict_one.sh then decides on the list
as on a Git list) or "rest landed: kept (...)". Never fails the review. At most OMA_REST_LANDED_READS (default 16)
REST reads; a list (either) of 30 or more files is left alone.
"""
import json
import os
import re
import subprocess
import sys

HEX40 = re.compile(r"[0-9a-f]{40}")


class Unknown(Exception):
    pass


class Reader:
    def __init__(self, repo, budget):
        self.repo, self.budget, self.reads, self.trees = repo, budget, 0, {}

    def get(self, path, jq):
        if self.reads >= self.budget:
            raise Unknown("read budget spent")
        self.reads += 1
        try:
            out = subprocess.run(["gh", "api", f"repos/{self.repo}/{path}", "--jq", jq], capture_output=True, timeout=30)
        except (OSError, subprocess.SubprocessError):
            raise Unknown("read failed")
        if out.returncode != 0:
            raise Unknown("read failed")
        return out.stdout.decode()

    def tree(self, sha):
        """M's tree sha: {name: (type, sha)}, only from a whole (200, not truncated) answer."""
        if sha not in self.trees:
            try:
                t = json.loads(self.get(f"git/trees/{sha}", '{truncated: .truncated, sha: .sha, tree: [.tree[] | [.path, .type, .sha]]}'))
            except ValueError:
                raise Unknown("tree unreadable")
            if t.get("truncated") is not False or t.get("sha") != sha or not isinstance(t.get("tree"), list):
                raise Unknown("tree not whole")
            self.trees[sha] = {e[0]: (e[1], e[2]) for e in t["tree"]}
        return self.trees[sha]

    def absent(self, root, path):
        """True only when M's trees prove there is no entry at path."""
        sha = root
        parts = path.split("/")
        for i, name in enumerate(parts):
            entry = self.tree(sha).get(name)
            if entry is None:
                return True
            if i == len(parts) - 1:
                return False
            kind, sha = entry
            if kind != "tree" or not HEX40.fullmatch(sha):
                return False
        return False


def kept(why):
    print(f"rest landed: kept ({why})")


def main():
    files_json, head, repo = sys.argv[1:4]
    try:
        files = json.load(open(files_json))
    except (OSError, ValueError):
        return kept("file list unreadable")
    if not isinstance(files, list) or len(files) < 2:
        return kept("fewer than two files")
    if len(files) >= 30:
        return kept("a full page of files")
    if not HEX40.fullmatch(head) or not all(isinstance(f, dict) and str(f.get("contents_url", "")).endswith("?ref=" + head) for f in files):
        return kept("list of another head")
    try:
        budget = int(os.environ.get("OMA_REST_LANDED_READS", "16") or 0)
    except ValueError:
        budget = 16
    r = Reader(repo, budget)
    new = []
    try:
        main_sha = r.get("git/ref/heads/main", ".object.sha").strip()
        if not HEX40.fullmatch(main_sha):
            raise Unknown("main unread")
        try:
            cmp = json.loads(r.get(f"compare/{main_sha}...{head}",
                                   '{base: .merge_base_commit.sha, n: (.files | length), files: [.files[] | [.filename, .status]]}'))
        except ValueError:
            raise Unknown("compare unreadable")
        if not HEX40.fullmatch(str(cmp.get("base") or "")) or not isinstance(cmp.get("files"), list) or cmp.get("n") != len(cmp["files"]):
            raise Unknown("compare not whole")
        if len(cmp["files"]) >= 30:
            raise Unknown("compare lists 30 or more files")
        added = [f[0] for f in cmp["files"] if isinstance(f, list) and len(f) == 2 and f[1] == "added" and isinstance(f[0], str) and f[0]]
        if len(added) < 2:
            raise Unknown(f"{len(added)} files added against main")
        root = r.get(f"git/commits/{main_sha}", ".tree.sha").strip()
        if not HEX40.fullmatch(root):
            raise Unknown("main's tree unread")
        for path in added:
            if len(new) >= 2:
                break
            try:
                if r.absent(root, path):
                    new.append(path)
            except Unknown:
                if r.reads >= r.budget:
                    break
                continue   # (this file stays uncounted)
    except Unknown as e:
        return kept(f"{e}; {r.reads} REST reads")
    if len(new) < 2:
        return kept(f"{len(new)} files proven new to main; {r.reads} REST reads")
    print(f"rest landed: checked against main {main_sha[:12]}: {len(new)} files are new to main ({', '.join(new)[:300]}); "
          f"{r.reads} REST reads")


if __name__ == "__main__":
    main()
