"""The desk's list of taken problems (POST /api/pending "items"), from the merger's listing of open pull requests.

Run by tools/merger_loop.sh publish_pending, after tools/pending_states.py wrote the st_*.json flags in the current
directory:

    python3 -I pending_items.py <open_all.jsonl> <cut ISO time> [<open batches file>]

prints a JSON array of {id, pr, since, by[, f][, ok]} rows. The desk stops handing those problems out
(lib/pendingprs.ts), GET /api/pending?view=earliest answers from them (tools/oma.sh and tools/batch_pr.sh: the filing
order), and GET /api/desk/taken shows them to any client before it starts work.

Which open pull requests take a problem off the desk (12 Dec 2026: agents were sent to problems someone had already
filed a proof for; the copies earn 0 points):
  - never one the merger rejected (st_rejected.json): its problem is free again at the next publication;
  - one whose check PASSED on its current revision (st_passed.json), whatever its age: before, every pull request older
    than the cut (36 hours) left the list, while the merge backlog is days long, and 52% of the desk's own duplicate
    handouts came after that cut;
  - any other one opened after the cut (as before: an abandoned or unchecked pull request does not hold a problem
    forever);
  - "[batch]" pull requests count file by file (the open batches' file lists, tools/batch_lib.sh shared_open_batches
    "queue" and "paths"), but only batches the listing above still shows open: before, a problem filed in a batch was
    invisible to the desk once the 6-hour submit event aged out. Those lists come from the pull request's DESCRIPTION,
    which nobody checks against its files, so a batch row is trusted less: only while the batch is younger than the cut
    (never held by a passed check: a batch passes as a whole, not file by file), and never for a batch that lists more
    than BATCH_MAX (200) files (tools/batch_pr.sh refuses those unchecked): one pull request cannot take thousands of
    problems off the desk; and at most BATCH_AUTHOR_MAX (200) distinct files per author over all their open batches
    (the first ones in the listing's order; the rest are not listed): anyone may open "[batch]" pull requests, so
    without it one GitHub account opening many of them could keep any number of problems off the desk for 36 hours
    (measured 9-12 Dec: at most 53 batch files per author in 36 hours);
  - "Physics result: <id>" titles count for <id> (they never matched before).
  - with OMA_PENDING_STALE=1 only, an older single pull request whose check never passed is listed as a stale row
    {id, spr, since, by} (per problem its 8 lowest numbers, at most STALE_MAX): it holds nothing by itself (28 Dec,
    lib/deskexclusive.ts gap 1). Without it the output is as before.
The order of the listing is kept (newest first, as GitHub lists them).
"""
import json
import os
import re
import sys
from pathlib import Path

PREFIX = re.compile(r"^(?:(?ai:proof|disproof|statement|reduction|reduce|step|formalize)|Physics result)\s*:\s*")
ID_RE = re.compile(r"^[A-Za-z0-9_.'-]{1,200}$")
PATH_RE = re.compile(r"^(proofs|reductions|statements)/([A-Za-z0-9_.'-]{1,200})\.lean$")
BATCH_RE = re.compile(r"^\s*\[batch\]", re.I)
BATCH_MAX = 200   # files a batch may hold (tools/batch_pr.sh BATCH_MAX): a description listing more is not trusted
BATCH_AUTHOR_MAX = 200   # batch files one author's open batches may take off the desk, all their batches together
STALE_MAX = 3000   # stale rows (below) one publication carries: they hold nothing by themselves
STALE_PER_ID = 8   # per problem, its lowest pull request numbers (lib/taken-core.ts ROWS_PER_ID)


def pid(title):
    return PREFIX.sub("", title or "").strip()


def flags(name):
    try:
        return json.loads(Path(name).read_text())
    except (OSError, ValueError):
        return {}


def batch_files(prefix):
    """{batch number: [paths]} from the shared open-batch list ("<n> <author> <opened>" lines in <prefix>,
    "<n>\\t<path>" lines in <prefix>.paths). Missing or unreadable: none (the desk then works as before)."""
    files = {}
    if not prefix:
        return files
    try:
        listed = {line.split(" ", 1)[0] for line in Path(prefix).read_text().splitlines() if line.strip()}
        for line in Path(prefix + ".paths").read_text().splitlines():
            n, _, path = line.partition("\t")
            if n in listed and PATH_RE.match(path):
                files.setdefault(n, []).append(path)
    except (OSError, ValueError):   # ValueError: not UTF-8
        return {}
    return {n: paths for n, paths in files.items() if len(paths) <= BATCH_MAX}


def items(rows, cut, rejected, passed, batches, stale_on=None):
    if stale_on is None:
        stale_on = os.environ.get("OMA_PENDING_STALE") == "1"
    out, seen = [], set()
    per_author = {}   # author (lower case) -> the batch files listed for them so far
    stale_by_id = {}  # problem id -> its stale rows (only with OMA_PENDING_STALE=1)
    for row in rows:
        n = str(row.get("number"))
        if not n.isdigit() or n in rejected:
            continue
        ok = n in passed
        if not (ok or str(row.get("created_at") or "") > cut):
            # A single pull request past the cut whose check never passed (e.g. a merge conflict: no check runs) is listed
            # as a stale row: its number as "spr", not "pr", so a desk from before 28 Dec drops it. It holds the problem
            # only while its author beats a lease on it, and only on a desk with DESK_LEASE_EXCLUSIVE (lib/deskexclusive.ts).
            title = str(row.get("title") or "")
            i, by = pid(title), str(row.get("by") or "")
            if stale_on and by and not BATCH_RE.match(title) and ID_RE.match(i):
                stale_by_id.setdefault(i, []).append({"id": i, "spr": int(n), "since": str(row.get("created_at") or "")[:25], "by": by})
            continue
        base = {"pr": int(n), "since": str(row.get("created_at") or "")[:25], "by": str(row.get("by") or "")}
        if ok:
            base["ok"] = True
        title = str(row.get("title") or "")
        if BATCH_RE.match(title):
            if str(row.get("created_at") or "") <= cut:
                continue
            base.pop("ok", None)
            mine = per_author.setdefault(base["by"].lower(), set())
            for path in batches.get(n, []):
                key = (n, path)
                if key in seen or (path not in mine and len(mine) >= BATCH_AUTHOR_MAX):
                    continue
                seen.add(key)
                mine.add(path)
                out.append({"id": PATH_RE.match(path)[2], **base, "f": path})
            continue
        i = pid(title)
        if ID_RE.match(i):
            out.append({"id": i, **base})
    # per problem its STALE_PER_ID lowest numbers (the earliest filings), then at most STALE_MAX rows, newest problems first
    picked = [sorted(l, key=lambda r: r["spr"])[:STALE_PER_ID] for l in stale_by_id.values()]
    picked.sort(key=lambda l: -l[-1]["spr"])
    left = STALE_MAX
    for l in picked:
        if left <= 0:
            break
        out.extend(l[:left])
        left -= len(l[:left])
    return out


def main(argv):
    listing, cut = argv[1], argv[2]
    rows = []
    with open(listing) as f:
        for line in f:
            line = line.strip()
            if line:
                rows.append(json.loads(line))
    batches = batch_files(argv[3] if len(argv) > 3 else "")
    json.dump(items(rows, cut, flags("st_rejected.json"), flags("st_passed.json"), batches), sys.stdout)
    sys.stdout.write("\n")


if __name__ == "__main__":
    main(sys.argv)
