#!/usr/bin/env python3
"""The door for dead pull requests: opened for a file that was already on main, and no shorter replacement of it.

.github/workflows/dead-door.yml runs it, from main's code only. A pull request is data here: its title, its list of
files and their texts are read, nothing of it is checked out or run. The switch is the repository variable DEAD_DOOR:
  unset, off   nothing runs
  count        the scheduled pass counts; nothing is written on GitHub
  notice       a dead pull request gets one comment and the label already-on-main; it stays open
  close        the same, and it is closed

Dead, for one pull request (when in doubt it is not):
  - every file it changes (1 to MAX_FILES) is proofs/, reductions/ or statements/<id>.lean and on main now;
  - each was on main at the pull request's base.sha, main's tip when it was opened. One opened BEFORE another proof of
    the same file landed is left alone, whatever its number: this door is for those opened after;
  - a proof there is not shorter by the merger's own rule (tools/prooflen.py), proves the same side (proof or disproof)
    and its statement is not flagged. A shorter proof is a real replacement and is never touched;
  - tools/sweep_dead.py meta_verdict() has nothing against it (draft, hold label, [infra], [batch], a maintainer's).

  --event FILE   the pull request of a pull_request_target event: answered at once. It writes `more=1` to GITHUB_OUTPUT
                 when its author opened more than BURST such pull requests in the same UTC hour: the pass answers those.
  --pass HOURS   every pull request opened in the last HOURS hours: answers what no event run did, and counts.

One comment per pull request at most, found again by its MARKER; the label means "answered" (an answered pull request
is not answered or closed again, so one its author reopens stays open). In one UTC hour an author gets at most BURST
single comments; the others opened in that hour share ONE summary comment, on the first of them, edited as more come.

GitHub budget: file texts come from raw.githubusercontent.com (not counted in the 1,000 REST requests an hour that the
repository's workflows share), REST only when that fails. A pull request that is not dead costs no REST request when its
title is its id, one otherwise. The pass stops under REST_FLOOR requests left.

The last line of a pass is read by tools/status_snapshot.py:
  dead door: mode=notice hours=24 opened=3 open=1 undecided=0
opened: dead pull requests opened in the window (merged ones never count); open: those of them still open.
Exit: 0; 1 when a pass could not finish (its line is then not printed: never a false 0).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime as dt
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)   # (python3 -I does not add the script's directory)
import sweep_dead as sd   # noqa: E402

RAW = os.environ.get("OMA_RAW_URL") or "https://raw.githubusercontent.com"
LABEL = "already-on-main"
MARKER = "<!-- oma:dead-door -->"
SUMMARY = "<!-- oma:dead-door-summary -->"
BOT = "github-actions[bot]"   # the account the workflow's token posts as: nobody else's marker counts
MAX_FILES = 20
BURST = 3
REST_FLOOR = 250
MAX_ANSWERS = 150      # pull requests answered in one pass at most (GitHub: 500 content writes an hour); the rest next time
SUMMARY_MAX = 300      # numbers listed in one summary
MODES = ("off", "count", "notice", "close")


def fetch(url):
    """(status, text): status 0 when there was no answer."""
    try:
        with urllib.request.urlopen(url, timeout=20) as r:
            return r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, ""
    except (OSError, ValueError):
        return 0, ""


@lru_cache(maxsize=4096)
def text_at(rev, path):
    """The file's text at a commit or branch, None when it is not there. Any other failure: sd.Doubt."""
    for wait in (0, 2):
        time.sleep(wait)
        status, text = fetch(f"{RAW}/{sd.REPO}/{rev}/{urllib.parse.quote(path)}")
        if status == 200:
            return text
        if status == 404:
            return None
    try:
        return sd.contents(path, rev)
    except sd.Doubt as e:
        if len(e.args) > 1 and e.args[1] == 404:
            return None
        raise


@lru_cache(maxsize=1)
def exempt():
    """(flagged ids, held pull request numbers) from main; an unreadable file is a doubt, never an empty list."""
    ids = set()
    for src in sd.REVIEW_FILES:
        try:
            flagged = json.loads(text_at("main", src) or "").get("flagged", {})
        except (ValueError, AttributeError) as e:
            raise sd.Doubt(f"cannot read {src}") from e
        if not isinstance(flagged, dict):
            raise sd.Doubt(f"invalid flagged map in {src}")
        ids.update(flagged)
    hold = text_at("main", sd.HOLD_FILE)
    if hold is None:
        raise sd.Doubt(f"cannot read {sd.HOLD_FILE}")
    return ids, sd.parse_hold(hold)


def title_path(title):
    """The file a title stands for, or None: its id is the last word ("mo-1", "proof: mo-1", "Proof for mo-1")."""
    word = re.sub(r"^(proofs|reductions|statements)/|\.lean$", "", ((title or "").split() or [""])[-1])
    if not sd.ID_RE.fullmatch(word):
        return None
    kind = "statements" if re.match(r"\s*statement", title, re.I) else "reductions" if re.search(r"\.R\d+$", word) else "proofs"
    return f"{kind}/{word}.lean"


def on_main(title):
    path = title_path(title)
    return path is not None and text_at("main", path) is not None


def dead_file(pr, path):
    """What makes this file of the pull request dead, or None."""
    now = text_at("main", path)
    if now is None:
        return None
    then = text_at(pr["base"]["sha"], path)
    if then is None:
        return None   # it landed after this pull request was opened
    mine = text_at(pr["head"]["sha"], path)
    if mine is None or not mine.strip() or not now.strip():
        raise sd.Doubt(f"{path}: empty or unreadable")
    if mine == now:
        # its own merge, not marked merged yet, unless main had these very bytes when it was opened
        return "the same text" if then == now else None
    if not path.startswith("proofs/"):
        return "only a proof can be replaced"
    side = sd.polarity(mine)
    if side is None or side != sd.polarity(now):
        return None   # a proof against a disproof: the statement may need a look
    res = sd.prooflen(now, mine).split()
    if len(res) != 3 or res[0] not in ("shorter", "not_shorter"):
        raise sd.Doubt(f"{path}: prooflen")
    return f"yours is {int(res[1]):,} characters, main's {int(res[2]):,}" if res[0] == "not_shorter" else None


def verdict(pr, thorough=True):
    """[(path, why)] when the pull request is dead, else []. Not thorough (the pass): a title that names no file on main is
    believed, so that the pass does not ask REST for the files of every live pull request of the day."""
    if sd.meta_verdict(pr):
        return []
    guess = title_path(pr.get("title"))
    if guess:
        # the title first, without a REST request: no such file on main, or a shorter one of it (the usual two cases)
        try:
            if text_at("main", guess) is None:
                if sd.title_id(pr["title"]) or not thorough:
                    return []
            elif not dead_file(pr, guess):
                return []
        except sd.Doubt:
            pass   # the title names another file than the pull request's: its list of files decides
    files = sd.gh(f"repos/{sd.REPO}/pulls/{pr['number']}/files?per_page=100", expect=list)
    if not 1 <= len(files) <= MAX_FILES:
        return []
    out = []
    for f in files:
        path = f.get("filename") or ""
        if f.get("status") not in ("added", "modified") or not sd.PATH_RE.fullmatch(path):
            return []
        why = dead_file(pr, path)
        if not why:
            return []
        out.append((path, why))
    flagged, held = exempt()
    if pr["number"] in held or any(Path(p).stem in flagged for p, _ in out):
        return []
    return out


def source(path):
    """" by #N" or " in <commit>" for main's version of the file, a link to its history when GitHub does not say (that listing often
    answers 500 on this repository, so it is asked once and never decides anything)."""
    try:
        got = sd.gh(f"repos/{sd.REPO}/commits?sha=main&path={urllib.parse.quote(path)}&per_page=1", expect=list, retry=False)
        sha = got[0]["sha"]
        n = sd.landing_pr(got[0]["commit"]["message"].split("\n")[0])
        if n is None:
            pulls = sd.gh(f"repos/{sd.REPO}/commits/{sha}/pulls", expect=list, retry=False)
            n = next((p["number"] for p in pulls if p.get("merged_at")), None)
        return f" from #{n}" if n else f" from {sha}"
    except (sd.Doubt, LookupError, TypeError, AttributeError):
        return f" ([its history](https://github.com/{sd.REPO}/commits/main/{urllib.parse.quote(path)}))"


ADVICE = ("Your points stay as they are, and so do your other submissions.\n\nWhat to do now:\n"
          "- take the next problem (`tools/oma.sh next`);\n"
          "- or send a shorter proof: it replaces the one on main if it is at least 5% and 20 characters shorter, "
          "comments and whitespace not counted. ")


def advice(mode):
    return ADVICE + ("Open a new pull request with it." if mode == "close" else
                     "Push it here (the label then goes away) or open a new pull request.")


def single(mode, files):
    end = "This pull request is closed because it" if mode == "close" else "This pull request"
    lines = "\n".join(f"- [`{p}`](https://github.com/{sd.REPO}/blob/main/{urllib.parse.quote(p)}), on main{source(p)}; {why}"
                      for p, why in files)
    return (f"{MARKER}\n{end} cannot be merged: what it adds was already on main when it was opened.\n\n{lines}\n\n{advice(mode)}")


def summary(mode, numbers):
    end = "They are closed because they" if mode == "close" else "They"
    more = f"\n- and {len(numbers) - SUMMARY_MAX} more, with the label `{LABEL}`" if len(numbers) > SUMMARY_MAX else ""
    return (f"{MARKER}\n{SUMMARY}\nOne note for {len(numbers)} of your pull requests opened in the same hour. {end} cannot be "
            "merged: the file of each was already on main when it was opened, and yours is not shorter.\n\n"
            + "\n".join(f"- #{n}" for n in numbers[:SUMMARY_MAX]) + more + f"\n\n{advice(mode)}")


def comment_of(n, marker):
    """Our comment on pull request n that starts with the marker, or None."""
    for c in sd.gh(f"repos/{sd.REPO}/issues/{n}/comments?per_page=100", expect=list):
        if (c.get("user") or {}).get("login") == BOT and marker in (c.get("body") or ""):
            return c
    return None


def labelled(pr):
    return LABEL in (sd.label_names(pr.get("labels")) or set())


def still_dead(pr):
    """Read again just before a write: open, unanswered, the same head, nothing new against it."""
    cur = sd.gh(f"repos/{sd.REPO}/pulls/{pr['number']}", expect=dict)
    return (cur.get("state") == "open" and sd.pr_head(cur) == pr["head"]["sha"] and not labelled(cur)
            and sd.meta_verdict(cur) is None)


def answer(pr, mode, body):
    """The comment (body None: the summary names it), the close, the label last: a run cut short is taken up again by the
    next pass, which finds the comment and does not repeat it."""
    n = pr["number"]
    if not still_dead(pr):
        return False
    if body is not None and not comment_of(n, MARKER):
        write(f"issues/{n}/comments", "POST", {"body": body()})
    if mode == "close":
        write(f"pulls/{n}", "PATCH", {"state": "closed"})
    write(f"issues/{n}/labels", "POST", {"labels": [LABEL]}, expect=list)
    print(f"answered #{n} ({mode})", flush=True)
    return True


def write(path, method, fields=None, expect=dict):
    """sd.write, for the label calls too (they answer a list)."""
    sd.wait_write_slot()
    try:
        return sd.gh(f"repos/{sd.REPO}/{path}", method, fields, expect=expect, retry=False)
    except sd.Doubt as e:
        if len(e.args) > 1 and e.args[1] in (403, 429):
            raise sd.RateLimited(e.args[0]) from e
        raise
    finally:
        sd._writes["last"] = time.monotonic()


def when(s):
    return dt.datetime.fromisoformat(str(s).replace("Z", "+00:00"))


def author(pr):
    return ((pr.get("user") or {}).get("login") or "").lower()


def hour_of(pr):
    return author(pr), str(pr["created_at"])[:13]


def earlier_in_hour(pr):
    """How many of the author's pull requests of the same UTC hour, opened before this one, look dead too: answered, or
    a title that is on main. At most BURST are counted."""
    rows = sd.gh(f"repos/{sd.REPO}/issues?creator={urllib.parse.quote(author(pr))}&state=all&sort=created&direction=desc"
                 "&per_page=100", expect=list)
    k = 0
    for r in rows:
        if "pull_request" not in r or r["number"] >= pr["number"] or str(r["created_at"])[:13] != hour_of(pr)[1]:
            continue
        if labelled(r) or on_main(r.get("title")):
            k += 1
            if k >= BURST:
                break
    return k


def run_event(event, mode):
    """One pull request, as its event describes it. True: left to the pass."""
    pr = event["pull_request"]
    n = pr["number"]
    if pr.get("state") != "open":
        return False
    dead = verdict(pr)
    if labelled(pr):
        if not dead and event.get("action") == "synchronize":   # a shorter proof was pushed: checked like any other
            write(f"issues/{n}/labels/{LABEL}", "DELETE", expect=list)
            print(f"#{n}: not dead any more, label taken off")
        return False
    if not dead:
        print(f"#{n}: not dead")
        return False
    if earlier_in_hour(pr) >= BURST:
        print(f"#{n}: dead, one of many: the pass answers")
        return True
    answer(pr, mode, lambda: single(mode, dead))
    return False


def opened_since(since):
    """Every pull request opened since then, newest first, once each."""
    seen = {}
    for page in range(1, 101):
        rows = sd.gh(f"repos/{sd.REPO}/pulls?state=all&sort=created&direction=desc&per_page=100&page={page}", expect=list)
        for r in rows:
            if when(r["created_at"]) >= since:
                seen.setdefault(r["number"], r)
        if len(rows) < 100 or when(rows[-1]["created_at"]) < since:
            return list(seen.values())
    raise sd.Doubt("more than 10,000 pull requests in the window")


def room():
    left = sd.gh("rate_limit", expect=dict)["resources"]["core"]["remaining"]
    if left < REST_FLOOR:
        raise sd.RateLimited(f"{left} REST requests left (floor {REST_FLOOR})")


def run_pass(hours, mode, now=None):
    room()
    now = now or dt.datetime.now(dt.timezone.utc)
    since = (now - dt.timedelta(hours=hours)).replace(minute=0, second=0, microsecond=0)   # whole hours: hour_of()
    prs = [p for p in opened_since(since) if not p.get("merged_at")]
    # main's copy of each title's files, read ahead a few at a time: the rest of the pass finds them in the cache
    with ThreadPoolExecutor(8) as pool:
        for f in [pool.submit(on_main, pr.get("title")) for pr in prs]:
            f.exception()
    dead, undecided = {}, 0   # (author, hour) -> {number: (pull request, files or None when answered before)}
    for pr in prs:
        try:
            files = None if labelled(pr) else verdict(pr, thorough=False)
        except sd.Doubt as e:
            undecided += 1
            print(f"#{pr['number']}: undecided: {e.args[0]}")
            continue
        if files is None or files:
            dead.setdefault(hour_of(pr), {})[pr["number"]] = (pr, files)
    left, late, closed = MAX_ANSWERS, 0, set()
    for group in dead.values() if mode in ("notice", "close") else ():
        numbers = sorted(group)
        rest = numbers[BURST:]
        fresh = [n for n in numbers if group[n][1] and group[n][0]["state"] == "open"]
        late += max(0, len(fresh) - left)
        fresh = fresh[:left]
        left -= len(fresh)
        for n in fresh:
            room()
            pr, files = group[n]
            try:
                body = None if n in rest else lambda: single(mode, files)
                if n == next((m for m in fresh if m in rest), None):   # once per pass and hour: the summary, before its labels
                    old, text = comment_of(rest[0], SUMMARY), summary(mode, rest)
                    if old is None:
                        write(f"issues/{rest[0]}/comments", "POST", {"body": text})
                    elif old["body"] != text:
                        write(f"issues/comments/{old['id']}", "PATCH", {"body": text})
                if answer(pr, mode, body) and mode == "close":
                    closed.add(n)
            except sd.Doubt as e:
                undecided += 1
                print(f"#{n}: not answered: {e.args[0]}")
    every = [pr for group in dead.values() for pr, _ in group.values()]
    still = sum(p["state"] == "open" and p["number"] not in closed for p in every)
    if late:
        print(f"{late} left for the next pass")
    line = f"dead door: mode={mode} hours={hours:g} opened={len(every)} open={still} undecided={undecided}"
    print(line)
    return line


def main(argv=None):
    ap = argparse.ArgumentParser()
    what = ap.add_mutually_exclusive_group(required=True)
    what.add_argument("--event")
    what.add_argument("--pass", dest="hours", type=float)
    a = ap.parse_args(argv)
    mode = (os.environ.get("DEAD_DOOR") or "off").strip().lower()
    if mode not in MODES or mode == "off" or (a.event and mode == "count"):
        print(f"dead door: {mode if mode in MODES else 'unknown mode'}: nothing to do")
        return 0
    sd.PROOFLEN["source"] = Path(HERE, "prooflen.py").read_text(encoding="utf-8")   # main's, as the merger runs it
    try:
        if a.event:
            if run_event(json.loads(Path(a.event).read_text(encoding="utf-8")), mode) and os.environ.get("GITHUB_OUTPUT"):
                with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                    f.write("more=1\n")
            return 0
        line = run_pass(a.hours, mode)
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
                f.write(line + "\n")
        return 0
    except (sd.Doubt, sd.RateLimited) as e:
        # an event run is a check on somebody's pull request: a refusal of GitHub's is no failure of theirs, the pass
        # takes it up
        print(f"::warning title=Dead door::{'left to the pass' if a.event else 'pass stopped'}: {str(e.args[0])[:200]}")
        return 0 if a.event else 1


if __name__ == "__main__":
    sys.exit(main())
