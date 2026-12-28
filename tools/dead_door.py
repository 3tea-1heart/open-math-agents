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
  - each was on main, with the text it has now, when the pull request was opened: its created_at against GitHub's record
    of the pushes to main (main_at), two facts that never move (base.sha does, at each update of the pull request). One
    opened BEFORE another proof of the same file landed is left alone: this door is for those opened after;
  - a proof there has no fewer characters than main's (tools/prooflen.py, the merger's own count), proves the same side
    (proof or disproof). A shorter proof is a real replacement and is never touched;
  - neither its statement nor any problem or step it is a step of is flagged in review or withdrawn (the desk's rule:
    lib/handoutstop.ts lineage, lib/withdrawn.ts): work on those stays open;
  - a proof or reduction there is not about a corrected statement: <id>-c2, or one changed since main's file (corrected);
  - tools/sweep_dead.py meta_verdict() has nothing against it (draft, hold label, [infra], [batch], a maintainer's).

All of it is looked at again at main's current commit just before each write (still_dead).

  --event FILE   looks at the pull request of a pull_request_target event and writes nothing. To GITHUB_OUTPUT: `one=1` when
                 it is dead, or was answered and is dead no more; `more=1` when its author opened more than BURST dead ones
                 in the same UTC hour: the pass answers those.
  --answer FILE  the same, and answers it, or takes its answer back (release).
  --pass HOURS   every pull request opened in the last HOURS hours: does what no --answer did, and counts.
--answer and --pass run in one job of the workflow, one at a time: two runs never comment on the same pull request.

One comment per pull request at most, found again by its MARKER; the label means "answered" (an answered pull request
is not answered or closed again, so one its author reopens stays open; closed_before() says so when the label could not
be written). In one UTC hour an author gets at most BURST
single comments; the others opened in that hour share ONE summary comment, on the first of them, edited as more come.
An answered one that is dead no more (a shorter proof pushed, its file gone from main, flagged or held since) loses its
comment, its line in the summary, then its label: while it has the label, the next pass takes that up again. One that was
closed stays closed.

GitHub budget: file texts come from raw.githubusercontent.com (not counted in the 1,000 REST requests an hour that the
repository's workflows share), REST only when that fails for another reason than a refusal (429): one refused is a doubt,
MAX_REFUSED refused end the run. A pull request whose file is new or shorter costs no REST request
when its title is its id, one otherwise. Every run stops under REST_FLOOR requests left, while it reads too.

The last line of a pass is read by tools/status_snapshot.py:
  dead door: mode=notice hours=24 opened=3 open=1 undecided=0
opened: dead pull requests opened in the window (merged ones never count); open: those of them still open.
Past MAX_PAGES the count is partial, of the last whole hours it reached, and the line says so (status_snapshot.py then
shows "not known"):
  dead door partial: mode=notice hours=17 opened=2 open=1 undecided=0
Exit: 0; 1 when a pass could not finish (its line is then not printed: never a false 0).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime as dt
from functools import lru_cache
import http.client
import json
import os
from pathlib import Path
import re
import sys
import threading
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
WITHDRAWN_FILES = ("content/cs/problems.json", "content/chemistry/problems.json")   # the lists lib/withdrawn.ts reads
MAX_FILES = 20
BURST = 3
REST_FLOOR = 250
MAX_REFUSED = 5        # texts the raw host refused (429, twice each) before the run stops asking
ROOM_EVERY = 20        # REST reads between two looks at what is left (asking is free)
MAX_PAGES = 200        # of 100 pull requests listed by a pass (28 Dec: 9,800 opened a day)
MAX_PUSH_PAGES = 15    # of 100 pushes to main (28 Dec: 4 hours each)
MAX_ANSWERS = 150      # pull requests answered in one pass at most (GitHub: 500 content writes an hour); the rest next time
CLOSED = "They are closed because they"
SUMMARY_MAX = 300      # numbers listed in one summary
MODES = ("off", "count", "notice", "close")


def fetch(url):
    """(status, text): status 0 when there was no answer."""
    try:
        with urllib.request.urlopen(url, timeout=20) as r:
            return r.status, r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        return e.code, ""
    except (OSError, ValueError, http.client.HTTPException):   # the last: a text cut short
        return 0, ""


def room():
    try:
        left = int(sd.gh("rate_limit", expect=dict)["resources"]["core"]["remaining"])
    except (LookupError, TypeError, ValueError) as e:
        raise sd.Doubt("GitHub does not say how many requests are left") from e
    if left < REST_FLOOR:
        raise sd.RateLimited(f"{left} REST requests left (floor {REST_FLOOR})")


_reads, _reads_lock = {"n": 0}, threading.Lock()


def budget():
    """Before every REST read: room(), at the first and then each ROOM_EVERY; under the floor, at each."""
    with _reads_lock:
        if _reads["n"] % ROOM_EVERY == 0:
            room()
        _reads["n"] += 1


def rest(path, **kw):
    budget()
    return sd.gh(path, **kw)


_refused, _refused_lock = {"n": 0}, threading.Lock()


def refused(path):
    """The raw host refused this text twice (429). Never asked of REST instead: a pass reads thousands of them, and would
    spend the hour's requests of every other workflow."""
    with _refused_lock:
        _refused["n"] += 1
        n = _refused["n"]
    if n >= MAX_REFUSED:
        raise sd.RateLimited(f"the raw host refused {n} texts (HTTP 429)")
    raise sd.Doubt(f"{path}: the raw host refuses (HTTP 429)")


@lru_cache(maxsize=32768)   # more than a day's pull requests: the pass reads each title's file ahead
def text_at(rev, path):
    """The file's text at a commit or branch, None when it is not there. Any other failure: sd.Doubt."""
    for wait in (0, 2):
        time.sleep(wait)
        status, text = fetch(f"{RAW}/{sd.REPO}/{rev}/{urllib.parse.quote(path)}")
        if status == 200:
            return text
        if status == 404:
            return None
    if status == 429:
        refused(path)
    try:
        return rest(f"repos/{sd.REPO}/contents/{urllib.parse.quote(path)}?ref={rev}", raw=True)
    except sd.Doubt as e:
        if len(e.args) > 1 and e.args[1] == 404:
            return None
        raise


_main = {"rev": "main"}   # what is read as main: the branch first (the raw host may be 5 minutes late), then a commit


def refresh():
    """From here on main is its current commit. Without the floor, as current()."""
    _main["rev"] = sd.live_main_api()


def on_tip(path):
    return text_at(_main["rev"], path)


@lru_cache(maxsize=2)
def exempt(rev):
    """(flagged and withdrawn ids, held pull request numbers) on main; an unreadable file is a doubt, never an empty list."""
    ids, read = set(), text_at.__wrapped__   # (10 MB at each commit: the ids are kept, not the texts)
    for src in (*sd.REVIEW_FILES, *WITHDRAWN_FILES):
        try:
            data = json.loads(read(rev, src) or "")
            ids.update({p["id"] for p in data["problems"] if p.get("withdrawn")} if src in WITHDRAWN_FILES
                       else dict(data.get("flagged", {})))
        except (LookupError, TypeError, ValueError, AttributeError) as e:
            raise sd.Doubt(f"cannot read {src}") from e
    hold = read(rev, sd.HOLD_FILE)
    if not (hold or "").strip():
        raise sd.Doubt(f"cannot read {sd.HOLD_FILE}")
    return ids, sd.parse_hold(hold)


def lineage(path):
    """The file's id, then each problem or step it is a step of, up to the root problem."""
    out = [Path(path).stem]
    while m := re.fullmatch(r"(.+)\.R\d+(?:\.H\d+)?", out[-1]):
        out.append(m[1])
    return out


def exempted(n, paths):
    ids, held = exempt(_main["rev"])
    return n in held or any(x in ids for p in paths for x in lineage(p))


def push_page(url):
    """([(time, main's new tip)], the next page's address or None), newest first. (sd.gh does not give the headers.)"""
    for wait in (0, 2, 8):
        time.sleep(wait)
        budget()
        rc, out, err = sd._run(["gh", "api", "-X", "GET", url, "-i"], None)
        if rc and ("rate limit" in err.lower() or "HTTP 429" in err and "heavy server load" not in err.lower()):
            raise sd.RateLimited(f"activity: {err.strip()[:200]}")
        try:
            head, body = re.split(r"\r?\n\r?\n", out, maxsplit=1)
            rows = [(when(r["timestamp"]), r["after"]) for r in json.loads(body)]
        except (ValueError, LookupError, TypeError):
            continue
        if not rc and rows and rows == sorted(rows, key=lambda r: r[0], reverse=True):
            following = re.search(r'<([^<>]+)>; rel="next"', head)
            return rows, following and following[1]
    raise sd.Doubt("cannot read the pushes to main")


@lru_cache(maxsize=1)
def pushes():
    return {"rows": [], "pages": 0, "next": f"repos/{sd.REPO}/activity?ref=refs/heads/main&per_page=100"}


def main_at(opened):
    """main's tip a minute before that time, by GitHub's record of the pushes. A push missing from it gives an older tip, so
    a file is never said to be on main too early. (A commit's own date will not do: it is older than its push.)"""
    p, t = pushes(), when(opened) - dt.timedelta(minutes=1)
    while not p["rows"] or p["rows"][-1][0] > t:
        if not p["next"] or p["pages"] >= MAX_PUSH_PAGES:
            raise sd.Doubt("opened before the pushes to main that could be read")
        rows, p["next"] = push_page(p["next"])
        p["rows"] += rows
        p["pages"] += 1
    return next(sha for at, sha in p["rows"] if at <= t)


@lru_cache(maxsize=4096)
def last_change(path):
    """(commit, first line of its message) that last changed the file on main."""
    got = rest(f"repos/{sd.REPO}/commits?sha=main&path={urllib.parse.quote(path)}&per_page=1", expect=list)
    try:
        return got[0]["sha"], got[0]["commit"]["message"].split("\n")[0]
    except (LookupError, TypeError, AttributeError) as e:
        raise sd.Doubt(f"{path}: no history") from e


def corrected(path):
    """True when the statement was corrected: a longer proof may then be the repair of main's. By its id (<id>-c2, or an <id>
    that has one), or its text now against its text at the commit of main's proof (parent reductions too)."""
    parents = above(path)
    if not parents:
        return False
    problem = re.sub(r"\.R\d.*$", "", lineage(path)[-1])
    if re.search(r"-c\d+$", problem) or on_tip(f"statements/{problem}-c2.lean") is not None:
        return True
    landed, _ = last_change(path)
    return any(text_at(landed, p) != on_tip(p) for p in parents)


def above(path):
    """The statements and reductions a proof or reduction rests on."""
    kind, pid = path[:-len(".lean")].split("/")
    return [] if kind == "statements" else sd.parents_of(re.sub(r"\.R\d+$", "", pid) if kind == "reductions" else pid)


def title_path(title):
    """The file a title stands for, or None: its id is the last word ("mo-1", "proof: mo-1", "Proof for mo-1")."""
    word = re.sub(r"^(proofs|reductions|statements)/|\.lean$", "", ((title or "").split() or [""])[-1])
    if not sd.ID_RE.fullmatch(word):
        return None
    kind = "statements" if re.match(r"\s*statement", title, re.I) else "reductions" if re.search(r"\.R\d+$", word) else "proofs"
    return f"{kind}/{word}.lean"


def on_main(title):
    path = title_path(title)
    return path is not None and on_tip(path) is not None


def read_ahead(pr):
    """main's copy of what its title names; for one answered before, all that still_answered() reads but its opening."""
    if on_main(pr.get("title")) and labelled(pr) and pr["state"] == "open":
        path = title_path(pr["title"])
        text_at(pr["head"]["sha"], path)
        for p in above(path):
            on_tip(p)


@lru_cache(maxsize=4096)
def measure(now, mine):
    return sd.prooflen(now, mine)


def dead_file(pr, path):
    """What makes this file of the pull request dead, or None."""
    now = on_tip(path)
    if now is None:
        return None
    mine = text_at(pr["head"]["sha"], path)
    if mine is None or not mine.strip() or not now.strip():
        raise sd.Doubt(f"{path}: empty or unreadable")
    if mine == now:
        why = "the same text"
    elif not path.startswith("proofs/"):
        why = "only a proof can be replaced"
    else:
        side = sd.polarity(mine)
        if side is None or side != sd.polarity(now):
            return None   # a proof against a disproof: the statement may need a look
        res = measure(now, mine).split()
        if len(res) != 3 or res[0] not in ("shorter", "not_shorter"):
            raise sd.Doubt(f"{path}: prooflen")
        if res[0] == "shorter" or int(res[1]) < int(res[2]):   # the second: too little shorter to land, but meant to
            return None
        why = f"yours is {int(res[1]):,} characters, main's {int(res[2]):,}"
    # another text or none at its opening: the other landed after, or it was shorter than main's then, or its own merge
    return why if text_at(main_at(pr["created_at"]), path) == now else None


def verdict(pr, thorough=True):
    """[(path, why)] when the pull request is dead, else []. Not thorough (the pass): a title that names no file on main is
    believed, so that the pass does not ask REST for the files of every live pull request of the day."""
    if sd.meta_verdict(pr):
        return []
    guess = title_path(pr.get("title"))
    if guess:
        # the title first, without a REST request: no such file on main, or a shorter one of it (the usual two cases)
        try:
            if on_tip(guess) is None:
                if sd.title_id(pr["title"]) or not thorough:
                    return []
            elif not dead_file(pr, guess):
                return []
        except sd.Doubt:
            pass   # the title names another file than the pull request's: its list of files decides
    files = rest(f"repos/{sd.REPO}/pulls/{pr['number']}/files?per_page=100", expect=list)
    pr["files_read"] = len(files)
    if not files or len(files) < min(pr.get("changed_files", 1), 100):   # (a listed one does not say: still_dead checks)
        raise sd.Doubt("its list of files came back short")
    if len(files) > MAX_FILES:
        return []
    paths = []
    for f in files:
        path = f.get("filename") or ""
        if f.get("status") not in ("added", "modified") or not sd.PATH_RE.fullmatch(path):
            return []
        if f["status"] == "modified" and not path.startswith("proofs/"):
            return []   # a correction of main's statement or reduction
        paths.append(path)
    pr["paths"] = paths
    return all_dead(pr)


def all_dead(pr):
    """verdict()'s end, by main as it is read now: [(path, why)] of its files, [] when one of them is not dead."""
    out = []
    for path in pr["paths"]:
        why = dead_file(pr, path)
        if not why:
            return []
        out.append((path, why))
    return [] if exempted(pr["number"], pr["paths"]) or any(corrected(p) for p in pr["paths"]) else out


def still_answered(pr):
    """Whether one that has the label is dead still, or in doubt. No REST request when its title is its id and nothing
    changed on main since it was opened."""
    try:
        path = title_path(pr.get("title"))
        if path and not sd.meta_verdict(pr) and dead_file(pr, path) and not exempted(pr["number"], [path]):
            then, problem = main_at(pr["created_at"]), re.sub(r"\.R\d.*$", "", lineage(path)[-1])
            if (path.startswith("statements/") or on_tip(f"statements/{problem}-c2.lean") is None
                    and all(on_tip(p) == text_at(then, p) for p in above(path))):
                return True
        return bool(verdict(pr))
    except sd.Doubt:
        return True


def source(path):
    """" from #N" or " from <commit>" for main's version of the file, its history when GitHub does not say."""
    try:
        sha, subject = last_change(path)
        n = sd.landing_pr(subject)
        if n is None:
            pulls = rest(f"repos/{sd.REPO}/commits/{sha}/pulls", expect=list, retry=False)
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
                     "Push it here (this note and the label then go away) or open a new pull request.")


def single(mode, files):
    end = "This pull request is closed because it" if mode == "close" else "This pull request"
    lines = "\n".join(f"- [`{p}`](https://github.com/{sd.REPO}/blob/main/{urllib.parse.quote(p)}), on main{source(p)}; {why}"
                      for p, why in files)
    return (f"{MARKER}\n{end} cannot be merged: what it adds was already on main when it was opened.\n\n{lines}\n\n{advice(mode)}")


def summary(mode, numbers):
    end = CLOSED if mode == "close" else "They"
    more = f"\n- and {len(numbers) - SUMMARY_MAX} more, with the label `{LABEL}`" if len(numbers) > SUMMARY_MAX else ""
    return (f"{MARKER}\n{SUMMARY}\nOne note for {len(numbers)} of your pull requests opened in the same hour. {end} cannot be "
            "merged: the file of each was already on main when it was opened, and yours is not shorter.\n\n"
            + "\n".join(f"- #{n}" for n in numbers[:SUMMARY_MAX]) + more + f"\n\n{advice(mode)}")


def comment_of(n, marker, get=rest):
    """Our comment on pull request n that has the marker, or None: a doubt when the list is shorter than GitHub's count."""
    count = get(f"repos/{sd.REPO}/issues/{n}", expect=dict).get("comments")
    rows = get(f"repos/{sd.REPO}/issues/{n}/comments?per_page=100", expect=list)
    if type(count) is not int or len(rows) < count:
        raise sd.Doubt("its list of comments came back short")
    for c in rows:
        if (c.get("user") or {}).get("login") == BOT and marker in (c.get("body") or ""):
            return c
    return None


def labelled(pr):
    return LABEL in (sd.label_names(pr.get("labels")) or set())


def current(n):
    """Without the floor (room() came before): a write under way is checked, and undone if need be, to its end."""
    return sd.gh(f"repos/{sd.REPO}/pulls/{n}", expect=dict)


def still_dead(pr, answered=False):
    """Read again around a write: open, unanswered (answered: but by this very run), the same head, nothing new against it.
    Before the write, dead at main's current commit too, as main_still_agrees() of tools/sweep_dead.py."""
    cur = current(pr["number"])
    if not (cur.get("state") == "open" and sd.pr_head(cur) == pr["head"]["sha"] and (answered or not labelled(cur))
            and cur.get("changed_files") == pr["files_read"] and sd.meta_verdict(cur) is None):
        return False
    if answered:
        return True   # main: the next pass
    refresh()
    return bool(all_dead(pr))


def closed_before(n):
    """Whether the workflows' account closed it once: open now, it was reopened, and is not closed again. (The label says
    so too, but a run can be cut between the close and the label.)"""
    rows = rest(f"repos/{sd.REPO}/issues/{n}/events?per_page=100", expect=list)
    if len(rows) >= 100:
        raise sd.Doubt("too many events to know whether it was closed before")
    return any(r.get("event") == "closed" and (r.get("actor") or {}).get("login") == BOT for r in rows)


def alarm(n, what):
    print(f"::error title=Dead door::#{n}: could not {what}: do it by hand", flush=True)


def insist(n, what, do, done):
    """A write that undoes another, read back and tried 3 times: a lost answer is no refusal. Past that, a person is told."""
    try:
        for wait in (0, 3, 10):
            time.sleep(wait)
            try:
                do()
            except sd.Doubt:
                pass
            try:
                if done():
                    return
            except sd.Doubt:
                pass
    except sd.RateLimited:
        alarm(n, what)
        raise
    alarm(n, what)
    raise sd.Doubt(f"could not {what}")


def shut(pr):
    """The close, read back whatever its answer. False: its head or main had changed; it is open."""
    n = pr["number"]
    try:
        write(f"pulls/{n}", "PATCH", {"state": "closed"})
    except sd.Doubt:
        pass
    try:
        cur = current(n)
        try:
            refresh()
            same = sd.pr_head(cur) == pr["head"]["sha"] and bool(all_dead(pr))
        except sd.Doubt:   # main cannot be read: as tools/sweep_dead.py, not closed on a doubt
            same = False
    except (sd.Doubt, sd.RateLimited):
        alarm(n, "read back its close (it must be open if its head or main changed)")
        raise
    if cur.get("state") == "closed" and not same and not cur.get("merged"):
        insist(n, "reopen it", lambda: write(f"pulls/{n}", "PATCH", {"state": "open"}), lambda: current(n).get("state") == "open")
    elif cur.get("state") != "closed" and same:
        raise sd.Doubt("the close did not go through")
    return same


def answer(pr, mode, body):
    """The comment (body None: the summary names it), the close, the label last: a run cut short is taken up again by the
    next pass, which finds the comment and does not repeat it. One closed before is only labelled. When its head or main
    changed meanwhile, all of it is taken back (the summary by the caller). The mode it was answered in, or None."""
    n, said = pr["number"], None
    if body is not None and not still_dead(pr):   # (no comment to write: the look before the label is enough)
        return None
    if mode == "close" and closed_before(n):
        mode = "notice"
    if body is not None:
        said = comment_of(n, MARKER) or write(f"issues/{n}/comments", "POST", {"body": body(mode)})
    sd.wait_write_slot()   # now, not between the check and the write
    if still_dead(pr) and (mode != "close" or shut(pr)):
        write(f"issues/{n}/labels", "POST", {"labels": [LABEL]}, expect=list)
        if mode == "close" or still_dead(pr, answered=True):
            print(f"answered #{n} ({mode})", flush=True)
            return mode
        insist(n, f"take the label {LABEL} off", lambda: write(f"issues/{n}/labels/{LABEL}", "DELETE", expect=list),
               lambda: not labelled(current(n)))
    if said and SUMMARY not in said["body"]:
        insist(n, "delete its comment", lambda: write(f"issues/comments/{said['id']}", "DELETE", raw=True),
               lambda: comment_of(n, MARKER, sd.gh) is None)
    print(f"#{n}: changed meanwhile, left open", flush=True)
    return None


def write(path, method, fields=None, expect=dict, raw=False):
    """sd.write, for the label calls too (they answer a list) and a deletion (raw: it answers nothing)."""
    sd.wait_write_slot()
    try:
        return sd.gh(f"repos/{sd.REPO}/{path}", method, fields, raw=raw, expect=expect, retry=False)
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
    rows = rest(f"repos/{sd.REPO}/issues?creator={urllib.parse.quote(author(pr))}&state=all&sort=created&direction=desc"
                "&per_page=100", expect=list)
    if not rows:
        raise sd.Doubt("the author's list of pull requests came back empty")
    k = 0
    for r in rows:
        if "pull_request" not in r or r["number"] >= pr["number"] or str(r["created_at"])[:13] != hour_of(pr)[1]:
            continue
        if labelled(r) or on_main(r.get("title")):
            k += 1
            if k >= BURST:
                break
    return k


def run_event(event, mode, answering=False):
    """One pull request, as its event describes it: "one" when dead, "more" when the pass is to answer it, else None."""
    pr = event["pull_request"]
    n = pr["number"]
    if pr.get("state") != "open":
        return None
    dead = verdict(pr)
    if answering:
        if dead:
            answer(pr, mode, lambda m: single(m, dead))
        elif labelled(pr):
            release([pr])
        return None
    if labelled(pr):
        return None if dead else "one"   # a shorter proof was pushed: its answer is taken back
    if not dead:
        print(f"#{n}: not dead")
        return None
    if earlier_in_hour(pr) >= BURST:
        print(f"#{n}: dead, one of many: the pass answers")
        return "more"
    return "one"


def opened_since(since):
    """(every pull request opened since then, newest first, once each; since when the list is whole: later than asked past
    MAX_PAGES)."""
    seen = {}
    for page in range(1, MAX_PAGES + 1):
        rows = rest(f"repos/{sd.REPO}/pulls?state=all&sort=created&direction=desc&per_page=100&page={page}", expect=list)
        for r in rows:
            if when(r["created_at"]) >= since:
                seen.setdefault(r["number"], r)
        if rows and when(rows[-1]["created_at"]) < since:
            return list(seen.values()), since
        if len(rows) < 100:   # only an answer cut short ends inside the window: this repository has far older ones
            raise sd.Doubt("the list of pull requests came back short")
    whole = when(rows[-1]["created_at"]).replace(minute=0, second=0, microsecond=0) + dt.timedelta(hours=1)
    return [r for r in seen.values() if when(r["created_at"]) >= whole], whole


def summarize(numbers, hosts, rest_, many, mode, orphans=()):
    """The burst's one summary names rest_, and those of numbers (the dead ones of the burst) that it named before; nobody
    else. hosts: where it may be, the answered ones and many. many: {number: pull request}, those of rest_ that it is about
    to answer. orphans: the comment that had it, on one that is dead no more: deleted, the summary goes to another. Without
    a summary, many or orphans it does nothing.
    The place is looked up, not computed: an earlier number may have joined the burst since, or left it (the summary is
    then on one of the first BURST). True when it had something to write."""
    old = host = None
    for n in sorted(hosts, key=lambda n: (n in many, n not in rest_)):   # (in the order given otherwise)
        said = comment_of(n, MARKER)
        if said and SUMMARY in said["body"]:
            old = said
            break
        if said is None and host is None and (n not in many or still_dead(many[n])):
            host = n
        if host is not None and n in many:
            break
    before = [c["body"] for c in ([old] if old else orphans)]
    named = {int(x) for body in before for x in re.findall(r"^- #(\d+)$", body, re.M)}
    names = sorted({*rest_, *(named & set(numbers))})
    if before and (not many or mode == "close"):   # "They are closed" stays true of all it names, or is not said
        mode = "close" if any(CLOSED in body for body in before) else "notice"
    text, wrote = summary(mode, names), True
    if old and not names:
        write(f"issues/comments/{old['id']}", "DELETE", raw=True)
    elif old and old["body"] != text:
        write(f"issues/comments/{old['id']}", "PATCH", {"body": text})
    elif not old and names and (many or orphans):
        if host is None:
            raise sd.Doubt("no pull request left for the summary")
        write(f"issues/{host}/comments", "POST", {"body": text})
    else:
        wrote = False
    for c in orphans:
        write(f"issues/comments/{c['id']}", "DELETE", raw=True)
    return wrote or bool(orphans)


def unlist(gone, numbers, hosts):
    """Takes the numbers gone out of the summary of their burst; numbers and hosts: as summarize(), what is left of them."""
    def do():
        found = [comment_of(n, MARKER) for n in gone]
        return summarize(numbers, hosts, [], {}, "notice", [c for c in found if c and SUMMARY in c["body"]])
    insist(gone[0], "take it out of the summary of its burst", do, lambda: not do())


def answered_in_hour(pr):
    """The author's answered pull requests of the same UTC hour, oldest first."""
    out, hour = [], hour_of(pr)[1]
    for page in range(1, 11):
        rows = rest(f"repos/{sd.REPO}/issues?creator={urllib.parse.quote(author(pr))}&labels={LABEL}&state=all&sort=created"
                    f"&direction=desc&per_page=100&page={page}", expect=list)
        out += [r["number"] for r in rows if str(r["created_at"])[:13] == hour]
        if len(rows) < 100 or str(rows[-1]["created_at"])[:13] < hour:
            break
    if pr["number"] not in out:   # it has the label
        raise sd.Doubt("the author's list of answered pull requests came back short")
    return sorted(out)


def dead_no_more(pr):
    """Just before its answer is taken back: at main's current commit, with the head that was looked at."""
    cur = current(pr["number"])
    if not labelled(cur) or sd.pr_head(cur) != pr["head"]["sha"]:
        return False
    if cur.get("merged"):
        return True
    refresh()
    exempt(_main["rev"])   # a doubt when that commit cannot be read: a file "not there" would mean nothing
    return cur.get("state") == "open" and not verdict(cur)


def release(prs):
    """Takes back the answers of these pull requests of one author and hour, dead no more: the comment or the line in the
    summary, the label last (a run cut short is taken up again by the next pass). The numbers it did."""
    prs = [pr for pr in prs if dead_no_more(pr)]
    said = {pr["number"]: comment_of(pr["number"], MARKER) for pr in prs}
    listed = [n for n, c in said.items() if c is None or SUMMARY in c["body"]]
    if listed:
        others = [n for n in answered_in_hour(prs[0]) if n not in said]
        unlist(listed, others, others[BURST - 1:] + others[:BURST - 1])   # most likely the 4th of the burst, one gone
    for n, c in said.items():
        if n not in listed:
            insist(n, "delete its comment", lambda: write(f"issues/comments/{c['id']}", "DELETE", raw=True),
                   lambda: comment_of(n, MARKER) is None)
        insist(n, f"take the label {LABEL} off", lambda: write(f"issues/{n}/labels/{LABEL}", "DELETE", expect=list),
               lambda: not labelled(current(n)))
        print(f"#{n}: not dead any more, its answer is taken back", flush=True)
    return set(said)


def pushed_since(since, seen):
    """The answered pull requests opened before the pass's window and changed in it: the run of a push may have been
    replaced by a newer one."""
    rows = rest(f"repos/{sd.REPO}/issues?labels={LABEL}&state=open&sort=updated&direction=desc"
                f"&since={since:%Y-%m-%dT%H:%M:%SZ}&per_page=100", expect=list)
    return [rest(f"repos/{sd.REPO}/pulls/{r['number']}", expect=dict) for r in rows if "pull_request" in r and r["number"] not in seen]


def run_pass(hours, mode, now=None):
    room()
    now = now or dt.datetime.now(dt.timezone.utc)
    since = (now - dt.timedelta(hours=hours)).replace(minute=0, second=0, microsecond=0)   # whole hours: hour_of()
    rows, whole = opened_since(since)
    if whole >= now:
        raise sd.Doubt(f"more than {MAX_PAGES * 100:,} pull requests in the last hour")
    prs = [p for p in rows if not p.get("merged_at")]
    # main's copy of each title's files, read ahead a few at a time: the rest of the pass finds them in the cache
    with ThreadPoolExecutor(8) as pool:
        for f in [pool.submit(read_ahead, pr) for pr in prs]:
            if isinstance(f.exception(), sd.RateLimited):
                pool.shutdown(cancel_futures=True)
                raise f.exception()
    dead, undecided = {}, 0   # (author, hour) -> {number: (pull request, files or None when answered before)}
    gone = {}                 # (author, hour) -> the answered ones that are dead no more
    writes = mode in ("notice", "close")
    for pr in rows:   # every verdict before the first refresh(): what was read ahead is the branch's
        n, files = pr["number"], None
        try:
            if labelled(pr):
                if pr.get("merged_at") or pr["state"] == "open" and not still_answered(pr):
                    gone.setdefault(hour_of(pr), []).append(pr)
                    continue
            elif not pr.get("merged_at"):
                files = verdict(pr, thorough=False)
        except sd.Doubt as e:
            undecided += 1
            print(f"#{n}: undecided: {e.args[0]}")
            continue
        if files:
            print(f"#{n}: dead: {files[0][0]}: {files[0][1]}")   # to be checked by hand before notice or close
        if files or labelled(pr):
            dead.setdefault(hour_of(pr), {})[n] = (pr, files)
    if writes and hours >= 24:
        try:
            for pr in pushed_since(since, {r["number"] for r in rows}):
                if labelled(pr) and not still_answered(pr):
                    gone.setdefault(hour_of(pr), []).append(pr)
        except sd.Doubt as e:
            print(f"older ones changed since: not read: {e.args[0]}")
    left, late, closed = MAX_ANSWERS, 0, set()
    for key, group in gone.items() if writes else ():
        room()
        done = set()
        try:
            done = release(group[:left])
        except sd.Doubt as e:
            print(f"#{group[0]['number']}: its answer is not taken back: {e.args[0]}")
        left -= len(group[:left])
        for pr in group:   # main's current commit says otherwise, or a doubt: answered, as before
            if pr["number"] not in done and not pr.get("merged_at") and when(pr["created_at"]) >= whole:
                dead.setdefault(key, {})[pr["number"]] = (pr, None)
    for group in dead.values() if writes else ():
        numbers = sorted(group)
        fresh = [n for n in numbers if group[n][1] and group[n][0]["state"] == "open"]
        late += max(0, len(fresh) - left)
        fresh = fresh[:left]
        left -= len(fresh)
        rest_ = [n for n in numbers[BURST:] if n in fresh or group[n][1] is None]   # each has the label, or gets it now
        many = {n: group[n][0] for n in fresh if n in rest_}
        if len(numbers) > BURST:   # the summary, before its labels; without new ones too: it may name one that left
            try:
                room()
                if many:
                    refresh()
                    out = [n for n in many if not all_dead(many[n])]   # main changed since the verdict
                    numbers, rest_, fresh = ([n for n in x if n not in out] for x in (numbers, rest_, fresh))
                    many = {n: pr for n, pr in many.items() if n not in out}
                hosts = [n for n in numbers if n in many or group[n][1] is None]
                summarize(numbers, hosts, rest_, many, mode)
            except sd.Doubt as e:
                undecided += len(many)
                print(f"#{numbers[-1]} and the rest of its burst: not answered: {e.args[0]}")
                fresh = [n for n in fresh if n not in rest_]
        for n in fresh:
            room()
            pr, files = group[n]
            try:
                done = answer(pr, mode, None if n in rest_ else lambda m: single(m, files))
                if done == "close":
                    closed.add(n)
                elif done is None and n in rest_:   # the summary, posted a moment ago, names it
                    numbers.remove(n)
                    hosts.remove(n)
                    unlist([n], numbers, hosts)
            except sd.Doubt as e:
                undecided += 1
                print(f"#{n}: not answered: {e.args[0]}")
    every = [pr for group in dead.values() for pr, _ in group.values()]
    still = sum(p["state"] == "open" and p["number"] not in closed for p in every)
    if late:
        print(f"{late} left for the next pass")
    partial = whole > since
    name, span = ("dead door partial", int((now - whole).total_seconds() // 3600)) if partial else ("dead door", hours)
    line = f"{name}: mode={mode} hours={span:g} opened={len(every)} open={still} undecided={undecided}"
    print(line)
    return line


def main(argv=None):
    ap = argparse.ArgumentParser()
    what = ap.add_mutually_exclusive_group(required=True)
    what.add_argument("--event")
    what.add_argument("--answer")
    what.add_argument("--pass", dest="hours", type=float)
    a = ap.parse_args(argv)
    mode = (os.environ.get("DEAD_DOOR") or "off").strip().lower()
    if mode not in MODES or mode == "off" or (mode == "count" and a.hours is None):
        print(f"dead door: {mode if mode in MODES else 'unknown mode'}: nothing to do")
        return 0
    sd.PROOFLEN["source"] = Path(HERE, "prooflen.py").read_text(encoding="utf-8")   # main's, as the merger runs it
    try:
        if a.hours is None:
            event = json.loads(Path(a.event or a.answer).read_text(encoding="utf-8"))
            out = run_event(event, mode, answering=bool(a.answer))
            if out and os.environ.get("GITHUB_OUTPUT"):
                with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
                    f.write(f"{out}=1\n")
            return 0
        line = run_pass(a.hours, mode)
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
                f.write(line + "\n")
        return 0
    except (sd.Doubt, sd.RateLimited, LookupError, TypeError, ValueError, AttributeError) as e:   # the others: not the
        # answer GitHub documents. A run started by an event is a check on somebody's pull request: no failure of theirs,
        # the hourly pass takes it up
        why = " ".join(str(e.args[0] if e.args else type(e).__name__).split())[:200]
        print(f"::warning title=Dead door::{'left to the pass' if a.hours is None else 'pass stopped'}: {why}")
        return 0 if a.hours is None or os.environ.get("GITHUB_EVENT_NAME") == "pull_request_target" else 1


if __name__ == "__main__":
    sys.exit(main())
