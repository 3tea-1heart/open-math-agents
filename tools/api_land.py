"""Put the group's chain of merges on main with GitHub's REST Git calls, for the group leader (tools/rest_merge.sh), while Git
pushes are refused.

  api_land.py <git dir> <main> <tip> <seconds> <switch file>
      <main>..<tip>: the merges that tools/git_merge.sh built and checked here for a push, each with the main before it and a
      reviewed head as its parents and one proof file as its change.
Each tree and each commit is made again on GitHub from what it already has (main's tree and the heads' files), a commit with the
same words, names and dates, so with the SAME id: any other id ends it. Then one update of main to <tip>, never forced,
right after main was read again as <main>. The commits that land are the ones a push would have landed, so nothing after the
push changes.
Prints one line, "<word>[<tab><commit>]":
  landed   main was updated to <tip>
  moved    main is another one, nothing of ours is on it
  lost     the update has no answer: only a read of main tells
  refused  GitHub does not take this commit (or its tree), main was not asked to change
  unsent   not done in the time, or no answer: main was not asked to change
  limit    a limit of GitHub's, or ("hour") this hour's calls are made: main was not asked to change. A group starts only when
           its calls fit in OMA_API_LAND_HOUR (440); with the calls asked again and the merges one by one, OMA_CONTENT_HOUR (480)
  stop     another id than ours, or an unexpected refusal: not again until a person renews the switch

Everything is sent with the job's GITHUB_TOKEN, as the Git pushes are, and as tools/review_vote.py makes its commits on main
(an update of main by the App would start the push workflows). A tree or a commit made twice is the same one, so an unanswered
one is asked again. Objects that never reach main are in no branch. No answer of GitHub's is printed, only its status.
"""
import concurrent.futures
import datetime
import os
import re
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from api_objects import BAD, OID, ZERO, NoAnswer, git, number, oid_of  # noqa: E402
from rest_merge import PATH, PAUSE, Rest, ask, content_left, content_sent  # noqa: E402

PERSON = re.compile(r"(.+) <([^<>\n]+)> ([0-9]{9,10}) ([+-])([0-9]{2})([0-9]{2})")


class End(Exception):
    """The word to print, and the commit it is about."""


def person(line):
    name, mail, at, sign, hours, minutes = PERSON.fullmatch(line).groups()
    zone = datetime.timezone((-1 if sign == "-" else 1) * datetime.timedelta(hours=int(hours), minutes=int(minutes)))
    return {"name": name, "email": mail, "date": datetime.datetime.fromtimestamp(int(at), zone).isoformat().replace("+00:00", "Z")}


def chain(directory, main, tip):
    """[(commit, its tree, what makes it, the file's entry)], the oldest first. NoAnswer for anything but our own merges."""
    found, at = [], tip
    while at != main:
        if len(found) >= 40:
            raise NoAnswer("chain")
        data = git(directory, "cat-file", "commit", at)
        top, _, message = data.decode("utf-8").partition("\n\n")
        lines = [line.split(" ", 1) for line in top.split("\n")]
        if [line[0] for line in lines] != ["tree", "parent", "parent", "author", "committer"] or oid_of("commit", data) != at:
            raise NoAnswer("commit")
        tree, before, head = (line[1] for line in lines[:3])
        change = git(directory, "diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", before, at).decode("utf-8").split("\0")
        meta = change[0].split()
        if len(change) != 3 or not PATH.fullmatch(change[1]) or meta[1] != "100644" or meta[4] not in ("A", "M") or meta[3] == ZERO:
            raise NoAnswer("change")
        if any(not OID.fullmatch(oid) for oid in (tree, before, head)):
            raise NoAnswer("ids")
        found.append((at, tree, {"message": message, "tree": tree, "parents": [before, head], "author": person(lines[3][1]),
                                 "committer": person(lines[4][1])},
                      {"path": change[1], "mode": "100644", "type": "blob", "sha": meta[3]}))
        at = before
    if not found:
        raise NoAnswer("chain")
    return found[::-1]


class Land:
    def __init__(self, repository, seconds):
        self.api, self.made, self.answers, self.lock = Rest(repository, seconds), 0, {}, threading.Lock()
        self.unsure = False   # (an update of main without an answer: only a read of main tells whether it landed)

    def send(self, method, path, body):
        """(status, answer, whether it is a limit) of one call that changes something, sent once."""
        seconds = self.api.end - time.monotonic()
        if seconds < 1:
            raise End("unsent")
        with self.lock:
            content_sent()
            self.made += 1
        status, top, answer = ask(f"repos/{self.api.repository}/{path}", min(30, seconds), method, body, own=True)
        with self.lock:
            self.answers[status] = self.answers.get(status, 0) + 1
        words = str(answer.get("message", "")).lower()
        left = re.search(rb"(?im)^x-ratelimit-remaining: *([0-9]+)$", top)
        return status, answer, status not in (200, 201) and bool(
            status == 429 or re.search(rb"(?im)^retry-after:", top) or "rate limit" in words or (left and int(left[1]) == 0))

    def make(self, path, body, oid, commit):
        """The object <oid> on GitHub."""
        for again in range(3):
            if again:
                with self.lock:
                    if content_left(number("OMA_CONTENT_HOUR", 480)) < 1:
                        raise End("limit", "hour")
            status, answer, limited = self.send("POST", path, body)
            if limited:
                raise End("limit")
            if status in (200, 201):
                if answer.get("sha") != oid:
                    raise End("stop", commit)
                return
            if 400 <= status < 500 and status not in (408, 409):   # (409: GitHub is busy with the repository)
                raise End("stop" if status == 401 else "refused", commit)
            time.sleep(PAUSE * (again + 1))
        raise End("unsent")


def land(work, directory, main, tip, control):
    api = work.api
    with open(control, encoding="ascii") as text:
        switch = text.read()
    todo = chain(directory, main, tip)
    if api.main() != main:
        raise End("moved")
    if content_left(number("OMA_API_LAND_HOUR", 440)) < 2 * len(todo) + 1:   # (what is left is for the merges one by one)
        raise End("limit", "hour")
    base, began = git(directory, "rev-parse", f"{main}^{{tree}}").decode().strip(), time.monotonic()
    # Every tree is main's with the files so far, so none waits for another. (a path twice: the later file)
    entries, files = {}, []
    for _, _, _, entry in todo:
        entries[entry["path"]] = entry
        files.append(list(entries.values()))
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        made = [pool.submit(work.make, "git/trees", {"base_tree": base, "tree": some}, one[1], one[0]) for one, some in zip(todo, files)]
        try:
            for one in made:
                one.result()
        except BaseException:
            pool.shutdown(cancel_futures=True)
            raise
    trees = time.monotonic()
    for commit, _, body, _ in todo:
        work.make("git/commits", body, commit, commit)
    print(f"api land: {len(todo)} merges, trees {trees - began:.1f}s, commits {time.monotonic() - trees:.1f}s", file=sys.stderr)
    for _ in (0, 1):   # (the same update twice changes main once)
        if api.end - time.monotonic() < 20:
            raise End("unsent")
        with open(control, encoding="ascii") as text:
            if text.read() != switch or int(switch.split()[1]) <= time.time():
                raise End("unsent")
        now = api.main()
        if now == tip:
            return
        if now != main:
            raise End("moved")
        before, work.unsure = work.unsure, True
        status, answer, limited = work.send("PATCH", "git/refs/heads/main", {"sha": tip, "force": False})
        if status == 200 and answer["object"]["sha"] == tip:
            return
        plain = 400 <= status < 500 and status not in (408, 409)
        if plain:   # (this one changed nothing)
            work.unsure = before
        if limited:
            raise End("limit")
        if plain:
            # (another writer was first: GitHub says so in more than one way, main says it for sure)
            raise End("moved" if status == 422 and api.main() != main else "stop")
        time.sleep(PAUSE)
    raise End("unsent")


def run(args):
    directory, main, tip, seconds, control = args
    if not OID.fullmatch(main) or not OID.fullmatch(tip):
        raise NoAnswer("arguments")
    work = Land(os.environ["REPO"], int(seconds))
    try:
        land(work, directory, main, tip, control)
        said = ("landed",)
    except End as end:
        said = ("lost",) if work.unsure else end.args
    except BAD as error:   # (a read, or something here)
        print(f"api land: ended ({type(error).__name__}: {str(error)[:60] if isinstance(error, NoAnswer) else '-'})", file=sys.stderr)
        said = ("lost" if work.unsure else "unsent",)
    answers = ",".join(f"{status}:{n}" for status, n in sorted(work.answers.items()))
    print(f"api land: {said[0]} calls={work.made} answers={answers or '-'}", file=sys.stderr)
    print(*said, sep="\t", flush=True)
    return 0 if said[0] == "landed" else 1


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]))
