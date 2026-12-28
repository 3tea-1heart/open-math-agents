"""Merge reviewed one-file pull requests one by one with GitHub's REST merge, for the group leader (tools/rest_merge.sh).

  rest_merge.py <git dir> <main> <seconds> <switch file> < "<commit>\t<pull request>\t<head>\t<path>\t<request>\t<request file>" lines
      <commit>: the merge that tools/git_merge.sh built and checked here for this request, on <main> or on an earlier one
      of the same group. Only its subject, message and new file are used: GitHub makes its own merge commit, with the
      same subject and the same two parents (main, then the reviewed head).
Prints one line as soon as each is known:
  OK<tab><request><tab><merge commit>     merged by us; the commit was read again: second parent the head, one new file, our bytes
  DEFER<tab><request>                     not known, or not this review's pull request any more: to be reviewed again
  END<tab><word>                          done, time, moved (main is not the one checked), wait (try again in some minutes),
                                          stop (a limit or a refusal of GitHub's: not again until a person renews the switch)
A request that is not named was not merged and keeps its turn.

Right before each merge: the switch is the same, the pull request is open, into main, no draft, one file, still at the reviewed head, and
main is the checked main with only our own merges after it. GitHub itself refuses the merge when the head is another (sha).
It cannot be told which main to merge on: what lands between the last read and the merge is seen after it, and ends the series.
A merge without an answer is looked for on the pull request. It is not sent again here.

Merges are sent with the job's GITHUB_TOKEN, as the Git pushes are (the App's would start the push workflows), reads with
the App's. No answer of GitHub's is printed, only its status code.
"""
import json
import os
import re
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from api_objects import BAD, OID, ZERO, Api, NoAnswer, git  # noqa: E402

PATH = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean")
PAUSE = float(os.environ.get("OMA_REST_MERGE_PAUSE") or 2)


def say(*words):
    print(*words, sep="\t", flush=True)


def ask(path, seconds, method="GET", body=None, own=False):
    """GitHub's status (0: none), headers and answer. own: with the job's GITHUB_TOKEN, else with the App's."""
    args = ["api", "-i", "--hostname", "github.com", "-X", method, path, *(["--input", "-"] if body is not None else [])]
    env = dict(os.environ)
    if own:
        env["GH_TOKEN"], command = os.environ["GH_TOKEN_BASE"], [os.environ["GH_BIN"], *args]
    else:
        command = ["bash", "-c", 'gh "$@"', "_", *args]
    try:
        said = subprocess.run(command, input=None if body is None else json.dumps(body).encode(), env=env,
                              stdin=subprocess.DEVNULL if body is None else None, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, timeout=seconds).stdout
    except (OSError, subprocess.SubprocessError):
        return 0, b"", {}
    head, _, text = said.replace(b"\r\n", b"\n").partition(b"\n\n")
    status = re.match(rb"HTTP/[0-9.]+ ([0-9]{3})\b", head)
    try:
        answer = json.loads(text)
    except ValueError:
        answer = {}
    return int(status[1]) if status else 0, head, answer if isinstance(answer, dict) else {}


class Rest(Api):
    def once(self, path):   # (Api.get asks again when this raises)
        seconds = self.take()
        status, head, answer = ask(f"repos/{self.repository}/{path}", min(15, seconds))
        self.heed(head)
        if status != 200:
            raise subprocess.CalledProcessError(1, "gh", head)
        return answer

    def main(self):
        said = self.get("git/ref/heads/main")
        if said["ref"] != "refs/heads/main" or said["object"]["type"] != "commit" or not OID.fullmatch(said["object"]["sha"]):
            raise NoAnswer("main")
        return said["object"]["sha"]


def built(directory, commit, head, path):
    """(subject, message, blob) of the merge built here, or None: only a new file, whole, of the reviewed head."""
    top, _, text = git(directory, "cat-file", "commit", commit).decode("utf-8", "replace").partition("\n\n")
    if re.findall(r"(?m)^parent ([0-9a-f]{40})$", top)[1:] != [head]:
        return None
    change = git(directory, "diff-tree", "-r", "--no-renames", "--raw", "--no-abbrev", "-z", f"{commit}^1", commit).decode("utf-8").split("\0")
    meta = change[0].split()
    if len(change) != 3 or change[1] != path or len(meta) != 5 or meta[1] != "100644" or meta[4] != "A" or meta[3] == ZERO:
        return None
    subject, _, message = text.partition("\n")
    return "".join(c for c in subject if c.isprintable()).strip(), message.strip("\n"), meta[3]


def merged_as(api, sha, head, path, blob, pull):
    """The main under GitHub's merge commit when it is exactly the reviewed merge, None when it is another change, "" when
    it changes nothing (the same file landed from elsewhere in the last moment: no credit). Raises: not read."""
    said = api.get(f"commits/{sha}")
    parents, files = [p["sha"] for p in said["parents"]], said["files"]
    if said["sha"] == sha and len(parents) == 2 and parents[1] == head and files == []:
        return ""
    subject = said["commit"]["message"].split("\n")[0]
    # (another writer can land the same head as its own commit: only the one that names this pull request is ours)
    if not subject.endswith(f" (#{pull})") or re.match(r"\[(batch|site)\]", subject, re.I):
        return False
    if said["sha"] != sha or len(parents) != 2 or parents[1] != head or len(files) != 1:
        return None
    return parents[0] if (files[0]["filename"], files[0]["status"], files[0]["sha"]) == (path, "added", blob) else None


def fresh(note):
    """GitHub refused this head in the last half hour ("not mergeable" can pass)."""
    try:
        return time.time() - os.stat(note).st_mtime < 1800
    except OSError:
        return False


def series(api, directory, main, control, rows):
    with open(control, encoding="ascii") as text:
        switch = text.read()
    space = 60 / int((switch.split()[2:] or ["1"])[0])
    clock, refused_notes = os.environ["OMA_REST_MERGE_CLOCK"], os.environ["OMA_REST_MERGE_REFUSED"]
    lost = refused = 0
    for commit, pull, head, path, request, file in rows:
        if not (OID.fullmatch(commit) and OID.fullmatch(head) and re.fullmatch("[1-9][0-9]{0,8}", pull) and PATH.fullmatch(path)):
            raise NoAnswer("rows")
        note = f"{refused_notes}/{pull}.{head}"
        work = None if fresh(note) else built(directory, commit, head, path)
        # (our own title for main, as a push would have it: never one that the site and batch lanes' readers take for theirs)
        if work is None or not work[0].endswith(f" (#{pull})") or work[0].lower().startswith(("[site]", "[batch]")):
            continue
        for again in (0, 1):
            try:
                with open(clock, encoding="ascii") as text:
                    wait = min(space, float(text.read(20)) + space - time.time())
            except (FileNotFoundError, ValueError):
                wait = 0
            if max(0, wait) + 45 > api.end - time.monotonic():
                return "time"
            time.sleep(max(0, wait))
            if not os.path.exists(file):   # (its worker took it back)
                break
            said = api.get(f"pulls/{pull}")
            if (said["number"] != int(pull) or said["state"] != "open" or said["draft"] or said["base"]["ref"] != "main"
                    or said["head"]["sha"] != head or said["changed_files"] != 1):
                say("DEFER", request)
                break
            with open(control, encoding="ascii") as text:
                if text.read() != switch or int(switch.split()[1]) <= time.time():
                    return "done"
            if api.main() != main:
                return "moved"
            with open(clock, "w", encoding="ascii") as text:
                text.write(str(int(time.time())))
            body = {"sha": head, "merge_method": "merge", "commit_title": work[0], "commit_message": work[1]}
            status, top, answer = ask(f"repos/{api.repository}/pulls/{pull}/merge", 30, "PUT", body, own=True)
            words = str(answer.get("message", "")).lower()
            sha = answer.get("sha") if status == 200 and answer.get("merged") is True else None
            print(f"rest merge: #{pull} HTTP {status}", file=sys.stderr)
            if status in (401, 429) or (status == 403 and "not accessible by integration" not in words) or (
                    status != 200 and re.search(rb"(?im)^retry-after:", top)):
                if status not in range(200, 500):
                    say("DEFER", request)
                return "stop"
            if status in (403, 404, 405, 409, 422):   # (a plain no: nothing was merged)
                if status == 405 and "base branch was modified" in words and not again:
                    time.sleep(PAUSE)
                    continue
                if status == 409:
                    say("DEFER", request)
                    break
                os.makedirs(refused_notes, exist_ok=True)
                with open(note, "w", encoding="ascii"):
                    pass
                say("DEFER", request)   # (not in the way of the others, tools/rest_merge.sh leaves it out for half an hour)
                refused += status != 403   # (this token may not merge that one: it says nothing about the next)
                if refused >= 3:
                    return "wait"
                break
            for n in range(4):   # no answer: did it land?
                if sha:
                    break
                time.sleep(PAUSE * (n + 1))
                try:
                    late = api.get(f"pulls/{pull}")
                except BAD:
                    continue
                if late["merged"] is True and late["head"]["sha"] == head:
                    sha = late["merge_commit_sha"]
            if not sha or not OID.fullmatch(sha):
                say("DEFER", request)
                lost += 1
                if lost >= 3:
                    return "wait"
                break
            try:
                under = merged_as(api, sha, head, path, work[2], pull)
            except BAD:
                say("DEFER", request)   # (merged, not proven: the next review reads the closed pull request and credits it)
                return "wait"
            if not under:
                say("DEFER", request)
                if under is False:
                    print(f"rest merge: #{pull}'s head landed as another writer's commit: not credited here", file=sys.stderr)
                    return "moved"
                if under == "":
                    print(f"rest merge: #{pull} added nothing: the same file was on main first", file=sys.stderr)
                    return "moved"
                print(f"rest merge: #{pull} is merged as another change than the reviewed one: look at it", file=sys.stderr)
                return "stop"
            say("OK", request, sha)
            refused = lost = 0
            if under != main:   # (kept and credited, but merged on a main that this group was not checked on)
                print(f"rest merge: #{pull} was merged on {under[:12]}, checked on {main[:12]}", file=sys.stderr)
                return "moved"
            main = sha
            break
    return "done"


def run(args):
    directory, main, seconds, control = args
    if not OID.fullmatch(main):
        raise NoAnswer("arguments")
    api = Rest(os.environ["REPO"], int(seconds))
    api.left = 600
    rows = [line.split("\t") for line in sys.stdin.read().split("\n") if line]
    try:
        return series(api, directory, main, control, rows)
    finally:
        print(f"rest merge: calls={api.made}", file=sys.stderr)


if __name__ == "__main__":
    try:
        say("END", run(sys.argv[1:]))
    except BAD as error:   # (a read before a merge: nothing was sent for that request)
        print(f"rest merge: ended ({type(error).__name__}: {str(error)[:60] if isinstance(error, NoAnswer) else '-'})", file=sys.stderr)
        say("END", "wait")
