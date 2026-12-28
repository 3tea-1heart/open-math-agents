#!/usr/bin/env python3
"""tools/dead_door.py against a stubbed GitHub (no network): only a pull request opened for a file already on main, and
not a shorter replacement, is answered, once; a burst gets one summary; off and count write nothing; what cannot be known
for certain is left alone."""
import contextlib
import datetime as dt
import hashlib
import http.client
import io
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

os.environ["REPO"] = "o/r"
os.environ["WRITE_GAP"] = "0"
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import dead_door as dd  # noqa: E402
import sweep_dead as sd  # noqa: E402

REAL_FETCH = dd.fetch

LONG = "theorem OMA.solution : True := by\n" + "  trivial\n" * 40
SAME = "-- mine\ntheorem OMA.solution : True := by\n" + "  trivial\n" * 40
SHORT = "theorem OMA.solution : True := trivial\n"
NO = "theorem OMA.disproof : True := by\n" + "  trivial\n" * 40
TIP = "a" * 40   # main after 01:20
OLD, NOW = "b" * 40, dt.datetime(2026, 12, 28, 1, 30, tzinfo=dt.timezone.utc)


class World:
    """Pull requests, comments, labels and texts by (rev, path). Every REST call and write is recorded."""

    def __init__(self):
        self.prs, self.files, self.comments, self.text, self.calls, self.writes = {}, {}, {}, {}, [], []
        self.fail, self.left, self.raw_down = {}, 900, False
        self.pushes = [("2026-12-28T01:20:00Z", TIP), ("2026-12-27T00:00:00Z", OLD), ("2026-12-20T00:00:00Z", "9" * 40)]
        # short: a list cut to its first rows; before: called ahead of each REST call; spend: calls count against left
        self.events, self.lost = [], ""   # (number, event); a call that is done but whose answer is lost
        self.short, self.before, self.spend = {}, lambda call: None, False
        for src in sd.REVIEW_FILES:
            self.text["main", src] = json.dumps({"flagged": {"flagged-1": {}}})
        self.text["main", sd.HOLD_FILE] = "# held\n77\n"
        for src in ("content/cs/problems.json", "content/chemistry/problems.json"):
            self.text["main", src] = json.dumps({"problems": [{"id": "cs-old", "withdrawn": "settled"}, {"id": "mo-1"}]})
        self.stale = {}   # what raw.githubusercontent.com still answers for the branch (max-age=300), not for a commit

    def main(self, path, text, landed_after=False):
        self.text["main", path] = text
        if not landed_after:
            self.text[OLD, path] = text

    def pr(self, n, path, text, title=None, status="added", who="ann", at="2026-12-28T01:05:00Z", more=(), **kw):
        sha = f"{n:040d}"
        self.prs[n] = {"number": n, "title": title or Path(path).stem, "state": "open", "draft": False, "labels": [],
                       "author_association": "CONTRIBUTOR", "changed_files": 1 + len(more), "user": {"login": who}, "created_at": at, "merged_at": None,
                       "base": {"ref": "main", "sha": OLD}, "head": {"sha": sha}, **kw}
        self.files[n] = [{"filename": p, "status": status} for p in (path, *more)]
        self.text[sha, path] = text
        self.comments[n] = []

    def tip(self):
        """main's commit now: another one after each change of its files, and it keeps the texts it had."""
        now = {path: text for (rev, path), text in self.text.items() if rev == "main"}
        sha = hashlib.sha1(json.dumps(now, sort_keys=True).encode()).hexdigest()
        self.text.update({(sha, path): text for path, text in now.items()})
        return sha

    def fetch(self, url):
        if self.raw_down:   # a code: that answer for every text; a word: a refusal (429) of the texts with it in their name
            if self.raw_down is True or isinstance(self.raw_down, int):
                return 503 if self.raw_down is True else self.raw_down, ""
            if self.raw_down in url:
                return 429, ""
        rev, path = re.fullmatch(re.escape(f"{dd.RAW}/o/r/") + r"([^/]+)/(.+)", url).groups()
        text = self.stale.get(path, self.text.get((rev, path))) if rev == "main" else self.text.get((rev, path))
        return (404, "") if text is None else (200, text)

    def run(self, cmd, inp):
        method, path = cmd[3], cmd[4]
        self.calls.append((method, path))
        self.before(f"{method} {path}")
        self.left -= self.spend and path != "rate_limit"
        rc, out, err = self.answer(method, path, inp)
        for key, n in self.short.items():
            if key in path and method == "GET":
                out = json.dumps(json.loads(out)[:n])
        return rc, out, err

    def answer(self, method, path, inp):
        got = self.done(method, path, inp)
        return (1, "", "gh: Bad Gateway (HTTP 502)") if self.lost and self.lost in f"{method} {path}" else got

    def done(self, method, path, inp):
        for key, err in self.fail.items():
            if key in f"{method} {path}":
                return 1, "", err
        ok = lambda x: (0, json.dumps(x), "")
        if path == "rate_limit":
            return ok({"resources": {"core": {"remaining": self.left}}})
        q, body = path.split("?")[0].split("/")[3:], json.loads(inp) if inp else None
        if method != "GET":
            self.writes.append((method, "/".join(q), body))
            if q[-1] == "labels":
                self.prs[int(q[1])]["labels"] += [{"name": x} for x in body["labels"]]
                return ok(self.prs[int(q[1])]["labels"])
            if method == "DELETE" and q[1] == "comments":
                self.comments = {n: [c for c in cs if c["id"] != int(q[2])] for n, cs in self.comments.items()}
                return 0, "", ""
            if method == "DELETE":
                self.prs[int(q[1])]["labels"] = []
                return ok([])
            if q[-1] == "comments":
                c = {"id": 1000 + len(self.writes), "body": body["body"], "user": {"login": dd.BOT}}
                self.comments[int(q[1])].append(c)
                return ok(c)
            if q[0] == "issues":
                c = next(c for cs in self.comments.values() for c in cs if c["id"] == int(q[2]))
                c["body"] = body["body"]
                return ok(c)
            self.prs[int(q[1])]["state"] = body["state"]
            self.events.append((int(q[1]), "closed" if body["state"] == "closed" else "reopened"))
            return ok(self.prs[int(q[1])])
        if q[0] == "contents":
            rev = path.split("ref=")[1]
            text = self.text.get((rev, "/".join(q[1:])))
            return (1, "", "gh: Not Found (HTTP 404)") if text is None else (0, text, "")
        if q[0] == "git":
            return ok({"object": {"type": "commit", "sha": self.tip()}})
        if q[0] == "activity":
            rows = json.dumps([{"timestamp": at, "after": sha, "activity_type": "push"} for at, sha in self.pushes])
            return 0, "HTTP/2.0 200 OK\nEtag: x\n\n" + rows, ""
        if q[0] == "commits":
            return ok([{"sha": "c" * 40, "commit": {"message": "proof: x (#12)"}}])
        if q == ["pulls"]:
            page = int(path.rsplit("page=", 1)[1])
            old = {"number": 1, "title": "old", "created_at": "2026-01-01T00:00:00Z", "merged_at": None, "state": "closed"}
            rows = [*sorted(self.prs.values(), key=lambda p: -p["number"]), old][(page - 1) * 100:page * 100]
            return ok([{k: v for k, v in p.items() if k != "changed_files"} for p in rows])
        if q == ["issues"]:
            who, page = re.search(r"creator=(\w+)", path), re.search(r"&page=(\d+)", path)
            rows = [{k: v for k, v in p.items() if k != "head"} | {"pull_request": {}} for _, p in sorted(self.prs.items(), reverse=True)
                    if (not who or p["user"]["login"] == who[1]) and ("state=open" not in path or p["state"] == "open")
                    and ("labels=" not in path or dd.labelled(p))]
            return ok(rows[int(page[1]) * 100 - 100:int(page[1]) * 100] if page else rows)
        if q[-1] == "events":
            return ok([{"event": e, "actor": {"login": dd.BOT}} for n, e in self.events if n == int(q[1])])
        if q[-1] == "files":
            return ok(self.files[int(q[1])])
        if q[-1] == "comments":
            return ok(self.comments[int(q[1])])
        return ok({**self.prs[int(q[1])], "comments": len(self.comments[int(q[1])])})


class DeadDoor(unittest.TestCase):
    def setUp(self):
        self.w = World()
        self.fresh()
        for target, name, new in ((sd, "_run", self.w.run), (dd, "fetch", self.w.fetch), (sd.time, "sleep", lambda s: None),
                                  (sd, "REPO", "o/r"), (sd, "WRITE_GAP", 0)):
            p = mock.patch.object(target, name, new)
            p.start()
            self.addCleanup(p.stop)
        sd.PROOFLEN["source"] = (ROOT / "tools/prooflen.py").read_text(encoding="utf-8")

    def fresh(self):
        """A new process: nothing read yet."""
        for name in ("text_at", "exempt", "pushes", "last_change"):
            if hasattr(dd, name):
                getattr(dd, name).cache_clear()
        getattr(dd, "_reads", {})["n"] = 0
        getattr(dd, "_refused", {})["n"] = 0
        getattr(dd, "_main", {})["rev"] = "main"

    def event(self, n, mode="notice", action="opened"):
        """Both jobs of the workflow; what the first one wrote to GITHUB_OUTPUT, but for "one"."""
        out = self.tool(n, mode, action)
        if "one=1" in out:
            self.assertEqual(self.tool(n, mode, action, "--answer"), "")
        return out.replace("one=1\n", "")

    def tool(self, n, mode="notice", action="opened", what="--event"):
        self.fresh()
        with tempfile.TemporaryDirectory() as d:
            Path(d, "e.json").write_text(json.dumps({"action": action, "pull_request": self.w.prs[n]}))
            Path(d, "out").touch()
            with mock.patch.dict(os.environ, {"DEAD_DOOR": mode, "GITHUB_OUTPUT": f"{d}/out"}):
                with contextlib.redirect_stdout(io.StringIO()) as self.out:
                    self.assertEqual(dd.main([what, f"{d}/e.json"]), 0)
            return Path(d, "out").read_text()

    def main_pass(self, hours="24", **env):
        """The exit code of the pass as the workflow runs it."""
        self.fresh()
        real = dd.run_pass
        with mock.patch.dict(os.environ, {"DEAD_DOOR": "notice", **env}), contextlib.redirect_stdout(io.StringIO()) as self.out, \
             mock.patch.object(dd, "run_pass", lambda h, mode: real(h, mode, NOW)):
            return dd.main(["--pass", hours])

    def pass_(self, mode="notice", hours=24):
        self.fresh()
        with contextlib.redirect_stdout(io.StringIO()) as self.out:
            return dd.run_pass(hours, mode, NOW)

    def untouched(self, n, **kw):
        self.assertEqual(self.event(n, **kw), "")
        self.assertEqual(self.w.writes, [], self.out.getvalue())

    def test_dead_is_answered_once(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.event(20)
        self.assertEqual([w[:2] for w in self.w.writes], [("POST", "issues/20/comments"), ("POST", "issues/20/labels")])
        body = self.w.writes[0][2]["body"]
        for part in ("proofs/mo-1.lean", "from #12", "points stay as they are", "next problem", "5% and 20 characters"):
            self.assertIn(part, body)
        self.assertEqual(self.w.prs[20]["state"], "open")
        self.event(20, action="synchronize")
        self.pass_()
        self.assertEqual(len(self.w.writes), 2)

    def test_a_live_one_costs_no_rest_request(self):
        self.w.pr(20, "proofs/mo-2.lean", LONG)
        self.untouched(20)
        self.assertEqual(self.w.calls, [])

    def test_a_shorter_proof_is_never_touched(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SHORT, status="modified")
        self.untouched(20)
        self.untouched(20, mode="close")
        self.assertEqual(self.w.calls, [])
        self.assertIn("opened=0 open=0", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_opened_before_the_other_landed_is_left(self):
        self.w.main("proofs/mo-1.lean", LONG, landed_after=True)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.untouched(20, mode="close", action="synchronize")
        self.assertIn("opened=0", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_its_own_merge_is_not_a_duplicate(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.text["main", "proofs/mo-1.lean"] = SHORT   # this very pull request just landed, not marked merged yet
        self.w.pr(20, "proofs/mo-1.lean", SHORT)
        self.untouched(20, mode="close")

    def test_an_exact_copy_and_a_reduction_are_dead(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.main("reductions/mo-1.R2.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", LONG)
        self.w.pr(21, "reductions/mo-1.R2.lean", SHORT)
        self.event(20)
        self.event(21)
        self.assertEqual(sorted(w[1] for w in self.w.writes if "comments" in w[1]), ["issues/20/comments", "issues/21/comments"])

    def test_left_alone(self):
        for path in ("proofs/mo-1.lean", "proofs/flagged-1.lean"):
            self.w.main(path, LONG)
        self.w.pr(20, "proofs/mo-1.lean", NO)                                      # a disproof
        self.w.pr(21, "proofs/mo-1.lean", SAME, draft=True)
        self.w.pr(22, "proofs/mo-1.lean", SAME, labels=[{"name": "needs-human-review"}])
        self.w.pr(23, "proofs/mo-1.lean", SAME, title="[batch] 1 file: mo-1")
        self.w.pr(24, "proofs/mo-1.lean", SAME, author_association="OWNER")
        self.w.pr(25, "proofs/flagged-1.lean", SAME)
        self.w.pr(77, "proofs/mo-1.lean", SAME)                                    # tools/merger_hold.txt
        self.w.pr(26, "proofs/mo-1.lean", SAME, more=["proofs/mo-new.lean"])       # one of its files is new
        self.w.pr(27, "proofs/mo-1.lean", SAME, more=["tools/x.py"])
        for n in sorted(self.w.prs):
            with self.subTest(n):
                self.untouched(n, mode="close")

    def test_the_title_does_not_decide(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME, title="My first try at this, please merge!")
        self.w.pr(21, "proofs/mo-9.lean", SAME, title="mo-1")   # its file is another, new one
        self.event(20)
        self.assertEqual(len(self.w.writes), 2)
        self.w.writes.clear()
        self.untouched(21, mode="close")

    def test_close_and_an_author_who_reopens(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.event(20, mode="close")
        self.assertEqual([w[1] for w in self.w.writes], ["issues/20/comments", "pulls/20", "issues/20/labels"])
        self.assertIn("is closed", self.w.writes[0][2]["body"])
        self.w.prs[20]["state"] = "open"
        self.event(20, mode="close", action="reopened")
        self.pass_("close")
        self.assertEqual(len(self.w.writes), 3)
        self.assertEqual(self.w.prs[20]["state"], "open")

    def test_a_shorter_push_takes_the_label_off(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.event(20)
        self.w.text[self.w.prs[20]["head"]["sha"], "proofs/mo-1.lean"] = SHORT
        self.event(20, action="synchronize")
        self.assertEqual(self.w.writes[-1][:2], ("DELETE", "issues/20/labels/already-on-main"))
        self.assertEqual(self.w.prs[20]["labels"], [])

    def test_changed_since_the_event(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        old = json.loads(json.dumps(self.w.prs[20]))
        for change in ({"head": {"sha": "f" * 40}}, {"state": "closed"}, {"draft": True}):
            with self.subTest(change):
                self.w.prs[20] = {**old, **change}
                with contextlib.redirect_stdout(io.StringIO()):
                    dd.run_event({"action": "opened", "pull_request": old}, "close", True)
                self.assertEqual(self.w.writes, [])

    def test_off_and_count_write_nothing(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        for mode in ("off", "", "count", "on"):
            self.untouched(20, mode=mode)
        self.assertEqual(self.w.calls, [])
        self.assertEqual(self.pass_("count"), "dead door: mode=count hours=24 opened=1 open=1 undecided=0")
        self.assertIn("#20: dead: proofs/mo-1.lean: yours is", self.out.getvalue())
        self.assertEqual(self.w.writes, [])

    def test_a_burst_gets_one_summary(self):
        for i in range(120):
            self.w.main(f"proofs/mo-{i}.lean", LONG)
            self.w.pr(100 + i, f"proofs/mo-{i}.lean", SAME)
        more = [self.event(n) for n in range(100, 110)]
        self.assertEqual(more, [""] * 3 + ["more=1\n"] * 7)
        self.assertEqual(sum("comments" in w[1] for w in self.w.writes), 3)
        self.assertIn("opened=120 open=120", self.pass_())
        self.assertEqual(sum(len(c) for c in self.w.comments.values()), 4)   # 3 single ones, 1 summary
        note = self.w.comments[103][0]["body"]
        self.assertIn(dd.SUMMARY, note)
        self.assertEqual(re.findall(r"^- #(\d+)$", note, re.M), [str(n) for n in range(103, 220)])
        self.assertTrue(all(dd.labelled(p) for p in self.w.prs.values()))
        # more in the same hour: the same comment is edited, nobody gets a second one
        self.w.main("proofs/mo-900.lean", LONG)
        self.w.pr(900, "proofs/mo-900.lean", SAME)
        self.assertEqual(self.event(900), "more=1\n")
        self.pass_()
        self.assertEqual(sum(len(c) for c in self.w.comments.values()), 4)
        self.assertIn("- #900", self.w.comments[103][0]["body"])
        n = len(self.w.writes)
        self.pass_()
        self.assertEqual(len(self.w.writes), n)

    def test_a_script_of_shorter_proofs_is_not_a_burst(self):
        """28 Dec: 72 pull requests of one author in 90 minutes, all for files on main, all shorter: 68 or more merged."""
        for i in range(72):
            self.w.main(f"proofs/mo-{i}.lean", LONG)
            self.w.pr(100 + i, f"proofs/mo-{i}.lean", SHORT)
            self.untouched(100 + i, mode="close")
        self.assertIn("opened=0 open=0", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_a_pass_answers_at_most_max_answers(self):
        for i in range(6):
            self.w.main(f"proofs/mo-{i}.lean", LONG)
            self.w.pr(100 + i, f"proofs/mo-{i}.lean", SAME, who=f"u{i}")
        with mock.patch.object(dd, "MAX_ANSWERS", 4):
            self.assertIn("opened=6 open=2", self.pass_("close"))
            self.assertIn("opened=6 open=0", self.pass_("close"))
        self.assertEqual(sum(len(c) for c in self.w.comments.values()), 6)

    def test_the_label_failed_after_the_comment(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.fail = {"POST repos/o/r/issues/20/labels": "gh: Server Error (HTTP 500)"}
        self.event(20)
        self.assertEqual(len(self.w.comments[20]), 1)
        self.w.fail = {}
        self.pass_()
        self.assertEqual(len(self.w.comments[20]), 1)
        self.assertTrue(dd.labelled(self.w.prs[20]))

    def test_someone_elses_marker_does_not_silence_it(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.comments[20] = [{"id": 1, "body": dd.MARKER, "user": {"login": "ann"}}]
        self.event(20)
        self.assertEqual(len(self.w.comments[20]), 2)

    def test_github_does_not_say_where_it_came_from(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.main("statements/mo-2.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.pr(21, "statements/mo-2.lean", SAME, title="statement: mo-2")
        self.w.fail = {"commits?sha": "gh: Server Error (HTTP 500)"}
        self.event(21)
        self.assertIn("commits/main/statements/mo-2.lean)); only a proof", self.w.comments[21][0]["body"])
        self.w.writes.clear()
        self.untouched(20)   # a proof: whether its statement was corrected since is not known
        self.assertIn("undecided=1", self.pass_("close"))

    def test_refusals(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.raw_down = True                         # the raw host refuses: REST answers the same
        self.event(20)
        self.assertEqual(len(self.w.writes), 2)
        self.w.pr(21, "proofs/mo-1.lean", SAME)
        self.w.fail = {"contents/": "gh: Server Error (HTTP 503)"}   # neither: undecided, never a duplicate, never a 0
        n = len(self.w.writes)
        self.event(21)
        self.assertIn("left to the pass", self.out.getvalue())
        self.assertIn("undecided=1", self.pass_())
        self.assertEqual(len(self.w.writes), n)

    def test_a_refusal_of_the_raw_host_is_never_asked_of_rest(self):
        """One text refused (HTTP 429): that pull request is undecided, the others are answered, no file is read over REST."""
        for n in (20, 21):
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME)
        self.w.raw_down = "mo-20.lean"
        self.event(20)
        self.assertIn("left to the pass", self.out.getvalue())
        self.assertEqual(self.w.writes, [])
        self.assertIn("undecided=1", self.pass_())
        self.assertEqual(self.w.prs[20]["labels"], [])
        self.assertNotEqual(self.w.prs[21]["labels"], [])
        self.assertEqual([p for _, p in self.w.calls if "/contents/" in p], [])

    def test_a_raw_host_that_refuses_everything_ends_the_pass(self):
        """No count, never a false 0, nothing written, and no file asked of REST."""
        self.w.raw_down = 429
        self.many(400, "2026-12-28T00:30:00Z")
        self.assertEqual(self.main_pass(), 1)
        self.assertNotIn("dead door:", self.out.getvalue())
        self.assertIn("the raw host refused", self.out.getvalue())
        self.assertEqual(self.w.writes, [])
        self.assertEqual([p for _, p in self.w.calls if "/contents/" in p], [])

    def test_a_pass_without_budget_prints_no_count(self):
        self.w.left = dd.REST_FLOOR - 1
        with mock.patch.dict(os.environ, {"DEAD_DOOR": "notice"}), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(dd.main(["--pass", "24"]), 1)
        self.assertNotIn("dead door:", out.getvalue())

    # ---- facts that cannot move --------------------------------------------------------------------------------------
    def test_updated_from_main_after_the_other_landed(self):
        """base.sha is then a commit that has the other proof (28 Dec: #392902 itself, opened 07:34, base of 08:39)."""
        self.w.main("proofs/mo-1.lean", LONG, landed_after=True)
        self.w.text[TIP, "proofs/mo-1.lean"] = LONG
        self.w.pr(20, "proofs/mo-1.lean", SAME, base={"ref": "main", "sha": TIP})
        self.untouched(20, mode="close", action="synchronize")
        self.assertIn("opened=0 open=0 undecided=0", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_opened_before_the_pushes_that_can_be_read(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pushes = self.w.pushes[:1]
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.untouched(20, mode="close")
        self.assertIn("undecided=1", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_a_replacement_overtaken_by_a_shorter_one(self):
        """Shorter than main's proof when it was opened; another, shorter still, landed since."""
        self.w.main("proofs/mo-1.lean", LONG + "  trivial\n" * 40)
        self.w.text["main", "proofs/mo-1.lean"] = SHORT
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.untouched(20, mode="close")

    def test_a_little_shorter_is_meant_as_a_replacement(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", LONG.replace("  trivial\n", "", 1), status="modified")
        self.untouched(20, mode="close")

    def test_a_corrected_statement(self):
        for path in ("proofs/mo-1.lean", "proofs/mo-2-c2.lean", "proofs/mo-3.lean", "proofs/mo-4.R1.H1.lean", "reductions/mo-5.R1.lean"):
            self.w.main(path, LONG)
        for path in ("statements/mo-1.lean", "reductions/mo-4.R1.lean", "statements/mo-5.lean"):
            self.w.text["c" * 40, path] = "theorem old : True"   # at the commit of main's proof
            self.w.main(path, "theorem new : True")
        self.w.main("statements/mo-3-c2.lean", "theorem new : True")
        self.w.main("statements/mo-6.lean", "theorem new : True")
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.pr(21, "proofs/mo-2-c2.lean", SAME)
        self.w.pr(22, "proofs/mo-3.lean", SAME)
        self.w.pr(23, "proofs/mo-4.R1.H1.lean", SAME)
        self.w.pr(24, "reductions/mo-5.R1.lean", SAME)
        self.w.pr(25, "statements/mo-6.lean", "theorem newer : True", title="statement: mo-6", status="modified")
        for n in sorted(self.w.prs):
            with self.subTest(n):
                self.w.writes.clear()
                self.untouched(n, mode="close")

    # ---- the count ---------------------------------------------------------------------------------------------------
    def many(self, n, at):
        for i in range(n):
            self.w.pr(1000 + i, f"proofs/new-{i}.lean", LONG, at=at)

    def test_more_than_ten_thousand_in_the_window(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(900, "proofs/mo-1.lean", SAME, at="2026-12-27T02:00:00Z")
        self.many(10050, "2026-12-28T00:30:00Z")
        self.assertEqual(self.pass_("count"), "dead door: mode=count hours=24 opened=1 open=1 undecided=0")

    def test_a_partial_count_says_so(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.main("proofs/mo-2.lean", LONG)
        self.many(150, "2026-12-27T21:30:00Z")
        self.w.pr(900, "proofs/mo-1.lean", SAME, at="2026-12-27T02:00:00Z")   # beyond the page read
        self.w.pr(5000, "proofs/mo-2.lean", SAME)
        with mock.patch.object(dd, "MAX_PAGES", 1, create=True):
            line = self.pass_("count")
        self.assertEqual(line, "dead door partial: mode=count hours=3 opened=1 open=1 undecided=0")
        self.assertIsNone(re.match(r"dead door: mode=[a-z]+ hours=24 ", line))   # tools/status_snapshot.py: "not known"

    def test_a_short_or_empty_answer_gives_no_count(self):
        self.many(150, "2026-12-28T00:30:00Z")
        for n, page in ((0, "page=1"), (40, "page=1"), (0, "page=2")):
            with self.subTest(n=n, page=page):
                self.w.short = {f"direction=desc&per_page=100&{page}": n}
                self.assertEqual(self.main_pass(), 1)
                self.assertNotIn("dead door:", self.out.getvalue())

    def test_other_short_answers(self):
        self.w.main("proofs/mo-1.lean", LONG)
        for key, n in (("/files", 1), ("/files", 0), ("/comments", 0), ("commits?sha", 0), ("activity", 0)):
            with self.subTest(key=key, n=n):
                self.w.pr(20, "proofs/mo-1.lean", SAME, more=["proofs/mo-new.lean"] if (key, n) == ("/files", 1) else ())
                if key == "/comments":
                    self.w.comments[20] = [{"id": 1, "body": dd.MARKER, "user": {"login": dd.BOT}}]
                self.w.short, self.w.pushes = ({}, []) if key == "activity" else ({key: n}, self.w.pushes)
                self.w.writes.clear()
                self.untouched(20, mode="close")
                self.pass_("close")
                self.assertEqual(self.w.writes, [])

    def test_a_text_cut_short_is_no_crash(self):
        cut = mock.MagicMock()
        cut.__enter__.return_value.read.side_effect = http.client.IncompleteRead(b"x")
        with mock.patch.object(dd.urllib.request, "urlopen", return_value=cut):
            self.assertEqual(REAL_FETCH("https://example.test/x"), (0, ""))

    def test_a_pass_started_by_a_pull_request_never_fails_its_check(self):
        self.w.left = dd.REST_FLOOR - 1
        self.assertEqual(self.main_pass("2", GITHUB_EVENT_NAME="schedule"), 1)
        self.assertEqual(self.main_pass("2", GITHUB_EVENT_NAME="pull_request_target"), 0)

    def test_the_floor_holds_while_reading(self):
        """The raw host refuses everything: each title's file is asked of REST, which the other workflows share."""
        self.w.raw_down = self.w.spend = True
        self.w.left = dd.REST_FLOOR + 50
        self.many(400, "2026-12-28T00:30:00Z")
        self.assertEqual(self.main_pass(), 1)
        self.assertNotIn("dead door:", self.out.getvalue())
        self.assertGreaterEqual(self.w.left, dd.REST_FLOOR - 20)

    # ---- one comment -------------------------------------------------------------------------------------------------
    def test_the_event_run_and_the_pass_at_once(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        def the_pass(call):
            if call == "POST repos/o/r/issues/20/comments":   # it has looked for a comment, the pass has not commented yet
                self.w.before = lambda call: None
                dd.run_pass(24, "notice", NOW)
        self.w.before = the_pass
        self.tool(20)
        self.assertLessEqual(len(self.w.comments[20]), 1)
        self.assertEqual(self.w.writes, [])   # the event's first job only looks; the job that comments runs one at a time:
        door, answers = (ROOT / ".github/workflows/dead-door.yml").read_text(encoding="utf-8").split("\n  pass:\n")
        for what in ("--answer", "--pass"):
            self.assertNotIn(what, door)
            self.assertIn(what, answers)
        self.assertIn("group: dead-door-pass\n      cancel-in-progress: false", answers)

    def test_an_earlier_one_joins_a_burst(self):
        for n in (*range(100, 106), 99, 900):   # 99: a draft until the second pass
            if n == 99:
                self.pass_()
                self.assertEqual([m for m, cs in self.w.comments.items() for c in cs if dd.SUMMARY in c["body"]], [103])
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME)
        self.pass_()
        self.assertEqual([m for m, cs in self.w.comments.items() for c in cs if dd.SUMMARY in c["body"]], [103])
        self.assertTrue(all(len(cs) <= 1 for cs in self.w.comments.values()))
        self.assertIn("- #900", self.w.comments[103][0]["body"])

    def test_no_close_without_the_summary(self):
        for n in range(100, 106):
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME)
        self.w.fail = {"POST repos/o/r/issues/103/comments": "gh: Server Error (HTTP 500)"}
        self.pass_("close")
        self.assertEqual([n for n, p in self.w.prs.items() if p["state"] == "closed"], [100, 101, 102])

    def test_one_of_the_first_leaves_a_burst(self):
        """The summary is on the 4th: with two of the first three gone it is among the first three itself."""
        for n in (*range(100, 106), 900):
            if n == 900:
                self.pass_()
                for gone in (100, 101):   # a shorter proof was pushed, the label went away
                    self.w.text[self.w.prs[gone]["head"]["sha"], f"proofs/mo-{gone}.lean"] = SHORT
                    self.w.prs[gone]["labels"] = []
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME)
        self.pass_()
        self.assertEqual([m for m, cs in self.w.comments.items() for c in cs if dd.SUMMARY in c["body"]], [103])
        self.assertEqual(re.findall(r"^- #(\d+)$", self.w.comments[103][0]["body"], re.M), ["103", "104", "105", "900"])

    # ---- a listed one stops being dead -------------------------------------------------------------------------------
    def burst(self, numbers=range(100, 106), mode="notice"):
        for n in numbers:
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME)
        if mode:
            self.pass_(mode)

    def push(self, n, text=SHORT):
        """A new head of pull request n."""
        sha = hashlib.sha1(f"{n} {text}".encode()).hexdigest()
        self.w.prs[n]["head"] = {"sha": sha}
        self.w.text[sha, self.w.files[n][0]["filename"]] = text

    def summaries(self):
        """{number: the pull requests its summary names}"""
        return {n: [int(x) for x in re.findall(r"^- #(\d+)$", c["body"], re.M)]
                for n, cs in self.w.comments.items() for c in cs if dd.SUMMARY in c["body"]}

    def test_a_shorter_push_leaves_the_summary(self):
        for by in ("event", "pass"):
            with self.subTest(by):
                self.burst()
                self.assertEqual(self.summaries(), {103: [103, 104, 105]})
                self.push(104)
                if by == "event":
                    self.event(104, action="synchronize")
                else:   # the run of the push was replaced by a newer one
                    self.assertIn("opened=5 open=5", self.pass_())
                self.assertEqual(self.summaries(), {103: [103, 105]})
                self.assertEqual((self.w.prs[104]["labels"], self.w.comments[104]), ([], []))
                n = len(self.w.writes)
                self.pass_()
                self.assertEqual(len(self.w.writes), n)

    def test_the_one_with_the_summary_leaves_it(self):
        self.burst()
        self.push(103)
        self.event(103, action="synchronize")
        self.assertEqual(self.summaries(), {104: [104, 105]})
        self.assertEqual((self.w.prs[103]["labels"], self.w.comments[103]), ([], []))
        for n in (104, 105):
            self.push(n)
        self.pass_()
        self.assertEqual(self.summaries(), {})
        self.assertEqual([n for n, p in self.w.prs.items() if dd.labelled(p)], [100, 101, 102])

    def test_a_push_while_the_summary_is_posted(self):
        for n, left in ((104, {103: [103, 105]}), (103, {104: [104, 105]})):
            for mode in ("notice", "close"):
                with self.subTest(n=n, mode=mode):
                    self.burst(mode=None)
                    self.w.before = lambda call: (call == "POST repos/o/r/issues/103/comments" and self.w.prs[n]["head"]["sha"] == f"{n:040d}"
                                                  and self.push(n))
                    self.pass_(mode)
                    self.assertEqual(self.summaries(), left)
                    self.assertEqual((self.w.prs[n]["state"], self.w.prs[n]["labels"], self.w.comments[n]), ("open", [], []))

    def test_a_summary_that_cannot_be_corrected_is_told(self):
        self.burst(mode=None)
        def before(call):
            if call == "POST repos/o/r/issues/103/comments":
                self.push(104)
                self.w.fail = {"PATCH repos/o/r/issues/comments/": "gh: Server Error (HTTP 500)"}
        self.w.before = before
        self.pass_()
        self.assertIn("::error title=Dead door::#104", self.out.getvalue())
        self.w.before, self.w.fail = lambda call: None, {}
        self.pass_()
        self.assertEqual(self.summaries(), {103: [103, 105]})

    def test_a_listed_one_that_was_merged(self):
        self.burst()
        self.push(104)
        self.w.prs[104].update(state="closed", merged_at="2026-12-28T01:25:00Z", merged=True)
        self.pass_()
        self.assertEqual(self.summaries(), {103: [103, 105]})
        self.assertEqual(self.w.prs[104]["labels"], [])

    def test_a_push_to_one_older_than_the_pass_reads(self):
        """Opened three days ago; the run of its push was replaced by a newer one."""
        self.w.pushes.append(("2026-12-01T00:00:00Z", "9" * 40))
        for n in range(100, 106):
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME, at="2026-12-27T05:00:00Z")
        self.pass_()
        for n in range(100, 106):
            self.w.prs[n]["created_at"] = "2026-12-25T05:00:00Z"
            self.w.text["9" * 40, f"proofs/mo-{n}.lean"] = LONG
        self.push(104)
        self.assertIn("opened=0", self.pass_())
        self.assertEqual(self.summaries(), {103: [103, 105]})
        self.assertEqual(self.w.prs[104]["labels"], [])

    def test_the_summary_keeps_its_words_when_the_mode_changes(self):
        """notice, then close: the open ones it names are not said to be closed."""
        self.burst()
        self.pass_("close")
        self.push(104)
        self.pass_("close")
        self.assertEqual(self.summaries(), {103: [103, 105]})
        self.assertNotIn("They are closed", self.w.comments[103][0]["body"])
        self.assertEqual({p["state"] for p in self.w.prs.values()}, {"open"})

    # ---- main moves --------------------------------------------------------------------------------------------------
    def moves(self):
        """What can change on main between the verdict and the answer."""
        w = self.w
        def drop(): del w.text["main", "proofs/mo-1.lean"]
        def shorter(): w.text["main", "proofs/mo-1.lean"] = LONG + "  trivial\n"
        def hold(): w.text["main", sd.HOLD_FILE] = "20\n77\n"
        def flag(): w.text["main", sd.REVIEW_FILES[1]] = json.dumps({"flagged": {"mo-1": {}}})
        def fix(): w.text["main", "statements/mo-1.lean"] = "theorem newer : True"
        def twin(): w.text["main", "statements/mo-1-c2.lean"] = "theorem newer : True"
        return drop, shorter, hold, flag, fix, twin

    def test_main_changes_before_the_answer(self):
        for i in range(6):
            for at, mode in (("GET repos/o/r/pulls/20", "notice"), ("POST repos/o/r/issues/20/comments", "notice"),
                             ("POST repos/o/r/issues/20/comments", "close"), ("PATCH repos/o/r/pulls/20", "close")):
                for how in ("event", "pass"):
                    self.w.__init__()
                    self.w.main("proofs/mo-1.lean", LONG)
                    self.w.pr(20, "proofs/mo-1.lean", SAME)
                    self.w.stale = {p: t for (rev, p), t in self.w.text.items() if rev == "main"}   # the raw host lags
                    move, seen = self.moves()[i], []
                    def before(call):
                        if call == at and not seen:
                            seen.append(move())
                    self.w.before = before
                    with self.subTest(move.__name__, at=at, mode=mode, how=how):
                        self.event(20, mode=mode) if how == "event" else self.pass_(mode)
                        self.assertTrue(seen)
                        self.assertTrue(self.w.writes == [] or not at.startswith("GET"))
                        self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))

    def test_main_changes_before_a_summary(self):
        self.burst(mode=None)
        def before(call):
            if call == "POST repos/o/r/issues/100/comments":
                self.w.text.pop(("main", "proofs/mo-104.lean"), None)
                self.w.text["main", sd.HOLD_FILE] = "105\n"
        self.w.stale = {p: t for (rev, p), t in self.w.text.items() if rev == "main"}
        self.w.before = before
        self.pass_("close")
        self.assertEqual(self.summaries(), {103: [103]})
        self.assertEqual([n for n, p in self.w.prs.items() if p["state"] == "open"], [104, 105])

    def test_mains_commit_cannot_be_read(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.fail = {"git/ref/heads/main": "gh: Server Error (HTTP 500)"}
        self.untouched(20, mode="close")
        self.assertIn("undecided=1", self.pass_("close"))
        self.assertEqual(self.w.writes, [])

    def test_a_notice_is_withdrawn_when_main_changes(self):
        for i in range(6):
            self.w.__init__()
            self.w.main("proofs/mo-1.lean", LONG)
            self.w.pr(20, "proofs/mo-1.lean", SAME)
            self.event(20)
            self.assertTrue(dd.labelled(self.w.prs[20]))
            move = self.moves()[i]
            move()
            with self.subTest(move.__name__):
                self.assertIn("opened=0 open=0", self.pass_("count"))
                self.assertTrue(dd.labelled(self.w.prs[20]))   # count writes nothing
                self.assertIn("opened=0 open=0", self.pass_())
                self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))

    def test_a_notice_stays_when_main_cannot_be_read(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.event(20)
        n = len(self.w.writes)
        del self.w.text["main", "proofs/mo-1.lean"]
        self.w.fail = {"git/ref/heads/main": "gh: Server Error (HTTP 500)"}
        self.pass_()
        self.w.fail = {}
        with mock.patch.object(self.w, "tip", lambda: "e" * 40):   # a commit the raw host does not have yet: 404 for all
            self.pass_()
        self.assertEqual(len(self.w.writes), n)
        self.assertTrue(dd.labelled(self.w.prs[20]))

    def test_the_branch_lags_behind_mains_commit(self):
        """The raw host still says "not there" for main's file: the answers, and the summary, stay."""
        self.burst()
        n = len(self.w.writes)
        self.w.stale = {"proofs/mo-100.lean": None, "proofs/mo-104.lean": None}
        self.assertIn("opened=6 open=6", self.pass_())
        self.assertEqual((len(self.w.writes), self.summaries()), (n, {103: [103, 104, 105]}))

    def test_what_a_pass_costs(self):
        """What was read ahead serves every verdict, and a burst's answers stay far from the hour's REST requests."""
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME, who="bob")
        self.pass_()
        self.push(20)   # its answer is taken back first
        for n in range(1000, 1100):
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SHORT)
        read, fetch = [], self.w.fetch
        self.w.calls.clear()
        with mock.patch.object(dd, "fetch", lambda url: read.append(url) or fetch(url)):
            self.pass_()
        self.assertLess(sum("/main/" not in u and "/mo-10" in u for u in read), 101)   # the heads only
        self.assertLess(len(self.w.calls), 25)
        self.w.calls.clear()
        self.burst(range(2000, 2100))
        self.assertLess(len(self.w.calls), 100 * 8)

    def test_an_answered_one_costs_no_rest_request_of_its_own(self):
        for n in range(20, 60):
            self.w.main(f"proofs/mo-{n}.lean", LONG)
            self.w.pr(n, f"proofs/mo-{n}.lean", SAME, who=f"u{n}")
        self.pass_()
        self.w.calls.clear()
        self.assertIn("opened=40 open=40", self.pass_())
        self.assertLess(len(self.w.calls), 10)

    def test_a_flagged_or_withdrawn_parent(self):
        """As the desk: the whole lineage counts (lib/handoutstop.ts lineage, lib/withdrawn.ts)."""
        paths = ["reductions/flagged-1.R1.lean", "proofs/flagged-1.R1.H1.lean", "proofs/flagged-1.R1.H1.R2.H3.lean",
                 "reductions/flagged-1.R1.H1.R2.lean", "statements/flagged-1.lean", "proofs/cs-old.lean", "proofs/cs-old.R1.H2.lean"]
        for n, path in enumerate(paths, 20):
            self.w.main(path, LONG)
            self.w.pr(n, path, SAME)
            with self.subTest(path):
                self.untouched(n, mode="close")
        self.assertIn("opened=0 open=0 undecided=0", self.pass_("close"))
        self.assertEqual(self.w.writes, [])
        self.w.main("proofs/flagged-10.R1.H1.lean", LONG)   # another problem
        self.w.pr(40, "proofs/flagged-10.R1.H1.lean", SAME, who="bob")
        self.event(40)
        self.assertEqual(len(self.w.writes), 2)

    # ---- close -------------------------------------------------------------------------------------------------------
    def test_a_push_while_it_is_being_closed(self):
        self.w.main("proofs/mo-1.lean", LONG)
        for at in ("POST repos/o/r/issues/20/comments", "PATCH repos/o/r/pulls/20"):
            with self.subTest(at):
                self.w.pr(20, "proofs/mo-1.lean", SAME)
                self.w.before = lambda call: call == at and self.w.prs[20].update(head={"sha": "f" * 40})
                self.event(20, mode="close")
                self.assertEqual(self.w.prs[20]["head"], {"sha": "f" * 40})
                self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))

    def test_a_push_while_it_gets_its_notice(self):
        self.w.main("proofs/mo-1.lean", LONG)
        for at in ("POST repos/o/r/issues/20/comments", "POST repos/o/r/issues/20/labels"):
            with self.subTest(at):
                self.w.pr(20, "proofs/mo-1.lean", SAME)
                self.w.before = lambda call: call == at and self.w.prs[20].update(head={"sha": "f" * 40})
                self.event(20)
                self.assertEqual(self.w.prs[20]["head"], {"sha": "f" * 40})
                self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))

    def test_reopened_after_a_close_without_its_label(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.fail = {"POST repos/o/r/issues/20/labels": "gh: Server Error (HTTP 500)"}
        self.event(20, mode="close")
        self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"]), ("closed", []))
        self.w.fail = {}
        self.w.prs[20]["state"] = "open"   # by its author
        for again in (lambda: self.event(20, mode="close", action="reopened"), lambda: self.pass_("close")):
            again()
            self.assertEqual((self.w.prs[20]["state"], len(self.w.comments[20])), ("open", 1))
            self.assertTrue(dd.labelled(self.w.prs[20]))
            self.w.prs[20]["labels"] = []   # the pass alone does the same

    def test_the_answer_to_the_close_is_lost(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.lost = "PATCH repos/o/r/pulls/20"
        self.event(20, mode="close")
        self.assertEqual(self.w.prs[20]["state"], "closed")
        self.assertTrue(dd.labelled(self.w.prs[20]))

    def test_the_close_is_refused(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.fail = {"PATCH repos/o/r/pulls/20": "gh: Server Error (HTTP 500)"}
        self.event(20, mode="close")
        self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"]), ("open", []))
        self.w.fail = {}
        self.assertIn("opened=1 open=0", self.pass_("close"))   # taken up again, without a second comment
        self.assertEqual(len(self.w.comments[20]), 1)

    def raced(self, refused, times):
        """A push while it is being closed, and what undoes the close is refused that many times."""
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.events, seen = [], []
        def before(call):
            seen.append(call)
            if call == "PATCH repos/o/r/pulls/20" and seen.count(call) == 1:
                self.w.prs[20]["head"] = {"sha": "f" * 40}
            tries = seen.count(call) - (refused.startswith("PATCH") and 1)   # the first PATCH is the close
            self.w.fail = {refused: "gh: Server Error (HTTP 500)"} if refused in call and 0 < tries <= times else {}
        self.w.before = before
        self.event(20, mode="close")

    def test_the_reopening_or_the_deletion_is_refused_once(self):
        for refused in ("PATCH repos/o/r/pulls/20", "DELETE repos/o/r/issues/comments/"):
            with self.subTest(refused):
                self.raced(refused, 1)
                self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))
                self.assertNotIn("::error", self.out.getvalue())

    def test_a_reopening_that_fails_is_told(self):
        self.raced("PATCH repos/o/r/pulls/20", 9)
        self.assertEqual(self.w.prs[20]["state"], "closed")
        self.assertIn("::error title=Dead door::#20: could not reopen it", self.out.getvalue())

    def test_the_floor_does_not_stop_an_undoing(self):
        """Another workflow uses the budget up during the close: the push that came in between is still found and undone."""
        self.w.spend = True
        with mock.patch.object(dd, "ROOM_EVERY", 1):
            self.w.main("proofs/mo-1.lean", LONG)
            self.w.pr(20, "proofs/mo-1.lean", SAME)
            def before(call):
                if call == "PATCH repos/o/r/pulls/20" and self.w.left > dd.REST_FLOOR:
                    self.w.left = dd.REST_FLOOR - 1
                    self.w.prs[20]["head"] = {"sha": "f" * 40}
            self.w.before = before
            self.event(20, mode="close")
        self.assertEqual((self.w.prs[20]["state"], self.w.prs[20]["labels"], self.w.comments[20]), ("open", [], []))

    def test_the_workflow_runs_no_pull_request_code(self):
        y = (ROOT / ".github/workflows/dead-door.yml").read_text(encoding="utf-8")
        for bad in ("actions/checkout", "head.sha", "head.ref", "pull_request.title", "secrets.", "actions/cache", "git clone", "git fetch"):
            self.assertNotIn(bad, y)
        for line in re.findall(r"run: (.+)", y) + re.findall(r"^ {10}(?!\w+:).+$", y, re.M):
            self.assertNotIn("${{", line)
        day = re.findall(r"41 4 \* \* \*", y)   # the day's pass: its schedule, its name, its 24 hours
        self.assertEqual(len(day), 4)
        self.assertIn("run-name: ${{ github.event.schedule == '41 4 * * *' && 'dead-door day' || 'dead-door' }}", y)
        self.assertIn("|| github.event.schedule == '41 4 * * *') && '24' || '2' }}", y)
        count = y.split("\n  count:\n")[1]   # it writes nothing, and no pull request's run can replace it
        self.assertNotIn(": write", count)
        self.assertIn("DEAD_DOOR: count ", count)
        self.assertIn("group: dead-door-count\n", count)
        door = y.split("\n  door:\n")[1].split("\n  pass:\n")[0]   # it looks only: every write is the other job's
        self.assertNotIn(": write", door)


if __name__ == "__main__":
    unittest.main()
