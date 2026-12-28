#!/usr/bin/env python3
"""tools/dead_door.py against a stubbed GitHub (no network): only a pull request opened for a file already on main, and
not a shorter replacement, is answered, once; a burst gets one summary; off and count write nothing."""
import contextlib
import datetime as dt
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

LONG = "theorem OMA.solution : True := by\n" + "  trivial\n" * 40
SAME = "-- mine\ntheorem OMA.solution : True := by\n" + "  trivial\n" * 40
SHORT = "theorem OMA.solution : True := trivial\n"
NO = "theorem OMA.disproof : True := by\n" + "  trivial\n" * 40
OLD, NOW = "b" * 40, dt.datetime(2026, 12, 28, 1, 30, tzinfo=dt.timezone.utc)


class World:
    """Pull requests, comments, labels and texts by (rev, path). Every REST call and write is recorded."""

    def __init__(self):
        self.prs, self.files, self.comments, self.text, self.calls, self.writes = {}, {}, {}, {}, [], []
        self.fail, self.left, self.raw_down = {}, 900, False
        for src in sd.REVIEW_FILES:
            self.text["main", src] = json.dumps({"flagged": {"flagged-1": {}}})
        self.text["main", sd.HOLD_FILE] = "# held\n77\n"

    def main(self, path, text, landed_after=False):
        self.text["main", path] = text
        if not landed_after:
            self.text[OLD, path] = text

    def pr(self, n, path, text, title=None, status="added", who="ann", at="2026-12-28T01:05:00Z", more=(), **kw):
        sha = f"{n:040d}"
        self.prs[n] = {"number": n, "title": title or Path(path).stem, "state": "open", "draft": False, "labels": [],
                       "author_association": "CONTRIBUTOR", "user": {"login": who}, "created_at": at, "merged_at": None,
                       "base": {"ref": "main", "sha": OLD}, "head": {"sha": sha}, **kw}
        self.files[n] = [{"filename": p, "status": status} for p in (path, *more)]
        self.text[sha, path] = text
        self.comments[n] = []

    def fetch(self, url):
        if self.raw_down:
            return 429, ""
        rev, path = re.fullmatch(re.escape(f"{dd.RAW}/o/r/") + r"([^/]+)/(.+)", url).groups()
        text = self.text.get((rev, path))
        return (404, "") if text is None else (200, text)

    def run(self, cmd, inp):
        method, path = cmd[3], cmd[4]
        self.calls.append((method, path))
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
            return ok(self.prs[int(q[1])])
        if q[0] == "contents":
            rev = path.split("ref=")[1]
            text = self.text.get((rev, "/".join(q[1:])))
            return (1, "", "gh: Not Found (HTTP 404)") if text is None else (0, text, "")
        if q[0] == "commits":
            return ok([{"sha": "c" * 40, "commit": {"message": "proof: x (#12)"}}])
        if q == ["pulls"]:
            page = int(path.rsplit("page=", 1)[1])
            return ok(sorted(self.prs.values(), key=lambda p: -p["number"])[(page - 1) * 100:page * 100])
        if q == ["issues"]:
            who = re.search(r"creator=(\w+)", path)[1]
            return ok([{**p, "pull_request": {}} for _, p in sorted(self.prs.items(), reverse=True) if p["user"]["login"] == who])
        if q[-1] == "files":
            return ok(self.files[int(q[1])])
        if q[-1] == "comments":
            return ok(self.comments[int(q[1])])
        return ok(self.prs[int(q[1])])


class DeadDoor(unittest.TestCase):
    def setUp(self):
        self.w = World()
        dd.text_at.cache_clear()
        dd.exempt.cache_clear()
        for target, name, new in ((sd, "_run", self.w.run), (dd, "fetch", self.w.fetch), (sd.time, "sleep", lambda s: None),
                                  (sd, "REPO", "o/r"), (sd, "WRITE_GAP", 0)):
            p = mock.patch.object(target, name, new)
            p.start()
            self.addCleanup(p.stop)
        sd.PROOFLEN["source"] = (ROOT / "tools/prooflen.py").read_text(encoding="utf-8")

    def event(self, n, mode="notice", action="opened"):
        """The tool as the workflow runs it; what it wrote to GITHUB_OUTPUT."""
        dd.text_at.cache_clear()
        with tempfile.TemporaryDirectory() as d:
            Path(d, "e.json").write_text(json.dumps({"action": action, "pull_request": self.w.prs[n]}))
            Path(d, "out").touch()
            with mock.patch.dict(os.environ, {"DEAD_DOOR": mode, "GITHUB_OUTPUT": f"{d}/out"}):
                with contextlib.redirect_stdout(io.StringIO()) as self.out:
                    self.assertEqual(dd.main(["--event", f"{d}/e.json"]), 0)
            return Path(d, "out").read_text()

    def pass_(self, mode="notice", hours=24):
        dd.text_at.cache_clear()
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
                    dd.run_event({"action": "opened", "pull_request": old}, "close")
                self.assertEqual(self.w.writes, [])

    def test_off_and_count_write_nothing(self):
        self.w.main("proofs/mo-1.lean", LONG)
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        for mode in ("off", "", "count", "on"):
            self.untouched(20, mode=mode)
        self.assertEqual(self.w.calls, [])
        self.assertEqual(self.pass_("count"), "dead door: mode=count hours=24 opened=1 open=1 undecided=0")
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
        self.w.pr(20, "proofs/mo-1.lean", SAME)
        self.w.fail = {"commits?sha": "gh: Server Error (HTTP 500)"}
        self.event(20)
        self.assertIn("commits/main/proofs/mo-1.lean)); yours is", self.w.comments[20][0]["body"])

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

    def test_a_pass_without_budget_prints_no_count(self):
        self.w.left = dd.REST_FLOOR - 1
        with mock.patch.dict(os.environ, {"DEAD_DOOR": "notice"}), contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(dd.main(["--pass", "24"]), 1)
        self.assertNotIn("dead door:", out.getvalue())

    def test_the_workflow_runs_no_pull_request_code(self):
        y = (ROOT / ".github/workflows/dead-door.yml").read_text(encoding="utf-8")
        for bad in ("actions/checkout", "head.sha", "head.ref", "pull_request.title", "secrets.", "actions/cache", "git clone", "git fetch"):
            self.assertNotIn(bad, y)
        for line in re.findall(r"run: (.+)", y) + re.findall(r"^ {10}(?!\w+:).+$", y, re.M):
            self.assertNotIn("${{", line)


if __name__ == "__main__":
    unittest.main()
