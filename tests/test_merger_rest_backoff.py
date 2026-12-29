#!/usr/bin/env python3
"""REST no-verdict back-off (tools/merger_turn.py backoff_ready, switch .github/merger-rest-backoff).

Off (no file, or anything but a first line "on <cap minutes 30-720>"): MERGER_REST_WAIT (600 s) after every mark, no
count file, as before. On: the n-th mark rewrite waits 600 * 2^(n-1) s, at most the cap; an empty mark counts 1; a
failure that is not a REST no-verdict (.fails) leaves the count; the count goes with the mark.
"""
import importlib.util
import os
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
spec = importlib.util.spec_from_file_location("merger_turn", TOOLS / "merger_turn.py")
mt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mt)

ROW = b"111\tabc\t1\turl\t2026-12-27T00:00:00Z\tsuccess\ttitle\t"
NAME = "111.1"


class RestBackoff(unittest.TestCase):
    def setUp(self):
        os.environ.pop("MERGER_REST_WAIT", None)
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.rows = self.root / "review-rows"
        (self.rows / ".restwait").mkdir(parents=True)
        (self.root / "base/.github").mkdir(parents=True)
        (self.rows / NAME).write_bytes(ROW + b"\n")
        self.mark = self.rows / ".restwait" / NAME
        self.side = self.rows / ".restwait" / ("." + NAME + ".count")
        self.t = 1_800_000_000

    def tearDown(self):
        self.tmp.cleanup()

    def switch(self, line):
        path = self.root / "base/.github/merger-rest-backoff"
        if line is None:
            path.unlink(missing_ok=True)
        else:
            path.write_text(line)

    def rest_no_verdict(self):
        """What note_review_failure does at a REST no-verdict: an empty mark, written again; then the next recover sweep
        reads it (a row is queued again only after a sweep found it ready, so every rewrite is seen once)."""
        self.t += 50_000
        self.mark.write_bytes(b"")
        os.utime(self.mark, (self.t, self.t))
        mt.backoff_ready(self.root, self.rows, NAME, ROW, self.t + 1)

    def waits(self):
        """The first second (after the mark) at which the row may be queued again."""
        ready = [s for s in range(0, 50_000, 100) if mt.backoff_ready(self.root, self.rows, NAME, ROW, self.t + s)]
        self.assertTrue(ready, "never ready")
        first = ready[0]
        # exact edge: still waiting one second before, ready at it
        self.assertFalse(mt.backoff_ready(self.root, self.rows, NAME, ROW, self.t + first - 1))
        return first

    def test_off_is_today(self):
        for line in (None, "", "on", "on 29", "on 721", "on 60 x", "off 60", "on abc", "ON 60", "on 060", "\non 60"):
            with self.subTest(line=line):
                self.switch(line)
                for _ in range(3):
                    self.rest_no_verdict()
                    self.assertEqual(self.waits(), 600)
                self.assertFalse(self.side.exists(), "a count was kept while off")

    def test_off_honours_env_wait(self):
        os.environ["MERGER_REST_WAIT"] = "900"
        try:
            self.switch(None)
            self.rest_no_verdict()
            self.assertEqual(self.waits(), 900)
        finally:
            os.environ.pop("MERGER_REST_WAIT", None)

    def test_doubling_and_cap(self):
        self.switch("on 60\n")
        expected = {1: 600, 2: 1200, 3: 2400, 4: 3600, 5: 3600}   # 4800 and 9600 capped at 60 min
        for n in range(1, 6):
            self.rest_no_verdict()
            with self.subTest(count=n):
                self.assertEqual(self.waits(), expected[n])
                self.assertEqual(int(self.side.read_text().split()[0]), n)

    def test_cap_larger(self):
        self.switch("on 720")
        for n in range(1, 8):
            self.rest_no_verdict()
        self.assertEqual(self.waits(), 600 * 2 ** 6)   # 38,400 s < 43,200 s
        self.rest_no_verdict()
        self.assertEqual(self.waits(), 43_200)          # 76,800 s capped at 720 min
        for _ in range(20):                             # a long run of them: still the cap, no overflow
            self.rest_no_verdict()
        self.assertEqual(self.waits(), 43_200)

    def test_env_wait_above_cap(self):
        os.environ["MERGER_REST_WAIT"] = "3000"
        try:
            self.switch("on 30")
            self.rest_no_verdict()
            self.assertEqual(self.waits(), 3000)        # never shorter than MERGER_REST_WAIT
        finally:
            os.environ.pop("MERGER_REST_WAIT", None)

    def test_writer_turn_row(self):
        """The motivating case: a row holding a writer turn (backoff_ready returns at the turn, so .fails never applies)."""
        (self.root / "writer-turns").mkdir()
        turn = self.root / "writer-turns" / NAME
        for switch, expected in ((None, [600, 600, 600]), ("on 60", [600, 1200, 2400])):
            with self.subTest(switch=switch):
                self.switch(switch)
                self.side.unlink(missing_ok=True)
                got = []
                for _ in range(3):
                    self.rest_no_verdict()
                    turn.write_bytes(b"")
                    os.utime(turn, (self.t, self.t))
                    got.append(self.waits())
                self.assertEqual(got, expected)

    def test_batch_row(self):
        batch_row = b"b111-abc.3\tabc\t3\turl\t2026-12-27T00:00:00Z\tsuccess\tbatch #111\tbatch"
        self.assertTrue(mt.batch(batch_row))
        global ROW
        saved, ROW = ROW, batch_row
        try:
            self.switch("on 60")
            got = []
            for _ in range(3):
                self.rest_no_verdict()
                got.append(self.waits())
            self.assertEqual(got, [600, 1200, 2400])
        finally:
            ROW = saved

    def test_empty_or_bad_mark_and_count(self):
        self.switch("on 120")
        self.rest_no_verdict()
        self.side.write_text("garbage\n")   # unreadable count: this mark counts 1
        self.assertEqual(self.waits(), 600)
        self.assertEqual(self.side.read_text().split()[0], "1")

    def test_repeated_reads_do_not_count(self):
        self.switch("on 120")
        self.rest_no_verdict()
        for _ in range(5):
            mt.backoff_ready(self.root, self.rows, NAME, ROW, self.t + 10)
        self.assertEqual(self.side.read_text().split()[0], "1")

    def test_other_failures_leave_count(self):
        self.switch("on 120")
        self.rest_no_verdict()
        self.rest_no_verdict()
        self.assertEqual(self.waits(), 1200)
        (self.rows / ".fails").mkdir()
        (self.rows / ".fails" / NAME).write_text(f"1 {self.t + 5000}\n")   # a non-REST failure later
        mt.backoff_ready(self.root, self.rows, NAME, ROW, self.t + 6000)
        self.assertEqual(self.side.read_text().split()[0], "2")

    def test_switch_off_again(self):
        self.switch("on 120")
        for _ in range(3):
            self.rest_no_verdict()
        self.assertEqual(self.waits(), 2400)
        self.switch(None)
        self.assertEqual(self.waits(), 600)

    def test_settled_row_clears(self):
        self.switch("on 120")
        self.rest_no_verdict()
        self.waits()
        self.assertTrue(self.side.exists())
        (self.rows / NAME).unlink()   # the row settles
        mt.prune_failures(self.rows)   # one sweep removes both
        self.assertFalse(self.mark.exists())
        self.assertFalse(self.side.exists())
        # a new row of the same name starts again at 1
        (self.rows / NAME).write_bytes(ROW + b"\n")
        self.rest_no_verdict()
        self.assertEqual(self.waits(), 600)

    def test_prune_keeps_live_count(self):
        self.switch("on 120")
        self.rest_no_verdict()
        self.waits()
        mt.prune_failures(self.rows)
        self.assertTrue(self.side.exists())


if __name__ == "__main__":
    unittest.main()
