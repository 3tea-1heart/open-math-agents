"""27 Dec: PRs GitHub no longer has (tools/pr_ledger.py gone_check). Eight PRs of the saved list (deleted on GitHub)
failed every run; with OMA_PR_LEDGER_GONE=1 they are skipped, then recorded gone (holds kept unless
OMA_PR_LEDGER_GONE_RELEASE=1). Off (the default), the step fails as before."""
from contextlib import redirect_stdout
from datetime import timedelta
import io
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'tools'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pr_ingest as ingest   # noqa: E402
import pr_ledger as ledger   # noqa: E402
from test_pr_ledger import FakeGitHub, FakeStore, T0, z   # noqa: E402

SAVED = [382269, 382454, 382546, 382620, 382690, 382769, 382822, 382849]   # the saved list's deleted PRs
LIVE = 382900


class GoneStore(FakeStore):
    """FakeStore with the vanished list and DELETED_SQL (the real statement: test_pr_ledger_store's database)."""
    def __init__(self, vanished=(), known=(), **state):
        super().__init__()
        self.state.update(state)
        self.vanished, self.known, self.deleted = list(vanished), set(known), []

    def __call__(self, query, **kwargs):
        if '$gone$' in query:
            n = int(query.split('WHERE pr = ', 1)[1].split(';', 1)[0])
            state = bytes.fromhex(query.split("decode('", 1)[1].split("'", 1)[0]).decode()
            if n in self.known:
                self.deleted.append((n, state))
            return self.gens()
        if 'LIMIT' in query and 'pr_ingest_gone' in query:   # VANISHED_SQL
            return json.dumps(self.vanished)
        return super().__call__(query, **kwargs)


def deleting(gh, gone, rest=None):
    """gh answers NOT_FOUND to any node read naming a PR of gone, and REST pulls/N 404 (or rest(n)) for them."""
    def fail(variables):
        if any(k[0] == 'm' and v in gone for k, v in variables.items()):
            return ingest.NotFound('PR intake GraphQL read: not found')
        if set(variables) == {'number'} and variables['number'] in gone:
            return (rest or (lambda n: ledger.RestNotFound('GitHub REST read: not found')))(variables['number'])
        return None
    gh.fail = fail


class Base(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.now = [1000.0]
        for name, value in (('gone_clock', lambda: self.now[0]), ('_GONE_SEEN', {})):
            p = patch.object(ledger, name, value)
            p.start()
            self.addCleanup(p.stop)
        p = patch.dict(os.environ, {'OMA_PR_LEDGER_GONE': '1'})
        p.start()
        self.addCleanup(p.stop)
        os.environ.pop('OMA_PR_LEDGER_GONE_RELEASE', None)
        self.gh = FakeGitHub()
        self.gh.add(LIVE, T0 - timedelta(hours=2), [('proofs/live.lean', 'ADDED')])
        deleting(self.gh, set(SAVED))
        self.store = GoneStore(vanished=SAVED + [LIVE], known=SAVED + [LIVE], complete_sweep=1,
                               through_at=z(T0 - timedelta(minutes=30)))

    def vanished(self):
        out = io.StringIO()
        with redirect_stdout(out):
            got = ledger.read_vanished(self.root, 'o/r', ledger.LedgerBudget(), self.gh, self.store, 'f' * 40,
                                       clock=lambda: T0, sleep=lambda s: None)
        return got, out.getvalue()


class VanishedTest(Base):
    def test_the_eight_saved_prs_no_longer_fail_the_step(self):
        got, log = self.vanished()
        self.assertEqual(got, [LIVE])                 # the live PR is recorded, the eight skipped
        self.assertEqual(self.store.deleted, [])      # first sighting: no gone row yet
        self.assertEqual([p['pr'] for c in self.store.catchups for p in c['prs']], [LIVE])
        for n in SAVED:
            self.assertIn(f'#{n}: not found on GitHub (GraphQL and REST): skipped this time', log)
        self.assertNotIn('ALERT', log)

    def test_seen_again_within_600_s_it_is_skipped_again(self):
        self.vanished()
        self.now[0] += ledger.GONE_AFTER - 1
        got, log = self.vanished()
        self.assertEqual(self.store.deleted, [])
        self.assertNotIn('ALERT', log)

    def test_seen_again_600_s_later_it_is_recorded_gone_with_holds_kept(self):
        self.vanished()
        self.now[0] += ledger.GONE_AFTER
        got, log = self.vanished()
        self.assertEqual(self.store.deleted, [(n, 'OPEN') for n in SAVED])
        self.assertEqual(log.count('ALERT PR ledger: #'), 8)
        self.assertIn('its holds kept', log)

    def test_release_switch_records_it_closed(self):
        self.vanished()
        self.now[0] += ledger.GONE_AFTER
        with patch.dict(os.environ, {'OMA_PR_LEDGER_GONE_RELEASE': '1'}):
            got, log = self.vanished()
        self.assertEqual(self.store.deleted, [(n, 'CLOSED') for n in SAVED])
        self.assertIn('its holds released', log)

    def test_off_by_default_the_step_fails_as_before(self):
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop('OMA_PR_LEDGER_GONE')
            with self.assertRaises(RuntimeError):
                self.vanished()
        with patch.dict(os.environ, {'OMA_PR_LEDGER_GONE': '0'}):
            with self.assertRaises(RuntimeError):
                self.vanished()
        self.assertEqual(self.store.catchups, [])

    def test_rest_reading_the_pr_stays_an_error(self):
        self.gh.add(SAVED[0], T0 - timedelta(hours=3), [('proofs/a.lean', 'ADDED')])
        deleting(self.gh, set(SAVED), rest=lambda n: None if n == SAVED[0] else ledger.RestNotFound('x'))
        with self.assertRaisesRegex(RuntimeError, 'REST reads it'):
            self.vanished()

    def test_any_other_rest_error_stays_an_error(self):
        deleting(self.gh, set(SAVED), rest=lambda n: RuntimeError('GitHub REST read failed'))
        with self.assertRaises(RuntimeError) as caught:
            self.vanished()
        self.assertNotIsInstance(caught.exception, ledger.RestNotFound)
        self.assertEqual(self.store.deleted, [])

    def test_a_pr_the_store_never_recorded_gets_no_row(self):
        self.store.known = {LIVE}
        self.vanished()
        self.now[0] += ledger.GONE_AFTER
        got, log = self.vanished()
        self.assertEqual(self.store.deleted, [])


class CatchUpTest(Base):
    def run_catch_up(self, gh, store):
        out = io.StringIO()
        with redirect_stdout(out):
            got = ledger.catch_up(self.root, 'o/r', ledger.LedgerBudget(), gh, store, ledger.Pager(sleep=lambda s: None),
                                  'f' * 40, clock=lambda: T0 + timedelta(minutes=1), sleep=lambda s: None)
        return got, out.getvalue()

    def test_a_deleted_pr_of_the_listing_is_skipped_and_no_claim_is_made_until_it_is_settled(self):
        gh = FakeGitHub()
        gh.add(LIVE, T0 - timedelta(minutes=10), [('proofs/live.lean', 'ADDED')])
        for n in SAVED:   # listed (the saved list was made while they existed), but node reads answer NOT_FOUND
            gh.add(n, T0 - timedelta(minutes=10), [('proofs/x.lean', 'ADDED')])
        deleting(gh, set(SAVED))
        store = GoneStore(known=SAVED, complete_sweep=1, caught_up_sweep=1, through_at=z(T0 - timedelta(minutes=30)))
        got, log = self.run_catch_up(gh, store)
        self.assertIsNone(got)   # review P1: no claim while a PR is skipped
        self.assertEqual([p['pr'] for c in store.catchups for p in c['prs']], [LIVE])
        self.assertTrue(all(c['through_at'] is None and c['sweep'] is None for c in store.catchups))
        self.assertIn(f'#{SAVED[0]}: not found on GitHub', log)
        self.assertIn('not settled yet: watermark kept', log)
        self.now[0] += ledger.GONE_AFTER
        got, log = self.run_catch_up(gh, store)
        self.assertIsNotNone(got)   # all eight recorded gone: the claim is certified
        self.assertEqual(store.deleted, [(n, 'OPEN') for n in SAVED])
        self.assertIsNotNone(store.catchups[-1]['through_at'])


class SpacingTest(unittest.TestCase):
    def test_a_not_found_answer_is_no_back_off(self):
        calls = []

        class Spacing:
            def wait(self):
                pass

            def failed(self):
                calls.append('failed')

            def succeeded(self):
                calls.append('ok')
        for error in (ingest.NotFound('x'), ledger.RestNotFound('x'), RuntimeError('x')):
            def read(*a, error=error):
                raise error
            with self.assertRaises(type(error)):
                ledger.spaced(read, Spacing())('o/r', 'q', {}, None, None)
        self.assertEqual(calls, ['ok', 'ok', 'failed'])


class ErrorKindsTest(unittest.TestCase):
    REPO = 'o/r'

    def reply(self, errors, repository=True):
        return dict(data=dict(repository=dict(nameWithOwner=self.REPO) if repository else None), errors=errors)

    def test_not_found_only_for_an_aliased_pr_of_the_named_repository(self):
        nf = dict(type='NOT_FOUND', path=['repository', 'p0'])
        self.assertTrue(ingest.not_found_only(self.reply([nf]), self.REPO))
        self.assertFalse(ingest.not_found_only(self.reply([nf], repository=False), self.REPO))   # no repository
        self.assertFalse(ingest.not_found_only(self.reply([dict(type='NOT_FOUND', path=['repository'])]), self.REPO))
        self.assertFalse(ingest.not_found_only(self.reply([nf, dict(type='FORBIDDEN', path=['repository', 'p1'])]),
                                               self.REPO))
        self.assertFalse(ingest.not_found_only(self.reply([nf]), 'other/repo'))
        self.assertFalse(ingest.not_found_only(self.reply([]), self.REPO))

    def run_graphql(self, reply, rc=1, stderr='gh: GraphQL error'):
        done = subprocess.CompletedProcess([], rc, json.dumps(reply), stderr)
        with patch.object(ingest, 'paused'), patch.object(ingest, 'note_github'), \
                patch.object(subprocess, 'run', return_value=done), redirect_stdout(io.StringIO()):
            ingest.graphql(self.REPO, 'q', {}, None, ledger.LedgerBudget())

    def test_graphql_raises_not_found_only_then(self):
        with self.assertRaises(ingest.NotFound):
            self.run_graphql(self.reply([dict(type='NOT_FOUND', path=['repository', 'p0'])]))
        with self.assertRaises(RuntimeError) as caught:
            self.run_graphql(self.reply([dict(type='NOT_FOUND', path=['repository'])], repository=False))
        self.assertNotIsInstance(caught.exception, ingest.NotFound)

    def test_rest_404_is_its_own_error(self):
        for stderr, kind in (('gh: Not Found (HTTP 404)', ledger.RestNotFound), ('gh: HTTP 502', RuntimeError)):
            done = subprocess.CompletedProcess([], 1, '{}', stderr)
            with patch.object(ingest, 'paused'), patch.object(ingest, 'note_github'), \
                    patch.object(subprocess, 'run', return_value=done):
                with self.assertRaises(kind) as caught:
                    ledger.rest(None, ledger.LedgerBudget(), 'repos/o/r/pulls/1')
            self.assertEqual(type(caught.exception), kind)


if __name__ == '__main__':
    unittest.main()
