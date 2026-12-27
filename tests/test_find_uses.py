#!/usr/bin/env python3
"""tools/find_uses.py on stubbed answers (no network). Run: python3 -I tests/test_find_uses.py"""
import json
import os
import sys
import tempfile
import unittest
import urllib.parse

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tools"))
import find_uses as fu  # noqa: E402


class Stub:
    """Answers by URL prefix; records every URL asked."""

    def __init__(self, routes, token="t"):
        self.routes, self.token, self.calls, self.asked = routes, token, 0, []

    def get(self, url, headers=None):
        self.calls += 1
        self.asked.append(url)
        for prefix, ans in self.routes:
            if url.startswith(prefix):
                return ans(url) if callable(ans) else ans
        return 404, None


def item(repo, path, frag, fork=False):
    return {"repository": {"full_name": repo, "fork": fork}, "path": path,
            "html_url": f"https://github.com/{repo}/blob/abc/{path}", "text_matches": [{"fragment": frag}]}


FC = ('/--\nAn equivalence.\n-/\n@[category textbook, formal_proof using lean4 at\n  "https://github.com/lefttosolve2/open-math-agents/blob/'
      'c74058345499/proofs/Mathoverflow339137.mathoverflow_339137_probabilistic.lean#L317"]')


def code_search(url):
    q = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["q"][0]
    if q == fu.GITHUB_QUERIES[0]:  # the site search; the other query names the repository
        return 200, {"items": [
            item("deep/conj", "Erdos/827.lean", "The bound is 13. Someone [announced the same bound](https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827.variants.n_five_le&since=1) before the proof."),
            item("someone/notes", "a.md", "See https://lefttosolve.com/p/mo-68787. Mail me at a.person@example.org about https://lefttosolve.com/p/mo-68787."),
            item("someone/notes", "b.md", "Home: https://lefttosolve.com only."),
            item("x/open-math-agents", "README.md", "https://lefttosolve.com/p/should-not-count"),
            item("y/forked", "README.md", "https://lefttosolve.com/p/fork-not", fork=True),
            item("z/copy", "NOTICE", "Left to Solve https://lefttosolve.com/p/notice-id"),
        ]}
    return 200, {"items": [item("deep/conj", "MO/339137.lean", FC),
                           item("deep/conj", "Erdos/827.lean", "duplicate file, same url"),
                           item("tao/opt", "116a.md", "- [Det2026] proposed bound. [Left to Solve #370591](https://github.com/lefttosolve2/open-math-agents/pull/370591).")]}


def repo_meta(url):
    full = url.split("/repos/", 1)[1]
    owner, _, name = full.partition("/")
    if name == "open-math-agents":
        return (200, {}) if owner == "someone" else (404, None)
    stars = {"deep/conj": 900, "someone/notes": 3, "z/copy": 50, "tao/opt": 400}
    return 200, {"stargazers_count": stars.get(full, 0), "description": "", "pushed_at": "2026-12-20T00:00:00Z"}


GH = [("https://api.github.com/search/code", code_search), ("https://api.github.com/repos/", repo_meta)]


class Text(unittest.TestCase):
    def test_the_three_ways_a_result_is_named(self):
        t = ("https://lefttosolve.com/p/mo-68787, https://lefttosolve.com/api/desk/board?problem=Erdos827.erdos_827.variants.n_five_le&since=1 "
             "and " + FC + " and https://lefttosolve.com/p/mo-68787 again.")
        self.assertEqual(fu.ids_in(t), ["mo-68787", "Erdos827.erdos_827.variants.n_five_le",
                                        "Mathoverflow339137.mathoverflow_339137_probabilistic"])

    def test_trailing_punctuation_and_the_home_page(self):
        self.assertEqual(fu.ids_in("(lefttosolve.com/p/oeis-a000330)."), ["oeis-a000330"])
        self.assertEqual(fu.ids_in("https://lefttosolve.com and https://lefttosolve.com/"), [])

    def test_the_quote_is_the_sentence_that_names_the_result_without_e_mails(self):
        t = "First sentence. Write to a.b@example.org: the proof is at https://lefttosolve.com/p/mo-1. Last one."
        q = fu.quote_for(t, "mo-1")
        self.assertIn("lefttosolve.com/p/mo-1", q)
        self.assertNotIn("@", q.replace("[e-mail removed]", ""))
        self.assertNotIn("First sentence", q)
        self.assertLessEqual(len(fu.quote_for("x" * 900, None)), 400)


class GitHub(unittest.TestCase):
    def test_no_token_skips_and_says_so(self):
        f = Stub(GH, token=None)
        got, site, note = fu.from_github(f, pause=0)
        self.assertEqual((got, site, f.calls), ([], 0, 0))
        self.assertIn("no token", note)

    def test_entries_per_source_and_result_filtered_flagged_sorted(self):
        f = Stub(GH)
        got, site, note = fu.from_github(f, pause=0)
        pairs = [(e["who"], e["id"]) for e in got]
        # Forks and copies of open-math-agents gone; unflagged first, named results before pull requests only, then stars.
        self.assertEqual(pairs, [("deep/conj", "Erdos827.erdos_827.variants.n_five_le"),
                                 ("deep/conj", "Mathoverflow339137.mathoverflow_339137_probabilistic"),
                                 ("tao/opt", None), ("z/copy", "notice-id"), ("someone/notes", "mo-68787")])
        self.assertEqual(site, 1)  # b.md: the home page only
        erd, mo = got[0], got[1]
        self.assertEqual(mo["kind"], "cites")
        self.assertIn("formal_proof", mo["quote"])
        self.assertEqual(mo["date"], "2026-12-20")
        self.assertEqual(mo["stars"], 900)
        self.assertIn("announced the same bound", erd["quote"])
        self.assertEqual(erd["kind"], "cites")  # never a stronger kind than a link
        tao = got[2]
        self.assertEqual((tao["prs"], tao["flags"]), ([370591], ["pull-request-only"]))
        self.assertIn("notice", got[3]["flags"])
        notes = got[4]
        self.assertIn("contributor", notes["flags"])
        self.assertNotIn("a.person@example.org", notes["quote"])
        self.assertEqual(note, "4 repositories with entries")
        searches = [u for u in f.asked if "/search/code" in u]
        self.assertEqual(len(searches), 2)  # one page each: fewer than 100 items
        for u in searches:
            self.assertIn("-org%3Alefttosolve2", u)

    def test_unreadable_details_are_flagged_not_hidden(self):
        got, _, note = fu.from_github(Stub([GH[0], ("https://api.github.com/repos/", (403, None))]), pause=0)
        self.assertTrue(got and all("unread-metadata" in e["flags"] for e in got))
        self.assertIn("without their details", note)

    def test_a_refused_search_stops_with_a_note(self):
        got, _, note = fu.from_github(Stub([("https://api.github.com/search/code", (422, None))]), pause=0)
        self.assertEqual(got, [])
        self.assertIn("HTTP 422", note)

    def test_import_and_build_on_kinds(self):
        link = "https://lefttosolve.com/p/a"
        self.assertEqual(fu.code_kind("X.lean", "import OpenMathAgents.Proofs.Foo\n", link, "a"), "imports")
        self.assertEqual(fu.code_kind("X.lean", "import Mathlib.Foo.Proofs\nimport MyProject.BasicProofs\n", link, "a"), "cites")
        self.assertEqual(fu.code_kind("X.lean", "", f"-- Adapted from {link}", "a"), "builds on")
        # The phrase must be in the result's own sentence: elsewhere in the file it promotes nothing.
        self.assertEqual(fu.code_kind("X.lean", "-- ported from Lean 3\n-- based on the definition", f"see {link}", "a"), "cites")
        self.assertEqual(fu.code_kind("X.lean", "", "Ported from Lean 3.", "a"), "cites")
        self.assertEqual(fu.code_kind("X.md", "", "see", "a"), "cites")

    def test_one_file_found_by_both_searches_keeps_both_fragments(self):
        def search(url):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["q"][0]
            frag = "Home: https://lefttosolve.com" if q == fu.GITHUB_QUERIES[0] else \
                "Proof: https://github.com/lefttosolve2/open-math-agents/blob/abc/proofs/mo-9.lean"
            return 200, {"items": [item("a/b", "R.md", frag)]}
        got, site, _ = fu.from_github(Stub([("https://api.github.com/search/code", search), ("https://api.github.com/repos/", repo_meta)]), pause=0)
        self.assertEqual(([e["id"] for e in got], site), (["mo-9"], 0))

    def test_null_and_malformed_fields_do_not_crash(self):
        bad = {"items": [None, "x", {"repository": None}, {"repository": {"full_name": "a/b"}, "html_url": "https://github.com/a/b/x",
                                                            "path": None, "text_matches": [None, {"fragment": None}, {"fragment": "lefttosolve.com/p/mo-3"}]}]}
        got, _, _ = fu.from_github(Stub([("https://api.github.com/search/code", (200, bad)), ("https://api.github.com/repos/", repo_meta)]), pause=0)
        self.assertEqual([e["id"] for e in got], ["mo-3"])


class PullRequests(unittest.TestCase):
    def test_mathlib_and_formal_conjectures(self):
        body = {"items": [{"number": 9224, "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/9224",
                           "created_at": "2026-12-01T10:00:00Z", "title": "Erdős 600",
                           "body": "Prior work: a Lean proof (https://lefttosolve.com/p/Erdos600.erdos_600).", "pull_request": {"merged_at": "x"}}]}
        f = Stub([("https://api.github.com/search/issues", (200, body))])
        got, site, note = fu.from_prs(f, pause=0)
        self.assertIsNone(note)
        self.assertEqual(len(got), 2)  # the same item answered for both repositories in this stub
        e = got[0]
        self.assertEqual((e["id"], e["kind"], e["date"], e["flags"]), ("Erdos600.erdos_600", "discusses", "2026-12-01", ["merged"]))
        self.assertIn("Prior work", e["quote"])
        self.assertEqual([urllib.parse.parse_qs(urllib.parse.urlparse(u).query)["q"][0] for u in f.asked],
                         ["lefttosolve repo:leanprover-community/mathlib4 is:pr", "lefttosolve repo:google-deepmind/formal-conjectures is:pr"])


class Papers(unittest.TestCase):
    def test_openalex_both_searches_deduplicated_and_site_only_counted(self):
        w = {"id": "https://openalex.org/W1", "doi": "https://doi.org/10.1/x", "display_name": "A study of lefttosolve.com/p/mo-7",
             "publication_date": "2026-12-01", "primary_location": {"landing_page_url": "https://arxiv.org/abs/1", "source": {"display_name": "arXiv"}}}
        w2 = {"id": "https://openalex.org/W2", "display_name": "AI agents on lefttosolve", "primary_location": {"landing_page_url": "https://x.org/2"}}
        f = Stub([("https://api.openalex.org/works", (200, {"results": [w, w2]}))])
        got, site, note = fu.from_openalex(f)
        self.assertIsNone(note)
        self.assertEqual([(e["id"], e["url"], e["date"], e["kind"]) for e in got], [("mo-7", "https://doi.org/10.1/x", "2026-12-01", "cites")])
        self.assertEqual(got[0]["who"], "arXiv: A study of lefttosolve.com/p/mo-7")
        self.assertEqual(site, 1)  # the same work answered by both searches is counted once
        self.assertEqual(f.calls, 2)

    def test_malformed_paper_answers_do_not_crash(self):
        for body in ([], "x", {"results": "x"}, {"results": [None, 3, {"display_name": None}]}):
            self.assertEqual(fu.from_openalex(Stub([("https://api.openalex.org/works", (200, body))]))[0], [])
        items = [{"URL": "https://doi.org/1", "title": [None], "issued": {"date-parts": [None]}, "reference": [None, "x"]},
                 {"URL": "https://doi.org/2", "title": ["T lefttosolve.com/p/mo-5"], "issued": {"date-parts": [[2026, None, 3]]}},
                 {"URL": "https://doi.org/3", "title": ["lefttosolve.com/p/mo-6"], "issued": {"date-parts": [["2026", "12"]]}}]
        got, _, _ = fu.from_crossref(Stub([("https://api.crossref.org/works", (200, {"message": {"items": items}}))]))
        self.assertEqual([(e["id"], e["date"]) for e in got], [("mo-5", "2026"), ("mo-6", None)])

    def test_an_error_in_one_search_keeps_the_other(self):
        def ans(url):
            return (500, None) if "search=" in url else (200, {"results": [{"id": "W", "doi": "https://doi.org/9", "display_name": "lefttosolve.com/p/mo-8"}]})
        got, _, note = fu.from_openalex(Stub([("https://api.openalex.org/works", ans)]))
        self.assertEqual([e["id"] for e in got], ["mo-8"])
        self.assertIn("HTTP 500", note)

    def test_crossref_reads_references(self):
        w = {"URL": "https://doi.org/10.2/y", "title": ["T"], "container-title": ["J. Comb."], "issued": {"date-parts": [[2026, 12, 3]]},
             "reference": [{"unstructured": "Left to Solve, https://lefttosolve.com/p/oeis-a1."}]}
        got, _, _ = fu.from_crossref(Stub([("https://api.crossref.org/works", (200, {"message": {"items": [w]}}))]))
        self.assertEqual([(e["id"], e["date"], e["who"]) for e in got], [("oeis-a1", "2026-12-03", "J. Comb.: T")])

    def test_semantic_scholar_link_prefers_doi_then_arxiv(self):
        rows = [{"title": "On lefttosolve.com/p/mo-2", "externalIds": {"ArXiv": "2612.1"}, "publicationDate": "2026-12-09"}]
        got, _, _ = fu.from_semanticscholar(Stub([("https://api.semanticscholar.org", (200, {"data": rows}))]))
        self.assertEqual(got[0]["url"], "https://arxiv.org/abs/2612.1")


class OtherPlaces(unittest.TestCase):
    def test_wikipedia(self):
        body = {"query": {"exturlusage": [{"title": "Erdős problems", "url": "https://lefttosolve.com/p/Erdos1.erdos_1"},
                                          {"title": "Lean", "url": "https://lefttosolve.com/"}]}}
        got, site, _ = fu.from_wikipedia(Stub([("https://en.wikipedia.org", (200, body)), ("https://fr.wikipedia.org", (200, {"query": {}}))]))
        self.assertEqual([(e["id"], e["url"]) for e in got], [("Erdos1.erdos_1", "https://en.wikipedia.org/wiki/Erd%C5%91s_problems")])
        self.assertEqual(site, 1)

    def test_oeis_both_answer_shapes(self):
        row = {"number": 330, "name": "Square pyramidal numbers", "link": ["A proof: https://lefttosolve.com/p/oeis-a000330"], "comment": ["unrelated"]}
        for body in ([row], {"results": [row]}):
            got, _, _ = fu.from_oeis(Stub([("https://oeis.org/search", (200, body))]))
            self.assertEqual([(e["id"], e["url"], e["who"]) for e in got], [("oeis-a000330", "https://oeis.org/A000330", "OEIS A000330")])
        for body in (None, "error", 123, [{"number": None}, {"number": "x"}, {"number": 1, "link": [None, 5, "lefttosolve.com/p/oeis-a1"]}]):
            got = fu.from_oeis(Stub([("https://oeis.org/search", (200, body))]))[0]
            self.assertEqual([e["id"] for e in got], ["oeis-a1"] if isinstance(body, list) else [])


class Run(unittest.TestCase):
    def test_a_failing_place_loses_nothing_else(self):
        def boom(url):
            raise RuntimeError("down")
        f = Stub(GH + [("https://api.openalex.org", boom), ("https://en.wikipedia.org", (500, None)), ("https://oeis.org", (200, []))])
        rep = fu.run(f, only=("openalex", "github", "wikipedia", "oeis"), pause=0)
        self.assertIn("RuntimeError", rep["places"]["openalex"])
        self.assertIn("HTTP 500", rep["places"]["wikipedia"])
        self.assertEqual(rep["places"]["oeis"], "0 entries")
        self.assertEqual(len([e for e in rep["entries"] if e["place"] == "github"]), 5)
        self.assertEqual(rep["site_only"]["github"], 1)
        self.assertIn("published.json", rep["note"])

    def test_a_dropped_connection_is_an_answer_not_a_crash(self):
        import http.client
        import urllib.request
        real = urllib.request.urlopen
        for exc in (http.client.RemoteDisconnected("x"), ConnectionResetError(), OSError("ssl")):
            def boom(*a, exc=exc, **k):
                raise exc
            urllib.request.urlopen = boom
            try:
                self.assertEqual(fu.Fetcher("t").get("https://api.github.com/repos/a/b"), (0, None))
            finally:
                urllib.request.urlopen = real

    def test_it_refuses_to_write_the_published_file_and_writes_the_found_one(self):
        with tempfile.TemporaryDirectory() as d:
            for name in ("published.json", "PUBLISHED.JSON", "impact.json"):
                with self.assertRaises(SystemExit):
                    fu.main(["--out", os.path.join(d, name), "--only", "oeis"])
            os.symlink(os.path.join(d, "published.json"), os.path.join(d, "found.json"))
            with self.assertRaises(SystemExit):
                fu.main(["--out", os.path.join(d, "found.json"), "--only", "oeis"])
            out = os.path.join(d, "impact", "found.json")
            real = fu.Fetcher.get
            fu.Fetcher.get = lambda self, url, headers=None: (200, [])
            try:
                fu.main(["--out", out, "--only", "oeis"])
            finally:
                fu.Fetcher.get = real
            self.assertEqual(json.load(open(out))["entries"], [])


if __name__ == "__main__":
    unittest.main()
