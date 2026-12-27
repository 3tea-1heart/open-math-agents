#!/usr/bin/env python3
"""Finds outside uses of Left to Solve results for /impact ("Our results in the world"): writes the FOUND file only.

Two files (content/impact/): found.json, which this script writes, and published.json, which a person writes after
reading each source. The page reads only published.json. Nothing goes from one to the other automatically: a found entry
is a lead, and a link to the home page alone is not a use of a result.

Where it looks, most solid first:
  openalex         papers and preprints whose indexed text (arXiv full text included, where OpenAlex has it) mentions
                   lefttosolve; arXiv's own API searches metadata only, so it is not asked separately
  crossref         works whose metadata or references mention lefttosolve
  semanticscholar  papers whose title or abstract mentions lefttosolve
  github           code that links to or imports our results: code search for "lefttosolve.com" and
                   "lefttosolve2/open-math-agents" outside the lefttosolve2 organization, without forks or copies of
                   open-math-agents. Repositories whose owner also has a fork of open-math-agents are flagged
                   "contributor" (most likely a contributor's own notes)
  prs              Mathlib and formal-conjectures pull requests that mention lefttosolve
  wikipedia        English and French articles linking to lefttosolve.com
  oeis             OEIS entries mentioning lefttosolve
github and prs need a token (FIND_USES_TOKEN or GITHUB_TOKEN): GitHub's search refuses anonymous calls.

An entry names a result by lefttosolve.com/p/<id>, by ?problem=<id> on lefttosolve.com, or by a proof file
.../open-math-agents/(blob|tree|raw)/<rev>/proofs/<id>.lean. One entry per source and result:
  id, who (the repository, the venue or the article), url, date (of the source, when known), kind (a guess for the
  reader: cites, builds on, imports, corrects, discusses), quote (the sentence of the source that holds the link, with
  e-mail addresses removed), place, flags.
A source that names only pull requests of open-math-agents is listed with id null, its pull request numbers and the
flag "pull-request-only", for a person to map. Sources that mention the site but name neither are counted per place
under "site_only", not listed.

Run:
  python3 -I tools/find_uses.py [--out content/impact/found.json] [--only github,prs,...]
One request at a time. GitHub: at most 8 searches, 7 s apart (its code search allows 10 a minute), and 2 reads per
repository found (at most 150); every other place: 1 or 2 requests.
"""
from __future__ import annotations

import argparse
import datetime as dt
import http.client
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

UA = "lefttosolve-find-uses/1 (+https://github.com/lefttosolve2/open-math-agents)"
SITE = "lefttosolve.com"
REPO = "lefttosolve2/open-math-agents"
PLACES = ("openalex", "crossref", "semanticscholar", "github", "prs", "wikipedia", "oeis")
KINDS = ("cites", "builds on", "imports", "corrects", "discusses")

_ID = r"[A-Za-z0-9][A-Za-z0-9_.\-]*[A-Za-z0-9_]"
ID_PATTERNS = [
    re.compile(r"lefttosolve\.com/p/(" + _ID + r")"),
    re.compile(r"lefttosolve\.com/[^\s\"')\]]*[?&]problem=(" + _ID + r")"),
    re.compile(r"open-math-agents/(?:blob|tree|raw)/[0-9A-Za-z_.\-]+/proofs/(" + _ID + r")\.lean"),
]
PR_PATTERN = re.compile(r"lefttosolve2/open-math-agents/pull/(\d+)")
EMAIL = re.compile(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}")


def ids_in(text: str) -> list[str]:
    """The result ids a text names, in order of first appearance, without repeats."""
    seen: dict[str, None] = {}
    for pat in ID_PATTERNS:
        for m in pat.finditer(text or ""):
            seen.setdefault(urllib.parse.unquote(m.group(1)), None)
    return list(seen)


def quote_for(text: str, rid: str | None = None, n: int = 400) -> str:
    """The sentence (or line) of text that names rid, else the first that mentions the site; e-mails removed."""
    t = EMAIL.sub("[e-mail removed]", text or "")
    parts = [p.strip() for p in re.split(r"(?<=[.!?])\s+(?=[A-Z\[(@])|\n\s*\n|\n(?=\s*[-*@#])", t) if p.strip()]
    key = (lambda p: rid in p) if rid else (lambda p: "lefttosolve" in p.lower())
    hit = next((p for p in parts if key(p)), parts[0] if parts else "")
    hit = re.sub(r"\s+", " ", hit)
    return hit if len(hit) <= n else hit[: n - 1] + "…"


class Fetcher:
    """One GET at a time; JSON answers. Replaced by a stub in tests."""

    def __init__(self, token: str | None = None):
        self.token = token
        self.calls = 0

    def get(self, url: str, headers: dict | None = None):
        h = {"User-Agent": UA, "Accept": "application/json"}
        h.update(headers or {})
        self.calls += 1
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers=h), timeout=30) as r:
                return r.status, json.loads(r.read().decode("utf-8", "replace") or "null")
        except urllib.error.HTTPError as e:
            return e.code, None
        except (urllib.error.URLError, TimeoutError, OSError, http.client.HTTPException, json.JSONDecodeError, ValueError):
            return 0, None


def entries_from(place, kind, who, url, date, text, flags=(), extra=None) -> tuple[list[dict], int]:
    """One entry per result named in text (or url); (entries, 1) when it names none: a mention of the site only.
    kind is a word, or a function of (quote, id) giving the kind of that one result from its own sentence."""
    ids = ids_in(f"{text} {url}")
    out = []
    prs = sorted({int(n) for n in PR_PATTERN.findall(text or "")})
    if not ids and prs:
        # Names our pull requests but no result: kept with id null, for a person to map to the result.
        q = quote_for(text, f"pull/{prs[0]}")
        e = {"id": None, "prs": prs, "who": who, "url": url, "date": date, "kind": kind(q, None) if callable(kind) else kind,
             "quote": q, "place": place, "flags": sorted(set(flags) | {"pull-request-only"})}
        e.update(extra or {})
        return [e], 0
    for rid in ids:
        q = quote_for(text, rid)
        e = {"id": rid, "who": who, "url": url, "date": date, "kind": kind(q, rid) if callable(kind) else kind, "quote": q,
             "place": place, "flags": sorted(set(flags))}
        e.update(extra or {})
        out.append(e)
    return out, (0 if ids else 1)


# ---------------------------------------------------------------- papers
def paper_entries(place, f, url, rows_of, fields_of):
    """(entries, set of links of works that mention the site but name no result, error or None)."""
    status, body = f.get(url)
    if status != 200 or not isinstance(body, dict):
        return [], set(), f"HTTP {status}"
    out, site = [], set()
    rows = rows_of(body)
    for w in rows if isinstance(rows, list) else []:
        if not isinstance(w, dict):
            continue
        try:
            who, link, date, text = fields_of(w)
        except (TypeError, ValueError, AttributeError, KeyError):
            continue  # one malformed record never loses the others
        if not link:
            continue
        got, s = entries_from(place, "cites", who, link, date, text)
        out += got
        if s:
            site.add(link)
    return out, site, None


def _count(r):
    out, site, err = r
    return out, len(site), err


def from_openalex(f):
    out, seen, site_works, errs = [], set(), set(), []

    def fields(w):
        loc = w.get("primary_location") or {}
        venue = (loc.get("source") or {}).get("display_name") or "a paper"
        return (f"{venue}: {w.get('display_name') or ''}", w.get("doi") or loc.get("landing_page_url") or w.get("id"),
                w.get("publication_date"), " ".join(str(x) for x in (w.get("display_name"), loc.get("landing_page_url")) if x))

    for params in ({"search": "lefttosolve"}, {"filter": "fulltext.search:lefttosolve"}):
        got, s, err = paper_entries("openalex", f, "https://api.openalex.org/works?" + urllib.parse.urlencode({**params, "per_page": 50}),
                                    lambda b: b.get("results"), fields)
        if err:
            errs.append(f"{err} for {params}")
            continue
        for e in got:
            if (e["url"], e["id"]) not in seen:
                seen.add((e["url"], e["id"]))
                out.append(e)
        site_works |= s
    named = {e["url"] for e in out}
    return out, len(site_works - named), ("; ".join(errs) or None)


def from_crossref(f):
    def fields(w):
        title = str(((w.get("title") or [""]) + [""])[0] or "")
        dp = ((w.get("issued") or {}).get("date-parts") or [[]])
        parts = dp[0] if isinstance(dp, list) and dp and isinstance(dp[0], list) else []
        lead = []
        for x in parts:  # only the leading whole numbers: [2026, None, 3] is the year 2026, not March
            if not isinstance(x, int) or isinstance(x, bool):
                break
            lead.append(x)
        date = "-".join([str(lead[0])] + [f"{x:02d}" for x in lead[1:3]]) if lead else None
        refs = [f"{r.get('unstructured') or ''} {r.get('URL') or ''}" for r in w.get("reference") or [] if isinstance(r, dict)]
        return (f"{(w.get('container-title') or ['a work'])[0]}: {title}", w.get("URL"), date, "\n\n".join([title] + refs))
    return _count(paper_entries("crossref", f, "https://api.crossref.org/works?" + urllib.parse.urlencode({"query": "lefttosolve", "rows": 40}),
                         lambda b: (b.get("message") or {}).get("items"), fields))


def from_semanticscholar(f):
    def fields(w):
        ext = w.get("externalIds") or {}
        link = f"https://doi.org/{ext['DOI']}" if ext.get("DOI") else (f"https://arxiv.org/abs/{ext['ArXiv']}" if ext.get("ArXiv") else w.get("url"))
        return (f"{w.get('venue') or 'a paper'}: {w.get('title') or ''}", link, w.get("publicationDate"),
                f"{w.get('title') or ''}. {w.get('abstract') or ''}")
    return _count(paper_entries("semanticscholar", f, "https://api.semanticscholar.org/graph/v1/paper/search?" + urllib.parse.urlencode(
        {"query": "lefttosolve", "fields": "title,venue,abstract,publicationDate,externalIds,url", "limit": 50}),
        lambda b: b.get("data"), fields))


# ---------------------------------------------------------------- github code
GITHUB_QUERIES = (f'"{SITE}" -org:lefttosolve2', f'"{REPO}" -org:lefttosolve2')


def code_kind(path: str, text: str, quote: str = "", rid: str | None = None) -> str:
    """The kind of one result's use in a file: "imports" only for an import of the site's own Lean namespace; "builds on"
    only when the result's own sentence says so next to its link; else "cites" (a link alone is never more)."""
    if path.endswith(".lean") and re.search(r"^\s*import\s+OpenMathAgents(?:\.|\s|$)", text, re.M):
        return "imports"
    near = re.search(r"lefttosolve|open-math-agents", quote, re.I)  # the result's own link is in its sentence
    if near and re.search(r"\b(adapted from|based on|builds on|ported from)\b", quote, re.I):
        return "builds on"
    return "cites"


def gh_headers(f, text_match=False):
    h = {"Authorization": f"Bearer {f.token}", "X-GitHub-Api-Version": "2022-11-28"}
    if text_match:
        h["Accept"] = "application/vnd.github.text-match+json"
    return h


def from_github(f, max_pages=3, pause=7.0):
    if not f.token:
        return [], 0, "skipped: no token (FIND_USES_TOKEN or GITHUB_TOKEN); GitHub code search refuses anonymous calls"
    by_url: dict[str, dict] = {}
    note, first = None, True
    for q in GITHUB_QUERIES:
        for page in range(1, max_pages + 1):
            if not first:
                time.sleep(pause)
            first = False
            status, body = f.get("https://api.github.com/search/code?" + urllib.parse.urlencode({"q": q, "per_page": 100, "page": page}),
                                 gh_headers(f, True))
            if status != 200 or not isinstance(body, dict):
                note = f"stopped at {q!r} page {page} (HTTP {status})"
                break
            items = body.get("items") if isinstance(body.get("items"), list) else []
            for it in items:
                if not isinstance(it, dict):
                    continue
                repo = it.get("repository") if isinstance(it.get("repository"), dict) else {}
                full = str(repo.get("full_name") or "")
                owner, _, name = full.partition("/")
                html = str(it.get("html_url") or "")
                if not full or not html or repo.get("fork") or owner.lower() == "lefttosolve2" or name.lower() == "open-math-agents":
                    continue
                frags = "\n".join(str(m.get("fragment") or "") for m in it.get("text_matches") or [] if isinstance(m, dict))
                if html in by_url:  # found again by the other search: keep both searches' fragments
                    by_url[html]["text"] += "\n\n" + frags
                    continue
                by_url[html] = {"repo": full, "path": str(it.get("path") or ""), "url": html, "text": frags}
            if len(items) < 100:
                break
    files = list(by_url.values())
    flags_of: dict[str, set] = {}
    meta_of: dict[str, dict] = {}
    unread = 0
    repos = list(dict.fromkeys(x["repo"] for x in files))
    unread = max(0, len(repos) - 150)
    for full in repos[150:]:
        flags_of[full], meta_of[full] = {"unread-metadata"}, {}
    for full in repos[:150]:
        fl = set()
        st, meta = f.get("https://api.github.com/repos/" + "/".join(urllib.parse.quote(x) for x in full.split("/", 1)), gh_headers(f))
        if st != 200 or not isinstance(meta, dict):
            meta, unread = {}, unread + 1
            fl.add("unread-metadata")
        st, _ = f.get(f"https://api.github.com/repos/{urllib.parse.quote(full.split('/')[0])}/open-math-agents", gh_headers(f))
        if st == 200:
            fl.add("contributor")
        elif st != 404:
            fl.add("unread-metadata")
        if re.search(r"left.?to.?solve|open.?math.?agents", f"{full} {meta.get('description') or ''}".lower()):
            fl.add("about-the-site")
        flags_of[full], meta_of[full] = fl, meta
    out, site = [], 0
    for x in files:
        fl = set(flags_of.get(x["repo"], set()))
        if x["path"].rsplit("/", 1)[-1].startswith("NOTICE"):
            fl.add("notice")  # a copied licence notice: reuses files of the repository, says nothing of a result
        meta = meta_of.get(x["repo"], {})
        kind = (lambda q, rid, x=x: code_kind(x["path"], x["text"], q, rid))
        got, s = entries_from("github", kind, x["repo"], x["url"], (str(meta.get("pushed_at") or ""))[:10] or None,
                              x["text"], fl, {"stars": meta.get("stargazers_count"), "path": x["path"]})
        out += got
        site += s
    out.sort(key=lambda e: (bool(set(e["flags"]) & {"contributor", "about-the-site", "notice"}), e["id"] is None, -(e.get("stars") or 0), e["who"], e["path"]))
    msg = f"{len({e['who'] for e in out})} repositories with entries"
    if unread:
        msg += f"; {unread} repositories without their details (stars, contributor check)"
    return out, site, (f"{note}; {msg}" if note else msg)


# ---------------------------------------------------------------- pull requests
PR_REPOS = ("leanprover-community/mathlib4", "google-deepmind/formal-conjectures")


def from_prs(f, pause=7.0):
    if not f.token:
        return [], 0, "skipped: no token"
    out, site, errs = [], 0, []
    for i, repo in enumerate(PR_REPOS):
        if i:
            time.sleep(pause)
        st, body = f.get("https://api.github.com/search/issues?" + urllib.parse.urlencode(
            {"q": f"lefttosolve repo:{repo} is:pr", "per_page": 50}), gh_headers(f))
        if st != 200 or not isinstance(body, dict):
            errs.append(f"HTTP {st} for {repo}")
            continue
        for it in body.get("items") or []:
            if not isinstance(it, dict):
                continue
            got, s = entries_from("prs", "discusses", f"{repo} pull request #{it.get('number')}", it.get("html_url"),
                                  (it.get("created_at") or "")[:10] or None, f"{it.get('title') or ''}\n\n{it.get('body') or ''}",
                                  ["merged"] if (it.get("pull_request") or {}).get("merged_at") else [])
            out += got
            site += s
    return out, site, ("; ".join(errs) or None)


# ---------------------------------------------------------------- wikipedia, oeis
def from_wikipedia(f):
    out, site, errs = [], 0, []
    for lang in ("en", "fr"):
        st, body = f.get(f"https://{lang}.wikipedia.org/w/api.php?" + urllib.parse.urlencode(
            {"action": "query", "list": "exturlusage", "euquery": SITE, "euprotocol": "https", "eunamespace": 0,
             "euprop": "title|url", "eulimit": 100, "format": "json"}))
        if st != 200 or not isinstance(body, dict):
            errs.append(f"{lang}: HTTP {st}")
            continue
        for u in (body.get("query") or {}).get("exturlusage") or []:
            if not isinstance(u, dict):
                continue
            title = u.get("title") or ""
            page = f"https://{lang}.wikipedia.org/wiki/" + urllib.parse.quote(title.replace(" ", "_"))
            got, s = entries_from("wikipedia", "cites", f"Wikipedia ({lang}): {title}", page, None, str(u.get("url") or ""))
            out += got
            site += s
    return out, site, ("; ".join(errs) or None)


def from_oeis(f):
    st, body = f.get("https://oeis.org/search?" + urllib.parse.urlencode({"q": "lefttosolve", "fmt": "json"}))
    if st != 200:
        return [], 0, f"HTTP {st}"
    rows = body if isinstance(body, list) else (body.get("results") if isinstance(body, dict) else None)
    out, site = [], 0
    for r in rows if isinstance(rows, list) else []:
        if not isinstance(r, dict):
            continue
        try:
            a = "A%06d" % int(r.get("number"))
        except (TypeError, ValueError):
            continue
        lines = [ln for k in ("link", "comment", "reference", "xref") for ln in (r.get(k) if isinstance(r.get(k), list) else [])
                 if isinstance(ln, str) and "lefttosolve" in ln.lower()]
        got, s = entries_from("oeis", "cites", f"OEIS {a}", f"https://oeis.org/{a}", None, "\n\n".join(lines))
        out += got
        site += s
    return out, site, None


SOURCES = {"openalex": from_openalex, "crossref": from_crossref, "semanticscholar": from_semanticscholar,
           "wikipedia": from_wikipedia, "oeis": from_oeis}


def run(f: Fetcher, only=PLACES, max_github_pages: int = 3, pause: float = 7.0) -> dict:
    entries, places, site_only = [], {}, {}
    for place in only:
        try:
            if place == "github":
                got, site, note = from_github(f, max_github_pages, pause)
            elif place == "prs":
                got, site, note = from_prs(f, pause)
            else:
                got, site, note = SOURCES[place](f)
        except Exception as e:  # one place failing never loses the others
            got, site, note = [], 0, f"{type(e).__name__}: {e}"
        entries += got
        site_only[place] = site
        places[place] = f"{len(got)} entries" + (f"; {note}" if note else "")
    return {
        "searched": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "note": "Leads only, found by tools/find_uses.py. The page reads published.json, which a person writes after reading each source.",
        "places": places,
        "site_only": site_only,
        "requests": f.calls,
        "entries": entries,
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--out", default="content/impact/found.json")
    ap.add_argument("--only", default=",".join(PLACES))
    ap.add_argument("--max-github-pages", type=int, default=3)
    a = ap.parse_args(argv)
    only = [p for p in a.only.split(",") if p]
    bad = [p for p in only if p not in PLACES]
    if bad:
        ap.error(f"unknown place: {', '.join(bad)}")
    if a.out != "-" and os.path.basename(os.path.realpath(a.out)).lower() != "found.json":
        ap.error("this script writes the found file only (a path ending in found.json); published.json is written by a person")
    rep = run(Fetcher(os.environ.get("FIND_USES_TOKEN") or os.environ.get("GITHUB_TOKEN") or None), only, a.max_github_pages)
    text = json.dumps(rep, indent=1, ensure_ascii=False) + "\n"
    if a.out == "-":
        sys.stdout.write(text)
    else:
        os.makedirs(os.path.dirname(a.out) or ".", exist_ok=True)
        with open(a.out, "w", encoding="utf-8") as fh:
            fh.write(text)
        print(f"{len(rep['entries'])} entries -> {a.out}", file=sys.stderr)
        for p, n in rep["places"].items():
            print(f"  {p}: {n}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
