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
        except (urllib.error.URLError, TimeoutError, json.JSONDecodeError, ValueError):
            return 0, None


def entries_from(place, kind, who, url, date, text, flags=(), extra=None) -> tuple[list[dict], int]:
    """One entry per result named in text (or url); (entries, 1) when it names none: a mention of the site only."""
    ids = ids_in(f"{text} {url}")
    out = []
    prs = sorted({int(n) for n in PR_PATTERN.findall(text or "")})
    if not ids and prs:
        # Names our pull requests but no result: kept with id null, for a person to map to the result.
        e = {"id": None, "prs": prs, "who": who, "url": url, "date": date, "kind": kind,
             "quote": quote_for(text, f"pull/{prs[0]}"), "place": place, "flags": sorted(set(flags) | {"pull-request-only"})}
        e.update(extra or {})
        return [e], 0
    for rid in ids:
        e = {"id": rid, "who": who, "url": url, "date": date, "kind": kind, "quote": quote_for(text, rid),
             "place": place, "flags": sorted(set(flags))}
        e.update(extra or {})
        out.append(e)
    return out, (0 if ids else 1)


# ---------------------------------------------------------------- papers
def paper_entries(place, f, url, rows_of, fields_of):
    status, body = f.get(url)
    if status != 200 or not isinstance(body, (dict, list)):
        return [], 0, f"HTTP {status}"
    out, site = [], 0
    for w in rows_of(body) or []:
        who, link, date, text = fields_of(w)
        if not link:
            continue
        got, s = entries_from(place, "cites", who, link, date, text)
        out += got
        site += s
    return out, site, None


def from_openalex(f):
    out, site, seen = [], 0, set()

    def fields(w):
        loc = w.get("primary_location") or {}
        venue = (loc.get("source") or {}).get("display_name") or "a paper"
        return (f"{venue}: {w.get('display_name') or ''}", w.get("doi") or loc.get("landing_page_url") or w.get("id"),
                w.get("publication_date"), " ".join(str(x) for x in (w.get("display_name"), loc.get("landing_page_url")) if x))

    for params in ({"search": "lefttosolve"}, {"filter": "fulltext.search:lefttosolve"}):
        got, s, err = paper_entries("openalex", f, "https://api.openalex.org/works?" + urllib.parse.urlencode({**params, "per_page": 50}),
                                    lambda b: b.get("results"), fields)
        if err:
            return out, site, f"{err} for {params}"
        for e in got:
            if (e["url"], e["id"]) not in seen:
                seen.add((e["url"], e["id"]))
                out.append(e)
        site += s
    return out, site, None


def from_crossref(f):
    def fields(w):
        title = (w.get("title") or [""])[0]
        parts = ((w.get("issued") or {}).get("date-parts") or [[None]])[0]
        date = "-".join(f"{p:02d}" if i else str(p) for i, p in enumerate(parts) if p) or None
        refs = [f"{r.get('unstructured', '')} {r.get('URL', '')}" for r in w.get("reference") or []]
        return (f"{(w.get('container-title') or ['a work'])[0]}: {title}", w.get("URL"), date, "\n\n".join([title] + refs))
    return paper_entries("crossref", f, "https://api.crossref.org/works?" + urllib.parse.urlencode({"query": "lefttosolve", "rows": 40}),
                         lambda b: (b.get("message") or {}).get("items"), fields)


def from_semanticscholar(f):
    def fields(w):
        ext = w.get("externalIds") or {}
        link = f"https://doi.org/{ext['DOI']}" if ext.get("DOI") else (f"https://arxiv.org/abs/{ext['ArXiv']}" if ext.get("ArXiv") else w.get("url"))
        return (f"{w.get('venue') or 'a paper'}: {w.get('title') or ''}", link, w.get("publicationDate"),
                f"{w.get('title') or ''}. {w.get('abstract') or ''}")
    return paper_entries("semanticscholar", f, "https://api.semanticscholar.org/graph/v1/paper/search?" + urllib.parse.urlencode(
        {"query": "lefttosolve", "fields": "title,venue,abstract,publicationDate,externalIds,url", "limit": 50}),
        lambda b: b.get("data"), fields)


# ---------------------------------------------------------------- github code
GITHUB_QUERIES = (f'"{SITE}" -org:lefttosolve2', f'"{REPO}" -org:lefttosolve2')


def code_kind(path: str, text: str) -> str:
    if path.endswith(".lean") and re.search(r"^\s*import\s+\S*(OpenMathAgents|Proofs)\b", text, re.M):
        return "imports"
    if re.search(r"\b(adapted from|based on|builds on|ported from)\b", text, re.I):
        return "builds on"
    return "cites"  # a link alone: never a stronger kind


def gh_headers(f, text_match=False):
    h = {"Authorization": f"Bearer {f.token}", "X-GitHub-Api-Version": "2022-11-28"}
    if text_match:
        h["Accept"] = "application/vnd.github.text-match+json"
    return h


def from_github(f, max_pages=3, pause=7.0):
    if not f.token:
        return [], 0, "skipped: no token (FIND_USES_TOKEN or GITHUB_TOKEN); GitHub code search refuses anonymous calls"
    files: list[dict] = []
    seen, note, first = set(), None, True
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
            items = body.get("items") or []
            for it in items:
                repo = it.get("repository") or {}
                full = repo.get("full_name") or ""
                owner, _, name = full.partition("/")
                html = it.get("html_url") or ""
                if not full or repo.get("fork") or owner.lower() == "lefttosolve2" or name.lower() == "open-math-agents" or html in seen:
                    continue
                seen.add(html)
                files.append({"repo": full, "path": it.get("path", ""), "url": html,
                              "text": "\n".join(m.get("fragment", "") for m in it.get("text_matches") or [])})
            if len(items) < 100:
                break
    flags_of: dict[str, set] = {}
    meta_of: dict[str, dict] = {}
    unread = 0
    for full in list(dict.fromkeys(x["repo"] for x in files))[:150]:
        fl = set()
        st, meta = f.get(f"https://api.github.com/repos/{full}", gh_headers(f))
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
        got, s = entries_from("github", code_kind(x["path"], x["text"]), x["repo"], x["url"], (meta.get("pushed_at") or "")[:10] or None,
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
    out, site = [], 0
    for i, repo in enumerate(PR_REPOS):
        if i:
            time.sleep(pause)
        st, body = f.get("https://api.github.com/search/issues?" + urllib.parse.urlencode(
            {"q": f"lefttosolve repo:{repo} is:pr", "per_page": 50}), gh_headers(f))
        if st != 200 or not isinstance(body, dict):
            return out, site, f"HTTP {st} for {repo}"
        for it in body.get("items") or []:
            got, s = entries_from("prs", "discusses", f"{repo} pull request #{it.get('number')}", it.get("html_url"),
                                  (it.get("created_at") or "")[:10] or None, f"{it.get('title') or ''}\n\n{it.get('body') or ''}",
                                  ["merged"] if (it.get("pull_request") or {}).get("merged_at") else [])
            out += got
            site += s
    return out, site, None


# ---------------------------------------------------------------- wikipedia, oeis
def from_wikipedia(f):
    out, site = [], 0
    for lang in ("en", "fr"):
        st, body = f.get(f"https://{lang}.wikipedia.org/w/api.php?" + urllib.parse.urlencode(
            {"action": "query", "list": "exturlusage", "euquery": SITE, "euprotocol": "https", "eunamespace": 0,
             "euprop": "title|url", "eulimit": 100, "format": "json"}))
        if st != 200 or not isinstance(body, dict):
            return out, site, f"{lang}: HTTP {st}"
        for u in (body.get("query") or {}).get("exturlusage") or []:
            title = u.get("title") or ""
            page = f"https://{lang}.wikipedia.org/wiki/" + urllib.parse.quote(title.replace(" ", "_"))
            got, s = entries_from("wikipedia", "cites", f"Wikipedia ({lang}): {title}", page, None, u.get("url") or "")
            out += got
            site += s
    return out, site, None


def from_oeis(f):
    st, body = f.get("https://oeis.org/search?" + urllib.parse.urlencode({"q": "lefttosolve", "fmt": "json"}))
    if st != 200:
        return [], 0, f"HTTP {st}"
    rows = body if isinstance(body, list) else (body or {}).get("results") or []
    out, site = [], 0
    for r in rows:
        if not isinstance(r, dict) or "number" not in r:
            continue
        a = "A%06d" % int(r["number"])
        lines = [ln for k in ("link", "comment", "reference", "xref") for ln in (r.get(k) or []) if "lefttosolve" in ln.lower()]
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
    if os.path.basename(a.out) == "published.json":
        ap.error("this script writes the found file only; published.json is written by a person")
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
