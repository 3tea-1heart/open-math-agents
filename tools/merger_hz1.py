#!/usr/bin/env python3
"""The merger's own check on hz1 (the checking server), behind the repository variable MERGER_CHECK (backlog.yml):

  off (unset, "off", anything else): nothing here runs (tools/merger_hz1.sh starts no poller): the merger as before.
  shadow: the heads check-proof gave a verdict to in this merger (tools/merger_hz1.sh merger_hz1_note_checkproof:
          hz1/checkproof.tsv) are checked on hz1 too, and the two verdicts compared (`report`): every head that hz1
          accepts and check-proof rejected is listed (lines "MERGER_SHADOW ...", merger_hz1_parity.jsonl, the job's
          summary). Decisions still come only from check-proof: no queue row is ever written in shadow.
  hz1:    the open pull requests' heads (oldest pull request first) are checked on hz1 before check-proof answers; an
          accept whose signed receipt verifies HERE becomes a batch row (the same files and row as tools/batch_verdicts.sh
          writes for the batch checker's remote accept: "checker": "remote" and the receipt's env_commit, so the land
          audit names it), which tools/verdict_one.sh then reviews exactly like any other verdict (the diff from Git,
          the trusted re-lint from main, the shortest-proof rule, filing order, holds, merge, credit). Anything else
          (a rejection, a fault, no answer, hz1 unreachable, a receipt that does not verify) writes no row: check-proof
          decides that head as today. A fault never becomes an accept. A receipt that does not verify is recorded
          (results.jsonl: "hz1": "unverified", "receipt": its code) and that head is not sent again.

Never runs pull request code: a head's file is only read as bytes from Git (no checkout) and sent to hz1, which checks
it in its own sandbox. Only a pull request that adds exactly one file under proofs/, reductions/ or statements/ (as the
head's tree differs from the main sent) is sent; a replacement of a file on main is left to check-proof.

hz1's slots are few (8): in hz1 mode a head is not sent when it cannot land or another head already stands for its bytes;
it is only left to check-proof, as before hz1 (hz1 operator, 20 Dec: 11 of 30 minutes' accepts were one file's bytes):
  - a duplicate: within a pass only the oldest pull request of a path, or of the same bytes (git blob, so sha256), is
    sent; across passes, a head whose path or sha256 hz1 already accepted for another pull request still open at that
    head (once that one lands, the path is on main: below) is not sent;
  - a path on main: the head adds nothing and changes a file main has (already proved: "path on main", skip.tsv);
  - a prerequisite not on main: the file's header imports an OMAStatements / OMAReductions module that main (oma) does
    not hold, indexed as tools/oma_stage.lean stages them (the .lean files directly under statements/ and reductions/,
    S_ / R_ and the stem with each non-alphanumeric character as _, a key two files share being none; read from base/'s
    trees, names only; tests/test_merger_hz1.sh checks this against oma_stage.lean's own text);
  - an import oma_stage.lean can never stage (OMAStatements.A.B, or a key no file name maps to): recorded once in
    skip.tsv ("import not stageable"), never held again (the head's bytes cannot change).
  Duplicates and missing prerequisites can change (the older head rejected or closed, the prerequisite merged): they are
  held back for MERGER_HZ1_HOLD_SECONDS (hz1/held.tsv; the scan moves past them meanwhile), then looked at again. Each
  pass rewrites held.tsv to its last hour (or the hold, if longer), its well-formed rows only (ids, codes and paths).
  - bytes hz1 rejected at that path in the last 6 h, for any pull request (rejected_bytes; 24 Dec: a proof withdrawn
    from main is "the one new file" of every head branched before whose own file has landed since; each such head sent
    it once, 1,031 jobs in 48 h): held for those 6 h, sent again at once when a merged module the file imports changed
    on main. Only the slot is saved: nothing is recorded for the pull request, check-proof decides it.

Julian's rules (hz1 operator):
  - oma_commit is the main the merger lands on (base/'s HEAD); hz1 checks at its newest main at or after it, and the
    receipt's env_commit says which: recorded, and named for the land audit.
  - Only a file whose bytes are the head's counts: the receipt (Ed25519, pinned key, tools/accept_lane.py
    verify_receipt: canonical record, key id, signature, version, expiry, verdict) must carry the path, the sha256 and
    the git blob of the head's blob that would be merged; and parity "reviewed" with the compile step (proofs and
    reductions: guard and axioms too) and no failed check.
  - At most MERGER_HZ1_BATCH files in a batch (default 20, never more: the key lts-merger-1 holds 20 open jobs; the
    site lanes' key, the fallback, is shared with them), one pass's batches in flight at a time (its first batch and
    its top-ups, below), only submitted and read; their events are read until each batch ends (the leases renewed
    meanwhile), however long the waves; a batch not ended at its wait or the deadline is cancelled, every one of them.
  - Top-up (MERGER_HZ1_TOPUP, on by default; "0": off, one batch a pass as before): hz1's slots idle at a batch's tail
    (its last files running, the queue empty: 6 of 8 busy). While the pass's first batch is still followed, at most
    every MERGER_HZ1_TOPUP_SECONDS (20) the merger asks GET /v1/capacity and sends a small extra batch (at most 4
    files; within the answer's room and the key's) of the next oldest heads it already vetted in this pass (the same
    rules: duplicates, prerequisites, bytes; the same main, the same claim with the next part, -p2, -p3, ...), and
    follows its events too. Only on the hz1 operator's rule (Julian, 20 Dec): top up only while the capacity shows
    queued_all < 2 or free_slots > 0, never when queued_all >= 2 and free_slots == 0 (the merger's files go in with
    order 0, ...: ahead of the site lanes' files; this way they fill only slots that would idle, and the lanes keep
    first claim when they have work); and only while the merger's own unanswered files, over all its batches in
    flight, stay below MERGER_HZ1_BATCH (20: the key lts-merger-1 holds 20 open jobs). A pass vets up to twice
    MERGER_HZ1_BATCH heads (within MERGER_HZ1_SCAN) for this; those not sent are not counted and come again next pass.

MERGER_CHECK=large (MERGER_CHECK_MODE large): the large files below ONLY: a pass with no list, or with hz1 not idle,
sends nothing (exit 3 / 4); never an ordinary pass, no alternation; accepts become rows exactly as in hz1 mode.

Large files (hz1 or large mode; off unless base/.github/merger-hz1-large.tsv lists pull requests, "number<TAB>head" a line):
the heads that the batch checker sets aside as too large for a runner's memory (batch-check-large.tsv, memory.tsv) can
be checked here, on the hz1 operator's terms (27 Dec): ONE file at a time, only while hz1 has no other work (GET
/v1/capacity: queued_all 0 and a free slot), sent last in hz1's order (as if received now), up to the lint's own size
limit (MERGER_HZ1_LARGE_BYTES, 524288, at most 4194304), with its own try time (MERGER_HZ1_LARGE_TRY_TIMEOUT, as
MERGER_HZ1_TRY_TIMEOUT by default, at most 3600), and cancelled as soon as another file waits behind it (queued_all 1
or more after its first MERGER_HZ1_LARGE_GRACE seconds, 60, at most 3600: room for its own start). A pass with such a head and an idle hz1
sends only that file (no top-up; hz1 asked again just before it is sent); the pass after a large one is always an
ordinary one, so the large files never starve the others; a listed head is never in an ordinary pass; when every
listed head is held or skipped, the pass is the ordinary one. A cancel that fails keeps the batch named in
hz1/inflight (the next pass asks again). The usual rules hold: duplicates, prerequisites, the receipt,
MERGER_HZ1_TRIES, a row only for a verified accept.

The walk (hz1 mode; switch base/.github/merger-hz1-walk, first word "on"; anything else or no file: off, as before). The
open pull requests are walked oldest first as before, but only the ones hz1 can help count against MERGER_HZ1_SCAN:
  - never looked at: a head the merger already holds (tools/merger_hold.txt, flaghold/: it has its accept, a person
    decides), a draft, a label of WALK_HOLD;
  - left for when no other is left: a title "[batch] ..." or a label of WALK_LATER (other jobs land them), and a title
    that names a target whose file is on main. Then they are looked at in Git as before, so a wrong title loses its place
    in the line, never its check.
  With "on short" a title whose proof is on main comes right after the files main does not hold, oldest first: about
    half of them are shorter (28 Dec) and can still land as replacements. The head's file is compared here with main's
    (tools/prooflen.py and its --check-headers, as tools/verdict_one.sh does again before it lands): shorter, it is sent
    like any other (hz1 applies the same rule); not shorter: skipped; not known: held back, looked at again. Several for
    one file: one at a time, the oldest first; the next is compared with the proof main holds by then.
  Titles, drafts and labels: one GraphQL read for WALK_BATCH heads, at most WALK_READS a pass, none while the merger's
  budget is low ($ROOT/budget_low) or under WALK_FLOOR points; what was read is kept (hz1/walk.tsv: ids and a code; a
  head is read once, a draft, hold or closed one again after WALK_AGAIN). Not read: the heads as they come, as before.
  Heads held back (a duplicate, a missing prerequisite) take at most a quarter of a scan once their hold is over, the
  one held longest first. A pass that found nothing to send but moved on returns 0: the next starts at once.

The state (switch base/.github/merger-hz1-state, first word "on"; off by default): `state-save FILE` writes what the
next merger may use, `state-load FILE` gives it to a merger that has none (tools/merger_loop.sh state_save, state_load):
rejections and receipts refused here (24 h; not one refused for its main, "env_...", which a failed read of GitHub also
gives, nor for a key not pinned yet, "unknown_key"), heads skipped for their own bytes (48 h; not one too large, which the
large files' list may name by then, nor one skipped for what main holds), bytes held (6 h), sends without an answer (one
try is always left), the walk's codes, and a first line with counts and the last lines of hz1/log.txt. What depends on main
is asked again of base/ when it is loaded (still_so): a rejection is dropped when a merged module its file imports changed
(or when they were not recorded), a title's "main" when that file is gone. For heads still open only, at most MERGER_HZ1_STATE_BYTES
(3000000, 1000..9999999). An accept is never saved nor loaded: only a signed receipt read by this merger makes one.

Subcommands (ROOT: the merger's directory, with base/ = main):
  pass     one cycle: candidates, Git reads, one POST /v1/batches (and its top-ups), their events, the verdicts
           recorded; in hz1 mode the rows printed on stdout (for the merger's spool). Exit 0: a batch was checked; 3:
           nothing to send; 4: no room on hz1 (its capacity's room, or a 429: the shared queue cap or the key's):
           nothing sent, the caller asks again in MERGER_HZ1_ROOM_SECONDS, like the lanes; 2: an error (Git, the server
           unreachable or refusing): the caller waits longer.
  report   the shadow parity: hz1's verdicts joined with check-proof's for the same pull request and head; each new
           pair appended to $ROOT/merger_hz1_parity.jsonl; a line "MERGER_SHADOW <kind> pr=.. head=.. path=.." printed
           for each new pair that differs (hz1 accepts / check-proof rejects first of all).
  summary  the counts and the list of hz1-accepts that check-proof rejected, as Markdown (the job's summary).
  state-save FILE, state-load FILE   (above)
  cancel   cancel the batches recorded in flight (after a hard stop; hz1/inflight: one batch id a line).

Environment: MERGER_CHECK_MODE (shadow | hz1; else nothing is done), ROOT, REPO, GITHUB_RUN_ID (the row's URL),
LEANFAST_URL, LEANFAST_KEY_ID (lts-merger-1, or the site lanes' key: tools/merger_hz1.sh), LEANFAST_SECRET_FILE (the key,
never logged), MERGER_HZ1_GIT_URL (default
https://github.com/$REPO), MERGER_HZ1_BATCH (20, 1..20), MERGER_HZ1_SCAN (heads read per pass, 60, 1..400),
MERGER_HZ1_WAIT_MAX (3600, 60..14400), MERGER_HZ1_LEASE (900, 60..7200), MERGER_HZ1_TRY_TIMEOUT (1800, 60..3600),
MERGER_HZ1_LOST_SECONDS (600, 30..3600), MERGER_HZ1_DEADLINE (unix time: no wait past it), MERGER_HZ1_MAX_BYTES (262144),
MERGER_HZ1_TRIES (3: a head sent that often without an answer is left to check-proof), MERGER_HZ1_REFS_MAX_AGE (900),
MERGER_HZ1_ENV_DEPTH (1000, 10..5000: main's commits read to place a receipt's env_commit after oma; when no path is
found, the log says whether oma or env_commit was outside that window, the window cut their history, or both were
there and env_commit is not after oma),
MERGER_HZ1_HOLD_SECONDS (900, 0..86400: a head held back as a duplicate or for its prerequisite is not looked at again
before), MERGER_HZ1_TOPUP (1; "0": no top-up), MERGER_HZ1_TOPUP_SECONDS (20, 2..600: the least time between two
capacity asks for a top-up),
MERGER_HZ1_RECEIPT_KEYS (JSON key_id -> base64 public key; default hz1's production key, tests/hz1_prod_receipt.json).
Logs: ids, paths, hashes and counts only; never the key, a file's text or hz1's reasons (they can quote the file).
"""
import datetime, hashlib, importlib.util, json, os, re, secrets, signal, subprocess, sys, tempfile, threading, time, urllib.parse

HERE = os.path.dirname(os.path.abspath(__file__))
STOP = threading.Event()
# hz1's production receipt key (public; live since 18 Dec 2026; also GET /v1/receipt-key on hz1)
PROD_KEYS = '{"748a0fabf475b93f": "QoWIuWenDf9qNkxUM2XnDKtuJqvvPGZEjDzvmbzJ6J8="}'
PATH_RE = re.compile(r"(proofs|reductions|statements)/([A-Za-z0-9_.'-]+)\.lean")
HEX40 = re.compile(r"[0-9a-f]{40}")
BATCH_CAP = 20   # (the key lts-merger-1: 20 open jobs, Julian 20 Dec)
TOPUP_MAX = 4    # (files in one top-up batch: a few slots' worth, hz1 keeps 2-4 queued)


def _load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + ".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


AL = _load("accept_lane")   # verify_receipt, parse_receipt_keys, git_blob, sync_fault; AL.LF: tools/leanfast.py
LF = AL.LF


def log(msg):
    print(time.strftime("%H:%M:%S", time.gmtime()) + " merger hz1: " + msg, file=sys.stderr, flush=True)


def num(name, default, lo, hi):
    v = os.environ.get(name, "").strip()
    n = int(v) if re.fullmatch(r"[0-9]{1,7}", v) else default
    return max(lo, min(hi, n))


def switched(base, name, word=None):
    """base/.github/<name>: its first word is "on" (and its second this word, when one is given)."""
    try:
        with open(os.path.join(base, ".github", name), encoding="utf-8", errors="replace") as f:
            return f.read(200).split()[:2 if word else 1] == ["on"] + [word] * bool(word)
    except OSError:
        return False


class Cfg:
    def __init__(self):
        self.root = os.environ.get("ROOT") or os.getcwd()
        self.mode = os.environ.get("MERGER_CHECK_MODE", "off")
        self.large_only = self.mode == "large"   # (hz1 mode for the listed large files only: the docstring)
        if self.large_only:
            self.mode = "hz1"
        self.repo = os.environ.get("REPO", "")
        self.run_id = os.environ.get("GITHUB_RUN_ID", "")
        self.git_url = os.environ.get("MERGER_HZ1_GIT_URL") or (f"https://github.com/{self.repo}" if self.repo else "")
        self.batch = num("MERGER_HZ1_BATCH", BATCH_CAP, 1, BATCH_CAP)
        self.scan = num("MERGER_HZ1_SCAN", 60, 1, 400)
        self.wait_max = num("MERGER_HZ1_WAIT_MAX", 3600, 60, 14400)
        self.lease = num("MERGER_HZ1_LEASE", 900, 60, 7200)
        self.try_timeout = num("MERGER_HZ1_TRY_TIMEOUT", 1800, 60, 3600)
        self.lost = num("MERGER_HZ1_LOST_SECONDS", 600, 30, 3600)
        self.max_bytes = num("MERGER_HZ1_MAX_BYTES", 262144, 1024, 4194304)
        self.tries = num("MERGER_HZ1_TRIES", 3, 1, 20)
        self.refs_age = num("MERGER_HZ1_REFS_MAX_AGE", 900, 10, 86400)
        self.env_depth = num("MERGER_HZ1_ENV_DEPTH", 1000, 10, 5000)
        self.hold = num("MERGER_HZ1_HOLD_SECONDS", 900, 0, 86400)
        self.topup = os.environ.get("MERGER_HZ1_TOPUP", "1").strip() != "0"
        self.topup_every = num("MERGER_HZ1_TOPUP_SECONDS", 20, 2, 600)
        # (27 Dec, the lint's larger limits: up to 4 MiB a large file, tools/large_proofs.txt; its own try time, as long
        # as hz1 allows, 3600; and a grace before a cancel up to 3600 s, so a long large check is not cancelled for a
        # file that queues behind it. Unset: 524288, MERGER_HZ1_TRY_TIMEOUT and 60, as before)
        self.large_bytes = num("MERGER_HZ1_LARGE_BYTES", 524288, 1024, 4194304)
        self.large_try_timeout = num("MERGER_HZ1_LARGE_TRY_TIMEOUT", self.try_timeout, 60, 3600)
        self.large_grace = num("MERGER_HZ1_LARGE_GRACE", 60, 10, 3600)
        self.no_large = False   # (this pass: the ordinary one, the large files' turn given up)
        self.open_heads = {}   # (hz1 mode: {pr: head} of the open pull requests, read_refs)
        self.walk = self.mode == "hz1" and not self.large_only and switched(os.path.join(self.root, "base"), "merger-hz1-walk")
        self.short = {}   # ("on short": {(pr, head): the proof on main its title names}, this pass)
        self.short_on = self.walk and switched(os.path.join(self.root, "base"), "merger-hz1-walk", "short")
        self.more = False   # (the walk: heads left to look at after this pass)
        self.state_bytes = num("MERGER_HZ1_STATE_BYTES", 3000000, 1000, 9999999)
        d = os.environ.get("MERGER_HZ1_DEADLINE", "")
        self.deadline = int(d) if re.fullmatch(r"[1-9][0-9]{9}", d) else 0
        self.keys = AL.parse_receipt_keys(os.environ.get("MERGER_HZ1_RECEIPT_KEYS") or PROD_KEYS)
        self.dir = os.path.join(self.root, "hz1")
        self.base = os.path.join(self.root, "base")

    def p(self, *a):
        return os.path.join(self.dir, *a)


# --- state -------------------------------------------------------------------------------------------------------------
def append(path, line):
    with open(path, "a", encoding="utf-8") as f:
        f.write(line + "\n")


def jsonl(path):
    out = []
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                try:
                    v = json.loads(line)
                except ValueError:
                    continue
                if isinstance(v, dict):
                    out.append(v)
    except FileNotFoundError:
        pass
    return out


def tsv(path, n):
    rows = []
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                r = line.rstrip("\n").split("\t")
                if len(r) >= n:
                    rows.append(r)
    except FileNotFoundError:
        pass
    return rows


def write_atomic(path, data: bytes):
    d = os.path.dirname(path)
    os.makedirs(d, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=d, prefix=".tmp.")
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def answered(cfg):
    """(pr, head) -> hz1's last recorded class (accepted, rejected, fault, unverified: an accept whose receipt did not
    verify here, never sent again); a head without an answer is not here."""
    return {(r.get("pr"), r.get("head")): r.get("hz1") for r in jsonl(cfg.p("results.jsonl"))}


def tries(cfg):
    """(pr, head) -> how many times it was sent (counted when hz1 took its batch, so a pass killed mid-batch counts)."""
    t = {}
    for r in tsv(cfg.p("tries.tsv"), 2):
        if r[0].isdigit():
            t[(int(r[0]), r[1])] = t.get((int(r[0]), r[1]), 0) + 1
    return t


def skipped(cfg):
    return {(int(r[0]), r[1]) for r in tsv(cfg.p("skip.tsv"), 2) if r[0].isdigit()}


def held(cfg):
    """(pr, head) -> the last time a pass held it back (hz1/held.tsv: t, pr, head, reason, path): a duplicate or a
    prerequisite not on main, both of which can change, so looked at again after MERGER_HZ1_HOLD_SECONDS."""
    h = {}
    for r in tsv(cfg.p("held.tsv"), 4):
        if r[0].isdigit() and r[1].isdigit():
            k = (int(r[1]), r[2])
            h[k] = max(h.get(k, 0), int(r[0]))
    return h


HELD_KEEP = 3600   # (held.tsv keeps its last hour; the hold, when longer)
REJECTED_HOLD = 6 * 3600   # (bytes hz1 rejected are not sent again before, unless a module they import changed on main)


def prune_held(cfg, now=None):
    """hz1/held.tsv cut to its rows of the last hour (or of MERGER_HZ1_HOLD_SECONDS, if longer: a hold still running is
    never forgotten; a rejected_bytes row: REJECTED_HOLD), well-formed ones only (t, pr, head, reason code, path: ids
    and paths), rewritten atomically at the start of a pass: it is appended to every pass a head is held, and read whole by each."""
    path = cfg.p("held.tsv")
    try:
        with open(path, encoding="utf-8", errors="replace") as f:
            lines = f.read().splitlines()
    except FileNotFoundError:
        return
    now = now or time.time()
    since, since_rej = now - max(HELD_KEEP, cfg.hold), now - max(REJECTED_HOLD, cfg.hold)
    keep = []
    for line in lines:
        r = line.split("\t")
        if (len(r) == 5 and re.fullmatch(r"[1-9][0-9]{0,11}", r[0])
                and int(r[0]) >= (since_rej if r[3] == "rejected_bytes" else since) and re.fullmatch(r"[1-9][0-9]{0,8}", r[1])
                and HEX40.fullmatch(r[2]) and r[3] in ("duplicate", "prerequisite", "repeat_timeout", "rejected_bytes", "not_compared") and PATH_RE.fullmatch(r[4])):
            keep.append(line)
    if len(keep) != len(lines):
        write_atomic(path, "".join(k + "\n" for k in keep).encode())


def accepted_open(cfg):
    """({path: {pr}}, {sha256: {pr}}) of hz1's accepts (results.jsonl) whose pull request is still open at that head:
    those bytes are already on their way through tools/verdict_one.sh (merged: the path is on main)."""
    by_path, by_sha = {}, {}
    for r in jsonl(cfg.p("results.jsonl")):
        pr, h = r.get("pr"), r.get("head")
        if r.get("hz1") != "accepted" or not isinstance(pr, int) or cfg.open_heads.get(pr) != h:
            continue
        if isinstance(r.get("path"), str):
            by_path.setdefault(r["path"], set()).add(pr)
        if isinstance(r.get("sha256"), str):
            by_sha.setdefault(r["sha256"], set()).add(pr)
    return by_path, by_sha


REPEAT_TIMEOUT_HOLD = 6 * 3600   # (hz1 counts its repeat timeouts on the same input over 6 h)
_REPEAT_TIMEOUT = re.compile(r"\s*timeout \(repeat\b")


def repeat_timeouts(cfg, now=None):
    """{sha256} of the bytes hz1 answered with a repeat-timeout fault ("timeout (repeat: N earlier timeouts on this input
    within 6 h)", recorded here as the code repeat_timeout) in the last 6 h: held back (hz1 mode) for those 6 h, whatever
    the pull request, as the bytes of an open accept are; check-proof decides them meanwhile."""
    since = (now or time.time()) - REPEAT_TIMEOUT_HOLD
    out = set()
    for r in jsonl(cfg.p("results.jsonl")):
        if (r.get("hz1") == "fault" and r.get("receipt") == "repeat_timeout" and isinstance(r.get("sha256"), str)
                and isinstance(r.get("t"), int) and r["t"] >= since):
            out.add(r["sha256"])
    return out


def recent_rejections(cfg, now=None):
    """[(path, blob, imports)] hz1 rejected in the last REJECTED_HOLD seconds (their last rejection); imports: the
    merged modules the file imports, as sent ({"library.key": main's blob}). A row without them holds nothing."""
    since, last = (now or time.time()) - REJECTED_HOLD, {}
    for r in jsonl(cfg.p("results.jsonl")):
        if r.get("hz1") == "rejected" and isinstance(r.get("path"), str) and isinstance(r.get("blob"), str):
            last[(r["path"], r["blob"])] = r
    return [(p, b, r["imports"]) for (p, b), r in last.items()
            if isinstance(r.get("imports"), dict) and isinstance(r.get("t"), int) and r["t"] >= since]


def rejected_heads(cfg, paths):
    """The heads whose last row in held.tsv is rejected_bytes at one of these paths (still held): the scan moves past
    them for as long, not only MERGER_HZ1_HOLD_SECONDS (hundreds of them would fill every scan, oldest first)."""
    last = {}
    for r in tsv(cfg.p("held.tsv"), 5):
        if r[1].isdigit():
            last[(int(r[1]), r[2])] = r[3] == "rejected_bytes" and r[4] in paths
    return {k for k, v in last.items() if v}


# --- a file's prerequisites (its header's imports of the merged libraries), as tools/oma_stage.lean reads them ---------
OMA_LIBS = {"OMAStatements": ("statements", "S_"), "OMAReductions": ("reductions", "R_")}
_ID_PART = r"(?:\u00ab[^\u00bb\n]*\u00bb|[A-Za-z_][A-Za-z0-9_'!?]*)"
_IDENT = re.compile(_ID_PART + r"(?:\." + _ID_PART + r")*")
_WORD = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def header_imports(text):
    """The modules a Lean file's header imports, as Lean reads a header (Elab.parseImports): comments skipped, `module`
    and `prelude` first, then `import` with its modifiers (public, meta; all), one module each; the first other token
    ends it. Read from the bytes only (never compiled, never run)."""
    n, out = len(text), []

    def skip(i):
        while i < n:
            if text[i].isspace():
                i += 1
            elif text.startswith("--", i):
                j = text.find("\n", i)
                i = n if j < 0 else j + 1
            elif text.startswith("/-", i):
                depth, i = 1, i + 2
                while i < n and depth:
                    if text.startswith("/-", i):
                        depth, i = depth + 1, i + 2
                    elif text.startswith("-/", i):
                        depth, i = depth - 1, i + 2
                    else:
                        i += 1
            else:
                break
        return i

    def word(i):
        m = _WORD.match(text, i)
        return (m.group(0), m.end()) if m else ("", i)

    i = skip(0)
    for kw in ("module", "prelude"):
        w, j = word(i)
        if w == kw:
            i = skip(j)
    while True:
        w, j = word(i)
        while w in ("public", "meta"):
            i = skip(j)
            w, j = word(i)
        if w != "import":
            return out
        i = skip(j)
        w, j = word(i)
        if w == "all":
            i = skip(j)
        m = _IDENT.match(text, i)
        if not m:
            return out
        out.append(m.group(0))
        i = skip(m.end())


def oma_imports(text):
    """[(library, key)] of the merged modules the header imports (key None: a name oma_stage.lean cannot stage: not
    OMAStatements.<one component>, or a component no file name maps to, which is S_ / R_ and letters, digits and _)."""
    out = []
    for name in header_imports(text):
        parts = [a or b for a, b in re.findall("\u00ab([^\u00bb\n]*)\u00bb|([^.\u00ab\u00bb]+)", name)]
        if parts and parts[0] in OMA_LIBS:
            key = parts[1] if len(parts) == 2 else None
            if key is not None and not re.fullmatch(re.escape(OMA_LIBS[parts[0]][1]) + r"[A-Za-z0-9_]+", key):
                key = None
            out.append((parts[0], key))
    return out


def module_key(prefix, stem):
    """oma_stage.lean's key for a file's stem: the prefix, then each character not an ASCII letter or digit (Lean's
    Char.isAlphanum) as _."""
    return prefix + re.sub(r"[^A-Za-z0-9]", "_", stem)


def main_modules(cfg, oma):
    """{library: {key}} of module_blobs; None: not read."""
    mods = module_blobs(cfg, oma)
    return None if mods is None else {lib: set(keys) for lib, keys in mods.items()}


def module_blobs(cfg, oma):
    """{library: {key: Git object id}} of the merged modules main (oma) holds, indexed as tools/oma_stage.lean
    does: the .lean files directly under statements/ and reductions/, not hidden (names only, from base/'s trees, else the store's); a key two
    files share is left out (oma_stage.lean: "No unique merged source"); None: not read."""
    genv = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
    for where in (cfg.base, cfg.p("store")):
        try:
            r = subprocess.run(["git", "-C", where, "ls-tree", "-z", oma, "--", "statements/", "reductions/"],
                               capture_output=True, timeout=120, env=genv)
        except subprocess.TimeoutExpired:
            continue
        if r.returncode != 0:
            continue
        seen = {lib: {} for lib in OMA_LIBS}
        for ent in r.stdout.decode("utf-8", "replace").split("\0"):
            meta, _, p = ent.partition("\t")   # (<mode> <type> <id>\t<path>)
            d, _, name = p.partition("/")
            if "/" in name or name.startswith(".") or not name.endswith(".lean"):
                continue
            for lib, (directory, prefix) in OMA_LIBS.items():
                if d == directory:
                    key = module_key(prefix, name[:-5])
                    seen[lib][key] = None if key in seen[lib] else meta.split(" ")[-1]
        return {lib: {k: oid for k, oid in keys.items() if oid} for lib, keys in seen.items()}
    return None


# --- Git (no checkout: trees and blobs read as data) ------------------------------------------------------------------
def git(cfg, *args, timeout=300, data=None):
    # (GIT_NO_LAZY_FETCH: a missing object is never fetched behind our back, one at a time or with its history; only
    # fetch() below asks the remote, for exactly what it names)
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")
    return subprocess.run(["git", "-C", cfg.p("store"), *args], capture_output=True, timeout=timeout, input=data, env=env)


def store_ready(cfg) -> bool:
    s = cfg.p("store")
    if not os.path.isfile(os.path.join(s, "HEAD")):
        r = subprocess.run(["git", "init", "-q", "--bare", s], capture_output=True)
        if r.returncode != 0:
            return False
    for k, v in (("remote.origin.url", cfg.git_url), ("remote.origin.promisor", "true"),
                 ("remote.origin.partialclonefilter", "blob:none"), ("core.hooksPath", "/dev/null"), ("gc.auto", "0")):
        if git(cfg, "config", k, v, timeout=30).returncode != 0:
            return False
    return True


def fetch(cfg, wants, filt=True, depth=True) -> bool:
    """Commits (depth 1, trees only): negotiated from refs/hz1/main, the last main fetched, so GitHub sends the heads'
    trees as deltas against it (each proofs/ tree is megabytes). Blobs by id: no negotiation (nothing to share)."""
    if not wants:
        return True
    args = ["fetch", "-q", "--no-tags", "--no-write-fetch-head"]
    if not depth:
        args = ["-c", "fetch.negotiationAlgorithm=noop"] + args
    if depth:
        args.append("--depth=1")
    if filt:
        args.append("--filter=blob:none")
    try:
        r = git(cfg, *args, "origin", *wants, timeout=600)
    except subprocess.TimeoutExpired:
        log(f"git fetch of {len(wants)} objects timed out")
        return False
    if r.returncode != 0:
        log(f"git fetch of {len(wants)} objects failed (exit {r.returncode})")
        return False
    return True


def in_base(cfg, oid) -> bool:
    return subprocess.run(["git", "-C", cfg.base, "cat-file", "-e", oid], capture_output=True, timeout=60,
                          env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).returncode == 0


def has(cfg, oid) -> bool:
    return git(cfg, "cat-file", "-e", oid, timeout=30).returncode == 0


def added_files(cfg, oma, head, filt="A"):
    """The files under proofs/, reductions/, statements/ that head has and main (oma) has not (filt M: that both have,
    with other bytes): names only."""
    r = git(cfg, "diff-tree", "-r", "--no-renames", f"--diff-filter={filt}", "--name-only", "-z", oma, head, "--",
            "proofs", "reductions", "statements", timeout=120)
    if r.returncode != 0:
        return None
    return [n for n in r.stdout.decode("utf-8", "replace").split("\0") if n]


def tree_blob(cfg, head, path):
    r = git(cfg, "ls-tree", "-z", head, "--", path, timeout=60)
    if r.returncode != 0:
        return None
    for ent in r.stdout.decode("utf-8", "replace").split("\0"):
        m = re.fullmatch(r"(100644|100755) blob ([0-9a-f]{40})\t(.+)", ent)
        if m and m.group(3) == path:
            return m.group(2)
    return None


def shorter(cfg, old, data):
    """True: data is a shorter replacement of main's blob old by tools/prooflen.py, its headers kept (the rule and the
    tool of tools/verdict_one.sh, from main's tools/); False: not; None: not compared."""
    r = subprocess.run(["git", "-C", cfg.base, "cat-file", "blob", old], capture_output=True, timeout=60, env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    main = r.stdout if r.returncode == 0 else blob_bytes(cfg, old)
    if main is None:
        return None
    with tempfile.TemporaryDirectory(dir=cfg.dir) as d:
        a, b = os.path.join(d, "old.lean"), os.path.join(d, "new.lean")
        write_atomic(a, main)
        write_atomic(b, data)
        tool = [sys.executable, "-I", os.path.join(cfg.base, "tools", "prooflen.py")]
        try:
            said = subprocess.run([*tool, a, b], capture_output=True, text=True, timeout=30).stdout.split()[:1]
            if said == ["shorter"]:
                return subprocess.run([*tool, "--check-headers", a, b], capture_output=True, timeout=30).returncode == 0
        except subprocess.TimeoutExpired:
            return None
    return False if said == ["not_shorter"] else None


def blob_bytes(cfg, oid):
    r = git(cfg, "cat-file", "blob", oid, timeout=60)
    return r.stdout if r.returncode == 0 else None


# --- candidates -------------------------------------------------------------------------------------------------------
def read_refs(cfg, list_remote=True):
    """{pr: head} of the open pull requests GitHub has a merge ref for (git ls-remote: no API call). The merger's
    batch pass writes the listing every 5 minutes (batchv/refs.txt); a fresh one is reused, else listed here
    (list_remote False: not listed, None)."""
    now = time.time()
    path = None
    for p in (os.path.join(cfg.root, "batchv", "refs.txt"), cfg.p("refs.txt")):
        try:
            if now - os.path.getmtime(p) <= cfg.refs_age and os.path.getsize(p) > 0:
                path = p
                break
        except OSError:
            continue
    if path is None and not list_remote:
        return None
    if path is None:
        tmp = cfg.p("refs.tmp")
        try:
            with open(tmp, "wb") as out:
                r = subprocess.run(["git", "ls-remote", cfg.git_url, "refs/pull/*/head", "refs/pull/*/merge"],
                                   stdout=out, stderr=subprocess.DEVNULL, timeout=240, env=dict(os.environ, GIT_TERMINAL_PROMPT="0"))
        except subprocess.TimeoutExpired:
            log("git ls-remote timed out")
            return None
        if r.returncode != 0:
            log(f"git ls-remote failed (exit {r.returncode})")
            return None
        os.replace(tmp, cfg.p("refs.txt"))
        path = cfg.p("refs.txt")
    head, merge = {}, set()
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.fullmatch(r"([0-9a-f]{40})\trefs/pull/([1-9][0-9]{0,8})/(head|merge)", line.strip())
            if m:
                if m.group(3) == "head":
                    head[int(m.group(2))] = m.group(1)
                else:
                    merge.add(int(m.group(2)))
    return {pr: h for pr, h in head.items() if pr in merge}


def large_listed(cfg):
    """base/.github/merger-hz1-large.tsv: {(pr, head)} of the large files hz1 may check (the docstring); empty: off."""
    try:
        text = open(os.path.join(cfg.base, ".github", "merger-hz1-large.tsv"), encoding="utf-8", errors="replace").read()
    except OSError:
        return set()
    rows = (line.split("\t") for line in text.splitlines())
    return {(r[0], r[1]) for r in rows if len(r) >= 2 and re.fullmatch(r"[1-9][0-9]{0,9}", r[0]) and HEX40.fullmatch(r[1])}


def hz1_idle(body):
    """hz1 has no other work: queued_all 0, a free slot and room for this key (a large file goes only then)."""
    if not isinstance(body, dict):
        return False
    qa, fs, room = _count(body.get("queued_all")), _count(body.get("free_slots")), room_of(body)
    return qa == 0 and fs is not None and fs >= 1 and bool(room)


def hz1_candidates(cfg, ans, tr, sk, hd=None, only=None, exclude=frozenset(), limit=0):
    refs = read_refs(cfg)
    if refs is None:
        return None
    cfg.open_heads = refs
    hd, now = hd or {}, time.time()
    out = []
    for pr in sorted(refs):   # oldest pull request first
        h = refs[pr]
        if only is not None and (str(pr), h) not in only:
            continue   # (a large-file pass: the listed heads only)
        if (str(pr), h) in exclude:
            continue   # (listed as large: never in an ordinary pass, only alone on an idle hz1)
        if (pr, h) in ans or (pr, h) in sk or tr.get((pr, h), 0) >= cfg.tries:
            continue
        if now - hd.get((pr, h), 0) < cfg.hold:
            continue   # (held back lately: a duplicate, or its prerequisite not on main; looked at again later)
        if os.path.exists(os.path.join(cfg.root, "done", f"pr.{pr}.{h}")):
            continue   # (this head has its verdict already)
        out.append((pr, h, None))
        if len(out) >= (limit or cfg.scan):
            break
    return out


# --- the walk (switch .github/merger-hz1-walk: the docstring) -----------------------------------------------------------
WALK_BATCH, WALK_READS, WALK_FLOOR, WALK_AGAIN = 50, 8, 2000, 6 * 3600
WALK_HOLD = {"needs-human-review", "physics-hold"}
WALK_LATER = {"problem-proposal", "physics-proposal", "writeup"}
WALK_CODES = ("go", "main", "later", "wait")   # (first; then a title whose file is on main; then the rest; not before WALK_AGAIN)
_TITLE = re.compile(r"(?:(proof|reduction|statement|prove|disproof|solve)s?:? +(?:of +)?|(proofs|reductions|statements)/)?"
                    r"([A-Za-z][A-Za-z0-9_.'-]*?)(?:\.lean)?(?: +\(shorter(?: proof)?\))?", re.I)


def title_path(title):
    """The file a title names (a bare target id, "Prove <id>", "proofs/<id>.lean", ...), or None."""
    m = _TITLE.fullmatch(title.strip())
    if not m or not re.search(r"[0-9.-]", m.group(3)):
        return None
    word, stem = (m.group(1) or m.group(2) or "").lower(), m.group(3)
    kind = "statements" if word.startswith("statement") else "reductions" if re.search(r"\.R[0-9]+$", stem) else "proofs"
    return f"{kind}/{stem}.lean"


def on_main(cfg, oma, paths):
    """Those of these paths main (oma) holds: names only, from base/'s trees; nothing when not read."""
    if not paths:
        return set()
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_LITERAL_PATHSPECS="1")
    try:
        r = subprocess.run(["git", "-C", cfg.base, "ls-tree", "-z", "--name-only", oma, "--", *sorted(paths)],
                           capture_output=True, timeout=120, env=env)
    except subprocess.TimeoutExpired:
        return set()
    return set(r.stdout.decode("utf-8", "replace").split("\0")) & set(paths) if r.returncode == 0 else set()


def walk_read(cfg, part):
    """({pr: its GraphQL node, None when GitHub has none}, points left) of these pull requests, or (None, 0): not read."""
    owner, _, name = cfg.repo.partition("/")
    if not re.fullmatch(r"[A-Za-z0-9_.-]+", owner) or not re.fullmatch(r"[A-Za-z0-9_.-]+", name) or os.path.exists(os.path.join(cfg.root, "budget_low")):
        return None, 0
    fields = "state isDraft headRefOid title labels(first: 50) { nodes { name } }"
    query = (f'query {{ rateLimit {{ remaining }} repository(owner: "{owner}", name: "{name}") {{ ' +
             " ".join(f"p{pr}: pullRequest(number: {pr}) {{ {fields} }}" for pr in part) + " } }")
    env = dict(os.environ)
    try:   # (the App's token when there is one, as merger_loop.sh's gh(); never logged)
        env["GH_TOKEN"] = open(os.environ.get("OMA_TOKEN_FILE") or os.devnull).read().strip() or env.get("GH_TOKEN", "")
    except OSError:
        pass
    try:   # (gh exits 1 on a partial answer too: what stdout holds counts)
        r = subprocess.run([os.environ.get("GH_BIN") or "gh", "api", "graphql", "-f", "query=" + query],
                           capture_output=True, timeout=60, env=env)
        data = json.loads(r.stdout)["data"]
        repo, left = data["repository"], data["rateLimit"]["remaining"]
        return {pr: repo[f"p{pr}"] for pr in part if f"p{pr}" in repo}, int(left)
    except (subprocess.TimeoutExpired, OSError, ValueError, KeyError, TypeError):
        return None, 0


def walk_code(node, head, path_on_main):
    """What the walk does with a head (WALK_CODES); None: the answer is about another head, or not usable."""
    if node is None:
        return "wait"
    try:
        labels = {n["name"] for n in node["labels"]["nodes"]}
        state, draft, oid, title = node["state"], node["isDraft"], node["headRefOid"], node["title"]
    except (KeyError, TypeError):
        return None
    if oid != head:
        return None
    if state != "OPEN" or draft or labels & WALK_HOLD:
        return "wait"
    if labels & WALK_LATER or title.lower().startswith("[batch]"):
        return "later"
    return "main" if path_on_main else "go"


def walked(cfg):
    """(pr, head) -> (time read, code, path) of hz1/walk.tsv (t, pr, head, code, "main": the path), the last line of each."""
    return {(int(r[1]), r[2]): (int(r[0]), r[3], r[4] if len(r) > 4 else "") for r in tsv(cfg.p("walk.tsv"), 4)
            if r[0].isdigit() and r[1].isdigit() and r[3] in WALK_CODES}


def walk_candidates(cfg, ans, tr, sk, hd, exclude, oma):
    """hz1_candidates, the scan spent on heads hz1 can help only (the docstring)."""
    heads = hz1_candidates(cfg, ans, tr, sk, None, exclude=exclude, limit=10 ** 9)
    if heads is None:
        return None
    try:
        text = open(os.path.join(cfg.base, "tools", "merger_hold.txt"), encoding="utf-8", errors="replace").read()
    except OSError:
        text = ""
    holds = {re.sub(r"[^0-9]", "", line.split("#")[0]) for line in text.splitlines()}
    heads = [(pr, h) for pr, h, _ in heads if str(pr) not in holds and not os.path.exists(os.path.join(cfg.root, "flaghold", f"{pr}.{h}"))]
    now, seen = time.time(), walked(cfg)
    again = sorted((hd[k], k) for k in heads if k in hd and now - hd[k] >= cfg.hold and seen.get(k, (0, ""))[1] in ("go", "main"))
    out = [k for _, k in again[:cfg.scan // 4]]
    unread, mains, later, reads, can_read, wrote = [], [], [], 0, True, False
    fresh = [k for k in heads if k not in hd]
    for i, k in enumerate(fresh):
        if len(out) >= cfg.scan:
            cfg.more = True
            break
        t, code = seen.get(k, (0, ""))[:2]
        if k not in seen or (code == "wait" and now - t >= WALK_AGAIN):
            if can_read and reads < WALK_READS and not STOP.is_set():
                part = [q for q in fresh[i:] if q not in seen or (seen[q][1] == "wait" and now - seen[q][0] >= WALK_AGAIN)][:WALK_BATCH]
                nodes, left = walk_read(cfg, [pr for pr, _ in part])
                reads += 1
                can_read = nodes is not None and left >= WALK_FLOOR
                paths = {pr: title_path(str((n or {}).get("title", ""))) for pr, n in (nodes or {}).items()}
                there = on_main(cfg, oma, {p for p in paths.values() if p})
                rows = []
                for pr, h in part:
                    c = walk_code(nodes[pr], h, paths[pr] in there) if nodes and pr in nodes else None
                    p = paths[pr] if c == "main" else ""
                    seen[(pr, h)] = (int(now), c or "", p)   # ("": not known in this pass, asked again in the next)
                    if c:
                        rows.append(f"{int(now)}\t{pr}\t{h}\t{c}" + (f"\t{p}" if p else ""))
                if rows:
                    append(cfg.p("walk.tsv"), "\n".join(rows))
                    wrote = True
                code = seen[k][1]
        if code == "go":
            out.append(k)
        elif code == "main" and cfg.short_on and seen[k][2].startswith("proofs/"):
            mains.append(k)
        elif code in ("main", "later"):
            later.append(k)
        elif not code:
            unread.append(k)
    untried = can_read and any(k not in seen for k in unread)   # (more titles to read first, in the next pass)
    if not untried:
        cfg.more = cfg.more or len(mains) > cfg.scan - len(out)
        out += mains[:max(0, cfg.scan - len(out))]
    if cfg.short_on:
        cfg.short = {k: seen[k][2] for k in out if seen.get(k, (0, "", ""))[1] == "main"}
    log(f"walk: {len(heads)} open heads without a verdict, {len(out)} to look at"
        f"{f' ({len(cfg.short)} whose title is on main)' if cfg.short_on else ''}, {len(later)} left for later, "
        f"{len(unread)} not read yet ({reads} reads)")
    if not out and not untried:   # (nothing better: the titles not read when GitHub does not answer, else those left for later)
        out = (unread if unread and not can_read else later)[:cfg.scan]
    cfg.more = cfg.more or wrote or bool(out)   # (never on without a head settled: no read asked round and round)
    return [(pr, h, None) for pr, h in sorted(out)]


# --- the state a merger leaves to the next (switch .github/merger-hz1-state: the docstring) ------------------------------
STATE_KEEP = {"r": 24 * 3600, "h": REJECTED_HOLD, "t": 0, "s": 48 * 3600, "w": 24 * 3600}


def state_rows(cfg, now):
    """The rows to save, the most useful kind first, the newest of each first."""
    results, times = jsonl(cfg.p("results.jsonl")), tries(cfg)
    known = answered(cfg)
    r = [dict(x, k="r") for x in results if x.get("hz1") in ("rejected", "unverified")
         or (x.get("hz1") == "fault" and x.get("receipt") == "repeat_timeout" and now - x.get("t", 0) < REPEAT_TIMEOUT_HOLD)]
    h = [dict(k="h", t=int(x[0]), pr=int(x[1]), head=x[2], path=x[4]) for x in tsv(cfg.p("held.tsv"), 5)
         if x[0].isdigit() and x[1].isdigit() and x[3] == "rejected_bytes"]
    t = [dict(k="t", t=int(now), pr=pr, head=hh, n=min(n, cfg.tries - 1)) for (pr, hh), n in times.items() if (pr, hh) not in known]
    s = [dict(k="s", t=int(x[3]) if len(x) > 3 and x[3].isdigit() else int(now), pr=int(x[0]), head=x[1], why=x[2])
         for x in tsv(cfg.p("skip.tsv"), 3) if x[0].isdigit()]
    w = [dict(k="w", t=at, pr=pr, head=hh, code=c, path=p) for (pr, hh), (at, c, p) in walked(cfg).items()]
    for rows in (r, h, t, s, w):
        yield from sorted(rows, key=lambda x: -x.get("t", 0))


def state_ok(x, now, tries_max):
    """A saved row is well formed and not too old: nothing else is written or loaded, an accept least of all."""
    k = x.get("k")
    if (k not in STATE_KEEP or any(type(x.get(f)) is not int for f in ("t", "pr")) or not 0 < x["pr"] < 10 ** 9 or not x["t"] > 0
            or not HEX40.fullmatch(str(x.get("head"))) or (STATE_KEEP[k] and now - x["t"] >= STATE_KEEP[k])):
        return False
    if k == "r" and (str(x.get("receipt")).startswith("env_") or x.get("receipt") == "unknown_key"):
        return False   # (a good proof whose main could not be placed: often a read of GitHub that failed; or signed with a key
        #                that tools/receipt_keys.json may list by then: the next merger sends it again)
    if k == "s" and x.get("why") in ("bytes not sendable", "not one new file", "path on main", "not shorter"):
        return False   # (the first: .github/merger-hz1-large.tsv can list it meanwhile. The others change with main: once one of
        #                its two files has landed elsewhere, or main's proof is withdrawn, an old request adds one file only,
        #                and must go before a newer one. "path on main" is also what a walk without "short" said of a shorter one)
    if k == "r":
        return (x.get("hz1") in ("rejected", "unverified") or (x.get("hz1") == "fault" and x.get("receipt") == "repeat_timeout")) \
            and bool(PATH_RE.fullmatch(str(x.get("path"))))
    return (k == "h" and bool(PATH_RE.fullmatch(str(x.get("path"))))) or (k == "t" and type(x.get("n")) is int and 0 < x["n"] < tries_max) or \
        (k == "s" and bool(re.fullmatch(r"[A-Za-z0-9 -]{1,60}", str(x.get("why"))))) or \
        (k == "w" and x.get("code") in WALK_CODES and (x.get("path") == "" or bool(PATH_RE.fullmatch(str(x.get("path"))))))


def still_so(cfg, rows):
    """The loaded rows that main, as base/ has it now, does not contradict: a rejection only when the merged modules its
    file imports were recorded and are still the ones it was checked with (as recent_rejections' hold), a walk's "main"
    only when its file is still there. Not read: dropped, asked again."""
    r = subprocess.run(["git", "-C", cfg.base, "rev-parse", "HEAD"], capture_output=True, text=True)
    oma = r.stdout.strip() if r.returncode == 0 else ""
    needs = lambda x: x.get("imports") if x["k"] == "r" and x.get("hz1") == "rejected" else {}
    mods = module_blobs(cfg, oma) if oma and any(needs(x) for x in rows) else None
    now_on = {f"{lib}.{key}": oid for lib, keys in (mods or {}).items() for key, oid in keys.items()}
    named = lambda x: x["k"] == "w" and x["code"] == "main"
    paths, there = sorted({x["path"] for x in rows if named(x) and x["path"]}), set()
    for i in range(0, len(paths) if oma else 0, 2000):   # (a command line's length)
        there |= on_main(cfg, oma, set(paths[i:i + 2000]))
    return [x for x in rows if (x["path"] in there if named(x) else
                                isinstance(needs(x), dict) and all(now_on.get(m) == oid for m, oid in needs(x).items()))]


def state_save(cfg, path) -> int:
    now = time.time()
    counts = {}
    for x in jsonl(cfg.p("results.jsonl")):
        counts[str(x.get("hz1"))] = counts.get(str(x.get("hz1")), 0) + 1
    try:   # (the poller's last lines: ids, paths and counts only, as every line of log(); nothing else shows what hz1 did)
        with open(cfg.p("log.txt"), "rb") as f:
            f.seek(max(0, os.path.getsize(cfg.p("log.txt")) - 8000))
            said = re.findall(r"^[0-9:]{8} merger hz1: .{0,300}", f.read().decode("utf-8", "replace"), re.M)[-12:]
    except OSError:
        said = []
    out = [json.dumps({"k": "c", "t": int(now), "log": said, "answers": counts, "sent": len(tsv(cfg.p("tries.tsv"), 2)),
                       "skipped": len(tsv(cfg.p("skip.tsv"), 3)), "walked": len(walked(cfg))}, sort_keys=True)]
    size, refs = len(out[0]) + 1, read_refs(cfg, list_remote=False)
    for x in state_rows(cfg, now):
        if not state_ok(x, now, cfg.tries) or (refs is not None and refs.get(x["pr"]) != x["head"]):
            continue
        line = json.dumps(x, sort_keys=True)
        size += len(line) + 1
        if size > cfg.state_bytes:
            break
        out.append(line)
    write_atomic(path, ("\n".join(out) + "\n").encode())
    return 0


def state_load(cfg, path) -> int:
    names = {"r": "results.jsonl", "h": "held.tsv", "t": "tries.tsv", "s": "skip.tsv", "w": "walk.tsv"}
    if any(os.path.exists(cfg.p(n)) for n in names.values()):
        return 0   # (this merger has its own)
    if os.path.getsize(path) > 10 ** 7:
        return 2
    now, out = time.time(), {k: [] for k in names}
    saved = [x for x in jsonl(path) if state_ok(x, now, cfg.tries)]
    kept = still_so(cfg, saved)
    for x in reversed(kept):   # (the oldest first again: the last line of a head counts)
        k, pr, h = x["k"], x["pr"], x["head"]
        out[k] += {"r": lambda: [json.dumps({a: b for a, b in x.items() if a != "k"}, sort_keys=True)],
                   "h": lambda: [f"{x['t']}\t{pr}\t{h}\trejected_bytes\t{x['path']}"], "t": lambda: [f"{pr}\t{h}"] * x["n"],
                   "s": lambda: [f"{pr}\t{h}\t{x['why']}\t{x['t']}"], "w": lambda: [f"{x['t']}\t{pr}\t{h}\t{x['code']}\t{x['path']}".rstrip("\t")]}[k]()
    for k, lines in out.items():
        if lines:
            write_atomic(cfg.p(names[k]), ("\n".join(lines) + "\n").encode())
    log("state of the previous merger: " + ", ".join(f"{names[k].split('.')[0]} {len(v)}" for k, v in out.items()) +
        f"; {len(saved) - len(kept)} dropped, main changed or not read")
    return 0


def shadow_candidates(cfg, ans, tr, sk):
    """The heads check-proof gave a verdict to (accepted or rejected; a new file), not yet asked of hz1: its
    rejections first (an hz1 accept there is what the shadow is for), then in the order they were decided."""
    last = {}
    for r in tsv(cfg.p("checkproof.tsv"), 6):
        t, pr, h, v, path, fmode = r[:6]
        if not (t.isdigit() and pr.isdigit() and HEX40.fullmatch(h) and v in ("accepted", "rejected") and fmode == "new"
                and PATH_RE.fullmatch(path)):
            continue
        last[(int(pr), h)] = (int(t), v, path)
    out = []
    for (pr, h), (t, v, path) in sorted(last.items(), key=lambda kv: (kv[1][1] != "rejected", kv[1][0], kv[0][0])):
        if (pr, h) in ans or (pr, h) in sk or tr.get((pr, h), 0) >= cfg.tries:
            continue
        out.append((pr, h, path))
        if len(out) >= cfg.scan:
            break
    return out


# --- hz1 ---------------------------------------------------------------------------------------------------------------
def time_left(cfg):
    return float("inf") if not cfg.deadline else cfg.deadline - time.time()


def cancel(bid):
    for _ in range(3):
        c = LF.call("DELETE", f"/v1/batches/{urllib.parse.quote(bid, safe='')}", timeout=10)
        if c.get("status") in (200, 202, 204, 404):
            return True
    return False


def cancel_inflight(cfg):
    """Every batch hz1/inflight names (one id a line; an earlier version's single id, no newline, is one line)."""
    try:
        bids = open(cfg.p("inflight")).read().split()
    except FileNotFoundError:
        return
    for bid in dict.fromkeys(bids):
        if re.fullmatch(r"[A-Za-z0-9_.:-]{1,80}", bid):
            ok = cancel(bid)
            log(f"batch {bid} left in flight by an earlier pass: cancel {'done' if ok else 'failed'}")
    os.unlink(cfg.p("inflight"))


def next_claim(cfg):
    n = 0
    try:
        n = int(open(cfg.p("claim.n")).read().strip() or 0)
    except (FileNotFoundError, ValueError):
        pass
    n += 1
    write_atomic(cfg.p("claim.n"), str(n).encode())
    run = cfg.run_id if re.fullmatch(r"[0-9]{1,20}", cfg.run_id) else "0"
    # (random too: a re-run attempt of the same job starts its count again, and hz1 answers a client_batch_id it knows
    # with the batch it made for it then)
    return f"mhz{run}x{n:04d}{secrets.token_hex(3)}"


def capacity(cfg):
    """GET /v1/capacity's answer (lts-api: room, queued_all, free_slots, ...; "key": {open, max_open, room} for a key
    with caps of its own), or None when it did not answer."""
    ans = LF.call("GET", "/v1/capacity", timeout=30)
    body = ans.get("body") if ans.get("status") == 200 else None
    return body if isinstance(body, dict) else None


def _count(v):
    return v if isinstance(v, (int, float)) and not isinstance(v, bool) else None


def room_of(body):
    """The room hz1 leaves this key: the capacity's room, bounded by the key's own room when the answer names it; None
    when there is no answer (or nothing usable in it)."""
    if not isinstance(body, dict) or _count(body.get("room")) is None:
        return None
    room = max(int(body["room"]), 0)
    k = body.get("key")
    if isinstance(k, dict) and _count(k.get("room")) is not None:
        room = min(room, max(int(k["room"]), 0))
    return room


def capacity_room(cfg):
    """The room hz1 leaves this key now (room_of GET /v1/capacity); None when it did not answer."""
    return room_of(capacity(cfg))


def idle_room(body):
    """The room a top-up may take (the hz1 operator's rule, 20 Dec): the capacity's room (room_of) only while hz1 would
    otherwise idle, queued_all < 2 or free_slots > 0; 0 when queued_all >= 2 and free_slots == 0 (the site lanes keep
    first claim), when neither is named, or when there is no answer."""
    room = room_of(body)
    if not room:
        return 0
    qa, fs = _count(body.get("queued_all")), _count(body.get("free_slots"))
    return room if (qa is not None and qa < 2) or (fs is not None and fs > 0) else 0


def ancestor(run, a, b):
    """True: a is b or an ancestor of b (a path found is a real one, shallow or not); None: not shown there."""
    try:
        r = run("merge-base", "--is-ancestor", a, b)
    except subprocess.TimeoutExpired:
        return None
    return True if r.returncode == 0 else None


def env_git(cfg, *args, timeout=60):
    """git in hz1/env: main's commits only (filter tree:0), a bare repo of its own, never the store of trees (a commit
    there without its tree would stand for one) nor base/ (the merger's shallow checkout)."""
    env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
    return subprocess.run(["git", "-C", cfg.p("env"), *args], capture_output=True, timeout=timeout, env=env)


def env_fetch(cfg, *wants) -> bool:
    """main's commits, MERGER_HZ1_ENV_DEPTH (1000) deep from each want, as tools/git_merge.sh landed_in_main reads main:
    commits only (filter tree:0), bounded (150 s). (Not --shallow-since: main's commits do not come in date order, and a
    cut by date stops short of oma.) hz1/env is kept for the run: later fetches send only what is new."""
    d = cfg.p("env")
    try:
        if not os.path.isfile(os.path.join(d, "HEAD")) and \
                subprocess.run(["git", "init", "-q", "--bare", d], capture_output=True, timeout=30).returncode != 0:
            return False
        for k, v in (("remote.origin.url", cfg.git_url), ("core.hooksPath", "/dev/null"), ("gc.auto", "0")):
            if env_git(cfg, "config", k, v, timeout=30).returncode != 0:
                return False
        return env_git(cfg, "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--filter=tree:0",
                       f"--depth={cfg.env_depth}", "origin", *wants, timeout=150).returncode == 0
    except subprocess.TimeoutExpired:
        pk = os.path.join(d, "objects", "pack")   # (a fetch killed leaves its partial pack)
        for n in os.listdir(pk) if os.path.isdir(pk) else []:
            if n.startswith("tmp_pack_"):
                try:
                    os.unlink(os.path.join(pk, n))
                except OSError:
                    pass
        return False


def env_after_base(cfg, oma, env, run=None):
    """"" when env (the receipt's main) is oma itself or a descendant of it, "env_before_base" when it is an ancestor of
    oma, None when not shown: only a path found in Git decides, never an assumption (hz1 review, 20 Dec, P2-1). Read in
    base/ (oma is its HEAD), or with run (hz1/env). base/'s "no" is not an answer: the merger refreshes it at depth 1,
    so it seldom holds hz1's newer main (hz1 checks at its newest main at or after the oma sent)."""
    if env == oma:
        return ""
    if run is None:
        genv = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1")
        run = lambda *a: subprocess.run(["git", "-C", cfg.base, *a], capture_output=True, timeout=60, env=genv)
    if ancestor(run, oma, env):
        return ""
    if ancestor(run, env, oma):
        return "env_before_base"
    return None


def envs_after_base(cfg, oma, envs):
    """{env: "" | "env_before_base" | "env_unknown"} for the mains base/ could not place: once per batch, after its
    events (a fetch can take minutes; the events are not left unread meanwhile), main's last commits are fetched into
    hz1/env (main's tip by name; then, in one fetch, the envs and oma the tip's history does not hold) and the path
    looked for there. A fetch that fails, or no path: env_unknown."""
    out = {e: "env_unknown" for e in envs}
    if not envs or not cfg.git_url:
        return out
    if STOP.is_set() or time_left(cfg) < 60:
        log(f"no time to fetch main: {len(envs)} receipts' env_commit not placed (env_unknown)")
        return out
    if not env_fetch(cfg, "+refs/heads/main:refs/heads/main"):
        log(f"git fetch of main failed: {len(envs)} receipts' env_commit not placed (env_unknown)")
        return out
    has_c = lambda o: env_git(cfg, "cat-file", "-e", o + "^{commit}").returncode == 0
    missing = [o for o in sorted(set(envs) | {oma}) if not has_c(o)]
    if missing and not env_fetch(cfg, *missing):
        log(f"git fetch of {len(missing)} main commits failed: the receipts' env_commit not placed there")
    run = lambda *a: env_git(cfg, *a)
    for e in envs:
        w = env_after_base(cfg, oma, e, run)
        if w is None:
            log(f"env_commit {e[:12]} not placed against oma {oma[:12]}: {env_gap(cfg, oma, e, has_c)}")
        out[e] = "env_unknown" if w is None else w
    return out


def env_gap(cfg, oma, env, has_c):
    """Why hz1/env shows no path between oma and env (ids only in the log): one of them not fetched within
    MERGER_HZ1_ENV_DEPTH (too shallow, or not on main); both there but a history cut by that window (too shallow); or
    both there with their whole history, and env neither after oma nor before it (a real non-descendant)."""
    miss = [n for n, o in (("oma", oma), ("env", env)) if not has_c(o)]
    if miss:
        return f"{' and '.join(miss)} not in the fetched window (depth {cfg.env_depth}, or not on main)"
    try:
        with open(os.path.join(cfg.p("env"), "shallow"), encoding="utf-8") as f:
            cut = {l.strip() for l in f if HEX40.fullmatch(l.strip())}
    except OSError:
        cut = set()
    if cut:
        try:
            r = env_git(cfg, "rev-list", oma, env, timeout=60)
            if r.returncode != 0 or cut & set(r.stdout.decode("ascii", "replace").split()):
                return f"both present, history cut by the fetched window (too shallow: depth {cfg.env_depth})"
        except subprocess.TimeoutExpired:
            return "both present, history not read in time"
    return "both present, not descendant"


def receipt_ok(cfg, res, pr, path, sha, blob, now, claim, oma):
    """(ok, why, record): the accept's signed receipt, verified here against the pinned key and THIS head's bytes."""
    # seq -1: hz1's record seq is its own counter and can equal a PR number, which would skip the claim binding
    # (client_batch_id); -1 never matches, so the binding to this claim's batch always applies (hz1 review, P2-2).
    ok, why, rec = AL.verify_receipt(res.get("receipt"), cfg.keys, -1, path, sha, blob, now, "accepted", claim=claim)
    if not ok:
        return False, why, rec
    if not (isinstance(rec.get("env_commit"), str) and HEX40.fullmatch(rec["env_commit"])):
        return False, "no_env_commit", rec
    if rec.get("git_blob") != blob or rec.get("sha256") != sha:   # (verify_receipt checks both; said again: the rule)
        return False, "blob_mismatch", rec
    checks = rec.get("checks") if isinstance(rec.get("checks"), list) else []
    need = ["compile"] if path.startswith("statements/") else ["compile", "guard", "axioms"]
    if rec.get("parity") != "reviewed" or any(c not in checks for c in need) or rec.get("failed_check") is not None:
        return False, "checks_incomplete", rec
    why = env_after_base(cfg, oma, rec["env_commit"])
    if why is None:
        return False, "env_pending", rec   # (all else verified: placed after the batch's events, envs_after_base)
    if why:
        return False, why, rec
    return True, "", rec


class Flight:
    """A pass's batches on hz1: each one's ids and how far its events were read; every file's first result (results,
    by the file's id: one pass never sends a pull request twice). live: those still followed."""

    def __init__(self):
        self.batches, self.live, self.results = [], [], {}

    def add(self, bid, ids):
        now = time.time()
        b = {"bid": bid, "ids": set(ids), "after": 0, "start": now, "last_lease": now, "last_ok": now}
        self.batches.append(b)
        self.live.append(b)
        return b

    def left(self, b):
        return sum(1 for i in b["ids"] if i not in self.results)

    def unanswered(self):
        """The files sent in this pass without a result (a batch no longer followed counts until the pass ends)."""
        return sum(self.left(b) for b in self.batches)


def follow(cfg, fl, on_result, between=None):
    """Each live batch's events until every file of it has a result, it ends, its wait or the deadline runs out, or hz1
    stays silent for MERGER_HZ1_LOST_SECONDS; on_result(id, result) for each file's first result, as it comes;
    between() before each round of reads (it may add a batch: a top-up). One batch: one long poll (20 s) a round, as
    before; more: the wait shared between them."""
    while fl.live and not STOP.is_set():
        if between:
            between()
        for b in list(fl.live):
            if STOP.is_set():
                break
            bid, now = b["bid"], time.time()
            if not fl.left(b):
                fl.live.remove(b)
                continue
            if now - b["start"] > cfg.wait_max or time_left(cfg) <= 0:
                log(f"batch {bid}: {fl.left(b)} files without a result in time")
                fl.live.remove(b)
                continue
            if now - b["last_ok"] > cfg.lost:
                log(f"batch {bid}: the checking server unanswered for {int(now - b['last_ok'])} s")
                fl.live.remove(b)
                continue
            if now - b["last_lease"] >= cfg.lease / 3:
                LF.call("POST", f"/v1/batches/{urllib.parse.quote(bid, safe='')}/renew", {}, timeout=10)
                b["last_lease"] = now
            wait = max(2, 20 // len(fl.live))
            ev = LF.call("GET", f"/v1/batches/{urllib.parse.quote(bid, safe='')}/events?after={b['after']}&wait={wait}",
                         timeout=wait + 15)
            body = ev.get("body") if isinstance(ev.get("body"), dict) else {}
            if ev.get("status") != 200:
                if ev.get("status") == 404:
                    log(f"batch {bid}: gone (HTTP 404)")
                    fl.live.remove(b)
                    continue
                STOP.wait(5)
                continue
            b["last_ok"] = time.time()
            for e in body.get("events") or []:
                r = LF._result(e) if isinstance(e, dict) else None
                sid = r.get("id") if r else None
                if isinstance(sid, str) and sid in b["ids"] and sid not in fl.results:
                    fl.results[sid] = r
                    on_result(sid, r)
            na = body.get("next_after")
            if isinstance(na, int) and not isinstance(na, bool):
                b["after"] = max(b["after"], na)
            if not fl.left(b) or body.get("batch_done"):
                fl.live.remove(b)
    return fl.results


def batch_row(cfg, pr, head, path, rec, t):
    """tools/batch_verdicts.sh's files and row for a remote accept: batch/<id>/pr.txt, verdict.json, order.json."""
    vid = "b%d-%s-r%d" % (pr, head[:12], t)
    when = datetime.datetime.fromtimestamp(t, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    pid = PATH_RE.fullmatch(path).group(2)
    verdict_data = {"verdict": "accepted", "reason": "", "problem": pid, "kind": None, "polarity": None}
    audit = {"checker": "remote", "env_commit": rec["env_commit"]}
    w = os.path.join(cfg.root, "batch", vid)
    write_atomic(os.path.join(w, "pr.txt"), f"{pr}\n".encode())
    write_atomic(os.path.join(w, "verdict.json"), json.dumps(dict(verdict_data, **audit)).encode())
    write_atomic(os.path.join(w, "order.json"),
                 json.dumps(dict(verdict_data, **audit, batch=dict(id=vid, pr=pr, head=head, checked_at=when))).encode())
    url = f"https://github.com/{cfg.repo}/actions/runs/{cfg.run_id}#pr-{pr}-{head[:12]}"
    return "\t".join([vid, head, "3", url, when, "success", f"batch #{pr}", "batch"])


def do_pass(cfg) -> int:
    if cfg.mode not in ("shadow", "hz1"):
        return 0
    os.makedirs(cfg.dir, exist_ok=True)
    if not (os.environ.get("LEANFAST_SECRET") or "").strip():
        try:
            if not open(os.environ.get("LEANFAST_SECRET_FILE", "")).read().strip():
                raise OSError
        except OSError:
            log("no key: nothing sent")
            return 0
    if not cfg.keys:
        log("no pinned receipt key: nothing sent")
        return 2
    cancel_inflight(cfg)
    prune_held(cfg)
    r = subprocess.run(["git", "-C", cfg.base, "rev-parse", "HEAD"], capture_output=True, text=True)
    oma = r.stdout.strip()
    if r.returncode != 0 or not HEX40.fullmatch(oma):
        log("base/ has no main commit")
        return 2
    emit = cfg.mode == "hz1"
    if emit and os.path.exists(os.path.join(cfg.base, ".github", "land-audit-stop")):
        log("the land audit stop is on main: hz1's accepts are recorded only, check-proof decides")
        emit = False
    if emit and not (re.fullmatch(r"[1-9][0-9]{0,19}", cfg.run_id) and cfg.repo):
        log("no GITHUB_RUN_ID or REPO for the row: hz1's accepts are recorded only")
        emit = False
    ans, tr, sk = answered(cfg), tries(cfg), skipped(cfg)
    mods, rejected, hd = None, set(), {}   # (mods: module_blobs, read when first needed; False: could not be read)
    if cfg.mode == "hz1":
        recent = recent_rejections(cfg)
        if any(imports for _, _, imports in recent):
            mods = module_blobs(cfg, oma) or False
        now_on = {f"{lib}.{key}": oid for lib, keys in (mods or {}).items() for key, oid in keys.items()}
        rejected = {(p, b) for p, b, imports in recent if all(now_on.get(m) == oid for m, oid in imports.items())}
        hd = held(cfg)
        # (a path with other rejected bytes whose imports changed: its heads are looked at again; held.tsv names no bytes)
        paths = {p for p, _ in rejected} - {p for p, b, _ in recent if (p, b) not in rejected}
        hd.update(dict.fromkeys(rejected_heads(cfg, paths), int(time.time())))
    large, listed = False, (large_listed(cfg) if cfg.mode == "hz1" else set())
    marker = cfg.p("large-last")
    if cfg.large_only:
        if not listed:
            return 3
        if not hz1_idle(capacity(cfg)):
            log("large files: hz1 has other work, nothing sent")
            return 4
        cands = hz1_candidates(cfg, ans, tr, sk, hd, only=listed)
        if cands is None:
            return 2
        if not cands:
            return 3
        large = True
    elif listed and not cfg.no_large:
        if os.path.exists(marker):
            os.unlink(marker)   # (the pass after a large one is an ordinary one: the large files never starve the others)
            log("large files listed: the ordinary pass's turn")
        elif hz1_idle(capacity(cfg)):
            cands = hz1_candidates(cfg, ans, tr, sk, hd, only=listed)
            large = bool(cands)
        else:
            log("large files listed: hz1 has other work, the ordinary pass")
    if not large:
        cands = (shadow_candidates(cfg, ans, tr, sk) if cfg.mode == "shadow"
                 else walk_candidates(cfg, ans, tr, sk, hd, listed, oma) if cfg.walk
                 else hz1_candidates(cfg, ans, tr, sk, hd, exclude=listed))
    if cands is None:
        return 2
    if not cands:
        return 0 if cfg.more else 3
    if not store_ready(cfg):
        log("the object store could not be set up")
        return 2
    heads = sorted({h for _, h, _ in cands} | {oma})
    if not fetch(cfg, [h for h in heads if not has(cfg, h)]):
        return 2
    git(cfg, "update-ref", "refs/hz1/main", oma, timeout=30)
    # hz1 mode: a slot is not spent on a head that cannot land or that another head already stands for (the docstring);
    # each is left to check-proof. Shadow mode samples check-proof's heads as they are.
    dedupe = cfg.mode == "hz1"
    acc_path, acc_sha = accepted_open(cfg) if dedupe else ({}, {})
    slow_sha = repeat_timeouts(cfg) if dedupe else set()
    n_held, first_missing = {}, []
    # (the walk: a pass that sent nothing goes straight on only when it settled a head, never round and round)
    noted = lambda: sum(os.path.getsize(cfg.p(n)) for n in ("skip.tsv", "held.tsv") if os.path.exists(cfg.p(n)))
    before = noted()

    def held_log():
        if n_held:
            log("held back, left to check-proof: " + ", ".join(f"{k} {v}" for k, v in sorted(n_held.items())) +
                (f" (first missing import: {first_missing[0]})" if first_missing else ""))

    def hold(pr, h, why, path):
        n_held[why] = n_held.get(why, 0) + 1
        append(cfg.p("held.tsv"), f"{int(time.time())}\t{pr}\t{h}\t{why}\t{path}")

    # (top-up on: twice the batch's heads vetted, the first batch sent at once, the rest kept for its top-ups)
    extra = cfg.batch if cfg.topup and not large else 0
    picked, seen_pr, seen_path, seen_blob = [], set(), set(), set()
    shorts = {}   # ({pr: main's blob its file would replace})
    for pr, h, path in cands:
        if pr in seen_pr or not has(cfg, h):
            continue
        if path is None:
            added = added_files(cfg, oma, h)
            if added is None:
                continue
            path = None if added else cfg.short.get((pr, h))   # (its title's proof is on main: a shorter one, perhaps)
            old = tree_blob(cfg, oma, path) if path else None
            if old and old != tree_blob(cfg, h, path):
                shorts[pr] = old
            elif len(added) != 1 or not PATH_RE.fullmatch(added[0]):
                why = "not one new file"
                if not added and added_files(cfg, oma, h, "M"):
                    why = "path on main"   # (already proved there: nothing for hz1 to add)
                append(cfg.p("skip.tsv"), f"{pr}\t{h}\t{why}")
                continue
            else:
                path = added[0]
        oid = tree_blob(cfg, h, path)
        if oid is None:
            append(cfg.p("skip.tsv"), f"{pr}\t{h}\tno such file at the head")
            continue
        seen_pr.add(pr)
        if (path, oid) in rejected:   # (first: such a head stands for no other pull request of its path)
            hold(pr, h, "rejected_bytes", path)
            continue
        if dedupe:
            if path in seen_path or oid in seen_blob or acc_path.get(path, set()) - {pr}:
                hold(pr, h, "duplicate", path)   # (an older pull request's head, or an open accept, stands for it)
                continue
            seen_path.add(path)
            seen_blob.add(oid)
        picked.append([pr, h, path, oid])
        if not dedupe and len(picked) >= cfg.batch + extra:
            break
    if not picked:
        held_log()
        if large and not cfg.large_only:   # (every listed head held or skipped: the ordinary pass instead)
            cfg.no_large = True
            return do_pass(cfg)
        return 0 if cfg.more and noted() > before else 3
    # Room first, as the site lanes (tools/site_batch_remote.sh r_cap): GET /v1/capacity's room (the shared queue cap,
    # LTS_MAX_QUEUED_ALL) and the key's own room bound the batch; no room: nothing sent, the caller asks again later
    # (exit 4). No answer: the POST's own 429 bounds it.
    limit = 1 if large else cfg.batch
    room = capacity_room(cfg)
    if room is not None:
        if room < 1:
            log("no room on hz1 now: nothing sent, asked again later")
            return 4
        limit = min(limit, room)
    if not dedupe:
        picked = picked[:limit + extra]
    # (hz1 mode: every head left is read, at most MERGER_HZ1_SCAN small blobs in one fetch, so that one held back for
    # its prerequisite leaves its place to the next)
    if not fetch(cfg, sorted({o for o in [p[3] for p in picked] + [shorts[p[0]] for p in picked if p[0] in shorts and not in_base(cfg, shorts[p[0]])] if not has(cfg, o)}), filt=False, depth=False):
        return 2
    files, spare, rows = [], [], {}   # (files: the first batch; spare: vetted alike, kept for its top-ups)
    base_ms = int(time.time() * 1000)
    for pr, h, path, oid in picked:
        if len(files) + len(spare) >= limit + extra:
            break
        data = blob_bytes(cfg, oid)
        if data is None:
            continue
        if AL.git_blob(data) != oid or len(data) > (cfg.large_bytes if large else cfg.max_bytes):
            append(cfg.p("skip.tsv"), f"{pr}\t{h}\tbytes not sendable")
            continue
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            append(cfg.p("skip.tsv"), f"{pr}\t{h}\tnot UTF-8")
            continue
        if pr in shorts:
            less = shorter(cfg, shorts[pr], data)
            if less is None:
                hold(pr, h, "not_compared", path)
                continue
            if not less:
                append(cfg.p("skip.tsv"), f"{pr}\t{h}\tnot shorter")
                continue
        imports = None   # (hz1 mode: {"library.key": main's blob}; None: not known, a rejection holds nothing)
        if dedupe:
            digest = hashlib.sha256(data).hexdigest()
            if acc_sha.get(digest, set()) - {pr}:
                hold(pr, h, "duplicate", path)
                continue
            if digest in slow_sha:
                hold(pr, h, "repeat_timeout", path)   # (hz1 timed these bytes out again and again: not sent for 6 h)
                continue
            need = oma_imports(text)
            if any(key is None for _, key in need):
                # (never stageable, whatever main holds: recorded once, not held every MERGER_HZ1_HOLD_SECONDS)
                append(cfg.p("skip.tsv"), f"{pr}\t{h}\timport not stageable")
                continue
            if need:
                if mods is None:
                    mods = module_blobs(cfg, oma)
                    if mods is None:
                        log("main's statements/ and reductions/ not read: prerequisites not looked at this pass")
                        mods = False
                lack = [f"{lib}.{key}" for lib, key in need if mods is not False and key not in mods[lib]]
                if lack:
                    if not first_missing:
                        first_missing.append(lack[0][:120])   # (a module name only: S_/R_ and [A-Za-z0-9_])
                    hold(pr, h, "prerequisite", path)   # (hz1 would only fail to build it: check-proof decides)
                    continue
            if not need or mods:
                imports = {f"{lib}.{key}": mods[lib][key] for lib, key in need}
        sid = f"s{pr}"
        row = {"pr": pr, "head": h, "path": path, "blob": oid, "sha": hashlib.sha256(data).hexdigest(), "imports": imports}
        (files if len(files) < limit else spare).append(({"id": sid, "path": path, "content": text}, row))
    held_log()
    if not files:
        if large and not cfg.large_only:
            cfg.no_large = True
            return do_pass(cfg)
        return 0 if cfg.more and noted() > before else 3
    if large and not hz1_idle(capacity(cfg)):
        # (hz1 took other work while the head was read: nothing sent; the ordinary pass's turn next)
        log("hz1 no longer idle: the large file not sent")
        if cfg.large_only:
            return 4
        cfg.no_large = True
        return do_pass(cfg)
    claim = next_claim(cfg)
    fl, bids = Flight(), []
    # (order: hz1 hands out jobs by order, then batch time, with no priority by key (Julian, 20 Dec). The site lanes
    # send their files' receipt order, older than now, so a merger file sent as "now" waited behind every site file
    # while the site kept hz1's queue full: 0 answered in 27 min. The merger's files go first (order 0, 1, ...; a
    # top-up's go on from the pass's last): one pass's batches, at most 20 open, bound what they take.
    # MERGER_HZ1_ORDER=now: as if received now.)
    first = os.environ.get("MERGER_HZ1_ORDER", "first") != "now" and not large   # (a large file: last, as if now)

    def submit(batch, part):
        """One POST /v1/batches of these (file, row) pairs, client_batch_id <claim>-p<part>: (its batch id, 200), or
        (None, the HTTP status) when hz1 took none. Taken: named in hz1/inflight, its tries counted, followed."""
        n0, ms = len(rows), (base_ms if part == 1 else int(time.time() * 1000))
        payload = {"files": [dict(f, order=(n0 + k) if first else ms * 1000 + n0 + k) for k, (f, _) in enumerate(batch)],
                   "oma_commit": oma, "client_batch_id": f"{claim}-p{part}",
                   "try_timeout_s": cfg.large_try_timeout if large else cfg.try_timeout,
                   "lease_s": cfg.lease}
        ans_post = {"status": 0}
        for t in range(3):   # (the same client_batch_id: a POST retried never queues twice)
            ans_post = LF.call("POST", "/v1/batches", payload, timeout=120)
            if ans_post.get("status") in (200, 202) and isinstance((ans_post.get("body") or {}).get("batch_id"), str):
                break
            st = ans_post.get("status", 0)
            if (st != 0 and st < 500) or STOP.is_set() or t == 2:   # (429: the queue or the key full: no wait here)
                break
            STOP.wait(min(60, ans_post.get("retry_after") or 5 * (t + 1)))
        payload = None
        bid = (ans_post.get("body") or {}).get("batch_id") if ans_post.get("status") in (200, 202) else None
        if not isinstance(bid, str) or not re.fullmatch(r"[A-Za-z0-9_.:-]{1,80}", bid):
            return None, ans_post.get("status")
        bids.append(bid)
        write_atomic(cfg.p("inflight"), "".join(b + "\n" for b in bids).encode())   # (every batch of the pass in flight)
        fl.add(bid, [f["id"] for f, _ in batch])   # (from here on cancelled with the others if the pass ends early)
        for f, r in batch:   # (a try counts when hz1 takes the batch: a pass killed mid-batch still counts its files)
            rows[f["id"]] = dict(r, bid=bid)
            append(cfg.p("tries.tsv"), f"{r['pr']}\t{r['head']}")
        return bid, 200

    bid, st = submit(files, 1)
    if bid is None:
        if st == 429:
            log(f"hz1's queue or the key is full (HTTP 429): {len(files)} files sent later, check-proof meanwhile")
            return 4
        log(f"the checking server took no batch (HTTP {st}): {len(files)} files left to check-proof for now")
        return 2
    log(f"batch {bid} ({claim}): {len(files)} files on main {oma[:12]}" + (" (a large file, hz1 idle)" if large else ""))
    if large and not cfg.large_only:
        write_atomic(marker, b"1\n")
    files = None
    head_b = fl.batches[0]
    top = {"last": time.time(), "part": 1, "files": 0, "off": not cfg.topup or not spare}

    def topup():
        """While the first batch is followed: its idle slots filled from the spare heads (the docstring: the hz1
        operator's rule, the key's 20 open), at most every MERGER_HZ1_TOPUP_SECONDS. Counts only in the log."""
        if top["off"] or STOP.is_set() or head_b not in fl.live or not fl.left(head_b):
            return
        if time.time() - top["last"] < cfg.topup_every:
            return
        top["last"] = time.time()
        if time_left(cfg) < 300:
            return   # (the deadline near: nothing more is started)
        n_open = fl.unanswered()
        if n_open >= cfg.batch:
            return
        # (a head decided meanwhile, or no longer the open pull request's (a fresh listing only: no ls-remote here), is
        # dropped; one still waiting comes again next pass)
        refs = read_refs(cfg, list_remote=False) if cfg.mode == "hz1" else None
        spare[:] = [(f, r) for f, r in spare
                    if not os.path.exists(os.path.join(cfg.root, "done", f"pr.{r['pr']}.{r['head']}"))
                    and (refs is None or refs.get(r["pr"]) == r["head"])]
        if not spare:
            top["off"] = True
            return
        body = capacity(cfg)
        n = min(TOPUP_MAX, cfg.batch - n_open, idle_room(body), len(spare))
        if n < 1:
            return
        qa, fs = (_count(body.get("queued_all")), _count(body.get("free_slots"))) if body else (None, None)
        bid2, st2 = submit(spare[:n], top["part"] + 1)
        if bid2 is None:
            if st2 != 429:   # (hz1 refusing or unreachable: no more top-ups this pass; a 429 made no batch: asked again)
                top["off"] = True
            log(f"top-up: the checking server took no batch (HTTP {st2}): {n} files left for the next pass")
            return
        top["part"] += 1
        top["files"] += n
        del spare[:n]
        log(f"top-up: batch {bid2} ({claim}-p{top['part']}): {n} files (open before {n_open}, queued_all {qa}, "
            f"free_slots {fs}; {len(spare)} spare)")

    counts, handled, n_rows, pending = {}, set(), [0], []

    def on_result(sid, res):
        """Each verdict as it arrives (a batch can take a long wave): an accept's row goes out at once (one whose main
        base/ cannot place: after the batch's events, settle_pending)."""
        r = rows[sid]
        if AL.sync_fault(res):
            return   # (hz1 could not sync main: no check ran; counted below as no answer)
        handled.add(sid)
        now = time.time()
        v = res.get("verdict")
        rec, why = None, "none"
        if v == "accepted":
            ok, why, rec = receipt_ok(cfg, res, r["pr"], r["path"], r["sha"], r["blob"], now, claim, oma)
            if why == "env_pending":
                pending.append((sid, res, rec, now))
                return
            klass = "accepted" if ok else "unverified"
            why = "ok" if ok else why
        elif v == "rejected":
            klass = "rejected"
        else:
            klass = "fault"
            if isinstance(res.get("reason"), str) and _REPEAT_TIMEOUT.match(res["reason"]):
                why = "repeat_timeout"   # (a code only, never hz1's text: these bytes are held for 6 h, repeat_timeouts)
        record(sid, res, klass, why, rec, now)

    last_settle = [time.time()]

    def settle_pending(final=True):
        """The accepts whose env_commit base/ could not place: one fetch of main for them all, then each recorded (while
        the batches run: at most every 2 minutes, so their other answers are read meanwhile; then once after their
        events)."""
        if not pending or (not final and time.time() - last_settle[0] < 120):
            return
        held = pending[:]
        del pending[:]
        place = envs_after_base(cfg, oma, sorted({rec["env_commit"] for _, _, rec, _ in held}))
        last_settle[0] = time.time()
        for sid, res, rec, now in held:
            why = place.get(rec["env_commit"], "env_unknown")
            record(sid, res, "unverified" if why else "accepted", why or "ok", rec, now)

    def record(sid, res, klass, why, rec, now):
        r = rows[sid]
        counts[klass] = counts.get(klass, 0) + 1
        if klass == "unverified":
            # (never an accept, never a row: check-proof decides. Recorded with its code (never hz1's text), so this head is
            # not sent again: hz1 would answer the same bytes the same way, and a slot is not spent on it)
            log(f"#{r['pr']} {r['path']}: accept with a receipt refused here ({why}): no row, check-proof decides")
        env = None
        if klass == "accepted" or why.startswith("env_"):   # (a signature that verified: its env_commit, hex only)
            env = rec.get("env_commit") if isinstance(rec, dict) and HEX40.fullmatch(str(rec.get("env_commit"))) else None
        t = int(now)
        append(cfg.p("results.jsonl"), json.dumps({
            "t": t, "pr": r["pr"], "head": r["head"], "path": r["path"], "hz1": klass, "receipt": why, "sha256": r["sha"],
            "oma_commit": oma, "env_commit": env, "batch_id": r["bid"], "mode": "large" if cfg.large_only else cfg.mode,
            **({"blob": r["blob"], "imports": r["imports"]} if klass == "rejected" else {})}, sort_keys=True))
        if klass == "accepted":
            write_atomic(cfg.p("receipts", f"{r['pr']}.{r['head']}.json"), json.dumps(res.get("receipt")).encode())
            if emit and not os.path.exists(os.path.join(cfg.root, "done", f"pr.{r['pr']}.{r['head']}")):
                print(batch_row(cfg, r["pr"], r["head"], r["path"], rec, t), flush=True)
                n_rows[0] += 1

    sent_at, watch, let_go, stuck = time.time(), {"last": 0.0}, set(), set()

    def large_watch():
        """A large file gives way: once its grace is over, at most every MERGER_HZ1_TOPUP_SECONDS, another file waiting on
        hz1 (queued_all 1 or more) cancels it (counted as no answer: MERGER_HZ1_TRIES bounds how often it comes back)."""
        now = time.time()
        if not large or now - sent_at < cfg.large_grace or now - watch["last"] < cfg.topup_every:
            return
        watch["last"] = now
        body = capacity(cfg)
        qa = _count(body.get("queued_all")) if isinstance(body, dict) else None
        if qa is not None and qa >= 1:
            for b in list(fl.live):
                ok = cancel(b["bid"])
                fl.live.remove(b)
                (let_go if ok else stuck).add(b["bid"])
                log(f"batch {b['bid']}: another file waits on hz1 (queued_all {qa}): the large file cancelled "
                    f"({'done' if ok else 'failed'})")

    def between():
        settle_pending(final=False)
        topup()
        large_watch()

    try:
        follow(cfg, fl, on_result, between)
        for b in fl.batches:   # (their files still running on hz1 are let go before main is fetched)
            if b["bid"] not in let_go and fl.left(b):
                ok = cancel(b["bid"])
                log(f"batch {b['bid']}: cancelled ({'done' if ok else 'failed'})")
                if not ok:
                    stuck.add(b["bid"])
            let_go.add(b["bid"])
        settle_pending()
        for sid in rows:
            if sid not in handled:   # (no answer: asked again later, MERGER_HZ1_TRIES sends at most)
                counts["noanswer"] = counts.get("noanswer", 0) + 1
        tops = len(fl.batches) - 1
        log(f"batch {bid}" + (f" and {tops} top-up batches ({top['files']} files)" if tops else "") + ": " +
            ", ".join(f"{k} {n}" for k, n in sorted(counts.items())) +
            (f"; {n_rows[0]} rows" if cfg.mode == "hz1" else " (shadow: no rows)"))
    finally:
        for b in fl.batches:
            if b["bid"] not in let_go and fl.left(b):
                ok = cancel(b["bid"])
                log(f"batch {b['bid']}: cancelled ({'done' if ok else 'failed'})")
                if not ok:
                    stuck.add(b["bid"])
        try:
            if stuck:   # (a cancel that failed: named again, so the next pass's cancel_inflight asks again)
                write_atomic(cfg.p("inflight"), "".join(b + "\n" for b in sorted(stuck)).encode())
            else:
                os.unlink(cfg.p("inflight"))
        except FileNotFoundError:
            pass
    return 0


# --- the shadow parity --------------------------------------------------------------------------------------------------
def pairs(cfg):
    hz = {}
    for r in jsonl(cfg.p("results.jsonl")):
        if isinstance(r.get("pr"), int) and isinstance(r.get("head"), str):
            hz[(r["pr"], r["head"])] = r
    cp = {}
    for r in tsv(cfg.p("checkproof.tsv"), 6):
        if r[1].isdigit() and HEX40.fullmatch(r[2]) and r[3] in ("accepted", "rejected", "fault"):
            cp[(int(r[1]), r[2])] = {"verdict": r[3], "path": r[4]}
    out = []
    for k in sorted(set(hz) & set(cp)):
        h, c = hz[k], cp[k]
        if h["hz1"] == "accepted" and c["verdict"] == "rejected":
            kind = "hz1_accept_checkproof_reject"
        elif h["hz1"] == "rejected" and c["verdict"] == "accepted":
            kind = "hz1_reject_checkproof_accept"
        elif h["hz1"] == c["verdict"]:
            kind = "agree_" + c["verdict"]
        else:
            kind = f"hz1_{h['hz1']}_checkproof_{c['verdict']}"
        out.append({"pr": k[0], "head": k[1], "path": h.get("path"), "hz1": h["hz1"], "checkproof": c["verdict"],
                    "kind": kind, "env_commit": h.get("env_commit"), "t": h.get("t")})
    return out


def do_report(cfg) -> int:
    os.makedirs(cfg.dir, exist_ok=True)
    seen = {tuple(r[:2]) for r in tsv(cfg.p("reported.tsv"), 2)}
    for p in pairs(cfg):
        key = (str(p["pr"]), p["head"])
        if key in seen:
            continue
        append(os.path.join(cfg.root, "merger_hz1_parity.jsonl"), json.dumps(p, sort_keys=True))
        append(cfg.p("reported.tsv"), f"{p['pr']}\t{p['head']}")
        if p["kind"] in ("hz1_accept_checkproof_reject", "hz1_reject_checkproof_accept"):
            print(f"MERGER_SHADOW {p['kind']} pr={p['pr']} head={p['head']} path={p['path']} env={p['env_commit'] or '-'}", flush=True)
    return 0


def do_summary(cfg) -> int:
    ps = pairs(cfg)
    n = {}
    for p in ps:
        n[p["kind"]] = n.get(p["kind"], 0) + 1
    hz = jsonl(cfg.p("results.jsonl"))
    by = {}
    for r in hz:
        by[r.get("hz1")] = by.get(r.get("hz1"), 0) + 1
    bad = [p for p in ps if p["kind"] == "hz1_accept_checkproof_reject"]
    print(f"### Merger hz1 check ({cfg.mode})\n")
    print(f"hz1 answers: {sum(by.values())} (" + ", ".join(f"{k} {v}" for k, v in sorted(by.items(), key=lambda kv: str(kv[0]))) + ")\n")
    unv = {}
    for r in hz:
        if r.get("hz1") == "unverified":
            unv[str(r.get("receipt"))] = unv.get(str(r.get("receipt")), 0) + 1
    if unv:
        print("hz1 accepts whose receipt did not verify here (no row): " + ", ".join(f"{k} {v}" for k, v in sorted(unv.items())) + "\n")
    hd = {}
    for r in tsv(cfg.p("held.tsv"), 4):
        hd.setdefault(r[3], set()).add((r[1], r[2]))
    rej = len(hd.get("rejected_bytes", ()))
    on_main = {(r[0], r[1]) for r in tsv(cfg.p("skip.tsv"), 3) if r[2] == "path on main"}
    unstageable = {(r[0], r[1]) for r in tsv(cfg.p("skip.tsv"), 3) if r[2] == "import not stageable"}
    print(f"hz1 slots saved, heads left to check-proof: duplicate {len(hd.get('duplicate', ()))}, "
          f"prerequisite not on main {len(hd.get('prerequisite', ()))}, repeat timeout {len(hd.get('repeat_timeout', ()))} "
          f"(held in the last hour), path on main {len(on_main)}, "
          f"import not stageable {len(unstageable)}" + (f", bytes already rejected {rej} (last 6 h)" if rej else "") + "\n")
    print(f"Compared with check-proof: {len(ps)} heads\n")
    print("| kind | heads |\n|---|---|")
    for k, v in sorted(n.items()):
        print(f"| {k} | {v} |")
    print(f"\n**hz1 accepts that check-proof rejected: {len(bad)}**\n")
    for p in bad:
        print(f"- #{p['pr']} `{p['path']}` head {p['head'][:12]} (hz1 env {(p['env_commit'] or '-')[:12]})")
    print(f"\nMERGER_SHADOW summary heads={len(ps)} hz1_accept_checkproof_reject={len(bad)} "
          f"hz1_reject_checkproof_accept={n.get('hz1_reject_checkproof_accept', 0)}")
    return 0


def main(argv):
    cfg = Cfg()
    signal.signal(signal.SIGTERM, lambda *_: STOP.set())
    signal.signal(signal.SIGINT, lambda *_: STOP.set())
    cmd = argv[0] if argv else ""
    if cmd == "pass":
        return do_pass(cfg)
    if cmd == "report":
        return do_report(cfg)
    if cmd == "summary":
        return do_summary(cfg)
    if cmd in ("state-save", "state-load") and len(argv) == 2:
        return (state_save if cmd == "state-save" else state_load)(cfg, argv[1])
    if cmd == "cancel":
        cancel_inflight(cfg)
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
