// The waiting-time line of a file sent through the site (lib/sitewaitcore.ts, lib/sitewait.ts): "Received. About N files
// ahead of yours. Files like this usually get their final answer (accepted or refused) within A to B hours.", from the claimable queue and what files
// decided in the last 24 hours actually waited (median to 90th percentile); no time for held or deferred files; "from now"
// or no time for old files; the 60 s pause after a failed read; the DESK_KV off key; the three shared reads on SQLite; the
// client prints it last after submit, only when the site sends one.
// Run: node --experimental-strip-types --no-warnings --test tests/site-wait.test.mjs   (Node 22.15+, node:sqlite, python3)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";
import { DatabaseSync } from "node:sqlite";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";

registerHooks({
  resolve(specifier, context, next) {
    if (specifier === "@/lib/edgecache") return { url: "stub:edgecache", shortCircuit: true, format: "module" };
    if (specifier === "cloudflare:workers") return { url: "stub:workers", shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url === "stub:edgecache") return { source: `export const cachedJSON = async (k, t, f) => (globalThis.__cached?.[k] ?? f());
      export const inBackground = (p, label) => { (globalThis.__bg ??= []).push(label); };`, format: "module", shortCircuit: true };
    if (url === "stub:workers") return { source: `export const env = new Proxy({}, { get: (_, k) => globalThis.__env?.[k] });`, format: "module", shortCircuit: true };
    return next(url, context);
  },
});
const C = await import("../lib/sitewaitcore.ts");
const W = await import("../lib/sitewait.ts");

/** n decided files spread evenly over hours [from, to). */
const hist = (from, to, n) => Array.from({ length: to - from }, (_, i) => [from + i, n]);
const line4 = { blocks: [[0, 500, 0, 499], [1, 500, 500, 999], [2, 500, 1000, 1499], [3, 500, 1500, 1999]], total: 2000 };

test("the line: files ahead by receipt number, the time from measured waits (median to 90th percentile)", () => {
  // 100 decided files waited 10..19 hours (10 each hour): half had their answer by the end of hour 14, 90% by the end of 18
  assert.equal(C.quantileHours(hist(10, 20, 10), 0.5), 15);
  assert.equal(C.quantileHours(hist(10, 20, 10), 0.9), 19);
  const w = C.siteWaitOf(line4, hist(10, 20, 10), 1250);
  assert.equal(w.ahead, 1250);
  assert.equal(w.text, "Received. About 1,250 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 15 to 19 hours.");
  assert.deepEqual([w.lo, w.hi], [15, 19]);
  // the ask's example
  const ex = C.siteWaitOf({ blocks: [[0, 320, 1, 320]], total: 320 }, [...hist(18, 19, 50), ...hist(19, 26, 5), ...hist(26, 27, 10)], 400);
  assert.equal(ex.text, "Received. About 320 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 19 to 27 hours.");
});

test("a new receipt above the newest waiting one has its whole block ahead (review r1 P1-1)", () => {
  const line = { blocks: [[20, 100, 10000, 10099]], total: 100 };
  assert.equal(C.aheadOf(line, 10100), 100);
  assert.equal(C.aheadOf(line, 10000), 0);
  assert.equal(C.aheadOf(line, 10050), 50);
  assert.equal(C.aheadOf(line, 12000), 100);
});

test("files ahead, rounded as people say it", () => {
  assert.equal(C.aheadText(0), "No file is ahead of yours");
  assert.equal(C.aheadText(1), "1 file is ahead of yours");
  assert.equal(C.aheadText(7), "About 7 files ahead of yours");
  assert.equal(C.aheadText(123), "About 120 files ahead of yours");
  assert.equal(C.aheadText(1234), "About 1,250 files ahead of yours");
  assert.equal(C.aheadText(18250), "About 18,500 files ahead of yours");
});

test("short waits, too few decided files, and an unreadable line", () => {
  const line = { blocks: [[0, 10, 1, 10]], total: 10 };
  assert.equal(C.siteWaitOf(line, hist(0, 1, 30), 600).text, "Received. About 10 files ahead of yours. Files like this usually get their final answer (accepted or refused) within an hour.");
  assert.equal(C.siteWaitOf(line, hist(4, 5, 30), 600).text, "Received. About 10 files ahead of yours. Files like this usually get their final answer (accepted or refused) within about 5 hours.");
  // fewer than MIN_DECIDED decided in 24 hours: files ahead only, no time
  const few = C.siteWaitOf(line, hist(3, 6, 5), 600);
  assert.equal(few.text, "Received. About 10 files ahead of yours.");
  assert.equal(few.hi, null);
  assert.equal(C.siteWaitOf(line, [], 600).text, "Received. About 10 files ahead of yours.");
  assert.equal(C.siteWaitOf(null, hist(10, 20, 10), 5), null);
  assert.equal(C.siteWaitOf(line, hist(10, 20, 10), NaN), null);
});

test("old files: what is left 'from now', or no time past the 90th percentile; held or deferred files: no time", () => {
  const h = hist(10, 20, 10);   // 15 to 19 hours
  assert.equal(C.siteWaitOf(line4, h, 1250, 6).text, "Received. About 1,250 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 9 to 13 hours from now.");
  assert.equal(C.siteWaitOf(line4, h, 1250, 17).text, "Received. About 1,250 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 2 to 3 hours from now.");
  const late = C.siteWaitOf(line4, h, 1250, 22);
  assert.equal(late.text, "Received. About 1,250 files ahead of yours. It has waited longer than most files, so no time can be given.");
  assert.equal(late.hi, null);
  const held = C.siteWaitOf(line4, h, 1250, 0, true);
  assert.equal(held.text, "Received. About 1,250 files ahead of yours. It is held behind another file for now, so no time can be given.");
  const now = Date.parse("2026-12-27T18:00:00Z");
  assert.equal(C.isHeld("an earlier open pull request from another author (#381246) touches proofs/x.lean", null, now), true);
  assert.equal(C.isHeld("an earlier open batch from another author (#1)", null, now), true);
  assert.equal(C.isHeld("its prerequisite reductions/a.lean is still waiting", null, now), true);
  assert.equal(C.isHeld(null, "2026-12-27T19:00:00Z", now), true);
  assert.equal(C.isHeld("lint: retry", "2026-12-27T17:00:00Z", now), false);
  assert.equal(C.isHeld(null, null, now), false);
  assert.equal(C.holdOf("an earlier open batch from another author (#1)", null, now), "held");
  assert.equal(C.holdOf("lint: retry", "2026-12-27T19:00:00Z", now), "deferred");
  assert.equal(C.holdOf(null, null, now), null);
  assert.equal(C.siteWaitOf(line4, h, 1250, 0, "deferred").text, "Received. About 1,250 files ahead of yours. It is set to be tried again later, so no time can be given.");
});

test("off by default: nothing is read without SITE_WAIT_LINE=1; on without a binding: nothing, no throw", async () => {
  delete process.env.SITE_WAIT_LINE; globalThis.__env = {};
  assert.equal(W.siteWaitOn(), false);
  assert.equal(await W.siteWaitLive(), false);
  assert.equal(await W.siteWait(5), null);
  assert.equal((await W.siteWaits([{ seq: 5 }])).size, 0);
  assert.equal(await W.newestWait("someone"), null);
  process.env.SITE_WAIT_LINE = "1";
  assert.equal(await W.siteWaitLive(), true);
  assert.equal(await W.siteWait(5), null);
  W.waitPause.until = 0;
  delete process.env.SITE_WAIT_LINE;
});

test("the DESK_KV off key turns it off whatever the variable says", async () => {
  process.env.SITE_WAIT_LINE = "1";
  const asked = [];
  globalThis.__env = { DESK_KV: { get: async (k) => { asked.push(k); return k === W.WAIT_LINE_OFF_KEY ? "1" : null; } } };
  globalThis.__cached = { "site-wait-line:v3": Promise.resolve(line4), "site-wait-hist:v1": Promise.resolve(hist(10, 20, 10)) };
  assert.equal(await W.siteWaitLive(), false);
  assert.equal(await W.siteWait(1250), null);
  assert.deepEqual(asked.slice(0, 1), ["site:wait-line-off:v1"]);
  globalThis.__env = { DESK_KV: { get: async () => null } };
  assert.equal((await W.siteWait(1250)).ahead, 1250);
  // a KV error, or a read that does not answer within WAIT_MS, counts as off and holds nothing up (review of 52577c16)
  globalThis.__env = { DESK_KV: { get: async () => { throw new Error("KV down"); } } };
  assert.equal(await W.siteWaitLive(), false);
  globalThis.__env = { DESK_KV: { get: () => new Promise(() => {}) } };
  const t0 = Date.now();
  assert.equal(await W.siteWait(1250), null);
  assert.ok(Date.now() - t0 < W.WAIT_MS + 400);
  delete globalThis.__cached; globalThis.__env = {}; delete process.env.SITE_WAIT_LINE;
});

test("a failed read pauses the reads for PAUSE_MS; a slow read is cut at WAIT_MS but goes on behind the answer", async () => {
  process.env.SITE_WAIT_LINE = "1"; globalThis.__env = {}; W.waitPause.until = 0;
  globalThis.__bg = [];
  globalThis.__cached = { "site-wait-line:v3": Promise.reject(new Error("D1 down")), "site-wait-hist:v1": Promise.resolve([]) };
  assert.equal(await W.siteWait(5), null);
  assert.ok(W.waitPause.until > Date.now() + W.PAUSE_MS - 5000);
  assert.equal(await W.siteWaitLive(), false);
  // during the pause nothing is read at all
  globalThis.__cached = { "site-wait-line:v3": Promise.resolve(line4), "site-wait-hist:v1": Promise.resolve(hist(10, 20, 10)) };
  assert.equal(await W.siteWait(1250), null);
  W.waitPause.until = 0;
  assert.equal((await W.siteWait(1250)).lo, 15);
  globalThis.__bg = [];
  const never = new Promise(() => {});
  globalThis.__cached = { "site-wait-line:v3": never, "site-wait-hist:v1": never };
  const t0 = Date.now();
  assert.equal(await W.siteWait(5), null);
  assert.ok(Date.now() - t0 < W.WAIT_MS + 400);
  assert.deepEqual(globalThis.__bg, ["site wait"]);
  assert.equal(W.waitPause.until, 0);   // late is not failed
  delete globalThis.__cached; delete process.env.SITE_WAIT_LINE;
});

test("/track: one queue read for all receipts, own rows by primary key; held gets no time, claimed gets no line; the profile's newest", async () => {
  process.env.SITE_WAIT_LINE = "1"; W.waitPause.until = 0;
  const now = Date.now(), iso = (ms) => new Date(ms).toISOString();
  const rows = [
    { seq: 600, state: "queued", reason: null, retry_at: null },
    { seq: 700, state: "queued", reason: "an earlier open pull request from another author (#5)", retry_at: null },
    { seq: 800, state: "claimed", reason: null, retry_at: null },
    { seq: 900, state: "queued", reason: null, retry_at: iso(now + 3600_000) },
    { seq: 950, state: "queued", reason: null, retry_at: null, held: 1 },   // held by the claim's own rules (CLAIM_HELD)
  ];
  let sql = "";
  globalThis.__env = { SUBMISSIONS: { prepare: (s) => { sql = s; return { bind: (...a) => ({ all: async () => ({ results: rows.filter((r) => a.includes(r.seq)) }) }) }; } } };
  globalThis.__cached = { "site-wait-line:v3": Promise.resolve({ blocks: [[0, 10, 1, 10]], total: 10 }), "site-wait-hist:v1": Promise.resolve(hist(10, 20, 10)),
    "site-wait-newest:v3": Promise.resolve({ alice: [600, null, null, iso(now - 6 * 3600_000), 0], bob: [700, "an earlier open batch from another author (#9)", null, iso(now), 0],
      dan: [950, null, null, iso(now), 1] }) };
  globalThis.__bg = [];
  const m = await W.siteWaits([600, 700, 800, 900, 950, 1000].map((seq) => ({ seq, receivedAt: iso(now - 6 * 3600_000) })));
  assert.match(sql, /WHERE q\.seq IN \(\?, \?, \?, \?, \?, \?\)/);
  assert.deepEqual([...m.keys()].sort(), [600, 700, 900, 950]);
  assert.match(m.get(950).text, /held behind another file/);
  assert.equal(m.get(600).text, "Received. About 10 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 9 to 13 hours from now.");
  assert.match(m.get(700).text, /held behind another file/);
  assert.match(m.get(900).text, /It is set to be tried again later, so no time can be given\.$/);   // deferred, not held (review of 52577c16)
  assert.deepEqual(globalThis.__bg, ["site wait", "site wait rows"]);
  assert.match((await W.newestWait("Alice")).text, /9 to 13 hours from now\.$/);
  assert.match((await W.newestWait("bob")).text, /no time can be given\.$/);
  assert.match((await W.newestWait("dan")).text, /held behind another file/);
  assert.equal(await W.newestWait("carol"), null);
  delete globalThis.__cached; globalThis.__env = {}; delete process.env.SITE_WAIT_LINE;
});

test("/track: a batch of 200 receipts is read 100 at a time, and every one gets its line (review of 52577c16)", async () => {
  process.env.SITE_WAIT_LINE = "1"; W.waitPause.until = 0;
  const binds = [];
  globalThis.__env = { SUBMISSIONS: { prepare: () => ({ bind: (...a) => { binds.push(a.length); return { all: async () => ({ results: a.map((seq) => ({ seq, state: "queued", reason: null, retry_at: null })) }) }; } }) } };
  globalThis.__cached = { "site-wait-line:v3": Promise.resolve({ blocks: [[0, 10, 1, 10]], total: 10 }), "site-wait-hist:v1": Promise.resolve(hist(10, 20, 10)) };
  const m = await W.siteWaits(Array.from({ length: 200 }, (_, i) => ({ seq: 1000 + i })));
  assert.deepEqual(binds, [100, 100]);
  assert.equal(m.size, 200);
  assert.ok(m.has(1199));
  delete globalThis.__cached; globalThis.__env = {}; delete process.env.SITE_WAIT_LINE;
});

test("the three reads on SQLite: claimable files per block, measured waits of the last 24 hours, newest per person", () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, reason TEXT, retry_at TEXT, landed_at TEXT, updated_at TEXT)");
  db.exec("CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, handle TEXT, received_at TEXT, path TEXT)");
  db.exec("CREATE INDEX sub_receipts_path ON sub_receipts (path, seq)");
  db.exec("CREATE TABLE sub_prereq (seq INTEGER PRIMARY KEY, pre TEXT NOT NULL)");
  const now = Date.parse("2026-12-27T18:30:00Z"), iso = (ms) => new Date(ms).toISOString();
  const q = db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?, ?)"), r = db.prepare("INSERT INTO sub_receipts VALUES (?1, ?2, ?3, 'proofs/p' || ?1 || '.lean')");
  for (let s = 1; s <= 1200; s++) { q.run(s, "queued", null, null, null, iso(now)); r.run(s, s <= 600 ? "Alice" : "bob", iso(now - 3600_000)); }
  // held, prerequisite-waiting and deferred files are not in line; one whose deferral has passed is
  db.prepare("UPDATE sub_queue SET reason = 'an earlier open pull request from another author (#7) touches x' WHERE seq = 10").run();
  db.prepare("UPDATE sub_queue SET reason = 'an earlier open batch from another author (#8)' WHERE seq = 11").run();
  db.prepare("UPDATE sub_queue SET reason = 'its prerequisite reductions/a.lean waits' WHERE seq = 12").run();
  db.prepare("UPDATE sub_queue SET retry_at = ? WHERE seq = 13").run(iso(now + 3600_000));
  db.prepare("UPDATE sub_queue SET retry_at = ?, reason = 'lint: retry' WHERE seq = 14").run(iso(now - 3600_000));
  const lines = db.prepare(W.WAIT_LINE_SQL).all(iso(now));
  assert.deepEqual(lines.map((x) => [x.b, x.n, x.lo, x.hi]), [[0, 495, 1, 499], [1, 500, 500, 999], [2, 201, 1000, 1200]]);
  // decided files: waited 5 h (landed), 20 h (accepted), 3 h (refused), a withdrawn one and one decided 30 hours ago left out
  const dec = (seq, state, reason, receivedH, decidedH) => {
    q.run(seq, state, reason, null, state === "rejected" ? null : iso(now - decidedH * 3600_000), state === "rejected" ? iso(now - decidedH * 3600_000) : iso(now));
    r.run(seq, "carol", iso(now - receivedH * 3600_000));
  };
  dec(5001, "landed", null, 7, 2);
  dec(5002, "accepted", null, 21, 1);
  dec(5003, "rejected", "lint: bad", 4, 1);
  dec(5004, "rejected", "withdrawn by its author on 2026-12-27 10:00 UTC, before a decision", 9, 1);
  dec(5005, "landed", null, 40, 30);
  // without migration 0021's partial indexes the read fails (no line), never a scan of every decided row
  assert.throws(() => db.prepare(W.WAIT_HIST_SQL), /no such index/);
  for (const sql of readFileSync(new URL("../migrations/submissions/0021_sub_queue_report_at.sql", import.meta.url), "utf8").match(/CREATE INDEX[^;]+;/g)) db.exec(sql);
  db.exec("CREATE INDEX sub_queue_state ON sub_queue (state, seq)");
  const plan = db.prepare("EXPLAIN QUERY PLAN " + W.WAIT_HIST_SQL).all(iso(now - 24 * 3600_000)).map((x) => x.detail).join("\n");
  assert.match(plan, /USING INDEX sub_queue_landed_at/);
  assert.match(plan, /USING INDEX sub_queue_rejected_at/);
  assert.doesNotMatch(plan, /sub_queue_state|SCAN sub_queue/);
  const h = db.prepare(W.WAIT_HIST_SQL).all(iso(now - 24 * 3600_000)).map((x) => [x.h, x.n]).sort((a, b) => a[0] - b[0]);
  assert.deepEqual(h, [[3, 1], [5, 1], [20, 1]]);
  // newest waiting receipt per person, with its own reason, deferral and receipt time (a claimed one is not waiting)
  db.prepare("UPDATE sub_queue SET state = 'claimed' WHERE seq = 1200").run();
  db.prepare("UPDATE sub_queue SET reason = 'an earlier open batch from another author (#3)' WHERE seq = 600").run();
  const n = db.prepare(W.WAIT_NEWEST_SQL).all().map((x) => [x.h, x.s, x.reason, x.at, x.held]).sort();
  assert.deepEqual(n, [["alice", 600, "an earlier open batch from another author (#3)", iso(now - 3600_000), 0], ["bob", 1199, null, iso(now - 3600_000), 0]]);
  // held by the claim's own rules (Codex review of 6544b01e): an earlier receipt of the same path still waiting, or a prerequisite
  db.prepare("UPDATE sub_receipts SET path = (SELECT path FROM sub_receipts WHERE seq = 1100) WHERE seq = 1199").run();
  db.prepare("INSERT INTO sub_prereq VALUES (600, 'statements/x.lean')").run();
  assert.deepEqual(db.prepare(W.WAIT_NEWEST_SQL).all().map((x) => [x.h, x.held]).sort(), [["alice", 1], ["bob", 1]]);
  db.prepare("UPDATE sub_queue SET state = 'landed' WHERE seq = 1100").run();
  assert.deepEqual(db.prepare(W.WAIT_NEWEST_SQL).all().map((x) => [x.h, x.held]).sort(), [["alice", 1], ["bob", 0]]);
});

test("/track's own rows on SQLite: the claim's holds give no time (Codex review of 6544b01e)", async () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, reason TEXT, retry_at TEXT, landed_at TEXT, updated_at TEXT)");
  db.exec("CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, handle TEXT, received_at TEXT, path TEXT)");
  db.exec("CREATE TABLE sub_prereq (seq INTEGER PRIMARY KEY, pre TEXT NOT NULL)");
  for (const [seq, path] of [[1, "proofs/a.lean"], [2, "proofs/a.lean"], [3, "proofs/b.lean"], [4, "proofs/c.lean"]]) {
    db.prepare("INSERT INTO sub_queue VALUES (?, 'queued', NULL, NULL, NULL, NULL)").run(seq);
    db.prepare("INSERT INTO sub_receipts VALUES (?, 'x', ?, ?)").run(seq, new Date().toISOString(), path);
  }
  db.prepare("INSERT INTO sub_prereq VALUES (3, 'statements/b.lean')").run();
  const d1 = { prepare: (sql) => ({ bind: (...a) => ({ all: async () => ({ results: db.prepare(sql).all(...a) }) }) }) };
  process.env.SITE_WAIT_LINE = "1"; W.waitPause.until = 0; globalThis.__env = { SUBMISSIONS: d1 };
  globalThis.__cached = { "site-wait-line:v3": Promise.resolve({ blocks: [[0, 4, 1, 4]], total: 4 }), "site-wait-hist:v1": Promise.resolve(hist(10, 20, 10)) };
  const m = await W.siteWaits([1, 2, 3, 4].map((seq) => ({ seq })));
  assert.match(m.get(1).text, /within 15 to 19 hours\.$/);
  assert.match(m.get(2).text, /held behind another file/);   // behind receipt 1 of the same path
  assert.match(m.get(3).text, /held behind another file/);   // a prerequisite recorded
  assert.match(m.get(4).text, /within 15 to 19 hours\.$/);
  delete globalThis.__cached; globalThis.__env = {}; delete process.env.SITE_WAIT_LINE;
});

test("the time left for an old file comes from the files that waited at least as long (Codex review of 6544b01e)", () => {
  // Codex's example: most files answer in 1 hour, a few in 10, some in 100; a 10-hour-old file is not told "1 hour"
  const h = [[1, 85], [10, 5], [100, 10]];
  assert.equal(C.quantileLeft(h, 0.5, 10), null);   // only 15 decided files waited 10 hours or more: too few
  const big = [[1, 850], [10, 50], [100, 100]];
  assert.equal(C.quantileLeft(big, 0.5, 10), 91);
  assert.match(C.siteWaitOf({ blocks: [], total: 0 }, h, 5, 10).text, /no time can be given\.$/);
  assert.match(C.siteWaitOf({ blocks: [], total: 0 }, big, 5, 10).text, /within about 91 hours from now\.$/);
});

test("a failed background refresh of a stale table pauses the reads too (Codex review of 6544b01e)", async () => {
  process.env.SITE_WAIT_LINE = "1"; W.waitPause.until = 0;
  // the edgecache stub computes every time: a failing compute (as a background refresh would run it) must set the pause
  let reads = 0;
  globalThis.__env = { SUBMISSIONS: { prepare: () => { reads++; throw new Error("D1 down"); } } };
  delete globalThis.__cached;
  assert.equal(await W.siteWait(5), null);
  assert.ok(W.waitPause.until > Date.now());
  const before = reads;
  W.waitPause.until = Date.now() + 60_000;
  assert.equal(await W.siteWait(5), null);
  assert.equal(reads, before);   // paused: no read at all
  W.waitPause.until = 0; globalThis.__env = {}; delete process.env.SITE_WAIT_LINE;
});

test("tools/oma.sh prints the line last, and nothing when the site sends none", () => {
  const src = readFileSync(new URL("../tools/oma.sh", import.meta.url), "utf8");
  const start = src.indexOf("python3 -I -c 'import json, sys, time\no = json.load(open(sys.argv[1]))");
  assert.ok(start > 0);
  const code = src.slice(start + "python3 -I -c '".length, src.indexOf("'", start + "python3 -I -c '".length));
  const run = (o) => {
    const dir = execFileSync("mktemp", ["-d"]).toString().trim();
    execFileSync("sh", ["-c", `cat > ${dir}/o.json && printf 'proofs/x.lean\\t1\\n' > ${dir}/a4`], { input: JSON.stringify(o) });
    return execFileSync("python3", ["-I", "-c", code, `${dir}/o.json`, `${dir}/log`, `${dir}/sub`, `${dir}/a4`, `${dir}/a5`, `${dir}/a6`, `${dir}/a7`]).toString();
  };
  const base = { ok: true, submission: "s1", mode: "live", receipts: [{ path: "proofs/x.lean", seq: 7 }] };
  assert.doesNotMatch(run(base), /ahead of yours/);
  const text = "Received. About 320 files ahead of yours. Files like this usually get their final answer (accepted or refused) within 19 to 27 hours.";
  const out = run({ ...base, wait: { ahead: 320, lo: 19, hi: 27, text } });
  assert.match(out, /^oma: the site receipted 1 files/m);
  assert.equal(out.trimEnd().split("\n").at(-1), `oma: ${text}`);
});
