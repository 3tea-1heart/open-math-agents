// The waiting-time line of a file sent through the site (lib/sitewaitcore.ts, lib/sitewait.ts): "received, N files ahead,
// usually about X hours", from the queue's shape and the pace of the last 24 hours; no line when the pace cannot be read;
// the two shared reads on SQLite; the client prints it after submit only when the site sends one.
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
    if (!specifier.startsWith("@/")) return next(specifier, context);
    return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
  },
  load(url, context, next) {
    if (url === "stub:edgecache") return { source: `export const cachedJSON = async (k, t, f) => (globalThis.__cached?.[k] ?? f());
      export const inBackground = (p, label) => { (globalThis.__bg ??= []).push(label); };`, format: "module", shortCircuit: true };
    return next(url, context);
  },
});
const C = await import("../lib/sitewaitcore.ts");
const W = await import("../lib/sitewait.ts");

const flat = (n, per) => Array.from({ length: n }, () => ({ landed: per, rejected: 0 }));

test("the line: files ahead by receipt number, usual time at the 24 h pace (half the queue plus half its place)", () => {
  // 2,000 waiting in blocks 0..3 (500 each, numbers spread over each block); receipt 1,250 sits halfway in block 2
  const line = { blocks: [[0, 500, 0, 499], [1, 500, 500, 999], [2, 500, 1000, 1499], [3, 500, 1500, 1999]], total: 2000 };
  const w = C.siteWaitOf(line, flat(24, 100), 1250);
  assert.equal(w.ahead, 1250);
  // (2000 + 1251) / 2 = 1625.5 files at 100 an hour: about 16 hours
  assert.equal(w.text, "received, 1,250 files ahead, usually about 16 hours");
  assert.equal(w.hours, 16.3);
});

test("a new receipt above the newest waiting one has its whole block ahead (review r1 P1-1)", () => {
  const line = { blocks: [[20, 100, 10000, 10099]], total: 100 };
  assert.equal(C.aheadOf(line, 10100), 100);
  assert.equal(C.aheadOf(line, 10000), 0);
  assert.equal(C.aheadOf(line, 10050), 50);
  assert.equal(C.aheadOf(line, 12000), 100);   // a later block than any read: everything ahead
  assert.equal(C.siteWaitOf(line, flat(24, 10), 10100).text, "received, 100 files ahead, usually about 10 hours");
});

test("the newest file at the end of the line; small queues; days", () => {
  const line = { blocks: [[0, 10, 1, 10]], total: 10 };
  assert.equal(C.siteWaitOf(line, flat(24, 100), 600).text, "received, 10 files ahead, usually under an hour");
  assert.equal(C.siteWaitOf({ blocks: [], total: 0 }, flat(24, 5), 3).text, "received, 0 files ahead, usually under an hour");
  assert.equal(C.siteWaitOf({ blocks: [[0, 1, 4, 4]], total: 1 }, flat(24, 1), 9).text, "received, 1 file ahead, usually about 2 hours");
  assert.equal(C.siteWaitOf({ blocks: [[0, 480, 1, 480]], total: 480 }, flat(24, 4), 1000).text, "received, 480 files ahead, usually about 5 days");
});

test("no line when the pace or the line cannot be read", () => {
  const line = { blocks: [[0, 10, 1, 10]], total: 10 };
  assert.equal(C.siteWaitOf(null, flat(24, 10), 5), null);
  assert.equal(C.siteWaitOf(line, [], 5), null);
  assert.equal(C.siteWaitOf(line, null, 5), null);
  assert.equal(C.siteWaitOf(line, flat(24, 0), 5), null);   // nothing decided in 24 hours: no promise
  assert.equal(C.siteWaitOf(line, flat(24, 10), NaN), null);
});

test("roughHours", () => {
  assert.equal(C.roughHours(0.4), "under an hour");
  assert.equal(C.roughHours(1.2), "about 1 hour");
  assert.equal(C.roughHours(18.6), "about 19 hours");
  assert.equal(C.roughHours(47), "about 47 hours");
  assert.equal(C.roughHours(72), "about 3 days");
});

test("off by default: nothing is read and nothing answered without SITE_WAIT_LINE=1", async () => {
  delete process.env.SITE_WAIT_LINE;
  assert.equal(W.siteWaitOn(), false);
  assert.equal(await W.siteWait(5), null);
  assert.equal((await W.siteWaits([5, 6])).size, 0);
  assert.equal(await W.newestWait("someone"), null);
  process.env.SITE_WAIT_LINE = "1";
  assert.equal(W.siteWaitOn(), true);
  assert.equal(await W.siteWait(5), null);   // on, but no SUBMISSIONS binding here: still nothing, no throw
  assert.equal(await W.newestWait("someone"), null);
  delete process.env.SITE_WAIT_LINE;
});

test("a slow read is cut at WAIT_MS but kept going behind the answer (review r1 P1-5); one read for many receipts (P1-4)", async () => {
  process.env.SITE_WAIT_LINE = "1";
  globalThis.__bg = [];
  const never = new Promise(() => {});
  globalThis.__cached = { "site-wait-line:v2": never, "site-wait-hours:v1": never };
  const t0 = Date.now();
  assert.equal(await W.siteWait(5), null);
  assert.ok(Date.now() - t0 < W.WAIT_MS + 400);
  assert.deepEqual(globalThis.__bg, ["site wait"]);
  globalThis.__bg = [];
  globalThis.__cached = { "site-wait-line:v2": Promise.resolve({ blocks: [[0, 10, 1, 10]], total: 10 }), "site-wait-hours:v1": Promise.resolve(flat(24, 10)),
    "site-wait-newest:v1": Promise.resolve({ alice: 7 }) };
  const m = await W.siteWaits([3, 7, 600, 900]);
  assert.equal(m.size, 4);
  assert.equal(globalThis.__bg.length, 1);
  assert.equal(m.get(600).ahead, 10);
  assert.equal((await W.newestWait("Alice")).ahead, 6);
  assert.equal(await W.newestWait("carol"), null);
  delete globalThis.__cached; delete process.env.SITE_WAIT_LINE;
});

test("the two reads on SQLite: waiting files per block, decided per hour (withdrawn refusals left out)", () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, reason TEXT, landed_at TEXT, updated_at TEXT)");
  db.exec("CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, handle TEXT)");
  const now = Date.parse("2026-12-27T18:30:00Z"), iso = (ms) => new Date(ms).toISOString();
  const ins = db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)");
  for (let s = 1; s <= 1200; s++) ins.run(s, s % 4 === 0 ? "landed" : "queued", null, s % 4 === 0 ? iso(now - (s % 20) * 3600_000) : null, iso(now));
  ins.run(5001, "rejected", "lint: bad", null, iso(now - 2 * 3600_000));
  ins.run(5002, "rejected", "withdrawn by its author on 2026-12-27 10:00 UTC, before a decision", null, iso(now - 2 * 3600_000));
  ins.run(5003, "rejected", "old", null, iso(now - 30 * 3600_000));
  const lines = db.prepare(W.WAIT_LINE_SQL).all();
  assert.deepEqual(lines.map((r) => [r.b, r.n, r.lo, r.hi]), [[0, 375, 1, 499], [1, 375, 501, 999], [2, 150, 1001, 1199]]);
  // each person's newest waiting receipt (a claimed or landed one is not waiting)
  const rec = db.prepare("INSERT INTO sub_receipts VALUES (?, ?)");
  for (let s = 1; s <= 1200; s++) rec.run(s, s <= 600 ? "Alice" : "bob");
  db.prepare("UPDATE sub_queue SET state = 'claimed' WHERE seq = 1199").run();
  assert.deepEqual(db.prepare(W.WAIT_NEWEST_SQL).all().map((r) => [r.h, r.s]).sort(), [["alice", 599], ["bob", 1198]]);
  const from = iso((Math.floor(now / 3600_000) - 24) * 3600_000);
  const rows = db.prepare(W.WAIT_HOURS_SQL.replaceAll("?1", "?")).all(from, from);
  const hours = W.hoursOf(rows, now);
  assert.equal(hours.length, 24);
  const total = hours.reduce((a, h) => a + h.landed + h.rejected, 0);
  // landed in the 24 whole hours before 18:00 (the current hour 18:xx is not one of them), plus the one refusal
  const landed = [...Array(1200).keys()].map((i) => i + 1).filter((s) => s % 4 === 0 && s % 20 >= 1).length;
  assert.equal(total, landed + 1);
});

test("tools/oma.sh prints the line after the receipt line, and nothing when the site sends none", () => {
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
  assert.doesNotMatch(run(base), /files ahead/);
  const out = run({ ...base, wait: { ahead: 3, hours: 2, text: "received, 3 files ahead, usually about 2 hours" } });
  assert.match(out, /^oma: the site receipted 1 files/m);
  assert.match(out, /^oma: received, 3 files ahead, usually about 2 hours \(an estimate from the last 24 hours, not a promise\)$/m);
});
