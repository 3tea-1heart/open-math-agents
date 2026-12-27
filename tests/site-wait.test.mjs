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
    if (url === "stub:edgecache") return { source: "export const cachedJSON = async (k, t, f) => f();", format: "module", shortCircuit: true };
    return next(url, context);
  },
});
const C = await import("../lib/sitewaitcore.ts");
const W = await import("../lib/sitewait.ts");

const flat = (n, per) => Array.from({ length: n }, () => ({ landed: per, rejected: 0 }));

test("the line: files ahead by receipt number, usual time at the 24 h pace (half the queue plus half its place)", () => {
  // 2,000 waiting in blocks 0..3 (500 each); receipt 1,250 sits in block 2 at half: 500 + 500 + 250 before it
  const line = { buckets: [[0, 500], [1, 500], [2, 500], [3, 500]], total: 2000 };
  const w = C.siteWaitOf(line, flat(24, 100), 1250);
  assert.equal(w.ahead, 1250);
  // (2000 + 1251) / 2 = 1625.5 files at 100 an hour: about 16 hours
  assert.equal(w.text, "received, 1,250 files ahead, usually about 16 hours");
  assert.equal(w.hours, 16.3);
});

test("the newest file at the end of the line; small queues; days", () => {
  const line = { buckets: [[0, 10]], total: 10 };
  assert.equal(C.siteWaitOf(line, flat(24, 100), 600).text, "received, 10 files ahead, usually under an hour");
  assert.equal(C.siteWaitOf({ buckets: [], total: 0 }, flat(24, 5), 3).text, "received, 0 files ahead, usually under an hour");
  assert.equal(C.siteWaitOf({ buckets: [[0, 1]], total: 1 }, flat(24, 1), 600).text, "received, 1 file ahead, usually about 2 hours");
  assert.equal(C.siteWaitOf({ buckets: [[0, 480]], total: 480 }, flat(24, 4), 1000).text, "received, 480 files ahead, usually about 5 days");
});

test("no line when the pace or the line cannot be read", () => {
  const line = { buckets: [[0, 10]], total: 10 };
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

test("off by default: siteWait answers nothing without SITE_WAIT_LINE=1", async () => {
  delete process.env.SITE_WAIT_LINE;
  assert.equal(W.siteWaitOn(), false);
  assert.equal(await W.siteWait(5), null);
  process.env.SITE_WAIT_LINE = "1";
  assert.equal(W.siteWaitOn(), true);
  assert.equal(await W.siteWait(5), null);   // on, but no SUBMISSIONS binding here: still nothing, no throw
  delete process.env.SITE_WAIT_LINE;
});

test("the two reads on SQLite: waiting files per block, decided per hour (withdrawn refusals left out)", () => {
  const db = new DatabaseSync(":memory:");
  db.exec("CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, state TEXT, reason TEXT, landed_at TEXT, updated_at TEXT)");
  const now = Date.parse("2026-12-27T18:30:00Z"), iso = (ms) => new Date(ms).toISOString();
  const ins = db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)");
  for (let s = 1; s <= 1200; s++) ins.run(s, s % 4 === 0 ? "landed" : "queued", null, s % 4 === 0 ? iso(now - (s % 20) * 3600_000) : null, iso(now));
  ins.run(5001, "rejected", "lint: bad", null, iso(now - 2 * 3600_000));
  ins.run(5002, "rejected", "withdrawn by its author on 2026-12-27 10:00 UTC, before a decision", null, iso(now - 2 * 3600_000));
  ins.run(5003, "rejected", "old", null, iso(now - 30 * 3600_000));
  const lines = db.prepare(W.WAIT_LINE_SQL).all();
  assert.deepEqual(lines.map((r) => [r.b, r.n]), [[0, 375], [1, 375], [2, 150]]);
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
