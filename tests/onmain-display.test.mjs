// Settled on main (a proof or an OMA.disproof in proofs/<id>.lean), display only (27 Dec 2026, lib/onmain-core.ts): a problem or step whose proofs/<id>.lean is in main's index but
// which has no credit row yet is shown as settled, not "find a proof"; a step under a settled parent too; an index that cannot be read
// changes nothing (today's display). And the D1 store's mainProofIds: every proof id of the usable index, paged, null when stale.
import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { proofIdOfPath, provedOnMainBy, withOnMain, selfAndAncestors, STEP_RE } from "../lib/onmain-core.ts";
import { D1SubmitStore } from "../lib/submitstore.ts";

test("STEP_RE is lib/steps.ts's", () => {
  assert.ok(readFileSync(new URL("../lib/steps.ts", import.meta.url), "utf8").includes(`export const STEP_RE = ${STEP_RE};`));
});

test("a result on main with no credit row: settled for the pages and the lists", () => {
  const solved = new Set(["mo-1"]);                    // credit rows
  const onMain = new Set(["mo-1", "mo-310005"]);       // main's index
  assert.equal(provedOnMainBy("mo-310005", onMain), "mo-310005");
  assert.equal(provedOnMainBy("mo-2", onMain), null);
  const all = withOnMain(solved, onMain);
  assert.ok(all.has("mo-310005") && all.has("mo-1") && !all.has("mo-2"));
  assert.ok(!solved.has("mo-310005"), "the credit set itself is untouched");
  assert.equal(proofIdOfPath("proofs/mo-310005.lean"), "mo-310005");
  assert.equal(proofIdOfPath("proofs/mo-1.R2.H3.lean"), "mo-1.R2.H3");
  assert.equal(proofIdOfPath("statements/mo-1.lean"), null);
});

test("steps: its own result on main, or any settled ancestor", () => {
  const onMain = new Set(["mo-470036", "mo-9.R1.H2"]);
  assert.equal(provedOnMainBy("mo-470036.R3.H1", onMain), "mo-470036");
  assert.equal(provedOnMainBy("mo-470036.R3.H1.R1.H4", onMain), "mo-470036");
  assert.equal(provedOnMainBy("mo-9.R1.H2", onMain), "mo-9.R1.H2");
  assert.equal(provedOnMainBy("mo-9.R1.H2.R4.H1", onMain), "mo-9.R1.H2");
  assert.deepEqual(selfAndAncestors("mo-9.R1.H2.R4.H1"), ["mo-9.R1.H2.R4.H1", "mo-9.R1.H2", "mo-9"]);
  assert.deepEqual(selfAndAncestors("mo-9"), ["mo-9"]);
  assert.equal(provedOnMainBy("mo-9.R1.H3", onMain), null, "a sibling step is still open");
  assert.equal(provedOnMainBy("mo-9", onMain), null, "a proved step does not prove its parent");
});

test("main's index unknown: exactly today's display", () => {
  const solved = new Set(["mo-1"]);
  for (const unknown of [null, undefined, new Set()]) {
    assert.equal(provedOnMainBy("mo-310005", unknown), null);
    assert.equal(withOnMain(solved, unknown), solved);
  }
});

let sqlite = null;
try { sqlite = await import("node:sqlite"); } catch { /* older Node: skipped */ }
function d1(db) {   // as tests/mainindex.test.mjs
  const withMeta = (r) => ({ ...r, meta: { changes: Number(r.changes ?? 0) } });
  const mk = (sql, args) => ({
    bind: (...a) => mk(sql, a),
    first: async () => db.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: db.prepare(sql).all(...args) }),
    run: async () => withMeta(db.prepare(sql).run(...args)),
    _run: () => (/^\s*SELECT/i.test(sql) ? { results: db.prepare(sql).all(...args) } : withMeta(db.prepare(sql).run(...args))),
  });
  return { prepare: (sql) => mk(sql, []), async batch(stmts) { db.exec("BEGIN"); try { const out = stmts.map((s) => s._run()); db.exec("COMMIT"); return out; } catch (e) { db.exec("ROLLBACK"); throw e; } } };
}

test("the home page: its lists, its counts and its title leave out what is settled on main without a credit row yet", () => {
  const page = readFileSync(new URL("../app/page.tsx", import.meta.url), "utf8");
  assert.match(page, /const solved = await solvedWithMain\(solvedIds\(stats\.solved\)\);/);
  assert.match(page, /tally\(PROBLEMS, await solvedWithMain\(solvedIds\(stats\.solved\)\)\)/);
  assert.equal(page.split("solvedIds(stats.solved)").length - 1, 2, "no list from the credit rows alone");
});

test("mainProofIds (the lists) and mainSnapshot on an id's own paths (its page and brief): every proof id of the usable index (problems and steps, not statements); null when stale or unread", { skip: !sqlite && "node:sqlite unavailable" }, async () => {
  const db = new sqlite.DatabaseSync(":memory:");
  const s = new D1SubmitStore(d1(db));
  const T0 = new Date("2026-12-27T10:00:00Z");
  assert.equal(await s.mainProofIds(T0), null, "no index yet");
  const n = 45_123;   // over two pages
  const added = [];
  for (let i = 0; i < n; i++) added.push({ path: `proofs/mo-${i}.lean`, blob: "a".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "proofs/mo-7.R1.H2.lean", blob: "b".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "statements/mo-1.lean", blob: "c".repeat(40), normLen: 10, addedAt: null });
  added.push({ path: "proofsx/mo-1.lean", blob: "c".repeat(40), normLen: 10, addedAt: null });
  const sync = { commit: "1".repeat(40), base: null, expect: null, expectSync: null, syncId: "sync-1-xxxx", seq: 1, more: false, added, removed: [], observedAt: T0.toISOString(), reset: true };
  assert.equal(await s.mainSync(sync, T0), "ok");
  const ids = await s.mainProofIds(T0);
  assert.equal(ids.length, n + 1);
  const set = new Set(ids);
  assert.ok(set.has("mo-0") && set.has(`mo-${n - 1}`) && set.has("mo-7.R1.H2") && !set.has("mo-1.lean"));
  assert.equal(provedOnMainBy("mo-7.R1.H2.R2.H1", set), "mo-7.R1.H2", "the nearest proved ancestor");
  // a page's read (lib/onmainset.ts provedOnMain): only the id's own paths, nearest settled one first
  const page = async (id) => { const chain = selfAndAncestors(id); const snap = await s.mainSnapshot(chain.map((x) => `proofs/${x}.lean`), T0, 3600_000); return snap ? chain.find((x) => snap.files.has(`proofs/${x}.lean`)) ?? null : null; };
  assert.equal(await page("mo-7.R1.H2.R2.H1"), "mo-7.R1.H2");
  assert.equal(await page("mo-1.R1.H1"), "mo-1");
  assert.equal(await page(`mo-${n + 5}`), null);
  assert.equal(await s.mainProofIds(new Date(T0.getTime() + 2 * 3600_000), 3600_000), null, "older than the limit: unknown");
  assert.equal(await s.mainSnapshot(["proofs/mo-1.lean"], new Date(T0.getTime() + 2 * 3600_000), 3600_000), null, "the page too");
  db.exec("DROP TABLE main_files");
  assert.equal(await s.mainProofIds(T0), null, "an error: unknown, never thrown");
});
