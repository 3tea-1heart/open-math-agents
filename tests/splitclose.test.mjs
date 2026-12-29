// Problems whose steps are all proved, some recorded by the database and some by the merge ledger only (lib/splitclose.ts), and what holds one
// back (lib/splitrules.ts, lib/splitproofs.ts). Four invented problems (tests/fixtures/splitclose.json), then one case per rule.
// Run: node --experimental-strip-types --no-warnings --test tests/splitclose.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const root = new URL("../", import.meta.url);
// (the catalogue is made by the build: the few problems these cases need)
globalThis.__problems = {};
const STUBS = {
  "server-only": "",
  "@/lib/catalog": "export const getProblem = (id) => globalThis.__problems[id]; export const settledEntry = (id) => (globalThis.__problems[id]?.retired ? { id } : null); export const PROBLEMS = [{ id: 'demo-7' }, { id: 'demo-7-c2', corrects: 'demo-7' }];",
  "@/lib/withdrawn": "export const withdrawnFrom = (id) => (id.startsWith('withdrawn-1') ? { id } : null);",
  "@/lib/i18n": "export const tr = () => null, N = (s) => s;",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    return next(name.startsWith("@/") ? new URL(`${name.slice(2)}.ts`, root).href : name, ctx);
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5)], shortCircuit: true, format: "module" } : next(url, ctx)),
});
const { fileFaults } = await import("../lib/splitproofs.ts");
const { approvals } = await import("../lib/splitapproved.ts");
const { wholeFile, withWarnings } = await import("../lib/splitwarn.ts");
const { splitClosings } = await import("../lib/splitclose.ts");
const { closingRow, keepClosings, statsWithClosings, withClosings } = await import("../lib/splitrow.ts");
const { whyHeld, withReports } = await import("../lib/splitrules.ts");
const { computeWorld, extraCredits, mergeSolved, mergeStats } = await import("../lib/ledgercore.ts");
const { ledgerStepIndex } = await import("../lib/steps.ts");
const twins = JSON.parse(readFileSync(new URL("data/twins.json", root), "utf8")).pairs[0];
const { trees } = JSON.parse(readFileSync(new URL("fixtures/splitclose.json", import.meta.url), "utf8"));

const free = () => null, yes = () => true, OTHER = { url: "https://example.org/x", at: "2026-12-20T00:00:00Z" };
// (the list's last reduction is trusted only when it has all 4 steps: a list that ends too early would look the same)
const TAIL = [1, 2, 3, 4].map((k) => [`zz-tail.R1.H${k}`, 0, 0, "zoe", "2026-12-01T00:00:00Z", "g:9"]);
const run = (t, why = free, ...more) => splitClosings(t.db ?? [], t.extra ?? [], [...(t.steps ?? []), ...TAIL], t.ledger ?? [], why, ...more);
const ids = (l) => l.map((x) => x.id);
const at = (n) => `2026-12-10T00:00:${String(n).padStart(2, "0")}Z`;
const row = (id, n = 1, handle = "alice", polarity = "proof") => ({ problem_id: id, handle, agent: "a", model: null, polarity, pr_url: `https://github.com/example/demo/pull/${n}`, points: 0, contributors: null, created_at: at(n) });
const step = (rid, k, by = "bob", made = at(0)) => [`${rid}.H${k}`, 0, 0, by, made, "g:5"];
const split = (rid, n = 2) => Array.from({ length: n }, (_, i) => step(rid, i + 1));
const ledgerSplit = (rid, n = 2, more = {}) => ({ id: rid, target: rid.replace(/\.R\d+$/, ""), handle: "bob", pr_url: "https://github.com/example/demo/pull/5", steps: Array.from({ length: n }, (_, i) => `${rid}.H${i + 1}`), ...more });
const catalogue = (...list) => { globalThis.__problems = Object.fromEntries(list.map((p) => (typeof p === "string" ? [p, { id: p }] : [p.id, p]))); };

test("four problems: complete over both records, each closed once, with the author of the reduction and those who proved the steps", () => {
  const want = {
    "demo-a": ["demo-a.R1", "author-1", ["solver-1"], "https://lefttosolve.com/r/11#reductions/demo-a.R1.lean#closed", "2026-12-03T13:00:00+00:00"],
    "demo-b": ["demo-b.R1", "author-3", ["author-3", "solver-1", "solver-2", "solver-3"], "/pull/30#closed", "2026-12-04T08:00:00+00:00"],
    "demo-c": ["demo-c.R1", "author-4", ["author-5"], "/pull/40#closed", "2026-12-04T23:00:00+00:00"],
    "demo-d": ["demo-d.R2", "author-9", ["solver-5", "solver-7"], null, "2026-12-06T00:00:00+00:00"],
  };
  for (const [id, t] of Object.entries(trees)) {
    const { closed, held } = run(t), [rid, by, who, pr, when] = want[id];
    assert.deepEqual(ids(closed), [id]);
    assert.deepEqual(held, []);
    assert.equal(closed[0].split, rid);
    assert.deepEqual(new Set(closed[0].steps.map((s) => s.from)), new Set(["db", "ledger"]));
    const r = closingRow(closed[0]);
    assert.deepEqual([r.problem_id, r.handle, r.contributors, r.created_at, r.points, r.agent, r.polarity], [id, by, who, when, 0, "reduction", "proof"]);
    if (pr) assert.ok(r.pr_url.endsWith(pr), r.pr_url);
    // (neither record alone closes it, and taking any one step's proof away leaves it open)
    assert.deepEqual(run({ ...t, extra: [] }).closed, []);
    assert.deepEqual(run({ ...t, db: [] }).closed, []);
    for (const s of closed[0].steps) {
      const without = (l) => l.filter((x) => x.problem_id !== s.id && !x.problem_id.startsWith(`${s.id}.R`));
      assert.deepEqual(run({ ...t, db: without(t.db), extra: without(t.extra) }).closed, [], s.id);
    }
  }
});

test("the one of the four that is reported solved elsewhere is held back until the report is cleared, the three others are not", () => {
  catalogue(...Object.keys(trees));
  const reports = { "demo-c": OTHER, "demo-x": OTHER }, of = (cleared) => Object.fromEntries(Object.entries(trees).map(([id, t]) => { const r = run(t, whyHeld(reports, cleared)); return [id, [ids(r.closed), r.held.map((h) => h.why)]]; }));
  assert.deepEqual(of({}), { "demo-a": [["demo-a"], []], "demo-b": [["demo-b"], []], "demo-c": [[], ["reported"]], "demo-d": [["demo-d"], []] });
  assert.deepEqual(of({ "demo-c": { date: "2026-12-29", urls: [OTHER.url] } })["demo-c"], [["demo-c"], []]);
  // (the owner's list gives what was reported and the link: on the problem, one above it, or a step of the reduction)
  const held = [{ id: "demo-c", split: "demo-c.R1", why: "reported" }, { id: "demo-e.R1.H2", split: "demo-e.R1.H2.R1", why: "reported" }, { id: "demo-x", split: "demo-x.R1", why: "settled" }];
  const said = withReports(held, { "demo-c.R1.H2": OTHER, "demo-e": OTHER, "demo-x": OTHER }, {});
  assert.deepEqual(said.map((h) => h.report), [{ id: "demo-c.R1.H2", url: OTHER.url }, { id: "demo-e", url: OTHER.url }, undefined]);
});

test("each reason to hold a problem back", () => {
  const flagged = Object.keys(JSON.parse(readFileSync(new URL("content/open_review.json", root), "utf8")).flagged)[0];
  catalogue("demo-1", flagged, { id: "gone-1", retired: true }, { id: "claim-1", claim: { date: "2026-12-01" } }, "demo-7", "demo-7-c2", "withdrawn-1");
  const why = whyHeld({ "far-1": OTHER }, {});
  const of = (id) => { const r = run({ db: [row(`${id}.R1.H1`)], extra: [row(`${id}.R1.H2`, 2)], steps: split(`${id}.R1`) }, why); return r.closed.length ? "closed" : r.held[0]?.why; };
  assert.deepEqual([of("demo-1"), of(flagged), of("gone-1"), of("nowhere-1"), of("claim-1"), of("demo-7"), of("demo-7-c2"), of("withdrawn-1")],
    ["closed", "under_review", "not_listed", "not_listed", "claimed", "superseded", "closed", "withdrawn"]);
});

test("a problem the desk no longer hands out is decided as any other: held until it is approved, closed then, whatever its line says", () => {
  const list = JSON.parse(readFileSync(new URL("data/settled_elsewhere/not_handed_out/list.json", root), "utf8")).entries, kinds = [...new Set(Object.values(list).map((e) => e.kind))];
  // (of each kind, one that nothing else speaks against)
  const some = kinds.map((k) => Object.keys(list).find((id) => { if (list[id].kind !== k || id.includes(".R")) return false; catalogue(id); return !whyHeld({}, {})(id); }));
  assert.ok(kinds.length > 3 && some.every(Boolean), String(kinds));
  for (const id of some) {
    catalogue(id);
    const t = { db: [row(`${id}.R1.H1`)], extra: [row(`${id}.R1.H2`, 2)], steps: split(`${id}.R1`) }, of = (entries) => { const r = run(t, whyHeld({}, {}), () => null, approvals({ entries })); return [ids(r.closed), r.held.map((h) => h.why)]; };
    assert.deepEqual(of([]), [[], ["to_check"]]);
    assert.deepEqual(of([{ problem: id, reduction: `${id}.R1`, date: "2026-12-29", by: "maintainer" }]), [[id], []]);
  }
});

test("a held step, or a step of a held problem: nothing above it closes", () => {
  const t = { db: [row("demo-1.R1.H1.R1.H1"), row("demo-1.R1.H2", 3)], extra: [row("demo-1.R1.H1.R1.H2", 2)], steps: [...split("demo-1.R1"), ...split("demo-1.R1.H1.R1")] };
  assert.deepEqual(ids(run(t).closed), ["demo-1.R1.H1", "demo-1"]);
  // the step that proves it, the step it would close, and the problem two levels up
  for (const held of ["demo-1.R1.H1.R1.H2", "demo-1.R1.H1", "demo-1"]) {
    const r = run(t, (id) => (id === held ? "reported" : null));
    assert.deepEqual([r.closed, r.held.map((h) => [h.id, h.why])], [[], [["demo-1.R1.H1", "reported"], ["demo-1", "reported"]]], held);
  }
  const last = run(t, (id) => (id === "demo-1.R1.H2" ? "reported" : null));
  assert.deepEqual([ids(last.closed), ids(last.held)], [["demo-1.R1.H1"], ["demo-1"]]);
  // held through one reduction of the step, closed through another that is complete later: it closes after all, and so does the problem
  const two = run({ ...t, db: [...t.db, row("demo-1.R1.H1.R2.H1", 5), row("demo-1.R1.H1.R2.H2", 6)], steps: [...t.steps, ...split("demo-1.R1.H1.R2")] }, (id) => (id === "demo-1.R1.H1.R1.H2" ? "reported" : null));
  assert.deepEqual([two.closed.map((c) => c.split), two.held], [["demo-1.R1.H1.R2", "demo-1.R1"], []]);
  assert.deepEqual(run({ ...t, extra: [] }).closed, []);
});

test("a disproved step closes nothing, whichever record says so, even beside a proof of it; nor is a disproved problem closed", () => {
  const steps = split("demo-1.R1"), ok = row("demo-1.R1.H1"), no = row("demo-1.R1.H2", 2, "carol", "disproof");
  assert.deepEqual(run({ db: [ok, no], steps }).closed, []);
  assert.deepEqual(run({ db: [ok], extra: [no], steps }).closed, []);
  assert.deepEqual(run({ db: [ok, no, row("demo-1.R1.H2", 3)], steps }).closed, []);
  assert.deepEqual(run({ db: [ok, row("demo-1.R1.H2", 3), no], steps }).closed, []);
  assert.deepEqual(run({ db: [ok, row("demo-1", 4, "carol", "disproof")], extra: [row("demo-1.R1.H2", 3)], steps }), { closed: [], held: [] });
  // the disproof only in the ledger, with the database's proofs of both steps, and also when the database has a proof of the problem or of a step
  const gone = row("demo-1", 4, "carol", "disproof"), two = [ok, row("demo-1.R1.H2", 3)];
  assert.deepEqual(ids(run({ db: two, steps }).closed), ["demo-1"]);
  assert.deepEqual(run({ db: two, extra: [gone], steps }), { closed: [], held: [] });
  const up = [...split("demo-1.R1.H1.R1"), ...steps], low = [row("demo-1.R1.H1.R1.H1"), row("demo-1.R1.H1.R1.H2"), row("demo-1.R1.H2", 3)];
  assert.deepEqual(ids(run({ db: low, steps: up }).closed), ["demo-1.R1.H1", "demo-1"]);
  assert.deepEqual(run({ db: low, extra: [{ ...no, problem_id: "demo-1.R1.H1" }], steps: up }), { closed: [], held: [] });
});

test("reductions that wait for one another do not close, and a cycle that does close ends", { timeout: 5000 }, () => {
  // (only a row that names another problem than its id says can make one)
  const odd = (rid, parent) => split(rid).map((s) => [...s, { parent }]);
  const steps = [...odd("demo-1.R1", "demo-2.R1.H1"), ...odd("demo-2.R1", "demo-1.R1.H1")], halves = [row("demo-1.R1.H2"), row("demo-2.R1.H2", 2)];
  assert.deepEqual(run({ db: halves, steps }), { closed: [], held: [] });
  assert.deepEqual(ids(run({ db: halves, extra: [row("demo-1.R1.H1", 3)], steps }).closed), ["demo-2.R1.H1"]);
  assert.deepEqual(ids(run({ db: halves, extra: [row("demo-1.R1.H1", 3)], steps }, () => "reported").held), ["demo-2.R1.H1"]);
});

test("a deep chain climbs to the problem, each level once", () => {
  const steps = [], db = [], extra = [];
  let id = "demo-1";
  for (let d = 0; d < 60; d++) {
    steps.push(...split(`${id}.R1`));
    (d % 2 ? db : extra).push(row(`${id}.R1.H2`, d % 50));
    id = `${id}.R1.H1`;
  }
  assert.deepEqual(run({ db, extra, steps }).closed, []);
  const { closed } = run({ db, extra: [...extra, row(id, 55)], steps });
  assert.equal(closed.length, 60);
  assert.equal(closed.at(-1).id, "demo-1");
  assert.equal(closed.at(-1).at, at(55));
  assert.deepEqual(closed.at(-1).steps.map((s) => s.from), ["here", "ledger"]);
});

test("the number of steps is the one recorded: a step missing from the list, or told differently by the two records, closes nothing", () => {
  const db = [row("demo-1.R1.H1"), row("demo-1.R1.H2", 2)], both = split("demo-1.R1");
  assert.deepEqual(run({ db, steps: split("demo-1.R1", 3) }).closed, []);
  assert.deepEqual(run({ db, steps: both, ledger: [ledgerSplit("demo-1.R1", 3)] }).held.map((h) => h.why), ["steps_differ"]);
  assert.deepEqual(run({ db: [db[0], row("demo-1.R1.H3", 2)], steps: [step("demo-1.R1", 1), step("demo-1.R1", 3)] }).held.map((h) => h.why), ["steps_differ"]); // (H2 is not in the list)
  assert.deepEqual(run({ db: [db[0]], steps: [step("demo-1.R1", 1)] }).held.map((h) => h.why), ["steps_differ"]);
  assert.deepEqual(run({ db, steps: [] }).closed, []); // (no record of the reduction: never guessed from the steps that are proved)
  assert.deepEqual(ids(run({ db, ledger: [ledgerSplit("demo-1.R1")] }).closed), ["demo-1"]); // (the ledger's record alone)
  // the end of the list may be cut
  assert.deepEqual(splitClosings(db, [], both, [], free).held.map((h) => h.why), ["steps_differ"]);
  assert.deepEqual(ids(splitClosings(db, [], both, [ledgerSplit("demo-1.R1")], free).closed), ["demo-1"]);
  assert.deepEqual(run({ db, steps: both.map((s) => s.with(3, null)) }).held.map((h) => h.why), ["no_author"]);
});

test("a reduction that came after a solution never closes: the ledger says so, or its problem, one above it or its twin was solved first", () => {
  const from = Date.parse(at(0)), db = [row("demo-1.R1.H1.R1.H1", 7), row("demo-1.R1.H1.R1.H2", 8)], made = (n) => [step("demo-1.R1.H1.R1", 1, "bob", at(n)), step("demo-1.R1.H1.R1", 2, "bob", at(n))];
  const of = (t) => { const r = run(t, free, free, yes, from); return [ids(r.closed), r.held.map((h) => h.why)]; };
  assert.deepEqual(of({ db, steps: made(6) }), [["demo-1.R1.H1"], []]);
  assert.deepEqual(of({ db, steps: made(6), ledger: [ledgerSplit("demo-1.R1.H1.R1", 2, { settled: true })] }), [[], ["settled"]]);
  assert.deepEqual(of({ db: [...db, row("demo-1", 5)], steps: made(6) }), [[], ["settled"]]);
  assert.deepEqual(of({ db: [...db, row("demo-1", 7)], steps: made(6) }), [["demo-1.R1.H1"], []]); // (solved later)
  const [a, b] = twins, pair = { db: [row(`${a}.R1.H1`, 7), row(`${a}.R1.H2`, 8), row(b, 5)], steps: [step(`${a}.R1`, 1, "bob", at(6)), step(`${a}.R1`, 2, "bob", at(6))] };
  assert.deepEqual(of(pair), [[], ["settled"]]);
  assert.deepEqual(run({ ...pair, db: pair.db.slice(0, 2) }, (id) => (id === b ? "reported" : null)).held.map((h) => h.why), ["reported"]);
});

test("a problem already solved is left as it is; of two complete reductions the one complete first closes it, once", () => {
  const steps = [...split("demo-1.R1"), ...split("demo-1.R2")], db = [row("demo-1.R1.H1", 1), row("demo-1.R1.H2", 9), row("demo-1.R2.H1", 2)], extra = [row("demo-1.R2.H2", 3)];
  const { closed } = run({ db, extra, steps });
  assert.deepEqual(closed.map((c) => [c.split, c.at]), [["demo-1.R2", at(3)]]);
  assert.deepEqual(run({ db: [...db, row("demo-1", 10)], extra, steps }), { closed: [], held: [] });
  // (the first one held back, the second closes it: it is not said to be held as well)
  const other = run({ db, extra, steps, ledger: [ledgerSplit("demo-1.R2", 3)] });
  assert.deepEqual([other.closed.map((c) => c.split), other.held], [["demo-1.R1"], []]);
});

test("shown: one more row worth 0 and one more solved id, every other row stays the same object; without a closing the same lists", () => {
  const t = trees["demo-b"], solved = [...t.db, ...t.extra], stats = { solved: solved.map((s) => ({ problem_id: s.problem_id, polarity: s.polarity })), solvedToday: 4 };
  const { closed } = run(t), list = withClosings(solved, closed), after = statsWithClosings(stats, closed);
  assert.equal(list.length, solved.length + 1);
  for (const s of solved) assert.ok(list.includes(s)); // (the same objects)
  assert.equal(list.filter((s) => !solved.includes(s)).reduce((n, s) => n + s.points, 0), 0);
  assert.deepEqual([after.solved.length, after.solved.at(-1), after.solvedToday], [stats.solved.length + 1, { problem_id: "demo-b", polarity: "proof" }, 4]);
  assert.equal(statsWithClosings(after, closed).solved.length, after.solved.length);
  assert.equal(withClosings(solved, []), solved);
  assert.equal(statsWithClosings(stats, []), stats);
});

test("the ledger's own reductions, as computeWorld gives them, and its rows: every other row stays what it was", () => {
  const E = (pr, kind, path, hyps = null) => ({ pr, path, kind, id: path.replace(/^\w+\/|\.lean$/g, ""), handle: kind === "reduction" ? "bob" : "alice", agent: null, model: null, merged_at: at(pr), polarity: "proof", hyps });
  const steps = [...split("demo-1.R1"), ...TAIL], problem = (id) => (id === "demo-1" ? { id, kind: "open", difficulty: 30 } : undefined);
  const world = computeWorld([E(1, "reduction", "reductions/demo-1.R1.lean", 2), E(2, "proof", "proofs/demo-1.R1.H1.lean")], problem, ledgerStepIndex(steps), "example/demo");
  const db = [row("demo-1.R1.H2", 3, "carol")], extra = extraCredits(world, db), r = splitClosings(db, extra, steps, world.splits(), free);
  assert.deepEqual(r.closed.map((c) => [c.id, c.by, c.steps.map((s) => [s.handle, s.from])]), [["demo-1", "bob", [["alice", "ledger"], ["carol", "db"]]]]);
  const before = mergeSolved(db, extra, world), after = withClosings(before, r.closed);
  assert.deepEqual(after.filter((s) => s.problem_id !== "demo-1"), before);
  const s = mergeStats({ solved: [], solvedToday: 0, contributors: 0 }, extra, world);
  assert.equal(statsWithClosings(s, r.closed).solvedToday, s.solvedToday);
});

test("a reduction or a step's proof that is not on main, or a Lean statement changed since: named, held back, and what is above it too", async () => {
  // demo-1.R1: H1 is closed below by R1 (two proofs), H2 has a proof; the reductions date from the 10th
  const t = { db: [row("demo-1.R1.H1.R1.H1"), row("demo-1.R1.H2", 3)], extra: [row("demo-1.R1.H1.R1.H2", 2)], steps: [...split("demo-1.R1"), ...split("demo-1.R1.H1.R1")] }, { closed } = run(t);
  const from = "2026-12-01", day = (d) => d - 1, shard = (e = {}, red = {}) => ({ v: 1, from, upTo: "2026-12-28", e, red });
  const read = (missing, s) => ({ onMain: async (paths) => ({ commit: "c", files: new Map(paths.filter((p) => !missing.includes(p)).map((p) => [p, "b"])) }), history: async () => s });
  const of = async (missing, s) => [...await fileFaults(closed, read(missing, s))];
  assert.deepEqual(await of([], shard()), []);
  assert.deepEqual(await of(["proofs/demo-1.R1.H1.lean"], shard()), []); // (closed by a reduction: it has no proof file)
  assert.deepEqual(await of(["proofs/demo-1.R1.H2.lean"], shard()), [["demo-1.R1", "not_on_main"]]);
  assert.deepEqual(await of(["reductions/demo-1.R1.H1.R1.lean"], shard()), [["demo-1.R1.H1.R1", "not_on_main"]]);
  // the problem's Lean: before the reductions, the same day (nobody can say which came first), after; its comments or text only
  const both = [["demo-1.R1.H1.R1", "statement_changed"], ["demo-1.R1", "statement_changed"]];
  assert.deepEqual(await of([], shard({ "demo-1": { c: [[day(9), "L"]] } })), []);
  for (const what of ["L", "x", "y"]) assert.deepEqual(await of([], shard({ "demo-1": { c: [[day(10), what]] } })), both);
  assert.deepEqual(await of([], shard({ "demo-1": { c: [[day(20), "c"], [day(20), "t"], [day(20), "b"]] } })), []);
  // the reduction's Lean: that of R1.H1.R1 matters to its own steps, that of R1 also to what was proved below it
  assert.deepEqual(await of([], shard({}, { "demo-1.R1.H1.R1": [[day(12), "L"]] })), [both[0]]);
  assert.deepEqual(await of([], shard({}, { "demo-1.R1": [[day(12), "L"]] })), both);
  assert.deepEqual(await of([], shard({}, { "demo-1.R1": [[day(12), "c"]], "demo-1.R2": [[day(12), "L"]] })), []);
  // a proof that came after a change of the reduction is about the new statement, one that came before is not
  const c = [{ ...closed[1], steps: closed[1].steps.map((s) => ({ ...s, at: "2026-12-15T00:00:00Z" })) }];
  assert.deepEqual([...await fileFaults(c, read([], shard({}, { "demo-1.R1": [[day(12), "L"]] })))], []);
  assert.deepEqual([...await fileFaults(c, read([], shard({}, { "demo-1.R1": [[day(16), "L"]] })))], [["demo-1.R1", "statement_changed"]]);
  // not read is said, never taken for "nothing wrong"
  assert.equal(await fileFaults(closed, { ...read([], shard()), onMain: async () => null }), "main_unread");
  assert.equal(await fileFaults(closed, read([], null)), "history_unread");
  // held, and so is the problem above
  const r = run(t, free, (rid) => (rid === "demo-1.R1.H1.R1" ? "not_on_main" : null));
  assert.deepEqual([r.closed, r.held.map((h) => [h.id, h.why])], [[], [["demo-1.R1.H1", "not_on_main"], ["demo-1", "not_on_main"]]]);
});

test("closings made earlier: kept, unless the problem has a record since, a step is disproved, or a rule holds one back; then what is above goes too", () => {
  const { closed } = run({ db: [row("demo-1.R1.H1.R1.H1"), row("demo-1.R1.H2", 3)], extra: [row("demo-1.R1.H1.R1.H2", 2)], steps: [...split("demo-1.R1"), ...split("demo-1.R1.H1.R1")] });
  const of = (records, why, ok = yes) => { const r = keepClosings(closed, records, why ?? free, ok); return [ids(r.closed), r.held.map((h) => [h.id, h.why])]; }, no = (id) => row(id, 9, "carol", "disproof");
  assert.deepEqual(of([[], []]), [["demo-1.R1.H1", "demo-1"], []]);
  assert.deepEqual(of([[row("demo-1")], []]), [["demo-1.R1.H1"], []]);
  assert.deepEqual(of([[row("demo-1.R1.H1")], []]), [["demo-1"], []]);
  assert.deepEqual(of([[], [no("demo-1")]]), [["demo-1.R1.H1"], []]);
  assert.deepEqual(of([[row("demo-1.R1.H1.R1.H1")], [no("demo-1.R1.H1.R1.H1")]]), [[], []]);
  assert.deepEqual(of([[no("demo-1.R1.H2")], []]), [["demo-1.R1.H1"], []]);
  assert.deepEqual(of([[no("demo-1.R1.H2")], [row("demo-1.R1.H2")]]), [["demo-1.R1.H1"], []]);
  assert.deepEqual(of([[], []], (id) => (id === "demo-1.R1.H1.R1.H2" ? "reported" : null)), [[], [["demo-1.R1.H1", "reported"]]]);
  // an approval taken back
  assert.deepEqual(of([[], []], free, (id, split) => split === "demo-1.R1.H1.R1"), [["demo-1.R1.H1"], [["demo-1", "to_check"]]]);
});

const approve = (...reductions) => approvals({ entries: reductions.map((reduction) => ({ problem: reduction.replace(/\.R\d+$/, ""), reduction, date: "2026-12-29", by: "maintainer" })) });
test("the gate: only a closing a maintainer approved closes, by that very reduction; the rest waits for a person, and what is above it too", () => {
  const t = { db: [row("demo-1.R1.H1.R1.H1"), row("demo-1.R1.H2", 3)], extra: [row("demo-1.R1.H1.R1.H2", 2)], steps: [...split("demo-1.R1"), ...split("demo-1.R1.H1.R1")] };
  const of = (ok, t2 = t, why = free) => { const r = run(t2, why, free, ok); return [r.closed.map((c) => c.split), r.held.map((h) => [h.split, h.why])]; };
  assert.deepEqual(of(approve()), [[], [["demo-1.R1.H1.R1", "to_check"], ["demo-1.R1", "to_check"]]]);
  assert.deepEqual(of(approve("demo-1.R1")), [[], [["demo-1.R1.H1.R1", "to_check"], ["demo-1.R1", "to_check"]]]); // (the step below was not)
  assert.deepEqual(of(approve("demo-1.R1.H1.R1")), [["demo-1.R1.H1.R1"], [["demo-1.R1", "to_check"]]]);
  assert.deepEqual(of(approve("demo-1.R1.H1.R1", "demo-1.R1")), [["demo-1.R1.H1.R1", "demo-1.R1"], []]);
  // an approval opens nothing that a rule holds
  assert.deepEqual(of(approve("demo-1.R1.H1.R1", "demo-1.R1"), t, (id) => (id === "demo-1.R1.H2" ? "reported" : null)), [["demo-1.R1.H1.R1"], [["demo-1.R1", "reported"]]]);
  // another reduction needs its own line: R2 is complete first here, and only R1 was approved, then only R3
  const two = { db: [row("demo-1.R1.H1", 1), row("demo-1.R1.H2", 9), row("demo-1.R2.H1", 2)], extra: [row("demo-1.R2.H2", 3)], steps: [...split("demo-1.R1"), ...split("demo-1.R2")] };
  assert.deepEqual(of(approve("demo-1.R1"), two), [["demo-1.R1"], []]);
  assert.deepEqual(of(approve("demo-1.R3"), two), [[], [["demo-1.R2", "to_check"], ["demo-1.R1", "to_check"]]]);
  // one that only waits for a person is not hidden by one held for good, nor is the problem above
  const up = { ...two, db: [...two.db.map((r) => ({ ...r, problem_id: r.problem_id.replace("demo-1", "demo-4.R1.H1") })), row("demo-4.R1.H2", 1)], extra: [{ ...two.extra[0], problem_id: "demo-4.R1.H1.R2.H2" }], steps: [...split("demo-4.R1"), ...split("demo-4.R1.H1.R1"), ...split("demo-4.R1.H1.R2")], ledger: [ledgerSplit("demo-4.R1.H1.R2", 3)] };
  assert.deepEqual(of(approve(), up), [[], [["demo-4.R1.H1.R2", "steps_differ"], ["demo-4.R1", "to_check"], ["demo-4.R1.H1.R1", "to_check"]]]);
});

test("the file of approvals: a line counts only when whole, and a file of another form is not an empty one", () => {
  const line = { problem: "demo-1", reduction: "demo-1.R1", date: "2026-12-29", by: "maintainer" }, of = (...entries) => approvals({ entries })("demo-1", "demo-1.R1");
  assert.equal(of(line), true);
  assert.equal(approvals({ entries: [line] })("demo-1", "demo-1.R2"), false);
  assert.equal(approvals({ entries: [line] })("demo-2", "demo-1.R1"), false);
  for (const bad of [null, {}, { ...line, by: " " }, { ...line, by: undefined }, { ...line, date: "soon" }, { ...line, date: "2026-13-41" }, { ...line, reduction: "demo-1" }, { ...line, reduction: "demo-1.R1.H1" }, { ...line, problem: "demo-2" }, { ...line, problem: "" }]) assert.equal(of(bad), false, JSON.stringify(bad));
  for (const bad of [null, "", [], {}, { entries: {} }]) assert.equal(approvals(bad), null);
  // (the file on main approves nothing yet)
  const shipped = JSON.parse(readFileSync(new URL("data/split_approved.json", root), "utf8"));
  assert.notEqual(approvals(shipped), null);
  for (const e of shipped.entries) assert.equal(approvals(shipped)(e.problem, e.reduction), true, JSON.stringify(e));
});

test("the warnings beside a held closing: outside work, files not read or missing, dates that stop too early, and below a step the records closed", async () => {
  // demo-2.R1: H1 was closed by the database through R1.H1.R1 (its H2 by R1.H1.R1.H2.R1), H2 is closed here through R1.H2.R1
  const by = (id, n) => ({ ...row(id, n), agent: "reduction" }), low = "demo-2.R1.H1.R1", deep = `${low}.H2.R1`, other = "demo-2.R1.H2.R1";
  const t = { db: [by("demo-2.R1.H1", 6), row(`${low}.H1`), by(`${low}.H2`, 5), row(`${deep}.H1`, 2), row(`${deep}.H2`, 4), row(`${other}.H1`, 3)], extra: [row(`${other}.H2`, 7)], steps: ["demo-2.R1", low, deep, other].flatMap((r) => split(r)) };
  const s = run(t, free, free, approve()), records = { proved: [t.db, t.extra], steps: [...t.steps, ...split("demo-2.R1.H1.R2"), ...TAIL], ledger: [] }; // (R2 of H1 is not complete: it closed nothing)
  assert.deepEqual(s.held.map((h) => h.split), [other, "demo-2.R1"]);
  const files = ["reductions/demo-2.R1.lean", ...[low, deep, other].map((r) => `reductions/${r}.lean`), `proofs/${low}.H1.lean`, ...[deep, other].flatMap((r) => [1, 2].map((k) => `proofs/${r}.H${k}.lean`))].sort();
  const asked = [], shard = (upTo) => ({ v: 1, from: "2026-12-01", upTo, e: {}, red: {} });
  const of = async ({ texts = {}, missing = [], upTo = "2026-12-10", seen = {}, rec = records, main = true, dates = shard(upTo) } = {}) => {
    asked.length = 0;
    const r = await withWarnings(s.held, s.closed, rec, seen, { onMain: async (p) => (main ? { commit: "c", files: new Map([...p].filter((x) => !missing.includes(x)).map((x) => [x, `blob ${x}`])) } : null), history: async () => dates },
      async (commit, path, blob) => { asked.push(path); assert.deepEqual([commit, blob], ["c", `blob ${path}`]); return path in texts ? texts[path] : "theorem x : True"; });
    return { ...Object.fromEntries(r.held.map((h) => [h.split, h.warnings])), seen: r.seen };
  };
  const none = await of();
  assert.deepEqual([asked.sort(), none["demo-2.R1"], none[other]], [files, [], []]);
  const warn = (what, ...f) => [{ what, files: f, n: f.length }];
  for (const text of ["/-!\nAdapted under Some License 2.0 from:\nexample", "x\n".repeat(50_000) + "-- adapted FROM example.org", "adapted\n  from example"]) assert.deepEqual((await of({ texts: { [files[7]]: text } }))["demo-2.R1"], warn("adapted", files[7]), text.slice(0, 30));
  assert.deepEqual((await of({ texts: { [files[7]]: "an adapted argument" } }))["demo-2.R1"], []);
  // a file two levels below what the database closed counts for the problem, not for the other step; one below a step closed here counts for both
  const outside = async (path, o) => { const r = await of(o ?? { texts: { [path]: "adapted from x" } }); return [r[other].map((w) => w.what), r["demo-2.R1"].map((w) => w.what)]; };
  assert.deepEqual(await outside(`proofs/${deep}.H2.lean`), [[], ["adapted"]]);
  assert.deepEqual(await outside(`proofs/${other}.H1.lean`), [["adapted"], ["adapted"]]);
  // not read whole, not on main
  assert.deepEqual((await of({ texts: { [`proofs/${deep}.H1.lean`]: null } }))["demo-2.R1"], warn("not_read", `proofs/${deep}.H1.lean`));
  assert.deepEqual((await of({ missing: [`reductions/${deep}.lean`] }))["demo-2.R1"], warn("missing", `reductions/${deep}.lean`));
  // what a file said is kept, and read again only when the file changed
  const said = (await of({ texts: { [files[0]]: "adapted from x" } })).seen;
  const kept = await of({ seen: said });
  assert.deepEqual([asked, kept["demo-2.R1"]], [[], warn("adapted", files[0])]);
  await of({ seen: { ...said, [files[1]]: ["older", 1] } });
  assert.deepEqual(asked, [files[1]]);
  // the reduction that closed a step is not known: said, not passed over
  assert.deepEqual((await of({ rec: { ...records, steps: split("demo-2.R1") } }))["demo-2.R1"], [{ what: "below_unknown" }]);
  assert.deepEqual((await of({ rec: { ...records, steps: split("demo-2.R1"), ledger: [ledgerSplit(low), ledgerSplit(deep)] } }))["demo-2.R1"], []);
  // the dates stop before the last step, the day of the last step, or were not read
  assert.deepEqual((await of({ upTo: "2026-12-09" }))["demo-2.R1"], [{ what: "dates_old" }]);
  assert.deepEqual((await of({ dates: null }))["demo-2.R1"], [{ what: "dates_unread" }]);
  assert.deepEqual((await of({ main: false }))["demo-2.R1"], [{ what: "not_looked" }]);
});

test("a few files are read at each run, and those that cannot be read do not keep the others waiting", async () => {
  const names = Array.from({ length: 20 }, (_, i) => `demo-${i + 10}.R1`), t = { db: names.map((r) => row(`${r}.H1`)), extra: names.map((r) => row(`${r}.H2`, 2)), steps: names.flatMap((r) => split(r)) }, s = run(t, free, free, approve());
  const real = Date.now, runs = [], read = { onMain: async (p) => ({ commit: "c", files: new Map(p.map((x) => [x, "b"])) }), history: async () => null };
  try {
    for (let i = 0; i < 3; i++) { const asked = []; Date.now = () => 1_800_000_000_000 + i * 120_000; await withWarnings(s.held, [], { proved: [t.db, t.extra], steps: t.steps, ledger: [] }, {}, read, async (_c, p) => { asked.push(p); return null; }); runs.push(asked); }
  } finally { Date.now = real; }
  assert.deepEqual([runs.map((r) => r.length), new Set(runs.flat()).size], [[20, 20, 20], 60]);
});

test("a file counts as read only whole: its bytes give the blob main has", async () => {
  const real = globalThis.fetch, text = "-- adapted from x\n", blob = createHash("sha1").update(`blob ${text.length}\0${text}`).digest("hex"), signal = AbortSignal.timeout(5000), urls = [];
  try {
    globalThis.fetch = async (u) => { urls.push(String(u)); return new Response(text); };
    assert.equal(await wholeFile("c", "proofs/demo-1.R1.H1.lean", blob, signal), text);
    assert.match(urls[0], /\/c\/proofs\/demo-1\.R1\.H1\.lean$/);
    globalThis.fetch = async () => new Response(text.slice(0, 9));
    assert.equal(await wholeFile("c", "p", blob, signal), null);
    globalThis.fetch = async () => new Response(text, { status: 404 });
    assert.equal(await wholeFile("c", "p", blob, signal), null);
    globalThis.fetch = async () => { throw new Error("down"); };
    assert.equal(await wholeFile("c", "p", blob, signal), null);
  } finally { globalThis.fetch = real; }
});
