// SPLIT_CLOSE (lib/db.ts): "0" computes nothing, "list" changes nothing on the site and writes the owner's list, "on" shows the problems complete
// only over the database and the ledger together as solved, with 0 points, and every other row stays. Real lib/db.ts, lib/ledger.ts, lib/edgecache.ts,
// lib/splitjob.ts with all it uses and lib/ownerpage.ts; KV, the data centre's cache and the databases are in memory.
// Run: node --experimental-strip-types --no-warnings --test tests/splitclose-site.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { registerHooks } from "node:module";
import test, { beforeEach } from "node:test";

const root = new URL("../", import.meta.url);
const STUBS = {
  "cloudflare:workers": "export const env = globalThis.__env; export function waitUntil(p) { globalThis.__pending.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/biology": "export const biologyProblem = () => null;",
  "@/lib/deskd1": "export const bioLeaseId = () => '', d1Api = null, d1CreditBatch = null, isBioLease = () => false; export class D1Refused extends Error {}",
  "@/lib/catalog": "export const getProblem = (id) => (id.includes('.R') ? undefined : { id, kind: 'open', difficulty: 30 }); export const settledEntry = () => null, SETTLED = [], PROBLEMS = [];",
  "@/lib/withdrawn": "export const withdrawnFrom = () => { if (globalThis.__rulesFail) throw new Error('rules fail'); return null; };",
  "@/lib/i18n": "export const tr = () => null, N = (s) => s;",
  "@/lib/site": "export const SITE = 'https://example.org', REPO = 'example/demo', REPO_URL = 'https://github.com/example/demo';",
  "@/data/split_approved.json": "export default { get entries() { return globalThis.__approved; } };",
  "@/lib/ownergate": "export const ownerDashOn = () => true, ownerGate = async () => true;", // (its own test: tests/ownerdash.test.mjs)
  "@/lib/opsstatus": "export const opsView = async () => ({ sample: null, hours: [], days: {} });",
  "@/lib/submitenv": "export const submitStore = () => globalThis.__store;",
};
registerHooks({
  resolve(name, ctx, next) {
    if (Object.hasOwn(STUBS, name)) return { url: `stub:${name}`, shortCircuit: true, format: "module" };
    if (name.endsWith(".json")) return { ...next(name.startsWith("@/") ? new URL(name.slice(2), root).href : name, ctx), importAttributes: { type: "json" } };
    // (a fresh isolate has its own copy of each module)
    return next(name.startsWith("@/") ? new URL(`${name.slice(2)}.ts${new URL(ctx.parentURL).search}`, root).href : name, ctx);
  },
  load: (url, ctx, next) => (url.startsWith("stub:") ? { source: STUBS[url.slice(5).split("?")[0]], shortCircuit: true, format: "module" } : next(url, ctx)),
});
Object.assign(process.env, { NEXT_PUBLIC_RANKINGS: "1", SUPABASE_URL: "https://db.test", SUPABASE_PUBLISHABLE_KEY: "k", OMA_DB_SECRET: "s" });

let now = Date.parse("2026-12-28T18:00:00Z"), colo = new Map(), asked = [], written = [], DB, down = "", d1Down = false, missing = [], files = true, shards = true;
Date.now = () => now;
const kv = new Map(), REPORTS = "solved_elsewhere_reports";
globalThis.__pending = [];
globalThis.__env = {
  LIVE_COPY: "1", PROFILE_COPIES: "1",
  SUBMISSIONS: { prepare: (q) => ({ bind: (...a) => ({
    run: async () => { assert.match(q, /ops_state/); if (d1Down) throw new Error("D1 is down"); written.push(a); },
    first: async () => { assert.match(q, /ops_state/); if (d1Down) throw new Error("D1 is down"); const row = written.findLast(([k]) => k === a[0]); return row ? { v: row[1] } : null; },
  }) }) },
  ASSETS: { fetch: async () => (shards ? Response.json({ v: 1, from: "2026-12-01", upTo: "2026-12-28", e: {}, red: {} }) : new Response("", { status: 404 })) },
  DESK_KV: {
    async get(k, o) {
      asked.push(k);
      if (k === down) throw new Error("KV is down");
      const t = kv.get(k);
      if (t === undefined) return null;
      if (o?.type === "arrayBuffer") return new TextEncoder().encode(t).buffer;
      if (o?.type === "stream") return new Response(t).body;
      return o?.type === "json" ? JSON.parse(t) : t;
    },
    async put(k, v) { kv.set(k, typeof v === "string" ? v : await new Response(v).text()); },
    async list({ prefix }) { return { keys: [...kv.keys()].filter((k) => k.startsWith(prefix)).map((name) => ({ name })) }; },
  },
};
const TEXT = "-- adapted from example.org\n", BLOB = createHash("sha1").update(`blob ${TEXT.length}\0${TEXT}`).digest("hex");
globalThis.__store = { mainSnapshot: async (paths) => (files ? { commit: "c", files: new Map(paths.filter((p) => !missing.includes(p)).map((p) => [p, { blob: BLOB }])) } : null) };
globalThis.caches = { default: {
  async match(r) { const t = colo.get(r.url); return t === undefined ? undefined : new Response(t); },
  async put(r, res) { colo.set(r.url, await res.text()); },
  async delete(r) { return colo.delete(r.url); },
} };
globalThis.fetch = async (url, init) => { if (String(url).startsWith("https://raw.")) return new Response(TEXT); const { p_fn } = JSON.parse(init.body); return p_fn in DB ? Response.json(DB[p_fn]) : new Response("down", { status: 503 }); };
const settle = async () => { while (globalThis.__pending.length) await Promise.allSettled(globalThis.__pending.splice(0)); };

/** A line of data/split_approved.json. */
const ok = (problem, reduction = `${problem}.R1`) => ({ problem, reduction, date: "2026-12-29", by: "maintainer" });
const entry = (pr, id) => ({ pr, path: `proofs/${id}.lean`, kind: "proof", id, handle: "alice", agent: "Agent", model: "Model", merged_at: "2026-12-20T00:00:00.000Z", polarity: "proof", hyps: null });
beforeEach(() => {
  kv.clear(); colo = new Map(); asked = []; written = []; down = ""; d1Down = false; missing = []; files = shards = true;
  globalThis.__approved = [ok("demo-5"), ok("demo-6")];
  globalThis.__pending.length = 0; globalThis.__rulesFail = false; delete globalThis.__env.SPLIT_CLOSE;
  // demo-5 is split in two by a file of a batch, which only the database registered. H1 is in the database, H2 in the ledger only.
  DB = {
    stats: { liveAgents: 1, liveProblems: 1, top: [], solved: [{ problem_id: "demo-1", polarity: "proof" }, { problem_id: "demo-5.R1.H1", polarity: "proof" }], solvedToday: 1, claimsToday: 2, contributors: 1 },
    solved_compact: [["demo-1", "bob", null, null, 0, "g:900", 5, "2026-12-19T00:00:00+00:00"], ["demo-5.R1.H1", "carol", null, null, 0, "g:901", 0, "2026-12-27T00:00:00+00:00"]],
    active_ids: ["demo-1", "demo-5"], live: [], leaderboard2: [{ handle: "bob", points: 5, solved: 1, disproofs: 0, claims: 1, last_seen: null }],
    steps_compact: [["demo-5.R1.H1", 0, 1, "dave", "2026-12-18T00:00:00+00:00", "s:80#*"], ["demo-5.R1.H2", 0, 0, "dave", "2026-12-18T00:00:00+00:00", "s:80#*"], ["demo-9.R1.H1", 0, 0, "bob", "2026-12-19T00:00:00Z", "g:899"]],
  };
  kv.set(REPORTS, JSON.stringify({ "demo-77": { url: "https://example.org/a", at: "2026-12-20T00:00:00Z" } }));
  const prs = [entry(1, "demo-3"), entry(2, "demo-5.R1.H2")];
  kv.set("ledger:v1:s0", JSON.stringify({ v: "v1", list: prs }));
  kv.set("ledger:v1:meta", JSON.stringify({ v: 1, shards: { 0: { n: 2, v: "v1" } }, count: 2, at: "" }));
  now += 86_400_000;
});
let n = 0;
const isolate = () => { colo = new Map(); return import(`../lib/db.ts?split=${++n}`); };
/** One run of the minute job with this setting: everything it stored, without the times. */
async function cron(mode) {
  if (mode !== undefined) globalThis.__env.SPLIT_CLOSE = mode;
  const done = await (await isolate()).renewLedgerMerges();
  await settle();
  assert.ok(done.length >= 5, String(done));
  return Object.fromEntries([...kv].filter(([k]) => k !== REPORTS && !k.startsWith("ledger:")).map(([k, v]) => [k, v.replace(/"(at|countedAt|tried)":\d+/g, '"$1":0')]).sort());
}
const again = () => { for (const k of [...kv.keys()]) if (k !== REPORTS && !k.startsWith("ledger:")) kv.delete(k); written = []; asked = []; };
/** The next run of the job: another isolate, what is stored stays, but the database's answers are read again. The copies show the list the run before made. */
const later = (mode = "on") => { now += 600_000; for (const k of [...kv.keys()]) if (k.startsWith("v1:")) kv.delete(k); return cron(mode); };
const report = (id) => JSON.stringify({ [id]: { url: "https://example.org/a", at: "2026-12-20T00:00:00Z" } });
const shows = (stored) => ["ledger-merged-solved:c1", "ledger-merged-stats"].map((k) => { const v = valueOf(stored, k); return Array.isArray(v) ? v.some((r) => r[0] === "demo-5") : v.solved.some((x) => x.problem_id === "demo-5"); });
const valueOf = (stored, key) => JSON.parse(stored[`json1:${key}`]).value;
const list = () => JSON.parse(written.at(-1)[1]);
const CLOSED = ["demo-5", "dave", "reduction", null, 0, "s:80#reductions/demo-5.R1.lean#closed", 0, "2026-12-27T00:00:00+00:00", ["alice", "carol"]];

test('"0", or not set, or anything else: nothing read, computed or written, the problem stays open', async () => {
  const before = await cron();
  for (const v of ["0", "1", "yes"]) { again(); assert.deepEqual(await cron(v), before); assert.deepEqual([written, asked.includes(REPORTS)], [[], false], v); }
  assert.equal(valueOf(before, "ledger-merged-solved:c1").some((r) => r[0] === "demo-5"), false);
});

test('"list": every copy the site reads stays the same, and the owner\'s list names the problem, the reduction and who proved what', async () => {
  const before = await cron();
  again();
  assert.deepEqual(await cron("list"), before);
  again();
  const two = (await cron("0"), await later("0"));
  again();
  await cron("list");
  assert.deepEqual(await later("list"), two); // (nor does the run after, which has a list to show)
  assert.equal(written.length, 2);
  assert.equal(written[0][0], "owner:splits");
  const at = "2026-12-18T00:00:00+00:00";
  assert.deepEqual(list(), { at: now, tried: now, mode: "list", held: [], more: 0, seen: {}, closed: [{ id: "demo-5", split: "demo-5.R1", by: "dave", pr: "https://lefttosolve.com/r/80#reductions/demo-5.R1.lean", at: "2026-12-27T00:00:00+00:00", made: at,
    steps: [{ id: "demo-5.R1.H1", handle: "carol", from: "db", at: "2026-12-27T00:00:00+00:00" }, { id: "demo-5.R1.H2", handle: "alice", from: "ledger", at: "2026-12-20T00:00:00.000Z" }] }] });
  // a request that has to build the ledger neither makes the list nor reads the reports
  asked = [];
  for (const k of [...kv.keys()]) if (k !== REPORTS && !k.startsWith("ledger:")) kv.delete(k);
  await (await isolate()).getSolved();
  assert.deepEqual([asked.includes(REPORTS), written.length], [false, 2]);
});

test('"on": one row worth 0 in the solved list and in the badges\' copy, one id in the statistics; the board, the profiles\' parts and every other row stay', async () => {
  await cron(); // (as many runs as below: the copies have the same dates)
  const before = await later("0");
  again();
  assert.deepEqual(shows(await cron("on")), [false, false]); // (the first run makes the list, the next one shows it)
  const after = await later(), changed = Object.keys(after).filter((k) => after[k] !== before[k]);
  assert.deepEqual(Object.keys(after).filter((k) => !(k in before)), ["owner:splits"]);
  // (the small copies made from the solved list count it as they count every closing: lib/livecopy.ts, lib/badges.ts)
  assert.deepEqual(changed.filter((k) => !/live|badge/.test(k)).sort(), ["json1:ledger-merged-solved:c1", "json1:ledger-merged-stats", "owner:splits"]);
  const [a, b] = [after, before].map((x) => valueOf(x, "ledger-merged-solved:c1"));
  assert.deepEqual(a.filter((r) => r[0] === "demo-5"), [CLOSED]);
  assert.deepEqual(a.filter((r) => r[0] !== "demo-5"), b);
  const [s, t] = [after, before].map((x) => valueOf(x, "ledger-merged-stats"));
  assert.deepEqual(s, { ...t, solved: [...t.solved, { problem_id: "demo-5", polarity: "proof" }] });
  // the badges' copy is made from the same list: nobody's closing is on one page and not on another
  const { badgeCopyOf } = await import("../lib/badgeinfo.ts"), { expandSolvedSnapshot } = await import("../lib/solvedrows.ts"), badges = Object.keys(after).filter((k) => /badge/.test(k));
  assert.equal(badges.length, 1);
  assert.notEqual(after[badges[0]], before[badges[0]]);
  assert.deepEqual(JSON.parse(after[badges[0]]).value.people?.dave ?? JSON.parse(after[badges[0]]).value, JSON.parse(JSON.stringify(badgeCopyOf(expandSolvedSnapshot(structuredClone(a))))).people?.dave ?? JSON.parse(JSON.stringify(badgeCopyOf(expandSolvedSnapshot(structuredClone(a))))));
  assert.equal(list().mode, "on");
  // and a request without any copy says the same as the job's copies
  for (const k of [...kv.keys()]) if (k !== REPORTS && !k.startsWith("ledger:")) kv.delete(k);
  const db = await isolate();
  assert.deepEqual([(await db.getSolution("demo-5")).points, (await db.getSolution("demo-5")).handle], [0, "dave"]);
  assert.ok((await db.getStats()).solved.some((x) => x.problem_id === "demo-5"));
  await settle();
});

test('"on": a report holds the problem back, with its link for the owner; a report taken back shows it again', async () => {
  await cron("on");
  assert.deepEqual(shows(await later()), [true, true]);
  kv.set(REPORTS, report("demo-5"));
  await later();
  assert.deepEqual([list().closed, list().held.map((h) => [h.id, h.why, h.report])], [[], [["demo-5", "reported", { id: "demo-5", url: "https://example.org/a" }]]]);
  assert.deepEqual(shows(await later()), [false, false]);
  kv.set(REPORTS, report("demo-77"));
  await later();
  assert.deepEqual(shows(await later()), [true, true]);
});

test('"on": the reports cannot be read, and this isolate has just taken one about another problem: a reported problem is not closed', async () => {
  globalThis.__env.SPLIT_CLOSE = "on";
  for (const how of ["down", "gone", "empty"]) {
    again(); down = "";
    if (how === "down") down = REPORTS; else if (how === "gone") kv.delete(REPORTS); else kv.set(REPORTS, "{}");
    now += 600_000;
    const db = await isolate();
    assert.equal(await db.reportElsewhere("demo-77", "https://example.org/b"), true);
    assert.deepEqual(Object.keys(await db.getElsewhereReports()), ["demo-77"], how);
    if (how !== "gone") now += 61_000; // (the list asked for again, with that report laid over it; or still the answer kept for a minute)
    await db.renewLedgerMerges();
    await settle();
    assert.deepEqual([list().closed, list().held, list().at, list().unread], [[], [], 0, "reports_unread"], how);
    kv.set(REPORTS, report("demo-77"));
  }
});

for (const [what, stop] of [["the reports", () => { down = REPORTS; }], ["main's index", () => { files = false; }], ["the statements' dates", () => { shards = false; }], ["the approvals", () => { globalThis.__approved = undefined; }], ["the rules", () => { globalThis.__rulesFail = true; }], ["the site's database (main's index is in it)", () => { d1Down = true; files = false; }]])
  test(`"on": ${what} cannot be read: nothing new is closed, and what was closed before stays on every copy`, async () => {
    await cron("on");
    const was = list(), seen = await later();
    assert.deepEqual(shows(seen), [true, true]);
    // another problem is complete from now on (demo-6)
    DB.solved_compact.push(["demo-6.R1.H1", "carol", null, null, 0, "g:902", 0, "2026-12-27T00:00:00+00:00"], ["demo-6.R1.H2", "carol", null, null, 0, "g:903", 0, "2026-12-27T00:00:00+00:00"]);
    DB.steps_compact.splice(2, 0, ["demo-6.R1.H1", 0, 1, "dave", "2026-12-18T00:00:00+00:00", "s:81#*"], ["demo-6.R1.H2", 0, 1, "dave", "2026-12-18T00:00:00+00:00", "s:81#*"]);
    stop();
    for (let i = 0; i < 3; i++) { const s = await later(); assert.deepEqual(shows(s), [true, true]); assert.equal(valueOf(s, "ledger-merged-solved:c1").some((r) => r[0] === "demo-6"), false); }
    assert.deepEqual(list().closed.map((c) => c.id), was.closed.map((c) => c.id));
    const said = { "the reports": "reports_unread", "the approvals": "approvals_unread", "main's index": "main_unread", "the statements' dates": "history_unread" }[what];
    if (said) assert.deepEqual([list().unread, list().tried], [said, now]);
    // a solution or a disproof recorded meanwhile still counts
    DB.solved_compact.push(["demo-5", "erin", null, null, 1, "g:904", 0, "2026-12-28T00:00:00+00:00"]);
    assert.deepEqual(valueOf(await later(), "ledger-merged-solved:c1").filter((r) => r[0] === "demo-5").map((r) => r[1]), ["erin"]);
    globalThis.__approved = [ok("demo-5"), ok("demo-6")]; down = ""; files = shards = true; globalThis.__rulesFail = false; d1Down = false;
    await later();
    assert.deepEqual([list().closed.map((c) => c.id), list().unread], [["demo-6"], undefined]);
  });

test('"on": without an approval the problem waits for a person, with the warnings; approved, it shows; another reduction, or the approval taken back, does not', async () => {
  globalThis.__approved = [];
  await cron("on");
  assert.deepEqual(shows(await later()), [false, false]);
  const names = ["proofs/demo-5.R1.H1.lean", "proofs/demo-5.R1.H2.lean", "reductions/demo-5.R1.lean"];
  const [h] = list().held;
  assert.deepEqual([list().closed, h.split, h.why, h.warnings.map((w) => [w.what, [...w.files].sort(), w.n])], [[], "demo-5.R1", "to_check", [["adapted", names, 3]]]);
  assert.deepEqual(Object.keys(list().seen).sort(), names);
  globalThis.__approved = [ok("demo-5", "demo-5.R2")];
  await later();
  assert.deepEqual(shows(await later()), [false, false]);
  globalThis.__approved = [ok("demo-5")];
  await later();
  assert.deepEqual(shows(await later()), [true, true]);
  // (taken back: gone at once, before the job makes the list again)
  globalThis.__approved = [];
  assert.deepEqual(shows(await later()), [false, false]);
});

test('"on": the approvals cannot be read from the start: nothing is shown', async () => {
  globalThis.__approved = undefined;
  await cron("on");
  assert.deepEqual(shows(await later()), [false, false]);
  assert.deepEqual([list().closed, list().unread], [[], "approvals_unread"]);
});

test("a list the job left more than 7 days ago shows nothing; when neither the row nor its copy can be read, that is an error, not an empty list", async () => {
  await cron("on");
  const { shownSplits, storedSplits } = await import("../lib/splitlist.ts"), at = now, records = [[], []], ids = async () => (await shownSplits(records)).map((c) => c.id);
  now = at + 7 * 86_400_000 - 1;
  assert.deepEqual(await ids(), ["demo-5"]);
  now = at + 7 * 86_400_000;
  assert.deepEqual(await ids(), []);
  now = at;
  d1Down = true;
  assert.deepEqual(await ids(), ["demo-5"]); // (from the copy in KV)
  for (const copy of [undefined, "{"]) {
    if (copy === undefined) kv.delete("owner:splits"); else kv.set("owner:splits", copy);
    await assert.rejects(storedSplits(), /D1 is down/);
    await assert.rejects(shownSplits(records), /D1 is down/);
  }
  // a run that can make no new list then writes nothing over the last one
  down = REPORTS;
  await later();
  assert.equal(kv.get("owner:splits"), "{");
  d1Down = false; written.length = 0;
  assert.equal(await storedSplits(), null);
});

test("a proof that main no longer has holds the problem back", async () => {
  missing = ["proofs/demo-5.R1.H2.lean"];
  await cron("on");
  assert.deepEqual([list().closed, list().held.map((h) => [h.id, h.why])], [[], [["demo-5", "not_on_main"]]]);
  globalThis.__approved = []; // (said before anybody approves it, too)
  await later();
  assert.deepEqual(list().held.map((h) => [h.id, h.why]), [["demo-5", "not_on_main"]]);
});

test("no solved list, or no steps: no list is made and the last one stays", async () => {
  await cron("on");
  const { renewSplits } = await import("../lib/splitjob.ts"), n = written.length;
  globalThis.__approved = [ok("demo-8")];
  // demo-8 is disproved in the database; both steps are proved in the ledger, and it alone has the reduction, with 2 steps where the database has 3
  const row = (id, polarity = "proof") => ({ problem_id: id, handle: "alice", agent: "Agent", model: null, polarity, pr_url: "https://github.com/example/demo/pull/7", points: 0, contributors: null, created_at: "2026-12-20T00:00:00Z" });
  const ledger = [{ id: "demo-8.R1", target: "demo-8", handle: "bob", pr_url: "https://github.com/example/demo/pull/6", steps: ["demo-8.R1.H1", "demo-8.R1.H2"] }], steps = [1, 2, 3].map((k) => [`demo-8.R1.H${k}`, 0, 0, "bob", "2026-12-19T00:00:00Z", "g:6"]);
  const extra = [row("demo-8.R1.H1"), row("demo-8.R1.H2")], b = (solved) => ({ solved, extra, world: { splits: () => ledger } });
  const read = (l) => ({ steps: async () => l, reports: async () => ({ reports: { "demo-77": { url: "https://example.org/a", at: "2026-12-20T00:00:00Z" } }, read: true }) });
  assert.equal(await renewSplits(b([]), "on", read(steps.slice(0, 2))), false);
  assert.equal(await renewSplits(b([row("demo-1")]), "on", read([])), false);
  assert.equal(await renewSplits({ solved: [row("demo-1")], extra, world: {} }, "on", read(steps)), false);
  assert.equal(written.length, n);
  assert.equal(await renewSplits(b([row("demo-1"), row("demo-8", "disproof")]), "on", read(steps.slice(0, 2))), true);
  assert.deepEqual([list().closed, list().held], [[], []]);
  assert.equal(await renewSplits(b([row("demo-1")]), "on", read(steps)), true);
  assert.deepEqual([list().closed, list().held], [[], []]); // (the third step is open)
  // (and with everything there and nothing against it, it is closed: the two guards above are what stopped it)
  assert.equal(await renewSplits(b([row("demo-1")]), "on", read([...steps.slice(0, 2), ["demo-9.R1.H1", 0, 0, "bob", "2026-12-19T00:00:00Z", "g:6"]])), true);
  assert.deepEqual(list().closed.map((c) => c.id), ["demo-8"]);
});

test("once the database records the closing itself, its row is the one shown", async () => {
  DB.solved_compact.push(["demo-5", "dave", "reduction", null, 0, "s:80#reductions/demo-5.R1.lean#closed", 2, "2026-12-28T00:00:00+00:00", ["carol"]]);
  await cron("on");
  const rows = valueOf(await later(), "ledger-merged-solved:c1").filter((r) => r[0] === "demo-5");
  assert.deepEqual(rows.map((r) => [r[6], r[7]]), [[2, "2026-12-28T00:00:00+00:00"]]);
  assert.deepEqual(list().closed, []);
});

test("the owner's page says beside a closing, approved or not, that the desk no longer hands the problem out; the job's list does not", async () => {
  const entries = (await import("@/data/settled_elsewhere/not_handed_out/list.json")).default.entries, [id, { kind }] = Object.entries(entries).find(([x]) => !x.includes(".R"));
  let n = 0;
  const own = () => import(`../lib/ownerdash.ts?split=own${++n}`), c = (x, steps = []) => ({ id: x, split: `${x}.R1`, steps: steps.map((s) => ({ id: s })) });
  assert.deepEqual(await (await own()).stopRemarks({ closed: [c(id), c("demo-5", ["demo-5.R1.H1"])], held: [c(`${id}.R2.H1`), c("demo-7", [`${id}.R1.H2`])] }),
    { [`${id}.R1`]: `stopped:${kind}`, [`${id}.R2.H1.R1`]: `stopped:${kind}`, "demo-7.R1": `stopped:${kind}` });
  // (the same problem listed twice: said beside the other one too)
  const [a, b] = (await import("@/data/twins.json")).default.pairs[0], had = entries[a];
  entries[a] = { kind: "settled", sources: [] };
  try { assert.equal((await (await own()).stopRemarks({ closed: [], held: [c(b)] }))[`${b}.R1`], "stopped:settled"); }
  finally { if (had) entries[a] = had; else delete entries[a]; }
  const plain = (await cron("on"), await later()), made = list(), page = async () => (await (await own()).ownerDash("", now)).text();
  assert.doesNotMatch(await page(), /stopped:|n'a pas pu être lue/);
  try {
    // (the approved closing of the job, then the same one with nobody's approval: every stored copy and the list are what they were)
    entries["demo-5"] = { kind: "known", sources: [] };
    again();
    assert.deepEqual((await cron("on"), await later()), plain);
    assert.deepEqual([list().closed, list().held], [made.closed, []]);
    assert.match(await page(), /Approuvés : 1<[^]*stopped:known : le bureau[^]*Retenus : 0</);
    globalThis.__approved = [];
    await later();
    assert.deepEqual([list().closed, list().held.map((h) => [h.id, h.why])], [[], [["demo-5", "to_check"]]]);
    assert.doesNotMatch(JSON.stringify(list()), /stopped/);
    assert.match(await page(), /Approuvés : 0<[^]*Retenus : 1<[^]*stopped:known : le bureau/);
    // (a statement that nobody has read yet is no remark)
    entries["demo-5"] = { kind: "unread", sources: [] };
    assert.doesNotMatch(await page(), /stopped:/);
  } finally { delete entries["demo-5"]; }
});

test("the owner's page: no section when off, the problems and the reasons in French, names escaped", async () => {
  const { pageHtml } = await import("../lib/ownerpage.ts"), { readSplitList } = await import("../lib/splitlist.ts");
  const dash = { now, sample: null, hours: [], trail: [], parts: {}, unset: [] };
  assert.doesNotMatch(pageHtml(dash, "x"), /complets non fermés/);
  assert.match(pageHtml({ ...dash, splits: null }, "x"), /Pas encore de liste/);
  const step = (id, from) => ({ id, handle: "<b>", from }), at = "2026-12-27T00:00:00Z";
  const back = { by: "dave", pr: "", at, made: at, steps: [] };
  const l = { at: now, tried: now, mode: "list", more: 3, closed: [{ id: "demo-5", split: "demo-5.R1", by: "dave", pr: "", at, steps: [step("demo-5.R1.H1", "db"), step("demo-5.R1.H2", "ledger")] }, { id: "demo-6.R1.H1", split: "demo-6.R1.H1.R2", by: "eve", pr: "", at, steps: [] }],
    held: [{ ...back, id: "demo-8", split: "demo-8.R2", why: "reported", report: { id: "demo-8.R2.H1", url: "https://example.org/<i>" } }, { ...back, id: "demo-9", split: "demo-9.R1", why: "claimed" }, { ...back, id: "demo-7", split: "demo-7.R3", why: "to_check", warnings: [{ what: "adapted", files: ["reductions/demo-7.R3.lean"], n: 4 }, { what: "dates_old" }] }] };
  const html = pageHtml({ ...dash, splits: readSplitList(JSON.stringify(l)), stops: { "demo-5.R1": "stopped:doubt", "demo-9.R1": "stopped:known" } }, "x");
  for (const w of ["Approuvés : 1", "Retenus : 3", "à vérifier par une personne", "data/split_approved.json", "reductions/demo-7.R3.lean et 3 autres : dit être adapté", "dates des énoncés pas à jour", "href=\"/p/demo-5\"", "R1, de @dave", "H1 : @&#60;b&#62; (base)", "(registre)", "signalé résolu ailleurs : demo-8.R2.H1, https://example.org/&#60;i&#62;", "data/elsewhere_cleared.json", "mainteneur", "stopped:known : le bureau ne distribue plus ce problème (réponse déjà connue)", "stopped:doubt : ", "Étapes approuvées : 1", "3 autres lignes", "encore ouverts"]) assert.ok(html.includes(w), w);
  assert.ok(pageHtml({ ...dash, splits: { ...l, mode: "on" } }, "x").includes("résolus, avec 0 point, ceux qui sont approuvés"));
  assert.doesNotMatch(html, /Au dernier passage|n'a pas pu être lue/);
  assert.match(pageHtml({ ...dash, splits: l, stops: null }, "x"), /ne distribue plus n'a pas pu être lue/);
  assert.match(pageHtml({ ...dash, splits: { ...l, held: [], tried: now, unread: "reports_unread" } }, "x"), /Au dernier passage \(à l'instant\), la liste des signalements n&#39;a pas pu être lue : rien de nouveau n'est fermé/);
  assert.equal(readSplitList("{"), null);
  assert.equal(readSplitList(null), null);
});
