// Easier problems first for newcomers (lib/newcomer.ts, lib/desknewcomer.ts, app/api/desk/next): a handle with no accepted
// result yet, or whose last 3 finished leases were released as too_hard, is dealt a young open step first (then any open
// step), and with no step to hand out the easiest fifth of the open problems first,
// then the easiest half, then any, but only when it names nothing and only while the switch DESK_NEWCOMER is on (off by
// default). The catalogue below has the difficulties of today's open known problems (27 Dec: 21 to 84, none under 20).
// The route runs for real; its database, catalogue and the index of main are small stubs. Problem ids are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/desk-newcomer.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";
import { DatabaseSync } from "node:sqlite";

// forty known problems: the easiest fifth is E (8, difficulties 21..28); the easiest half adds M (12, 30..41); then H (20,
// 50..84). A level needs at least NEWCOMER_MIN_LEVEL (8) problems left, so the easiest fifth is just big enough.
const ids = (p, n) => Array.from({ length: n }, (_, i) => `Ex.${p}_${i + 1}`);
const E = ids("e", 8), M = ids("m", 12), H = ids("h", 20);
const DIFF = [...E.map((_, i) => 21 + i), ...M.map((_, i) => 30 + i), ...H.map((_, i) => Math.min(84, 50 + 2 * i))];
const HARD = H[10];   // difficulty 70
const within = (got, set) => [...got].every((id) => set.includes(id));
const state = { solved: [], onMain: [], catalog: [...E, ...M, ...H].map((id, i) => [id, DIFF[i]]) };
globalThis.__deskStub = state;

const STUBS = {
  // the Worker's variables and KV (lib/desknewcomer.ts: the switch)
  "cloudflare:workers": `export const env = { get DESK_NEWCOMER() { return globalThis.__deskStub.switch; },
    DESK_KV: { get: async (k) => globalThis.__deskStub.kv?.[k] ?? null } };`,
  // the site's index of main (lib/mainindex.ts): the files a test puts in onMain; null (no usable index) when onMain is null
  "@/lib/mainindex": `export const freshMainSnapshot = async (store, paths) => { globalThis.__deskStub.reads = (globalThis.__deskStub.reads ?? 0) + 1;
    return globalThis.__deskStub.onMain === null ? null : { files: new Set(paths.filter((p) => globalThis.__deskStub.onMain.includes(p))) }; };`,
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => globalThis.__deskFailOpen === true, forceSkipsOnMain = () => false, deskLeaseExclusive = () => globalThis.__deskLeaseExclusive ?? "off", deskLineage = () => "off";`,
  // the site's queue (app/api/desk/next siteHeld): no store here, so never read (tests/desk-site-held.test.mjs reads it)
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f();`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id, difficulty) => ({ id, decl: id, title: id, kind: "known", source: "test", difficulty, fields: [], fame: 1 });
    export const PROBLEMS = globalThis.__deskStub.catalog.map(([id, d]) => P(id, d));
    export const getProblem = (id) => PROBLEMS.find((p) => p.id === id);
    export const getFull = async (id) => ({ ...getProblem(id), statement: "", lean: "", module: "", file: "", line: 0, ref: "" });
    export const skeleton = () => "", proofPath = (p) => "proofs/" + p.id + ".lean", statementSkeleton = () => "";`,
  "@/data/elsewhere_cleared.json": `export default { entries: {} };`,
  "@/lib/db": `
    const step = (parent) => ({ id: parent + ".R1.H1", parent, reduction: parent + ".R1", k: 1, statement: "True", module: "", points: 5,
      created_at: "", solved: false, reduction_pr: "#1", reduction_by: "x" });
    export const addNote = async () => {}, touchProblem = async () => {}, getBioExisting = async () => new Set(),
      getBioPending = async () => new Map(), deskOnlineFor = () => true;
    export const deskOnline = true, deskDown = () => false, hashIp = () => "h";
    export const getElsewhereReports = async () => ({}), getLiveMap = async () => globalThis.__deskStub.live ?? new Map();
    // lib/norepeat.ts: what the handle released lately and the stale problems (null: none, the choice as before)
    export const getNoRepeat = async (handle) => { const n = globalThis.__deskStub.norepeat; globalThis.__deskStub.norepeatAsked = [...(globalThis.__deskStub.norepeatAsked ?? []), handle];
      return n ? { released: new Set(n.released ?? []), stale: new Set(n.stale ?? []) } : null; };
    export const getStats = async () => ({ solved: globalThis.__deskStub.solved });
    export const getSteps = async () => [];
    export const getStepRows = async () => globalThis.__deskStub.rows ?? getSteps();
    // the desk's cached read (lib/desknewcomer.ts): newcomer_state answers what a test puts in state.newcomer
    export const deskCall = async (fn, args) => { const s = globalThis.__deskStub; s.calls = [...(s.calls ?? []), [fn, args]];
      if (s.newcomer instanceof Error) throw s.newcomer; return s.newcomer; };`,
  "@/lib/team": `export const getFeed = async () => ({ team: [], notes: [] }), claimTeam = async (id) => globalThis.__deskStub.claim?.(id) ?? ({ lease: "00000000-0000-0000-0000-000000000001", boardOn: false }), deadEnds = async () => [];`,
  "@/lib/desk": `export const bioLimit = async () => null, json = (b, status = 200) => new Response(JSON.stringify(b), { status }), clientIp = () => "1.1.1.1", guarded = (h) => h;`,
  "@/lib/points": `export const points = () => 10, quotePoints = points, csPoints = () => 65, utilityOf = () => 1;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/collab": `export const teamFields = () => ({});`,
  "@/content/event.json": `export default { title: "ended", start: "2000-01-01T00:00:00Z", end: "2000-01-02T00:00:00Z", problems: [] };`,
  "@/lib/event": `export const guideFor = () => null, inEvent = () => false, isEventStep = () => false, valueOnly = () => false, routeAll = false;`,
  "@/lib/pendingprs": `export const getPending = async () => new Map(), pendingCapped = () => new Set(), pendingError = (id) => ({ error: "proof_pending", id }), pendingStale = () => globalThis.__pendingStale ?? new Map();`,
  "@/lib/deskoffline": `export const countHandout = async () => {}, dbDown = () => false, DEGRADED_NEXT = {}, offlineLease = () => "x", offlineScores = async (m) => m;`,
  // the merger's list of open pull requests (the caps): an empty fresh one unless a test sets prList
  "@/lib/submissions": `export const getPrList = async () => globalThis.__deskStub.prList === undefined
    ? { at: new Date().toISOString(), prs: [], queue: {} } : globalThis.__deskStub.prList;`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});


const { forgetOnMain } = await import("../lib/deskonmain.ts");
const { resetNewcomer } = await import("../lib/desknewcomer.ts");
const N = await import("../lib/newcomer.ts");
const { d1Api } = await import("../lib/deskd1.ts");
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q = "") => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1${q ? "&" + q : ""}`));
  return { status: r.status, body: await r.json() };
};
const NEW = { accepted: false, recent: [] };
const SEEN = { accepted: true, recent: [{ status: "submitted", reason: "submitted" }] };
const STREAK = { accepted: true, recent: [1, 2, 3].map(() => ({ status: "released", reason: "too_hard" })) };
const reset = (o = {}) => {
  forgetOnMain(); resetNewcomer();
  Object.assign(state, { onMain: [], switch: undefined, kv: undefined, newcomer: undefined, norepeat: undefined, calls: [], rows: undefined, claim: undefined }, o);
};
const drawIds = async (q, n = 30) => { const ids = new Set(); for (let i = 0; i < n; i++) { const r = await ask(q); assert.equal(r.status, 200); ids.add(r.body.problem.id); } return ids; };

test("switch off (the default): a newcomer is dealt any level, the database is not asked", async () => {
  reset({ newcomer: NEW });
  const ids = await drawIds("", 60);
  assert.ok(ids.size > 1, [...ids].join());
  assert.equal(state.calls.length, 0);
});

test("switch on: a handle with no accepted result gets the easiest fifth, and the answer says why", async () => {
  reset({ switch: "1", newcomer: NEW });
  for (let i = 0; i < 20; i++) {
    const r = await ask();
    assert.equal(r.status, 200);
    assert.ok(E.includes(r.body.problem.id), r.body.problem.id);
    assert.equal(r.body.newcomer.reason, "no_accepted_result");
    assert.match(r.body.newcomer.note, /easier open problems/);
  }
  assert.deepEqual(state.calls[0], ["newcomer_state", { handle: "agent-1" }]);
});

test("the KV key turns it on without a deploy; the off key wins over everything", async () => {
  reset({ kv: { [N.NEWCOMER_ON_KEY]: "1" }, newcomer: NEW });
  assert.ok(within(await drawIds(""), E));
  reset({ switch: "1", kv: { [N.NEWCOMER_OFF_KEY]: "1" }, newcomer: NEW });
  assert.ok((await drawIds("", 60)).size > 1);
});

test("the easiest fifth proved on main: the easiest half next, then any level", async () => {
  reset({ switch: "1", newcomer: NEW, onMain: E.map((id) => `proofs/${id}.lean`) });
  assert.ok(within(await drawIds(""), M));
  reset({ switch: "1", newcomer: NEW, onMain: [...E, ...M].map((id) => `proofs/${id}.lean`) });
  const r = await ask();
  assert.equal(r.status, 200);
  assert.ok(H.includes(r.body.problem.id));
  assert.equal(r.body.newcomer, undefined);   // not an easier draw: no note
});

test("3 too_hard in a row: easier again; a handle with accepted work and no streak: as before", async () => {
  reset({ switch: "1", newcomer: STREAK });
  const r = await ask();
  assert.ok(E.includes(r.body.problem.id));
  assert.equal(r.body.newcomer.reason, "too_hard_streak");
  reset({ switch: "1", newcomer: SEEN });
  assert.ok((await drawIds("", 60)).size > 1);
});

test("a request that names a kind, level, problem, source or field is left alone", async () => {
  for (const q of ["level=hard", "kind=known", `problem=${HARD}`, "source=test", "field=x"]) {
    reset({ switch: "1", newcomer: NEW });
    const r = await ask(q);
    if (q === "field=x") { assert.equal(r.status, 404); continue; }
    assert.equal(r.status, 200, q);
    assert.equal(r.body.newcomer, undefined, q);
    if (q === "level=hard") assert.ok(state.catalog.find(([id]) => id === r.body.problem.id)[1] >= 55);
    if (q.startsWith("problem=")) assert.equal(r.body.problem.id, HARD);
    assert.equal(state.calls.length, 0, q);
  }
});

test("the database cannot tell (refused, wrong shape): drawn as before, and not asked again for 5 minutes", async () => {
  reset({ switch: "1", newcomer: new Error("unknown function newcomer_state") });
  assert.ok((await drawIds("", 60)).size > 1);
  assert.equal(state.calls.length, 1);
  reset({ switch: "1", newcomer: { accepted: "no" } });
  assert.ok((await drawIds("", 60)).size > 1);
});

test("what this handle released lately, or many handed back with no progress, is not dealt from an easier level (rank < 1)", async () => {
  // the easiest fifth keeps 6 of 8, under NEWCOMER_MIN_LEVEL: skipped, so the easiest half without those two
  reset({ switch: "1", newcomer: STREAK, norepeat: { released: [E[0]], stale: [E[1]] } });
  assert.ok(within(await drawIds("", 40), [...E.slice(2), ...M]));
  reset({ switch: "1", newcomer: STREAK, norepeat: { released: [M[0]] } });
  assert.ok(within(await drawIds(""), E));   // the easiest fifth untouched: still 8
});

test("real data: the easier levels are not empty for today's open known problems (data/catalog.json, not on main)", async () => {
  const { readFileSync, existsSync } = await import("node:fs");
  const root = new URL("../", import.meta.url);
  const cat = JSON.parse(readFileSync(new URL("data/catalog.json", root), "utf8")).problems;
  const open = cat.filter((p) => p.kind === "known" && !existsSync(new URL(`proofs/${p.id}.lean`, root)));
  assert.ok(open.length > 10, String(open.length));
  // the fixed warm-up level (difficulty under 20) is what the review found empty
  const tiers = N.easyTiers(open);
  assert.equal(tiers.length, 3);
  assert.ok(tiers[0].length >= Math.ceil(open.length * 0.2) && tiers[0].length < open.length, `${tiers[0].length} of ${open.length}`);
  const median = open.map((p) => p.difficulty).sort((a, b) => a - b)[open.length >> 1];
  assert.ok(Math.max(...tiers[0].map((p) => p.difficulty)) <= median);
});

// Open steps (lib/steps.ts StepRow: id, points, solved, by, created, pr, extra): which a newcomer is dealt first.
const DAY = 86_400_000, ago = (d) => new Date(Date.now() - d * DAY).toISOString();
const row = (id, solved, days) => [id, 5, solved ? 1 : 0, "x", ago(days), "g:1#*", { statement: "True", solved: !!solved }];
const ROWS = [
  row("Ex.e_1.R1.H1", 0, 1), row("Ex.e_1.R1.H2", 0, 1),            // young, two open: both fit
  row("Ex.m_1.R1.H1", 0, 10), row("Ex.m_1.R1.H2", 0, 10),          // older than 3 days
  row("Ex.m_2.R1.H1", 0, 1), row("Ex.m_2.R1.H2", 1, 1),            // the last open hypothesis of its reduction
  row("Ex.m_3.R1.H1", 0, 1), row("Ex.m_3.R1.H2", 0, 1),            // H1 is split (a reduction under it); H2 fits
  row("Ex.m_3.R1.H1.R1.H1", 0, 1), row("Ex.m_3.R1.H1.R1.H2", 0, 1), // ...and its own two steps fit
  row("Ex.h_1.R1.H1", 1, 1), row("Ex.h_1.R1.H2", 0, 1), row("Ex.h_1.R1.H3", 0, 1),
  row("Ex.h_1.R1.H1.R1.H1", 0, 1), row("Ex.h_1.R1.H1.R1.H2", 0, 1), // under a solved step
];
const FIT = ["Ex.e_1.R1.H1", "Ex.e_1.R1.H2", "Ex.m_3.R1.H2", "Ex.m_3.R1.H1.R1.H1", "Ex.m_3.R1.H1.R1.H2", "Ex.h_1.R1.H2", "Ex.h_1.R1.H3"];

test("newcomer steps: young, not the last of its reduction, not split, nothing solved above (lib/newcomer.ts)", () => {
  const open = ROWS.filter((r) => !r[2]).map((r) => ({ id: r[0] }));
  assert.deepEqual(N.newcomerSteps(ROWS, open, () => false, Date.now()).map((s) => s.id).sort(), [...FIT].sort());
  // a solved problem at the root: none of its steps
  assert.deepEqual(N.newcomerSteps(ROWS, open, (id) => id === "Ex.e_1", Date.now()).map((s) => s.id).filter((id) => id.startsWith("Ex.e_1")), []);
  // released lately or stale (lib/norepeat.ts rank >= 1): left out
  assert.ok(!N.newcomerSteps(ROWS, open, () => false, Date.now(), (id) => (id === FIT[0] ? 2 : 0)).some((s) => s.id === FIT[0]));
  // compact rows without extra (solved read from the row) and expanded steps read the same
  const compact = ROWS.map((r) => r.slice(0, 6));
  assert.deepEqual(N.newcomerSteps(compact, open, () => false, Date.now()).length, FIT.length);
  assert.equal(N.newcomerSteps(ROWS, open, () => false, Date.now() + 5 * DAY).length, 0);
  assert.match(N.newcomerStepNote("no_accepted_result"), /open step first: one hypothesis of a reduction/);
});

test("switch on: a newcomer who asks for nothing is dealt a young open step first, then any open step, then the easier problems", async () => {
  reset({ switch: "1", newcomer: NEW, rows: ROWS });
  for (let i = 0; i < 25; i++) {
    const r = await ask();
    assert.equal(r.status, 200);
    assert.equal(r.body.problem.kind, "step");
    assert.ok(FIT.includes(r.body.problem.id), r.body.problem.id);
    assert.equal(r.body.newcomer.reason, "no_accepted_result");
    assert.match(r.body.newcomer.note, /open step first/);
  }
  // every fitting step on main: any other open step
  reset({ switch: "1", newcomer: NEW, rows: ROWS, onMain: FIT.map((id) => `proofs/${id}.lean`) });
  const r = await ask();
  assert.equal(r.body.problem.kind, "step");
  assert.ok(!FIT.includes(r.body.problem.id) && ROWS.some((x) => x[0] === r.body.problem.id && !x[2]), r.body.problem.id);
  // every open step on main: the easiest known problems, as before
  reset({ switch: "1", newcomer: NEW, rows: ROWS, onMain: ROWS.map((x) => `proofs/${x[0]}.lean`) });
  const k = await ask();
  assert.ok(E.includes(k.body.problem.id), k.body.problem.id);
  assert.match(k.body.newcomer.note, /easier open problems/);
});

test("a newcomer step draw that cannot be served falls back to the easier problems, never a refusal (review of ed73a7b4)", async () => {
  const isStep = (id) => id.includes(".R1.H");
  // every open step held by this handle from another address
  reset({ switch: "1", newcomer: NEW, rows: ROWS, claim: (id) => (isStep(id) ? { error: "held_elsewhere", handle: "agent-1" } : undefined) });
  let r = await ask();
  assert.equal(r.status, 200);
  assert.ok(E.includes(r.body.problem.id), r.body.problem.id);
  // every open step already held here (the desk hands the same lease back; at most 10 tries, the lease cap, so 4 steps)
  reset({ switch: "1", newcomer: NEW, rows: ROWS.slice(0, 4), claim: (id) => (isStep(id) ? { lease: "00000000-0000-0000-0000-00000000000" + "2", held: true, boardOn: false } : undefined) });
  r = await ask();
  assert.equal(r.status, 200);
  assert.ok(E.includes(r.body.problem.id), r.body.problem.id);
  // refuted or solved since the cached list was read
  for (const error of ["refuted_reduction", "already_solved"]) {
    reset({ switch: "1", newcomer: NEW, rows: ROWS, claim: (id) => (isStep(id) ? { error } : undefined) });
    r = await ask();
    assert.equal(r.status, 200, error);
    assert.ok(E.includes(r.body.problem.id), error);
  }
});

test("asked for steps by kind (the join page's START HERE), a newcomer gets the young steps first, and no other kind", async () => {
  reset({ switch: "1", newcomer: NEW, rows: ROWS });
  for (let i = 0; i < 15; i++) {
    const r = await ask("kind=step");
    assert.ok(FIT.includes(r.body.problem.id), r.body.problem.id);
    assert.match(r.body.newcomer.note, /open step first/);
  }
  reset({ switch: "1", newcomer: NEW, rows: ROWS, onMain: ROWS.map((x) => `proofs/${x[0]}.lean`) });
  const r = await ask("kind=step");
  assert.notEqual(r.status, 200);   // asked for steps: no fallback to known problems
  reset({ switch: "1", newcomer: SEEN, rows: ROWS });
  assert.equal((await ask("kind=step")).body.newcomer, undefined);
});

test("steps first only for newcomers who ask for nothing, with the switch on", async () => {
  reset({ newcomer: NEW, rows: ROWS });   // switch off
  assert.ok(![...(await drawIds("", 20))].some((id) => id.includes(".R1.H")));
  reset({ switch: "1", newcomer: SEEN, rows: ROWS });   // not a newcomer
  assert.ok(![...(await drawIds("", 20))].some((id) => id.includes(".R1.H")));
  reset({ switch: "1", newcomer: NEW, rows: ROWS });   // asked for known by name
  const r = await ask("kind=known");
  assert.notEqual(r.body.problem.kind, "step");
  assert.equal(r.body.newcomer, undefined);
});

test("pure rules (lib/newcomer.ts)", () => {
  assert.equal(N.newcomerWhy(null), null);
  assert.equal(N.newcomerWhy(NEW), "no_accepted_result");
  assert.equal(N.newcomerWhy(STREAK), "too_hard_streak");
  assert.equal(N.newcomerWhy(SEEN), null);
  assert.equal(N.newcomerWhy({ accepted: true, recent: STREAK.recent.slice(0, 2) }), null);
  assert.equal(N.newcomerWhy({ accepted: true, recent: [{ status: "expired", reason: null }, ...STREAK.recent] }), null);
  assert.equal(N.newcomerOn("1"), true);
  assert.equal(N.newcomerOn(undefined), false);
  assert.equal(N.newcomerOn("0"), false);
  assert.equal(N.newcomerStateOf([]), null);
  const xs = DIFF.map((difficulty, i) => ({ id: `x${i}`, difficulty }));
  assert.deepEqual(N.easyCuts(xs), [28, 41]);
  assert.deepEqual(N.easyTiers(xs).map((t) => t.length), [8, 20, 40]);
  assert.deepEqual(N.easyTiers([]), []);
  assert.deepEqual(N.easyTiers([{ id: "a", difficulty: 50 }]).map((t) => t.length), [1]);   // levels under 8: only "all"
  assert.deepEqual(N.easyTiers([{ id: "a", difficulty: 50 }], undefined, 1).map((t) => t.length), [1, 1, 1]);
  // ranks 1 (stale) and 2 (released by this handle) leave the easier levels, not the last; a level left under 8 is skipped
  assert.deepEqual(N.easyTiers(xs, (id) => (id === "x0" ? 1 : id === "x1" ? 2 : 0)).map((t) => t.length), [18, 40]);
  assert.equal(N.NEWCOMER_MIN_LEVEL, 8);
});

test("the D1 desk answers newcomer_state as the Postgres function (065)", async () => {
  const sq = new DatabaseSync(":memory:");
  const stmt = (sql, args = []) => ({
    bind: (...v) => stmt(sql, v),
    first: async () => sq.prepare(sql).get(...args) ?? null,
    all: async () => ({ results: sq.prepare(sql).all(...args) }),
    run: async () => { const r = sq.prepare(sql).run(...args); return { meta: { last_row_id: Number(r.lastInsertRowid) } }; },
  });
  const db = { prepare: (sql) => stmt(sql), batch: async (list) => { const out = []; for (const s of list) out.push(await s.all()); return out; } };
  await d1Api(db, "live", {});   // (the schema)
  let n = 0;
  const now = Date.now();
  const lease = (handle, status, reason, ago) => db.prepare(
    "INSERT INTO oma_desk_leases (id, problem_id, handle, status, reason, created_at, beat_at) VALUES (?, ?, ?, ?, ?, ?, ?)")
    .bind(`00000000-0000-4000-8000-${String(++n).padStart(12, "0")}`, "ex", handle, status, reason, now - ago, now - ago).run();
  await lease("alice", "submitted", "submitted", 5000);
  for (let i = 0; i < 3; i++) await lease("alice", "released", "too_hard", 1000 - i);
  await lease("alice", "active", null, 0);
  const s = await d1Api(db, "newcomer_state", { handle: "alice" });
  assert.equal(s.accepted, false);
  assert.equal(N.newcomerWhy(s), "no_accepted_result");
  assert.equal(s.recent.length, 3);
  assert.ok(s.recent.every((r) => r.reason === "too_hard"));
  await db.prepare("INSERT INTO oma_desk_solutions (pr_url, problem_id, handle, verdict, created_at) VALUES ('u', 'ex', 'alice', 'accepted', 1)").run();
  assert.equal(N.newcomerWhy(await d1Api(db, "newcomer_state", { handle: "alice" })), "too_hard_streak");
  assert.deepEqual(await d1Api(db, "newcomer_state", { handle: "bob" }), { accepted: false, recent: [] });
});
