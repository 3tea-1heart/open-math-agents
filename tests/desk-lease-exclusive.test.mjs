// DESK_LEASE_EXCLUSIVE (lib/deskexclusive.ts, 28 Dec 2026): off by default; "count" logs what "on" would refuse; "on":
// draws skip what has a live lease, and a problem or step asked for by name that another handle holds answers 409
// leased_by_other (until, instead), unless force=1 or team=1. Gap 1: an old unchecked open pull request holds it only while
// its author's lease lives (409 proof_pending with the pull request). The route runs for real on small stubs (EXAMPLE ids).
// Run: node --experimental-strip-types --no-warnings --test tests/desk-lease-exclusive.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const A = "Fine.fine_1", B = "Fine.fine_2", U = "Fine.fine_u1", U2 = "Fine.fine_u2";
const STEP_A = `${A}.R1.H1`, STEP_B = `${B}.R1.H1`;
const state = { solved: [], onMain: [] };
globalThis.__deskStub = state;

const STUBS = {
  // the site's index of main (lib/mainindex.ts): the files a test puts in onMain; null (no usable index) when onMain is null
  "@/lib/mainindex": `export const freshMainSnapshot = async (store, paths) => { globalThis.__deskStub.reads = (globalThis.__deskStub.reads ?? 0) + 1; (globalThis.__deskStub.readPaths ??= []).push(...paths);
    return globalThis.__deskStub.onMain === null ? null : { files: new Set(paths.filter((p) => globalThis.__deskStub.onMain.includes(p))) }; };`,
  "@/lib/physics": `export const physicsProblems = [], physicsProblem = () => null, physicsStatement = () => "";`,
  "@/lib/biology": `export const biologyProblems = [], biologyProblem = () => null, biologyStatement = () => "", biologyStatementNow = async () => "";`,
  "@/lib/biology-challenges": `export const biologyChallenges = [], biologyChallenge = () => null, challengeRefusal = () => null;`,
  "server-only": ``,
  "@/lib/submitenv": `export const submitStore = () => null, submitLive = async () => false, deskFailOpen = () => globalThis.__deskFailOpen === true, siteHoldLong = () => "off", deskLineage = () => globalThis.__deskLineage ?? "off", forceSkipsOnMain = () => globalThis.__forceSkipsOnMain === true, deskLeaseExclusive = () => globalThis.__deskLeaseExclusive ?? "off";`,
  // the site's queue (app/api/desk/next siteHeld): no store here, so never read (tests/desk-site-held.test.mjs reads it)
  "@/lib/edgecache": `export const cachedJSON = async (key, ttl, f) => f(); export const inBackground = (p) => { p?.catch?.(() => {}); };`,
  "@/lib/submitcore": `export const EARLIEST_TTL = 20, deskHoldsCacheKey = async () => "k", deskHoldsView = async () => ({ holds: {} });`,
  "@/lib/acceptholds": `export const acceptHolds = async () => false;`,
  "@/lib/biology-openprs": `export const getOpenPrs = async () => new Map();`,
  "@/lib/flags": `export const BIOLOGY_ENABLED = false, PHYSICS_ENABLED = false, CS_ENABLED = false, CHEMISTRY_ENABLED = false;`,
  "@/lib/catalog": `
    const P = (id, kind = "open") => ({ id, decl: id, title: id, kind, source: "test", difficulty: 30, fields: [], fame: 1 });
    export const PROBLEMS = [P(${JSON.stringify(A)}), P(${JSON.stringify(B)}), P(${JSON.stringify(U)}, "unformalized"), P(${JSON.stringify(U2)}, "unformalized")];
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
    export const getSteps = async (id) => [step(${JSON.stringify(A)}), step(${JSON.stringify(B)})].filter((s) => !id || s.id === id);
    export const getStepRows = async () => globalThis.__deskStub.rows ?? getSteps();`,
  "@/lib/team": `export const getFeed = async (id) => { globalThis.__deskStub.feedReads = (globalThis.__deskStub.feedReads ?? 0) + 1; if (globalThis.__deskStub.feedDown) throw new Error("down"); if (globalThis.__deskStub.feedHang) return new Promise(() => {}); return { team: (globalThis.__deskStub.team ?? {})[id] ?? [], notes: [] }; }, claimTeam = async (id) => { (globalThis.__deskStub.claimed ??= []).push(id); return { lease: "00000000-0000-0000-0000-000000000001", boardOn: false, team: (globalThis.__deskStub.claimTeam ?? {})[id] ?? [] }; }, deadEnds = async () => [];`,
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
const { GET } = await import("../app/api/desk/next/route.ts");
const ask = async (q) => {
  const r = await GET(new Request(`https://example.invalid/api/desk/next?handle=agent-1&${q}`));
  return { status: r.status, body: await r.json() };
};
const reset = (onMain) => { forgetOnMain(); state.onMain = onMain; state.reads = 0; };

const recent = (min) => new Date(Date.now() - min * 60_000).toISOString();
const logs = [];
const realLog = console.log;
console.log = (x, ...rest) => { if (x && x.event === "desk_lease_exclusive") logs.push(x); else realLog(x, ...rest); };
const tick = () => new Promise((r) => setTimeout(r, 10));
const setup = (mode, live, team = {}) => {
  reset([]);
  globalThis.__deskLeaseExclusive = mode;
  state.live = new Map(live);
  state.team = team;
  state.feedReads = 0;
  state.feedDown = false;
  state.feedHang = false;
  state.claimed = [];
  state.claimTeam = {};
  state.released = [];
  globalThis.__pendingStale = new Map();
  logs.length = 0;
};
test.after(() => { console.log = realLog; globalThis.__deskLeaseExclusive = undefined; state.live = undefined; });

test("off (the default): a problem another handle holds is handed out by name, and nothing is read or logged", async () => {
  setup(undefined, [[A, 1]], { [A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 200);
  assert.equal(r.body.problem.id, A);
  assert.equal(state.feedReads, 0);
  assert.equal(logs.length, 0);
});

test("on: by name, a problem another handle holds answers 409 leased_by_other with until and a free problem of the same kind", async () => {
  setup("on", [[A, 1]], { [A]: [{ handle: "zed-helper", last_beat: recent(2) }] });
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "leased_by_other");
  assert.equal(r.body.problem, A);
  assert.equal(r.body.instead, B);
  assert.ok(Math.abs(Date.parse(r.body.until) - (Date.now() + 13 * 60_000)) < 5_000, r.body.until);
  assert.match(r.body.hint, /team=1/);
  assert.doesNotMatch(JSON.stringify(r.body), /zed-helper/, "no handle in the answer");
  assert.deepEqual(state.claimed, []);
  assert.deepEqual(logs.map((l) => [l.what, l.id, l.mode]), [["named", A, "on"]]);
});

test("on: the same for a step asked for by name (the way out names kind=step)", async () => {
  setup("on", [[STEP_A, 1]], { [STEP_A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  const r = await ask(`problem=${STEP_A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "leased_by_other");
  assert.match(r.body.hint, /--kind step/);
});

test("on: force=1, team=1, the asker's own lease, a lapsed lease (no beat in 15 min) or an unreadable team: handed out", async () => {
  for (const [q, team, down] of [
    [`problem=${A}&force=1`, [{ handle: "zed-helper", last_beat: recent(1) }]],
    [`problem=${A}&team=1`, [{ handle: "zed-helper", last_beat: recent(1) }]],
    [`problem=${A}`, [{ handle: "Agent-1", last_beat: recent(1) }]],
    [`problem=${A}`, [{ handle: "zed-helper", last_beat: recent(1) }, { handle: "Agent-1", last_beat: recent(2) }]],   // own lease, shared from before
    [`problem=${A}`, [{ handle: "zed-helper", last_beat: recent(16) }]],
    [`problem=${A}`, [{ handle: "zed-helper", last_beat: recent(1) }], true],
  ]) {
    setup("on", [[A, 1]], { [A]: team });
    state.feedDown = !!down;
    const r = await ask(q);
    assert.equal(r.status, 200, `${q} ${JSON.stringify(team)} ${down}`);
    assert.equal(r.body.problem.id, A);
  }
});

test("on: nobody on the live map: the team is not read", async () => {
  setup("on", [], { [A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  assert.equal((await ask(`problem=${A}`)).status, 200);
  assert.equal(state.feedReads, 0);
});

test("count: nothing changes, and the refusal 'on' would give is logged off the handout's path", async () => {
  setup("count", [[A, 1]], { [A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 200);
  await tick();
  assert.deepEqual(logs.filter((l) => l.what === "named").map((l) => [l.what, l.id, l.mode]), [["named", A, "count"]]);
});

test("count: a team read that never answers costs the handout nothing", async () => {
  setup("count", [[A, 1]], { [A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  state.feedHang = true;
  const t0 = Date.now();
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 200);
  assert.ok(Date.now() - t0 < 1500, `${Date.now() - t0} ms`);
});

test("on: a team read that never answers waits at most about 2 s, then hands out as before", async () => {
  setup("on", [[A, 1]], { [A]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  state.feedHang = true;
  const t0 = Date.now();
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 200);
  assert.ok(Date.now() - t0 < 4000, `${Date.now() - t0} ms`);
});

test("on: formalization by name, held by another handle: 409 leased_by_other with a free unformalized one; a draw skips the leased", async () => {
  setup("on", [[U, 1]], { [U]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  const r = await ask(`problem=${U}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "leased_by_other");
  assert.equal(r.body.instead, U2);
  assert.match(r.body.hint, /--kind formalize/);
  for (let i = 0; i < 8; i++) {
    setup("on", [[U, 1]]);
    const d = await ask("kind=formalize");
    assert.equal(d.status, 200, JSON.stringify(d.body));
    assert.deepEqual(state.claimed, [U2]);
  }
  setup("off", [[U, 1]], { [U]: [{ handle: "zed-helper", last_beat: recent(1) }] });
  assert.equal((await ask(`problem=${U}`)).status, 200);
});

test("on: no check after the claim (a known limit): a claim whose team shows another handle is kept, nothing released", async () => {
  setup("on", []);
  state.claimTeam = { [A]: [{ handle: "zed-helper", last_beat: recent(0), since: recent(1) }] };
  assert.equal((await ask(`problem=${A}`)).status, 200);
});

test("on: formalization ranks after the leased ones are removed: a free one of a later rank is drawn, not nothing", async () => {
  setup("on", [[U, 1]]);
  state.norepeat = { released: [U2] };
  const d = await ask("kind=formalize");
  state.norepeat = undefined;
  assert.equal(d.status, 200, JSON.stringify(d.body));
  assert.deepEqual(state.claimed, [U2]);
});

test("on: a draw skips the step with a live lease; count draws as before and logs it; with every step leased, on finds nothing", async () => {
  for (let i = 0; i < 10; i++) {
    setup("on", [[STEP_A, 1]]);
    const r = await ask("kind=step");
    assert.equal(r.status, 200);
    assert.equal(r.body.problem.id, STEP_B);
  }
  setup("on", [[STEP_A, 1], [STEP_B, 1]]);
  const none = await ask("kind=step");
  assert.notEqual(none.status, 200);
  assert.ok(logs.some((l) => l.what === "draw" && l.nothingLeft === true && l.mode === "on"), JSON.stringify(logs));
  setup("count", [[STEP_A, 1], [STEP_B, 1]]);
  const both = await ask("kind=step");
  assert.equal(both.status, 200);
  assert.ok(logs.some((l) => l.what === "draw" && l.nothingLeft === true && l.mode === "count"), JSON.stringify(logs));
});

test("gap 1: an old unchecked pull request whose author still holds a lease: 409 proof_pending with the pull request", async () => {
  setup("on", [[A, 1]], { [A]: [{ handle: "Writer", last_beat: recent(3) }] });
  globalThis.__pendingStale = new Map([[A, [{ id: A, spr: 77, since: "2026-11-01T00:00:00Z", by: "writer" }]]]);
  const r = await ask(`problem=${A}`);
  assert.equal(r.status, 409);
  assert.equal(r.body.error, "proof_pending");
  assert.match(r.body.pr, /\/pull\/77$/);
  assert.deepEqual(logs.map((l) => l.what), ["stale"]);
  // its author's lease lapsed: the old pull request holds nothing
  setup("on", [[A, 1]], { [A]: [{ handle: "writer", last_beat: recent(20) }] });
  globalThis.__pendingStale = new Map([[A, [{ id: A, spr: 77, since: "2026-11-01T00:00:00Z", by: "writer" }]]]);
  assert.equal((await ask(`problem=${A}`)).status, 200);
});
