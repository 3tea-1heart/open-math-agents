// The merged reduction file a step's page needs (lib/stepinfo.ts reductionFile): GitHub limits anonymous reads of a busy
// repository (429), so a file once read is used for six hours, and a day longer while GitHub refuses it.
// Run: node --experimental-strip-types --no-warnings --test tests/stepinfo-redfile.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";
import { readFileSync } from "node:fs";

const STUBS = {
  "cloudflare:workers": "export const env = {}; export function waitUntil(p) { globalThis.__later.push(p.catch(() => {})); }",
  "server-only": "",
  "@/lib/auditstatic": "export const reductionHypotheses = () => ['h1', 'h2'];",
  "@/lib/catalog": "export const getProblem = (id) => (id === 'Demo.one' ? { id } : null), getFull = async (id) => getProblem(id), resolveId = () => null, settledEntry = () => null, prizeOf = () => null, META = {}, skeleton = () => '', reductionSkeleton = skeleton, proofPath = skeleton;",
  "@/lib/db": `const own = (id) => (globalThis.__steps ?? []).filter((s) => s.id === id || s.id.startsWith(id + ".R"));
    export const getSteps = async (id) => (globalThis.__steps ? own(id) : []), getStepsNearOrNull = async () => globalThis.__steps, getStepTree = async (id) => ({ steps: own(id), statements: true });
    export const getLiveMap = async () => new Map(), getStatsSolvedNear = async () => [], getSolvedNearKept = async () => ({ rows: globalThis.__rows ?? [], at: null, unread: false }), olderOf = () => null, solvedAsOf = () => null;`,
  "@/lib/points": "export const points = () => 108;",
  "@/lib/site": "export const REPO = 'o/r'; export const REPO_URL = 'https://github.com/o/r'; export const decodeParam = decodeURIComponent;",
  "@/lib/flags": "export const TRIED_ENABLED = false;",
  "@/lib/onmainset": "export const provedOnMain = async () => globalThis.__onMain ?? null;",
  "next/server": "export const NextResponse = Response;",
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (specifier.startsWith("@/")) return next(new URL(`../${specifier.slice(2)}.ts`, import.meta.url).href, context);
    return next(specifier, context);
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { format: "module", source: STUBS[url.slice(5)], shortCircuit: true };
    return next(url, context);
  },
});

globalThis.__later = [];
let now = Date.parse("2026-12-22T12:00:00Z"), status = 200, reads = 0;
Date.now = () => now;
globalThis.fetch = async () => { reads++; return new Response(status === 200 ? "namespace X" : "no", { status }); };
const { reductionFile, findStep } = await import("../lib/stepinfo.ts");
const HOUR = 3600_000;

test("a file once read is not asked for again for six hours", async () => {
  assert.deepEqual(await reductionFile("p.R1"), { ok: true, src: "namespace X" });
  now += 5.9 * HOUR;
  assert.equal((await reductionFile("p.R1")).ok, true);
  assert.equal(reads, 1);
});

test("GitHub answers 429 after that: the copy still answers, for a day", async () => {
  status = 429;
  now += 1 * HOUR;
  assert.deepEqual(await reductionFile("p.R1"), { ok: true, src: "namespace X" });
  await Promise.all(globalThis.__later);
  assert.equal(reads, 2);
  now += 24 * HOUR;
  assert.deepEqual(await reductionFile("p.R1"), { ok: false, missing: false });
});

test("a 404 or a 429 is not kept", async () => {
  status = 404;
  assert.deepEqual(await reductionFile("q.R1"), { ok: false, missing: true });
  status = 429;
  assert.deepEqual(await reductionFile("q.R1"), { ok: false, missing: false });
  status = 200;
  assert.equal((await reductionFile("q.R1")).ok, true);
});

// The desk registers the first three splits of a problem or step. A later one stays on main: its steps were shown here as open, with the
// points of the whole problem (CollatzConjecture.collatz_conjecture.R19.H2, 29 Dec), while the desk had no such step.
const { GET } = await import("../app/api/problems/[id]/route.ts");
const step = (id, o = {}) => ({ id, parent: id.replace(/\.R\d+\.H\d$/, ""), reduction: id.replace(/\.H\d$/, ""), k: 1, statement: "True", module: "M", points: 36, created_at: "t", solved: false, refuted: false, blocked: false, reduction_pr: "#1", reduction_by: "x", ...o });
const splits = (of, ...ns) => ns.flatMap((n) => [step(`${of}.R${n}.H1`), step(`${of}.R${n}.H2`)]);
const api = async (id) => { now += 400_000; const r = await GET(new Request(`https://example.invalid/api/problems/${id}`), { params: Promise.resolve({ id }) }); return r.json(); };

test("a step of a fourth or later split: said, its points not shown, no skeleton; nothing else about it is hidden", async () => {
  status = 200;
  globalThis.__steps = splits("Demo.one", 1, 2, 3);
  for (const id of ["Demo.one.R19.H2", "Demo.one.R19.H2.R1.H1"]) {
    const f = await findStep(id);
    assert.deepEqual([f.source, f.step.points, f.unregistered.reduction, f.unregistered.of], ["file", 108, "Demo.one.R19", "Demo.one"]);
    const b = await api(id);
    assert.deepEqual([b.id, b.points, b.solved, b.skeleton, b.disproofSkeleton, b.reductionSkeleton], [id, null, false, null, null, null]);
    assert.match(b.unregistered.text, /already has 3 others: the steps of Demo\.one\.R19 are not handed out, and a proof of one may earn no points\.$/);
    assert.match(b.unregistered.stop, /pick another problem/);
    assert.ok(b.statement && b.reduction_pr);
  }
});

test("a split among the first three merged whose credit call was lost: the ledger pays it, so nothing says that it earns nothing", async () => {
  globalThis.__steps = splits("Demo.one", 1, 3, 4);   // (R1 to R4 merged in order, the call of R2 lost: the database kept R1, R3 and R4)
  const f = await findStep("Demo.one.R2.H1"), b = await api("Demo.one.R2.H1");
  assert.deepEqual([f.unregistered.reduction, f.step.points], ["Demo.one.R2", 108]);
  assert.equal(b.points, null);
  assert.match(b.unregistered.text, /may earn no points/);
  assert.doesNotMatch(JSON.stringify(b), /"points":0|and earn no points|earns no/);
});

test("a step with a solution, or settled on main, answers exactly as without the mark", async () => {
  const id = "Demo.one.R2.H1", list = splits("Demo.one", 1, 3, 4);
  const both = async () => { const out = []; for (const steps of [list, null]) { globalThis.__steps = steps; out.push(await api(id)); } return out; };
  try {
    globalThis.__rows = [{ problem_id: id, handle: "a", polarity: "proof", pr_url: "#2", points: 54, created_at: "t" }];
    const [solved, plain] = await both();
    assert.deepEqual(solved, plain);
    assert.deepEqual([solved.points, solved.solution.points, solved.unregistered], [108, 54, undefined]);
    assert.match(solved.skeleton, /OMA\.solution/);
    globalThis.__rows = undefined; globalThis.__onMain = id;
    const [settled, before] = await both();
    assert.deepEqual(settled, before);
    assert.deepEqual([settled.points, settled.settledOnMain.by, settled.unregistered], [108, id, undefined]);
  } finally { globalThis.__rows = globalThis.__onMain = undefined; }
});

test("every registered step is shown as before, whatever its split's number and however many there are", async () => {
  for (const list of [splits("Demo.one", 1, 2, 3), splits("Demo.one", 2, 7, 19), splits("Demo.one", 1, 2, 3, 4, 19), [...splits("Demo.one", 1, 2, 3), ...splits("Demo.one.R19.H2", 1)]]) {
    globalThis.__steps = list;
    for (const s of list) {
      assert.equal((await findStep(s.id)).unregistered, undefined, s.id);
      const b = await api(s.id);
      assert.deepEqual([b.points, b.unregistered], [36, undefined], s.id);
      assert.match(b.skeleton, /OMA\.solution/);
    }
  }
});

test("a step that may still be registered, or a list that cannot be read: as before", async () => {
  for (const list of [splits("Demo.one", 1, 2), [], null]) {
    globalThis.__steps = list;
    const f = await findStep("Demo.one.R19.H2");
    assert.deepEqual([f.source, f.step.points, f.unregistered], ["file", 108, undefined]);
    const b = await api("Demo.one.R19.H2");
    assert.deepEqual([b.points, b.unregistered], [108, undefined]);
    assert.match(b.skeleton, /OMA\.solution/);
  }
});

test("its page: the reason, no points and no invitation", () => {
  const page = readFileSync(new URL("../app/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /const late = !solution && !blocked && !gone && !onMain && found/, "a solved or settled step's page is as before");
  assert.match(page, /const actionable = [^;\n]* && !late;/);
  assert.equal(page.split("{!unformal && !late && <").length, 3, "the badge and the line of Details");
  assert.match(page, /<b>Not on the desk\.<\/b> \{late\.text\}/);
});
