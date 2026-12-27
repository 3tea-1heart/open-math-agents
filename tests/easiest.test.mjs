// The honest "easiest" order (lib/easiestcore.ts, switch SEARCH_EASIEST_HONEST in lib/easiest.ts). Pure functions, no network.
// Run: node --experimental-strip-types --no-warnings --test tests/easiest.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";

const E = await import("../lib/easiestcore.ts");
const p = (id, kind, difficulty, level = difficulty) => ({ id, kind, difficulty, level });

test("warm-ups, then known results, then open problems, then those without a Lean statement; each by difficulty, level, id", () => {
  const list = [p("open-5", "open", 5), p("unf-1", "unformalized", 1), p("known-60", "known", 60), p("warm-30", "warmup", 30), p("known-20", "known", 20),
    p("open-5b", "open", 5, 3), p("open-5a", "open", 5, 3), p("warm-10", "warmup", 10)];
  assert.deepEqual(list.slice().sort(E.honestEasiest).map((x) => x.id),
    ["warm-10", "warm-30", "known-20", "known-60", "open-5a", "open-5b", "open-5", "unf-1"]);
});

test("the old order (the level alone) put an open problem estimated 5/100 ahead of a known result: the honest one does not", () => {
  const open = p("open-easy", "open", 5), known = p("known", "known", 37);
  const old = (a, b) => a.level - b.level || a.difficulty - b.difficulty || a.id.localeCompare(b.id);
  assert.equal([known, open].sort(old)[0].id, "open-easy");
  assert.equal([open, known].sort(E.honestEasiest)[0].id, "known");
});

test("the stale problems go after all the others, each part in its order; without any, the list itself comes back", () => {
  const list = [p("a", "known", 1), p("b", "known", 2), p("c", "open", 3), p("d", "open", 4)];
  assert.deepEqual(E.staleLast(list, new Set(["a", "c"])).map((x) => x.id), ["b", "d", "a", "c"]);
  assert.deepEqual(list.map((x) => x.id), ["a", "b", "c", "d"]); // not changed
  assert.equal(E.staleLast(list, null), list);
  assert.equal(E.staleLast(list, new Set()), list);
  assert.equal(E.staleLast(list, new Set(["zz"])), list);
});

test("a list kept in memory keeps its answer while the list and the stale set are the same", () => {
  const list = [p("a", "known", 1), p("b", "known", 2)];
  const s1 = new Set(["a"]), s2 = new Set(["b"]);
  const x = E.staleLastKept(list, s1);
  assert.deepEqual(x.map((q) => q.id), ["b", "a"]);
  assert.equal(E.staleLastKept(list, s1), x);
  assert.deepEqual(E.staleLastKept(list, s2).map((q) => q.id), ["a", "b"]);
  assert.equal(E.staleLastKept(list, null), list);
});

test("the switch is on only for \"1\", and ships off", () => {
  assert.deepEqual(["1", "0", "", undefined, 1, "true"].map(E.honestOn), [true, false, false, false, false, false]);
  assert.match(readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8"), /SEARCH_EASIEST_HONEST: bindings\.text\("0"\)/);
});

test("the difficulty and the points are not touched: the order is all that changes", () => {
  for (const f of ["lib/easiestcore.ts", "lib/easiest.ts"]) {
    const src = readFileSync(new URL(`../${f}`, import.meta.url), "utf8").replace(/\/\*[\s\S]*?\*\/|\/\/.*$/gm, "");
    assert.doesNotMatch(src, /\.(difficulty|level|points)\s*=[^=]/, f);
  }
});
