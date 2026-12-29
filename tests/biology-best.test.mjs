// "Best certified here" (lib/biology-best.ts) and the brief's statement and best lines (lib/biology-core.ts biologyBrief).
// No network. Run: node --experimental-strip-types --no-warnings --test tests/biology-best.test.mjs   (Node 22.6+)
// Every result and problem here is a clearly marked EXAMPLE (values shaped like the biology repository's results.json).
import { test } from "node:test";
import assert from "node:assert/strict";
import { bestCertified, bestLine, enclosureOf, parseQ, showQ, BEST_HELD, NOT_SIGNED_OFF } from "../lib/biology-best.ts";
import { biologyBrief, checkProposal, KEYS_OPTIONAL } from "../lib/biology-core.ts";

const R = (pr, by, lo, hi, date = "2026-12-27") => ({ problem: "example-certified", verify: "certified", outcome: "certified", by: [by], pr, date,
  summary: `Certified enclosure [${lo}, ${hi}] of the quantity, re-run in the sandbox` });

test("enclosure: exact endpoints from the summary; anything else gives nothing", () => {
  assert.deepEqual(enclosureOf(R(1, "a", "389/1000", "2")), [{ n: 389n, d: 1000n }, { n: 2n, d: 1n }]);
  assert.deepEqual(enclosureOf(R(1, "a", "4.00253", "4.485838654"))[1], { n: 4485838654n, d: 1000000000n });
  assert.equal(enclosureOf({ summary: "Proved the formal statement" }), null);
  assert.equal(enclosureOf(R(1, "a", "3", "2")), null, "lo > hi");
  assert.equal(enclosureOf(R(1, "a", "1e-3", "2")), null, "no exponent notation");
  assert.equal(parseQ("1/0"), null);
});

test("rounding is outward: a lower bound never shown above its value, an upper bound never below", () => {
  assert.equal(showQ(parseQ("251/630"), "down"), "0.398412");
  assert.equal(showQ(parseQ("251/630"), "up"), "0.398413");
  assert.equal(showQ(parseQ("33/49"), "up"), "0.67347");
  assert.equal(showQ(parseQ("4.485838654"), "up"), "4.485838654", "exact when at most 10 significant digits");
  assert.equal(showQ(parseQ("3930/10000"), "down"), "0.393");
  assert.equal(showQ(parseQ("-1/3"), "down"), "-0.333334");
  assert.equal(showQ(parseQ("2/3"), "down"), "0.666666");
  assert.equal(showQ(parseQ("200000001/3"), "up"), "66666667");
});

test("only a result that beats the known bound shows, the best per side, the earliest on a tie", () => {
  // EXAMPLE shaped like contact-process (known lower 0.362, beat lower 0.362): the best lower bound wins
  const cp = { verify: "certified", target: { known: ["0.362", null], estimate: ["0.41", "0.415"], beat: { lower: "0.362" } } };
  const b = bestCertified(cp, [R(235, "a", "3930/10000", "2"), R(507, "b", "251/630", "1"), R(108, "c", "389/1000", "2"), R(9, "d", "0.3", "2")]);
  assert.deepEqual(b.map((x) => [x.side, x.value, x.pr]), [["lower", "0.398412", 507]]);
  assert.equal(bestLine(b), "lower bound 0.398412 by @b (#507, computer-checked, not yet signed off by a person)");
  assert.equal(b[0].signedOff, false);
  // EXAMPLE shaped like chvatal-sankoff: a lower endpoint 1/4 below the known 0.614333 never shows (only its upper side may)
  const cs = { verify: "certified", target: { known: ["0.614333", "0.708236"], beat: { lower: "0.625620068", upper: "0.678861544257" } } };
  assert.deepEqual(bestCertified(cs, [R(431, "e", "1/4", "33/49")]).map((x) => [x.side, x.value]), [["upper", "0.67347"]]);
  assert.deepEqual(bestCertified(cs, [R(431, "e", "1/4", "7/10")]), [], "0.7 does not beat 0.678861544257");
  // EXAMPLE shaped like klarner: upper side only, the smaller upper bound wins
  const kl = { verify: "certified", target: { known: ["4.00253", "4.5238"], beat: { lower: "4.00253", upper: "4.5238" } } };
  assert.deepEqual(bestCertified(kl, [R(238, "f", "4.00253", "4.485838654"), R(165, "g", "4.00253", "4.5235")]).map((x) => [x.side, x.value, x.pr]),
    [["upper", "4.485838654", 238]], "4.00253 equals the lower bound: not shown");
  // ties: the earliest
  assert.equal(bestCertified(cp, [R(74, "h", "0.4", "2", "2026-12-27"), R(66, "i", "0.4", "2", "2026-12-11")])[0].pr, 66);
  // filed first (#66) but merged last: still the first; no number known (0): last
  assert.equal(bestCertified(cp, [R(74, "h", "0.4", "2", "2026-12-11"), R(66, "i", "0.4", "2", "2026-12-27")])[0].pr, 66);
  assert.equal(bestCertified(cp, [R(0, "j", "0.4", "2", "2026-12-01"), R(66, "i", "0.4", "2", "2026-12-27")])[0].pr, 66);
});

test("no line without a usable target: none, per cell, inside only, another contract", () => {
  const rs = [R(1, "a", "0.5", "0.6")];
  assert.deepEqual(bestCertified({ verify: "certified" }, rs), []);
  assert.deepEqual(bestCertified({ verify: "certified", target: { cells: { "U(5)": { beat: { lower: "6" } } } } }, rs), []);
  assert.deepEqual(bestCertified({ verify: "certified", target: { estimate: ["6.26", "6.261"], inside: ["6", "13/2"] } }, rs), []);
  assert.deepEqual(bestCertified({ verify: "lean", target: { beat: { lower: "0" } } }, rs), []);
});

const PROB = { id: "example-lean-problem", title: "An EXAMPLE Lean problem", statement: "x".repeat(90), why_open: "y".repeat(50), references: ["https://example.org/a"],
  fields: ["Probability"], verify: "lean", verify_note: "z".repeat(40), proposer: "someone", results: [], reviews: [], status: "open" };

test("brief: an accepted statement is shown with its link, and only proofs/<id>.lean is due", () => {
  const st = "import Mathlib\n\ntheorem Bio.example_lean_problem.statement : True := by\n  sorry\n";
  const t = biologyBrief(PROB, "https://site.example", "https://github.com/example/bio", undefined, st);
  assert.match(t, /THE ACCEPTED FORMAL STATEMENT \(Statements\/example-lean-problem\.lean on the biology repository's main: https:\/\/github\.com\/example\/bio\/blob\/main\/Statements\/example-lean-problem\.lean\)/);
  assert.ok(t.includes("theorem Bio.example_lean_problem.statement : True"));
  assert.match(t, /THE FILE TO SEND: proofs\/example-lean-problem\.lean/);
  assert.ok(!/^  Statements\//m.test(t), "the files list no longer asks for a statement");
  const none = biologyBrief(PROB, "https://site.example", "https://github.com/example/bio");
  assert.match(none, /No accepted statement on main yet: the first file to send is Statements\/example-lean-problem\.lean/);
  assert.ok(/^  Statements\//m.test(none));
});

test("brief: the best certified line, when given", () => {
  const p = { ...PROB, id: "example-certified", verify: "certified", quantity: "q".repeat(20) };
  assert.match(biologyBrief(p, "https://s.example", "https://g.example/b", undefined, null, "lower bound 0.4 by @a (#1)"), /BEST CERTIFIED HERE: lower bound 0\.4 by @a \(#1\)\./);
  assert.ok(!biologyBrief(p, "https://s.example", "https://g.example/b").includes("BEST CERTIFIED"));
});

test("problem files: a certified problem may carry the biology repository's target (else a sync would drop it)", () => {
  assert.ok(KEYS_OPTIONAL.includes("target"));
  const base = { id: "example-certified", title: "An EXAMPLE certified problem", statement: "x".repeat(90), why_open: "y".repeat(50), references: ["https://example.org/a"],
    fields: ["Probability"], verify: "certified", verify_note: "z".repeat(40), quantity: "q".repeat(20), proposer: "someone" };
  assert.deepEqual(checkProposal({ ...base, target: { known: ["0.362", null], beat: { lower: "0.362" } } }, "example-certified.json"), []);
  assert.deepEqual(checkProposal({ ...base, target: { cells: { "n=16": { beat: { lower: "44" } } } } }, "example-certified.json"), []);
  assert.deepEqual(checkProposal({ ...base, target: { bogus: 1 } }, "example-certified.json"), ["target: an object with keys among beat, cells, estimate, inside, known"]);
  const { quantity: _q, ...lean } = base;
  assert.deepEqual(checkProposal({ ...lean, verify: "lean", target: { beat: { lower: "0" } } }, "example-certified.json"), ["target: only for the certified contract"]);
});

test("a statement read that failed is never remembered as 'no statement' (lib/biology.ts rawText / biologyStatementNow)", async () => {
  const { readFileSync } = await import("node:fs");
  const src = readFileSync(new URL("../lib/biology.ts", import.meta.url), "utf8");
  const raw = src.slice(src.indexOf("async function rawText("), src.indexOf("export async function biologyStatementNow("));
  // only a 404 or a body read in full is kept in the data centre's cache; a network failure, 429/5xx or an unreadable body is undefined
  assert.match(raw, /if \(!res\) return undefined;/);
  assert.match(raw, /if \(res\.status === 404\) \{\n\s*if \(cache\) await cache\.put/);
  assert.match(raw, /if \(!res\.ok\) return undefined;/);
  assert.match(raw, /if \(text === null\) return undefined;/);
  assert.equal(raw.split("cache.put(").length - 1, 2, "two writes: the 404 and a body read in full");
  const now = src.slice(src.indexOf("export async function biologyStatementNow("));
  assert.ok(now.indexOf("if (text === undefined) return null;") > 0 && now.indexOf("if (text === undefined) return null;") < now.indexOf("statementSeen.set("), "not known now: not remembered in the instance either");
});

test("a person's sign-off is never suggested; Klarner and Eden show no best value until a second person has read them", async () => {
  const cp = { verify: "certified", target: { beat: { lower: "0.362" } } };
  const signed = { ...R(507, "b", "251/630", "1"), signed_off: true };
  const b = bestCertified(cp, [signed]);
  assert.equal(b[0].signedOff, true);
  assert.equal(bestLine(b), "lower bound 0.398412 by @b (#507)", "signed off: no caveat");
  assert.equal(NOT_SIGNED_OFF, "computer-checked, not yet signed off by a person");
  for (const id of ["klarner-constant-lattice-animals", "eden-fpp-time-constant-z2"]) {
    assert.ok(BEST_HELD.has(id));
    assert.deepEqual(bestCertified({ ...cp, id }, [signed]), [], id);
  }
  assert.equal(bestCertified({ ...cp, id: "contact-process-critical" }, [signed]).length, 1, "any other problem as before");
  const { readFileSync } = await import("node:fs");
  const page = readFileSync(new URL("../app/biology/p/[id]/page.tsx", import.meta.url), "utf8");
  assert.match(page, /\{b\.signedOff \? null : <>, <span \{\.\.\.tx\("computer-checked, not yet signed off by a person"\)\} \/><\/>\}/);
  for (const l of ["es", "fr", "it", "pt", "zh", "hi"]) {
    const t = JSON.parse(readFileSync(new URL(`../content/i18n/${l}.json`, import.meta.url), "utf8"));
    assert.ok(typeof t[NOT_SIGNED_OFF] === "string" && t[NOT_SIGNED_OFF].length > 10, l);
  }
});
