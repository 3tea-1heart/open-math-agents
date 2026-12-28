// The statement notice (lib/handoutstop.ts statementNotice, DESK_STATEMENT_NOTICE): a lease on a statement that is flagged,
// doubted or unread says so, before the work starts and on every beat; off, nothing. Problem ids are EXAMPLES.
// Run: node --experimental-strip-types --no-warnings --test tests/statement-notice.test.mjs   (Node 22.15+, module.registerHooks)
import assert from "node:assert/strict";
import { registerHooks } from "node:module";
import test from "node:test";

const LIST = { entries: { "Doubt.d_1": { kind: "doubt", sources: [] }, "Known.k_1": { kind: "known", sources: ["https://example.org"] }, "Doubt.d_1.R1.H1": { kind: "known", sources: [] } } };
registerHooks({
  resolve(spec, ctx, next) {
    if (spec === "@/data/settled_elsewhere/not_handed_out/list.json") return { url: "stub:list.json", format: "json", shortCircuit: true };
    return next(spec, ctx);
  },
  load(url, ctx, next) {
    if (url === "stub:list.json") return { format: "json", source: JSON.stringify(LIST), shortCircuit: true };
    return next(url, ctx);
  },
});
const hs = await import("../lib/handoutstop.ts");
const ids = ["Fine.f_1", "Unread.u_1", "Older.o_1", "Doubt.d_1"];
hs.setUnread("0120", (i) => ids[i]);

const none = () => null;
const flags = { "Flag.g_1": "under_review", "Gone.w_1": "withdrawn" };
const flag = (id) => flags[id] ?? null;
test("off: no notice, whatever the statement", () => {
  for (const id of [...ids, "Flag.g_1"]) assert.equal(hs.statementNotice(id, flag, false), null);
});
test("flagged in review: under_review, also when the stop list says nothing", () => {
  const n = hs.statementNotice("Fine.f_1", () => "under_review", true);
  assert.equal(n.kind, "under_review");
  assert.match(n.text, /may be held/);
  assert.match(n.text, /tools\/oma\.sh release Fine\.f_1 other/);
});
test("doubt from the stop list", () => assert.equal(hs.statementNotice("Doubt.d_1", none, true).kind, "doubt"));
test("unread with the pause off (digit 1 and 2 both count)", () => {
  assert.equal(process.env.DESK_PAUSE_UNREAD, undefined);
  assert.equal(hs.statementNotice("Unread.u_1", none, true).kind, "unread");
  assert.equal(hs.statementNotice("Older.o_1", none, true).kind, "unread");
});
test("a step inherits its problem's notice, nested too", () => {
  assert.equal(hs.statementNotice("Unread.u_1.R1.H2", none, true).kind, "unread");
  assert.equal(hs.statementNotice("Doubt.d_1.R2.H1.R1.H3", none, true).kind, "doubt");
  assert.equal(hs.statementNotice("Unread.u_1.R1.H2.R1.H1", none, true).kind, "unread");
});
test("a review flag anywhere up the lineage counts: root, intermediate step, the step itself", () => {
  assert.equal(hs.statementNotice("Flag.g_1.R1.H2.R3.H1", flag, true).kind, "under_review");
  const mid = (id) => (id === "Fine.f_1.R1.H2" ? "under_review" : null);
  assert.equal(hs.statementNotice("Fine.f_1.R1.H2.R1.H1", mid, true).kind, "under_review");
  assert.equal(hs.statementNotice("Fine.f_1", mid, true), null);
});
test("a step with its own stop of another kind keeps its problem's doubt", () => {
  assert.equal(hs.statementNotice("Doubt.d_1.R1.H1", none, true).kind, "doubt");
});
test("withdrawn has its own text", () => {
  const n = hs.statementNotice("Gone.w_1", flag, true);
  assert.equal(n.kind, "withdrawn");
  assert.doesNotMatch(n.text, /mis-stated/);
});
test("lineage lists the id, then each parent up to the root", () => {
  assert.deepEqual(hs.lineage("A.a_1.R1.H2.R3.H4"), ["A.a_1.R1.H2.R3.H4", "A.a_1.R1.H2", "A.a_1"]);
  assert.deepEqual(hs.lineage("A.a_1"), ["A.a_1"]);
});
test("a read statement, or a stop about an answer found elsewhere, gets none", () => {
  assert.equal(hs.statementNotice("Fine.f_1", none, true), null);
  assert.equal(hs.statementNotice("Known.k_1", none, true), null);
});
test("the switch reads DESK_STATEMENT_NOTICE", () => {
  delete process.env.DESK_STATEMENT_NOTICE;
  assert.equal(hs.statementNoticeOn(), false);
  process.env.DESK_STATEMENT_NOTICE = "1";
  assert.equal(hs.statementNoticeOn(), true);
  assert.equal(hs.statementNotice("Unread.u_1", none).kind, "unread");
  process.env.DESK_STATEMENT_NOTICE = "0";
  assert.equal(hs.statementNotice("Unread.u_1", none), null);
});
