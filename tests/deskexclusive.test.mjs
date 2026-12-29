// lib/deskexclusive.ts (DESK_LEASE_EXCLUSIVE, 28 Dec 2026): the draw wrapper and the live holders, alone.
// node --experimental-strip-types --no-warnings --test tests/deskexclusive.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { exclusiveDraw, exMode, leasedBody, liveOthers, LIVE_MS } from "../lib/deskexclusive.ts";

// a drawer like lib/deskonmain.ts drawer: each call the next candidate in a fixed order, never the same twice
const seq = (ids) => { const left = ids.map((id) => ({ id })); return (skip) => { while (left.length) { const c = left.shift(); if (!skip.has(c.id)) return c; } return null; }; };
const all = (d, skip = new Set()) => { const out = []; for (let c; (c = d(skip)); ) out.push(c.id); return out; };

test("exMode: only on and count switch anything", () => {
  assert.deepEqual(["on", " count ", "1", "", undefined, "ON"].map(exMode), ["on", "count", "off", "off", "off", "off"]);
});

test("off: the draw itself; count: the same order, each leased pick logged with nothingLeft; on: leased skipped", () => {
  const ids = ["a", "b", "c", "d"], leased = (id) => id === "a" || id === "c", cands = ids.map((id) => ({ id }));
  assert.deepEqual(all(exclusiveDraw(seq(ids), cands, leased, "off")), ids);
  const log = [];
  assert.deepEqual(all(exclusiveDraw(seq(ids), cands, leased, "count", undefined, (e) => log.push(e))), ids);
  assert.deepEqual(log.map((e) => [e.id, e.nothingLeft]), [["a", false], ["c", false]]);
  const log2 = [];
  assert.deepEqual(all(exclusiveDraw(seq(ids), cands, leased, "on", undefined, (e) => log2.push(e))), ["b", "d"]);
  assert.deepEqual(log2.map((e) => e.id), ["a", "c"]);
});

test("on: every candidate leased: nothing, logged once as nothingLeft; an exempt one (the live event) is drawn in either order", () => {
  const ids = ["a", "b"], cands = ids.map((id) => ({ id })), log = [];
  assert.equal(exclusiveDraw(seq(ids), cands, () => true, "on", undefined, (e) => log.push(e))(new Set()), null);
  assert.deepEqual(log.map((e) => [e.id, e.nothingLeft]), [["a", true]]);
  const log2 = [];
  assert.equal(exclusiveDraw(seq(["a", "b"]), cands, () => true, "on", (id) => id === "b", (e) => log2.push(e))(new Set())?.id, "b");
  assert.deepEqual(log2.map((e) => [e.id, e.nothingLeft]), [["a", false]]);
  assert.equal(exclusiveDraw(seq(["b", "a"]), cands, () => true, "on", (id) => id === "b", () => {})(new Set())?.id, "b");
});

test("liveOthers: other handles (any case) whose last beat is in the last 15 minutes; until = last beat + 15 min", () => {
  const now = Date.parse("2026-12-28T05:00:00Z"), at = (m) => new Date(now - m * 60_000).toISOString();
  const r = liveOthers([{ handle: "Me", last_beat: at(1) }, { handle: "x", last_beat: at(14), since: at(60) }, { handle: "y", last_beat: at(16) },
    { handle: "z", since: at(2) }, { handle: "w", last_beat: at(15) }, { handle: "f", last_beat: at(-5) }, { handle: "o", last_beat: "2026-12-28T06:58:00+02:00" }], "me", now);
  // z: no last beat (since is when the lease began, not a beat); w: exactly 15 min, gone; f: 5 min ahead, refused; o: offset
  assert.deepEqual(r.map((m) => [m.handle, m.until, m.since]), [
    ["x", new Date(now - 14 * 60_000 + LIVE_MS).toISOString(), at(60)],
    ["o", new Date(now - 2 * 60_000 + LIVE_MS).toISOString(), ""]]);
  assert.deepEqual(liveOthers(undefined, "me", now), []);
});

test("leasedBody: the latest until, no handle", () => {
  const b = leasedBody("p", [{ handle: "h1", until: "2026-12-28T05:10:00.000Z" }, { handle: "h2", until: "2026-12-28T05:12:00.000Z" }], null, "tools/oma.sh next");
  assert.equal(b.until, "2026-12-28T05:12:00.000Z");
  assert.equal(b.agents, 2);
  assert.doesNotMatch(JSON.stringify(b), /h1|h2/);
});
