/**
 * Proved on main, for display only (27 Dec 2026, owner's call): main's index (lib/mainindex.ts, D1 main_files) held about 114,000
 * proofs while the solved list the pages read (getStats().solved, which needs a credit row) had about 98,000, so some 6,000 problems
 * and 9,700 steps already proved on main still said "Open problem: find a proof", and agents picked them from the pages (the desk
 * already checks main: lib/deskonmain.ts). The pages and lists now also treat a problem or step whose proofs/<id>.lean is in main's
 * index as settled ("Already settled, on main. Credit being recorded": proofs/<id>.lean may hold a proof or an OMA.disproof,
 * about 7% of results), and a step under a settled parent too. Nothing here touches points,
 * credit or counters. Pure (no Workers imports), so node --test runs it; lib/onmainset.ts reads and keeps the set.
 */
// (lib/steps.ts STEP_RE, copied so node --test loads this file alone: tests/onmain-display.test.mjs checks that the two agree)
export const STEP_RE = /^(.+)\.R(\d{1,2})\.H([1-4])$/;

/** The id a proof path of main's index is for (proofs/<id>.lean), or null. */
export function proofIdOfPath(path: string): string | null {
  return /^proofs\/(.+)\.lean$/.exec(path)?.[1] ?? null;
}

/** `id` and its ancestors, nearest first (a step Parent.R<n>.H<k> at any depth; a problem alone): the only paths its page needs. */
export function selfAndAncestors(id: string): string[] {
  const out: string[] = [];
  for (let cur: string | undefined = id; cur && out.length < 64; cur = STEP_RE.exec(cur)?.[1]) out.push(cur);
  return out;
}

/** What proves `id` on main: the id itself, or the nearest ancestor of a step (Parent.R<n>.H<k>, any depth) whose proof is on
 * main, whose steps then need no proof either. Null when none, or when the set is unknown (null: keep today's display). */
export function provedOnMainBy(id: string, onMain: ReadonlySet<string> | null | undefined): string | null {
  if (!onMain || !onMain.size) return null;
  for (let cur: string | undefined = id, n = 0; cur && n < 64; n++) {
    if (onMain.has(cur)) return cur;
    cur = STEP_RE.exec(cur)?.[1];
  }
  return null;
}

/** The solved list as the lists show it: the ids proved here (from the credit rows) and those whose proof is on main. The same set
 * when main's set is unknown or empty, so the lists show exactly what they did before (fail open). */
let lastUnion: { solved: ReadonlySet<string>; onMain: ReadonlySet<string>; all: ReadonlySet<string> } | null = null;   // (the same two sets: no rebuild)
export function withOnMain(solved: ReadonlySet<string>, onMain: ReadonlySet<string> | null | undefined): ReadonlySet<string> {
  if (!onMain || !onMain.size) return solved;
  if (lastUnion && lastUnion.solved === solved && lastUnion.onMain === onMain) return lastUnion.all;
  const all = new Set(solved);
  for (const id of onMain) all.add(id);
  lastUnion = { solved, onMain, all };
  return all;
}

/** The words of a page and a brief for such a problem. */
export const ON_MAIN_TITLE = "Already settled, on main.";   // (proof or disproof: both live in proofs/<id>.lean)
export const ON_MAIN_TEXT = "Credit being recorded.";
export const ON_MAIN_STOP = "Do not start on it: pick another problem (tools/oma.sh next).";

/** How old main's index may be for DISPLAY (the pages, the lists, the APIs' "settledOnMain"): 24 h. A proof does not leave main, so an
 * older index still names settled results; only the desk's and the door's refusals need the 1 h limit (lib/deskonmain.ts
 * ON_MAIN_MAX_AGE_MS), and those keep it. (27 Dec 2026: syncs that lag over an hour made every page fall back to "find a proof".) */
export const ON_MAIN_DISPLAY_MAX_AGE_MS = 24 * 3600_000;

/** The "settledOnMain" field of /api/problems/<id> and of the MCP tool lts_get_problem: what settles it (itself or an ancestor) and the
 * page's words. Those answers then carry no skeleton: there is nothing left to prove. */
export function settledOnMainJson(by: string): { by: string; title: string; text: string; stop: string } {
  return { by, title: ON_MAIN_TITLE, text: ON_MAIN_TEXT, stop: ON_MAIN_STOP };
}
