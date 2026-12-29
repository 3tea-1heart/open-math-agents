import "server-only";
import { isShard } from "@/lib/historycore";
import { REPO } from "@/lib/site";
import type { LedgerSplit } from "@/lib/splitclose";
import type { Solved, Step } from "@/lib/db";
import { closingFiles, type FilesRead } from "@/lib/splitproofs";
import type { Closing, HeldBack, Warning } from "@/lib/splitrow";
import { stepAncestors, type StepRow } from "@/lib/steps";

/** What the person who checks a held closing should know first (docs/owner-dashboard.md). A warning opens nothing and holds nothing.
 *   adapted       a file says that it is adapted from outside work
 *   not_read      a file was not read whole (yet: a few are read at each run, and what they said is kept with the list)
 *   missing       a file is not on main
 *   below_unknown a step was closed by the database or the ledger, and no complete reduction of it is known
 *   dates_old, dates_unread   the dates of the statements stop before the closing's last day, or could not be read
 *   not_looked    none of this could be looked at */
type Row = Pick<Solved, "problem_id" | "agent" | "polarity">;
export type Records = { proved: readonly (readonly Row[])[]; steps: readonly (StepRow | Step)[]; ledger: Iterable<LedgerSplit> };
/** What each file said when it was read, by path: its blob on main, and 1 when it says that it is adapted. */
export type Seen = Record<string, [blob: string, adapted: 0 | 1]>;
export const ADAPTED = /adapted\s+(under|from)/i;
const A_RUN = 20, AT_ONCE = 3, MOST_BYTES = 4_000_000, RUN_MS = 15_000, NAMED = 3;

/** The files behind steps that the database or the ledger closed, followed down to the proofs: every reduction whose steps are all proved, since the
 * record does not always say which one closed the step. */
export function filesBelow(ids: ReadonlySet<string>, r: Records): (id: string) => { files: string[]; unknown: boolean } {
  const under = new Map<string, Map<string, Set<string>>>(), asked = new Set<string>();
  const add = (step: string) => {
    const rid = step.slice(0, step.lastIndexOf(".H")), target = rid.slice(0, rid.lastIndexOf(".R"));
    let up = target;
    while (up && !ids.has(up)) up = up.slice(0, Math.max(0, up.lastIndexOf(".R")));
    if (!up) return;
    const reds = under.get(target) ?? new Map<string, Set<string>>();
    under.set(target, reds.set(rid, (reds.get(rid) ?? new Set()).add(step)));
    asked.add(step);
  };
  if (ids.size) {
    for (const s of r.steps) add(Array.isArray(s) ? s[0] : s.id);
    for (const l of r.ledger) l.steps.forEach(add);
  }
  const proved = new Map<string, boolean>(); // (true: closed by a reduction itself)
  if (asked.size) for (const rows of r.proved) for (const x of rows) if (x.polarity === "proof" && asked.has(x.problem_id)) proved.set(x.problem_id, x.agent === "reduction");
  return (id) => {
    const files = new Set<string>(), seen = new Set<string>();
    let unknown = false;
    const down = (step: string) => {
      if (seen.has(step)) return;
      seen.add(step);
      const full = [...(under.get(step) ?? [])].filter(([, steps]) => [...steps].every((s) => proved.has(s)));
      if (!full.length) unknown = true;
      for (const [rid, steps] of full) { files.add(`reductions/${rid}.lean`); for (const s of steps) if (proved.get(s)) down(s); else files.add(`proofs/${s}.lean`); }
    };
    down(id);
    return { files: [...files], unknown };
  };
}

/** The whole of a file of main, null when it is not certain: the bytes are checked against its blob. */
export async function wholeFile(commit: string, path: string, blob: string, signal: AbortSignal): Promise<string | null> {
  try {
    const r = await fetch(`https://raw.githubusercontent.com/${REPO}/${commit}/${path.split("/").map(encodeURIComponent).join("/")}`, { signal });
    if (!r.ok || Number(r.headers.get("content-length") ?? 0) > MOST_BYTES) { await r.body?.cancel(); return null; }
    const bytes = new Uint8Array(await r.arrayBuffer()), head = new TextEncoder().encode(`blob ${bytes.length}\0`), all = new Uint8Array(head.length + bytes.length);
    all.set(head); all.set(bytes, head.length);
    const sha = [...new Uint8Array(await crypto.subtle.digest("SHA-1", all))].map((b) => b.toString(16).padStart(2, "0")).join("");
    return sha === blob ? new TextDecoder().decode(bytes) : null;
  } catch { return null; }
}

/** The held closings with their warnings, and what the files said, to keep for the next run. */
export async function withWarnings(held: readonly HeldBack[], closed: readonly Closing[], r: Records, seen: Seen, read: FilesRead, whole: typeof wholeFile = wholeFile): Promise<{ held: HeldBack[]; seen: Seen }> {
  if (!held.length) return { held: [], seen: {} };
  const here = new Map<string, Closing[]>();
  for (const c of [...closed, ...held]) here.set(c.id, [...(here.get(c.id) ?? []), c]);
  const outside = new Set([...closed, ...held].flatMap((c) => c.steps.filter((s) => s.split && s.from !== "here").map((s) => s.id))), below = filesBelow(outside, r);
  const all = (c: Closing, done = new Set<string>()): { files: string[]; unknown: boolean } => { // (a step closed here has its own row, and counts for what is above it too)
    if (done.has(c.split)) return { files: [], unknown: false };
    done.add(c.split);
    const parts = c.steps.filter((s) => s.split).flatMap((s) => (s.from === "here" ? (here.get(s.id) ?? []).map((x) => all(x, done)) : [below(s.id)]));
    return { files: [...new Set([...closingFiles(c), ...parts.flatMap((p) => p.files)])], unknown: parts.some((p) => p.unknown) };
  };
  const of = held.map((h) => all(h)), main = await read.onMain([...new Set(of.flatMap((x) => x.files))]);
  if (!main) return { held: held.map((h) => ({ ...h, warnings: [{ what: "not_looked" }] })), seen };
  const now: Seen = {}, left: [string, string][] = [];
  for (const [path, blob] of main.files) if (seen[path]?.[0] === blob) now[path] = seen[path]; else left.push([path, blob]);
  // (from another place at each run, so that files that cannot be read do not keep the others waiting)
  const from = left.length ? (Math.floor(Date.now() / 120_000) * A_RUN) % left.length : 0, some = [...left.slice(from), ...left.slice(0, from)].slice(0, A_RUN), signal = AbortSignal.timeout(RUN_MS);
  await Promise.all(Array.from({ length: AT_ONCE }, async () => {
    for (let x = some.shift(); x; x = some.shift()) { const text = await whole(main.commit, x[0], x[1], signal); if (text !== null) now[x[0]] = [x[1], ADAPTED.test(text) ? 1 : 0]; }
  }));
  const said = (what: Warning["what"], files: string[]): Warning[] => (files.length ? [{ what, files: files.slice(0, NAMED), n: files.length }] : []);
  return { seen: now, held: await Promise.all(held.map(async (h, i) => {
    const { files, unknown } = of[i], there = files.filter((f) => main.files.has(f)), dates = await read.history(stepAncestors(h.id).at(-1) ?? h.id);
    return { ...h, warnings: [...said("adapted", there.filter((f) => now[f]?.[1])), ...said("not_read", there.filter((f) => !now[f])), ...said("missing", files.filter((f) => !main.files.has(f))),
      ...(unknown ? [{ what: "below_unknown" as const }] : []), ...(!isShard(dates) ? [{ what: "dates_unread" as const }] : dates.upTo < h.at.slice(0, 10) ? [{ what: "dates_old" as const }] : [])] };
  })) };
}
