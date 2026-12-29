import type { Solved } from "@/lib/db";

/** What lib/splitclose.ts answers, and how the solved list and the statistics show it with SPLIT_CLOSE "on" (lib/db.ts). Kept apart from it so that
 * lib/db.ts, which every request loads, does not load the climb. */
/** Which record a step's proof comes from: the database, the ledger only, or a closing found here one level below. */
export type From = "db" | "ledger" | "here";
export type Closing = { id: string; split: string; by: string; pr: string; at: string;
  /** when the reduction was registered ("": not known) */ made: string;
  /** split: closed by a reduction itself, so it has no proof file of its own */ steps: { id: string; handle: string; from: From; at: string; split?: true }[] };
/** What a person should know before approving a held closing (lib/splitwarn.ts); files: the first few of n. */
export type Warning = { what: "adapted" | "not_read" | "missing" | "below_unknown" | "dates_old" | "dates_unread" | "not_looked"; files?: string[]; n?: number };
export type HeldBack = Closing & { why: string; /** (why "reported") what was reported, and the link given */ report?: { id: string; url: string }; warnings?: Warning[] };
export type SplitClosings = { closed: Closing[]; held: HeldBack[] };

/** Closings made earlier, against the records as they are now: without what has a record of its own since, what a step disproved since held up, and
 * what `why` holds back now, or nobody approves any more. Used when a new list cannot be made (lib/splitjob.ts), and before the site shows one (lib/splitlist.ts). */
export function keepClosings(old: readonly Closing[], records: readonly (readonly Pick<Solved, "problem_id" | "polarity">[])[], why: (id: string) => string | null, approved: (id: string, split: string) => boolean): SplitClosings {
  const asked = new Set(old.flatMap((c) => [c.id, ...c.steps.map((s) => s.id)])), now = new Map<string, boolean>(), closed: Closing[] = [], held: HeldBack[] = [], kept = new Set<string>();
  if (asked.size) for (const rows of records) for (const r of rows) if (asked.has(r.problem_id)) now.set(r.problem_id, r.polarity === "proof" && now.get(r.problem_id) !== false);
  for (const c of old) { // (a step closed here comes before what it closes)
    if (now.has(c.id) || c.steps.some((s) => now.get(s.id) === false || (s.from === "here" && !now.has(s.id) && !kept.has(s.id)))) continue;
    const reason = [c.id, ...c.steps.map((s) => s.id)].reduce<string | null>((w, id) => w ?? why(id), null) ?? (approved(c.id, c.split) ? null : "to_check");
    if (reason) { held.push({ ...c, why: reason }); continue; }
    kept.add(c.id);
    closed.push(c);
  }
  return { closed, held };
}

/** A closing as the solved list shows it, in the form of the two records' own: the reduction's author, with the people who proved the steps. Worth 0. */
export const closingRow = (c: Closing): Solved => ({
  problem_id: c.id, handle: c.by, agent: "reduction", model: null, polarity: "proof", pr_url: `${c.pr}#closed`, points: 0,
  contributors: [...new Set(c.steps.map((s) => s.handle))].sort(), created_at: c.at,
});
/** The solved list with these closings, newest first (as lib/ledgercore.ts mergeSolved orders it). */
export function withClosings(solved: Solved[], closed: readonly Closing[]): Solved[] {
  if (!closed.length) return solved;
  return [...solved, ...closed.map(closingRow)].sort((a, b) => (a.created_at < b.created_at ? 1 : a.created_at > b.created_at ? -1 : 0));
}
/** The statistics' list of solved ids with these closings (the desk skips what is in it). The counters of the day stay. */
export function statsWithClosings<T extends { solved: { problem_id: string; polarity: string }[] }>(stats: T, closed: readonly Closing[]): T {
  if (!closed.length) return stats;
  const add = new Set(closed.map((c) => c.id));
  for (const s of stats.solved) add.delete(s.problem_id);
  return { ...stats, solved: [...stats.solved, ...[...add].map((problem_id) => ({ problem_id, polarity: "proof" }))] };
}
