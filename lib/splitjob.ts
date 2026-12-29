import "server-only";
import type { Solved, Step } from "@/lib/db";
import type { ReportMap } from "@/lib/elsewherestore";
import { lineage } from "@/lib/settled";
import { splitClosings, type LedgerSplit } from "@/lib/splitclose";
import { approvals } from "@/lib/splitapproved";
import { keepSplitList, storedSplits } from "@/lib/splitlist";
import { fileFaults, siteFiles, type Fault, type FilesRead } from "@/lib/splitproofs";
import { keepClosings, type SplitClosings } from "@/lib/splitrow";
import { whyHeld, withReports } from "@/lib/splitrules";
import { withWarnings } from "@/lib/splitwarn";
import type { StepRow } from "@/lib/steps";

type Base = { solved: Solved[]; extra: Solved[]; world: { splits?: () => Iterable<LedgerSplit> } };
type Reads = { steps: () => Promise<(StepRow | Step)[]>; /** read: false when the list of reports could not be read, whatever `reports` then holds */ reports: () => Promise<{ reports: ReportMap; read: boolean }> };
/** The climbs in one run at most: each one looks at the files of the reductions the last one found. */
const ROUNDS = 5;
/** The same answers for the same question within a run. */
const once = (r: FilesRead): FilesRead => { const h = new Map<string, Promise<unknown>>(); return { onMain: r.onMain, history: (id) => h.get(id) ?? h.set(id, r.history(id)).get(id)! }; };

/**
 * SPLIT_CLOSE "list" or "on", at the end of the minute job (lib/db.ts renewMerges): makes the list of lib/splitclose.ts again and keeps it
 * (lib/splitlist.ts). Only what a maintainer approved is closed; the rest is held "to_check", with warnings for whoever checks it. Without the solved
 * list or the steps nothing is made. When the reports, the approvals, main's index or the statements' dates cannot be read, nothing new is closed: the
 * last list stays, without what the records or the other rules now speak against. Answers whether a list was kept.
 */
export async function renewSplits(b: Base, mode: "list" | "on", read: Reads): Promise<boolean> {
  if (!b.solved.length || !b.world.splits) return false;
  const [steps, got] = await Promise.all([read.steps(), read.reports()]);
  if (!steps.length) return false;
  const why = whyHeld(got.reports), approved = approvals(), files = once(siteFiles), last = await storedSplits().catch((e) => { console.error("split list", e); return undefined; });
  const keep = async (s: SplitClosings & { at: number; unread?: string }) => {
    let held = withReports(s.held, got.reports), seen = last?.seen ?? {};
    if (!s.unread) try {
      ({ held, seen } = await withWarnings(held, s.closed, { proved: [b.solved, b.extra], steps, ledger: b.world.splits!() }, seen, files));
    } catch (e) { console.error("split warnings", e); held = held.map((h) => ({ ...h, warnings: [{ what: "not_looked" }] })); }
    await keepSplitList({ ...s, held, seen }, mode);
    return true;
  };
  let unread = !got.read ? "reports_unread" : !approved ? "approvals_unread" : "";
  const faults = new Map<string, Fault>(), looked = new Set<string>();
  for (let round = 0; !unread && round < ROUNDS; round++) {
    const s = splitClosings(b.solved, b.extra, steps, b.world.splits(), why, (rid) => faults.get(rid) ?? null, approved!);
    // (the files are looked at before anybody approves, so that the list says what is wrong with them)
    const fresh = [...s.closed, ...s.held.filter((h) => h.why === "to_check")].filter((c) => !looked.has(c.split));
    const found = fresh.length ? await fileFaults(fresh, files) : new Map<string, Fault>();
    if (typeof found === "string") { unread = found; break; }
    for (const c of fresh) looked.add(c.split);
    for (const [rid, f] of found) faults.set(rid, f);
    if (!found.size) return keep({ ...s, at: Date.now() });
  }
  if (last === undefined) return false; // (the last list cannot be read either: it is left as it is)
  const now = keepClosings(last?.closed ?? [], [b.solved, b.extra], (id) => [id, ...lineage(id)].reduce<string | null>((w, i) => w ?? why(i), null), approved ?? (() => true)), again = new Set(now.held.map((h) => h.split));
  return keep({ at: last?.at ?? 0, closed: now.closed, held: [...now.held, ...(last?.held ?? []).filter((h) => !again.has(h.split))], unread: unread || "too_many_rounds" });
}
