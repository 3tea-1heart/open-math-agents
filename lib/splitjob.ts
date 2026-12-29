import "server-only";
import type { Solved, Step } from "@/lib/db";
import type { ReportMap } from "@/lib/elsewherestore";
import { reviewFlag } from "@/lib/deskflag";
import { lineage } from "@/lib/settled";
import { splitClosings, type LedgerSplit } from "@/lib/splitclose";
import { approvals, stillApproved, type Approvals } from "@/lib/splitapproved";
import { keepSplitList, storedSplits } from "@/lib/splitlist";
import { checkPins, type Merge, type PinCheck, type PinFault } from "@/lib/splitpins";
import { fileFaults, siteFiles, type Fault, type FilesRead } from "@/lib/splitproofs";
import { keepClosings, type Pins, type SplitClosings, type Swaps } from "@/lib/splitrow";
import { whyHeld, withReports } from "@/lib/splitrules";
import { withWarnings } from "@/lib/splitwarn";
import type { StepRow } from "@/lib/steps";

type Base = { solved: Solved[]; extra: Solved[]; world: { splits?: () => Iterable<LedgerSplit>; events?: ReadonlyMap<string, readonly Merge[]> } };
type Reads = { steps: () => Promise<(StepRow | Step)[]>; /** read: false when the list of reports could not be read, whatever `reports` then holds */ reports: () => Promise<{ reports: ReportMap; read: boolean }> };
/** The climbs in one run at most: each one looks at the files of the reductions the last one found. */
const ROUNDS = 5;
/** Named of the files that changed. */
const NAMED = 5;
/** The same answers for the same question within a run. */
const once = (r: FilesRead): FilesRead => { const h = new Map<string, Promise<unknown>>(); return { ...r, history: (id) => h.get(id) ?? h.set(id, r.history(id)).get(id)! }; };

/**
 * SPLIT_CLOSE "list" or "on", at the end of the minute job (lib/db.ts renewMerges): makes the list of lib/splitclose.ts again and keeps it
 * (lib/splitlist.ts). Only what a maintainer approved is closed, and only while the files are those of the approval (lib/splitpins.ts); the rest is
 * held, with warnings and the line to write for whoever checks it. Without the solved
 * list or the steps nothing is made. When the reports, the approvals, main's index, the statements or their dates cannot be read, nothing new is closed: the
 * last list stays, without what the records, the other rules or the files that were read now speak against; the site shows it for a day at most
 * (lib/splitlist.ts shownSplits). Answers whether a list was kept.
 */
export async function renewSplits(b: Base, mode: "list" | "on", read: Reads): Promise<boolean> {
  if (!b.solved.length || !b.world.splits) return false;
  const [steps, got] = await Promise.all([read.steps(), read.reports()]);
  if (!steps.length) return false;
  const why = whyHeld(got.reports), approved = approvals(), files = once(siteFiles), last = await storedSplits().catch((e) => { console.error("split list", e); return undefined; });
  const records = () => ({ proved: [b.solved, b.extra], steps, ledger: b.world.splits!(), merges: () => [...(b.world.events?.values() ?? [])].flat() }), good = new Map<string, Pins>(), off = new Map<string, PinFault>();
  if (last === undefined) return false; // (the last list cannot be read: it is left as it is, with what it knows of the replaced proofs)
  // (what is known of a replaced proof stays while its closing is not looked at)
  const swaps: Swaps = { ...last?.swaps }, had = { swaps: last?.swaps, at: Date.now() };
  const keep = async (s: SplitClosings & { at: number; unread?: string }) => {
    let held = withReports(s.held, got.reports), seen = last?.seen ?? {};
    if (!s.unread) try {
      ({ held, seen } = await withWarnings(held, s.closed, records(), seen, files));
    } catch (e) { console.error("split warnings", e); held = held.map((h) => ({ ...h, warnings: [{ what: "not_looked" }] })); }
    held = held.map((h) => { const o = off.get(h.split); return h.why === "to_check" && good.has(h.split) ? { ...h, pins: undefined, own: true } : o && o.why === h.why && o.files.length ? { ...h, off: { files: o.files.slice(0, NAMED), n: o.files.length } } : h; });
    await keepSplitList({ ...s, held, seen, swaps }, mode);
    return true;
  };
  let unread = !got.read ? "reports_unread" : !approved ? "approvals_unread" : "";
  const faults = new Map<string, Fault | PinFault["why"]>(), looked = new Set<string>();
  const note = (found: Map<string, Fault>, pins: PinCheck) => {
    for (const [rid, f] of found) faults.set(rid, f);
    for (const [rid, f] of pins.bad) { faults.set(rid, f.why); off.set(rid, f); }
    for (const [rid, w] of pins.good) good.set(rid, w);
    Object.assign(swaps, pins.swaps);
  };
  for (let round = 0; !unread && round < ROUNDS; round++) {
    const s = splitClosings(b.solved, b.extra, steps, b.world.splits(), why, (rid) => faults.get(rid) ?? null, (id, split) => !!approved!(id, split)?.whole.length);
    // (the files are looked at before anybody approves, so that the list says what is wrong with them)
    const fresh = [...s.closed, ...s.held.filter((h) => h.why === "to_check")].filter((c) => !looked.has(c.split));
    const { faults: found, unread: dark } = await fileFaults(fresh, files), pins = await checkPins(fresh.filter((c) => !found.has(c.split)), approved!, records, files, had, reviewFlag);
    for (const c of fresh) looked.add(c.split);
    note(found, pins);
    unread = dark || pins.unread;
    if (unread) break;
    if (!found.size && !pins.bad.size) return keep({ ...s, closed: s.closed.map((c) => ({ ...c, pins: good.get(c.split) })), at: Date.now() });
  }
  // (the last list's closings, against every file that can be read now, with the line each was closed with)
  const old = last?.closed ?? [], mine = new Map(old.map((c) => [c.split, c.pins ?? {}])), left = await fileFaults(old, files);
  const line: Approvals = (id, split) => { const a = approved?.(id, split); return { whole: [mine.get(split)!, ...(a?.whole ?? [])], dates: ["9999-12-31", ...(a?.dates ?? [])], partial: false }; };
  note(left.faults, await checkPins(old.filter((c) => !left.faults.has(c.split)), line, records, files, had, reviewFlag));
  const now = keepClosings(old, [b.solved, b.extra], (id) => [id, ...lineage(id)].reduce<string | null>((w, i) => w ?? why(i), null), stillApproved(approved, swaps), (rid) => faults.get(rid) ?? null), again = new Set(now.held.map((h) => h.split));
  return keep({ at: last?.at ?? 0, closed: now.closed, held: [...now.held, ...(last?.held ?? []).filter((h) => !again.has(h.split))], unread: unread || "too_many_rounds" });
}
