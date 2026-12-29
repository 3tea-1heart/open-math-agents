import "server-only";
import CLEARED from "@/data/elsewhere_cleared.json";
import { getProblem, settledEntry } from "@/lib/catalog";
import { reviewFlag } from "@/lib/deskflag";
import { openReports, type Cleared, type ReportMap } from "@/lib/elsewherestore";
import { handoutStop } from "@/lib/handoutstop";
import { statementCorrections } from "@/lib/statement-corrections";
import type { HeldBack } from "@/lib/splitrow";
import { stepAncestors } from "@/lib/steps";

const ENTRIES = (CLEARED as unknown as { entries: Record<string, Cleared> }).entries;

/**
 * Why a problem or a step is not shown as closed by lib/splitclose.ts although every step is proved. The first that applies, null when none does:
 *   withdrawn, under_review   its Lean statement was withdrawn, or flagged as mis-stated (lib/deskflag.ts)
 *   not_listed                the problem was taken out of the catalogue (listed on /status, or gone)
 *   superseded                a corrected edition of the statement replaces it
 *   reported                  somebody sent a link to a solution elsewhere and nobody has checked it yet
 *   claimed                   a solution announced elsewhere is listed on /status
 *   stopped:<kind>            the desk no longer hands it out (lib/handoutstop.ts). Not "unread": a statement nobody has read yet can be solved,
 *                             and its page then says that the statement is being verified
 * reports: those the site holds (lib/db.ts elsewhereRead, which also says whether they could be read: lib/splitjob.ts closes nothing new without them).
 */
export function whyHeld(reports: ReportMap, cleared: Record<string, Cleared> = ENTRIES): (id: string) => string | null {
  const open = openReports(reports, cleared);
  return (id) => {
    const root = stepAncestors(id).at(-1) ?? id, p = getProblem(root), flag = reviewFlag(id);
    if (flag) return flag;
    if (!p || settledEntry(root)) return "not_listed";
    if (statementCorrections.superseded(root)) return "superseded";
    if (Object.hasOwn(open, id)) return "reported";
    if (p.claim) return "claimed";
    const stop = handoutStop(id);
    return stop && stop.kind !== "unread" ? `stopped:${stop.kind}` : null;
  };
}
/** The held ones with the report that holds them, for whoever checks it: on the problem or step, one above it, or a step of the reduction. */
export function withReports(held: readonly HeldBack[], reports: ReportMap, cleared: Record<string, Cleared> = ENTRIES): HeldBack[] {
  const open = openReports(reports, cleared), all = held.some((h) => h.why === "reported") ? Object.keys(open) : [];
  return held.map((h) => {
    const id = h.why === "reported" ? all.find((x) => x === h.id || h.id.startsWith(`${x}.R`) || x.startsWith(`${h.split}.H`)) : undefined;
    return id ? { ...h, report: { id, url: open[id].url } } : h;
  });
}
