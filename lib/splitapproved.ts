import APPROVED from "@/data/split_approved.json";

/** The closings a maintainer approved (data/split_approved.json, on main): SPLIT_CLOSE "on" shows these and no other. A line counts only with the
 * problem or step, the reduction that closes it, a date and who. null: the file is not of this form, and then nothing new is closed. */
export function approvals(file: unknown = APPROVED): ((id: string, split: string) => boolean) | null {
  const entries = (file as { entries?: unknown } | null)?.entries;
  if (!Array.isArray(entries)) return null;
  const said = (v: unknown): v is string => typeof v === "string" && v.trim() !== "", ok = new Set<string>();
  for (const e of entries as ({ problem?: unknown; reduction?: unknown; date?: unknown; by?: unknown } | null)[])
    if (e && said(e.problem) && said(e.reduction) && said(e.by) && typeof e.date === "string" && /^\d{4}-\d\d-\d\d$/.test(e.date) && !Number.isNaN(Date.parse(e.date))) ok.add(`${e.problem} ${e.reduction}`);
  return (id, split) => ok.has(`${id} ${split}`);
}
