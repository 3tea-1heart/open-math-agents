import APPROVED from "@/data/split_approved.json";
import { samePins, swapped, type Closing, type Pins, type Swaps } from "@/lib/splitrow";

/** The lines written for one closing: the blobs each whole line gives, its date, and whether another names it without giving them in the right form. */
export type Lines = { whole: Pins[]; dates: string[]; partial: boolean };
export type Approvals = (id: string, split: string) => Lines | null;
const said = (v: unknown): v is string => typeof v === "string" && v.trim() !== "";
const isPins = (v: unknown): v is Pins => !!v && typeof v === "object" && !Array.isArray(v) && Object.keys(v).length > 0 && Object.entries(v).every(([path, blob]) => said(path) && typeof blob === "string" && /^[0-9a-f]{40}$/.test(blob));

/** The closings a maintainer approved (data/split_approved.json, on main): SPLIT_CLOSE "on" shows these and no other. A line counts only with the
 * problem or step, the reduction that closes it, a date, who, and the git blob of each file it was read with (lib/splitpins.ts compares them with
 * main's at each run). null: the file is not of this form, and then nothing new is closed. */
export function approvals(file: unknown = APPROVED): Approvals | null {
  const entries = (file as { entries?: unknown } | null)?.entries;
  if (!Array.isArray(entries)) return null;
  const lines = new Map<string, Lines>();
  for (const e of entries as ({ problem?: unknown; reduction?: unknown; date?: unknown; by?: unknown; blobs?: unknown } | null)[]) {
    if (!e || !said(e.problem) || !said(e.reduction)) continue;
    const key = `${e.problem} ${e.reduction}`, l = lines.get(key) ?? { whole: [], dates: [], partial: false };
    if (said(e.by) && typeof e.date === "string" && /^\d{4}-\d\d-\d\d$/.test(e.date) && !Number.isNaN(Date.parse(e.date)) && isPins(e.blobs)) { l.whole.push(e.blobs); l.dates.push(e.date); } else l.partial = true;
    lines.set(key, l);
  }
  return (id, split) => lines.get(`${id} ${split}`) ?? null;
}
/** For a closing made earlier: whether the very line it was closed with is still there, or one with the proofs that replaced its own (`swaps`). Lines that
 * cannot be read (null) take nothing back: the list's age does (lib/splitlist.ts). */
export const stillApproved = (a: Approvals | null, swaps?: Swaps) => (c: Closing): boolean => !a || !!a(c.id, c.split)?.whole.some((w) => samePins(w, c.pins) || (!!c.pins && samePins(w, swapped(c.pins, swaps))));
