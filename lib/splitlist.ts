import "server-only";
import { env } from "cloudflare:workers";
import { DAY, keepClosings, type Closing, type SplitClosings, type Swaps } from "@/lib/splitrow";
import type { Seen } from "@/lib/splitwarn";
import type { D1Like } from "@/lib/submitstore";

/** The last list lib/splitjob.ts made (SPLIT_CLOSE "list" or "on"): one row of the site's private database (ops_state, as the owner's page's other
 * figures: docs/owner-dashboard.md), and with "on" a copy in KV for when that database does not answer. The owner's page reads the row, and with "on"
 * the solved list is shown with its closings. So whatever fails while a new one is made, the last one stays. */
export const SPLITS = "owner:splits";
/** Kept of each part, so that the row stays small whatever happens; `more` says how many are left out. */
const MOST_CLOSED = 1000, MOST_HELD = 200, MOST_SWAPS = 1000;
/** at: when it was made from everything it needs. tried: the job's last run; unread: what that run could not read, so that it closed nothing new. */
export type SplitList = SplitClosings & { at: number; tried: number; mode: "list" | "on"; more: number; unread?: string; /** what the files said (lib/splitwarn.ts) */ seen?: Seen; /** proofs replaced since they were approved (lib/splitpins.ts) */ swaps?: Swaps };
type KV = { get(k: string, o: { type: "text"; cacheTtl: number }): Promise<string | null>; put(k: string, v: string, o: { expirationTtl: number }): Promise<void> };
const bindings = () => env as unknown as { SUBMISSIONS?: D1Like; DESK_KV?: KV };

export async function keepSplitList(s: SplitClosings & { at: number; unread?: string; seen?: Seen; swaps?: Swaps }, mode: "list" | "on", tried = Date.now()): Promise<void> {
  const v: SplitList = { at: s.at, tried, mode, closed: s.closed.slice(0, MOST_CLOSED), held: s.held.slice(0, MOST_HELD),
    more: Math.max(0, s.closed.length - MOST_CLOSED) + Math.max(0, s.held.length - MOST_HELD), ...(s.unread ? { unread: s.unread } : {}), ...(s.seen ? { seen: s.seen } : {}), ...(s.swaps && Object.keys(s.swaps).length ? { swaps: Object.fromEntries(Object.entries(s.swaps).sort((a, b) => b[1].since - a[1].since).slice(0, MOST_SWAPS)) } : {}) };
  const { SUBMISSIONS: db, DESK_KV: kv } = bindings();
  await Promise.all([
    db?.prepare("INSERT INTO ops_state (k, v) VALUES (?1, ?2) ON CONFLICT (k) DO UPDATE SET v = excluded.v").bind(SPLITS, JSON.stringify(v)).run(),
    mode === "on" ? kv?.put(SPLITS, JSON.stringify({ ...v, held: [], seen: undefined }), { expirationTtl: DAY / 1000 }) : null,
  ]);
}
/** null: never made, or not of this form. */
export function readSplitList(v: string | null | undefined): SplitList | null {
  try {
    const l = JSON.parse(v ?? "null") as SplitList | null;
    return l && Number.isFinite(l.at) && Number.isFinite(l.tried) && Array.isArray(l.closed) && Array.isArray(l.held) ? l : null;
  } catch { return null; }
}
/** The last list, null when none was ever made. Throws when it cannot be read: that is not "none". */
export async function storedSplits(): Promise<SplitList | null> {
  const { SUBMISSIONS: db, DESK_KV: kv } = bindings();
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    if (!db) throw new Error("no database");
    const late = new Promise<never>((_, no) => { timer = setTimeout(() => no(new Error("no answer in 2 s")), 2000); });
    return readSplitList((await Promise.race([db.prepare("SELECT v FROM ops_state WHERE k = ?1").bind(SPLITS).first<{ v: string }>(), late]))?.v);
  } catch (e) {
    const copy = readSplitList(await kv?.get(SPLITS, { type: "text", cacheTtl: 60 }));
    if (!copy) throw e;
    return copy;
  } finally { clearTimeout(timer); }
}
/** What "on" shows over these records (the database's solved list and the ledger's part): of the last list, what is still approved by the same line. Nothing
 * once a day has passed since a list was made from everything it needs (`at`), whatever could not be read since, the approvals too. */
export async function shownSplits(records: Parameters<typeof keepClosings>[1]): Promise<Closing[]> {
  const [l, { approvals, stillApproved }] = await Promise.all([storedSplits(), import("@/lib/splitapproved")]);
  return l && Date.now() - l.at < DAY ? keepClosings(l.closed, records, () => null, stillApproved(approvals(), l.swaps)).closed : [];
}
