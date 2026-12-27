/**
 * The Workers side of lib/sitewaitcore.ts: the switch and three shared reads of the site's queue (D1 SUBMISSIONS), each kept
 * 10 minutes for the whole network (cachedJSON global): the waiting files per block, the files decided per hour, and each
 * person's newest waiting receipt (for the profile, one table for everybody, as lib/waiting.ts). A request waits at most
 * WAIT_MS for them: past it, or on any error, no line (null), and nothing else changes; a read cut short goes on behind the
 * answer (inBackground), so the next request finds it kept. Switched off, nothing here reads anything.
 */
import { cachedJSON, inBackground } from "@/lib/edgecache";
import { BLOCK, siteWaitOf, type SiteHourLike, type SiteWait, type WaitLine } from "@/lib/sitewaitcore";
import { withdrawnSql } from "@/lib/withdrawcore";

/** On only with SITE_WAIT_LINE = "1" (off by default). */
export const siteWaitOn = () => process.env.SITE_WAIT_LINE === "1";
export const WAIT_MS = 800;
/** Index sub_queue_state (state, seq). */
export const WAIT_LINE_SQL = `SELECT seq / ${BLOCK} AS b, COUNT(*) AS n, MIN(seq) AS lo, MAX(seq) AS hi FROM sub_queue WHERE state = 'queued' GROUP BY 1 ORDER BY 1`;
/** Decided per hour in the last 24 hours: landed (or accepted, with its landing time), or refused (not taken back). */
export const WAIT_HOURS_SQL = `SELECT substr(landed_at, 1, 13) AS hour, COUNT(*) AS n FROM sub_queue WHERE state IN ('landed', 'accepted') AND landed_at >= ?1 GROUP BY 1
UNION ALL SELECT substr(updated_at, 1, 13), COUNT(*) FROM sub_queue WHERE state = 'rejected' AND updated_at >= ?1 AND (${withdrawnSql()}) IS NOT TRUE GROUP BY 1`;
/** Each person's newest waiting receipt: one range of sub_queue_state, each receipt looked up by its number (as lib/waitingcore.ts WAITING_SENT_SQL). */
export const WAIT_NEWEST_SQL = `SELECT lower(r.handle) AS h, MAX(q.seq) AS s FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq
  WHERE q.state = 'queued' GROUP BY 1`;

type Db = { prepare(sql: string): { bind(...a: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
async function db(): Promise<Db> {
  let d: Db | undefined;
  try {
    d = ((await import("cloudflare:workers")) as unknown as { env: { SUBMISSIONS?: Db } }).env.SUBMISSIONS;
  } catch { /* not in a Worker */ }
  if (!d) throw new Error("no SUBMISSIONS binding");
  return d;
}

const readLine = () => cachedJSON<WaitLine>("site-wait-line:v2", 600, async () => {
  const { results } = await (await db()).prepare(WAIT_LINE_SQL).bind().all<{ b: number; n: number; lo: number; hi: number }>();
  return { blocks: results.map((r): [number, number, number, number] => [r.b, r.n, r.lo, r.hi]), total: results.reduce((a, r) => a + r.n, 0) };
}, { staleFor: 1800, global: true });

/** The 24 whole hours before this one, each with its count (an hour with none counts 0). */
export function hoursOf(rows: { hour: string; n: number }[], now: number): SiteHourLike[] {
  const by = new Map<string, number>();
  for (const r of rows) by.set(r.hour, (by.get(r.hour) ?? 0) + r.n);
  const out: SiteHourLike[] = [], top = Math.floor(now / 3600_000);
  for (let h = top - 24; h < top; h++) out.push({ landed: by.get(new Date(h * 3600_000).toISOString().slice(0, 13)) ?? 0, rejected: 0 });
  return out;
}
const readHours = () => cachedJSON<SiteHourLike[]>("site-wait-hours:v1", 600, async () => {
  const now = Date.now(), from = new Date((Math.floor(now / 3600_000) - 24) * 3600_000).toISOString();
  const { results } = await (await db()).prepare(WAIT_HOURS_SQL).bind(from).all<{ hour: string; n: number }>();
  return hoursOf(results, now);
}, { staleFor: 1800, global: true });

const readNewest = () => cachedJSON<Record<string, number>>("site-wait-newest:v1", 600, async () => {
  const { results } = await (await db()).prepare(WAIT_NEWEST_SQL).bind().all<{ h: string | null; s: number }>();
  const out: Record<string, number> = Object.create(null);
  for (const r of results) if (r.h && Number.isSafeInteger(r.s)) out[r.h] = r.s;
  return out;
}, { staleFor: 1800, global: true });

/** `p` if it answers within WAIT_MS, else null; it goes on behind the answer either way, its error logged once. */
async function inTime<T>(p: Promise<T>, label: string): Promise<T | null> {
  inBackground(p, label);
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([p.catch(() => null), new Promise<null>((res) => { timer = setTimeout(() => res(null), WAIT_MS); })]);
  } finally {
    clearTimeout(timer);
  }
}

/** The waiting-time lines of these receipts (one read of the queue for all of them); an empty map when off or unreadable. */
export async function siteWaits(seqs: readonly number[]): Promise<Map<number, SiteWait>> {
  const out = new Map<number, SiteWait>();
  if (!siteWaitOn() || !seqs.length) return out;
  const q = await inTime(Promise.all([readLine(), readHours()]), "site wait");
  if (!q) return out;
  for (const s of seqs) { const w = Number.isFinite(s) ? siteWaitOf(q[0], q[1], s) : null; if (w) out.set(s, w); }
  return out;
}

/** The waiting-time line of receipt `seq`, or null (off, unreadable, late). */
export async function siteWait(seq: number): Promise<SiteWait | null> {
  return (await siteWaits([seq])).get(seq) ?? null;
}

/** The line of this person's newest waiting receipt, from the shared table; null when off, none waits, or unreadable. */
export async function newestWait(handle: string): Promise<SiteWait | null> {
  if (!siteWaitOn()) return null;
  // (both at once: the queue's two reads are usually kept already, so the person's line waits WAIT_MS at most)
  const [t, q] = await Promise.all([inTime(readNewest(), "site wait newest"), inTime(Promise.all([readLine(), readHours()]), "site wait")]);
  const h = handle.toLowerCase(), seq = t && Object.hasOwn(t, h) ? t[h] : null;
  return seq === null || !q ? null : siteWaitOf(q[0], q[1], seq);
}
