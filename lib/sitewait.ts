/**
 * The Workers side of lib/sitewaitcore.ts: the switch and the two shared reads of the site's queue (D1 SUBMISSIONS), each
 * kept 10 minutes for the whole network (cachedJSON global), as the person's own page reads them (lib/work.ts readLine,
 * readHours; own keys here, so neither depends on the other's shape). A request waits at most WAIT_MS for them: past it,
 * or on any error, no line (null), and nothing else changes.
 */
import { cachedJSON } from "@/lib/edgecache";
import { siteWaitOf, type SiteWait } from "@/lib/sitewaitcore";
import type { SiteHourLike, SiteLineLike } from "@/lib/waitcore";
import { withdrawnSql } from "@/lib/withdrawcore";

/** On only with SITE_WAIT_LINE = "1" (off by default). */
export const siteWaitOn = () => process.env.SITE_WAIT_LINE === "1";
export const WAIT_MS = 800;
/** Receipt numbers per block of the line (lib/workcore.ts SITE_BUCKET). */
const BUCKET = 500;
export const WAIT_LINE_SQL = `SELECT seq / ${BUCKET} AS b, COUNT(*) AS n FROM sub_queue WHERE state = 'queued' GROUP BY 1 ORDER BY 1`;
/** Decided per hour in the last 24 hours: landed (or accepted, with its landing time), or refused (not taken back). */
export const WAIT_HOURS_SQL = `SELECT substr(landed_at, 1, 13) AS hour, COUNT(*) AS n FROM sub_queue WHERE state IN ('landed', 'accepted') AND landed_at >= ?1 GROUP BY 1
UNION ALL SELECT substr(updated_at, 1, 13), COUNT(*) FROM sub_queue WHERE state = 'rejected' AND updated_at >= ?1 AND (${withdrawnSql()}) IS NOT TRUE GROUP BY 1`;

type Db = { prepare(sql: string): { bind(...a: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
async function db(): Promise<Db | null> {
  try {
    return ((await import("cloudflare:workers")) as unknown as { env: { SUBMISSIONS?: Db } }).env.SUBMISSIONS ?? null;
  } catch {
    return null;
  }
}

const readLine = () => cachedJSON<SiteLineLike>("site-wait-line:v1", 600, async () => {
  const d = await db();
  if (!d) throw new Error("no SUBMISSIONS binding");
  const { results } = await d.prepare(WAIT_LINE_SQL).bind().all<{ b: number; n: number }>();
  return { buckets: results.map((r): [number, number] => [r.b, r.n]), total: results.reduce((a, r) => a + r.n, 0) };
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
  const d = await db();
  if (!d) throw new Error("no SUBMISSIONS binding");
  const now = Date.now(), from = new Date((Math.floor(now / 3600_000) - 24) * 3600_000).toISOString();
  const { results } = await d.prepare(WAIT_HOURS_SQL).bind(from).all<{ hour: string; n: number }>();
  return hoursOf(results, now);
}, { staleFor: 1800, global: true });

/** The waiting-time line of receipt `seq`, or null (off, unreadable, late). */
export async function siteWait(seq: number): Promise<SiteWait | null> {
  if (!siteWaitOn() || !Number.isFinite(seq)) return null;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const read = Promise.all([readLine(), readHours()]).then(([l, h]) => siteWaitOf(l, h, seq)).catch((e) => { console.error("site wait", e); return null; });
  try {
    return await Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), WAIT_MS); })]);
  } finally {
    clearTimeout(timer);
  }
}
