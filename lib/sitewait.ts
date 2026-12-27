/**
 * The Workers side of lib/sitewaitcore.ts: the switches and the reads of the site's queue (D1 SUBMISSIONS). Three are
 * shared, each kept 10 minutes for the whole network (cachedJSON global): the claimable waiting files per block, what files
 * decided in the last 24 hours waited (by whole hours), and each person's newest waiting receipt (for the profile, one
 * table for everybody, as lib/waiting.ts). /track also reads the state of the receipts it shows, by primary key.
 *
 * A request waits at most WAIT_MS for them: past it, or on any error, no line (null), and nothing else changes; a read cut
 * short goes on behind the answer (inBackground), so the next request finds it kept. After a failed read this isolate asks
 * the database nothing for PAUSE_MS. Switched off, nothing here reads anything but the switch.
 *
 * Switches: the Worker variable SITE_WAIT_LINE = "1" turns it on (declared "0"); the DESK_KV key WAIT_LINE_OFF_KEY (any
 * value; no deploy needed, kept across the hourly one) turns it off whatever the variable says.
 */
import { cachedJSON, inBackground } from "@/lib/edgecache";
import { BLOCK, holdOf, siteWaitOf, type SiteWait, type WaitHist, type WaitLine } from "@/lib/sitewaitcore";
import { withdrawnSql } from "@/lib/withdrawcore";

export const WAIT_LINE_OFF_KEY = "site:wait-line-off:v1";
export const WAIT_MS = 800;
export const PAUSE_MS = 60_000;
/** Kept for tests: until when this isolate asks the database nothing. */
export const waitPause = { until: 0 };

/** The variable alone (no read). */
export const siteWaitOn = () => process.env.SITE_WAIT_LINE === "1";

type KV = { get(k: string, o: { type: "text"; cacheTtl: number }): Promise<string | null> };
type Db = { prepare(sql: string): { bind(...a: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };
type Env = { SUBMISSIONS?: Db; DESK_KV?: KV };
async function workerEnv(): Promise<Env> {
  try {
    return ((await import("cloudflare:workers")) as unknown as { env: Env }).env ?? {};
  } catch {
    return {};
  }
}
async function db(): Promise<Db> {
  const d = (await workerEnv()).SUBMISSIONS;
  if (!d) throw new Error("no SUBMISSIONS binding");
  return d;
}

/** On: the variable is "1", the off key is absent, and no read failed in the last PAUSE_MS. The off key is read within
 * WAIT_MS; a KV error or a late answer counts as off (review of 52577c16: a hung read must not hold POST /api/submit, and
 * a failing KV must not turn the line back on). */
export async function siteWaitLive(deadline = Date.now() + WAIT_MS): Promise<boolean> {
  if (!siteWaitOn() || Date.now() < waitPause.until) return false;
  const kv = (await workerEnv()).DESK_KV;
  if (!kv) return true;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const late = Symbol("late"), failed = Symbol("failed");
  try {
    const off = await Promise.race([kv.get(WAIT_LINE_OFF_KEY, { type: "text", cacheTtl: 60 }).catch(() => failed),
      new Promise<symbol>((res) => { timer = setTimeout(() => res(late), Math.max(0, deadline - Date.now())); })]);
    return off === null;
  } finally {
    clearTimeout(timer);
  }
}

/** Queued and in line now: not held behind another author's open pull request or batch (lib/submitstore.ts HOLD_RANGES),
 * not waiting for a prerequisite, not deferred to a later time. */
const IN_LINE = `state = 'queued' AND NOT (coalesce(reason, '') >= 'an earlier open batch from another author (#' AND coalesce(reason, '') < 'an earlier open batch from another author ($')
  AND NOT (coalesce(reason, '') >= 'an earlier open pull request from another author (#' AND coalesce(reason, '') < 'an earlier open pull request from another author ($')
  AND NOT (coalesce(reason, '') >= 'its prerequisite reductions/' AND coalesce(reason, '') < 'its prerequisite reductions0')
  AND (retry_at IS NULL OR retry_at <= ?1)`;
/** Index sub_queue_state (state, seq). */
export const WAIT_LINE_SQL = `SELECT seq / ${BLOCK} AS b, COUNT(*) AS n, MIN(seq) AS lo, MAX(seq) AS hi FROM sub_queue WHERE ${IN_LINE} GROUP BY 1 ORDER BY 1`;
/** What files decided in the last 24 hours waited, from receipt to answer, by whole hours: landed (or accepted, with its
 * landing time) or refused (not taken back by its author); each receipt looked up by its number. Whole seconds first,
 * so that a wait of exactly 20 hours is not read as 19.999. INDEXED BY the partial indexes of
 * migrations/submissions/0021 (SQLite would otherwise pick sub_queue_state and read every decided row ever made, review
 * r2 of 52577c16); without 0021 the read fails, so no line and the PAUSE_MS pause, never a scan of all history. */
export const WAIT_HIST_SQL = `SELECT CAST(round((julianday(x.d) - julianday(r.received_at)) * 86400) AS INTEGER) / 3600 AS h, COUNT(*) AS n FROM (
  SELECT seq, landed_at AS d FROM sub_queue INDEXED BY sub_queue_landed_at WHERE state IN ('landed', 'accepted') AND landed_at >= ?1
  UNION ALL SELECT seq, updated_at FROM sub_queue INDEXED BY sub_queue_rejected_at WHERE state = 'rejected' AND updated_at >= ?1 AND (${withdrawnSql()}) IS NOT TRUE
) x CROSS JOIN sub_receipts r ON r.seq = x.seq GROUP BY 1`;
/**
 * Holds the claim decides when it runs, with no reason or deferral stored on the row (lib/submitstore.ts; Codex review of
 * 6544b01e), for a row t (seq, path): an earlier receipt of the same path still waiting or being checked (index
 * sub_receipts_path), or a prerequisite recorded for it (sub_prereq, by primary key: a proof received before its statement
 * or reduction was on main; the hold lifts once that lands, so this may say held a little longer than the claim does).
 * Such a file gets no time. A submission held because of a sibling is not told apart.
 */
const CLAIM_HELD = `(EXISTS (SELECT 1 FROM sub_receipts e CROSS JOIN sub_queue eq ON eq.seq = e.seq WHERE e.path = t.path AND e.seq < t.seq
    AND eq.state IN ('queued', 'claimed')) OR EXISTS (SELECT 1 FROM sub_prereq p WHERE p.seq = t.seq))`;
/** Each person's newest queued receipt, with its reason, deferral, receipt time and path (SQLite takes these from the row of
 * the MAX), and whether the claim holds it (CLAIM_HELD, for those rows only): one range of sub_queue_state, each receipt looked up by its number (as lib/waitingcore.ts WAITING_SENT_SQL). */
export const WAIT_NEWEST_SQL = `SELECT t.h, t.seq AS s, t.reason, t.retry_at, t.at, ${CLAIM_HELD} AS held FROM (
  SELECT lower(r.handle) AS h, MAX(q.seq) AS seq, q.reason AS reason, q.retry_at AS retry_at, r.received_at AS at, r.path AS path
  FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq WHERE q.state = 'queued' GROUP BY 1) t`;

/** A read of the database for the shared tables, foreground or a stale value's background refresh (cachedJSON swallows
 * the latter's errors): nothing while paused, and a failure starts the pause (Codex review of 6544b01e). */
const guarded = <T>(compute: () => Promise<T>) => async (): Promise<T> => {
  if (Date.now() < waitPause.until) throw new Error("site wait reads paused");
  try {
    return await compute();
  } catch (e) {
    waitPause.until = Date.now() + PAUSE_MS;
    throw e;
  }
};
const readLine = () => cachedJSON<WaitLine>("site-wait-line:v3", 600, guarded(async () => {
  const { results } = await (await db()).prepare(WAIT_LINE_SQL).bind(new Date().toISOString()).all<{ b: number; n: number; lo: number; hi: number }>();
  return { blocks: results.map((r): [number, number, number, number] => [r.b, r.n, r.lo, r.hi]), total: results.reduce((a, r) => a + r.n, 0) };
}), { staleFor: 1800, global: true });
const readHist = () => cachedJSON<WaitHist>("site-wait-hist:v1", 600, guarded(async () => {
  const from = new Date(Date.now() - 24 * 3600_000).toISOString();
  const { results } = await (await db()).prepare(WAIT_HIST_SQL).bind(from).all<{ h: number | null; n: number }>();
  return results.filter((r) => r.h !== null && r.h >= 0).map((r): [number, number] => [Number(r.h), Number(r.n)]);
}), { staleFor: 1800, global: true });
type Newest = Record<string, [number, string | null, string | null, string | null, number?]>;
const readNewest = () => cachedJSON<Newest>("site-wait-newest:v3", 600, guarded(async () => {
  const { results } = await (await db()).prepare(WAIT_NEWEST_SQL).bind().all<{ h: string | null; s: number; reason: string | null; retry_at: string | null; at: string | null; held: number }>();
  const out: Newest = Object.create(null);
  for (const r of results) if (r.h && Number.isSafeInteger(r.s)) out[r.h] = [r.s, r.reason, r.retry_at, r.at, r.held ? 1 : 0];
  return out;
}), { staleFor: 1800, global: true });

/** `p` if it answers by `deadline` (one per request, the off key's read included: Codex review of 6544b01e), else null;
 * it goes on behind the answer either way. A failure pauses the reads. */
async function inTime<T>(p: Promise<T>, label: string, deadline: number): Promise<T | null> {
  const kept = p.catch((e) => { waitPause.until = Date.now() + PAUSE_MS; throw e; });
  inBackground(kept, label);
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([kept.catch(() => null), new Promise<null>((res) => { timer = setTimeout(() => res(null), Math.max(0, deadline - Date.now())); })]);
  } finally {
    clearTimeout(timer);
  }
}
const queueView = (deadline: number) => inTime(Promise.all([readLine(), readHist()]), "site wait", deadline);
const ageOf = (at: string | null | undefined, now: number) => { const t = at ? Date.parse(at) : NaN; return Number.isFinite(t) ? Math.max(0, (now - t) / 3600_000) : 0; };

/** The line of a receipt just given (app/api/submit), or null (off, unreadable, late). */
export async function siteWait(seq: number): Promise<SiteWait | null> {
  const deadline = Date.now() + WAIT_MS;
  if (!Number.isFinite(seq) || !(await siteWaitLive(deadline))) return null;
  const q = await queueView(deadline);
  return q ? siteWaitOf(q[0], q[1], seq) : null;
}

/** The lines of receipts shown on /track ({seq, receivedAt}): one read of the queue for all, and of their own rows by
 * primary key (held or deferred: no time; claimed by a checking server or decided: no line). Empty when off or unreadable. */
export async function siteWaits(items: readonly { seq: number; receivedAt?: string }[]): Promise<Map<number, SiteWait>> {
  const out = new Map<number, SiteWait>();
  // a batch holds up to 200 files (tools/oma.sh): read their rows 100 at a time (D1's limit on bound values)
  const seqs = [...new Set(items.map((x) => x.seq).filter((s) => Number.isSafeInteger(s)))].slice(0, 200);
  const deadline = Date.now() + WAIT_MS;
  if (!seqs.length || !(await siteWaitLive(deadline))) return out;
  type Row = { seq: number; state: string; reason: string | null; retry_at: string | null; held: number };
  const chunks: number[][] = [];
  for (let i = 0; i < seqs.length; i += 100) chunks.push(seqs.slice(i, i + 100));
  const rowsRead = db().then((d) => Promise.all(chunks.map((c) => d.prepare(`SELECT t.seq, t.state, t.reason, t.retry_at, ${CLAIM_HELD} AS held FROM (
      SELECT q.seq, q.state, q.reason, q.retry_at, r.path FROM sub_queue q CROSS JOIN sub_receipts r ON r.seq = q.seq WHERE q.seq IN (${c.map(() => "?").join(", ")})) t`)
    .bind(...c).all<Row>()))).then((rs) => rs.flatMap((r) => r.results));
  const [q, rows] = await Promise.all([queueView(deadline), inTime(rowsRead, "site wait rows", deadline)]);
  if (!q || !rows) return out;
  const now = Date.now(), by = new Map(rows.map((r) => [r.seq, r]));
  for (const x of items) {
    const r = by.get(x.seq);
    if (!r || r.state !== "queued") continue;
    const w = siteWaitOf(q[0], q[1], x.seq, ageOf(x.receivedAt, now), holdOf(r.reason, r.retry_at, now) ?? (r.held ? "held" : null));
    if (w) out.set(x.seq, w);
  }
  return out;
}

/** The line of this person's newest queued receipt, from the shared table; null when off, none waits, or unreadable. */
export async function newestWait(handle: string): Promise<SiteWait | null> {
  const deadline = Date.now() + WAIT_MS;
  if (!(await siteWaitLive(deadline))) return null;
  const [t, q] = await Promise.all([inTime(readNewest(), "site wait newest", deadline), queueView(deadline)]);
  const h = handle.toLowerCase(), row = t && Object.hasOwn(t, h) ? t[h] : null;
  if (!row || !q) return null;
  const now = Date.now();
  return siteWaitOf(q[0], q[1], row[0], ageOf(row[3], now), holdOf(row[1], row[2], now) ?? (row[4] ? "held" : null));
}
