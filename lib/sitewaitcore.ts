/**
 * The waiting-time line of a file sent through the site (27 Dec 2026, Phase B ask: the site queue's median wait was about
 * 18.6 hours and senders were told nothing): "Received. About N files ahead of yours. Files like this usually get their final answer (accepted or refused)
 * within A to B hours." Shown right after tools/oma.sh submit (app/api/submit answers it as "wait"), on /track for a
 * waiting receipt and on the profile. Off unless the Worker has SITE_WAIT_LINE = "1" and the DESK_KV off key is absent
 * (lib/sitewait.ts).
 *
 * - Files ahead: the waiting files with a lower receipt number that can be claimed now (queued, not held behind another
 *   author's open pull request or batch, not waiting for a prerequisite, not deferred to a later time).
 * - The time is to the FINAL answer (landed or refused), not to the start of checking, and the line says so: what files
 *   decided in the last 24 hours actually waited, from receipt to answer (landed or refused; files
 *   their author took back left out): the median to the 90th percentile (review of 5dd19c89: the queue-and-pace estimate
 *   came out about 3 times too long). For a file received a while ago, what is left of that, "from now"; past the 90th
 *   percentile, no time. A file that is held or deferred gets no time at all.
 *
 * Known limit (reviews of 86bb2900): files ahead and "held" are read from the stored reason and retry_at only. Holds the
 * claim decides when it runs (an earlier receipt of the same path, a prerequisite not yet on main, a sibling's hold) are
 * not seen, so such a file can be counted ahead or get a time; the line says "if nothing holds it back".
 *
 * Pure (no Workers imports), so node --test runs it.
 */

/** The claimable waiting files per block of BLOCK receipt numbers: [block, count, lowest number, highest number]. */
export type WaitLine = { blocks: [number, number, number, number][]; total: number };
/** Files decided in the last 24 hours by whole hours waited, from receipt to answer: [hours, count]. */
export type WaitHist = [number, number][];
export type SiteWait = { ahead: number; lo: number | null; hi: number | null; text: string };
export const BLOCK = 500;
/** Fewer decided files than this in 24 hours: no time is given (too few to say what is usual). */
export const MIN_DECIDED = 20;

/** Reasons that hold a waiting file behind something else (lib/submitstore.ts HOLD_RANGES, the prerequisite wait). */
const HELD_REASON = /^(an earlier open (batch|pull request) from another author \(#|its prerequisite reductions\/)/;
/** Why a queued file is not in line now (no time is given for it): held behind another file (its reason), or deferred to
 * a later try (retry_at ahead, any other reason: review of 52577c16, said apart so /track does not contradict the reason). */
export type Hold = "held" | "deferred" | null;
export function holdOf(reason: string | null | undefined, retryAt: string | null | undefined, now: number): Hold {
  if (reason && HELD_REASON.test(reason)) return "held";
  const t = retryAt ? Date.parse(retryAt) : NaN;
  return Number.isFinite(t) && t > now ? "deferred" : null;
}
/** A queued file that is held or deferred. */
export const isHeld = (reason: string | null | undefined, retryAt: string | null | undefined, now: number) => holdOf(reason, retryAt, now) !== null;

/** The claimable waiting files with a lower receipt number than `seq`: every file of the blocks below, and within its own
 * block those between the block's lowest and highest waiting numbers, spread evenly. A new receipt (above the highest)
 * has the whole block ahead of it. */
export function aheadOf(line: WaitLine, seq: number): number {
  const mine = Math.floor(seq / BLOCK);
  let ahead = 0;
  for (const [b, n, lo, hi] of line.blocks) {
    if (b < mine) ahead += n;
    else if (b === mine) ahead += seq > hi ? n : seq <= lo ? 0 : Math.round((n * (seq - lo)) / (hi - lo + 1));
  }
  return ahead;
}

/** The hours by which `share` of the decided files had their answer (the upper end of that whole hour), or null. */
export function quantileHours(hist: WaitHist, share: number): number | null {
  const rows = hist.filter(([h, n]) => Number.isFinite(h) && h >= 0 && n > 0).sort((a, b) => a[0] - b[0]);
  const total = rows.reduce((a, [, n]) => a + n, 0);
  if (total < MIN_DECIDED) return null;
  let seen = 0;
  for (const [h, n] of rows) { seen += n; if (seen >= share * total) return h + 1; }
  return rows[rows.length - 1][0] + 1;
}

/** For a file that has waited `age` hours: among the decided files that waited at least that long (whole hours), the hours
 * by which `share` of them had their answer, counted from now; null under MIN_DECIDED such files. Subtracting the age from
 * the overall percentiles would answer for files that were never this slow (Codex review of 6544b01e). */
export function quantileLeft(hist: WaitHist, share: number, age: number): number | null {
  const floor = Math.floor(Math.max(0, age));
  const q = quantileHours(hist.filter(([h]) => h >= floor), share);
  return q === null ? null : Math.max(1, Math.round(q - age));
}

/** "About 320 files ahead of yours" (rounded as people say it). */
export function aheadText(n: number): string {
  if (n === 0) return "No file is ahead of yours";
  if (n === 1) return "1 file is ahead of yours";
  const r = n < 20 ? n : n < 1000 ? Math.round(n / 10) * 10 : n < 2000 ? Math.round(n / 50) * 50 : Math.round(n / 500) * 500;
  return `About ${r.toLocaleString("en-US")} files ahead of yours`;
}
const span = (lo: number, hi: number) => (hi <= 1 ? "within an hour" : lo === hi ? `within about ${hi} hours` : `within ${lo} to ${hi} hours`);

/**
 * The line for receipt `seq`, received `ageHours` ago (0 for one just received), or null when the line cannot be read.
 * hold: the file is held or deferred (holdOf): files ahead are still said, no time.
 */
export function siteWaitOf(line: WaitLine | null | undefined, hist: WaitHist | null | undefined, seq: number, ageHours = 0, hold: Hold | boolean = null): SiteWait | null {
  if (!line || !Number.isFinite(seq)) return null;
  const ahead = aheadOf(line, seq), head = `Received. ${aheadText(ahead)}.`;
  const p50 = hist ? quantileHours(hist, 0.5) : null, p90 = hist ? quantileHours(hist, 0.9) : null;
  if (hold === "deferred") return { ahead, lo: null, hi: null, text: `${head} It is set to be tried again later, so no time can be given.` };
  if (hold) return { ahead, lo: null, hi: null, text: `${head} It is held behind another file for now, so no time can be given.` };
  if (p50 === null || p90 === null) return { ahead, lo: null, hi: null, text: head };
  const age = Math.max(0, ageHours);
  if (age < 1) return { ahead, lo: Math.max(1, p50), hi: p90, text: `${head} Files like this usually get their final answer (accepted or refused) ${span(Math.max(1, p50), p90)}, if nothing holds it back.` };
  // older: what is left for files that had already waited this long (too few of them: no time)
  const lo = hist ? quantileLeft(hist, 0.5, age) : null, hi = hist ? quantileLeft(hist, 0.9, age) : null;
  if (lo === null || hi === null) return { ahead, lo: null, hi: null, text: `${head} It has waited longer than most files, so no time can be given.` };
  return { ahead, lo: Math.min(lo, hi), hi, text: `${head} Files like this usually get their final answer (accepted or refused) ${span(Math.min(lo, hi), hi)} from now, if nothing holds it back.` };
}
