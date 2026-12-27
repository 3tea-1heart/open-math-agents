/**
 * The waiting-time line of a file sent through the site (27 Dec 2026, Phase B ask: the site queue's median wait was about
 * 18.6 hours and senders were told nothing): "received, N files ahead, usually about X hours". Shown right after
 * tools/oma.sh submit (app/api/submit answers it as "wait"), on /track for a waiting receipt and on the profile
 * (components/SiteWaitLine.tsx). Off unless the Worker has SITE_WAIT_LINE = "1" (lib/sitewait.ts).
 *
 * The estimate is the one of the person's own page (lib/waitcore.ts siteRange): the queue's order is loose, so a file counts
 * for half the queue plus half its place, at the mean pace of the files decided per hour in the last 24 hours. Its near end
 * is half that time; "usually about" is that time itself. Never a promise: no line when the pace cannot be read.
 *
 * Pure (no Workers imports), so node --test runs it.
 */
import { placeIn, type SiteHourLike, type SiteLineLike } from "@/lib/waitcore";

export type SiteWait = { ahead: number; hours: number; text: string };

/** "under an hour", "about 3 hours", "about 2 days" (one figure, rounded as people say it). */
export function roughHours(h: number): string {
  if (!(h >= 1)) return "under an hour";
  if (h < 48) return `about ${Math.round(h)} hour${Math.round(h) === 1 ? "" : "s"}`;
  return `about ${Math.round(h / 24)} days`;
}

/** The line for receipt `seq`, or null when the queue's shape or pace cannot be read. */
export function siteWaitOf(line: SiteLineLike | null | undefined, hours: SiteHourLike[] | null | undefined, seq: number): SiteWait | null {
  if (!line || !hours?.length || !Number.isFinite(seq)) return null;
  const per = hours.map((h) => h.landed + h.rejected), mean = per.reduce((a, b) => a + b, 0) / per.length;
  if (!(mean >= 1)) return null;
  const place = placeIn(line, seq), ahead = Math.max(0, place - 1);
  const typical = ((Math.max(line.total, place) + place) / 2) / mean;
  const when = roughHours(typical);
  return { ahead, hours: Math.round(typical * 10) / 10,
    text: `received, ${ahead.toLocaleString("en-US")} file${ahead === 1 ? "" : "s"} ahead, usually ${when}` };
}
