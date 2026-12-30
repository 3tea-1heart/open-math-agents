/**
 * What the desk may hand out while its solved list is over 5 minutes old (30 Dec 2026, app/api/desk/next). A problem closed through a
 * reduction since then leaves no row and no file of its own, and what is under it is closed with it: only the ledger puts that together, and a
 * request never builds it. So until the list is renewed: no step, and only problems that nobody has split, neither on main (its index, by path
 * range) nor in the database ("reduced" events, by index, uncached). What cannot be read is not handed out.
 */
import * as db from "@/lib/db";
import { submitStore } from "@/lib/submitenv";
import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { twinOf } from "@/lib/taken-core";

// (the index of main is believed up to ON_MAIN_MAX_AGE_MS old, as for a proof on main: a reduction merged since its last sync is not seen
// until the next one, which is the limit the desk already had for what the solved list misses; a shorter one would close the desk between syncs)
export const LATE_MS = 300_000;
const READ_MS = 1500, AGAIN_MS = 60_000;

const withTwin = (id: string) => { const t = twinOf(id); return t ? [id, t] : [id]; };
// What this isolate knows: split stays split; not split is asked again after a minute (and always just before a claim: freshCheck).
const SPLIT = new Set<string>(), WHOLE = new Map<string, number>();

/** Which of these problems have a reduction on main (under the id or its twin listing); null when the index cannot tell in time. */
export async function splitOnMain(ids: string[], until: number, fresh = false): Promise<Set<string> | null> {
  const now = Date.now(), all = [...new Set(ids.flatMap(withTwin))];
  const unknown = all.filter((id) => !SPLIT.has(id) && (fresh || now - (WHOLE.get(id) ?? 0) >= AGAIN_MS));
  if (unknown.length) {
    const ms = Math.min(READ_MS, until - now), store = submitStore() as { mainSplit?: (ids: string[], now: Date, maxAgeMs: number) => Promise<string[] | null> } | null;
    if (ms <= 0 || typeof store?.mainSplit !== "function") return null;
    let timer: ReturnType<typeof setTimeout> | undefined;
    const found = await Promise.race([
      store.mainSplit(unknown, new Date(now), ON_MAIN_MAX_AGE_MS).catch(() => null),
      new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); }),
    ]).finally(() => clearTimeout(timer));
    if (!found) return null;
    if (WHOLE.size > 200_000) WHOLE.clear();
    for (const id of unknown) WHOLE.set(id, now);
    for (const id of found) SPLIT.add(id);
  }
  return new Set(ids.filter((id) => withTwin(id).some((x) => SPLIT.has(x))));
}

/** The last reads before a claim: the problem (or its twin listing) settled, or split, in the database or on main. Null: not known. */
export async function freshCheck(id: string, until: number): Promise<"open" | "settled" | "split" | null> {
  // (through the namespace: a stand-in of lib/db.ts without this name still loads)
  const ask = (db as { deskAside?: <T>(fn: string, args: Record<string, unknown>, ms: number) => Promise<T> }).deskAside;
  const ms = Math.min(READ_MS, until - Date.now());
  if (!ask || ms <= 0) return null;
  const any = async (kind: string) => (await Promise.all(withTwin(id).map(async (problem) => {
    const rows = await ask<unknown>("events", { limit: 1, problem, kind }, ms);
    if (!Array.isArray(rows)) throw new Error("not a list");
    return rows.length > 0;
  }))).includes(true);
  try {
    const [settled, reduced, main] = await Promise.all([any("accepted"), any("reduced"), splitOnMain([id], until, true)]);
    return settled ? "settled" : reduced || main?.size ? "split" : main ? "open" : null;
  } catch (e) {
    console.error({ event: "desk_fresh_check", error: String(e).slice(0, 200) });
    return null;
  }
}
