import { ON_MAIN_DISPLAY_MAX_AGE_MS, selfAndAncestors, withOnMain } from "@/lib/onmain-core";

/**
 * The ids (problems and steps) whose proofs/<id>.lean is in main's index, for the pages and lists (lib/onmain-core.ts says why).
 * ONE set for every page and list: read in a few paged reads of paths (store.mainProofIds), shared through the data centre for
 * ON_MAIN_SET_TTL_S (cachedJSON) and kept in this isolate as long, never one read per problem. Null when the index cannot be read
 * or is older than the display limit (ON_MAIN_DISPLAY_MAX_AGE_MS, 24 h): the pages then show exactly what they did before, with no error.
 * An unknown set is NEVER kept: not in the data centre (the read throws, so cachedJSON stores nothing) and in this isolate only
 * ON_MAIN_RETRY_S, so one failed or stale read does not hide main for five minutes. A set read earlier is still served meanwhile.
 */
export const ON_MAIN_SET_TTL_S = 300;
export const ON_MAIN_RETRY_S = 30;
/** Past ON_MAIN_SET_TTL_S the last set read is still served up to this long while a new one is read behind it. Without it a failed
 * or slow read shows the counts without main: thousands more "open" problems (28 Dec: reported as 18,000, then 24,000). */
export const ON_MAIN_SET_STALE_S = 6 * 3600;
const UNKNOWN = "onmain: no usable index";
let kept: { at: number; set: ReadonlySet<string> | null; known: boolean } | null = null;
// The read in flight, with when it started: one older than READ_MAX_MS is not joined (a request whose work was dropped can leave it
// never settling), as edgecache's FLIGHT_MAX_MS.
const READ_MAX_MS = 15_000;
let reading: { p: Promise<ReadonlySet<string> | null>; at: number } | null = null;

export function proofsOnMainSet(): Promise<ReadonlySet<string> | null> {
  if (kept && Date.now() - kept.at < (kept.known ? ON_MAIN_SET_TTL_S : ON_MAIN_RETRY_S) * 1000) return Promise.resolve(kept.set);
  if (reading && Date.now() - reading.at <= READ_MAX_MS) return reading.p;
  const mine: { p: Promise<ReadonlySet<string> | null>; at: number } = { at: Date.now(), p: null as unknown as Promise<ReadonlySet<string> | null> };
  reading = mine;
  mine.p = (async () => {
    try {
      // (loaded here, not at the top: the Workers modules stay out of the pure pages' and briefs' tests, which then read null: today's display)
      const [{ cachedJSON }, { submitStore }] = await Promise.all([import("@/lib/edgecache"), import("@/lib/submitenv")]);
      // (v2: the 24 h display limit, and no stored null; v1 copies could hold a null for five minutes)
      const ids = await cachedJSON<string[]>("onmain-proofs:v2", ON_MAIN_SET_TTL_S, async () => {
        const store = submitStore();
        const got = store && typeof store.mainProofIds === "function" ? await store.mainProofIds(new Date(), ON_MAIN_DISPLAY_MAX_AGE_MS) : null;
        if (!Array.isArray(got) || !got.length) throw new Error(UNKNOWN);   // (thrown, not returned: never stored)
        return got;
      }, { staleFor: ON_MAIN_SET_STALE_S, global: true });   // (global: a data centre with no copy takes the network's, not "no set")
      if (!Array.isArray(ids) || !ids.length) throw new Error(UNKNOWN);
      kept = { at: Date.now(), set: new Set(ids), known: true };
      return kept.set;
    } catch {
      kept = { at: Date.now(), set: kept?.set ?? null, known: false };
      return kept.set;
    } finally {
      if (reading === mine) reading = null;
    }
  })();
  return mine.p;
}

/** proofsOnMainSet within `ms`; past it, the set this isolate read last (null if none, or on any error: today's display). */
export async function proofsOnMainSoon(ms = 3_000): Promise<ReadonlySet<string> | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([proofsOnMainSet().catch(() => kept?.set ?? null), new Promise<ReadonlySet<string> | null>((res) => { timer = setTimeout(() => res(kept?.set ?? null), ms); })]);
  } finally {
    clearTimeout(timer);
  }
}

/**
 * What settles `id` on main (itself or a step's nearest ancestor); null when main's index was read and has none (or there is no
 * store: the feature is off); undefined when it is not known now (no usable index, an error or past `ms`): the page shows today's display, and an answer that is
 * cached must not be stored as known (/api/problems/<id> marks it unread). For one page or brief: ONE indexed read of the id's own
 * few paths (store.mainSnapshot), never the whole set, which only the lists need (memory).
 */
export async function provedOnMain(id: string, ms = 3_000): Promise<string | null | undefined> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const read = async (): Promise<string | null | undefined> => {
    let store;
    try {
      store = (await import("@/lib/submitenv")).submitStore();
    } catch {
      return null;   // (no Workers environment, as in the pages' tests: the feature is off)
    }
    try {
      if (!store) return null;   // (no store on this deployment: the feature is off, today's display, which may be cached)
      const chain = selfAndAncestors(id);
      const snap = await store.mainSnapshot(chain.map((x) => `proofs/${x}.lean`), new Date(), ON_MAIN_DISPLAY_MAX_AGE_MS);
      return snap ? chain.find((x) => snap.files.has(`proofs/${x}.lean`)) ?? null : undefined;
    } catch {
      return undefined;
    }
  };
  try {
    return await Promise.race([read(), new Promise<undefined>((res) => { timer = setTimeout(() => res(undefined), ms); })]);
  } finally {
    clearTimeout(timer);
  }
}

/** The lists' solved set: the credit rows' and main's (lib/onmain-core.ts withOnMain); the same set when main's is not known. */
export async function solvedWithMain(solved: ReadonlySet<string>, ms?: number): Promise<ReadonlySet<string>> {
  return withOnMain(solved, await proofsOnMainSoon(ms));
}
