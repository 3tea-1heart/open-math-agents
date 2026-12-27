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
const UNKNOWN = "onmain: no usable index";
let kept: { at: number; set: ReadonlySet<string> | null; known: boolean } | null = null;
let reading: Promise<ReadonlySet<string> | null> | null = null;

export function proofsOnMainSet(): Promise<ReadonlySet<string> | null> {
  if (kept && Date.now() - kept.at < (kept.known ? ON_MAIN_SET_TTL_S : ON_MAIN_RETRY_S) * 1000) return Promise.resolve(kept.set);
  reading ??= (async () => {
    try {
      // (loaded here, not at the top: the Workers modules stay out of the pure pages' and briefs' tests, which then read null: today's display)
      const [{ cachedJSON }, { submitStore }] = await Promise.all([import("@/lib/edgecache"), import("@/lib/submitenv")]);
      // (v2: the 24 h display limit, and no stored null; v1 copies could hold a null for five minutes)
      const ids = await cachedJSON<string[]>("onmain-proofs:v2", ON_MAIN_SET_TTL_S, async () => {
        const store = submitStore();
        const got = store && typeof store.mainProofIds === "function" ? await store.mainProofIds(new Date(), ON_MAIN_DISPLAY_MAX_AGE_MS) : null;
        if (!Array.isArray(got) || !got.length) throw new Error(UNKNOWN);   // (thrown, not returned: never stored)
        return got;
      });
      if (!Array.isArray(ids) || !ids.length) throw new Error(UNKNOWN);
      kept = { at: Date.now(), set: new Set(ids), known: true };
      return kept.set;
    } catch {
      kept = { at: Date.now(), set: kept?.set ?? null, known: false };
      return kept.set;
    } finally {
      reading = null;
    }
  })();
  return reading;
}

/** proofsOnMainSet within `ms` (null past it, or on any error: today's display). */
export async function proofsOnMainSoon(ms = 3_000): Promise<ReadonlySet<string> | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  try {
    return await Promise.race([proofsOnMainSet().catch(() => null), new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); })]);
  } finally {
    clearTimeout(timer);
  }
}

/**
 * What settles `id` on main (itself or a step's nearest ancestor), or null (none, or not known now: today's display). For one page or
 * brief: ONE indexed read of the id's own few paths (store.mainSnapshot), never the whole set, which only the lists need (memory).
 */
export async function provedOnMain(id: string, ms = 3_000): Promise<string | null> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const read = async (): Promise<string | null> => {
    try {
      const { submitStore } = await import("@/lib/submitenv");
      const store = submitStore();
      if (!store) return null;
      const chain = selfAndAncestors(id);
      const snap = await store.mainSnapshot(chain.map((x) => `proofs/${x}.lean`), new Date(), ON_MAIN_DISPLAY_MAX_AGE_MS);
      return snap ? chain.find((x) => snap.files.has(`proofs/${x}.lean`)) ?? null : null;
    } catch {
      return null;
    }
  };
  try {
    return await Promise.race([read(), new Promise<null>((res) => { timer = setTimeout(() => res(null), ms); })]);
  } finally {
    clearTimeout(timer);
  }
}

/** The lists' solved set: the credit rows' and main's (lib/onmain-core.ts withOnMain); the same set when main's is not known. */
export async function solvedWithMain(solved: ReadonlySet<string>, ms?: number): Promise<ReadonlySet<string>> {
  return withOnMain(solved, await proofsOnMainSoon(ms));
}
