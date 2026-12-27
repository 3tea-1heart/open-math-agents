import { ON_MAIN_MAX_AGE_MS } from "@/lib/deskonmain";
import { selfAndAncestors, withOnMain } from "@/lib/onmain-core";

/**
 * The ids (problems and steps) whose proofs/<id>.lean is in main's index, for the pages and lists (lib/onmain-core.ts says why).
 * ONE set for every page and list: read in a few paged reads of paths (store.mainProofIds), shared through the data centre for
 * ON_MAIN_SET_TTL_S (cachedJSON) and kept in this isolate as long, never one read per problem. Null when the index cannot be read
 * or is older than the desk's limit (ON_MAIN_MAX_AGE_MS): the pages then show exactly what they did before, with no error.
 */
export const ON_MAIN_SET_TTL_S = 300;
let kept: { at: number; set: ReadonlySet<string> | null } | null = null;
let reading: Promise<ReadonlySet<string> | null> | null = null;

export function proofsOnMainSet(): Promise<ReadonlySet<string> | null> {
  if (kept && Date.now() - kept.at < ON_MAIN_SET_TTL_S * 1000) return Promise.resolve(kept.set);
  reading ??= (async () => {
    try {
      // (loaded here, not at the top: the Workers modules stay out of the pure pages' and briefs' tests, which then read null: today's display)
      const [{ cachedJSON }, { submitStore }] = await Promise.all([import("@/lib/edgecache"), import("@/lib/submitenv")]);
      const ids = await cachedJSON<string[] | null>("onmain-proofs:v1", ON_MAIN_SET_TTL_S, async () => {
        const store = submitStore();
        if (!store || typeof store.mainProofIds !== "function") return null;
        return await store.mainProofIds(new Date(), ON_MAIN_MAX_AGE_MS);
      });
      const set = Array.isArray(ids) && ids.length ? new Set(ids) : null;
      kept = { at: Date.now(), set: set ?? kept?.set ?? null };
      return kept.set;
    } catch {
      kept = { at: Date.now(), set: kept?.set ?? null };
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
      const snap = await store.mainSnapshot(chain.map((x) => `proofs/${x}.lean`), new Date(), ON_MAIN_MAX_AGE_MS);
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
