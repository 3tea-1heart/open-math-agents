import { env as cfEnv } from "cloudflare:workers";
import { honestOn } from "@/lib/easiestcore";
import { joinFlight, type Flight } from "@/lib/edgecache";

/**
 * SEARCH_EASIEST_HONEST (cloudflare.config.ts, "0" by default): "1" turns on the honest "easiest" order (lib/easiestcore.ts) for
 * /search, /api/problems, the lists of the home and program pages and the MCP tool lts_next_problems (its default order), and the
 * words that go with it: "Lowest estimated difficulty (a guess)", and "est. difficulty" on each row of that list.
 * "0" (or unset) keeps the old order and words. Neither the difficulty nor the points change either way.
 */
export const easiestHonest = () => honestOn((cfEnv as unknown as { SEARCH_EASIEST_HONEST?: unknown }).SEARCH_EASIEST_HONEST);

/** The desk's stale problems (lib/norepeat.ts STALE: many handles gave them back with no progress in 7 days), kept 10 minutes in
 * this isolate as one object (so that lib/easiestcore.ts staleLastKept can keep its answer). Null when they cannot be read: the
 * list keeps its order then. */
const KEEP_MS = 600_000;
/** No request waits on the stale list longer than WAIT_MS: past it the list keeps its order (or the last set read). */
const WAIT_MS = 3_000;
let last: { at: number; set: ReadonlySet<string> | null } | null = null;
/** One read at a time, shared as edgecache.ts shares its computations (joinFlight): on Workers a promise belongs to the request
 * that made it, so a joiner whose read died with that request runs its own, and a read older than 15 s is not joined. */
const FLIGHTS = new Map<string, Flight>();
function read(): Promise<ReadonlySet<string> | null> {
  const p = import("@/lib/db").then((db) => db.getStaleIds()).catch(() => null).then((set) => {
    last = { at: Date.now(), set: set ?? last?.set ?? null };
    return last.set;
  });
  const f = { p, at: Date.now() };
  FLIGHTS.set("stale", f);
  p.finally(() => { if (FLIGHTS.get("stale") === f) FLIGHTS.delete("stale"); }).catch(() => {});
  return p;
}
export async function staleForEasiest(): Promise<ReadonlySet<string> | null> {
  if (last && Date.now() - last.at < KEEP_MS) return last.set;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const late = new Promise<ReadonlySet<string> | null>((done) => { timer = setTimeout(() => done(last?.set ?? null), WAIT_MS); });
  try {
    const reading = (joinFlight(FLIGHTS, "stale", read) ?? read()).catch(() => last?.set ?? null);
    return await Promise.race([reading, late]);
  } catch {
    return last?.set ?? null;
  } finally {
    clearTimeout(timer);
  }
}
