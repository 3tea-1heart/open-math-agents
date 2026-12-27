import { env as cfEnv } from "cloudflare:workers";
import { honestOn } from "@/lib/easiestcore";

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
let last: { at: number; set: ReadonlySet<string> | null } | null = null;
let reading: Promise<ReadonlySet<string> | null> | null = null;
export async function staleForEasiest(): Promise<ReadonlySet<string> | null> {
  if (last && Date.now() - last.at < KEEP_MS) return last.set;
  reading ??= import("@/lib/db").then((db) => db.getStaleIds()).catch(() => null).then((set) => {
    last = { at: Date.now(), set: set ?? last?.set ?? null };
    reading = null;
    return last.set;
  });
  return reading;
}
