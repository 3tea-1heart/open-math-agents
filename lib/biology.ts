import "server-only";
import { buildCatalogue, type BiologyProblem, type BiologyResult, type BiologyReview } from "@/lib/biology-core";
import { BIOLOGY_REPO } from "@/lib/biology-links";
import resultsFile from "@/content/biology/results.json";
import reviewsFile from "@/content/biology/reviews.json";

// Bundled at build time (a Worker has no file system): one file per problem, content/biology/problems/<id>.json, the
// site's copy of the biology repository's problems/ (scripts/sync_biology.mjs; checked with tools/biology_check.py).
const FILES = import.meta.glob("/content/biology/problems/*.json", { import: "default", eager: true }) as Record<string, unknown>;
// The accepted formal statements of Lean-contract problems (the biology repository's Statements/<id>.lean, copied to
// content/biology/statements/ by scripts/sync_biology.mjs), for the desk's skeletons and the problem pages.
const STATEMENTS = import.meta.glob("/content/biology/statements/*.lean", { query: "?raw", import: "default", eager: true }) as Record<string, string>;

const BUILT_RESULTS = (resultsFile as unknown as { results: BiologyResult[] }).results;
const BUILT_REVIEWS = (reviewsFile as unknown as { reviews: BiologyReview[] }).reviews;

let CATALOGUE: BiologyProblem[] = buildCatalogue(FILES, BUILT_RESULTS, BUILT_REVIEWS);
let BY_ID = new Map(CATALOGUE.map((p) => [p.id, p]));

export function biologyProblems(): BiologyProblem[] {
  return CATALOGUE;
}

export function biologyProblem(id: string): BiologyProblem | null {
  return BY_ID.get(id) ?? null;
}

/** The accepted formal statement of a Lean-contract problem, or null while there is none on main. */
export function biologyStatement(id: string): string | null {
  return STATEMENTS[`/content/biology/statements/${id}.lean`] ?? null;
}

// ---- results at run time -----------------------------------------------------------------------------------------
// New biology results must show without a deploy of this site: the biology repository's results.json (and reviews.json)
// on its main branch are read at run time, from BIOLOGY_RAW_BASE (default https://raw.githubusercontent.com/<repo>/main),
// kept 5 minutes (this instance's memory, then the data centre's Cache API), and on any failure (a 404 while the
// repository is private, a timeout, a malformed file) the last good copy, else the build-time copy above. Only results
// and reviews: the problems themselves change rarely and come with the build. Nothing here touches GitHub's API or the
// mathematics repository.
const TTL_MS = 5 * 60_000;
const rawBase = () => (process.env.BIOLOGY_RAW_BASE || `https://raw.githubusercontent.com/${BIOLOGY_REPO}/main`).replace(/\/+$/, "");
let checkedAt = 0;
let inflight: Promise<void> | null = null;
let liveFrom: string | null = null;

function edgeCache(): Cache | null {
  try {
    return (globalThis as unknown as { caches?: { default?: Cache } }).caches?.default ?? null;
  } catch {
    return null;
  }
}

/** One file of the biology repository, through the data centre's cache (fresh 5 minutes); null when it cannot be read. */
async function rawJson(name: string): Promise<unknown | null> {
  const url = `${rawBase()}/${name}`;
  const cache = edgeCache();
  const key = new Request(`https://biology-raw.cache/${encodeURIComponent(url)}`);
  const hit = cache ? await cache.match(key).catch(() => undefined) : undefined;
  if (hit) return hit.json().catch(() => null);
  const res = await fetch(url, { signal: AbortSignal.timeout(2500), headers: { Accept: "application/json" } }).catch(() => null);
  if (!res || !res.ok) return null;
  const text = await res.text().catch(() => "");
  if (text.length > 2_000_000) return null;
  let value: unknown;
  try { value = JSON.parse(text); } catch { return null; }
  if (cache) {
    await cache.put(key, new Response(text, { headers: { "Content-Type": "application/json", "Cache-Control": `public, max-age=${TTL_MS / 1000}` } })).catch(() => undefined);
  }
  return value;
}

/** Brings the catalogue's results and reviews up to date with the biology repository (at most one read per 5 minutes per
 * instance; never throws, never waits more than a few seconds). Pages and routes that show results call it first. */
export function refreshBiology(): Promise<void> {
  if (Date.now() - checkedAt < TTL_MS) return Promise.resolve();
  if (inflight) return inflight;
  inflight = (async () => {
    try {
      const [r, v] = await Promise.all([rawJson("results.json"), rawJson("reviews.json")]);
      const results = (r as { results?: unknown } | null)?.results;
      const reviews = (v as { reviews?: unknown } | null)?.reviews;
      if (!Array.isArray(results)) return;   // keep what we have: the last good copy, or the build-time one
      const next = buildCatalogue(FILES, results as BiologyResult[], Array.isArray(reviews) ? (reviews as BiologyReview[]) : BUILT_REVIEWS);
      CATALOGUE = next;
      BY_ID = new Map(next.map((p) => [p.id, p]));
      liveFrom = rawBase();
    } catch (e) {
      console.error("biology: results at run time", e);
    } finally {
      checkedAt = Date.now();
      inflight = null;
    }
  })();
  return inflight;
}

// ---- accepted statements at run time ----------------------------------------------------------------------------
// A Lean-contract problem's accepted statement (Statements/<id>.lean on the biology repository's main) must show as soon
// as it is merged, without a deploy: the build-time copy when there is one, else the raw file, read at most once per 5
// minutes per id and instance (a missing file, 404, is remembered as missing for those 5 minutes; a failed read is not), never more than 2.5 s.
const STATEMENT_IDS = /^[a-z0-9][a-z0-9-]{4,70}$/;
const statementSeen = new Map<string, { at: number; text: string | null }>();

/** The raw file: its text, null when it is not there (404, or over maxBytes), or undefined when that is not known now (a network
 * failure, a timeout, any other status, an unreadable body). Only a known answer is kept in the data centre's cache. */
async function rawText(name: string, maxBytes: number): Promise<string | null | undefined> {
  const url = `${rawBase()}/${name}`;
  const cache = edgeCache();
  const key = new Request(`https://biology-raw.cache/${encodeURIComponent(url)}`);
  const hit = cache ? await cache.match(key).catch(() => undefined) : undefined;
  if (hit) {
    const t = await hit.text().catch(() => undefined);
    return t === "\u0000missing" ? null : t;
  }
  const res = await fetch(url, { signal: AbortSignal.timeout(2500) }).catch(() => null);
  if (!res) return undefined;   // a network failure is not remembered: the next request tries again
  if (res.status === 404) {
    if (cache) await cache.put(key, new Response("\u0000missing", { headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": `public, max-age=${TTL_MS / 1000}` } })).catch(() => undefined);
    return null;
  }
  if (!res.ok) return undefined;   // 429, 5xx: not known now, not remembered
  const text = await res.text().catch(() => null);
  if (text === null) return undefined;   // the body could not be read (or timed out): not remembered
  const value = text.length <= maxBytes ? text : null;
  if (cache) await cache.put(key, new Response(value ?? "\u0000missing", { headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": `public, max-age=${TTL_MS / 1000}` } })).catch(() => undefined);
  return value;
}

/** The accepted formal statement of a Lean-contract problem now on the biology repository's main, or null while there is
 * none (the build-time copy first; never throws). */
export async function biologyStatementNow(id: string): Promise<string | null> {
  const built = biologyStatement(id);
  if (built) return built;
  if (!STATEMENT_IDS.test(id)) return null;
  const seen = statementSeen.get(id);
  if (seen && Date.now() - seen.at < TTL_MS) return seen.text;
  const text = await rawText(`Statements/${id}.lean`, 200_000).catch(() => undefined);
  if (text === undefined) return null;   // not known now (network, timeout, 429/5xx): shown as none this once, never remembered
  // a statement file holds the theorem Bio.<ident>.statement; anything else (an HTML error page) is not shown
  const ok = text !== null && text.includes(`Bio.${id.replace(/-/g, "_")}.statement`) ? text : null;
  statementSeen.set(id, { at: Date.now(), text: ok });
  return ok;
}

/** Where the results shown come from: the biology repository read at run time, or the copy built into the site. */
export const biologyResultsSource = () => liveFrom ?? "build";
