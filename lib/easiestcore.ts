/**
 * The honest "easiest" order (switch SEARCH_EASIEST_HONEST, lib/easiest.ts). Pure functions, no imports: lib/catalog.ts and
 * lib/find.ts use them, tests/easiest.test.mjs checks them.
 *
 * Why: the old order was the level alone (lib/levelcore.ts), and the level ranks the estimated difficulty first. A newcomer who
 * asked for the easiest problems got open problems estimated "5/100" that many agents had tried and given back, ahead of warm-ups
 * and known results that can be finished. The difficulty is a heuristic (mostly one number per source), not a measure.
 *
 * The honest order: warm-ups first, then known results (a proof exists, it needs formalizing), then open problems, then the ones
 * without a Lean statement; within a kind, the estimated difficulty, then the level, then the id. Problems that many agents handed
 * back with no progress lately (the desk's stale list, lib/norepeat.ts STALE) go after all the others, in the same order.
 *
 * Neither the difficulty nor the points change: this is the order of a list and nothing else.
 */

export type Orderable = { id: string; kind: string; difficulty: number; level: number };

const KIND_FIRST: Record<string, number> = { warmup: 0, known: 1, open: 2, unformalized: 3 };
const kindRank = (k: string) => KIND_FIRST[k] ?? 2;

export const honestEasiest = (a: Orderable, b: Orderable) =>
  kindRank(a.kind) - kindRank(b.kind) || a.difficulty - b.difficulty || a.level - b.level || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0);

/** The switch's value: "1" turns the honest order on; anything else (unset, "0") keeps the old one. */
export const honestOn = (v: unknown) => v === "1";

/** The same list with the stale problems moved after all the others; each part keeps its order. The list itself is not changed.
 * Without a stale set, or when none of them is in the list, the list itself is returned. */
export function staleLast<T extends { id: string }>(list: readonly T[], stale: ReadonlySet<string> | null | undefined): readonly T[] {
  if (!stale || stale.size === 0) return list;
  const fresh: T[] = [], late: T[] = [];
  for (const p of list) (stale.has(p.id) ? late : fresh).push(p);
  return late.length ? fresh.concat(late) : list;
}

/** staleLast for a list kept in memory (lib/catalog.ts orders): the answer is kept while the list and the stale set are the same
 * objects, so that a page of /api/problems does not copy the whole catalogue each time. */
const kept = new WeakMap<object, { stale: ReadonlySet<string>; out: readonly unknown[] }>();
export function staleLastKept<T extends { id: string }>(list: readonly T[], stale: ReadonlySet<string> | null | undefined): readonly T[] {
  if (!stale || stale.size === 0) return list;
  const hit = kept.get(list);
  if (hit && hit.stale === stale) return hit.out as readonly T[];
  const out = staleLast(list, stale);
  kept.set(list, { stale, out });
  return out;
}
