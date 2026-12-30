import "server-only";
import type { Event } from "@/lib/db";
import { dayOf, isShard } from "@/lib/historycore";
import { historyPath } from "@/lib/historyfile";
import { ON_MAIN_DISPLAY_MAX_AGE_MS } from "@/lib/onmain-core";
import type { Closing } from "@/lib/splitrow";
import { parseStep, stepAncestors } from "@/lib/steps";

/** The files behind a closing (lib/splitclose.ts). not_on_main: the file of its reduction, or of the proof of one of its steps, is not on main.
 * statement_changed: the Lean of the problem changed on the day of the reduction or later, or that of the reduction on the day of a step's proof or
 * later. The changes are those of the "History and progress" files, by day, up to the day (`upTo`) of the last collection, which can be several days
 * back: a later change is not seen, and lib/splitwarn.ts says so beside the closing. */
export type Fault = "not_on_main" | "statement_changed";
/** by: path -> the link of the receipt that put this very blob there. denied: a second check refused it. stop: main has the land audit's stop, null when
 * that is not known. */
export type Landed = { by: ReadonlyMap<string, string>; denied: ReadonlySet<string>; stop: boolean | null };
export type FilesRead = {
  /** For problems whose Lean statement is not a file of main: the file it comes from and its blob, from the copy the site has (lib/splitpins.ts). One
   * without is left out; null when they cannot be read. */ statements: (ids: string[]) => Promise<ReadonlyMap<string, readonly [path: string, blob: string]> | null>;
  /** The shorter proofs of this problem or step that the database recorded, each at its merge's credit; null when it does not answer. */ shorter: (id: string) => Promise<readonly Pick<Event, "detail" | "created_at">[] | null>;
  /** Of these files of main, by path with their blobs: the receipts they came by (lib/splitpins.ts siteLanded); null when they cannot be read. */ landed: (files: ReadonlyMap<string, string>) => Promise<Landed | null>;
  /** Those of these paths that main has, with their blobs, and the commit; null when main's index cannot be read. */ onMain: (paths: string[]) => Promise<{ commit: string; files: ReadonlyMap<string, string> } | null>;
  /** The dated changes of a problem or reduction (lib/historyread.ts shard), null when they cannot be read. */ history: (id: string) => Promise<unknown>;
};
export const siteFiles: FilesRead = {
  landed: async (files) => (await import("@/lib/splitpins")).siteLanded(files),
  shorter: async (id) => (await (await import("@/lib/db")).getEventsOrNull(60, id, "shorter"))?.filter((e) => e.kind === "shorter") ?? null,
  statements: async (ids) => (await import("@/lib/splitpins")).siteStatements(ids),
  onMain: async (paths) => {
    const snap = await (await import("@/lib/submitenv")).submitStore()?.mainSnapshot(paths, new Date(), ON_MAIN_DISPLAY_MAX_AGE_MS);
    return snap ? { commit: snap.commit, files: new Map([...snap.files].map(([p, f]) => [p, f.blob])) } : null;
  },
  history: async (id) => (await import("@/lib/historyread")).shard(id),
};

const AT_ONCE = 6;
/** The files of a closing: its reduction, and the proofs of its steps. A step that a reduction closed has no proof file: one closed here is a closing
 * of its own, and the files below one that the database or the ledger closed are followed for the warnings only (lib/splitwarn.ts). */
export const closingFiles = (c: Closing) => [`reductions/${c.split}.lean`, ...c.steps.filter((s) => !s.split).map((s) => `proofs/${s.id}.lean`)];
/** What is wrong with the files of these closings, by reduction, from whatever could be read; unread: what could not. */
export async function fileFaults(closed: readonly Closing[], read: FilesRead = siteFiles): Promise<{ faults: Map<string, Fault>; unread: "" | "main_unread" | "history_unread" }> {
  const out = new Map<string, Fault>();
  if (!closed.length) return { faults: out, unread: "" };
  const files = (await read.onMain(closed.flatMap(closingFiles)))?.files;
  // The Lean of a step is in the file of the reduction it comes from.
  const source = (id: string) => parseStep(id)?.reduction ?? id, shards = new Map<string, unknown>();
  const ids = new Map(closed.flatMap((c) => [source(c.id), c.split, stepAncestors(c.id).at(-1) ?? c.id]).map((id) => [historyPath(id), id])), left = [...ids];
  await Promise.all(Array.from({ length: AT_ONCE }, async () => { for (let x = left.pop(); x; x = left.pop()) shards.set(x[0], await read.history(x[1])); }));
  const changed = (id: string, since: string): boolean => {
    const s = shards.get(historyPath(id));
    if (!isShard(s)) return false;
    const days = [...(Object.hasOwn(s.red, id) ? s.red[id] : []), ...((Object.hasOwn(s.e, id) ? s.e[id].c : null) ?? [])];
    // (L: the Lean code, x and y: its file taken out and put back. Comments, title and text change nothing that was proved)
    return days.some(([n, what]) => "Lxy".includes(what) && (dayOf(s.from, n) ?? "9999") >= since.slice(0, 10));
  };
  for (const c of closed) {
    const fault: Fault | null = files && !closingFiles(c).every((p) => files.has(p)) ? "not_on_main"
      : [source(c.id), stepAncestors(c.id).at(-1) ?? c.id].some((id) => changed(id, c.made)) || c.steps.some((s) => !s.split && changed(c.split, s.at)) ? "statement_changed" : null;
    if (fault) out.set(c.split, fault);
  }
  return { faults: out, unread: !files ? "main_unread" : ![...shards.values()].every(isShard) ? "history_unread" : "" };
}
