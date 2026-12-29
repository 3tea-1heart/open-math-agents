import "server-only";
import { isShard } from "@/lib/historycore";
import { REPO } from "@/lib/site";
import { belowOf, blobOf, blobsNow, covers, rootOf, type Records } from "@/lib/splitpins";
import { closingFiles, type FilesRead } from "@/lib/splitproofs";
import type { Closing, HeldBack, Warning } from "@/lib/splitrow";

/** What the person who checks a held closing should know first (docs/owner-dashboard.md). A warning opens nothing and holds nothing.
 *   adapted       a file says that it is adapted from outside work
 *   not_read      a file was not read whole (yet: a few are read at each run, and what they said is kept with the list)
 *   missing       a file is not on main
 *   below_unknown a step was closed by the database or the ledger, and no complete reduction of it is known
 *   dates_old, dates_unread   the dates of the statements stop before the closing's last day, or could not be read
 *   no_statement, statement_unread   the file of the Lean statement is not known, or could not be read: no line can be written for it now
 *   not_looked    none of this could be looked at */
/** What each file said when it was read, by path: its blob on main, and 1 when it says that it is adapted. */
export type Seen = Record<string, [blob: string, adapted: 0 | 1]>;
export const ADAPTED = /adapted\s+(under|from)/i;
const A_RUN = 20, AT_ONCE = 3, MOST_BYTES = 4_000_000, RUN_MS = 15_000, NAMED = 3;

/** The whole of a file of main, null when it is not certain: the bytes are checked against its blob. */
export async function wholeFile(commit: string, path: string, blob: string, signal: AbortSignal): Promise<string | null> {
  try {
    const r = await fetch(`https://raw.githubusercontent.com/${REPO}/${commit}/${path.split("/").map(encodeURIComponent).join("/")}`, { signal });
    if (!r.ok || Number(r.headers.get("content-length") ?? 0) > MOST_BYTES) { await r.body?.cancel(); return null; }
    const bytes = new Uint8Array(await r.arrayBuffer());
    return (await blobOf(bytes)) === blob ? new TextDecoder().decode(bytes) : null;
  } catch { return null; }
}

/** Why a closing waits for a line (or for another one): the list then gives the line to write, with the blobs of now. */
const WAITS = new Set(["to_check", "line_incomplete", "approval_changed", "approval_short", "proof_unknown"]);
/** The held closings with their warnings and the blobs of the line to write, and what the files said, to keep for the next run. */
export async function withWarnings(held: readonly HeldBack[], closed: readonly Closing[], r: Records, seen: Seen, read: FilesRead, whole: typeof wholeFile = wholeFile): Promise<{ held: HeldBack[]; seen: Seen }> {
  if (!held.length) return { held: [], seen: {} };
  const here = new Map<string, Closing[]>();
  for (const c of [...closed, ...held]) here.set(c.id, [...(here.get(c.id) ?? []), c]);
  const below = belowOf([...closed, ...held], r);
  const all = (c: Closing, done = new Set<string>()): { files: string[]; unknown: boolean } => { // (a step closed here has its own row, and counts for what is above it too)
    if (done.has(c.split)) return { files: [], unknown: false };
    done.add(c.split);
    const parts = c.steps.filter((s) => s.split).flatMap((s) => (s.from === "here" ? (here.get(s.id) ?? []).map((x) => all(x, done)) : [below(s.id)]));
    return { files: [...new Set([...closingFiles(c), ...parts.flatMap((p) => p.files)])], unknown: parts.some((p) => p.unknown) };
  };
  const of = held.map((h) => all(h)), lines = held.map((h) => (WAITS.has(h.why) ? covers(h, below) : null));
  const main = await blobsNow([...of, ...lines].flatMap((x) => x?.files ?? []), held.filter((_, i) => lines[i]).map(rootOf), read), looked = new Set(of.flatMap((x) => x.files));
  if (!main) return { held: held.map((h) => ({ ...h, warnings: [{ what: "not_looked" }] })), seen };
  const now: Seen = {}, left: [string, string][] = [];
  for (const [path, blob] of main.files) if (!looked.has(path)) continue; else if (seen[path]?.[0] === blob) now[path] = seen[path]; else left.push([path, blob]);
  // (from another place at each run, so that files that cannot be read do not keep the others waiting)
  const from = left.length ? (Math.floor(Date.now() / 120_000) * A_RUN) % left.length : 0, some = [...left.slice(from), ...left.slice(0, from)].slice(0, A_RUN), signal = AbortSignal.timeout(RUN_MS);
  await Promise.all(Array.from({ length: AT_ONCE }, async () => {
    for (let x = some.shift(); x; x = some.shift()) { const text = await whole(main.commit, x[0], x[1], signal); if (text !== null) now[x[0]] = [x[1], ADAPTED.test(text) ? 1 : 0]; }
  }));
  const said = (what: Warning["what"], files: string[]): Warning[] => (files.length ? [{ what, files: files.slice(0, NAMED), n: files.length }] : []);
  return { seen: now, held: await Promise.all(held.map(async (h, i) => {
    const { files, unknown } = of[i], there = files.filter((f) => main.files.has(f)), dates = await read.history(rootOf(h)), line = lines[i], statement = main.statement.get(rootOf(h));
    const names = line && !line.unknown && statement ? [statement, ...line.files] : [], pins = names.flatMap((f): [string, string][] => { const blob = main.files.get(f); return blob ? [[f, blob]] : []; });
    return { ...h, ...(names.length && pins.length === names.length ? { pins: Object.fromEntries(pins) } : {}), warnings: [...said("adapted", there.filter((f) => now[f]?.[1])), ...said("not_read", there.filter((f) => !now[f])), ...said("missing", files.filter((f) => !main.files.has(f))),
      ...(unknown ? [{ what: "below_unknown" as const }] : []), ...(line && !statement ? [{ what: main.read ? "no_statement" as const : "statement_unread" as const }] : []), ...(!isShard(dates) ? [{ what: "dates_unread" as const }] : dates.upTo < h.at.slice(0, 10) ? [{ what: "dates_old" as const }] : [])] };
  })) };
}
