import "server-only";
import type { Solved, Step } from "@/lib/db";
import type { Approvals } from "@/lib/splitapproved";
import type { LedgerSplit } from "@/lib/splitclose";
import { SITE } from "@/lib/site";
import { closingFiles, type FilesRead, type Landed } from "@/lib/splitproofs";
import { DAY, type Closing, type Pins, type Swap, type Swaps } from "@/lib/splitrow";
import { parseStep, stepAncestors, type StepRow } from "@/lib/steps";
import type { D1Like } from "@/lib/submitstore";

/** What an approval covers (data/split_approved.json): the git blobs of the Lean statement, of the reduction and of the proofs it was given for. A
 * closing is shown only while each of them is still the one the site has, or a proof is one that main took in its place: main's index for the files of main, and the catalogue's own copy for a
 * statement that comes from outside. Nothing is asked of GitHub. */
type Row = Pick<Solved, "problem_id" | "agent" | "polarity">;
export type Records = { proved: readonly (readonly Row[])[]; steps: readonly (StepRow | Step)[]; ledger: Iterable<LedgerSplit>; /** the ledger's merges */ merges?: () => Iterable<Merge> };
export type Merge = { kind: string; problem_id: string; created_at: string; pr: string };
export type Below = ReturnType<typeof filesBelow>;

/** The files behind steps that the database or the ledger closed, followed down to the proofs: every reduction whose steps are all proved, since the
 * record does not always say which one closed the step. */
export function filesBelow(ids: ReadonlySet<string>, r: Records): (id: string) => { files: string[]; unknown: boolean; covered: (has: (path: string) => boolean) => boolean } {
  const under = new Map<string, Map<string, Set<string>>>(), asked = new Set<string>();
  const add = (step: string) => {
    const rid = step.slice(0, step.lastIndexOf(".H")), target = rid.slice(0, rid.lastIndexOf(".R"));
    let up = target;
    while (up && !ids.has(up)) up = up.slice(0, Math.max(0, up.lastIndexOf(".R")));
    if (!up) return;
    const reds = under.get(target) ?? new Map<string, Set<string>>();
    under.set(target, reds.set(rid, (reds.get(rid) ?? new Set()).add(step)));
    asked.add(step);
  };
  if (ids.size) {
    for (const s of r.steps) add(Array.isArray(s) ? s[0] : s.id);
    for (const l of r.ledger) l.steps.forEach(add);
  }
  const proved = new Map<string, boolean>(); // (true: closed by a reduction itself)
  if (asked.size) for (const rows of r.proved) for (const x of rows) if (x.polarity === "proof" && asked.has(x.problem_id)) proved.set(x.problem_id, x.agent === "reduction");
  return (id) => {
    const files = new Set<string>(), seen = new Set<string>();
    let unknown = false;
    const down = (step: string) => {
      if (seen.has(step)) return;
      seen.add(step);
      const full = [...(under.get(step) ?? [])].filter(([, steps]) => [...steps].every((s) => proved.has(s)));
      if (!full.length) unknown = true;
      for (const [rid, steps] of full) { files.add(`reductions/${rid}.lean`); for (const s of steps) if (proved.get(s)) down(s); else files.add(`proofs/${s}.lean`); }
    };
    down(id);
    /** Whether one complete way down to the proofs is all in `has`: a reduction completed since asks nothing of what was approved before. */
    const covered = (has: (path: string) => boolean, step = id, above: readonly string[] = []): boolean => !above.includes(step) && [...(under.get(step) ?? [])].some(([rid, steps]) => has(`reductions/${rid}.lean`)
      && [...steps].every((s) => proved.has(s) && (proved.get(s) ? covered(has, s, [...above, step]) : has(`proofs/${s}.lean`))));
    return { files: [...files], unknown, covered };
  };
}

/** The steps that the database or the ledger closed through a reduction of their own. (One closed here has its own line.) */
const outside = (c: Closing) => c.steps.filter((s) => s.split && s.from !== "here").map((s) => s.id);
export const belowOf = (cs: readonly Closing[], r: Records): Below => filesBelow(new Set(cs.flatMap(outside)), r);
export const rootOf = (c: Closing) => stepAncestors(c.id).at(-1) ?? c.id;
/** The files of main a line for this closing gives, beside the statement's: its reduction, its steps' proofs, the reductions it stands in, and
 * what is below the steps closed outside. lacks: what a line with only these paths does not cover. */
export function covers(c: Closing, below: Below) {
  const own = [...closingFiles(c), ...[c.id, ...stepAncestors(c.id)].flatMap((id) => { const p = parseStep(id); return p ? [`reductions/${p.reduction}.lean`] : []; })], parts = outside(c).map((id) => ({ id, ...below(id) }));
  return { files: [...new Set([...own, ...parts.flatMap((p) => p.files)])], unknown: parts.some((p) => p.unknown),
    lacks: (has: (path: string) => boolean) => [...own.filter((p) => !has(p)), ...parts.filter((p) => !p.covered(has)).map((p) => p.id)] };
}

/** Git's id of a file with these bytes, as `git hash-object` prints it. */
export async function blobOf(bytes: Uint8Array): Promise<string> {
  const head = new TextEncoder().encode(`blob ${bytes.length}\0`), all = new Uint8Array(head.length + bytes.length);
  all.set(head); all.set(bytes, head.length);
  return [...new Uint8Array(await crypto.subtle.digest("SHA-1", all))].map((b) => b.toString(16).padStart(2, "0")).join("");
}
/** Of problems whose statement is not a file of main: the outside file it comes from, whole, as the catalogue's database has it. */
export async function siteStatements(ids: string[]): Promise<Map<string, readonly [string, string]> | null> {
  try {
    const [{ getProblem, MO_BUCKETS }, D] = await Promise.all([import("@/lib/catalog"), import("@/lib/d1")]), out = new Map<string, readonly [string, string]>();
    const details = await D.problemDetails(ids.flatMap((id) => getProblem(id) ?? []), MO_BUCKETS);
    for (const [id, { file }] of details) {
      // (a file of statements/ that main's index does not have is gone, whatever the catalogue still says)
      const text = typeof file === "string" && file && !file.startsWith("statements/") ? await D.upstreamFileFromDb(file) : null;
      if (text !== null) out.set(id, [file as string, await blobOf(new TextEncoder().encode(text))]);
    }
    return out;
  } catch (e) { console.error("split statements", e); return null; }
}
/** The blobs the site has now for these files of main, and for the statements of these problems with their paths. */
export async function blobsNow(files: readonly string[], roots: readonly string[], read: FilesRead): Promise<{ commit: string; files: Map<string, string>; statement: Map<string, string>; read: boolean } | null> {
  const mine = (id: string) => `statements/${id}.lean`, ids = [...new Set(roots)], main = await read.onMain([...new Set([...files, ...ids.map(mine)])]);
  if (!main) return null;
  const now = new Map(main.files), left = ids.filter((id) => !now.has(mine(id))), statement = new Map(ids.filter((id) => now.has(mine(id))).map((id) => [id, mine(id)])), other = left.length ? await read.statements(left) : new Map<string, readonly [string, string]>();
  for (const [id, [path, blob]] of other ?? []) { statement.set(id, path); now.set(path, blob); }
  return { commit: main.commit, files: now, statement, read: !!other };
}

/** The receipts of the site's own lanes that put these very files on main; those that a second check refused; and whether main has the land audit's stop
 * (null: not known, as in lib/acceptadmit.ts). */
export async function siteLanded(files: ReadonlyMap<string, string>): Promise<Landed | null> {
  try {
    const { env } = await import("cloudflare:workers"), db = (env as unknown as { SUBMISSIONS: D1Like }).SUBMISSIONS, paths = JSON.stringify([...files.keys()]);
    const all = async <T>(sql: string, ...a: string[]): Promise<T[]> => (await db.prepare(sql).bind(...a).all<T>()).results;
    type Row = { path: string; blob: string; n: number };
    // (CROSS JOIN fixes the order: these paths, their receipts by sub_receipts_path, then one row each by primary key. A plain JOIN starts from the state
    // and reads every file that ever landed: lib/acceptshadow.ts ACCEPT_ALERT_TWICE)
    const mine = "FROM json_each(?1) w CROSS JOIN sub_receipts r ON r.path = w.value";
    const [receipts, refused, stop] = await Promise.all([all<Row>(`SELECT r.path, r.git_blob AS blob, r.seq AS n ${mine} CROSS JOIN sub_queue q ON q.seq = r.seq WHERE q.state IN ('landed', 'accepted')`, paths),
      all<{ n: number }>(`SELECT a.seq AS n ${mine} CROSS JOIN sub_accept a ON a.seq = r.seq WHERE a.recheck = 'mismatch'`, paths)
        .catch((e): { n: number }[] => { if (/no such table/i.test(String(e))) return []; throw e; }), // (that table is made on first use)
      all<{ stop: number | null }>("SELECT h.land_stop AS stop FROM main_sync s JOIN main_sync_hist h ON h.commit_sha = s.commit_sha WHERE s.k = ?1", "1")]);
    const by = new Map<string, string>(), denied = new Set<string>(), no = new Set(refused.map((x) => Number(x.n)));
    for (const x of receipts) if (files.get(x.path) === x.blob) if (no.has(Number(x.n))) denied.add(x.path); else by.set(x.path, `${SITE}/r/${x.n}`);
    return { by, denied, stop: typeof stop[0]?.stop === "number" ? stop[0].stop !== 0 : null };
  } catch (e) { console.error("split merges", e); return null; }
}

export type PinFault = { why: "line_incomplete" | "approval_changed" | "approval_short" | "proof_unknown" | "under_review" | "withdrawn"; files: string[] };
export type PinCheck = { good: Map<string, Pins>; bad: Map<string, PinFault>; swaps: Swaps; unread: "" | "main_unread" | "statement_unread" | "merges_unread" };
const ofMain = (path: string) => /^(statements|reductions|proofs)\//.test(path), proofOf = (path: string) => /^proofs\/(.+)\.lean$/.exec(path)?.[1];
/**
 * For the closings that have a line: the blobs of the line that is right (`good`), or what is wrong with it. unread: what could not be read; every file
 * that was read is compared all the same, and a closing with no fault found so far is then in neither.
 * A proof that main replaced by another file at its path stays right: main takes a shorter proof that passed the same check, and anyone can send one. It is
 * in `swaps`, for the owner's page. main can also have one without the check (a commit of a maintainer's own): with no trace of a merge for DAY since it
 * was first seen, or refused by a second check, the closing is held ("proof_unknown"). flag: a review flag on a step, put since.
 */
export async function checkPins(cs: readonly Closing[], approved: Approvals, r: () => Records, read: FilesRead, had: { swaps?: Swaps; at: number } = { at: Date.now() }, flag: (id: string) => "under_review" | "withdrawn" | null = () => null): Promise<PinCheck> {
  const good = new Map<string, Pins>(), bad = new Map<string, PinFault>(), swaps: Swaps = {}, lined = cs.flatMap((c) => { const l = approved(c.id, c.split); return l ? [{ c, ...l }] : []; });
  if (!lined.length) return { good, bad, swaps, unread: "" };
  const now = await blobsNow(lined.flatMap((l) => l.whole.flatMap((w) => Object.keys(w))), lined.map((l) => rootOf(l.c)), read);
  if (!now) return { good, bad, swaps, unread: "main_unread" };
  const some = lined.map((l) => l.c), below = belowOf(some, some.some((c) => outside(c).length) ? r() : { proved: [], steps: [], ledger: [] }), other: { c: Closing; w: Pins; date: string; files: string[] }[] = [], exact = new Set<string>();
  let unsure = false;
  for (const { c, whole, dates } of lined) {
    const of = covers(c, below), root = rootOf(c), statement = now.statement.get(root), blind = !statement && !now.read;
    let fault: PinFault | null = { why: "line_incomplete", files: [] }, swap: (typeof other)[number] | null = null;
    for (const [i, w] of whole.entries()) {
      const not = Object.keys(w).filter((p) => now.files.get(p) !== w[p] && (ofMain(p) || !blind)), files = not.filter((p) => proofOf(p) && now.files.has(p)), changed = not.filter((p) => !files.includes(p));
      const lacks = [...(blind || (statement && Object.hasOwn(w, statement)) ? [] : [statement ?? `statements/${root}.lean`]), ...of.lacks((p) => Object.hasOwn(w, p))];
      const flagged = Object.keys(w).flatMap((p) => { const id = proofOf(p), f = id ? flag(id) : null; return f ? [[f, p] as const] : []; });
      if (flagged.length) fault = { why: flagged[0][0], files: flagged.map((x) => x[1]) };
      else if (changed.length || lacks.length) fault = changed.length ? { why: "approval_changed", files: changed } : { why: "approval_short", files: lacks };
      else if (files.length) { swap = { c, w, date: dates[i], files }; continue; }
      else { fault = swap = null; for (const p of Object.keys(w)) exact.add(p); if (!blind) good.set(c.split, w); break; }
    }
    if (blind && (swap || !fault)) unsure = true;
    if (swap) other.push(swap); else if (fault) bad.set(c.split, fault);
  }
  const want = new Map(other.flatMap((o) => o.files.map((p) => [p, now.files.get(p)!] as const))), landed = want.size ? await read.landed(want) : null;
  const before = (p: string) => (had.swaps && Object.hasOwn(had.swaps, p) ? had.swaps[p] : undefined), explained = (p: string) => Object.entries(before(p)?.used ?? {}).find(([, blob]) => blob === want.get(p))?.[0];
  // (a merge that only the records name, by path and day: the database's, then the ledger's. null: the database did not say)
  const left = landed?.stop === false ? [...want.keys()].filter((p) => !landed.by.has(p) && !explained(p)) : [], ids = new Set(left.map((p) => proofOf(p)!));
  const ledger = left.length ? [...(r().merges?.() ?? [])].filter((m) => m.kind === "shorter" && ids.has(m.problem_id)) : [], said = new Map(await Promise.all(left.map(async (p) => [p, await read.shorter(proofOf(p)!)] as const)));
  // (not found because something did not answer: nothing is held for that)
  const blank = new Set<string>(landed ? [] : want.keys());
  for (const { c, w, date, files } of other) {
    const lost: string[] = [];
    for (const p of files) {
      const blob = want.get(p)!, old = before(p), used = old?.used ?? {}, link = explained(p);
      // (one file after another with no merge: the day counts from the first of them)
      const s: Swap = swaps[p] ?? { now: blob, since: old && !old.ok && (old.now === blob || !old.by) ? old.since : had.at, ...(link ? { by: link } : {}), ...(old?.used ? { used } : {}) };
      if (landed?.stop === false && !s.by) {
        // (the merge of this very file, else one recorded for its path since the approval, which explained no other file yet)
        const db = said.get(p), by = landed.by.get(p) ?? [...(db ?? []).map((e) => ({ at: e.created_at, link: (e.detail ?? "").split("#")[0] })), ...ledger.filter((m) => `proofs/${m.problem_id}.lean` === p).map((m) => ({ at: m.created_at, link: m.pr.split("#")[0] }))]
          .find((m) => m.link && m.at.slice(0, 10) >= date && !Object.hasOwn(used, m.link))?.link;
        if (db === null && !by) blank.add(p);
        if (by) Object.assign(s, { by, used: { ...used, [by]: blob } });
      }
      swaps[p] = s;
      if (landed?.denied.has(p) || (!s.by && !blank.has(p) && had.at - s.since >= DAY)) lost.push(p);
    }
    if (lost.length) bad.set(c.split, { why: "proof_unknown", files: lost }); else if (now.read || now.statement.has(rootOf(c))) good.set(c.split, w);
  }
  // (the approved file is there, or is there again: nothing to say, but the merges that explained others stay used)
  for (const p of exact) { const old = before(p), blob = now.files.get(p); if (old && blob && !Object.hasOwn(swaps, p)) swaps[p] = old.now === blob ? { ...old, ok: true } : { now: blob, since: had.at, ok: true, ...(old.used ? { used: old.used } : {}) }; }
  return { good, bad, swaps, unread: unsure ? "statement_unread" : blank.size ? "merges_unread" : "" };
}
