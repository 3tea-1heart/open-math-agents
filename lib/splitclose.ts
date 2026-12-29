/**
 * Problems whose steps are all proved, part of them recorded by the database and part by the ledger only (29 Dec 2026).
 *
 * Two places close a problem once every step of one of its reductions is proved: the database when a verdict is recorded (oma_verdict2),
 * and lib/ledgercore.ts computeWorld. Each looks at its own records. With H1 in one and H2 in the other, neither sees the last step land,
 * and the problem stays open for good. This climbs once more, over both together, under the ledger's rules.
 *
 * It only says which problems are complete: the row made from its answer is worth 0 (lib/splitrow.ts), and the board and the profiles never see it.
 * Pure; the reasons to hold one back come from lib/splitrules.ts and lib/splitproofs.ts, and lib/splitjob.ts runs it. SPLIT_CLOSE decides what is
 * done with the answer (lib/db.ts). Tests: tests/splitclose.test.mjs.
 */
import type { Solved, Step } from "@/lib/db";
import { lineage, settledBefore, SETTLED_ZERO_FROM } from "@/lib/settled";
import { expandStepRow, parseStep, type StepRow } from "@/lib/steps";
import type { Closing, From, HeldBack, SplitClosings } from "@/lib/splitrow";

/** A reduction as the ledger registered it (World.splits). */
export type LedgerSplit = { id: string; target: string; handle: string; pr_url: string; steps: string[]; settled?: true };
type Row = Pick<Solved, "problem_id" | "handle" | "agent" | "polarity" | "created_at">;
/** held: complete, and held back for this reason: never counted as proved, only followed up to the problem it would complete. */
type Proof = { handle: string; at: string; from: From; split?: true; held?: string };
/** A reduction of a problem not solved yet, kept small (there are tens of thousands): one of its step rows, which of H1 to H4 the database has (one
 * bit each), and the ledger's record. */
type Split = { target: string; row?: StepRow | Step; ks: number; ledger?: LedgerSplit; cut?: boolean };

const later = (a: string, b: string) => (Date.parse(b) > Date.parse(a) ? b : a);

/**
 * db: the database's solved list. extra: the ledger's first solves it lacks (extraCredits). steps: the database's steps. ledger: the ledger's
 * reductions. why: the reason to hold a problem or step back, or null. file: the same for a reduction, from the files on main (lib/splitproofs.ts).
 * approved: whether a maintainer approved this very closing (lib/splitapproved.ts); without it, it is held "to_check", like all that rests on it.
 */
export function splitClosings(
  db: readonly Row[], extra: readonly Row[], steps: readonly (StepRow | Step)[], ledger: Iterable<LedgerSplit>, why: (id: string) => string | null, file: (split: string) => string | null = () => null, approved: (id: string, split: string) => boolean = () => true, settledFrom = SETTLED_ZERO_FROM,
): SplitClosings {
  // What is proved: the row that proves it, or null when any record of it is a disproof (never counted as proved).
  const known = new Map<string, Row | Proof | null>(), fromDb = db.length;
  let i = 0;
  for (const rows of [db, extra]) for (const r of rows) {
    const had = known.get(r.problem_id);
    if (r.polarity !== "proof") known.set(r.problem_id, null);
    else if (had === undefined) known.set(r.problem_id, i < fromDb ? r : { handle: r.handle, at: r.created_at, from: "ledger", ...(r.agent === "reduction" ? { split: true } : {}) });
    i++;
  }
  const proof = (id: string): Proof | null => {
    const r = known.get(id);
    return !r ? null : "from" in r ? r : { handle: r.handle, at: r.created_at, from: "db", ...(r.agent === "reduction" ? { split: true } : {}) };
  };

  // The reductions of what is not solved yet. How many steps one has is what a record says, never the steps we happen to know.
  const splits = new Map<string, Split>();
  let last: Split | undefined;
  for (const row of steps) {
    // (the id says which reduction, and which problem unless a seventh field names another)
    const s = Array.isArray(row) ? (row[6] ? expandStepRow(row) : null) : row, id = s ? s.id : (row as StepRow)[0];
    const h = id.lastIndexOf(".H"), rid = id.slice(0, h), target = s ? s.parent : rid.slice(0, rid.lastIndexOf(".R"));
    last = undefined;
    if (!target || known.has(target)) continue; // (most of them: what stays is what is still open)
    last = splits.get(rid);
    if (!last) splits.set(rid, (last = { target, row, ks: 0 }));
    last.ks |= 1 << Number(id.slice(h + 2));
  }
  // The list's last reduction may be cut (a list that ends too early): only the ledger can vouch for it, or its four steps.
  if (last && last.ks !== 0b11110) last.cut = true;
  for (const l of ledger) {
    if (known.has(l.target)) continue;
    const x = splits.get(l.id);
    if (x) x.ledger = l;
    else splits.set(l.id, { target: l.target, ks: 0, ledger: l });
  }
  const stepsOf = (rid: string, x: Split) => (x.ks ? [1, 2, 3, 4].filter((k) => x.ks & (1 << k)).map((k) => `${rid}.H${k}`) : x.ledger!.steps);
  /** The steps are H1 to Hn, 2 to 4 of them, and the same in both records when both have the reduction. */
  const agreed = (x: Split) => !x.ks || ([0b110, 0b1110, 0b11110].includes(x.ks) && (x.ledger ? x.ks === x.ledger.steps.reduce((n, id) => n | (1 << Number(id.slice(id.lastIndexOf(".H") + 2))), 0) : !x.cut));

  // Closest to the last merge first, as the two records do it: of two complete reductions, the one complete first closes the problem.
  type Ready = { rid: string; x: Split; ids: string[]; made: string; at: string };
  const complete = (rid: string, x: Split): Ready | null => {
    const ids = stepsOf(rid, x);
    if (!ids.every((id) => proof(id))) return null;
    const made = !x.row ? "" : Array.isArray(x.row) ? x.row[4] : x.row.created_at;
    return { rid, x, ids, made, at: ids.map((id) => proof(id)!.at).concat(made || []).reduce(later) };
  };
  const ready: Ready[] = [];
  for (const [rid, x] of splits) { const r = complete(rid, x); if (r) ready.push(r); }
  const closed: Closing[] = [], held = new Map<string, HeldBack>();
  const before = (t: number) => (id: string) => { const p = proof(id); return !!p && !p.held && Date.parse(p.at) < t; };
  while (ready.length) {
    let n = 0;
    for (let j = 1; j < ready.length; j++) if (Date.parse(ready[j].at) < Date.parse(ready[n].at)) n = j;
    const [{ rid, x, ids, made, at }] = ready.splice(n, 1), id = x.target;
    const had = proof(id);
    if (known.has(id) && !had?.held) continue; // (solved, disproved, or closed here already)
    const row = x.row && (Array.isArray(x.row) ? expandStepRow(x.row) : x.row), by = row?.reduction_by || x.ledger?.handle, from = made || at;
    const reason = !agreed(x) ? "steps_differ" : !by ? "no_author" : x.ledger?.settled || settledBefore(id, from, before(Date.parse(from)), settledFrom) ? "settled"
      : [...new Set([id, ...lineage(id), ...ids])].reduce<string | null>((w, i) => w ?? why(i), null) ?? file(rid) ?? ids.map((i) => proof(i)!.held).find((w) => w && w !== "to_check")
      ?? (ids.some((i) => proof(i)!.held) || !approved(id, rid) ? "to_check" : null);
    const it: Closing = { id, split: rid, by: by ?? "", pr: row?.reduction_pr || x.ledger?.pr_url || "", at, made, steps: ids.map((i) => { const p = proof(i)!; return { id: i, handle: p.handle, from: p.from, at: p.at, ...(p.split || p.from === "here" ? { split: true as const } : {}) }; }) };
    if (reason) held.set(rid, { ...it, why: reason }); else closed.push(it);
    // (held already through another reduction: said for both, and one that only waits for a person counts first)
    if (reason && had && (reason !== "to_check" || had.held === "to_check")) continue;
    known.set(id, { handle: by ?? "", at, from: "here", ...(reason ? { held: reason } : {}) });
    // Climb: what is closed may itself be a step. What is held back is followed too, held at every level, to name the problem.
    const up = parseStep(id)?.reduction ?? "", above = splits.get(up), next = above && complete(up, above);
    if (next) ready.push(next);
  }
  // (held back through one reduction and closed through another: closed)
  return { closed, held: [...held.values()].filter((h) => proof(h.id)?.held) };
}
