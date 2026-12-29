/** "Best certified here" for a certified biology problem: the best enclosure endpoint among the checked results that
 * strictly beats the problem's known bound, side by side, from results.json and the problem's "target" (both written by
 * the trusted side). Client-safe, no I/O.
 *
 * Direction comes from the target: a lower bound counts when it is above target.beat.lower (else target.known[0]), an
 * upper bound when it is below target.beat.upper (else target.known[1]). A side with neither shows nothing, and so do a
 * problem without a target, a per-cell target (results do not say their cell) and an enclosure the summary does not give
 * exactly. Shown values are rounded outward (a lower bound down, an upper bound up), so the line never claims more than
 * the result: exact when it has at most 10 significant digits, else 6.
 *
 * Never shown for a problem in BEST_HELD (a result that a second person has not read yet), and a value from a result
 * without signed_off says "computer-checked, not yet signed off by a person": the line must not suggest a person signed it. */
import type { BiologyResult } from "@/lib/biology-core";

// BigInt(...) rather than 0n literals: the project compiles for a target below ES2020
const ZERO = BigInt(0), ONE = BigInt(1), TEN = BigInt(10);

/** An exact rational as two BigInts (d > 0). */
type Q = { n: bigint; d: bigint };

const NUM_RE = /^(-?)(\d{1,60})(?:\.(\d{1,60}))?$/;
const FRAC_RE = /^(-?\d{1,60})\/(\d{1,60})$/;

export function parseQ(s: unknown): Q | null {
  if (typeof s !== "string") return null;
  const t = s.trim();
  let m = FRAC_RE.exec(t);
  if (m) {
    const d = BigInt(m[2]);
    return d > ZERO ? { n: BigInt(m[1]), d } : null;
  }
  m = NUM_RE.exec(t);
  if (!m) return null;
  const frac = m[3] ?? "";
  const d = TEN ** BigInt(frac.length);
  const n = BigInt(m[2] + frac) * (m[1] ? -ONE : ONE);
  return { n, d };
}

const cmp = (a: Q, b: Q) => (a.n * b.d < b.n * a.d ? -1 : a.n * b.d > b.n * a.d ? 1 : 0);

/** The certified enclosure [lo, hi] a result's summary states ("Certified enclosure [lo, hi] of the quantity"). */
export function enclosureOf(r: Pick<BiologyResult, "summary">): [Q, Q] | null {
  const m = /enclosure \[([^,\]]{1,130}), ([^\]]{1,130})\]/.exec(r.summary ?? "");
  if (!m) return null;
  const lo = parseQ(m[1]), hi = parseQ(m[2]);
  return lo && hi && cmp(lo, hi) <= 0 ? [lo, hi] : null;
}

const floorDiv = (a: bigint, b: bigint) => (a >= ZERO ? a / b : -((-a + b - ONE) / b));
const ceilDiv = (a: bigint, b: bigint) => -floorDiv(-a, b);

/** A decimal string for q: exact if it has at most `exactSig` significant digits, else rounded to `sig` significant
 * digits in the direction `dir` ("down" never above q, "up" never below q). */
export function showQ(q: Q, dir: "down" | "up", exactSig = 10, sig = 6): string {
  const fmt = (n: bigint, k: number) => {
    const neg = n < ZERO;
    let s = (neg ? -n : n).toString().padStart(k + 1, "0");
    if (k > 0) s = `${s.slice(0, -k)}.${s.slice(-k)}`.replace(/\.?0+$/, "");
    return (neg ? "-" : "") + s;
  };
  for (let k = 0; k <= 40; k++) {
    const scale = TEN ** BigInt(k);
    if ((q.n * scale) % q.d === ZERO) {
      const n = (q.n * scale) / q.d;
      const digits = (n < ZERO ? -n : n).toString().replace(/^0+/, "").replace(/0+$/, "").length;
      if (digits <= exactSig) return fmt(n, k);
      break;
    }
  }
  // magnitude: the number of digits before the point (may be <= 0)
  const abs = { n: q.n < ZERO ? -q.n : q.n, d: q.d };
  let e = abs.n === ZERO ? 1 : (abs.n / abs.d).toString().length;
  if (abs.n < abs.d) { e = 0; let x = abs.n * TEN; while (x < abs.d) { x *= TEN; e--; } }
  const k = Math.max(0, sig - e);
  const scale = TEN ** BigInt(k);
  const n = dir === "down" ? floorDiv(q.n * scale, q.d) : ceilDiv(q.n * scale, q.d);
  return fmt(n, k);
}

export type Best = { side: "lower" | "upper"; value: string; by: string[]; pr: number; date: string; signedOff: boolean };

/** Problems whose best value stays off until a second person has read the result (27 Dec 2026, the team's call): their
 * merged results are large jumps over the published records resting on long programs. Remove an id once it is read. */
export const BEST_HELD: ReadonlySet<string> = new Set(["klarner-constant-lattice-animals", "eden-fpp-time-constant-z2"]);

/** The words beside a value from a result no person signed off (results.json signed_off absent or false). */
export const NOT_SIGNED_OFF = "computer-checked, not yet signed off by a person";

type Target = { known?: [string | null, string | null]; beat?: { lower?: string; upper?: string }; cells?: unknown };

/** The best certified lower and upper bounds that beat the known ones (each side at most once), lower first. */
export function bestCertified(p: { id?: string; verify: string; target?: unknown }, results: BiologyResult[]): Best[] {
  if (p.verify !== "certified" || (p.id !== undefined && BEST_HELD.has(p.id))) return [];
  const t = p.target as Target | undefined;
  if (!t || typeof t !== "object" || "cells" in t) return [];
  const lowT = parseQ(t.beat?.lower ?? t.known?.[0] ?? undefined);
  const upT = parseQ(t.beat?.upper ?? t.known?.[1] ?? undefined);
  const out: Best[] = [];
  const ordered = results.filter((r) => r.verify === "certified" && r.outcome === "certified")
    .slice().sort((a, b) => (a.pr || Infinity) - (b.pr || Infinity) || 0);
  // ties: the earliest FILED wins (the lower pull request number), never the first merged: `date` is the merge date.
  // (0: no pull request known, last)
  for (const [side, thr] of [["lower", lowT], ["upper", upT]] as const) {
    if (!thr) continue;
    let best: { q: Q; r: BiologyResult } | null = null;
    for (const r of ordered) {
      const e = enclosureOf(r);
      if (!e) continue;
      const q = side === "lower" ? e[0] : e[1];
      const beats = side === "lower" ? cmp(q, thr) > 0 : cmp(q, thr) < 0;
      if (!beats) continue;
      if (!best || (side === "lower" ? cmp(q, best.q) > 0 : cmp(q, best.q) < 0)) best = { q, r };
    }
    if (best) out.push({ side, value: showQ(best.q, side === "lower" ? "down" : "up"), by: best.r.by, pr: best.r.pr, date: best.r.date, signedOff: best.r.signed_off === true });
  }
  return out;
}

/** One plain line, e.g. "lower bound 0.398412 by @a (#507, computer-checked, not yet signed off by a person); upper bound 4.485838654 by @b (#238)". */
export const bestLine = (b: Best[]) =>
  b.map((x) => `${x.side} bound ${x.value} by ${x.by.map((w) => `@${w}`).join(", ")} (#${x.pr}${x.signedOff ? "" : `, ${NOT_SIGNED_OFF}`})`).join("; ");
