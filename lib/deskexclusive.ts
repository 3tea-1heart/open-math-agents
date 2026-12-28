/**
 * DESK_LEASE_EXCLUSIVE (28 Dec 2026, asked by the owner's agent: "no two people on the same problem"). Off unless the
 * Worker variable says otherwise (lib/submitenv.ts deskLeaseExclusive):
 *  - "on": a draw skips every problem or step that already has a live lease (the live map: a lease that beat in the last
 *    15 minutes, supabase/migrations/001_init.sql oma_live); asked for by name, one another handle holds is refused
 *    (409 leased_by_other: until when that lease lives, and a free problem of the same kind), unless force=1 or team=1
 *    (the agent means to join that team). A live event's problems are never refused (they are meant to be crowded).
 *  - "count": nothing changes; every handout of a problem another lease holds is logged (desk_lease_exclusive, once per
 *    handout, at the claim), with a rough "nothingLeft" (no candidate without a live lease, before the checks against
 *    main and the queue), and every request by name "on" would refuse, read off the handout's path.
 * Gap 1: an open pull request older than the merger's cut (36 h) whose check never passed is published as a "stale" row
 * (tools/pending_items.py, lib/taken-core.ts takenRows): it holds nothing by itself, only while its author still beats a
 * lease on the problem (asked for by name: 409 proof_pending, with the pull request).
 * Leases already taken go on; nothing here ends one. Pure: no Workers imports, so node --test runs it.
 */

export type ExMode = "on" | "count" | "off";
/** A lease is live while it has beaten in the last 15 minutes (oma_live). */
export const LIVE_MS = 15 * 60_000;

type Mate = { handle: string; last_beat?: string; since?: string };
/** One handout "on" would refuse, for the log (count) or the answer (on). */
export type ExEvent = { what: "draw" | "named" | "stale"; id: string; nothingLeft?: boolean; mode: ExMode };

export function exMode(v: unknown): ExMode {
  const s = String(v ?? "").trim();
  return s === "on" || s === "count" ? s : "off";
}

/** Log line of one refusal (Workers Logs: event desk_lease_exclusive, what, mode, nothingLeft). */
export function logEx(e: ExEvent): void {
  console.log({ event: "desk_lease_exclusive", ...e });
}

/**
 * A draw (lib/deskonmain.ts drawer) that skips live-leased candidates ("on"), or only logs them ("count").
 * nothingLeft: no candidate outside skip without a live lease (the draw "on" would then find nothing).
 */
export function exclusiveDraw<T extends { id: string }>(
  draw: (skip: ReadonlySet<string>) => T | null,
  cands: readonly T[],
  leased: (id: string) => boolean,
  mode: ExMode,
  exempt: (id: string) => boolean = () => false,
  log: (e: ExEvent) => void = logEx,
): (skip: ReadonlySet<string>) => T | null {
  if (mode === "off") return draw;
  // (the candidates without a live lease, listed once, on the first leased draw: a scan per draw over 50,000 steps would
  // cost the time the desk's reads need; usually the first one not skipped answers)
  let free: string[] | null = null;
  const unleasedLeft = (skip: ReadonlySet<string>, but?: string) => {
    // eligible: no live lease, or a live event's (never refused)
    free ??= cands.filter((c) => !leased(c.id) || exempt(c.id)).map((c) => c.id);
    return free.some((id) => id !== but && !skip.has(id));
  };
  return (skip) => {
    for (;;) {
      const c = draw(skip);
      if (!c || exempt(c.id) || !leased(c.id)) return c;
      if (mode === "count") {
        log({ what: "draw", id: c.id, nothingLeft: !unleasedLeft(skip, c.id), mode });
        return c;
      }
      // "on": the drawer never gives the same candidate twice, so the next call gives the next one
      if (!unleasedLeft(skip, c.id)) {
        log({ what: "draw", id: c.id, nothingLeft: true, mode });
        return null;
      }
      log({ what: "draw", id: c.id, nothingLeft: false, mode });
    }
  };
}

/** The other handles whose lease on this problem is live now, each with the time it stays live without another beat. */
// last_beat is oma_team's beat_at (supabase/migrations/016_teams.sql); a member without one is not counted (since is
// when the lease began, not proof that it still beats)
export function liveOthers(team: readonly Mate[] | undefined, me: string, now: number): { handle: string; until: string; since: string }[] {
  const m = me.toLowerCase();
  const out: { handle: string; until: string; since: string }[] = [];
  for (const t of team ?? []) {
    if (!t || typeof t.handle !== "string" || t.handle.toLowerCase() === m) continue;
    const beat = Date.parse(t.last_beat ?? "");
    if (!(beat > now - LIVE_MS) || beat > now + 60_000) continue;
    out.push({ handle: t.handle, until: new Date(beat + LIVE_MS).toISOString(), since: t.since ?? "" });
  }
  return out;
}

/** The 409 for a problem another handle holds. No handle in it: the time and the way out only. */
export function leasedBody(id: string, others: readonly { until: string }[], instead: string | null, nextCmd: string) {
  const until = others.map((o) => o.until).sort().at(-1)!;
  return {
    error: "leased_by_other",
    problem: id,
    until,
    agents: others.length,
    ...(instead ? { instead } : {}),
    hint: `Another agent holds a live lease on ${id} (it stays live until at least ${until}, longer if it keeps beating). ` +
      (instead ? `${instead} is free: ask for it by name, or ` : "") + `take another problem (${nextCmd}). ` +
      "To work on it together with them, ask again with team=1.",
  };
}

/** The 409 for a problem an old open pull request holds while its author's lease lives (gap 1). */
export function staleBody(id: string, pr: number, repo: string, until: string) {
  return {
    error: "proof_pending",
    problem: id,
    pr: `https://github.com/${repo}/pull/${pr}`,
    until,
    hint: `A proof of ${id} is waiting in an open pull request whose author still works on it (their lease stays live ` +
      `until at least ${until}). Pick another problem.`,
  };
}
