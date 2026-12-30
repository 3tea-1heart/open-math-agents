import { shares } from "@/lib/votecore";
import { VOTE_FIELDS } from "@/lib/votefields";

/**
 * Which three fields the home page shows (components/VoteHome.tsx, VoteHomeCards.tsx). Pure and client-safe, but it brings the whole list
 * (about 5 KB compressed): a browser loads it only when the block is near.
 *
 * The three fields with the most votes, the first on the left, in the order of the full list (/vote). The page itself is one page for
 * everybody, written without a call: its three are those of the hour, each field in its turn, and they stay only without an answer or
 * without scripts. A browser then puts the three with the most votes in their place.
 */
export type Card = { id: string; name: string; ask: string };
export const THREE = 3;

const card = ({ id, name, ask }: Card): Card => ({ id, name, ask });
const cards = (at: number, step: number) => Array.from({ length: THREE }, (_, i) => card(VOTE_FIELDS[(at + i * step) % VOTE_FIELDS.length]));
const prime = (a: number, n: number): boolean => (n === 0 ? a === 1 : prime(n, a % n));
const stepsOf = (n: number) => Array.from({ length: n }, (_, k) => k).filter((k) => k > 0 && prime(k, n));

/** The three of an hour (hours since 1970). */
export function threeOfHour(hour: number): Card[] {
  const n = VOTE_FIELDS.length, steps = stepsOf(n), step = steps[Math.floor(steps.length * 0.37)];
  return cards((hour * THREE * step) % n, step);
}

/** The three fields with the most votes, the first one first; a tie stays in the order of the list, as on /vote. */
export function mostVoted(votes: Record<string, number>): Card[] {
  const top = shares(VOTE_FIELDS.map((f) => f.id), votes).slice(0, THREE);
  return top.map((r) => card(VOTE_FIELDS.find((f) => f.id === r.id)!));
}

/** The same three again, by their names (after a login), or null when one is no longer in the list. */
export function theseThree(ids: readonly string[]): Card[] | null {
  const three = ids.flatMap((id) => VOTE_FIELDS.filter((f) => f.id === id).map(card));
  return three.length === THREE && new Set(ids).size === THREE ? three : null;
}
