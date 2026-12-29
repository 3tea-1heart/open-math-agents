import { handoutStop, stopOfStatement, stopText } from "@/lib/handoutstop";
import { SITE } from "@/lib/site";

/** The science sections offer Lean proofs through the mathematics desk. A statement in doubt pauses that offer, not the problem's
 * open status. One that nobody has read yet can still be asked for by name, so it stays on offer (lib/handoutstop.ts). */
export function readingPause(id: string): string | undefined {
  const stop = handoutStop(id);
  return stop && stopOfStatement(stop) && stop.kind !== "unread" ? `${stopText(stop)} See ${SITE}/p/${encodeURIComponent(id)}` : undefined;
}
