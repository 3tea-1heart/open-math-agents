/**
 * The Workers side of lib/newcomer.ts: the switch (DESK_NEWCOMER, the DESK_KV keys) and the handle's state, one indexed read
 * of the desk (supabase/migrations/065 oma_newcomer_state; lib/deskd1.ts newcomer_state) kept 60 s per handle.
 * Null means "the desk draws as before": switched off, the read refused (the migration not applied: then not asked again
 * for 5 minutes), failed or late.
 *
 * lib/db.ts is imported as a namespace and cloudflare:workers on demand, so the desk's tests that stub those modules
 * without these names still load the route; there the switch reads as off.
 */
import * as db from "@/lib/db";
import { NEWCOMER_MS, NEWCOMER_OFF_KEY, NEWCOMER_ON_KEY, newcomerOn, newcomerStateOf, newcomerWhy, type NewcomerWhy } from "@/lib/newcomer";

type KV = { get(k: string, o: { type: "text"; cacheTtl: number }): Promise<string | null> };
type Env = { DESK_NEWCOMER?: unknown; DESK_KV?: KV };

async function workerEnv(): Promise<Env | null> {
  try {
    return ((await import("cloudflare:workers")) as unknown as { env: Env }).env ?? null;
  } catch {
    return null;
  }
}

const kvHas = async (kv: KV | undefined, key: string) => {
  const v = await kv?.get(key, { type: "text", cacheTtl: 60 }).catch(() => null);
  return v !== null && v !== undefined;
};

/** Switched on: DESK_NEWCOMER = "1" or the DESK_KV key NEWCOMER_ON_KEY, and not the key NEWCOMER_OFF_KEY. */
export async function newcomerSwitch(): Promise<boolean> {
  const env = await workerEnv();
  if (!env) return false;
  const [on, off] = await Promise.all([newcomerOn(env.DESK_NEWCOMER) ? true : kvHas(env.DESK_KV, NEWCOMER_ON_KEY), kvHas(env.DESK_KV, NEWCOMER_OFF_KEY)]);
  return on && !off;
}

const PAUSE_MS = 300_000;
let pausedUntil = 0;

/** Why this handle gets easier problems first (lib/newcomer.ts newcomerWhy), or null: off, not a newcomer, or unknown. */
export async function newcomerReason(handle: string): Promise<NewcomerWhy> {
  if (Date.now() < pausedUntil || !(await newcomerSwitch())) return null;
  const call = (db as unknown as { deskCall?: (fn: string, a: Record<string, unknown>, ttl: number) => Promise<unknown> }).deskCall;
  if (!call) return null;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const read = call("newcomer_state", { handle }, 60).then(newcomerStateOf, (e) => {
    pausedUntil = Date.now() + PAUSE_MS;
    console.error("newcomer_state", e);
    return null;
  });
  try {
    const s = await Promise.race([read, new Promise<null>((res) => { timer = setTimeout(() => res(null), NEWCOMER_MS); })]);
    return newcomerWhy(s);
  } finally {
    clearTimeout(timer);
  }
}

/** For tests: forget the pause. */
export function resetNewcomer() {
  pausedUntil = 0;
}
