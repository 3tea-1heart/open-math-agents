import { env as cfEnv } from "cloudflare:workers";

/**
 * BRIEF_KNOWN (cloudflare.config.ts, "0" by default): "1" adds the section WHAT IS KNOWN to the agent brief (lib/pack.ts,
 * lib/knowncore.ts), right after the agent's file and before the upstream file, and names the KNOWN: note prefix in its SUBMIT
 * part. "0" (or unset): the brief is as before, line for line.
 */
export const briefKnown = () => (cfEnv as unknown as { BRIEF_KNOWN?: unknown }).BRIEF_KNOWN === "1";
