import ImpactWorld from "@/components/ImpactWorld";
import UsefulProblems, { USEFUL_META } from "@/components/UsefulProblems";
import { IMPACT_WORLD_ENABLED } from "@/lib/flags";
import { getProblem } from "@/lib/catalog";
import { physicsProblem } from "@/lib/physics";
import { shown, type Published } from "@/lib/impactworld";
import PUBLISHED from "@/content/impact/published.json";

// NEXT_PUBLIC_IMPACT_WORLD=1: "Our results in the world" (only content/impact/published.json); off: the most useful problems, as before.
export const metadata = IMPACT_WORLD_ENABLED
  ? {
      title: "Our results in the world",
      description: "What changed because these problems were solved: results proved on Left to Solve and used in papers, libraries and databases, each with its source.",
    }
  : USEFUL_META;

/** A result of the mathematics catalogue (/p/<id>) or of physics (/physics/p/<id>). */
function find(id: string): { title: string; href: string } | null {
  const p = getProblem(id);
  if (p) return { title: p.title, href: `/p/${encodeURIComponent(id)}` };
  const ph = physicsProblem(id);
  return ph ? { title: ph.title, href: `/physics/p/${encodeURIComponent(id)}` } : null;
}

export default function ImpactPage() {
  return IMPACT_WORLD_ENABLED ? <ImpactWorld data={shown(PUBLISHED as Published, (id) => !!find(id))} find={find} /> : <UsefulProblems />;
}
