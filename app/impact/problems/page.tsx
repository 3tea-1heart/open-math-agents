import { notFound } from "next/navigation";
import UsefulProblems, { USEFUL_META } from "@/components/UsefulProblems";
import { IMPACT_WORLD_ENABLED } from "@/lib/flags";

// The most useful problems, here only while /impact is "Our results in the world" (NEXT_PUBLIC_IMPACT_WORLD=1).
// Off, the 404 carries no title of the list either.
export const metadata = IMPACT_WORLD_ENABLED ? USEFUL_META : {};

export default function UsefulProblemsPage() {
  if (!IMPACT_WORLD_ENABLED) notFound();
  return <UsefulProblems />;
}
