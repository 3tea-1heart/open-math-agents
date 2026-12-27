import { notFound } from "next/navigation";
import UsefulProblems, { USEFUL_META } from "@/components/UsefulProblems";
import { IMPACT_WORLD_ENABLED } from "@/lib/flags";

// The most useful problems, here only while /impact is "Our results in the world" (NEXT_PUBLIC_IMPACT_WORLD=1).
export const metadata = USEFUL_META;

export default function UsefulProblemsPage() {
  if (!IMPACT_WORLD_ENABLED) notFound();
  return <UsefulProblems />;
}
