import Link from "@/components/Link";
import { tx } from "@/lib/i18n";

/** The mathematics page shows the Lean statement and, when available, its review form. */
export default function ReadingPause({ id }: { id: string }) {
  return <p className="callout"><Link href={`/p/${encodeURIComponent(id)}`} {...tx("Nobody has read this Lean statement against its source yet. The desk does not hand it out by itself, but you can choose it.")} /></p>;
}
