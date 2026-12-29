import { statementUnderReview } from "@/lib/outcome";
import { withdrawnFrom } from "@/lib/withdrawn";
import type { ReviewFlag } from "@/lib/handoutstop";

/** The review flag of one problem or step id for the statement notice (lib/handoutstop.ts statementNotice, which walks the
 * lineage): withdrawn (lib/withdrawn.ts) first, then flagged in review (content/open_review.json "misstated"). */
export const reviewFlag = (id: string): ReviewFlag => withdrawnFrom(id) ? "withdrawn" : statementUnderReview(id) ? "under_review" : null;
