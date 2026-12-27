import { Fragment } from "react";
import { tx } from "@/lib/i18n";
import { waitingParts, type Waiting } from "@/lib/waitingcore";

/**
 * One line beside a person's figures: their work that is waiting (lib/waitingcore.ts). Counts of files and pull requests,
 * set apart from the points and never added to them. Nothing waiting, or nothing known: nothing is written. `href`: where
 * each of them is listed with its state. `time`: the waiting-time line of the newest file sent through the site
 * (lib/sitewaitcore.ts, SITE_WAIT_LINE), or nothing.
 */
export default function WaitingLine({ w, href, time }: { w?: Waiting | null; href?: string; time?: string | null }) {
  const parts = waitingParts(w);
  if (!parts.length) return null;
  return <p className="pt-wait" data-waiting="">
    {href ? <a href={href} rel="nofollow"><b {...tx("Waiting")} /></a> : <b {...tx("Waiting")} />}
    <span>{parts.map((p, i) => <Fragment key={p.key}>{i > 0 && " · "}<span data-wait={p.key} {...tx(p.text, { n: p.n })} /></Fragment>)}</span>
    {time && <span data-wait="time" {...tx("Latest file sent: {line} (an estimate from the last 24 hours).", { line: time })} />}
    <small {...tx("Not points. Each one leaves this count once it is merged, credited or refused.")} />
  </p>;
}
