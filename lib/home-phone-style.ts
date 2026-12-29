/** The section cards of the home page on a phone (components/HomeDomains.tsx), after every other rule of those cards.
 * Up to 720 px wide: slim tiles, two per row, the section's name and its number on one line. The sentence and the link's
 * words are left out there (the whole tile is the link, and each section's page says more), and so is "New". Ten sections
 * take the height that three cards took. Wider than 720 px, nothing changes. Mathematics keeps its link's words, small, on a second line:
 * its tile does not open a section but scrolls to the list below, which nothing else on the tile says (testers missed it, 27 Dec 2026). */
export const HOME_DOMAINS_PHONE_CSS = `
.domain .k-name{display:none}
@media (max-width:720px){
.domains.domains{grid-template-columns:repeat(2,minmax(0,1fr));gap:8px;margin-bottom:20px}
.domains .domain.domain{display:grid;grid-template-columns:minmax(0,1fr) auto;align-items:center;column-gap:5px;padding:6px 10px;min-height:48px;border-color:transparent;box-shadow:none;background:var(--accent-tint)}
.domains .domain.domain:hover,.domains .domain.domain:focus-visible{border-color:var(--accent)}
.domains .domain .k{grid-column:1;grid-row:1;min-width:0;font-size:clamp(.7rem,3.2vw,.82rem);line-height:1.2;letter-spacing:0;text-transform:none;color:var(--text);overflow-wrap:break-word;hyphens:auto}
.domains .domain .k-new{display:none}
.domains .domain .k-name{display:block}
.domains .domain .n{grid-column:2;grid-row:1;margin:0;font-size:clamp(.92rem,4.5vw,1.2rem);line-height:1;white-space:nowrap;color:var(--accent)}
.domains .domain .n.soon{font-size:.75rem;white-space:normal;text-align:right;max-width:9ch}
.domains .domain p,.domains .domain .go{display:none}
.domains .domain.math .go{display:block;grid-column:1/-1;grid-row:2;margin:2px 0 0;font-size:.72rem;line-height:1.2}
}`;
