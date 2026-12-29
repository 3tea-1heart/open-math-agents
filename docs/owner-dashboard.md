# The owner's dashboard

`/owner`: one private page, in French, for one person. Merges against the minimum of 300 an hour, the queue, visits, errors and the month's
costs. For anybody else, logged in or not, the address does not exist.

- **Decides who:** `lib/ownergate.ts`, the one check for every private page of the owner.
- **Reads:** `lib/ownerdash.ts`. **Counts, prices, questions to Cloudflare:** `lib/ownerfigures.ts`. **Draws:** `lib/ownerpage.ts`.
- **Called by** `worker/entry.ts`, before the application. It is not a page of `app/`, so no list of routes, script or navigation names it.

| Setting | Where | Meaning |
|---|---|---|
| `OWNER_DASH` | `cloudflare.config.ts` | `"1"` turns it on; anything else, or nothing: off |
| `LANDABLE_COUNT` | `cloudflare.config.ts` (not there yet) | `"1"` adds, next to the open pull requests, the proof files that can still arrive on main (`docs/ops-status.md`); "inconnu" while the PR ledger is not known |
| `SPLIT_CLOSE` | `cloudflare.config.ts` | `"list"` adds the problems whose steps are all proved, some recorded by the database and some by the merge ledger only, with the reason for each one held back; `"on"` also shows as solved, with 0 points, those approved in `data/split_approved.json`, and no other; `"0"`: no section, nothing computed (`lib/splitclose.ts`) |
| `oma_private.ops_owner` | database, one private row | who the owner is (`docs/ops-notice.md`); read by `063_owner_session.sql` |
| `CF_ANALYTICS_TOKEN`, `CF_ACCOUNT_ID`, `CF_ZONE_ID` | Worker secrets | Cloudflare's figures. Without them the page works and says what is missing |

## Who gets in

The site's own login, with GitHub. At every request the database is asked whether the session is open, was opened by GitHub's account of the owner's
number (not by a password, an emailed reset, or another GitHub account linked for a while), is of the owner's account, and whether that number is still
linked to it. The number is compared, never the name. A login lasts 7 days; linking another login to the account ends its way in here until the next GitHub login. The key of `/owner/proposals` is not needed: a second secret to type on a phone, for a page
that only shows figures.

Everything else goes on to the application, which answers its own 404: another member, a wrong or old cookie, `/owner/`, another method, a
navigation of the site's scripts, a database that does not answer. Without a login nothing is read. Nothing is stored: `private, no-store`, and
`worker/entry.ts` keeps nothing under `/owner`. No script runs on the page.

## Where the figures come from

- **Merges:** the two counters of `docs/ops-status.md`. A step of the cron keeps 100 minutes of them in `ops_state` (`owner:trail`), one write
  every five minutes. The minimum counts pull requests merged, as the alert does; website files are shown apart. While the merger is silent its merges are unknown, not zero.
- **Visits, errors, usage:** Cloudflare's GraphQL Analytics API, totals only: no address, no cookie, no person, and nothing added to the site's
  pages. Asked only when the owner opens the page, at most every ten minutes, one question per figure, kept in `ops_state` (`owner:cf`).
- **Complete problems not closed:** written by the job that renews the solved list, about every two minutes, in `ops_state` (`owner:splits`), with a copy in KV when `SPLIT_CLOSE` is `"on"`. Only with `SPLIT_CLOSE`. A closing nobody approved is held "to be checked by a person": a maintainer approves it on main with a line in `data/split_approved.json` (`problem`, `reduction`, `date`, `by`), which counts for that reduction only; each step closed the same way below needs its own. The warnings beside a held closing (files that say they are adapted from outside work, files not read or not on main, dates of the statements that stop too early) approve and hold nothing. "stopped:<kind>" beside a closing, approved or not, says that the desk no longer hands the problem out (`lib/handoutstop.ts`): it is read when the page is made, never by what decides a closing, points or credit, so a closing approved before stays until its line is taken out. When the reports, the approvals, the index of main or the statements' dates cannot be read, the last list stays and the page says so. Anyone can hold a problem back by reporting it solved elsewhere; a maintainer ends it on main, with an entry in `data/elsewhere_cleared.json` (`reason`, `date`, `urls`: the link judged wrong) or, when the report is right, a file in `data/settled_elsewhere/`.
- **Costs:** Cloudflare's usage since the 1st, at the public prices of 25 December 2026 (developers.cloudflare.com: Workers, D1, KV, R2, Email
  Service), carried on at the same pace to the month's end. Supabase is a fixed amount written by hand
  in `ops_state` (`owner:supabase`, dollars a month): this repository is public, so it is never written here. What nobody measures is written "inconnu" and not counted.

The token: Cloudflare, custom token, **Account Analytics: Read** (this account only) and **Analytics: Read** (the zone lefttosolve.com only). It can change
nothing. It is still a secret worth guarding: analytics also hold visitors' addresses and who the site's emails went to, which this page never asks for.

Tests: `node --experimental-strip-types --no-warnings --test tests/ownerdash.test.mjs`, and `bash tests/test_owner_session_sql.sh` (PostgreSQL).
Undo: `OWNER_DASH` to `"0"`, then `supabase/operations/063_owner_session_rollback.sql` (before the one of 053: it reads that row).
