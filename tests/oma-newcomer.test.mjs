// tools/oma.sh for newcomers (27 Dec 2026, Phase B ask): a clone that has never sent anything sends its first proof at
// once (batch_due); a release as too_hard, missing_lemma or out_of_time suggests a step; next prints the desk's newcomer
// note, and for a step when its points are counted.
// Run: node --test tests/oma-newcomer.test.mjs   (bash, python3)
import assert from "node:assert/strict";
import test from "node:test";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const src = readFileSync(new URL("../tools/oma.sh", import.meta.url), "utf8");
const fn = (name) => {
  const start = src.indexOf(`\n${name}() {`);
  assert.ok(start > 0, name);
  return src.slice(start + 1, src.indexOf("\n}\n", start) + 3);
};

test("batch_due: the first proof of a clone that never sent anything is due at once; after that, count or age as before", () => {
  const dir = mkdtempSync(join(tmpdir(), "oma-nc-"));
  const now = Math.floor(Date.now() / 1000);
  const due = (env = {}) => {
    const sh = `BATCH_DIR=${dir}; BATCH_MAX=20; BATCH_MINUTES=60
batch_count() { echo 1; }
batch_lines() { printf '%s\\tproofs/x.lean\\n' ${now - 60}; }
${fn("batch_due")}
batch_due && echo due || echo wait`;
    return execFileSync("bash", ["-c", sh], { env: { ...process.env, ...env } }).toString().trim();
  };
  assert.equal(due(), "due");
  assert.equal(due({ OMA_FIRST_SEND: "0" }), "wait");
  writeFileSync(join(dir, "site.tsv"), "1\tproofs/y.lean\t7\n");
  assert.equal(due(), "wait");
  writeFileSync(join(dir, "site.tsv"), "");
  writeFileSync(join(dir, "sent.tsv"), `${now}\thttps://github.com/x/y/pull/1\tproofs/y.lean\tb\tp\n`);
  assert.equal(due(), "wait");
});

test("release: too_hard, missing_lemma and out_of_time suggest a step, except when it was a step", () => {
  const start = src.indexOf('    too_hard|missing_lemma|out_of_time) [[ $1 =~');
  assert.ok(start > 0);
  const line = src.slice(start, src.indexOf("\n", start));
  const run = (id, why) => execFileSync("bash", ["-c", `set -- "$0" "$1"\ncase "$2" in\n${line}\nesac`, id, why]).toString();
  for (const why of ["too_hard", "missing_lemma", "out_of_time"]) assert.match(run("erdos-1", why), /^oma: Try something smaller next: tools\/oma.sh next --kind step/);
  assert.equal(run("erdos-1", "submitted"), "");
  assert.equal(run("erdos-1.R2.H3", "too_hard"), "");
});

test("next: the newcomer note and, for a step, when points are counted", () => {
  const start = src.indexOf(`print("PROBLEM   ", p["id"]); print("TITLE     ", p["title"]); print("KIND      ", p["kind"]`);
  assert.ok(start > 0);
  const code = "import json,sys;d=json.load(sys.stdin);p=d[\"problem\"]\n" + src.slice(start, src.indexOf(`d["file"])'`, start) + 10).replaceAll(`'"'"'`, "'");
  const run = (d) => execFileSync("python3", ["-I", "-c", code], { input: JSON.stringify(d) }).toString();
  const base = { problem: { id: "a", title: "A", kind: "known", page: "u", statement: "s", lean: "l" }, othersWorking: 0, file: "proofs/a.lean" };
  assert.doesNotMatch(run(base), /NEWCOMER|POINTS {5}/);
  const out = run({ ...base, newcomer: { reason: "no_accepted_result", note: "You were dealt one of the easier\nopen problems." } });
  assert.match(out, /^NEWCOMER {3}You were dealt one of the easier open problems\.$/m);
  assert.match(run({ ...base, problem: { ...base.problem, id: "a.R1.H1", kind: "step" } }), /^POINTS {5}paid once every step of this problem's tree is proved\. Until then your proof counts under your name with 0 points\.$/m);
});
