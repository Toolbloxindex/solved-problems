import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const checker = fileURLToPath(new URL("./check.mjs", import.meta.url));
const first = "a_{2,n}=\\operatorname{Cat}_{n-1}";
const second = "a_{5,n}/M_5(n)=S_n-d_ng_n+k_n";
for (const [wrap, expected] of [[x => "$" + x + "$", 1], [x => "$`" + x + "`$", 0]]) {
  const sentence = "Since " + wrap(first) + ", the identity gives " + wrap(second) + ".";
  const run = spawnSync(process.execPath, [checker], {
    input: JSON.stringify({ "PROOF.md": sentence }), encoding: "utf8",
  });
  assert.equal(run.status, expected, run.stderr);
  if (expected === 1) assert.match(run.stderr, /GitHub Markdown/);
}
const blocked = spawnSync(process.execPath, [checker], {
  input: JSON.stringify({ "PROOF.md": "$\\operatorname{Cat}(n)$" }), encoding: "utf8",
});
assert.equal(blocked.status, 1);
assert.match(blocked.stderr, /GitHub rejects the math command/);
