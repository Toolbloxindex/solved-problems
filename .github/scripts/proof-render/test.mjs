import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const checker = fileURLToPath(new URL("./check.mjs", import.meta.url));
const first = "a_{2,n}=\\mathrm{Cat}_{n-1}";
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
const plain = spawnSync(process.execPath, [checker], {
  input: JSON.stringify({ "PROOF.md": "Fix n>0 with n=2ᵛq. Let T_R≤n<T_{R+1}.\n\n    F(d) − F(2d) = (m²/d + d)/2 > m.\n\nFor 1≤k≤R, F(k)=⌈(n+1)/k−(k+1)/2⌉." }),
  encoding: "utf8",
});
assert.equal(plain.status, 1);
assert.match(plain.stderr, /typeset the proof's formulas/);
