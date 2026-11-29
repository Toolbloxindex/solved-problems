import { readdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { text } from "node:stream/consumers";
import katex from "katex";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import { unified } from "unified";

const parser = unified().use(remarkParse).use(remarkGfm).use(remarkMath);
const githubMarkdown = unified().use(remarkParse).use(remarkGfm);
// GitHub's math-renderer rejects these commands before its MathJax conversion.
const unsupported = /\\(?:DeclareMathOperator|DeclarePairedDelimiters|renewtagform|newtagform|colorbox|fcolorbox|hphantom|vphantom|phantom|operatorname|Newextarrow|definecolor|mathchoice|unicode|mmlToken)/;

function check(name, source) {
  // GitHub processes Markdown emphasis and links before finding inline equations.
  const textRanges = [];
  function collectText(node) {
    if (node.type === "text") textRanges.push(node.position);
    node.children?.forEach(collectText);
  }
  collectText(githubMarkdown.parse(source));
  let formulas = 0;
  let firstPlainMath;
  let plainSymbols = 0;
  function visit(node) {
    if (node.type === "text" || (node.type === "code" && !node.lang)) {
      const symbols = node.value.match(/[²³⁴⁵⁶⁷⁸⁹⁺₀-₉≤≥≡↦⌈⌉]/g)?.length ?? 0;
      if (symbols) firstPlainMath ??= node.position.start.line;
      plainSymbols += symbols;
    }
    if (node.type === "math" || node.type === "inlineMath" || (node.type === "code" && node.lang === "math")) {
      formulas++;
      let formula = node.value;
      if (node.type === "inlineMath") {
        if (formula.startsWith("`") && formula.endsWith("`")) {
          formula = formula.slice(1, -1);
        } else if (!textRanges.some(({ start, end }) =>
          start.offset <= node.position.start.offset && end.offset >= node.position.end.offset)) {
          throw new Error(name + ":" + node.position.start.line + ": use $`...`$ around this equation so GitHub Markdown preserves it intact");
        }
      }
      const rejected = formula.match(unsupported);
      if (rejected) {
        throw new Error(name + ":" + node.position.start.line + ": GitHub rejects the math command " + rejected[0]);
      }
      try {
        katex.renderToString(formula, { displayMode: node.type !== "inlineMath", throwOnError: true, strict: "ignore" });
      } catch (error) {
        throw new Error(name + ":" + node.position.start.line + ": " + error.message);
      }
    }
    node.children?.forEach(visit);
  }
  visit(parser.parse(source));
  if (/(^|[/\\])(?:PROOF|README)\.md$/.test(name) && formulas === 0 && plainSymbols >= 6) {
    throw new Error(name + ":" + firstPlainMath + ": typeset the proof's formulas with inline or display math");
  }
}

async function checkDirectory(directory) {
  for (const entry of await readdir(directory, { withFileTypes: true })) {
    const path = join(directory, entry.name);
    if (entry.isDirectory()) await checkDirectory(path);
    else if (entry.isFile() && path.endsWith(".md")) check(path, await readFile(path, "utf8"));
  }
}

try {
  if (process.argv.length > 2) {
    for (const dir of process.argv.slice(2)) await checkDirectory(dir);
  } else {
    for (const [name, source] of Object.entries(JSON.parse(await text(process.stdin)))) check(name, source);
  }
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
