import { readdir, readFile } from "node:fs/promises";
import { join } from "node:path";
import { text } from "node:stream/consumers";
import katex from "katex";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import { unified } from "unified";

const parser = unified().use(remarkParse).use(remarkGfm).use(remarkMath);

function check(name, source) {
  function visit(node) {
    if (node.type === "math" || node.type === "inlineMath" || (node.type === "code" && node.lang === "math")) {
      try {
        katex.renderToString(node.value, { displayMode: node.type !== "inlineMath", throwOnError: true, strict: "ignore" });
      } catch (error) {
        throw new Error(name + ":" + node.position.start.line + ": " + error.message);
      }
    }
    node.children?.forEach(visit);
  }
  visit(parser.parse(source));
}

async function checkDirectory(directory) {
  for (const entry of await readdir(directory, { withFileTypes: true })) {
    const path = join(directory, entry.name);
    if (entry.isDirectory()) await checkDirectory(path);
    else if (entry.isFile() && path.endsWith(".md")) check(path, await readFile(path, "utf8"));
  }
}

if (process.argv.length > 2) {
  for (const dir of process.argv.slice(2)) await checkDirectory(dir);
} else {
  for (const [name, source] of Object.entries(JSON.parse(await text(process.stdin)))) check(name, source);
}
