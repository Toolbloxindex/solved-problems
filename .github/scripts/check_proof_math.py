"""Check the Markdown math notation used in GitHub proof articles."""
import argparse
from pathlib import Path
import re


FENCE = re.compile(r"^ {0,3}(\x60{3,}|~{3,})(.*)$")
CODE_SPAN = re.compile(r"(?<!\x60)(\x60+)(?!\x60).*?(?<!\x60)\1(?!\x60)", re.S)
DELIMITER = re.compile(r"(?<!\\)(?:\\\\)*\\([()[\]])")


def check_text(name, text):
    """Report paired TeX delimiters in prose, preserving line numbers in diagnostics."""
    lines = []
    fence = ""
    for line in text.splitlines():
        marker = FENCE.match(line)
        if fence:
            if marker and marker[1].startswith(fence) and not marker[2].strip():
                fence = ""
            lines.append("")
        elif marker:
            fence = marker[1]
            lines.append("")
        elif line.startswith(("    ", "\t")):
            lines.append("")
        else:
            lines.append(line)
    prose = CODE_SPAN.sub(lambda m: "\n" * m[0].count("\n"), "\n".join(lines))
    pending = {}
    for line_no, line in enumerate(prose.splitlines(), 1):
        if not line.strip():
            pending.pop("(", None)
        for match in DELIMITER.finditer(line):
            mark = match[1]
            if mark in "([":
                pending[mark] = line_no
            elif (opening := {")": "(", "]": "["}[mark]) in pending:
                location = pending.pop(opening)
                raise ValueError(
                    f"{name}:{location}: use $...$ for inline math or $$ on separate "
                    "lines for display math so the equation renders on GitHub"
                )


def check_files(files):
    for name, text in files.items():
        if name.lower().endswith(".md"):
            check_text(name, text)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    errors = []
    for path in parser.parse_args().paths:
        files = sorted(path.rglob("*.md")) if path.is_dir() else [path]
        for source in files:
            try:
                check_text(str(source), source.read_text(encoding="utf-8"))
            except ValueError as error:
                errors.append(str(error))
    if errors:
        raise SystemExit("\n".join(errors))
