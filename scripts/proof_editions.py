"""Format GitHub reader editions and verify their original tagged review inputs."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from urllib.parse import urljoin


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = Path("proof-editions")
REPOSITORY = "https://github.com/Toolbloxindex/solved-problems"
DELIMITERS = re.compile(
    r"(?P<code>`+)[\s\S]*?(?P=code)|~~~[\s\S]*?~~~"
    r"|\$`[\s\S]*?`\$"
    r"|(?P<dollars>\${2,})(?!\$)[\s\S]*?(?P=dollars)(?!\$)"
    r"|\\\((?P<inline>[\s\S]*?)\\\)|\\\[(?P<display>[\s\S]*?)\\\]"
    r"|(?<![\\$])\$(?![$\s])(?P<dollar_inline>(?:\\.|[^\\$\r\n])+?)(?<!\s)\$(?!\$)"
)
LINK = re.compile(r"(?<=\]\()([A-Za-z0-9_./-]+\.(?:md|lean|json|txt|py)(?:#[^\s)]+)?)(?=\))")
MATH_FENCE = re.compile(r"(?:`{3,}|~{3,})math[ \t]*(?:\r?\n)")
OPERATOR = re.compile(r"(?<!\\)\\operatorname(\*)?\{([A-Za-z]+)\}")
MATH_MARKDOWN = re.compile(r"[_*<>&\[\]~|]|\\[^\w\s]")
TYPESETTING = json.loads(Path(__file__).with_name("proof-typesetting.json").read_text(encoding="utf-8"))


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def tagged_file(version, filename):
    return git("show", f"{version}:{filename}")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def typeset(source):
    edits = TYPESETTING.get(digest(source.encode("utf-8")), ())
    if isinstance(edits, str):
        edits = TYPESETTING[edits]
    for old, new in edits:
        if source.count(old) != 1:
            raise ValueError("Typesetting edit no longer matches its source")
        source = source.replace(old, new)
    return source


def github_formula(formula):
    def replace_operator(match):
        limits = r"\displaylimits" if match[1] else r"\nolimits"
        separator = " " if match.string[match.end():match.end() + 1].isalpha() else ""
        return rf"\mathop{{\mathrm{{{match[2]}}}}}{limits}{separator}"

    return OPERATOR.sub(replace_operator, formula)


def render(source, *, fix_native=False):
    def own_paragraph(match, math):
        before = source[max(0, match.start() - 2):match.start()]
        after = source[match.end():match.end() + 2]
        leading = "\n" * (2 - (len(before) - len(before.rstrip("\n")))) if before else ""
        trailing = "\n" * (2 - (len(after) - len(after.lstrip("\n")))) if after else ""
        return leading + math + trailing

    def substitute(match):
        if match["dollars"]:
            math = github_formula(match[0])
            own_lines = (not match.start() or source[match.start() - 1] == "\n") and (
                match.end() == len(source) or source[match.end()] == "\n")
            if fix_native and own_lines and math.startswith("$$\n") and math.endswith("\n$$"):
                return own_paragraph(match, math)
            return math
        if match[0].startswith("$`") or MATH_FENCE.match(match[0]):
            return github_formula(match[0])
        if match["inline"] is not None:
            return "$`" + github_formula(match["inline"].strip()) + "`$"
        if match["dollar_inline"] is not None:
            formula = github_formula(match["dollar_inline"])
            before = source[max(0, match.start() - 2):match.start()]
            after = source[match.end():match.end() + 2]
            # GitHub can leave single-dollar math abutting a word as text.
            joins_word = re.search(r"\w-?$", before) or re.match(r"-?\w", after)
            markdown_risk = any(character in formula for character in "_*[]~")
            if fix_native:
                markdown_risk = joins_word or MATH_MARKDOWN.search(formula)
            if formula != match["dollar_inline"] or markdown_risk:
                return "$`" + formula + "`$"
        if match["display"] is not None:
            # Restore the missing escape in the published \!left(...\right) typo.
            formula = github_formula(match["display"].strip()).replace(r"\!left(", r"\!\left(")
            return own_paragraph(match, f"```math\n{formula}\n```")
        return match[0]

    formatted = DELIMITERS.sub(substitute, source)
    if formatted == source:
        return source
    # A single trailing space has no Markdown hard-break meaning.
    return re.sub(r"(?m)(?<![ \t]) $", "", formatted)


def archive_links(text, version, filename, copied_names):
    source_url = f"{REPOSITORY}/blob/{version}/{filename}"

    def resolve(match):
        href = match[0]
        if href.startswith("#") or href.split("#", 1)[0].removeprefix("./") in copied_names:
            return href
        return urljoin(source_url, href)

    return LINK.sub(resolve, text)


def write(filename, text):
    path = ROOT / filename
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def check(filename, text):
    path = ROOT / filename
    if not path.is_file() or path.read_text(encoding="utf-8") != text:
        raise ValueError(f"Formatting differs from the pinned source: {filename}")


def archived_readers(records):
    """Verify publisher-supplied readable proofs against their immutable source."""
    seen = set()
    for row in records:
        if row.get("readable") is not True:
            continue
        version, source = row["version"], row["source"]
        match = re.fullmatch(r"results/([a-z0-9]+(?:-[a-z0-9]+)*)/PROOF\.md", source)
        if not re.fullmatch(r"v\d+\.\d+\.\d+", version) or not match:
            raise ValueError("Invalid readable proof source")
        reader = f"proof-editions/{version}/{match[1]}/PROOF.md"
        if (row["reader"] != reader or reader in seen or row.get("typeset") is not True
                or digest(tagged_file(version, source)) != row["sha256"]
                or digest((ROOT / reader).read_bytes()) != row["reader_sha256"]):
            raise ValueError(f"Readable proof checksums differ from the manifest: {reader}")
        seen.add(reader)
        yield row


def process(update):
    save = write if update else check
    releases = json.loads((ROOT / "portfolio.json").read_text(encoding="utf-8"))
    published = json.loads((ROOT / ARCHIVE / "formatting.json").read_text(encoding="utf-8"))
    readers = list(archived_readers(published))
    reader_sources = {(entry["version"], entry["source"]) for entry in published if not entry.get("readable")}
    editions = []
    for release in releases:
        if release.get("commitment"):
            continue
        version, result = release["version"], release["result"]
        directory = f"results/{result}"
        paths = git("ls-tree", "-r", "--name-only", version, "--", directory).decode().splitlines()
        verification = f"{directory}/WrittenVerification.json"
        if verification in paths:
            reviewed = json.loads(tagged_file(version, verification)).get("reviewed_sha256", {})
            for name, expected in reviewed.items():
                if digest(tagged_file(version, f"{directory}/{name}")) != expected:
                    raise ValueError(f"Review digest mismatch: {version}/{directory}/{name}")

        documents = []
        for filename in paths:
            if not filename.endswith(".md"):
                continue
            original = tagged_file(version, filename)
            if (version, filename) not in reader_sources and digest(original) not in TYPESETTING:
                continue
            source = original.decode("utf-8")
            formatted = render(typeset(source), fix_native=digest(original) not in TYPESETTING)
            if formatted != source:
                documents.append((filename, original, formatted))
        if documents:
            editions.append((version, result, documents))

    # The Markdown checker validates current results directly. The reader archive
    # only tracks editions with an existing reader copy or a recorded typesetting edit.
    if update:
        for filename in git("ls-files", "--", "results").decode().splitlines():
            if not filename.endswith(".md"):
                continue
            source = (ROOT / filename).read_text(encoding="utf-8")
            corrected = typeset(source)
            if corrected != source:
                save(filename, render(corrected))

    records = []
    index = [
        "# Proofs with rendered mathematics",
        "",
        "These reader editions format the mathematics in the original release documents.",
        "The linked release source contains the exact bytes used for verification.",
        "Run `python3 scripts/proof_editions.py --check` after fetching the release tags",
        "to compare the reader editions to their pinned sources and check the recorded review hashes.",
        "",
        "| Edition | Result | Reader editions | Original release |",
        "| --- | --- | --- | --- |",
    ]
    for version, result, documents in reversed(editions):
        copy_names = {PurePosixPath(filename).name for filename, _, _ in documents}
        links = []
        for filename, original, formatted in documents:
            name = PurePosixPath(filename).name
            href = f"{version}/{result}/{name}"
            reader_path = (ARCHIVE / href).as_posix()
            reader_text = archive_links(formatted, version, filename, copy_names)
            save(reader_path, reader_text)
            links.append(f"[{name}]({href})")
            record = {
                "version": version,
                "source": filename,
                "sha256": digest(original),
                "reader": reader_path,
            }
            if record["sha256"] in TYPESETTING:
                record["typeset"] = True
                record["reader_sha256"] = digest(reader_text.encode("utf-8"))
            records.append(record)
        original = f"{REPOSITORY}/tree/{version}/results/{result}"
        index.append(f"| {version} | {result} | {' · '.join(links)} | [Tagged sources]({original}) |")

    save(ARCHIVE / "README.md", "\n".join(index) + "\n")
    save(ARCHIVE / "formatting.json", json.dumps(records + readers, indent=2) + "\n")
    print(f"Checked {len(releases)} releases and {len(records)} rendered documents across {len(editions)} editions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify existing reader editions without writing files")
    process(update=not parser.parse_args().check)
