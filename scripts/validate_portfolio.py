#!/usr/bin/env python3
"""Validate the repository's portfolio schema using only the standard library."""

import argparse
import json
import re
import sys
from datetime import date
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.parse import quote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
TYPES = {"array": list, "integer": int, "object": dict, "string": str}
KEYWORDS = {"$schema", "title", "type", "enum", "required", "properties",
            "pattern", "minItems", "uniqueItems", "items", "minimum", "maximum",
            "const", "if", "then"}


def normalize_legacy_entries(rows):
    changed = 0
    for row in rows if isinstance(rows, list) else ():
        if not isinstance(row, dict):
            continue
        if "priority" not in row and "recognition" not in row and row.get("precedence") != "superseded_on_lefttosolve":
            continue
        if "priority" in row:
            row.setdefault("precedence", row.pop("priority"))
        if row.get("precedence") == "superseded_on_lefttosolve":
            row["precedence"] = "superseded"
        row.pop("recognition", None)
        changed += 1
    return changed


def write_manifest(path, rows):
    mode = path.stat().st_mode
    temporary_path = None
    try:
        with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent, delete=False) as temporary:
            temporary_path = Path(temporary.name)
            json.dump(rows, temporary, ensure_ascii=False, indent=2)
            temporary.write("\n")
        temporary_path.chmod(mode)
        temporary_path.replace(path)
    finally:
        if temporary_path is not None:
            temporary_path.unlink(missing_ok=True)


def schema_errors(value, schema, location):
    unsupported = set(schema) - KEYWORDS
    if unsupported:
        raise ValueError(f"Unsupported JSON Schema keywords at {location}: {unsupported}")
    expected = schema.get("type")
    if expected and type(value) is not TYPES[expected]:
        yield f"{location}: expected {expected}"
        return
    if "enum" in schema and not any(type(value) is type(item) and value == item for item in schema["enum"]):
        yield f"{location}: expected one of {schema['enum']}, got {value!r}"
    if "const" in schema:
        expected_value = schema["const"]
        if type(value) is not type(expected_value) or value != expected_value:
            yield f"{location}: expected {expected_value!r}"
    if "if" in schema and not list(schema_errors(value, schema["if"], location)):
        yield from schema_errors(value, schema.get("then", {}), location)
    if "pattern" in schema and not re.search(schema["pattern"], value):
        yield f"{location}: value does not match {schema['pattern']}"
    if "minimum" in schema and value < schema["minimum"]:
        yield f"{location}: value must be at least {schema['minimum']}"
    if "maximum" in schema and value > schema["maximum"]:
        yield f"{location}: value must be at most {schema['maximum']}"
    if isinstance(value, dict):
        for key in schema.get("required", []):
            if key not in value:
                yield f"{location}.{key}: required field is missing"
        for key, spec in schema.get("properties", {}).items():
            if key in value:
                yield from schema_errors(value[key], spec, f"{location}.{key}")
    if isinstance(value, list):
        if len(value) < schema.get("minItems", 0):
            yield f"{location}: array is too short"
        if schema.get("uniqueItems") and len({json.dumps(item, sort_keys=True) for item in value}) != len(value):
            yield f"{location}: array contains duplicate values"
        if "items" in schema:
            for index, item in enumerate(value):
                yield from schema_errors(item, schema["items"], f"{location}[{index}]")


def integrity_errors(rows):
    seen = set()
    for row in rows:
        key = (row["version"], row["result"])
        location = "/".join(key)
        if key in seen:
            yield f"{location}: duplicate release address"
        seen.add(key)
        try:
            date.fromisoformat(row["date"])
        except ValueError:
            yield f"{location}: invalid calendar date"
        tier, status, scope = (row[k] for k in ("importance_tier", "status_before", "scope"))
        if tier == "A" and (scope != "full" or status not in {"open_problem", "conjecture"}):
            yield f"{location}: tier A requires the full resolution of an open problem or conjecture"
        if status == "known_result" and tier != "D":
            yield f"{location}: known results must use tier D"


def formalization_errors(rows):
    seen = set()
    for row in rows:
        key = row["id"]
        if key in seen:
            yield f"{key}: duplicate formalization id"
        seen.add(key)
        try:
            date.fromisoformat(row["date"])
        except ValueError:
            yield f"{key}: invalid calendar date"
        lean_path = urlsplit(row["lean_file"]).path.removeprefix("/Toolbloxindex/solved-problems/blob/main/")
        section = lean_path.split("/", 1)[0]
        if section in {"formalizations", "proofs"} and not lean_path.startswith(f"{section}/{quote(key)}/"):
            yield f"{key}: archived Lean file must use the entry id"
        for field in ("source_url", "result_url"):
            if field not in row:
                continue
            try:
                link = urlsplit(row[field])
                if link.hostname and not link.username and not link.password:
                    continue
            except ValueError:
                pass
            yield f"{key}: invalid {field}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, nargs="?")
    parser.add_argument("--formalizations", action="store_true", help="validate the formalizations feed")
    args = parser.parse_args()
    default_checks = [(ROOT / "portfolio.json", "portfolio"), (ROOT / "formalizations.json", "formalizations")]
    if args.manifest or args.formalizations:
        path = args.manifest or ROOT / "formalizations.json"
        kind = "formalizations" if args.formalizations or path.name == "formalizations.json" else "portfolio"
        default_checks = [(path, kind)]
    for path, kind in default_checks:
        try:
            manifest = path.resolve()
            rows = json.loads(manifest.read_text(encoding="utf-8"))
            schema = json.loads((ROOT / "docs" / f"{kind}.schema.json").read_text(encoding="utf-8"))
            changed = normalize_legacy_entries(rows) if kind == "portfolio" else 0
            errors = list(schema_errors(rows, schema, kind))
            if not errors:
                integrity = formalization_errors if kind == "formalizations" else integrity_errors
                errors = list(integrity(rows))
            if not errors and changed:
                write_manifest(manifest, rows)
                print(f"Warning: normalized legacy categorization in {changed} entries in {path}", file=sys.stderr)
        except (OSError, ValueError) as error:
            parser.exit(1, f"{error}\n")
        if errors:
            parser.exit(1, "\n".join(errors) + "\n")
        print(f"Validated {len(rows)} {kind} entries")


if __name__ == "__main__":
    main()
