#!/usr/bin/env python3
"""Validate the repository's portfolio schema using only the standard library."""

import argparse
import json
import re
from datetime import date
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
TYPES = {"array": list, "integer": int, "object": dict, "string": str}
KEYWORDS = {"$schema", "title", "type", "enum", "required", "properties",
            "pattern", "minItems", "uniqueItems", "items", "minimum", "maximum"}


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
        if ("doi" in row["recognition"]) != bool(row.get("doi")):
            yield f"{location}: DOI recognition and DOI field must agree"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, nargs="?", default=ROOT / "portfolio.json")
    args = parser.parse_args()
    try:
        rows = json.loads(args.manifest.read_text(encoding="utf-8"))
        schema = json.loads((ROOT / "docs/portfolio.schema.json").read_text(encoding="utf-8"))
        errors = list(schema_errors(rows, schema, "portfolio"))
        if not errors:
            errors = list(integrity_errors(rows))
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    if errors:
        parser.exit(1, "\n".join(errors) + "\n")
    print(f"Validated {len(rows)} portfolio entries")


if __name__ == "__main__":
    main()
