#!/usr/bin/env python3
"""Convert the authors' Mathematica 7_4 operator into integer monomials."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import re

from classical import add
from modular import bivariate_product

URL = "https://people.mpim-bonn.mpg.de/stavros/publications/double.twist.data/CJ22_rec.m"


def linear_exponent(node):
    if isinstance(node, ast.Name) and node.id == "n":
        return {1: 1}
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return {0: node.value}
    if isinstance(node, ast.BinOp):
        a, b = map(linear_exponent, (node.left, node.right))
        if isinstance(node.op, (ast.Add, ast.Sub)):
            return add(a, b, -1 if isinstance(node.op, ast.Sub) else 1)
        if isinstance(node.op, ast.Mult) and not a.keys() & b.keys() & {1}:
            if 1 in a:
                a, b = b, a
            return {i: a.get(0, 0)*c for i, c in b.items()}
    raise ValueError(f"unsupported exponent {ast.dump(node)}")


def polynomial(node):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return {(0, 0): node.value} if node.value else {}
    if isinstance(node, ast.Name) and node.id == "q":
        return {(1, 0): 1}
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return add({}, polynomial(node.operand), -1)
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow) and isinstance(node.left, ast.Name) and node.left.id == "q":
            exponents = linear_exponent(node.right)
            return {(exponents.get(0, 0), exponents.get(1, 0)): 1}
        a, b = map(polynomial, (node.left, node.right))
        if isinstance(node.op, (ast.Add, ast.Sub)):
            return add(a, b, -1 if isinstance(node.op, ast.Sub) else 1)
        if isinstance(node.op, ast.Mult):
            return bivariate_product(a, b)
    raise ValueError(f"unsupported operator term {ast.dump(node)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raw = args.source.read_bytes()
    source = "".join(raw.decode("ascii").split()).replace("^", "**").replace("--", "+")
    blocks = re.split(r"\*f\[(?:(\d+)\+)?n\]", source)
    assert len(blocks) == 13 and not blocks[-1]
    result = []
    for index, (expression, shift) in enumerate(zip(blocks[::2], blocks[1::2])):
        assert int(shift or 0) == index
        if expression.startswith("+"):
            expression = expression[1:]
        node = ast.parse(expression, mode="eval").body
        if index == 0:
            assert isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add)
            inhomogeneous = [[i,j,c] for (i,j),c in sorted(polynomial(node.left).items())]
            node = node.right
        block = polynomial(node)
        result.append([[i, j, c] for (i, j), c in sorted(block.items())])
    assert max(i for block in result for i, _, _ in block) == 65
    assert max(j for block in result for _, j, _ in block) == 24
    args.output.write_text(json.dumps({"url": URL, "source_sha256": hashlib.sha256(raw).hexdigest(),
                                      "coefficients_by_shift": result,
                                      "standalone_term": inhomogeneous}, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
