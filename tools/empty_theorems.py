#!/usr/bin/env python3
"""List theorems of the core library that ask for a number that does not exist, so they are true and say nothing.

    python3 tools/empty_theorems.py          # report only, exit 0
    python3 tools/empty_theorems.py --strict # exit 1 if any is found

A theorem over the fractions that starts "for t with t² = 1 − t" is empty: no fraction has that property. Seven like that
stood in the library until Dec 22, 2026 (docs/LINTERS.md). This reads every theorem under lean-library/FusedAlgebra,
takes each hypothesis that is a polynomial equation in one fraction or integer variable with whole-number coefficients,
and works out exactly (the rational root theorem) whether any fraction or integer solves it. A theorem whose conclusion
is False is left out, since there an impossible hypothesis is the point.

The test is exact, so what it lists is really empty. It is not complete: it does not read equations in two or more
variables (Fermat's, or a sum of two squares), functions, or hypotheses that only clash with each other. The fix is to
state the theorem over any field or commutative ring and put a witness theorem beside it (page 9.2.5's WrapAroundField).
"""
import ast
import os
import re
import sys
from math import gcd

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LIB = os.path.join(ROOT, "lean-library", "FusedAlgebra")
NUMBERS = {"Moves.Fraction": "fraction", "Fraction": "fraction", "Rat": "fraction", "ℚ": "fraction", "Int": "integer", "ℤ": "integer"}
OPEN, CLOSE = "([{⟨", ")]}⟩"


def strip_comments(s):
    """Comments blanked, line breaks kept."""
    out, i, depth = [], 0, 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            out.append("\n" if s[i] == "\n" else "")
            i += 1
        elif two == "--":
            while i < len(s) and s[i] != "\n":
                i += 1
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def split_statement(text):
    """The binder groups before the statement's colon, and the conclusion up to := or a case bar."""
    groups, depth, start = [], 0, 0
    for i, ch in enumerate(text):
        if ch in OPEN:
            if depth == 0:
                start = i + 1
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth == 0:
                groups.append(text[start:i])
        elif ch == ":" and depth == 0:
            return groups, re.split(r":=|\n\s*\|", text[i + 1:], maxsplit=1)[0].strip()
    return groups, ""


def poly(node, var):
    """A polynomial as a list of whole-number coefficients, lowest power first; ValueError for anything else."""
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return [node.value]
    if isinstance(node, ast.Name) and node.id == var:
        return [0, 1]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return [-c for c in poly(node.operand, var)]
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and 0 <= node.right.value <= 12):
                raise ValueError
            base, out = poly(node.left, var), [1]
            for _ in range(node.right.value):
                out = times(out, base)
            return out
        a, b = poly(node.left, var), poly(node.right, var)
        if isinstance(node.op, ast.Mult):
            return times(a, b)
        if isinstance(node.op, (ast.Add, ast.Sub)):
            sign = 1 if isinstance(node.op, ast.Add) else -1
            n = max(len(a), len(b))
            return [(a[i] if i < len(a) else 0) + sign * (b[i] if i < len(b) else 0) for i in range(n)]
    raise ValueError


def times(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def divisors(n):
    n = abs(n)
    return [d for d in range(1, n + 1) if n % d == 0]


def has_root(p, kind):
    while p and p[-1] == 0:
        p = p[:-1]
    if not p:
        return True
    if p[0] == 0:
        return True
    if len(p) == 1 or max(abs(p[0]), abs(p[-1])) > 10 ** 6:
        return len(p) > 1                            # a false constant equation has no root; a huge one is left alone
    for q in ([1] if kind == "integer" else divisors(p[-1])):
        for r in divisors(p[0]):
            if gcd(q, r) == 1:
                for s in (r, -r):
                    if sum(c * s ** i * q ** (len(p) - 1 - i) for i, c in enumerate(p)) == 0:
                        return True
    return False


def equation(hyp, kinds):
    """(variable, polynomial) for a one-variable polynomial equation, else None."""
    if hyp.count("=") != 1 or re.search(r"[≤≥<>≠∣∧∨¬∀∃→↔|]", hyp):
        return None
    names = set(re.findall(r"[^\W\d][\w'.₀-₉]*", hyp))
    if len(names) != 1 or not names <= set(kinds):
        return None
    var = names.pop()
    try:
        left, right = (poly(ast.parse(re.sub(r"\s+", " ", side.replace(var, "x").replace("^", "**")).strip(), mode="eval").body, "x")
                       for side in hyp.split("="))
    except (SyntaxError, ValueError):
        return None
    n = max(len(left), len(right))
    return var, [(left[i] if i < len(left) else 0) - (right[i] if i < len(right) else 0) for i in range(n)]


def scan():
    found, read, theorems = [], 0, 0
    for folder, _, files in sorted(os.walk(LIB)):
        for name in sorted(files):
            if not name.endswith(".lean"):
                continue
            path = os.path.join(folder, name)
            src = strip_comments(open(path, encoding="utf-8").read())
            for m in re.finditer(r"^(?:private |protected )?(?:theorem|lemma) (\S+)", src, re.M):
                theorems += 1
                end = re.search(r"\n(?:\S)", src[m.end():])
                groups, conclusion = split_statement(src[m.end():m.end() + (end.start() if end else len(src))])
                kinds, hyps = {}, []
                for g in groups:
                    if ":" not in g:
                        continue
                    names, typ = (t.strip() for t in g.split(":", 1))
                    if typ in NUMBERS:
                        kinds.update({v: NUMBERS[typ] for v in names.split()})
                    else:
                        hyps.append(typ)
                for hyp in hyps:
                    eq = equation(hyp, kinds)
                    if eq is None:
                        continue
                    read += 1
                    if not has_root(eq[1], kinds[eq[0]]) and conclusion != "False":
                        found.append((os.path.relpath(path, ROOT), src[:m.start()].count("\n") + 1, m[1],
                                      " ".join(hyp.split()), kinds[eq[0]]))
    return found, read, theorems


def self_test():
    k = {"t": "fraction"}
    for hyp, want in (("t * t = 1 - t", False), ("t ^ 3 + t ^ 2 + t = 1", False), ("t * t = -1", False),
                      ("t * t + 2 * t - 1 = 0", False), ("4 * t * t = 9", True), ("t ^ 2 = t", True), ("6 * t = 4", True)):
        assert has_root(equation(hyp, k)[1], "fraction") == want, hyp
    assert not has_root(equation("4 * t * t = 9", k)[1], "integer")


if __name__ == "__main__":
    self_test()
    found, read, theorems = scan()
    for path, line, name, hyp, kind in found:
        print(f"warning: {path}:{line}: {name} asks for a{'n' if kind == 'integer' else ''} {kind} with {hyp}, and there is none")
    print(f"Empty theorems: {len(found)} found ({read} one-variable equations read in {theorems} theorems).")
    sys.exit(1 if found and "--strict" in sys.argv else 0)
