#!/usr/bin/env python3
"""Load the Root Composition data (root-composition.json) in Python.

    python3 load_root_composition.py [path/to/root-composition.json]

Needs nothing beyond Python 3. With pandas installed, `frames(data)` gives one DataFrame per table.
Every column is explained in the terms table (data["terms"]).
"""
import collections
import json
import os
import sys


def load(path=None):
    path = path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "root-composition.json")
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def index(data):
    """Lookups by key: claims by id, proofs by claim, moves by name."""
    claims = {c["id"]: c for c in data["claims"]}
    proofs_of = collections.defaultdict(list)
    for p in data["proofs"]:
        proofs_of[p["claim"]].append(p)
    moves = {m["name"]: m for m in data["moves"]}
    return claims, proofs_of, moves


def frames(data):
    """One pandas DataFrame per table (needs pandas)."""
    import pandas as pd
    return {name: pd.DataFrame(rows) for name, rows in data.items() if isinstance(rows, list)}


def main():
    data = load(sys.argv[1] if len(sys.argv) > 1 else None)
    claims, proofs_of, moves = index(data)
    print(f"Root Composition {data['repo_version']}, schema {data['schema_version']}")
    for name in ("claims", "proofs", "lean_theorems", "moves", "fields", "axioms", "pages", "terms"):
        print(f"  {name}: {len(data[name])}")
    print("Proofs by route:", dict(collections.Counter(p["novelty"] for p in data["proofs"])))
    print("Proofs by scope:", dict(collections.Counter(p["scope"] for p in data["proofs"])))
    print("Claims by importance:", dict(sorted(collections.Counter(c["importance"] for c in data["claims"]).items())))
    # Example: the core claims each supporting result helps prove, and how many places prove it.
    backed = [c for c in data["claims"] if c["role"] == "supporting" and c["backs"]]
    print(f"{len(backed)} known results back a core claim, for example:")
    for c in backed[:3]:
        print(f"  {c['id']} {c['text']}: backs {', '.join(c['backs'])}, proved in {len(proofs_of[c['id']])} place(s)")
    used = sorted((m for m in data["moves"] if m.get("uses") is not None), key=lambda m: -m["uses"])[:3]
    if used:
        print("Most used moves:", "; ".join(f"{m['name']} ({m['uses']})" for m in used))


if __name__ == "__main__":
    main()
