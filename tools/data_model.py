#!/usr/bin/env python3
"""Root Composition data model: build the whole repo as one JSON bundle and check it against its schema.

The unit is the claim (Brennan, Dec 15, 2026: "The entity for that CSV is a claim. That's the unit"). The repo's own
files stay the single source of truth; this script only reads them:

    docs/claims.csv            core claims (C ids)
    docs/supporting-claims.tsv supporting claims (K ids): known results the repo proves somewhere
    docs/proof-index.tsv       proofs (P ids), one per place a claim is proved, each naming its claim
    lean-library/theorems.tsv  Lean theorems
    the move register          moves (lean-library/FusedAlgebra/Foundations/Lean_9_2_5__MoveExamples.lean),
                               labelled in docs/move-labels.tsv
    docs/fields.tsv            fields of the expression language's structures
    docs/AXIOMS.md             axioms (the only list of them) and the core results (section 2)
    docs/TREE.tsv              pages
    docs/terms.tsv             the data dictionary

The schema is docs/data-model/root-composition.schema.json, with its own version (0.1.0); docs/data-model/README.md
says how it fits together.

    python3 tools/data_model.py --check      # quick: build in memory, validate, check every link; writes nothing
    python3 tools/data_model.py --kit DIR    # the download kit: JSON, a CSV per table, use counts, loaders, zip

CI runs --check on every push. The kit is built only for a release or when started by hand (Brennan, Dec 15, 2026:
"not every merge needs a build").
"""
import csv
import collections
import datetime
import io
import json
import os
import re
import shutil
import subprocess
import sys
import zipfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DOCS = os.path.join(ROOT, "docs")
MODEL = os.path.join(DOCS, "data-model")
SCHEMA = os.path.join(MODEL, "root-composition.schema.json")
REGISTER = os.path.join(ROOT, "lean-library", "FusedAlgebra", "Foundations", "Lean_9_2_5__MoveExamples.lean")
TABLES = ["claims", "proofs", "lean_theorems", "moves", "fields", "axioms", "pages", "terms"]


def p(*parts):
    return os.path.join(ROOT, *parts)


def read_tsv(path):
    with open(path, encoding="utf-8") as f:
        lines = f.read().splitlines()
    cols = lines[0].split("\t")
    out = []
    for n, line in enumerate(lines[1:], start=2):
        if not line.strip():
            continue
        parts = line.split("\t")
        parts += [""] * (len(cols) - len(parts))
        r = dict(zip(cols, parts))
        r["_line"] = n
        out.append(r)
    return out


def words(s, sep=None):
    return [x.strip() for x in (s.split(sep) if sep else s.split()) if x.strip()]


def schema_version():
    with open(SCHEMA, encoding="utf-8") as f:
        return json.load(f)["x-schema-version"]


def repo_version():
    with open(p("VERSION"), encoding="utf-8") as f:
        return f.read().strip()


def commit():
    try:
        return subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
    except Exception:
        return ""


def core_results():
    """Claim id -> the section of AXIOMS.md section 2 whose heading names it."""
    out = {}
    with open(p("docs", "AXIOMS.md"), encoding="utf-8") as f:
        for line in f:
            m = re.match(r"^### (2\.\d+) ", line)
            if m:
                for cid in re.findall(r"\bC\d{2,3}\b", line):
                    out.setdefault(cid, m.group(1))
    return out


def axioms():
    """The axioms in force: the '- **Axiom N, name:**' lines of section 1 of AXIOMS.md (history and retired ones,
    whose names carry no colon, are left out)."""
    out, section, cur = [], "", None
    with open(p("docs", "AXIOMS.md"), encoding="utf-8") as f:
        lines = f.read().splitlines()
    for line in lines:
        if line.startswith("## "):
            section = line
        if not section.startswith("## 1."):
            cur = None
            continue
        m = re.match(r"^- \*\*Axiom (\d+[a-z]?), ([^:*]+):\*\*\s*(.*)$", line)
        if m:
            cur = dict(id=m.group(1), name=m.group(2).strip(), statement=m.group(3).strip(), flagged=False)
            out.append(cur)
        elif cur is not None and line.startswith("  ") and line.strip():
            cur["statement"] += " " + line.strip()
        else:
            cur = None
    for a in out:
        s = a["statement"]
        a["flagged"] = "*Flagged" in s
        a["statement"] = re.split(r"\s\*[A-Z][^*]*\*", s)[0].strip()  # drop the italic notes (*Flagged:*, *New in words:*)
    return out


def move_register():
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    import move_counts
    return move_counts


def build(counts=False):
    """The bundle as a dict, plus a list of problems found while reading."""
    errors = []
    cr = core_results()
    claims = []
    with open(p("docs", "claims.csv"), encoding="utf-8-sig") as f:
        for r in csv.DictReader(f):
            c = dict(id=r["id"], role="core", text=r["claim"], novelty=r["novelty"],
                     importance=int(r["importance"]) if r["importance"].isdigit() else -1,
                     importance_why=r["importance-why"], evidence=r["evidence"], kind=r["kind"], rung=r["rung"],
                     write_up=r["write-up"], headline=r["headline"] == "yes", branch=r["branch"], page=r["page"],
                     lean=words(r["lean"]), checks=words(r["checks"]), depends=words(r["depends"]),
                     sources=r["sources"], famous=r["famous"], forced_fit=r["forced-fit"])
            if r["id"] in cr:
                c["core_result"] = cr[r["id"]]
            claims.append(c)
    for r in read_tsv(p("docs", "supporting-claims.tsv")):
        claims.append(dict(id=r["id"], role="supporting", text=r["name"], novelty="known",
                           importance=int(r["importance"]) if r["importance"].isdigit() else -1,
                           importance_why=r["importance-why"], backs=words(r["backs"])))
    proofs = []
    for r in read_tsv(p("docs", "proof-index.tsv")):
        pr = dict(id=r["id"], claim=r["claim"], name=r["name"], statement=r["statement"], form=r["form"],
                  rigor="proven" if r["form"] in ("lean", "both") else "paper", novelty=r["proof novelty"],
                  scope=r["scope"], files=words(r["file"], ";"), lean=words(r["lean"], ","), moves=r["moves"],
                  moves_version=r["moves version"], port=r["copy"] == "port", duplicate_group=r["duplicate"],
                  keep=r["keep"])
        pr["_line"] = r["_line"]
        proofs.append(pr)
    theorems = []
    with open(p("lean-library", "theorems.tsv"), encoding="utf-8") as f:
        for line in f.read().splitlines():
            if line.strip():
                parts = line.split("\t") + ["", ""]
                theorems.append(dict(module=parts[0], name=parts[1], axioms=words(parts[2], ",")))
    mc = move_register()
    reg = mc.register()
    labels = {r["move"]: r for r in read_tsv(p("docs", "move-labels.tsv"))}
    moves = []
    for m in reg:
        lab = labels.get(m["name"])
        if lab is None:
            errors.append(f"docs/move-labels.tsv: no row for the move '{m['name']}'")
            lab = {"novelty": "", "importance": "", "importance-why": ""}
        moves.append(dict(name=m["name"], kind=m["kind"], status=m["status"],
                          lean=m["counted"] + ["def:" + d for d in m["defs"]], novelty=lab["novelty"],
                          importance=int(lab["importance"]) if lab["importance"].isdigit() else -1,
                          importance_why=lab["importance-why"]))
    for name, r in labels.items():
        if name not in {m["name"] for m in reg}:
            errors.append(f"docs/move-labels.tsv line {r['_line']}: '{name}' is not in the move register")
    fields = [dict(name=r["field"], structure=r["structure"], file=r["file"], novelty=r["novelty"],
                   importance=int(r["importance"]) if r["importance"].isdigit() else -1,
                   importance_why=r["importance-why"], meaning=r["meaning"]) for r in read_tsv(p("docs", "fields.tsv"))]
    pages = [dict(code=r["code"], status=r["status"], path=r["path"], title=r["title"],
                  also_at=words(r["also_at"], ","), forced_fit=r["fit"] == "F") for r in read_tsv(p("docs", "TREE.tsv"))]
    terms = [dict(term=r["term"], meaning=r["meaning"], where=r["where"], former_names=r["former names"],
                  look_alikes=r["look-alikes"], since=r["since"]) for r in read_tsv(p("docs", "terms.tsv"))]
    bundle = dict(schema_version=schema_version(), repo_version=repo_version(), commit=commit() if counts else "",
                  claims=claims, proofs=proofs, lean_theorems=theorems, moves=moves, fields=fields,
                  axioms=axioms(), pages=pages, terms=terms)
    if counts:
        add_counts(bundle, mc)
    return bundle, errors


def lean_texts():
    out = {}
    for base in ("lean-library", "topics", "lean-library-mathlib"):
        for d, _, fs in os.walk(p(base)):
            if "/.lake" in d or "/build" in d:
                continue
            for f in fs:
                if f.endswith(".lean"):
                    path = os.path.join(d, f)
                    with open(path, encoding="utf-8", errors="replace") as fh:
                        out[os.path.relpath(path, ROOT)] = fh.read()
    return out


def add_counts(bundle, mc):
    """Use counts, worked out only for the kit: call sites and real proofs for each move (the same count as
    tools/move_counts.py), mentions of each Lean theorem's short name, and files naming each field's structure."""
    texts = mc.sources()
    by_name = {m["name"]: m for m in mc.register()}
    for m in bundle["moves"]:
        counted = [mc.count(n, texts) for n in by_name[m["name"]]["counted"]]
        m["uses"] = sum(c for c, _ in counted)
        m["proofs_using"] = len({x for _, ps in counted for x in ps})
    lt = lean_texts()
    tokens = collections.Counter()
    for t in lt.values():
        tokens.update(x.split(".")[-1] for x in re.findall(r"[A-Za-z_][\w'.₀-₉]*", t))
    for t in bundle["lean_theorems"]:
        t["uses"] = max(tokens[t["name"].split(".")[-1]] - 1, 0)
    for fl in bundle["fields"]:
        pat = re.compile(r"(?<![\w.])" + re.escape(fl["structure"]) + r"(?![\w'])")
        fl["uses"] = sum(1 for path, t in lt.items() if path != fl["file"] and pat.search(t))
    for t in bundle["lean_theorems"] + bundle["moves"]:
        t.setdefault("uses", None)


def check(bundle, errors):
    try:
        import jsonschema
    except ImportError:
        errors.append("the jsonschema package is missing: pip install -r tools/requirements-checks.txt")
        return errors
    with open(SCHEMA, encoding="utf-8") as f:
        schema = json.load(f)
    clean = json.loads(json.dumps(bundle, default=str))
    for pr in clean["proofs"]:
        pr.pop("_line", None)
    v = jsonschema.Draft202012Validator(schema)
    for e in sorted(v.iter_errors(clean), key=lambda e: list(e.path)):
        where = "/".join(str(x) for x in e.path)
        errors.append(f"schema: {where}: {e.message[:300]}")
    ids = collections.Counter(c["id"] for c in bundle["claims"])
    errors += [f"claim id {i} is used {n} times" for i, n in ids.items() if n > 1]
    core = {c["id"] for c in bundle["claims"] if c["role"] == "core"}
    pages = {pg["code"] for pg in bundle["pages"]}
    for c in bundle["claims"]:
        for d in c.get("depends", []) + c.get("backs", []):
            if d not in core:
                errors.append(f"claim {c['id']}: {d} is not a core claim")
        if c["role"] == "core" and c["page"] not in pages:
            errors.append(f"claim {c['id']}: page {c['page']} is not in docs/TREE.tsv")
        if c["importance"] >= 2 and not c["importance_why"].startswith("Base"):
            errors.append(f"claim {c['id']}: importance {c['importance']} needs a reason opening 'Base'")
    pids = collections.Counter(pr["id"] for pr in bundle["proofs"])
    errors += [f"proof id {i} is used {n} times" for i, n in pids.items() if n > 1]
    proved = collections.Counter()
    claim_ids = set(ids)
    for pr in bundle["proofs"]:
        if pr["claim"] not in claim_ids:
            errors.append(f"docs/proof-index.tsv line {pr['_line']}: claim {pr['claim'] or '(empty)'} is not in "
                          "docs/claims.csv or docs/supporting-claims.tsv")
        proved[pr["claim"]] += 1
    for c in bundle["claims"]:
        if c["role"] == "supporting" and not proved[c["id"]]:
            errors.append(f"docs/supporting-claims.tsv: {c['id']} has no proof in docs/proof-index.tsv")
    for x in bundle["moves"] + bundle["fields"]:
        if x["importance"] >= 2 and not x["importance_why"].startswith("Base"):
            errors.append(f"{x['name']}: importance {x['importance']} needs a reason opening 'Base'")
    for fl in bundle["fields"]:
        path = p(fl["file"])
        if not os.path.exists(path):
            errors.append(f"docs/fields.tsv: {fl['name']}: missing file {fl['file']}")
            continue
        with open(path, encoding="utf-8") as f:
            t = f.read()
        s, _, field = fl["name"].partition(".")
        m = re.search(r"^structure " + re.escape(s) + r"\b(.*?)(?=^\S)", t, re.M | re.S)
        if s != fl["structure"] or not m:
            errors.append(f"docs/fields.tsv: {fl['name']}: no structure {fl['structure']} in {fl['file']}")
        elif not re.search(r"^\s+" + re.escape(field) + r"\s*:", m.group(1), re.M):
            errors.append(f"docs/fields.tsv: {fl['name']}: {s} has no field {field}")
    known = {t["term"] for t in bundle["terms"]}
    used = set()
    for d in schema["$defs"].values():
        used |= _enums(d)
    used |= _enums(schema["$defs"]["novelty"])
    for word in sorted(used - {"propext", "Classical.choice", "Quot.sound"}):
        if word not in known:
            errors.append(f"docs/terms.tsv: no row for the value '{word}'")
    return errors


def _enums(node):
    out = set()
    if isinstance(node, dict):
        for k, v in node.items():
            if k == "enum":
                out |= {x for x in v if isinstance(x, str)}
            else:
                out |= _enums(v)
    elif isinstance(node, list):
        for v in node:
            out |= _enums(v)
    return out


def table_rows(bundle, name):
    rows = []
    for r in bundle[name]:
        rows.append({k: (" ".join(v) if isinstance(v, list) else ("" if v is None else v))
                     for k, v in r.items() if not k.startswith("_")})
    return rows


def kit(out_dir):
    bundle, errors = build(counts=True)
    errors = check(bundle, errors)
    if errors:
        for e in errors:
            print("!!", e)
        sys.exit(1)
    os.makedirs(out_dir, exist_ok=True)
    for pr in bundle["proofs"]:
        pr.pop("_line", None)
    stem = "root-composition"
    paths = []
    j = os.path.join(out_dir, f"{stem}.json")
    with open(j, "w", encoding="utf-8") as f:
        json.dump(bundle, f, ensure_ascii=False, indent=1)
    paths.append(j)
    for name in TABLES:
        rows = table_rows(bundle, name)
        cols = []
        for r in rows:
            cols += [k for k in r if k not in cols]
        path = os.path.join(out_dir, f"{stem}-{name.replace('_', '-')}.csv")
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.DictWriter(f, fieldnames=cols)
            w.writeheader()
            w.writerows(rows)
        paths.append(path)
    for extra in ("root-composition.schema.json", "load_root_composition.py", "load_root_composition.R"):
        dst = os.path.join(out_dir, extra)
        shutil.copyfile(os.path.join(MODEL, extra), dst)
        paths.append(dst)
    readme = os.path.join(out_dir, "README.md")
    with open(readme, "w", encoding="utf-8") as f:
        f.write(f"# Root Composition data, version {bundle['repo_version']} (schema {bundle['schema_version']})\n\n"
                f"Built from commit {bundle['commit'] or '(unknown)'} on "
                f"{datetime.date.today().isoformat()} by tools/data_model.py --kit.\n\n"
                "- root-composition.json: everything in one file, valid against root-composition.schema.json.\n"
                "- root-composition-<table>.csv: one CSV per table (UTF-8 with a BOM, so Excel opens it).\n"
                "- load_root_composition.py: load the JSON in Python (no packages needed; pandas if you have it).\n"
                "- load_root_composition.R: load the JSON in R (needs jsonlite).\n\n"
                "What every column means: the terms table (root-composition-terms.csv), and "
                "docs/data-model/README.md in the repo.\n")
    paths.append(readme)
    z = os.path.join(out_dir, f"{stem}-data-{bundle['repo_version']}.zip")
    with zipfile.ZipFile(z, "w", zipfile.ZIP_DEFLATED) as zf:
        for path in paths:
            zf.write(path, os.path.basename(path))
    counts = {t: len(bundle[t]) for t in TABLES}
    print(f"Wrote the kit to {out_dir}: " + ", ".join(f"{n} {t}" for t, n in counts.items()))


def main():
    if "--kit" in sys.argv:
        i = sys.argv.index("--kit")
        if i + 1 >= len(sys.argv):
            sys.exit("usage: tools/data_model.py --kit DIR")
        kit(sys.argv[i + 1])
        return
    bundle, errors = build(counts=False)
    errors = check(bundle, errors)
    for e in errors:
        print("!!", e)
    if errors:
        sys.exit(1)
    roles = collections.Counter(c["role"] for c in bundle["claims"])
    print(f"Data model {bundle['schema_version']} checks: {roles['core']} core claims, {roles['supporting']} "
          f"supporting claims, {len(bundle['proofs'])} proofs, {len(bundle['moves'])} moves, "
          f"{len(bundle['fields'])} fields, {len(bundle['axioms'])} axioms, {len(bundle['pages'])} pages, "
          f"{len(bundle['terms'])} terms.")


if __name__ == "__main__":
    main()
