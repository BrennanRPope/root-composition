#!/usr/bin/env python3
"""The core claims table: check it, and write docs/CLAIMS.md and docs/headlines.csv from docs/claims.csv.

docs/claims.csv is the source, one row per core claim (since Nov 30, 2026), so that a reader can review the theory claim by claim.
It is a CSV so it opens straight in Excel; it is UTF-8 with a byte-order mark so Excel reads the symbols. docs/headlines.csv, the short list
of headline theorems, is generated from it, never edited by hand.
Each row names the Lean theorems and the check scripts behind the claim, the tree page it lives on, and
the claims it uses. This script fails if any of those links is broken:

- a Lean name that is not in lean-library/theorems.tsv (the list CI regenerates from the build, so a
  name there is proved with no sorry and only the three standard axioms), or, for a Mathlib file written
  as `path/File.lean:name`, a file that does not declare that theorem or lemma;
- a check script that does not exist;
- a tree code that is not in docs/TREE.tsv;
- a dependency on a claim that is not defined above it (so the table reads as a tree from the axioms);
- an unknown label, a "proven" claim with no Lean theorem, a "checked" claim with no check script, or a
  "known" or "reframing" claim with no source;
- a position (kind "position") without its "proved" and "promote" notes, or a claim that uses a position.

The rows sit on a confidence ladder (Nov 30, 2026), strongest first:
theorem (proved in Lean), checked result (checked by a script), position (a reading we stand behind
but haven't proved through the operation, which says less than a claim) and open (a conjecture or unsettled question). The rung is worked out from the
row: kind "position" makes a position, otherwise evidence proven, checked or hypothesis makes a
theorem, a checked result or an open row. Each position says what is proved, what is only a reading,
and what Lean link would move it up. No row may use a position, and only open rows may use open rows.

Apart from the rung, the write-up column says whether the human page is finished (ready) or still rough
(draft); a Lean proof can be done while its page is rough. A page marked W on the tree must be draft.

Each row also names its branch of the tree (the main branch 0 to 9, listed in docs/TREE.md with a folder
under topics/), which must be its page's branch or one the page is also at, and may be marked as a
headline (theorems only). CLAIMS.md opens with the headlines, then lists every row grouped by branch,
strongest first, then ready write-ups before drafts.

Each row also carries an importance score, 0 to 3, beside its rung (Dec 1, 2026), since how sure a claim is
and how much it matters are different questions. The written rule is
docs/IMPORTANCE.md: a base score from the README's guiding principle (0 foundation, 1 restates, 2 unifies or
marks a sharp edge, 3 explains something the operation wasn't built for), plus one step up, capped at 3, for a real
lead on a famous problem, named in the "famous" column. Every score has a one-line reason, and a hinges note
when open work would move it. CLAIMS.md opens with the core list: every row at 3, grouped by famous problem,
with its rung beside it.

    python3 tools/claims.py           # check, and rewrite docs/CLAIMS.md and docs/headlines.csv
    python3 tools/claims.py --check   # check, and fail if either is out of date (CI)
"""
import csv
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "docs", "claims.csv")
HEADLINES = os.path.join(ROOT, "docs", "headlines.csv")
HEADLINE_COLS = ["id", "branch", "branch name", "importance", "claim", "lean", "page"]
OUT = os.path.join(ROOT, "docs", "CLAIMS.md")

EVIDENCE = {
    "proven": "proved in Lean, with no sorry and only the three standard axioms",
    "checked": "checked by a runnable script (numeric or exact), not proved",
    "hypothesis": "an idea under test; the checks cover only pieces of it",
}
NOVELTY = {
    "known": "known mathematics or physics, with sources",
    "reframing": "known result, read through the operation here; the reading is ours",
    "new": "not found in print after searching (never a claim of priority)",
    "unsure": "not settled; needs an expert's look",
}
TIERS = {
    "theorem": ("Theorems", "proved in Lean, with no sorry and only the three standard axioms", "evidence proven"),
    "checked result": ("Checked results", "checked by a runnable script (numeric or exact), not proved", "evidence checked"),
    "position": ("Positions", "a reading we stand behind but haven't proved through the operation", "kind position"),
    "open": ("Open", "a conjecture or unsettled question; its checks cover only pieces of it", "evidence hypothesis"),
}


def tier(r):
    if r["kind"] == "position":
        return "position"
    return {"proven": "theorem", "checked": "checked result", "hypothesis": "open"}[r["evidence"]]


IMPORTANCE = {
    "0": ("foundation", "the operation's own algebra; everything rests on it, it explains nothing beyond itself"),
    "1": ("restates", "one known fact in the operation's notation, or a limit of one tool or one example"),
    "2": ("unifies", "joins facts known apart into one move, or marks a sharp edge of the operation's reach"),
    "3": ("core", "explains something the operation wasn't built for, or a real lead on a famous problem"),
}
# Famous problems a row may name for the lift (docs/IMPORTANCE.md); add one when a row first gives a real lead.
FAMOUS = ["time's arrow", "why 3+1", "gravity and quantum gravity", "union-closed sets", "Navier–Stokes"]


WRITEUP = {
    "ready": "the human page is finished enough to read as the account of the work",
    "draft": "the page is still rough; the rung is unaffected (a Lean proof can be done before its page is)",
}

KIND = {
    "result": "result",
    "bound": "bound: marks where the operation stops or what it can't do",
    "position": "position: a reading or stance we hold that is not proved through the operation; listed apart from the claims",
}


def load_rows():
    with open(SRC, newline="", encoding="utf-8-sig") as f:
        return list(csv.DictReader(f))


def load_theorems():
    names = set()
    with open(os.path.join(ROOT, "lean-library", "theorems.tsv"), encoding="utf-8") as f:
        for line in f:
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 2:
                names.add(parts[1])
    return names


def load_tree():
    tree = {}
    with open(os.path.join(ROOT, "docs", "TREE.tsv"), newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            tree[r["code"]] = r
    return tree


def load_branches():
    """Main branches from the table in docs/TREE.md, kept only if their folder exists."""
    branches = {}
    pat = re.compile(r"^\| \*\*(\d)\*\* \| \*\*(.+?)\*\* \| \[topics/(\d__[^/]+)/\]")
    with open(os.path.join(ROOT, "docs", "TREE.md"), encoding="utf-8") as f:
        for line in f:
            m = pat.match(line)
            if m and os.path.isdir(os.path.join(ROOT, "topics", m.group(3))) and m.group(3).startswith(m.group(1) + "__"):
                branches[m.group(1)] = m.group(2)
    return branches


def load_framework():
    paths = set()
    with open(os.path.join(ROOT, "tools", "checks_framework.txt"), encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                paths.add(line.split()[0])
    return paths


def lean_ok(entry, theorems):
    if ":" in entry:
        path, name = entry.rsplit(":", 1)
        full = os.path.join(ROOT, path)
        if not os.path.isfile(full):
            return False
        text = open(full, encoding="utf-8").read()
        return re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:protected |private )?(?:theorem|lemma)\s+"
                         + re.escape(name) + r"\b", text, re.M) is not None
    return entry in theorems


def validate(rows, theorems, tree, branches):
    errors = []
    seen = set()
    positions = set()
    opens = set()
    for r in rows:
        cid = r["id"]
        if not re.fullmatch(r"C\d{2,}", cid):
            errors.append(f"{cid}: id must look like C01")
        if cid in seen:
            errors.append(f"{cid}: duplicate id")
        if r["evidence"] not in EVIDENCE:
            errors.append(f"{cid}: evidence must be one of {sorted(EVIDENCE)}")
        if r["novelty"] not in NOVELTY:
            errors.append(f"{cid}: novelty must be one of {sorted(NOVELTY)}")
        if r["kind"] not in KIND:
            errors.append(f"{cid}: kind must be one of {sorted(KIND)}")
        lean = r["lean"].split()
        checks = r["checks"].split()
        if r["evidence"] == "proven" and not lean:
            errors.append(f"{cid}: proven but names no Lean theorem")
        if r["evidence"] == "checked" and not checks:
            errors.append(f"{cid}: checked but names no check script")
        if r["novelty"] in ("known", "reframing") and not r["sources"].strip():
            errors.append(f"{cid}: {r['novelty']} but gives no source")
        for e in lean:
            if not lean_ok(e, theorems):
                errors.append(f"{cid}: Lean theorem not found: {e}")
        for c in checks:
            if not os.path.isfile(os.path.join(ROOT, c)):
                errors.append(f"{cid}: check script not found: {c}")
        if r["page"] not in tree:
            errors.append(f"{cid}: tree code not in docs/TREE.tsv: {r['page']}")
        for d in r["depends"].split():
            if d not in seen:
                errors.append(f"{cid}: depends on {d}, which is not defined above it")
        b = r.get("branch", "")
        if b not in branches:
            errors.append(f"{cid}: branch {b!r} is not a main branch of docs/TREE.md with a folder under topics/")
        elif r["page"] in tree:
            on_page = {r["page"].split(".")[0]} | {a.strip().split(".")[0] for a in tree[r["page"]]["also_at"].split(",") if a.strip()}
            if b not in on_page:
                errors.append(f"{cid}: branch {b} is not the branch of its page {r['page']} or one it is also at")
        if r.get("headline", "") not in ("", "yes"):
            errors.append(f"{cid}: headline must be yes or empty")
        elif r.get("headline") == "yes" and (r["kind"] == "position" or r["evidence"] != "proven"):
            errors.append(f"{cid}: only a theorem can be a headline")
        if r.get("rung") not in TIERS:
            errors.append(f"{cid}: rung must be one of {list(TIERS)}")
        elif r["evidence"] in EVIDENCE and r["rung"] != tier(r):
            errors.append(f"{cid}: rung says {r['rung']!r} but its labels make it {tier(r)!r}")
        if r["kind"] == "position":
            if not r.get("proved", "").strip() or not r.get("promote", "").strip():
                errors.append(f"{cid}: a position needs its proved and promote notes")
            positions.add(cid)
        if r["kind"] != "position" and r["evidence"] == "hypothesis":
            opens.add(cid)
        if r.get("write-up") not in WRITEUP:
            errors.append(f"{cid}: write-up must be one of {sorted(WRITEUP)}")
        elif r["page"] in tree and tree[r["page"]]["status"] == "W" and r["write-up"] != "draft":
            errors.append(f"{cid}: its page {r['page']} is marked W (working), so its write-up must be draft")
        for d in r["depends"].split():
            if d in positions:
                errors.append(f"{cid}: uses {d}, which is a position, not a claim")
            if d in opens and cid not in opens:
                errors.append(f"{cid}: uses {d}, which is open; only another open row may use one")
        ff = (r.get("forced-fit") or "").strip()
        if ff and not re.fullmatch(r"Tuned: .+ Against: .+ Where it broke: .+", ff):
            errors.append(f"{cid}: forced-fit must read 'Tuned: ... Against: ... Where it broke: ...' or be empty")
        if ff and r.get("headline") == "yes":
            errors.append(f"{cid}: a forced fit can't be a headline")
        imp = r.get("importance", "")
        if imp not in IMPORTANCE:
            errors.append(f"{cid}: importance must be 0, 1, 2 or 3 (docs/IMPORTANCE.md)")
        if not r.get("importance-why", "").strip():
            errors.append(f"{cid}: importance needs its one-line reason (importance-why)")
        fam = r.get("famous", "")
        if fam and fam not in FAMOUS:
            errors.append(f"{cid}: famous must be one of {FAMOUS} or empty")
        b0 = base_score(r)
        if b0 is None:
            errors.append(f"{cid}: importance-why must open with 'Base 0' to 'Base 3' (or 'Foundation:' for 0)")
        elif imp in IMPORTANCE and int(imp) != (min(3, b0 + 1) if fam else b0):
            errors.append(f"{cid}: importance {imp} doesn't follow from base {b0}"
                          + (" plus the famous-problem step" if fam else ""))
        elif r["kind"] == "bound" and b0 == 3:
            errors.append(f"{cid}: a bound's base stops at 2; it reaches 3 only through a famous-problem lead")
        if fam and b0 == 0:
            errors.append(f"{cid}: a foundation row (base 0) takes no famous-problem step")
        if len(r["claim"]) > 400:
            errors.append(f"{cid}: claim is over 400 characters; keep it to one sentence")
        seen.add(cid)
    return errors


def base_score(r):
    """The base score a row's reason opens with: 'Base 2 ...', or 'Foundation: ...' for 0."""
    why = r.get("importance-why", "")
    if why.startswith("Foundation:"):
        return 0
    m = re.match(r"Base ([0-3])\b", why)
    return int(m.group(1)) if m else None


def cell(s):
    return s.replace("|", "\\|")


def render(all_rows, tree, framework, branches):
    rows = [r for r in all_rows if r["kind"] != "position"]
    by_id = {r["id"]: r for r in rows}
    children = {r["id"]: [] for r in rows}
    roots = []
    for r in rows:
        deps = r["depends"].split()
        if deps:
            children[deps[0]].append(r["id"])
        else:
            roots.append(r["id"])

    def reaches_law(cid, memo={}):
        if cid not in memo:
            memo[cid] = cid == "C01" or any(reaches_law(d) for d in by_id[cid]["depends"].split())
        return memo[cid]

    def page_link(code):
        t = tree[code]
        return f"[{code}-{t['status']}](../{t['path']}/README.md)"

    def short(text, n=110):
        return text if len(text) <= n else text[: n - 1].rsplit(" ", 1)[0] + " …"

    def details(r):
        lines = [f"- **Page:** {page_link(r['page'])} {cell(tree[r['page']]['title'])} (write-up {r['write-up']})"]
        if r["lean"].split():
            names = []
            for e in r["lean"].split():
                if ":" in e:
                    path, name = e.rsplit(":", 1)
                    names.append(f"[`{name}`](../{path}) (Mathlib)")
                else:
                    names.append(f"`{e}`")
            lines.append(f"- **Lean:** {', '.join(names)}")
        if r["checks"].split():
            cs = []
            for c in r["checks"].split():
                where = "CI" if c in framework else "by hand"
                cs.append(f"[`{c}`](../{c}) ({where})")
            lines.append(f"- **Checks:** {', '.join(cs)}")
        imp = f"- **Importance {r['importance']} ({IMPORTANCE[r['importance']][0]}):** {r['importance-why']}"
        if r["importance-hinges"].strip():
            imp += f" *Hinges on:* {r['importance-hinges']}"
        lines.append(imp)
        if (r.get("forced-fit") or "").strip():
            lines.append(f"- **Forced fit:** {r['forced-fit']}")
        if r["depends"].split():
            lines.append(f"- **Uses:** {', '.join(r['depends'].split())}")
        if r["sources"].strip():
            lines.append(f"- **Sources and notes:** {r['sources']}")
        return lines

    wu_order = {"ready": 0, "draft": 1}
    on = {t: sorted((r for r in all_rows if tier(r) == t), key=lambda r: wu_order[r["write-up"]])
          for t in TIERS}
    count = lambda key, val: sum(1 for r in all_rows if r[key] == val)
    out = []
    out.append("# Core claims: from theorems down to open questions\n")
    out.append("<!-- Generated by tools/claims.py from docs/claims.csv. Edit the .csv, then run the script. -->\n")
    out.append(
        "This is the reviewer's way in. It lists what the theory stands on, each in one sentence, each labeled, "
        "each pointing to the exact Lean theorem or check script behind it and to the page where the work is told in "
        "full. It is kept small on purpose: the README's guiding principle is an idea, not a catalog, so a row goes "
        "here only if the theory rests on it or it marks where the operation stops. Everything else stays on its page. "
        "The list is here so that the theory can be reviewed claim by claim.\n"
    )
    rank0 = {t: i for i, t in enumerate(TIERS)}
    core = [r for r in all_rows if r["importance"] == "3"]
    if core:
        out.append("## Core list: what matters most\n")
        out.append(
            "Rigor says how sure we are; importance says how much a row matters. Each row "
            "carries a score from 0 to 3 under the written rule in [IMPORTANCE.md](IMPORTANCE.md): a base score from "
            "the guiding principle (a theory is a compression, so what counts is explaining something the operation wasn't "
            "built for), plus one step up for a real lead on a famous problem. The score treats "
            "the sentence as if it holds; the rung beside it says how sure we are. These are the rows at 3, grouped "
            "by the problem they bear on, strongest rung first. A bound counts as much as a result: knowing where "
            "the operation stops is part of the theory.\n")
        groups = [f for f in FAMOUS if any(r["famous"] == f for r in core)] + [""]
        for f in groups:
            here = sorted((r for r in core if r["famous"] == f), key=lambda r: (rank0[tier(r)], int(r["id"][1:])))
            if not here:
                continue
            out.append(f"**{f[0].upper() + f[1:] if f else 'No famous problem'}**\n")
            out.append("| Id | Rung | Kind | Claim | Why it scores 3 | Hinges on |\n|---|---|---|---|---|---|")
            for r in here:
                out.append(f"| {r['id']} | {tier(r)} | {r['kind']} | {cell(short(r['claim'], 120))} | "
                           f"{cell(r['importance-why'])} | {cell(r['importance-hinges']) or '–'} |")
            out.append("")
        n = {k: sum(1 for r in all_rows if r["importance"] == k) for k in IMPORTANCE}
        base3 = [r["id"] for r in core if base_score(r) == 3]
        out.append(
            "By importance: " + ", ".join(f"{n[k]} at {k} ({IMPORTANCE[k][0]})" for k in IMPORTANCE) + ". "
            f"{sum(1 for r in core if r['kind'] == 'bound')} of the {len(core)} rows at 3 are bounds. "
            f"Rows at 3 on their own reach, without the famous-problem step: {', '.join(base3) or 'none'}. "
            f"{sum(1 for r in all_rows if r['importance-hinges'].strip())} scores hinge on open work; each says how "
            "in its entry below.\n")
    heads = [r for r in all_rows if r.get("headline") == "yes"]
    if heads:
        out.append("## Headlines\n")
        out.append("The few theorems to read first, all proved in Lean. The same list is "
                   "[headlines.csv](headlines.csv), and the full table is [claims.csv](claims.csv); both open in "
                   "Excel.\n")
        for r in heads:
            out.append(f"- **{r['id']}** (importance {r['importance']}) {r['claim']}")
        out.append("")
    out.append("## The ladder\n")
    out.append(
        "Every row sits on one rung, strongest first, so a reader knows how much weight each can "
        "bear. The rung is worked out from the row's labels, never set by hand. A separate "
        "write-up column says whether the page is ready or still a draft; that is about the prose, not the "
        "strength, since a Lean proof can be done while its page is rough.\n"
    )
    out.append("| Rung | Rows | Means | Set by |\n|---|---|---|---|")
    for t, (title, means, setby) in TIERS.items():
        out.append(f"| **{t}** | {len(on[t])} | {means} | {setby} |")
    out.append(
        f"\nBy novelty: {count('novelty', 'known')} known, {count('novelty', 'reframing')} known results read "
        f"through the operation, {count('novelty', 'new')} not found in print, {count('novelty', 'unsure')} unsure. "
        f"{count('kind', 'bound')} are bounds. Write-ups: {count('write-up', 'ready')} ready, "
        f"{count('write-up', 'draft')} draft. No row uses a position, and only open rows use open rows. A theorem's rung says its proof is "
        "checked by machine, not that its sentence says what the Lean says; that is still the reviewer's job.\n"
    )
    out.append("## The table\n")
    out.append(
        "Every row, grouped by branch of the tree, and within a branch sorted by strength (theorem, checked "
        "result, position, open) and then by write-up (ready before draft), so "
        "the table can grow branch by branch. Each row's full entry is further down; the Uses column keeps the "
        "links back to the operation, and the tree below draws them. The same rows, with every column, are "
        "[claims.csv](claims.csv), ready to open in Excel and sort.\n"
    )
    rank = {t: i for i, t in enumerate(TIERS)}
    for code, name in branches.items():
        here = sorted((r for r in all_rows if r["branch"] == code),
                      key=lambda r: (rank[tier(r)], wu_order[r["write-up"]]))
        if not here:
            continue
        folder = next(d for d in os.listdir(os.path.join(ROOT, "topics")) if d.startswith(code + "__"))
        out.append(f"### {code} · [{name}](../topics/{folder}/)\n")
        out.append("| Id | Rung | Importance | Write-up | Novelty | Claim | Uses |\n|---|---|---|---|---|---|---|")
        for r in here:
            nov = r["novelty"] + (", bound" if r["kind"] == "bound" else "") + (", **forced fit**" if (r.get("forced-fit") or "").strip() else "")
            out.append(f"| {r['id']} | {tier(r)} | {r['importance']} | {r['write-up']} | {nov} | {cell(short(r['claim'], 120))} | "
                       f"{', '.join(r['depends'].split()) or '–'} |")
        out.append("")
    empty = [f"{c} {n}" for c, n in branches.items() if not any(r["branch"] == c for r in all_rows)]
    if empty:
        out.append(f"No rows yet on: {', '.join(empty)}.\n")
    forced = [r for r in all_rows if (r.get("forced-fit") or "").strip()]
    out.append("## Forced fits\n")
    out.append(
        "A forced fit is tried to see where a model fits and where it breaks. It is a row where a parameter, a "
        "piece or a form was chosen to match a target instead of derived from the axioms. It keeps its rung, but it is "
        "labelled so it is never read as a derivation, and it can't be a headline. Each says what was tuned, against "
        "what, and where it broke. Pages carry the same flag on the [tree](TREE.md).\n"
    )
    if forced:
        out.append("| Id | Rung | Tuned, against, where it broke |\n|---|---|---|")
        for r in forced:
            out.append(f"| {r['id']} | {tier(r)} | {cell(r['forced-fit'])} |")
        out.append("")
    out.append("## How to review a row\n")
    out.append(
        "1. Read the one sentence, then the Lean statement it names (the names are in "
        "[theorems.tsv](../lean-library/theorems.tsv); the source is under `lean-library/`). The sentence should "
        "say what the statement says and nothing more. This is where review matters most: a proof can be right and "
        "its statement still miss the point.\n"
        "2. Run what it names: the Lean build (`bash lean-library/build.sh`) and the checks "
        "(`python3 tools/run_checks.py <path>`). [SETUP.md](SETUP.md) says how to install both.\n"
        "3. Check the labels. A *known* or *reframing* row should match its sources; a *new* one should not turn "
        "up in print. Tell us if it does.\n"
        "4. Open the page for the journey, the assumptions and what is still open.\n"
    )
    out.append("## Labels\n")
    out.append("| Column | Value | Means |\n|---|---|---|")
    for k, v in EVIDENCE.items():
        out.append(f"| evidence | **{k}** | {v} |")
    for k, v in NOVELTY.items():
        out.append(f"| novelty | **{k}** | {v} |")
    for k, v in KIND.items():
        out.append(f"| kind | **{k}** | {v} |")
    for k, v in WRITEUP.items():
        out.append(f"| write-up | **{k}** | {v} |")
    for k, (name, v) in IMPORTANCE.items():
        out.append(f"| importance | **{k}** {name} | {v}; the rule is [IMPORTANCE.md](IMPORTANCE.md) |")
    out.append("| famous | a famous problem | the problem a row gives a real lead on, which lifts its score by one |")
    out.append("| forced-fit | Tuned, Against, Where it broke | a parameter, piece or form chosen to match a target, not derived; see Forced fits |")
    out.append(
        "\nA check marked *CI* runs on every push (it is in [checks_framework.txt](../tools/checks_framework.txt)); "
        "*by hand* means it runs in the research checks, started from the Actions tab. The page's mark (W, O, S, X) "
        "is the page's status on the [tree](TREE.md), which covers more than this one row.\n"
    )

    out.append("## The tree\n")
    out.append(
        "The same rows as links back to the operation, for following what rests on what. The operation (C01) is the root. Each row sits under the first row it uses; the others it uses are listed after "
        "it. Positions are left out, since none of them uses the operation.\n"
    )
    out.append("```")

    def walk(cid, depth):
        r = by_id[cid]
        extra = [d for d in r["depends"].split()[1:]]
        tail = f"   (also uses {', '.join(extra)})" if extra else ""
        out.append(f"{'    ' * depth}{cid} [{tier(r)}, {r['novelty']}{', bound' if r['kind'] == 'bound' else ''}"
                   f"{', write-up draft' if r['write-up'] == 'draft' else ''}]"
                   f" {short(r['claim'], 90)}{tail}")
        for c in children[cid]:
            walk(c, depth + 1)

    for root in roots:
        if reaches_law(root):
            walk(root, 0)
    out.append("```\n")
    loose = [r for r in rows if not reaches_law(r["id"])]
    if loose:
        out.append("**Not hanging off the operation.** These are in the repo, but they don't use the operation, so "
                   "the operation doesn't explain them. They are the first place to ask whether a row belongs here:\n")
        for r in loose:
            out.append(f"- **{r['id']}** {short(r['claim'], 140)} ({page_link(r['page'])})")
        out.append("")

    intros = {
        "theorem": "Proved in Lean. The statement is the authority; the sentence is its plain reading.",
        "checked result": "Checked by a script. Evidence, not proof: each holds on the cases the script tries.",
        "position": (
            "Readings we stand behind but haven't proved through the operation. A position says "
            "less than a claim. Each says what is proved, what is only a "
            "reading, and what Lean link would move it up."
        ),
        "open": "Conjectures and unsettled questions. Their checks cover only pieces; none is a result yet.",
    }
    for t, (title, means, setby) in TIERS.items():
        out.append(f"## {title}\n")
        out.append(f"{intros[t]}\n")
        if not on[t]:
            out.append("None yet.\n")
        for r in on[t]:
            out.append(f"### {r['id']} · {t} · {r['novelty']}{' · bound' if r['kind'] == 'bound' else ''}\n")
            out.append(f"{r['claim']}\n")
            if t == "position":
                out.append(f"- **What is proved, and what is only a reading:** {r['proved']}")
                out.append(f"- **Would move up with:** {r['promote']}")
            out.extend(details(r))
            out.append("")

    out.append("## Assumptions\n")
    out.append(
        "- Every Lean theorem carries its own hypotheses in its statement (k ≠ 0, 1 + u ≠ 0, a ring with no "
        "2-torsion, and so on); the one sentence above names the ones that matter, and the statement is the "
        "authority. Lean's three standard axioms are listed in [ASSUMPTIONS.md](../ASSUMPTIONS.md).\n"
        "- Several Lean files work over the integers or the rationals with fractions cleared, so an identity proved "
        "there is a polynomial identity, not a statement about every field. The row's notes say so where it matters.\n"
        "- A checked result rests on a script: numeric checks are evidence, not proof. An open row is not a "
        "result even when its checks pass.\n"
        "- Physical claims assume the textbook model they name (special relativity, Schwarzschild, the wave "
        "equation); none of them is a new prediction.\n"
        "- \"New\" means not found after searching, never that nobody has it. The running tally of known and new is "
        "[KNOWN-VS-NEW.md](KNOWN-VS-NEW.md).\n"
    )
    out.append("## Adding a row, or moving one up\n")
    out.append(
        "Add a row to [claims.csv](claims.csv) only if the theory rests on it or it bounds the operation; a fact that is "
        "true but explains nothing new stays on its page. Ids are permanent and never reused. Score its importance "
        "under [IMPORTANCE.md](IMPORTANCE.md), with a one-line reason that opens with its base score. Name the claims it "
        "uses (they must sit above it), the Lean theorems and checks behind it, and a source for anything known. "
        "Then run `python3 tools/claims.py`; CI runs it with `--check` and fails on a broken link or a stale page. "
        "A row moves up the ladder when its evidence does: an open row that gets a check becomes a checked result, a "
        "checked result that gets a Lean proof becomes a theorem, and a position that gets the Lean link it names "
        "becomes a theorem or a checked result (change its kind and its sentence). The id stays.\n"
    )
    return "\n".join(out).rstrip() + "\n"


def headlines_csv(rows, branches):
    import io
    buf = io.StringIO()
    w = csv.DictWriter(buf, fieldnames=HEADLINE_COLS, lineterminator="\n")
    w.writeheader()
    for r in rows:
        if r.get("headline") == "yes":
            w.writerow({"id": r["id"], "branch": r["branch"], "branch name": branches[r["branch"]],
                        "importance": r["importance"], "claim": r["claim"], "lean": r["lean"], "page": r["page"]})
    return "\ufeff" + buf.getvalue()


def main():
    check = "--check" in sys.argv[1:]
    rows = load_rows()
    tree = load_tree()
    branches = load_branches()
    errors = validate(rows, load_theorems(), tree, branches)
    if errors:
        print("docs/claims.csv has problems:", file=sys.stderr)
        for e in errors:
            print("  " + e, file=sys.stderr)
        return 1
    outputs = [(OUT, render(rows, tree, load_framework(), branches)), (HEADLINES, headlines_csv(rows, branches))]
    stale = []
    for path, text in outputs:
        old = open(path, encoding="utf-8", newline="").read() if os.path.exists(path) else ""
        if old != text:
            stale.append(path)
            if not check:
                with open(path, "w", encoding="utf-8", newline="") as f:
                    f.write(text)
    names = ", ".join(os.path.relpath(p, ROOT) for p in stale)
    if check:
        if stale:
            print(f"out of date: {names}; run python3 tools/claims.py and commit.", file=sys.stderr)
            return 1
        print(f"claims: {len(rows)} rows, every link resolves, docs/CLAIMS.md and docs/headlines.csv are current")
        return 0
    print(f"claims: {len(rows)} rows, every link resolves; " + (f"wrote {names}" if stale else "outputs already current"))
    return 0

if __name__ == "__main__":
    sys.exit(main())
