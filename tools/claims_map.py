#!/usr/bin/env python3
"""The claims map and the open-task list, drawn from docs/claims.csv.

Borrowed from the Lean blueprints of the PFR project and Tao's Equational Theories Project, where a
dependency graph coloured by status tells a newcomer what is ready to work on, and from PFR's
"outstanding tasks" list, which Tao called "very useful in coordinating the project". Both
were added on Dec 1, 2026, with the other Polymath patterns.

Each claim is a box; an arrow runs from a claim to each claim that uses it, so the operation sits at the top
and everything hangs below it. The colour is the claim's state:

- proved: in Lean (evidence "proven").
- unblocked: checked by a script, and every claim it uses is already proved, so nothing upstream
  holds it back. These are the best first tasks. Unlike PFR's blueprint, not every claim here is a
  statement Lean can hold: some are numerical fits to data or simulation. For those the task is to pin
  down the exact statement that could be proved, or to say plainly that it stays a checked result.
- checked, waiting: checked by a script, but it uses a claim that is not proved yet.
- position: a reading we hold that isn't proved through the operation (kind "position").
- open: a conjecture or unsettled question (evidence "hypothesis").
- forced fit: a fit we made the operation take by hand, flagged as such: a row whose forced-fit column is filled
  (or any cell of the row that says "forced fit", any case, space or hyphen).

A thick border marks a claim at importance 3 (docs/IMPORTANCE.md).

It writes three files:
    docs/claims-map.svg   the picture
    docs/CLAIMS-MAP.md    the picture with its legend and counts
    docs/OPEN-TASKS.md    the work a newcomer can pick up, generated from the map and the tree

    python3 tools/claims_map.py           # rewrite the three files
    python3 tools/claims_map.py --check   # fail if any of them is out of date (CI)
"""
import csv
import html
import os
import re
import sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "docs", "claims.csv")
TREE = os.path.join(ROOT, "docs", "TREE.tsv")
SVG = os.path.join(ROOT, "docs", "claims-map.svg")
MAP_MD = os.path.join(ROOT, "docs", "CLAIMS-MAP.md")
TASKS_MD = os.path.join(ROOT, "docs", "OPEN-TASKS.md")

# state: (label, fill, text colour, meaning)
STATES = {
    "proved": ("proved", "#2e7d32", "#ffffff", "proved in Lean"),
    "ready": ("unblocked", "#1e88e5", "#ffffff", "checked, and everything it uses is proved: nothing holds it back"),
    "waiting": ("checked, waiting", "#bbdefb", "#0d2a47", "checked, but it uses a claim that isn't proved yet"),
    "position": ("position", "#f9a825", "#2b1d00", "a reading we hold, not proved through the operation"),
    "open": ("open", "#eeeeee", "#333333", "a conjecture or unsettled question"),
    "forced": ("forced fit", "#c62828", "#ffffff", "a fit put in by hand, flagged as forced"),
}
ORDER = ["proved", "ready", "waiting", "position", "open", "forced"]
FORCED = re.compile(r"^\s*forced[\s_-]*fit\s*$", re.I)


def load_rows():
    with open(SRC, encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def deps(r):
    return [d for d in (r.get("depends") or "").split() if d]


def states(rows):
    by_id = {r["id"]: r for r in rows}
    out = {}
    for r in rows:
        if (r.get("forced-fit") or "").strip() or any(FORCED.match(v or "") for v in r.values() if isinstance(v, str)):
            s = "forced"
        elif r.get("kind") == "position":
            s = "position"
        elif r["evidence"] == "proven":
            s = "proved"
        elif r["evidence"] == "hypothesis":
            s = "open"
        elif all(by_id.get(d, {}).get("evidence") == "proven" for d in deps(r)):
            s = "ready"
        else:
            s = "waiting"
        out[r["id"]] = s
    return out


def layers(rows):
    """Depth of each claim: 0 for a claim that uses nothing, else one more than its deepest use."""
    by_id = {r["id"]: r for r in rows}
    depth = {}

    def d(i, seen=()):
        if i in depth:
            return depth[i]
        if i in seen or i not in by_id:
            return 0
        ds = [d(x, seen + (i,)) for x in deps(by_id[i]) if x in by_id]
        depth[i] = 1 + max(ds) if ds else 0
        return depth[i]

    for r in rows:
        d(r["id"])
    return depth


def draw(rows, st):
    depth = layers(rows)
    rank = defaultdict(list)
    for r in rows:
        rank[depth[r["id"]]].append(r)
    for k in rank:
        rank[k].sort(key=lambda r: (r["branch"], int(r["id"][1:])))
    bw, bh, gx, gy, pad, top = 54, 26, 10, 46, 24, 70
    width_n = max(len(v) for v in rank.values())
    W = pad * 2 + width_n * bw + (width_n - 1) * gx
    nlay = max(rank) + 1
    H = top + nlay * bh + (nlay - 1) * gy + pad + 70
    pos = {}
    for k, row in rank.items():
        span = len(row) * bw + (len(row) - 1) * gx
        x0 = (W - span) / 2
        for i, r in enumerate(row):
            pos[r["id"]] = (x0 + i * (bw + gx), top + k * (bh + gy))
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W:.0f} {H:.0f}" width="{W:.0f}" height="{H:.0f}" '
           'font-family="Helvetica, Arial, sans-serif">',
           f'<rect width="{W:.0f}" height="{H:.0f}" fill="#ffffff"/>',
           f'<text x="{pad}" y="30" font-size="18" font-weight="bold" fill="#222">The claims map: what rests on what, '
           'and what is ready to pick up</text>',
           f'<text x="{pad}" y="50" font-size="12" fill="#555">Generated from docs/claims.csv by tools/claims_map.py. '
           'The operation is at the top; each line runs down to a claim that uses it. Thick border: importance 3.</text>']
    for r in rows:
        x2, y2 = pos[r["id"]]
        for dpd in deps(r):
            if dpd not in pos:
                continue
            x1, y1 = pos[dpd]
            ax, ay, bx, by = x1 + bw / 2, y1 + bh, x2 + bw / 2, y2
            my = (ay + by) / 2
            out.append(f'<path d="M{ax:.1f},{ay:.1f} C{ax:.1f},{my:.1f} {bx:.1f},{my:.1f} {bx:.1f},{by:.1f}" '
                       'fill="none" stroke="#9e9e9e" stroke-width="0.8" opacity="0.7"/>')
    for r in rows:
        x, y = pos[r["id"]]
        label, fill, ink, _ = STATES[st[r["id"]]]
        sw = 3 if r.get("importance") == "3" else 1
        title = html.escape(f'{r["id"]} ({label}): {r["claim"]}')
        out.append(f'<g><title>{title}</title><rect x="{x:.1f}" y="{y:.1f}" width="{bw}" height="{bh}" rx="5" '
                   f'fill="{fill}" stroke="#222" stroke-width="{sw}"/>'
                   f'<text x="{x + bw / 2:.1f}" y="{y + bh / 2 + 4:.1f}" font-size="12" text-anchor="middle" '
                   f'fill="{ink}">{r["id"]}</text></g>')
    ly = H - 40
    lx = pad
    for s in ORDER:
        label, fill, ink, _ = STATES[s]
        n = sum(1 for v in st.values() if v == s)
        out.append(f'<rect x="{lx}" y="{ly}" width="16" height="16" rx="3" fill="{fill}" stroke="#222"/>'
                   f'<text x="{lx + 22}" y="{ly + 13}" font-size="13" fill="#222">{label} ({n})</text>')
        lx += 30 + 8 * len(f"{label} ({n})")
    out.append("</svg>")
    return "\n".join(out) + "\n"


def claim_line(r):
    return f'**{r["id"]}** ([{r["page"]}](TREE.md)): {r["claim"]}'


def map_md(rows, st):
    counts = {s: sum(1 for v in st.values() if v == s) for s in ORDER}
    lines = ["# The claims map", "",
             "<!-- Generated by tools/claims_map.py from docs/claims.csv. Do not edit by hand. -->", "",
             f"**{len(rows)} claims: {counts['proved']} proved, {counts['ready']} unblocked, "
             f"{counts['waiting']} checked and waiting on a dependency, {counts['position']} positions, "
             f"{counts['open']} open, {counts['forced']} forced fits.**", "",
             "This is the picture a newcomer opens first. Each box is a row of [claims.csv](claims.csv) "
             "([CLAIMS.md](CLAIMS.md) has the sentences); a line runs down from a claim to each claim that uses it, "
             "so the operation sits at the top. The idea comes from the Lean blueprints of the PFR project and the "
             "Equational Theories Project, whose coloured dependency graphs showed contributors what was ready "
             "to work on. Hover over a box in a browser to read its claim.", "",
             "![The claims map](claims-map.svg)", "",
             "| Colour | State | Meaning | Count |", "|---|---|---|---|"]
    for s in ORDER:
        label, fill, _, meaning = STATES[s]
        lines.append(f"| {fill} | {label} | {meaning} | {counts[s]} |")
    lines += ["", "What to pick up is in [OPEN-TASKS.md](OPEN-TASKS.md), generated from this map.", ""]
    return "\n".join(lines)


def waits_on_one(rows, st):
    """The claims that wait on a single claim, each with the claim it waits on."""
    by_id = {r["id"]: r for r in rows}
    one_away = []
    for r in rows:
        if st[r["id"]] != "waiting":
            continue
        missing = [d for d in deps(r) if by_id.get(d, {}).get("evidence") != "proven"]
        if len(missing) == 1:
            one_away.append((r, missing[0]))
    return one_away


def pages_with_a_gap():
    """The pages marked O on the tree, by branch."""
    with open(TREE, encoding="utf-8") as f:
        tree = list(csv.DictReader(f, delimiter="\t"))
    open_pages = defaultdict(list)
    for t in tree:
        if t["status"] == "O":
            open_pages[t["code"].split(".")[0]].append(t)
    return open_pages


def tasks_md(rows, st):
    ready = [r for r in rows if st[r["id"]] == "ready"]
    one_away, open_pages = waits_on_one(rows, st), pages_with_a_gap()
    lines = ["# Open tasks", "",
             "<!-- Generated by tools/claims_map.py from docs/claims.csv and docs/TREE.tsv. Do not edit by hand. -->", "",
             "Work you can pick up without knowing the whole theory, smallest and most concrete first. "
             "Before you start, open or find the GitHub issue for it and comment `/claim` so two people "
             "don't do the same work (see [CONTRIBUTING.md](../CONTRIBUTING.md#how-we-work)). The list is "
             "regenerated from the [claims map](CLAIMS-MAP.md) and the tree, so it is never stale on main.", "",
             "## 1. Move a claim up: the unblocked claims", "",
             "Each is checked by a script, and every claim it uses is already proved in Lean, so nothing "
             "upstream blocks it. Where the claim is a mathematical statement, prove it in Lean (core Lean 4, "
             "no mathlib unless the page says otherwise, no `sorry`); the check script says what has to hold. "
             "Where it is a numerical fit to data or a simulation, Lean can't hold it as it stands: the task is "
             "to find the exact statement inside it that could be proved, or to say on the issue that it stays "
             "a checked result. Both answers are progress.", ""]
    for r in ready:
        lines.append(f"- {claim_line(r)} Check: `{r['checks'] or 'none named'}`.")
    lines += ["", "## 2. One step away", "",
              "Each would be unblocked once one claim it uses is proved. Proving that one first unblocks it.", ""]
    for r, m in one_away:
        lines.append(f"- **{r['id']}** waits on **{m}**: {r['claim']}")
    lines += ["", "## 3. Open pages: each with a named gap", "",
              "Each page marked O on the [tree](TREE.md) says what is missing near its top. Anyone may pick one up.", ""]
    for b in sorted(open_pages):
        lines.append(f"<details><summary>Branch {b}: open pages</summary>")
        lines.append("")
        for t in open_pages[b]:
            lines.append(f"- [{t['code']}](../{t['path']}/README.md) {t['title']}")
        lines += ["", "</details>", ""]
    lines += ["## 4. Smaller jobs", "",
              "- **Add an Assumptions section** to an older write-up: `python3 tools/assumption_sections.py` lists them.",
              "- **Add a check** to a write-up that has none: [CI-COVERAGE.md](CI-COVERAGE.md) lists them.",
              "- **Find the literature** for a claim marked new or unsure in [CLAIMS.md](CLAIMS.md): if it is "
              "already in print, that is one of the most useful things anyone can tell us.",
              "- **Fix a slip**: a broken link, a stale number, a sentence that doesn't say what it means.", ""]
    return "\n".join(lines)


def main():
    check = "--check" in sys.argv
    rows = load_rows()
    st = states(rows)
    outputs = {SVG: draw(rows, st), MAP_MD: map_md(rows, st), TASKS_MD: tasks_md(rows, st)}
    stale = []
    for path, text in outputs.items():
        old = open(path, encoding="utf-8").read() if os.path.exists(path) else None
        if old != text:
            if check:
                stale.append(os.path.relpath(path, ROOT))
            else:
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
    if stale:
        print("Out of date: " + ", ".join(stale) + ". Run python3 tools/claims_map.py (or tools/precheck.py).",
              file=sys.stderr)
        sys.exit(1)
    counts = {s: sum(1 for v in st.values() if v == s) for s in ORDER}
    print("claims map: " + ", ".join(f"{STATES[s][0]} {counts[s]}" for s in ORDER))
    open_pages = pages_with_a_gap()
    print(f"open tasks: {counts['ready']} unblocked claims, {len(waits_on_one(rows, st))} one step away, "
          f"{sum(map(len, open_pages.values()))} open pages (" + ", ".join(f"branch {b}: {len(open_pages[b])}" for b in sorted(open_pages)) + ")")


if __name__ == "__main__":
    main()
