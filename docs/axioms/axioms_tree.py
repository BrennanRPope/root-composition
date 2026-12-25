"""Draws docs/axioms/axioms_tree.png: the same core results and limits as axioms_map.png, seen from the side as a tree.

The axioms are the root at the bottom. Each core result sits one level above the highest result it depends on, as
docs/claims.csv's `depends` column says, so you can read what rests on what by going up the tree . The
limits branch off to the side. Since Dec 25, 2026 the mathematics (Root Composition, AXIOMS.md Part I) stands on the
left and the physics built on it (Causal Composition, Part II) on the right, so every line that crosses between them runs
from a physics result down to a math one; the script stops if one runs the other way. Only rows with a claim id are drawn, and only links between drawn rows; a row whose
drawn dependencies are all missing hangs from the root. Rerun after any change to docs/AXIOMS.md's lists or to the
`depends` column of a row drawn here. The lists come from docs/axioms/axioms_lists.py."""
import os, sys, pathlib
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
sys.path.append(str(next(p / "tools" for p in pathlib.Path(__file__).resolve().parents if (p / "tools" / "figure_save.py").exists())))
from figure_save import save_small
from axioms_lists import read, claims, SHORT

HERE = os.path.dirname(os.path.abspath(__file__))
# Read from docs/AXIOMS.md (section 2 and the Limits table) by axioms_lists.py, so the tree follows the page.
headings, cors, limits = read()
rows = claims()
CORE = {}
for h in headings:
    for i in h['ids']:
        CORE[i] = SHORT.get(i, h['label'])
for c in cors:
    for i in c['ids']:
        CORE.setdefault(i, c['label'])
HEADINGS = {i for h in headings for i in h['ids']}
SIDE = {i: x['side'] for x in headings + cors for i in x['ids']}
LIMITS = {l['id']: l['label'] for l in limits}
LSIDE = {l['id']: l['side'] for l in limits}
drawn = list(CORE) + list(LIMITS)
deps = {i: [d for d in rows[i]['depends'].split() if d in drawn] for i in drawn}
depth = {}
def level(i):
    if i not in depth:
        depth[i] = 1 + max([level(d) for d in deps[i]], default=0)
    return depth[i]
for i in drawn: level(i)
back = [(i, d) for i in CORE for d in deps[i] if SIDE[i] == 'math' and SIDE.get(d) == 'physics']
assert not back, f'math results resting on physics ones: {back}'

top = max(depth.values())
per = lambda group: max(sum(1 for i in group if depth[i] == lv) for lv in range(1, top + 1))
sides = {k: [i for i in CORE if SIDE[i] == k] for k in ('math', 'physics')}
WM, WP = (max(4.0, 2.0 * per(sides[k])) for k in ('math', 'physics'))
GAP = 0.5
W = WM + GAP + WP                          # width of the core results, enough for the fullest level on each side
span = {'math': (-W / 2, WM), 'physics': (-W / 2 + WM + GAP, WP)}
L0, LW = W / 2 + 2.3, max(6.9, 2.3 * per(LIMITS) + 0.4)   # where the limits start, and their width
pos = {}
for lv in range(1, top + 1):
    # order each level by where its dependencies sit, so fewer lines cross
    mean = lambda i: sum(pos[d][0] for d in deps[i]) / len(deps[i]) if deps[i] else 0.0
    for k, (x0, w) in span.items():
        core = sorted([i for i in sides[k] if depth[i] == lv], key=lambda i: (mean(i), int(i[1:])))
        for j, i in enumerate(core):
            pos[i] = (x0 + w * (j + 0.5) / len(core), lv)
    side = sorted([i for i in LIMITS if depth[i] == lv], key=lambda i: int(i[1:]))
    for j, i in enumerate(side):
        pos[i] = (L0 + 0.2 + (LW - 0.4) * (j + 0.5) / len(side), lv)

fig, ax = plt.subplots(figsize=(15 * (W + LW + 3.5) / 20.2, max(9.0, 1.4 * (top + 1.8)))); ax.axis('off')
ax.set_xlim(-W / 2 - 1.4, L0 + LW + 0.3); ax.set_ylim(-0.8, top + 1.2)
ax.add_patch(plt.Rectangle((L0, 0.55), LW, top + 0.1, fc='#5b6573', alpha=0.07, ec='none'))
ax.text(L0 + LW / 2, top + 0.85, 'limits: where the theory stops', ha='center', fontsize=12, weight='bold', color='#5b6573')
for k, name, tint in (('math', 'the mathematics: Root Composition', '#2a9d6f'), ('physics', 'the physics built on it: Causal Composition', '#8a5cc2')):
    x0, w = span[k]
    ax.add_patch(plt.Rectangle((x0 - 0.15, 0.55), w + 0.3, top + 0.1, fc=tint, alpha=0.06, ec='none', zorder=0))
    ax.text(x0 + w / 2, top + 0.85, name, ha='center', fontsize=12, weight='bold', color=tint)
root = {'math': (-W / 2 + WM / 2, 0), 'physics': (-W / 2 + WM + GAP + WP / 2, 0)}
for i in drawn:
    x, y = pos[i]
    for d in deps[i] or [None]:
        x0, y0 = pos[d] if d else root[SIDE.get(i, 'math') if i not in LIMITS else LSIDE[i]]
        ax.plot([x0, x], [y0, y], color='#5b6573' if i in LIMITS else '#9aa5b1', lw=1.0, alpha=0.7, zorder=1,
                ls='--' if i in LIMITS else '-')
for i in drawn:
    x, y = pos[i]
    if i in LIMITS: col, txt = '#5b6573', LIMITS[i]
    else: col, txt = ('#2a9d6f' if rows[i]['evidence'] == 'proven' and rows[i]['kind'] != 'position' else '#3d7cc9'), CORE[i]
    head = i in HEADINGS
    ax.text(x, y, f'{txt}\n({i})', ha='center', va='center', fontsize=9.2 if head else 8.2, color='#1f2a36', zorder=3,
            weight='bold' if head else 'normal',
            bbox=dict(boxstyle='round,pad=0.3', fc='#eef7f2' if head and col == '#2a9d6f' else '#eef3fb' if head else 'white',
                      ec=col, lw=3.0 if head else 1.1))
for k, t in (('math', 'AXIOM 1   a ∘ₖ b = a + b + k·ab'), ('physics', 'AXIOMS 2 and 3   local frames, locality, agreement, a floor')):
    ax.text(*root[k], t, ha='center', va='center', fontsize=10.5, color='white', weight='bold', zorder=3,
            bbox=dict(boxstyle='round,pad=0.5', fc='#1f2a36', ec='#1f2a36'))
ax.text((L0 + LW - W / 2) / 2, -0.62, 'Each box sits one level above the highest result it rests on (claims.csv, depends). Green: proved in Lean.   '
        'Blue: checked numerically, or a reading not proved.   Thick, bold: a core result heading; thin: a corollary.   Grey, dashed: limits.\n'
        'A line from the right side to the left is physics resting on mathematics; none runs the other way.', ha='center', fontsize=9.5, color='#44505c')
ax.text((L0 + LW - W / 2) / 2, top + 1.15, 'What rests on what: the axioms and the core results from the side', ha='center',
        fontsize=15, weight='bold', color='#1f2a36')
save_small(fig, os.path.join(HERE, 'axioms_tree.png'), dpi=100, bbox_inches='tight', facecolor='white')
print('levels', top, 'drawn', len(drawn))
