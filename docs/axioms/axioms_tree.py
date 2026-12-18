"""Draws docs/axioms/axioms_tree.png: the same core results and limits as axioms_map.png, seen from the side as a tree.

The axioms are the root at the bottom. Each core result sits one level above the highest result it depends on, as
docs/claims.csv's `depends` column says, so you can read what rests on what by going up the tree (Brennan, Dec 3, 2026,
21:20: "you could see which things depended on other things. From just how it goes up. The up the tree."). The
limits branch off to the side. Only rows with a claim id are drawn, and only links between drawn rows; a row whose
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
LIMITS = {l['id']: l['label'] for l in limits}
drawn = list(CORE) + list(LIMITS)
deps = {i: [d for d in rows[i]['depends'].split() if d in drawn] for i in drawn}
depth = {}
def level(i):
    if i not in depth:
        depth[i] = 1 + max([level(d) for d in deps[i]], default=0)
    return depth[i]
for i in drawn: level(i)

top = max(depth.values())
per = lambda group: max(sum(1 for i in group if depth[i] == lv) for lv in range(1, top + 1))
W = max(10.4, 2.0 * per(CORE))            # width of the core results, enough for the fullest level
L0, LW = W / 2 + 2.3, max(6.9, 2.3 * per(LIMITS) + 0.4)   # where the limits start, and their width
pos = {}
for lv in range(1, top + 1):
    # order each level by where its dependencies sit, so fewer lines cross
    mean = lambda i: sum(pos[d][0] for d in deps[i]) / len(deps[i]) if deps[i] else 0.0
    core = sorted([i for i in CORE if depth[i] == lv], key=lambda i: (mean(i), int(i[1:])))
    for j, i in enumerate(core):
        pos[i] = (-W / 2 + W * (j + 0.5) / len(core), lv)
    side = sorted([i for i in LIMITS if depth[i] == lv], key=lambda i: int(i[1:]))
    for j, i in enumerate(side):
        pos[i] = (L0 + 0.2 + (LW - 0.4) * (j + 0.5) / len(side), lv)

fig, ax = plt.subplots(figsize=(15 * (W + LW + 3.5) / 20.2, max(9.0, 1.4 * (top + 1.8)))); ax.axis('off')
ax.set_xlim(-W / 2 - 1.4, L0 + LW + 0.3); ax.set_ylim(-0.6, top + 1.2)
ax.add_patch(plt.Rectangle((L0, 0.55), LW, top + 0.1, fc='#5b6573', alpha=0.07, ec='none'))
ax.text(L0 + LW / 2, top + 0.85, 'limits: where the theory stops', ha='center', fontsize=12, weight='bold', color='#5b6573')
ax.text(0, top + 0.85, 'core results', ha='center', fontsize=12, weight='bold', color='#1f2a36')
root = (0, 0)
for i in drawn:
    x, y = pos[i]
    for d in deps[i] or [None]:
        x0, y0 = pos[d] if d else root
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
ax.text(0, 0, 'AXIOMS   a ∘ₖ b = a + b + k·ab   (with local frames, locality and agreement, and records that meet)',
        ha='center', va='center', fontsize=10.5, color='white', weight='bold', zorder=3,
        bbox=dict(boxstyle='round,pad=0.5', fc='#1f2a36', ec='#1f2a36'))
ax.text((L0 + LW - W / 2) / 2, -0.5, 'Each box sits one level above the highest result it rests on (claims.csv, depends). Green: proved in Lean.   '
        'Blue: checked numerically, or a reading not proved.   Thick, bold: a core result heading; thin: a corollary.   Grey, dashed: limits.', ha='center', fontsize=9.5, color='#44505c')
ax.text((L0 + LW - W / 2) / 2, top + 1.15, 'What rests on what: the axioms and the core results from the side', ha='center',
        fontsize=15, weight='bold', color='#1f2a36')
save_small(fig, os.path.join(HERE, 'axioms_tree.png'), dpi=100, bbox_inches='tight', facecolor='white')
print('levels', top, 'drawn', len(drawn))
