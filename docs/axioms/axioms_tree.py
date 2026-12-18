"""Draws docs/axioms/axioms_tree.png: the same core results and limits as axioms_map.png, seen from the side as a tree.

The axioms are the root at the bottom. Each core result sits one level above the highest result it depends on, as
docs/claims.csv's `depends` column says, so you can read what rests on what by going up the tree (Brennan, Dec 3, 2026,
21:20: "you could see which things depended on other things. From just how it goes up. The up the tree."). The
limits branch off to the side. Only rows with a claim id are drawn, and only links between drawn rows; a row whose
drawn dependencies are all missing hangs from the root. Rerun after any change to docs/AXIOMS.md's lists or to the
`depends` column of a row drawn here."""
import csv, os
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
# Core results with a claim id (docs/AXIOMS.md sections 2 and 3), and the limits (its Limits section), in short words.
CORE = {
    'C01': 'identity,\ngrouping', 'C02': 'lift: slopes\nmultiply', 'C03': 'one curved\ndial', 'C04': 'the wall\nabsorbs',
    'C05': 'y = mx + b', 'C06': 'order gap\nacross dials', 'C88': 'order-free\nslice', 'C96': 'one wall',
    'C10': 'velocity\naddition', 'C114': 'wall =\nlight speed', 'C122': 'speed\nruler', 'C27': 'no arrow\nalone', 'C28': 'log reads\nback', 'C29': 'log erases\nnothing',
    'C33': 'the jet', 'C109': 'Fourier', 'C115': 'moves pick the\nnumber system', 'C117': 'set product =\ncross term', 'C118': 'power sets\ncompose', 'C69': 'space stretches\nwith clocks', 'C70': 'price of energy\n= clock rate',
    'C23': 'levels,\nsignatures', 'C47': 'one complex\ndial = 1 + 3', 'C61': 'Feynman\nweight', 'C82': 'values are\ncomplex',
    'C98': 'entanglement', 'C108': 'tensor product\n(partly derived)', 'C44': 'spin\nnetworks', 'C60': 'collapse as\nbookkeeping',
    'C48': 'graphics fluid\n= NS', 'C120': 'two cells:\ntensor product', 'C121': 'a pull is\na meeting', 'C145': 'the undo',
}
# The headings of docs/AXIOMS.md section 2 (Dec 4, 2026 sort); every other core row is a corollary under one of them.
HEADINGS = {'C01', 'C02', 'C05', 'C06', 'C115', 'C117', 'C109', 'C10', 'C114', 'C28', 'C29', 'C69', 'C82', 'C47', 'C108', 'C120', 'C121', 'C145'}
LIMITS = {
    'C107': 'local k is\nonly units', 'C13': 'no curvature from\na dial by place', 'C67': 'no braids',
    'C31': 'no rung composes\nunder boosts', 'C20': 'halving by join,\nnot iteration', 'C35': 'a dial that pushes\nback: no arrow', 'C116': 'no grouped home\nfor octonions',
}
rows = {r['id']: r for r in csv.DictReader(open(os.path.join(HERE, '..', 'claims.csv'), encoding='utf-8-sig'))}
drawn = list(CORE) + list(LIMITS)
deps = {i: [d for d in rows[i]['depends'].split() if d in drawn] for i in drawn}
depth = {}
def level(i):
    if i not in depth:
        depth[i] = 1 + max([level(d) for d in deps[i]], default=0)
    return depth[i]
for i in drawn: level(i)

top = max(depth.values())
pos = {}
for lv in range(1, top + 1):
    # order each level by where its dependencies sit, so fewer lines cross
    mean = lambda i: sum(pos[d][0] for d in deps[i]) / len(deps[i]) if deps[i] else 0.0
    core = sorted([i for i in CORE if depth[i] == lv], key=lambda i: (mean(i), int(i[1:])))
    for j, i in enumerate(core):
        pos[i] = (-5.2 + 10.4 * (j + 0.5) / len(core), lv)
    side = sorted([i for i in LIMITS if depth[i] == lv], key=lambda i: int(i[1:]))
    for j, i in enumerate(side):
        pos[i] = (7.7 + 2.45 * j, lv)

fig, ax = plt.subplots(figsize=(15, 13.5)); ax.axis('off')
ax.set_xlim(-6.6, 13.6); ax.set_ylim(-0.6, top + 1.2)
ax.add_patch(plt.Rectangle((6.6, 0.55), 6.9, top + 0.1, fc='#5b6573', alpha=0.07, ec='none'))
ax.text(10.05, top + 0.85, 'limits: where the theory stops', ha='center', fontsize=12, weight='bold', color='#5b6573')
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
    else: col, txt = ('#2a9d6f' if rows[i]['evidence'] == 'proven' else '#3d7cc9'), CORE[i]
    head = i in HEADINGS
    ax.text(x, y, f'{txt}\n({i})', ha='center', va='center', fontsize=9.2 if head else 8.2, color='#1f2a36', zorder=3,
            weight='bold' if head else 'normal',
            bbox=dict(boxstyle='round,pad=0.3', fc='#eef7f2' if head and col == '#2a9d6f' else '#eef3fb' if head else 'white',
                      ec=col, lw=3.0 if head else 1.1))
ax.text(0, 0, 'AXIOMS   a ∘ₖ b = a + b + k·ab   (with local frames that tend to agree, and the flagged patches)',
        ha='center', va='center', fontsize=10.5, color='white', weight='bold', zorder=3,
        bbox=dict(boxstyle='round,pad=0.5', fc='#1f2a36', ec='#1f2a36'))
ax.text(3.5, -0.5, 'Each box sits one level above the highest result it rests on (claims.csv, depends). Green: proved in Lean.   '
        'Blue: checked numerically.   Thick, bold: a core result heading; thin: a corollary.   Grey, dashed: limits.', ha='center', fontsize=9.5, color='#44505c')
ax.text(3.5, top + 1.15, 'What rests on what: the axioms and the core results from the side (Dec 4, 2026)', ha='center',
        fontsize=15, weight='bold', color='#1f2a36')
plt.savefig(os.path.join(HERE, 'axioms_tree.png'), dpi=100, bbox_inches='tight', facecolor='white')
print('levels', top, 'drawn', len(drawn))
