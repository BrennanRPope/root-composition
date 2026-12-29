"""Reads what docs/axioms/axioms_map.py and axioms_tree.py draw from docs/AXIOMS.md and docs/claims.csv, so the two
pictures follow the page instead of a copied list (the copies had fallen a fortnight behind by Dec 18, 2026).

AXIOMS.md has two parts, the mathematics (Part I) and the physics (Part II, since Dec 25, 2026), each with its own
section 2 and Limits; every item carries the side it was read from ('math' or 'physics').

From AXIOMS.md it reads section 2's core result headings (`### 2.N ... (C.. · ...)`), the corollaries under each
(`- **name** (C.. · Lean ...)` or a page number in place of the claim id), and the claim ids in the Limits table.
Whether an item is proved in Lean or only checked comes from claims.csv's evidence column, or, for an item with no
claim id, from the word after its id ("Lean" or not). Short labels for the pictures are kept here by hand; an item
with none falls back to the first words of its name and is printed, so a new result shows up drawn and named."""
import csv, os, re, textwrap

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '..', '..')

# Short labels, by claim id, by page number (items with no claim id), or by heading number.
SHORT = {
    '2.1': 'lift: slopes\nmultiply', '2.2': 'y = mx + b,\norder matters', '2.3': 'moves pick the\nnumber system',
    '2.4': 'set product =\ncross term', '2.5': 'Fourier', '2.6': 'speeds; wall =\nlight speed',
    '2.7': 'log reads back,\nerases nothing', '2.8': 'space stretches\nwith clocks', '2.9': 'values are\ncomplex',
    '2.10': 'two cells:\ntensor product', '2.11': 'a pull is\na meeting', '2.12': 'the undo',
    '2.13': 'a meeting is\nthe operation', '2.14': 'meetings\ngroup', '2.15': 'meetings lose\nnothing', '2.16': 'arrow steps\nadd shares',
    'C01': 'identity,\ngrouping', 'C02': 'lift: slopes\nmultiply', 'C03': 'one curved\ndial', 'C04': 'the wall\nabsorbs',
    'C05': 'y = mx + b', 'C06': 'order gap\nacross dials', 'C88': 'order-free\nslice', 'C96': 'one wall',
    'C10': 'velocity\naddition', 'C114': 'wall =\nlight speed', 'C122': 'speed\nruler', 'C27': 'no arrow\nalone',
    'C28': 'log reads\nback', 'C29': 'log erases\nnothing', 'C33': 'the jet', 'C109': 'Fourier',
    'C115': 'moves pick the\nnumber system', 'C117': 'set product =\ncross term', 'C118': 'power sets\ncompose',
    'C69': 'space stretches\nwith clocks', 'C70': 'price of energy\n= clock rate', 'C23': 'levels,\nsignatures',
    'C47': 'one complex\ndial = 1 + 3', 'C61': 'Feynman\nweight', 'C82': 'values are\ncomplex', 'C98': 'entanglement',
    'C108': 'tensor product\n(older route)', 'C111': 'no tear at\nthe wall', 'C120': 'two cells:\ntensor product',
    'C121': 'a pull is\na meeting', 'C145': 'the undo', 'C152': 'arrow steps\nadd shares', 'C44': 'spin\nnetworks', 'C60': 'collapse as\nbookkeeping',
    'C48': 'graphics fluid\n= NS', 'C144': 'number systems\nin physics', 'C107': 'local k is\nonly units',
    'C13': 'no curvature from\na dial by place', 'C67': 'no braids', 'C31': 'no rung composes\nunder boosts',
    'C20': 'halving by join,\nnot iteration', 'C35': 'a dial that pushes\nback: no arrow',
    'C116': 'no grouped home\nfor octonions', 'C124': 'doubling pays one\nproperty per step',
    'C125': 'Jordan product,\nAlbert algebra',
    # Items with no claim id, keyed by the first words of their name (lower case).
    'strains compose': 'strains\ncompose', 'the half turn': 'quaternions,\nhalf turn',
    'unions inside a': 'unions in a\nuniverse', 'every union is': 'every union at\nits overlap dial',
    'infinite sets, measured': 'measured\ninfinite sets', 'syncing removes every': 'sync leaves\nloop turns',
    "a 1/r field's": 'tides', 'the sync pull:': 'sync pull 1/r²', 'a 1/r² pull': 'slack pull 1/r²',
    'frame dragging from': 'frame dragging', 'the link turn': 'link turn,\nsecond coil',
    'kept turn counts;': 'kept turn\ncounts',
}

ID = re.compile(r'C\d+')
LEAD = re.compile(r'^- \*\*(.+?)\*\* \(([^)]*)')
HEAD = re.compile(r'^### (2\.\d+) (.+?) \((.*)\)\s*$')
UNDER = re.compile(r'^Under (2\.\d+):$')


def claims():
    return {r['id']: r for r in csv.DictReader(open(os.path.join(ROOT, 'docs', 'claims.csv'), encoding='utf-8-sig'))}


def _fallback(text):
    print(f'axioms_lists: no short label for "{text}", using its first words; add one to SHORT')
    words = re.sub(r'[*`]', '', text).split()
    return textwrap.fill(' '.join(words[:5]), 16)


def label(key, text=''):
    return SHORT.get(key) or _fallback(text or key)


def read():
    """Returns (headings, corollaries, limits). Headings: dicts with num, ids, label, lean, side. Corollaries: dicts with
    key, ids, label, lean, under (the heading's number), side. Limits: dicts with id, label, lean, side."""
    rows = claims()
    lines = open(os.path.join(ROOT, 'docs', 'AXIOMS.md'), encoding='utf-8').read().splitlines()
    lean = lambda ids, note: (rows[ids[0]]['evidence'] == 'proven' and rows[ids[0]]['kind'] != 'position') if ids and ids[0] in rows else 'Lean' in note.split(';')[0]
    headings, cors, limits, under, side, section = [], [], [], None, None, ''
    for l in lines:
        if l.startswith('# Part '):
            side = 'math' if l.startswith('# Part I.') else 'physics'
        if l.startswith('## '):
            section, under = l, None
        if section.startswith('## 2. '):
            m = HEAD.match(l)
            if m:
                num, title, paren = m.groups()
                ids = [i for i in ID.findall(paren.split(';')[0]) if i in rows]
                under = num
                headings.append(dict(num=num, ids=ids, label=label(num, title), lean=lean(ids, paren), side=side))
                continue
            m = UNDER.match(l)   # Part II's corollaries of Part I's headings say which heading they lean on
            if m:
                under = m.group(1)
                continue
            m = LEAD.match(l)
            if not m or under is None:
                continue
            name, paren = m.groups()
            first = paren.split(' · ')[0].strip()
            if not (ID.fullmatch(first) or re.fullmatch(r'\d+(\.\d+)+', first) or first == 'no claim id yet'):
                continue   # a statement bullet, not a corollary
            ids = [first] if ID.fullmatch(first) else []
            key = first if ids else next((k for k in SHORT if name.lower().startswith(k)), name)
            cors.append(dict(key=key, ids=ids, label=label(key, name), lean=lean(ids, paren.split(' · ', 1)[-1]),
                             under=under, side=side))
        elif section.startswith('## Limits'):
            cells = [c.strip() for c in l.split('|')]
            if len(cells) > 3 and ID.fullmatch(cells[2] or ''):
                i = cells[2]
                limits.append(dict(id=i, label=label(i, cells[1]), lean=rows[i]['evidence'] == 'proven', side=side))
    return headings, cors, limits


if __name__ == '__main__':
    h, c, lim = read()
    for x in h:
        print(x['side'], 'heading', x['num'], x['ids'], x['lean'], x['label'].replace('\n', ' '))
    for x in c:
        print(x['side'], '  corollary', x['under'], x['key'], x['lean'], x['label'].replace('\n', ' '))
    for x in lim:
        print(x['side'], 'limit', x['id'], x['lean'], x['label'].replace('\n', ' '))
