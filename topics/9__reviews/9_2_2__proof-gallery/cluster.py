"""cluster.py: group the proofs by shape alone, name each group by its geometry,
place each group on the rung sheet, and find cross-field twins.

Shape of a proof = (body, frame, moves):
  body   from the statement's dimension (degree.py): point, rod, rectangle, box,
         hyperbox (4 to 9 sides) or a cube of any size
  frame  how the two pictures meet: same, inside, mismatch, tiles, witness, both ways
  moves  the engine moves read off the proof's own text (features.py, full weight)
Group = body + the proof's leading action, the first move present in a fixed
order (squash, dial, flatten, regroup, swap, explode, collapse, repeat; else plain).
Groups under 4 proofs are pooled by action; the field never enters.
Height on the rung sheet (s = 0 addition, 1 circle operation, 2 fused exponent, 3 and up
the towers) comes from the highest operation the statement uses.
Output: gallery.json
"""
import json, re, pathlib
from collections import Counter, defaultdict

HERE = pathlib.Path(__file__).resolve().parent
F = json.load(open(HERE / "features.json"))

ACTIONS = ["squash", "dial", "flatten", "regroup", "swap", "explode", "collapse", "repeat", "measure", "tally"]
SHAPE_MOVES = ACTIONS + ["lift", "multadd", "extrude"]

FIELD = {
    "FusedAlgebra.Lean_0_1__Base": ("Foundation", "foundation"),
    "FusedAlgebra.Lean_0_2_1__Rungs": ("Rung ladder", "foundation"),
    "FusedAlgebra.Lean_0_1_2__Cube": ("Circle-operation cube", "foundation"),
    "FusedAlgebra.Topics.Lean_0_3_3__ClosingRate": ("Closing rates", "economy and society"),
    "FusedAlgebra.Topics.Lean_8_4_5__Consensus": ("Distributed consensus", "computing and information"),
    "CausalComposition.Topics.Lean_5_5_3__DarkSector": ("Dark matter (MOND)", "physics"),
    "CausalComposition.Topics.Lean_8_5_2__DataCenter": ("Data-center energy", "computing and information"),
    "FusedAlgebra.Topics.Lean_0_3_1__E": ("The number e", "numbers and infinity"),
    "FusedAlgebra.Topics.Lean_8_4_1__Finance": ("Finance", "economy and society"),
    "FusedAlgebra.Topics.Lean_0_2_2__FractionalRungs": ("Fractional rungs and solitons", "physics"),
    "FusedAlgebra.Topics.Lean_0_3_3__FusedConstants": ("Fused constants", "foundation"),
    "FusedAlgebra.Topics.Lean_0_3_6__Infinities": ("Infinities", "numbers and infinity"),
    "FusedAlgebra.Topics.Lean_7_5_4__InformationTheory": ("Information theory", "computing and information"),
    "FusedAlgebra.Topics.Lean_6_2_2__NavierStokes": ("Fluids (Navier–Stokes)", "physics"),
    "CausalComposition.Topics.Lean_3_5_1__QuantumNoise": ("Quantum noise", "physics"),
    "FusedAlgebra.Topics.Lean_8_4_3__Rulecraft": ("Rulecraft society model", "economy and society"),
    "FusedAlgebra.Topics.Toric.Lean_2_1_1__ToricCharts": ("Toric geometry", "geometry and topology"),
    "FusedAlgebra.Topics.Toric.Lean_2_1_1__ProjectivePlane": ("Projective plane", "geometry and topology"),
    "FusedAlgebra.Topics.Topology.Lean_7_3_1__CubeProofs": ("Primes on the cube", "numbers and infinity"),
    "FusedAlgebra.Topics.Topology.Lean_7_3_1__KummerWilson": ("Kummer and Wilson", "numbers and infinity"),
    "FusedAlgebra.Topics.Topology.Lean_7_3_1__HopfInvariantOne": ("Hopf invariant one", "geometry and topology"),
    "FusedAlgebra.Foundations.MultAddRing": ("Circle-operation ring axioms", "foundation"),
    "FusedAlgebra.Foundations.Lean_0_1_1__Independence": ("Axiom independence", "foundation"),
    "FusedAlgebra.Foundations.Lean_0_1_1__FusedPeano": ("Fused Peano arithmetic", "foundation"),
    "FusedAlgebra.Topics.Lean_7_1_1__AbstractAlgebra": ("Abstract algebra", "algebra"),
    "FusedAlgebra.Topics.Lean_7_1_2__LinearAlgebra": ("Linear algebra", "algebra"),
    "FusedAlgebra.Topics.Lean_7_2_1__Calculus": ("Calculus", "analysis"),
    "FusedAlgebra.Topics.Lean_0_3_2__Pi": ("The number pi", "numbers and infinity"),
    "FusedAlgebra.Topics.Lean_7_2_8__Statistics": ("Statistics", "economy and society"),
    "CausalComposition.Topics.Lean_5_2_1__Thermodynamics": ("Thermodynamics", "physics"),
    "CausalComposition.Topics.Lean_3_5_2__EntropyNoise": ("Entropy and noise", "computing and information"),
    "FusedAlgebra.Topics.Lean_7_4_2__Elliptic": ("Elliptic curves", "numbers and infinity"),
    "FusedAlgebra.Topics.Lean_7_4_2__EllipticS3": ("Elliptic curves on S3", "numbers and infinity"),
    "FusedAlgebra.Topics.Lean_0_4_1__Landscape": ("Laws landscape", "foundation"),
    "FusedAlgebra.Topics.Lean_0_2_3__RungShape": ("Rung shape", "foundation"),
    "FusedAlgebra.Topics.Lean_0_4_2__NumberPlane": ("Number plane", "geometry and topology"),
    "FusedAlgebra.Topics.Lean_0_4_2__GeometryTrig": ("Geometry and trigonometry", "geometry and topology"),
    "CausalComposition.Topics.Lean_0_4_2__EarlyScience": ("Early science laws", "physics"),
    "FusedAlgebra.Topics.Lean_6_2_3__NSContinuum": ("Fluids across dimensions", "physics"),
    "FusedAlgebra.Topics.Lean_0_1_7__JetFields": ("Jet fields", "physics"),
    "FusedAlgebra.Topics.Lean_0_1_6__OsgoodInverse": ("Osgood inverse", "analysis"),
    "FusedAlgebra.Topics.Lean_7_1_2__DialSweep": ("Dial sweep (matrices)", "algebra"),
    "FusedAlgebra.Topics.QAcross.Lean_7_4_4__QDial": ("The q dial", "numbers and infinity"),
    "FusedAlgebra.Topics.QAcross.Lean_7_4_4__Knots": ("Knots (q across)", "geometry and topology"),
    "FusedAlgebra.Topics.QAcross.Lean_7_4_4__Partitions": ("Partitions (q across)", "numbers and infinity"),
    "FusedAlgebra.Topics.QAcross.Lean_7_4_4__QCounting": ("q counting", "numbers and infinity"),
    "FusedAlgebra.Topics.Fermat.Lean_6_5_1__Fermat4": ("Fermat n = 4", "numbers and infinity"),
    "FusedAlgebra.Topics.Fermat.Lean_6_5_1__Fermat3": ("Fermat n = 3", "numbers and infinity"),
    "FusedAlgebra.Topics.Fermat.Lean_6_5_1__FreyPieces": ("Frey curve pieces", "numbers and infinity"),
    "FusedAlgebra.Topics.Fermat.Lean_6_5_1__FermatRoute": ("Fermat route", "numbers and infinity"),
}

def body(d, lean_sides=None):
    if d is None:
        # fall back on the engine Reader's picture of the statement (largest box)
        if lean_sides is None: return "unclear"
        d = lean_sides
    if d >= 99: return "cube"
    if d >= 4: return "hyper"
    return ["point", "rod", "rect", "box"][d]

BODY_NAME = {"point": "Point", "rod": "Rod", "rect": "Rectangle", "box": "Box",
             "hyper": "Hyperbox", "cube": "Cube of any size", "unclear": "Unread shape", "mixed": "Mixed sizes"}
ACTION_NAME = {
    "plain": "read straight off", "squash": "squashed onto the hyperbola", "dial": "with a dialed corner",
    "flatten": "flattened, area to length", "regroup": "cut two ways", "swap": "flipped on its diagonal",
    "explode": "broken into corner pieces", "collapse": "with a side shrunk to nothing",
    "repeat": "stacked layer on layer", "measure": "measured rod against rod",
    "tally": "counted cell by cell",
}
ACTION_SENT = {
    "plain": "The proof only reads the picture: no re-cut, flip, squash or dial is needed.",
    "squash": "A rod is rescaled to 1/(1+a), so a rectangle of area exactly 1 sits on the hyperbola xy = 1 (inverses, division, the wall at −1).",
    "dial": "The corner piece is weighted by k, so it shrinks, grows or flips sign (the a + b + k·ab family, solitons).",
    "flatten": "Area becomes length: a product turns into a sum of exponents, logs, digit sums or carries.",
    "regroup": "The same box is cut as slabs one way and as columns the other (associativity, appending lists).",
    "swap": "The picture is reflected across its diagonal, so the same pieces come in another order.",
    "explode": "The box is pulled apart into its 2ⁿ corner pieces and they are counted by layer (Pascal, factorials, corner sums).",
    "collapse": "A side of length 0 (or a factor of 1) flattens a whole dimension away.",
    "repeat": "One layer is laid down again and again (induction): the shape grows a slice at a time.",
    "measure": "Rods are laid side by side and compared by length (linear arithmetic: omega, linarith, order facts).",
    "tally": "The picture has fixed numbers, and the cells are counted one by one (decide).",
}
FRAME_NAME = {"same": "the two pictures are the same", "inside": "one picture fits inside the other",
              "mismatch": "the pictures cannot match", "tiles": "the picture tiles evenly",
              "witness": "a piece is found that fits", "both_ways": "each picture holds the other"}

def rung_height(f):
    """highest operation in the statement, on the sheet's scale"""
    st = f["statement"]
    if re.search(r"\bfpent\b|\bpent\b|\bH\b", st): return 4
    if re.search(r"\bftet\b|\btet\b", st): return 3
    d = f["dim"]
    if d == 0:                                   # numbers only: the operation used sets the rung
        if re.search(r"\bfexp\b|\^|\bpw\b|\bwpow\b", st): return 2
        if re.search(r"\bmultAdd\b|\bwAdd\b|\*", st): return 1
        return 0
    if d is None: return 1
    if f["moves"].get("flatten", 0) >= 1: return -1 if d <= 1 else 0
    if d >= 99: return 2
    if d >= 2: return 1
    return 0

def ambiguity(f, own, kown):
    why = []
    if f["dim"] is None and not f.get("lean_sides"): why.append("its statement could not be read, so its size is a guess")
    if not own and not kown: why.append("no move shows in its own text or in its compiled proof term, so only the statement gives its shape")
    if not f["moves"] and f["dim"] is not None and f["dim"] <= 1 and f["frame"] in ("tiles", "witness", "both_ways"):
        why.append("it is about chart or divisibility logic more than about a circle-operation picture")
    return why

def main():
    rows = []
    for f in F:
        own = [m for m in ACTIONS if f["moves"].get(m, 0) >= 1]
        km = f.get("term_moves", {})
        kown = [m for m in ACTIONS if km.get(m, 0) >= 1]
        allm = sorted(m for m in SHAPE_MOVES if f["moves"].get(m, 0) >= 1)
        kall = sorted(m for m in SHAPE_MOVES if km.get(m, 0) >= 1)
        # lead: the proof's own words first; when it names no move (grind, omega, simp),
        # the compiled proof term says what the automatic step did
        if own: lead, src = own[0], "text"
        elif kown: lead, src = kown[0], "term"
        else: lead, src = "plain", "none"
        fld, grp = FIELD[f["module"]]
        rows.append(dict(name=f["name"], short=f["name"].split(".")[-1], module=f["module"], field=fld, group=grp,
                         line=f["line"], doc=f["doc"], statement=f["statement"], body=body(f["dim"], f.get("lean_sides")),
                         dim=f["dim"], frame=f["frame"], moves=allm, kmoves=kall, lead=lead, lead_src=src,
                         lean_sides=f.get("lean_sides"), lean_marks=f.get("lean_marks", []),
                         touched=sorted(m for m, v in f["moves"].items() if v == 0.5),
                         height=rung_height(f), ambiguous=ambiguity(f, own, kown)))
    # ---- groups
    key = lambda r: (r["body"], r["lead"])
    cnt = Counter(key(r) for r in rows)
    for r in rows:
        r["cluster"] = key(r) if cnt[key(r)] >= 4 else ("mixed", r["lead"])
    cnt2 = Counter(r["cluster"] for r in rows)
    for r in rows:
        if cnt2[r["cluster"]] < 3:
            r["cluster"] = ("mixed", "odd")
    groups = defaultdict(list)
    for r in rows: groups[r["cluster"]].append(r)
    border = ["point", "rod", "rect", "box", "hyper", "cube", "mixed", "unclear"]
    aorder = ["plain"] + ACTIONS + ["odd"]
    out_groups = []
    for (b, a), members in sorted(groups.items(), key=lambda kv: (aorder.index(kv[0][1]), border.index(kv[0][0]))):
        members.sort(key=lambda r: (r["frame"], r["moves"], r["field"], r["short"]))
        hs = sorted(r["height"] for r in members)
        if a == "odd":
            name = "Odd ones out"; sent = "Shapes that occur fewer than three times in the library, kept together so they are not forced into a group they do not fit."
        else:
            name = f"{BODY_NAME[b]}, {ACTION_NAME[a]}" if b != "mixed" else f"{ACTION_NAME[a].capitalize()}, small sizes"
            sent = ACTION_SENT[a]
        fields = Counter(r["field"] for r in members)
        fr = Counter(r["frame"] for r in members)
        out_groups.append(dict(id=f"{b}-{a}", body=b, action=a, name=name, sentence=sent, count=len(members),
                               height=hs[len(hs) // 2], fields=fields.most_common(), frames=fr.most_common(),
                               ngroups=len({r["group"] for r in members}),
                               members=[r["name"] for r in members]))
    for r in rows: r["cluster"] = f"{r['cluster'][0]}-{r['cluster'][1]}"
    # ---- twins: identical full shape, different broad fields (foundation left out)
    sig = lambda r: (r["body"], r["frame"], tuple(sorted(set(r["moves"]) | set(r["kmoves"]))))
    by = defaultdict(list)
    for r in rows: by[sig(r)].append(r)
    twins = []
    for s, members in by.items():
        if len(s[2]) < 2: continue                     # need a specific shape, not a bare one
        ext = [r for r in members if r["group"] != "foundation" and not r["ambiguous"]]
        grps = defaultdict(list)
        for r in ext: grps[r["group"]].append(r)
        if len(grps) < 2: continue
        picks = [sorted(v, key=lambda r: (len(r["statement"]), r["short"]))[0] for k, v in sorted(grps.items())]
        twins.append(dict(signature=dict(body=s[0], frame=s[1], moves=list(s[2])), size=len(members),
                          ngroups=len(grps), picks=[p["name"] for p in picks]))
    twins.sort(key=lambda t: (-t["ngroups"], -len(t["signature"]["moves"]), t["size"]))
    data = dict(proofs=rows, groups=out_groups, twins=twins[:12],
                stats=dict(total=len(rows), groups=len(out_groups),
                           ambiguous=sum(1 for r in rows if r["ambiguous"]),
                           unclear=sum(1 for r in rows if r["body"] == "unclear"),
                           text_none=sum(1 for r in rows if not r["moves"]),
                           all_none=sum(1 for r in rows if not r["moves"] and not r["kmoves"]),
                           plain=sum(1 for r in rows if r["lead"] == "plain"),
                           from_term=sum(1 for r in rows if r["lead_src"] == "term"),
                           shapes=len(by)))
    json.dump(data, open(HERE / "gallery.json", "w"), indent=1, ensure_ascii=False)
    print(data["stats"])
    for g in out_groups:
        print(f'{g["count"]:4d} s={g["height"]:2d} {g["ngroups"]}grp  {g["name"]}   {g["fields"][:3]}')
    print("--- twins")
    for t in twins[:12]:
        print(t["signature"], t["size"], [n.split(".")[-1] for n in t["picks"]])

if __name__ == "__main__":
    main()
