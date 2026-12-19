# Does entropy on the time helix set the dial's slope?

**Tree [4.4.2.14-O](../../../../../docs/TREE.md)** · open · 4 Gravity, spacetime, time › 4.4 The time study

![he1](figures/he1_helix_entropy.png)

**Result.** Two rules pick the same slope with nothing fitted. The operation's helix rescaling (k read as the metric's conformal factor) allows slopes n·√(2/3). An entropy-style horizon rule, trans-Planckian censorship, forbids slopes below 2/√6 = √(2/3). The only slope both allow that still speeds the expansion up is √(2/3) = 0.816. Without the CMB, that is exactly the data's best slope (0.82). With the CMB, it is 2.1 worse than the best slope of 0.55 (about 1.5σ) and 0.85 worse than a plain constant: allowed, but not favoured.

## Does it open a lead?

Yes, a testable one. It predicts w0 = −0.90 and wa = −0.15 with no free number, and Euclid-class data would separate it from a constant at 3 to 5σ (panel B). Two cautions:

- The censorship rule also forbids a plain constant and the data's current best slope. If the data settle below 0.816, the rule is in trouble, not just the pick.
- If this dial rescales ordinary matter's clocks too, it adds a fifth force (γ = 5/7) that Cassini rules out. It would have to be screened near the Sun or couple only to the dark sector.

## The helix picture

Wick-rotating time near the universe's horizon closes it into a circle of length 2π/H. One turn sets the horizon's temperature, H/2π, and its entropy is 8π²/H² (Gibbons and Hawking 1977). As the dial rolls, H falls, the turn lengthens, the horizon cools and its entropy grows. The roll always runs the way horizon entropy grows: since z = 1 it has grown ×3.33, against ×3.25 for a constant.

## Known and new

Known: Gibbons–Hawking temperature and entropy; trans-Planckian censorship (Bedroya and Vafa 2019, arXiv:1909.11063); entropy-based swampland floors (Ooguri, Palti, Shiu and Vafa 2018) give the same kind of floor without a number. New here: the operation's conformal slopes n·√(2/3), whose first rung lands exactly on the censorship floor.

## Checks (7/7)

E1 floor = √(2/3) in 4D; E2 law's n = 1 slope equals it, and n = 2 is too steep to accelerate; E3 the roll raises horizon entropy; E4 the CMB places the pick +2.12 from the best and +0.85 from Λ; E5 SN + BAO alone puts it on the best fit; E6 3.4–5.1σ separation at Euclid precision; E7 γ = 5/7 needs screening.

Files: `checks.py` (`checks_output.txt`, `results.json`, `curves.npz`), `figures.py` → `figures/he1_helix_entropy.png`. `slope_profile.py` (→ `slope_profile.json`) profiles the slope with the CMB; it uses `../4_4_2_10__cmb-test/fits.py`, and `checks.py` also reads `../4_4_2_10__cmb-test/fits.json`.
