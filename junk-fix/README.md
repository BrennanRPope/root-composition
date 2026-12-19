**Tree [9.1.7-W](../docs/TREE.md)** · working · 9 Tools, maps, reviews › 9.1 Lean library and Mathlib

# JunkFix: an opt-in Lean linter that counts junk values and writes the fix

JunkFix warns when a theorem's statement can reach a junk value, such as `Real.log 0 = 0` or
`x / 0 = 0`, says how many it can reach, and writes the exact hypotheses that rule them out. Each
fix comes three ways: a "Try this" quick fix in the editor, a line of JSON a script can apply, and
a small command that applies every fix and checks the file again. It is off unless you turn it on,
and it only ever warns.

It is its own Lake package with no Mathlib dependency, so any project can use it without the rest
of this repository.

![Real.log, division and Real.sqrt, with the value Mathlib returns where each has no answer](docs/junk-values.svg)

*Drawn by [docs/junk_values_picture.py](docs/junk_values_picture.py).*

## Junk values in one minute

**What they are.** In Lean every function must return something for every input. So Mathlib
defines `1 / 0 = 0`, `Real.log 0 = 0`, `Real.sqrt (-4) = 0`, and on the natural numbers
`2 - 5 = 0`. These answers are called junk values: nobody means them, they are just what the
function returns where mathematics has no answer.

**Why Mathlib chose them.** A total function is much easier to work with than one that asks for a
proof at every use: `simp` and `ring` can rewrite `a / b` freely, and the side conditions only
appear in the few lemmas that need them (`div_mul_cancel₀` asks for `b ≠ 0`; `add_div` asks for
nothing). Kevin Buzzard's 2020 note "Division by zero in type theory: a FAQ" on the Xena blog
explains the choice. Nothing false becomes provable: a theorem that only holds away from zero still
has to carry that hypothesis to be proved.

**The catch.** A *statement* can quietly depend on the junk value. `theorem t (x : ℝ) : Real.log x ≤ x - 1`
looks like the textbook fact, but it also says something about `x = 0` and `x < 0`, where the
textbook says nothing. Usually that is harmless. Sometimes the statement is only true because of
the junk value, and then it doesn't mean what a reader thinks it means. The maintainer called this a code
smell, the way a possible null reference is in C#.

**How other systems handle undefined inputs.**

| System | What `1 / 0` does | Cost |
|---|---|---|
| Lean + Mathlib, Isabelle/HOL, HOL Light, Coq's standard reals | returns some value (often 0) | statements can reach junk silently |
| PVS | division takes a nonzero type; each use creates a proof obligation (a TCC) | obligations everywhere |
| ACL2 | functions carry *guards*; guard verification proves every call stays inside them | separate verification step |
| Agda, Idris, dependent-type style in Lean | the function asks for a proof argument (`(x : ℝ) → x ≠ 0 → ℝ`) | every caller passes a proof |
| C# 8 nullable references | values can be null; the compiler *warns* where a null can reach a dereference and suggests the fix | warnings only, opt-in |

JunkFix copies the C# idea onto Lean: keep Mathlib's total functions, and have the compiler point
at the statements that can reach a junk value, with the fix written out.

## What the linter does

Turn it on in a file (after `import JunkFix`) or a whole project:

```lean
set_option linter.junkFix true
```

```toml
# lakefile.toml
[leanOptions]
weak.linter.junkFix = true
```

For each theorem it walks the statement (not the proof). Every place that can return a junk value
has a guard: `b ≠ 0` for `a / b`, `0 < x` for `Real.log x`, `b ≤ a` for `a - b` on ℕ. The guard is
settled when a hypothesis already gives it (`0 < x` settles `x ≠ 0`), when an `if`, an `∧` or a
`∑ i ∈ s` around the use gives it, when the term is a positive numeral, or when one of a few quick
tactics proves it (`assumption | omega | positivity | norm_num | fun_prop` by default). Whatever is
left is reported:

```
warning: `sub_le'` can reach 1 junk value:
[JF04] `a - b`: a - b = 0 when a < b
Fix: add (hba : b ≤ a := by omega) after the last binder.
junkfix:{"tool":"junkfix","v":1,"decl":"sub_le'",...}
```

and the editor offers **Try this: Junk-free signature: (a b : Nat) (hba : b ≤ a := by omega)**.

**Fixes that stay mostly out of sight.** By default (`linter.junkFix.style = "auto"`) a new
hypothesis is written as an auto-parameter, `(hx : 0 < x := by positivity)`. Callers that apply
the theorem directly don't pass the proof: Lean runs the tactic for them, the way reference counting
works behind the scenes. Set the style to `"plain"` for `(hx : 0 < x)`. The fix only uses `:= by`
when the tactic exists in the file's environment.

## The fix format (for scripts)

Every warning ends with one line that starts `junkfix:` followed by a JSON object, so the fix needs
no reading of English. Lean prints messages as JSON with `lean --json`, and the line sits inside the
message's `data`. One object per theorem, version `v` 1:

| Field | Meaning |
|---|---|
| `tool`, `v` | `"junkfix"`, `1` |
| `decl` | the theorem's name |
| `at` | `{line, col}` of the name (line from 1, column from 0, in characters) |
| `count` | junk values the statement can reach |
| `sites` | one per use: `code` (JF01 to JF20), `kind`, `use` (the term as printed), `convention`, `missing` (guards not settled), `fixable`, `manual` (advice when no hypothesis fixes it, else null) |
| `edits` | `{line, col, insert}`: insert the text at that position; at most one edit per theorem, after the last binder |
| `hypotheses` | hypotheses the fix adds |
| `inner` | guards on variables bound inside the statement (`∀ m, …`), which get no automatic edit |
| `chars`, `sigChars` | characters the fix adds, and the length of the statement from the name to the end of its type |

Positions refer to the file as Lean read it. To apply: sort the edits by position, last first,
drop exact duplicates, and insert each one. That is all [tools/junkfix.py](tools/junkfix.py) does.

## The fix command

```
python3 junk-fix/tools/junkfix.py --project PATH --inject FILE.lean ...          # report
python3 junk-fix/tools/junkfix.py --project PATH --inject --apply FILE.lean ...  # fix, then check again
```

`--project` is the Lean project the files belong to (the script runs `lake env lean` there and adds
JunkFix's build folder to `LEAN_PATH`, so the project needs no change). `--inject` checks a file that
doesn't import JunkFix, on a temporary copy, with no line moved. `--jsonl out.jsonl` saves every
finding. `--style plain` changes how hypotheses are written. `--build` (with `--apply`) then runs
`lake build` on the whole project, because a new hypothesis can break proofs in other files that
use the theorem. The exit code is 0 when no fixable
warning is left and nothing new fails. Build JunkFix once first (`lake build` in this folder), with
the same Lean version as the project.

The end-to-end run on a small core-Lean file (Dec 9, 2026): 4 theorems flagged, 5 junk values
(JF01 twice, JF04 twice, JF11 once), 4 edits inserted, then 0 warnings and 0 errors on the second
check. The diff it made:

```diff
-theorem sub_le' (a b : Nat) : a - b ≤ a := Nat.sub_le a b
+theorem sub_le' (a b : Nat) (hba : b ≤ a := by omega) : a - b ≤ a := Nat.sub_le a b
-theorem two (a b c : Nat) : (a - b) / c ≤ a := ...
+theorem two (a b c : Nat) (hc : c ≠ 0 := by omega) (hba : b ≤ a := by omega) : (a - b) / c ≤ a := ...
```

## Warning codes

| Code | Junk value | Mathlib's convention | Guard the fix adds |
|---|---|---|---|
| JF01 | division by zero | `x / 0 = 0` | `b ≠ 0` |
| JF02 | inverse of zero | `0⁻¹ = 0` | `x ≠ 0` |
| JF03 | remainder by zero | `x % 0 = x` | `b ≠ 0` |
| JF04 | truncated subtraction (ℕ, ℝ≥0, ℝ≥0∞) | `a - b = 0` when `a < b` | `b ≤ a` |
| JF05 | `Real.log` outside (0, ∞) | `Real.log 0 = 0`, `Real.log (-x) = Real.log x` | `0 < x` |
| JF06 | `Real.sqrt` of a negative | `Real.sqrt x = 0` when `x < 0` | `0 ≤ x` |
| JF07 | real power of a negative base | uses `Real.cos (y * π)` | `0 ≤ x` |
| JF08 | `Real.arcsin`, `Real.arccos` outside [-1, 1] | the input is clamped | `-1 ≤ x`, `x ≤ 1` |
| JF09 | `Real.tan` where cos is 0 | `Real.tan x = 0` | `Real.cos x ≠ 0` |
| JF10 | `Int.toNat` of a negative | `Int.toNat n = 0` | `0 ≤ n` |
| JF11 | `Nat.pred 0` | `Nat.pred 0 = 0` | `n ≠ 0` |
| JF12 | `deriv`, `fderiv` where not differentiable | the derivative is 0 | `DifferentiableAt` |
| JF13 | integral of a non-integrable function | the integral is 0 | `Integrable f μ` |
| JF14 | `tsum` of a non-summable series | the sum is 0 | `Summable f` |
| JF15 | `sSup`, `sInf` on ℝ of an empty or unbounded set | the value is 0 | `s.Nonempty`, `BddAbove s` / `BddBelow s` |
| JF16 | `riemannZeta` at 1 | a finite constant | `s ≠ 1` |
| JF17 | `Polynomial.natDegree 0` | `natDegree 0 = 0` | `p ≠ 0` |
| JF18 | `Complex.log`, `Complex.arg` at 0 | the value is 0 | `z ≠ 0` |
| JF19 | `xs[i]!`, `head!`, `getLast!`, `get!` | the value is `default` | none: advice to use the `?` or proof-carrying form |
| JF20 | `Real.logb` | built from `Real.log`'s junk values | `0 < b`, `b ≠ 1`, `0 < x` |

The Mathlib rows (JF05 to JF09, JF12 to JF18, JF20) switch on by name, so the package itself needs
no Mathlib.

## Options

| Option | Default | What it does |
|---|---|---|
| `linter.junkFix` | `false` | turns the linter on |
| `linter.junkFix.style` | `"auto"` | `auto` writes `(h : P := by tactic)`, `plain` writes `(h : P)` |
| `linter.junkFix.defs` | `false` | also checks definitions, not only theorems |
| `linter.junkFix.discharge` | `true` | tries tactics on a guard before reporting it |
| `linter.junkFix.tactics` | `"assumption \| omega \| positivity \| norm_num \| fun_prop"` | the tactics tried, in order |
| `linter.junkFix.heartbeats` | `20000` | budget (thousands) for each tactic try |

## How much verbosity going junk-free costs

Run on this repository's Lean code and on Reality Check's core files (Dec 9, 2026; report only,
nothing changed in the repos):

| Code base | Theorems | Flagged | Junk values reached | Hypotheses the fix adds | Characters added vs statement length |
|---|---|---|---|---|---|
| [lean-library](../lean-library/) (core Lean) | 5,143 | 167 (3.2%) | 252 | 190 (1.1 per flagged theorem; 10 more inside statements) | 5,350 vs 17,188 (31%) |
| [lean-library-mathlib](../lean-library-mathlib/) (FusedAlgebra, MathlibCandidates, ProofComplexity) | 1,714 | 52 (3.0%) | 79 | 57 (1.1 per flagged theorem, all auto-parameters; 3 more inside statements) | 2,471 vs 5,611 (44%) |
| Reality Check, core layer (`RealityCheck/`, Lean 4.36.0) | 186 | 5 (2.7%) | 12 | 8 (1.6 per flagged theorem) | 183 vs 481 (38%) |

Almost all the junk is division (JF01): 209 of the 252 uses in lean-library, 51 of 79 in
lean-library-mathlib, all 12 in Reality Check. Truncated subtraction on ℕ is next (25 in lean-library, 15 in lean-library-mathlib).

So going junk-free costs about one hypothesis per flagged theorem, and most theorems need none.
The real cost shows up later, in the proofs that use a theorem: applying all 159 lean-library fixes
at once and rebuilding broke 12 of its files (46 errors), because existing proofs that call those
theorems now have to supply the new hypothesis, and `rw`/`simp` leave it as a side goal. Most new
hypotheses in core Lean are plain ones (165 of 190), since `positivity` needs Mathlib; with Mathlib
more of them become auto-parameters that callers don't see. That helps but doesn't end it: all 57
lean-library-mathlib hypotheses came out as auto-parameters, and applying those 49 edits still broke
5 files (19 errors), mostly where the caller's own context can't prove the guard (8 "could not
synthesize default value", 4 `omega` failures, 4 `field_simp` nonzeroness failures). The fix is cheapest when written with
a new theorem, not retrofitted onto an old one.

## Prior work

Two linters already look for junk values, and JunkFix is not the first. It was written to do one
different thing: hand back the fix, ready to apply.

- **JunkLinter** (`linter.junkValue`, Fred Rajasekaran, Apache-2.0,
  github.com/junk-values/junk-value-linter). Guard-aware, with a registry of 1,056 junk-value
  declarations from Lean core and Mathlib and hand-checked guard tables per Lean version. Much wider
  coverage than JunkFix's 20 codes. It warns; it doesn't write a fix or a machine-readable edit.
- **convention-trap** (github.com/lean-toolchain/convention-trap). Looks at theorem statements like
  JunkFix and goes further in judging them: it hides uses where the statement stays true at the
  junk value ("benign"), finds concrete counterexamples ("witnesses"), and refutes unproved
  statements by trying small values. On by default once imported. It doesn't write a fix either.

JunkFix's code is its own, written for this repository: the two projects above were read for
comparison and credit, and none of their code is used.

What JunkFix adds: a count per theorem; one fix per theorem written as exact hypotheses after the
last binder, preferring auto-parameters so callers don't see them; the same fix as a "Try this"
quick fix, as JSON lines with exact positions, and as a command that applies them all and checks
again; and a measure of how many hypotheses and characters going junk-free adds. Pick whichever
suits you: JunkLinter for breadth, convention-trap for telling harmless junk from harmful, JunkFix
for the fix.

## Limits (kept, including what didn't work)

- **It doesn't tell harmless from harmful.** `a - b ≤ a` is true even when `a < b`, and JunkFix
  still flags it. The fix is then an unused hypothesis. convention-trap's benign check does this
  part; JunkFix doesn't.
- **Variables bound inside the statement get no edit.** For `∀ m, m - n ≤ m` the guard needs `m`,
  which only exists inside the `∀`; the warning lists it under "inner" and leaves the edit to you.
- **Auto-parameters hide the proof only at direct uses.** `exact t x` fills it in; `rw [t]` and
  `simp [t]` leave the guard as a side goal.
- **Division and inverse are flagged on any type with a zero**, including `ℝ≥0∞`, where `1 / 0 = ⊤`
  is not junk in the usual sense. Expect some noise there.
- **Retrofitting ripples into callers.** The fix command checks the file it changed, and with
  `--build` the whole project, but it doesn't repair the callers. On lean-library, applying every
  fix broke 12 files (see above).
- **Some guards are true but not proved by the quick tactics.** In Reality Check, `D * D + 1 ≠ 0`
  over ℚ is always true, but core Lean has no `positivity`, so it is reported; and
  `geo x k - 1 ≠ 0` follows from a lemma the tactics don't know.
- **Variables from `variable (x : ℚ)` count as inner.** The fix only edits the theorem's own
  binders, so a guard on a section variable is listed, not inserted.
- **20 codes, not 1,056.** It knows the common cases only.
- **The quick tactics can miss.** A guard that needs `linarith` or a lemma is reported even when it
  is provable; add the tactic to `linter.junkFix.tactics` if you want it tried.

## Assumptions

- The linter reads elaborated statements; it relies on Lean's elaborator and on the declarations it
  matches by name (Mathlib's `Real.log` and so on) keeping their argument order. A renamed or
  reshuffled Mathlib declaration is silently missed, not misreported.
- A guard counts as settled when a listed tactic proves it within the heartbeat budget; nothing
  about this is proved in Lean. The fix command checks its own work by running Lean again.
- Built and tested on Lean `v4.37.0-rc1` (this repo) and `v4.36.0` (Reality Check), with no change to the code.

## Known vs new

- Junk values, Mathlib's reasons for them, PVS's TCCs, ACL2's guards and C#'s nullable warnings are
  all known (sources above).
- Linting for junk values is known: JunkLinter and convention-trap came first.
- New here, as far as we know: writing the fix (auto-parameter hypotheses after the last binder),
  offering it as a Lean "Try this" quick fix and as positioned JSON edits, the apply-and-recheck
  command, and the verbosity count. This is tooling, not mathematics, and has nothing to do with
  the operation in [docs/AXIOMS.md](../docs/AXIOMS.md).

## License

Apache 2.0, the same as this repository and Mathlib: see [LICENSE](LICENSE).

## Files

The Lean files keep Lake-style names (`JunkFix/Rules.lean`), not the repo's `Lean_<code>__` names,
because other projects import them as `JunkFix`; the Mathlib builds make the same exception.

- `JunkFix/Rules.lean`: the 20 codes and their guards.
- `JunkFix/Analyze.lean`: walks a statement, settles guards, plans the fix.
- `JunkFix/Linter.lean`: the options, the warning, the JSON line and the "Try this".
- `JunkFixTest/Core.lean` and `Core_output.txt`: core-Lean test cases and the report they give.
- `test-mathlib/Sample.lean`: Mathlib test cases, run against [lean-library-mathlib](../lean-library-mathlib/).
- `tools/junkfix.py`: the fix command.
- `docs/junk_values_picture.py` and `docs/junk-values.svg`: the picture.
