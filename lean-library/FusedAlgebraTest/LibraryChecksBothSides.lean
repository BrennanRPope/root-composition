/-
  Tests of LibraryChecks: the whole command `#check_both_sides`, run on a small library made up here, with its own tables of
  shared pieces and of files. In it one piece has a quantum and a relativity result that rest on it, and one theorem only looks
  as if it did. SmallLibrary.lean writes, compiles and checks each one. How tests work here: docs/TESTS.md.
-/
import FusedAlgebraTest.SmallLibrary

namespace BothSides

-- Pages 3.1 and 4.2 as files. `quantum` uses the piece straight away, `gravity` only through `step`, and `stranger` not at all.
def library : SmallLibrary.Library := [
  ("Small.Lean_3_1__Piece", "theorem piece (a b : Nat) : a + b = b + a := Nat.add_comm a b\ntheorem quantum (a : Nat) : a + 1 = 1 + a := piece a 1\n"),
  ("Small.Lean_4_2__Gravity", "import Small.Lean_3_1__Piece\ntheorem step (a : Nat) : a + 2 = 2 + a := piece a 2\ntheorem gravity : 5 + 2 = 2 + 5 := step 5\n-- it names the piece in a comment only\ntheorem stranger (a b : Nat) : a * b = b * a := Nat.mul_comm a b\ntheorem idle (a b : Nat) : a * b = b * a := have _unused := piece a b; Nat.mul_comm a b\n")]

def row (piece page quantum relativity : String) : String := "\t".intercalate [piece, page, quantum, "a job", relativity, "a job"]
def files : List String := ["3.1\tgroup\tthe small quantum pages", "4.1+\tgroup\tthe small gravity pages", "3.1\tpiece\tholds the piece", "4.2\trelativity\tserves gravity"]

/-- The check on the small library with these tables passes or fails as it should, and says each of these things. -/
def expect (rows : List String) (files : List String := files) (known : List String := []) (passes : Bool) (says : List String) : IO Unit :=
  let lines (l : List String) : String := "\n".intercalate l ++ "\n"
  SmallLibrary.expect library [("../docs/shared-pieces.tsv", lines ("a header" :: rows)), ("../docs/shared-pieces-files.tsv", lines ("a header" :: files)),
    ("tools/one_sided_known.txt", lines ("# known" :: known))] "#check_both_sides Small" passes says []

-- Both sides rest on the piece, one of them only through another theorem: it passes.
#eval expect [row "piece" "3.1" "quantum" "gravity"] (passes := true) (says := ["1 shared pieces, 1 with"])

-- A side is missing: it fails, on either side.
#eval expect [row "piece" "3.1" "quantum" "-"] (passes := false) (says := ["piece serves one side only: its relativity side is missing"])
#eval expect [row "piece" "3.1" "-" "gravity"] (passes := false) (says := ["piece serves one side only: its quantum side is missing"])

-- A result that doesn't use the piece fails, whatever the table says. The piece doesn't rest on itself, and one result can't stand for both.
#eval expect [row "piece" "3.1" "quantum" "stranger"] (passes := false) (says := ["its relativity result stranger doesn't rest on it"])
#eval expect [row "piece" "3.1" "piece" "gravity"] (passes := false) (says := ["its quantum result piece doesn't rest on it"])
#eval expect [row "piece" "3.1" "quantum" "quantum"] (passes := false) (says := ["one result can't stand for both sides"])
#eval expect [row "piece" "3.1" "quantum" "graviti"] (passes := false) (says := ["graviti is no theorem"])

-- A piece on the list of known one-sided ones is reported and passes, but a named result still has to rest on it.
#eval expect [row "piece" "3.1" "quantum" "-"] (known := ["piece"]) (passes := true) (says := ["1 shared pieces, 0 with", "MISS piece has no relativity side yet"])
#eval expect [row "piece" "3.1" "stranger" "-"] (known := ["piece"]) (passes := false) (says := ["its quantum result stranger doesn't rest on it"])

-- The limit of the check, kept in view: a step that is never used counts, so `idle` passes though it could do without the piece.
#eval expect [row "piece" "3.1" "quantum" "idle"] (passes := true) (says := ["1 shared pieces, 1 with"])

-- A piece on that list may have both sides open.
#eval expect [row "piece" "3.1" "-" "-"] (known := ["piece"]) (passes := true) (says := ["no quantum side yet", "no relativity side yet"])

-- A badly written table fails and says where.
#eval expect [row "piece" "3.1" "quantum" "gravity", row "piece" "3.1" "quantum" "gravity"] (passes := false) (says := ["piece is listed twice"])
#eval expect ["piece\t3.1\tquantum\ta job\tgravity"] (passes := false) (says := ["shared-pieces.tsv: a row needs six cells"])
#eval expect ["piece\t3.1\tquantum\t\tgravity\ta job"] (passes := false) (says := ["say in plain words what its quantum side does"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := files ++ ["5.1\tlink"]) (passes := false) (says := ["shared-pieces-files.tsv: a row needs three cells: [5.1, link]"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := files ++ ["5.1\tlink\tjoins the two"]) (passes := false) (says := ["page 5.1 has no Lean file"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := files.dropLast ++ ["4.2\tbridge\tjoins the two"]) (passes := false) (says := ["page 4.2 is a bridge, which is none of"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := files.dropLast ++ ["4.2\trelativity\t"]) (passes := false) (says := ["say why page 4.2 is a relativity"])

-- Once both sides are filled, it has to come off that list, and so does a piece nobody lists.
#eval expect [row "piece" "3.1" "quantum" "gravity"] (known := ["piece"]) (passes := false) (says := ["take it off tools/one_sided_known.txt"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (known := ["step"]) (passes := false) (says := ["step is on tools/one_sided_known.txt and not in"])

-- No file of the page groups is left out. The plus takes in page 4.2, which comes after 4.1.
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := files.dropLast) (passes := false) (says := ["Lean_4_2__Gravity isn't in docs/shared-pieces-files.tsv"])

-- A file said to hold a piece has one, and a file with a piece says so.
#eval expect [] (passes := false) (says := ["page 3.1 holds a piece, and docs/shared-pieces.tsv has none from it"])
#eval expect [row "piece" "3.1" "quantum" "gravity"] (files := ["3.1\tquantum\tserves one side"]) (passes := false) (says := ["page 3.1 is a quantum, and docs/shared-pieces.tsv has a piece from it"])
#eval expect [row "piece" "3.2" "quantum" "gravity"] (passes := false) (says := ["piece isn't in the Lean file of page 3.2"])

-- Which pages a group holds: its own, those under it and, with a plus, every later one beside it. 4.4.4 comes before 4.4.32.
#guard inGroup "3.3" [3, 3, 4]
#guard inGroup "3.3" [3, 3]
#guard !inGroup "3.3" [3, 30]
#guard !inGroup "3.3" [3]
#guard inGroup "4.4.32+" [4, 4, 40, 1]
#guard inGroup "4.4.32+" [4, 4, 32]
#guard !inGroup "4.4.32+" [4, 4, 4]
#guard !inGroup "4.4.32+" [4, 5, 40]

-- The page code in a file's name.
#guard pageCode `Small.Lean_4_4_38__OneHiddenOrder == some [4, 4, 38]
#guard pageCode `Small.Other == none

end BothSides
