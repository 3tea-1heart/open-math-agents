-- corrects: mo-377343
import Mathlib

/-!
# Minesweeper as a linear algebra problem

Source: https://mathoverflow.net/questions/377343
Credit: @yhay81

The source writes a Minesweeper position as a linear system in 0/1 variables, one variable for each
unknown square, brings the augmented matrix to reduced row echelon form, and applies two rules to
each row. (1) If the total (RHS) is not zero and equals the sum of the positive (or of the negative)
numbers in the row, the corresponding variables are all 1. (2) If the total is zero and there are
only positive (or only negative) numbers, the corresponding variables are all 0. It reports that
this seems to solve all checked cases with a single solution, and asks: are there other logical
cases I am missing that can yield more information?

The statement below answers yes. There is a Minesweeper position whose numbers admit exactly one
placement of mines, so that every unknown square is determined, while neither rule applies to any
row of the reduced row echelon form, whatever the order in which the unknowns are listed.

A witness is the 3 by 4 board with the rows `1 * ? 1`, `? 2 2 *`, `* 1 ? 1`, where the digits are
opened squares, `*` is an unopened mine and `?` is an unopened safe square. Its six unknowns
form one connected set. With the unknowns in reading order, the last nonzero row of its reduced form
reads `y + 2 z = 1`. This forces `z = 0` and `y = 1`, but the total 1 is not the sum 3 of the
positive numbers.

The former edition states that the two rules are correct, which the source does not ask.

In an answer the asker (Alan Swindells) adds to rule (1) that the variables of the other sign are
then 0, and believes that this solves all solvable cases. The condition of the rule is unchanged, so
`RuleApplies` covers this version too. The answer by antonio says that more can be done, using proof
by contradiction, and gives no example.

Conventions. Every square that is not opened is an unknown. The total number of mines, which the
source does not mention, is not used. A row without nonzero coefficients gives no information, and
rule (2) is not counted as applying to it. The last conjunct of `main` records that a reduced form as
described exists.

Not treated: the second question of the source, whether there is a better way of analysing the
matrix (e.g., Binary Integer Programming).
-/

namespace OMA.S_mo_377343_c2

/-- The squares of a board with `h` rows and `w` columns. -/
abbrev Square (h w : ℕ) : Type := Fin h × Fin w

/-- Two different squares touch if they share an edge or a corner. -/
abbrev Touches {h w : ℕ} (p q : Square h w) : Prop :=
  p ≠ q ∧ |((p.1 : ℕ) : ℤ) - ((q.1 : ℕ) : ℤ)| ≤ 1 ∧ |((p.2 : ℕ) : ℤ) - ((q.2 : ℕ) : ℤ)| ≤ 1

/-- A Minesweeper position: the mines, and the squares opened so far, none of which is a mine. -/
structure Position (h w : ℕ) where
  mines : Finset (Square h w)
  opened : Finset (Square h w)
  safe : Disjoint opened mines

/-- The number shown on a square: how many mines touch it. -/
def Position.number {h w : ℕ} (P : Position h w) (p : Square h w) : ℕ :=
  (P.mines.filter (fun q => Touches p q)).card

/-- The unknown squares: those that are not opened. -/
abbrev Position.Unknown {h w : ℕ} (P : Position h w) : Type := {q : Square h w // q ∉ P.opened}

/-- `x` is a 0/1 assignment (1 for a mine) that agrees with the number on every opened square. -/
def Position.IsSolution {h w : ℕ} (P : Position h w) (x : P.Unknown → ℚ) : Prop :=
  (∀ q, x q = 0 ∨ x q = 1) ∧
    ∀ p ∈ P.opened, ∑ q : P.Unknown, (if Touches p q.1 then x q else 0) = (P.number p : ℚ)

/-- The augmented matrix of the position, for a listing `u` of the opened squares (the equations)
and a listing `v` of the unknown squares (the variables). The last column is the RHS. -/
def Position.augmented {h w : ℕ} (P : Position h w) {k n : ℕ}
    (u : Fin k ≃ {p : Square h w // p ∈ P.opened}) (v : Fin n ≃ P.Unknown) :
    Matrix (Fin k) (Fin (n + 1)) ℚ :=
  fun i => Fin.snoc (α := fun _ => ℚ)
    (fun j => if Touches (u i).1 (v j).1 then 1 else 0) (P.number (u i).1 : ℚ)

/-- `R` is a reduced row echelon form of `A`: it is in reduced row echelon form and has the same
row space. The number of rows may differ, so that zero rows may be kept or deleted. -/
def IsReducedFormOf {m k n : ℕ} (R : Matrix (Fin m) (Fin n) ℚ) (A : Matrix (Fin k) (Fin n) ℚ) :
    Prop :=
  R.IsReducedRowEchelon ∧
    Submodule.span ℚ (Set.range fun i => R i) = Submodule.span ℚ (Set.range fun i => A i)

/-- One of the two rules of the source applies to the row with coefficients `a` and total `r`. -/
def RuleApplies {n : ℕ} (a : Fin n → ℚ) (r : ℚ) : Prop :=
  (r ≠ 0 ∧ (r = ∑ j with 0 < a j, a j ∨ r = ∑ j with a j < 0, a j)) ∨
    (r = 0 ∧ a ≠ 0 ∧ ((∀ j, 0 ≤ a j) ∨ (∀ j, a j ≤ 0)))

theorem main : ∃ (h w : ℕ) (P : Position h w),
    (∃! x : P.Unknown → ℚ, P.IsSolution x) ∧
    (∀ (k n m : ℕ) (u : Fin k ≃ {p : Square h w // p ∈ P.opened}) (v : Fin n ≃ P.Unknown)
      (R : Matrix (Fin m) (Fin (n + 1)) ℚ), IsReducedFormOf R (P.augmented u v) →
        ∀ i, ¬ RuleApplies (fun j : Fin n => R i j.castSucc) (R i (Fin.last n))) ∧
    (∃ (k n m : ℕ) (u : Fin k ≃ {p : Square h w // p ∈ P.opened}) (v : Fin n ≃ P.Unknown)
      (R : Matrix (Fin m) (Fin (n + 1)) ℚ), IsReducedFormOf R (P.augmented u v)) := by
  sorry

end OMA.S_mo_377343_c2
