import Mathlib

/-!
# The Schur-van der Waerden number SW(14): is it 379?

Source: https://lefttosolve.com/p/schur-van-der-waerden-number-sw-14 (community proposal posed by
Kevin Buehler, text CC BY-SA 4.0; preprint https://doi.org/10.5281/zenodo.25464329)
Credit: @eltociear

For an integer `t ≥ 2`, let `SW(t)` be the least positive integer `N` such that every red/blue
colouring of `{1, …, N}` contains either
- red `x, y, z` with `x + y = z` (the case `x = y` is allowed), or
- a blue `t`-term arithmetic progression (common difference at least `1`).

Question. Is `SW(14) = 379`? (If not, what is `SW(14)`?)

Conventions (the same definitions as `statements/schur-van-der-waerden-hybrid-numbers.lean`):
- The question is stated in the affirmative, with the value the source asks about: `SW(14) = 379`.
  A disproof of `main` answers it in the negative.
- `{1, …, N}` is `Finset.Icc 1 N`, so `0` is never a point and every Schur triple has `x, y ≥ 1`.
- A red/blue colouring of `{1, …, N}` is given by its set `R ⊆ Finset.Icc 1 N` of red points; the
  blue points are `Finset.Icc 1 N \ R`. Every colouring arises from exactly one such `R`.
- A red Schur triple is `x, y, z ∈ R` with `x + y = z`; `x` and `y` range independently, so
  `x = y` is allowed.
- A blue `t`-term arithmetic progression is `a + i * d` for `i < t`, with `d ≥ 1`, all of them in
  `Finset.Icc 1 N \ R`.
- `SW(14) = 379` is stated as `IsLeast {N | 0 < N ∧ Forces 14 N} 379`: `379` forces the pattern
  and no smaller positive `N` does. This avoids `sInf` and its junk value `sInf ∅ = 0`.

Not stated here: the lower bound `SW(14) ≥ 379` (the period-29 colouring posted in the review), the
values `SW(2), …, SW(12)` and the bounds for `SW(13)` and `SW(15)`, which the source gives as known
results or evidence, not as part of the question.
-/

namespace OMA.S_schur_van_der_waerden_number_sw_14

/-- `R` contains a Schur triple: `x, y, z ∈ R` with `x + y = z`, where `x = y` is allowed. -/
def HasSchurTriple (R : Finset ℕ) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, x + y = z

/-- `B` contains a `t`-term arithmetic progression `a, a + d, …, a + (t - 1) d` with common
difference `d ≥ 1`. -/
def HasAP (B : Finset ℕ) (t : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ d ∧ ∀ i < t, a + i * d ∈ B

/-- `N` forces the pattern for `t`: every red/blue colouring of `{1, …, N}`, given by its set `R`
of red points (the blue points being `Finset.Icc 1 N \ R`), has a red Schur triple or a blue
`t`-term arithmetic progression. `SW(t)` is the least positive `N` with this property. -/
def Forces (t N : ℕ) : Prop :=
  ∀ R : Finset ℕ, R ⊆ Finset.Icc 1 N → HasSchurTriple R ∨ HasAP (Finset.Icc 1 N \ R) t

/-- `SW(14) = 379`: `379` is the least positive integer `N` such that every red/blue colouring of
`{1, …, N}` has a red Schur triple or a blue `14`-term arithmetic progression. -/
theorem main : IsLeast {N : ℕ | 0 < N ∧ Forces 14 N} 379 := by
  sorry

end OMA.S_schur_van_der_waerden_number_sw_14
