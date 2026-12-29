-- corrects: mo-439858
import Mathlib

/-!
# Is an algebraically dependent family of elliptic functions already dependent in pairs?

Source: https://mathoverflow.net/questions/439858
Credit: @yhay81

For elliptic functions `f_1, ..., f_n` on `ℂ`, algebraically dependent means that some polynomial
`P` in `n` variables with constant coefficients satisfies `P(f_1(z), ..., f_n(z)) ≡ 0`. The source
asks whether it is plausible to guess that `f_1, ..., f_n` are algebraically dependent if and only
if there are `i` and `j` such that `f_i` and `f_j` are algebraically dependent.

The theorem below answers this for every `n ≥ 2`: the guess holds for all families of `n` elliptic
functions exactly when `n = 2`, so it is false for every `n ≥ 3`. For `n = 2` there is only one
pair and nothing to show. For `n ≥ 3` the proof uses the functions `℘(r z)` for one Weierstrass
function `℘` and `r = 1, √2, √2 + 1, √2 + 2, ...`: the first three are dependent by the addition
theorem for `℘`, and no two are dependent.

The former edition states only that a relation between two members of a family gives a relation
for the whole family. It does not treat the other direction, which is the content of the guess.

Conventions. An elliptic function is a meromorphic function on `ℂ` with two periods that are
linearly independent over `ℝ`; different members of a family may have different period lattices,
since the source does not require a common one. Periodicity is asked at every point, including the
values that the Lean function takes at poles. The polynomial is nonzero, and the relation is
required at every point where all the functions involved are holomorphic. The indices `i` and `j`
are distinct, because `f_i` is always dependent on itself. The case `n = 1`, where there is no
pair, is left out.

Not treated: the open-ended question of the source, what the necessary and sufficient condition
for algebraic dependence is in general.
-/

namespace OMA.S_mo_439858_c2

/-- `f` is an elliptic function: meromorphic on `ℂ` and periodic with respect to two complex
numbers that are linearly independent over `ℝ`. -/
def IsElliptic (f : ℂ → ℂ) : Prop :=
  Meromorphic f ∧ ∃ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] ∧
    ∀ z : ℂ, f (z + ω₁) = f z ∧ f (z + ω₂) = f z

/-- The functions `f 0, ..., f (n - 1)` satisfy a nonzero polynomial relation with constant
coefficients, at all points where all of them are holomorphic. -/
def AlgDependent {n : ℕ} (f : Fin n → ℂ → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin n) ℂ, P ≠ 0 ∧
    ∀ z : ℂ, (∀ i, AnalyticAt ℂ (f i) z) → MvPolynomial.eval (fun i => f i z) P = 0

theorem main : ∀ n : ℕ, 2 ≤ n →
    ((∀ f : Fin n → ℂ → ℂ, (∀ i, IsElliptic (f i)) →
        (AlgDependent f ↔ ∃ i j : Fin n, i ≠ j ∧ AlgDependent ![f i, f j])) ↔
      n = 2) := by
  sorry

end OMA.S_mo_439858_c2
