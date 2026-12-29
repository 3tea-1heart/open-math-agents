import OMAStatements.S_mo_397303
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Algebra.Field.Subfield.Basic

-- Credit: @bigdegenenergy

/-!
Reduction of the Original Erdos-Volkmann Ring Problem (mo-397303).

Decomposes the existence of a subring `R` of `ℝ` with `0 < dimH R < 1` into three ZFC theorems
(`H1`, `H2`, `H3`) and one ZFC-lossless residual core (`H4`):

1. `H1`: Mauldin-Wang geometric extension engine in ZFC: for every `a` in `(0, 1)`, there is a
   subset `D` of `ℝ` containing `ℚ` with `dimH D ≤ a` such that every countable subfield `F ⊆ D`
   can be extended by some `x ∉ E` with `Subfield.closure (insert x F) ⊆ D`, for any `E` with
   `dimH E < a`.
2. `H2`: Transfinite `ω₁`-recursion bridge in ZFC: any set `D` with the extension property at
   `a ∈ (0, 1)` together with an `ω₁`-indexed family of sets of dimension `< a` covering all
   dimension-0 sets (which holds under CH and in Sacks-type models) yields a subring of
   intermediate Hausdorff dimension.
3. `H3`: Uniformity-gap closure theorem in ZFC: if some set `X` has `dimH X > 0` while every set
   of cardinality at most `max |X| ℵ₀` has `dimH < 1`, then the generated subring has intermediate
   Hausdorff dimension.
4. `H4`: Residual ZFC core when neither the small-cofinality cover nor the uniformity gap holds.
   Since `H1`, `H2`, and `H3` are provable in ZFC, `H4` is ZFC-equivalent to the target.
-/

namespace OMA.R_mo_397303_R1

open Set MeasureTheory
open scoped ENNReal NNReal

/-- ZFC geometric extension engine: for every `a` in `(0, 1)`, there exists a set `D ⊆ ℝ` with
`dimH D ≤ a`, `ℚ ⊆ D`, and the countable subfield extension property at dimension `a`. -/
def H1 : Prop :=
  ∀ a : ℝ≥0, 0 < a → a < 1 →
    ∃ D : Set ℝ, dimH D ≤ (a : ℝ≥0∞) ∧ ((⊥ : Subfield ℝ) : Set ℝ) ⊆ D ∧
      ∀ F : Subfield ℝ, (F : Set ℝ).Countable → (F : Set ℝ) ⊆ D →
        ∀ E : Set ℝ, dimH E < (a : ℝ≥0∞) →
          ∃ x ∉ E, (Subfield.closure (insert x (F : Set ℝ)) : Set ℝ) ⊆ D

/-- ZFC transfinite `ω₁`-recursion bridge: an envelope `D` with the countable subfield extension
property at `a ∈ (0, 1)` and an `ω₁`-indexed family of sets of dimension `< a` covering all
dimension-0 sets yield a subring of intermediate Hausdorff dimension. -/
def H2 : Prop :=
  ∀ (a : ℝ≥0) (D : Set ℝ) (E : (Ordinal.omega.{0} 1).ToType → Set ℝ),
    0 < a → a < 1 →
    dimH D ≤ (a : ℝ≥0∞) → ((⊥ : Subfield ℝ) : Set ℝ) ⊆ D →
    (∀ F : Subfield ℝ, (F : Set ℝ).Countable → (F : Set ℝ) ⊆ D →
      ∀ B : Set ℝ, dimH B < (a : ℝ≥0∞) →
        ∃ x ∉ B, (Subfield.closure (insert x (F : Set ℝ)) : Set ℝ) ⊆ D) →
    (∀ ξ, dimH (E ξ) < (a : ℝ≥0∞)) →
    (∀ S : Set ℝ, dimH S = 0 → ∃ ξ, S ⊆ E ξ) →
    ∃ R : Subring ℝ, 0 < dimH (R : Set ℝ) ∧ dimH (R : Set ℝ) < 1

/-- ZFC uniformity-gap theorem: if `X` has positive Hausdorff dimension and every set of
cardinality at most `max |X| ℵ₀` has Hausdorff dimension below `1`, then there is a subring of
intermediate Hausdorff dimension. -/
def H3 : Prop :=
  ∀ X : Set ℝ, 0 < dimH X →
    (∀ Y : Set ℝ, Cardinal.mk Y ≤ max (Cardinal.mk X) Cardinal.aleph0 → dimH Y < 1) →
    ∃ R : Subring ℝ, 0 < dimH (R : Set ℝ) ∧ dimH (R : Set ℝ) < 1

/-- Residual ZFC core when neither an `ω₁`-cover of dimension-0 sets below some `a < 1` nor a
cardinality uniformity gap between dimension `0` and dimension `1` exists. -/
def H4 : Prop :=
  (¬ ∃ a : ℝ≥0, 0 < a ∧ a < 1 ∧
      ∃ E : (Ordinal.omega.{0} 1).ToType → Set ℝ,
        (∀ ξ, dimH (E ξ) < (a : ℝ≥0∞)) ∧
        ∀ S : Set ℝ, dimH S = 0 → ∃ ξ, S ⊆ E ξ) →
  (¬ ∃ X : Set ℝ, 0 < dimH X ∧
      ∀ Y : Set ℝ, Cardinal.mk Y ≤ max (Cardinal.mk X) Cardinal.aleph0 → dimH Y < 1) →
  ∃ R : Subring ℝ, 0 < dimH (R : Set ℝ) ∧ dimH (R : Set ℝ) < 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_397303.main := by
  intro h1 h2 h3 h4
  by_cases hsc : ∃ a : ℝ≥0, 0 < a ∧ a < 1 ∧
      ∃ E : (Ordinal.omega.{0} 1).ToType → Set ℝ,
        (∀ ξ, dimH (E ξ) < (a : ℝ≥0∞)) ∧
        ∀ S : Set ℝ, dimH S = 0 → ∃ ξ, S ⊆ E ξ
  · rcases hsc with ⟨a, ha0, ha1, E, hEdim, hEcov⟩
    rcases h1 a ha0 ha1 with ⟨D, hDle, hQ, hExt⟩
    exact h2 a D E ha0 ha1 hDle hQ hExt hEdim hEcov
  · by_cases hug : ∃ X : Set ℝ, 0 < dimH X ∧
        ∀ Y : Set ℝ, Cardinal.mk Y ≤ max (Cardinal.mk X) Cardinal.aleph0 → dimH Y < 1
    · rcases hug with ⟨X, hXpos, hXgap⟩
      exact h3 X hXpos hXgap
    · exact h4 hsc hug

end OMA.R_mo_397303_R1
