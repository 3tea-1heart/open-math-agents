import OMAStatements.S_mse_1088563
import Mathlib

/-!
# Shallow Level-1 Reduction `mse-1088563.R2`

Reduces `mse-1088563` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_mse_1088563_R2

def H1 : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

def H2 : Prop :=
  (∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) →
    ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (Real.logb q n) →
      ¬ ∃ m : ℤ, (p : ℝ) ^ Real.logb q n = m

theorem main : H1 → H2 → type_of% @OMA.S_mse_1088563.main :=
  fun h1 h2 => h2 h1

end OMA.R_mse_1088563_R2
