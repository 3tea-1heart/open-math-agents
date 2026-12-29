import OMAStatements.S_mo_409244
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-409244.R3`

Reduces `mo-409244` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_mo_409244_R3

def H1 : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

def H2 : Prop :=
  (∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) →
    ¬ ∃ n k : ℕ, 1 < n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_409244.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_409244_R3
