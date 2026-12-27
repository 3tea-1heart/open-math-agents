import OMAStatements.S_mo_83435
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-83435.R2`

Reduces `mo-83435` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_mo_83435_R2

def H1 : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

def H2 : Prop :=
  (∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) →
    ∀ q : ℕ, 1 ≤ q →
      LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_83435.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_83435_R2
