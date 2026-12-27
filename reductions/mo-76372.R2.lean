import OMAStatements.S_mo_76372
import Mathlib

/-!
# Shallow Level-1 Reduction `mo-76372.R2`

Reduces `mo-76372` to a standalone Mathlib statement (`H1`) and a self-contained implication
(`H2 : H1 → <target>`), so `H1` can be closed by a shallow 4-ary proof tree.

-/

namespace OMA.R_mo_76372_R2

def H1 : Prop :=
  ∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ

def H2 : Prop :=
  (∀ (ι : Type) (ℓ : ι → ℂ),
  (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
  LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) →
    ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
      LinearIndependent ℚ (fun j : Fin (m + 1) => Real.log (p 0) / Real.log (p j))

theorem main : H1 → H2 → type_of% @OMA.S_mo_76372.main :=
  fun h1 h2 => h2 h1

end OMA.R_mo_76372_R2
