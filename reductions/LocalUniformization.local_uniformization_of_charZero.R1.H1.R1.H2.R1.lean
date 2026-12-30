import OMAReductions.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1_H2_R1

open IsLocalRing ValuationSubring

def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F], Finite k → ¬ IsDiscreteValuationRing 𝒪 →
    𝒪 ≠ ⊤ →
    (∀ 𝒪' : ValuationSubring F, 𝒪 < 𝒪' → 𝒪' = ⊤) →
    Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪) →
    (2 : Cardinal) ≤ Algebra.trdeg k F →
    𝒪.HasLocalUniformization k

def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F], ¬ Finite k → ¬ IsDiscreteValuationRing 𝒪 →
    𝒪 ≠ ⊤ →
    (∀ 𝒪' : ValuationSubring F, 𝒪 < 𝒪' → 𝒪' = ⊤) →
    Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪) →
    (2 : Cardinal) ≤ Algebra.trdeg k F →
    𝒪.HasLocalUniformization k

theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1.H2 := by
  intro h1 h2 k F _ _ _ _ _ 𝒪 _ _
  by_cases h : Finite k
  · exact h1 k F 𝒪 h
  · exact h2 k F 𝒪 (h)

end OMA.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1_H2_R1
