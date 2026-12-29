import OMAReductions.R_LocalUniformization_local_uniformization_after_finite_extension_R1

/-!
Split H1 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_LocalUniformization_local_uniformization_after_finite_extension_R1_H1_R1

open IsLocalRing Polynomial
open scoped TensorProduct Pointwise

def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F], Finite k → Algebra.trdeg k (IsLocalRing.ResidueField 𝒪) + 1 < Algebra.trdeg k F →
    𝒪.HasLocalUniformization k

def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F], ¬ Finite k → Algebra.trdeg k (IsLocalRing.ResidueField 𝒪) + 1 < Algebra.trdeg k F →
    𝒪.HasLocalUniformization k

theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_after_finite_extension_R1.H1 := by
  intro h1 h2 k F _ _ _ _ _ 𝒪 _ _
  by_cases h : Finite k
  · exact h1 k F 𝒪 h
  · exact h2 k F 𝒪 (h)

end OMA.R_LocalUniformization_local_uniformization_after_finite_extension_R1_H1_R1
