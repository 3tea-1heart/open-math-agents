import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2_H2_R1

open AlgebraicGeometry CategoryTheory IsLocalRing

def H1 : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme) (π : X ⟶ Spec (.of k)) [IsIntegral X] [IsProper π], Finite k → topologicalKrullDim X ≤ 3 →
    ∃ (Y : Scheme) (ρ : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper ρ)
      (g : Y.functionField ≃+* X.functionField),
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom g.toRingHom))
        (Y.fromSpecStalk (genericPoint Y))) ρ =
        CategoryStruct.comp (X.fromSpecStalk (genericPoint X)) π ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

def H2 : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme) (π : X ⟶ Spec (.of k)) [IsIntegral X] [IsProper π], ¬ Finite k → topologicalKrullDim X ≤ 3 →
    ∃ (Y : Scheme) (ρ : Y ⟶ Spec (.of k)) (_ : IsIntegral Y) (_ : IsProper ρ)
      (g : Y.functionField ≃+* X.functionField),
      CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom g.toRingHom))
        (Y.fromSpecStalk (genericPoint Y))) ρ =
        CategoryStruct.comp (X.fromSpecStalk (genericPoint X)) π ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2.H2 := by
  intro h1 h2 k _ p _ _ X π _ _
  by_cases h : Finite k
  · exact h1 k p X π h
  · exact h2 k p X π (h)

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R2_H2_R1
