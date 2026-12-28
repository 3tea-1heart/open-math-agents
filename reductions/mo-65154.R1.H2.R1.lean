import OMAReductions.R_mo_65154_R1

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_mo_65154_R1_H2_R1

open IntermediateField Module Polynomial
open OMA.S_mo_65154 (IsNonabelianSimple IsFiniteSolvableExt)

def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (F E : IntermediateField k (AlgebraicClosure k))
    (hFE : F ≤ E), Finite k → FiniteDimensional k E → IsGalois k F → IsGalois F (extendScalars hFE) →
    IsNonabelianSimple (F ≃ₐ[k] F) →
    IsNonabelianSimple (extendScalars hFE ≃ₐ[F] extendScalars hFE) →
    ∀ x : F, x ≠ 0 → x ∉ Set.range (Algebra.norm F : extendScalars hFE →* F) →
    x ∉ Set.range (algebraMap k F) →
    ∃ K : IntermediateField k (AlgebraicClosure k), IsFiniteSolvableExt k K ∧
      ∃ y : extendScalars (sup_le_sup_left hFE K),
        Algebra.norm (K ⊔ F : IntermediateField k (AlgebraicClosure k)) y =
          ⟨(x : AlgebraicClosure k), (le_sup_right : F ≤ K ⊔ F) x.2⟩

def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (F E : IntermediateField k (AlgebraicClosure k))
    (hFE : F ≤ E), ¬ Finite k → FiniteDimensional k E → IsGalois k F → IsGalois F (extendScalars hFE) →
    IsNonabelianSimple (F ≃ₐ[k] F) →
    IsNonabelianSimple (extendScalars hFE ≃ₐ[F] extendScalars hFE) →
    ∀ x : F, x ≠ 0 → x ∉ Set.range (Algebra.norm F : extendScalars hFE →* F) →
    x ∉ Set.range (algebraMap k F) →
    ∃ K : IntermediateField k (AlgebraicClosure k), IsFiniteSolvableExt k K ∧
      ∃ y : extendScalars (sup_le_sup_left hFE K),
        Algebra.norm (K ⊔ F : IntermediateField k (AlgebraicClosure k)) y =
          ⟨(x : AlgebraicClosure k), (le_sup_right : F ≤ K ⊔ F) x.2⟩

theorem main : H1 → H2 → OMA.R_mo_65154_R1.H2 := by
  intro h1 h2 k _ _ F E hFE
  by_cases h : Finite k
  · exact h1 k F E hFE h
  · exact h2 k F E hFE (h)

end OMA.R_mo_65154_R1_H2_R1
