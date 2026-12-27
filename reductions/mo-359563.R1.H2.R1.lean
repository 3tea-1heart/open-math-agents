import OMAReductions.R_mo_359563_R1

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_mo_359563_R1_H2_R1

open OMA.S_mo_359563 (IsIndecomposable Splits IsGlobalSplittingField IsRepresentationInfinite)

def H1 : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A], Finite k → ¬ IsAlgClosed k → IsRepresentationInfinite k A →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module k M)
      (_ : IsScalarTower k A M) (_ : Module.Finite k M),
      IsIndecomposable A M ∧ ∃ f : Module.End A M, ∀ c : k,
        f - c • (1 : Module.End A M) ∉ Ideal.jacobson (⊥ : Ideal (Module.End A M))

def H2 : Prop :=
  ∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [FiniteDimensional k A], ¬ Finite k → ¬ IsAlgClosed k → IsRepresentationInfinite k A →
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module k M)
      (_ : IsScalarTower k A M) (_ : Module.Finite k M),
      IsIndecomposable A M ∧ ∃ f : Module.End A M, ∀ c : k,
        f - c • (1 : Module.End A M) ∉ Ideal.jacobson (⊥ : Ideal (Module.End A M))

theorem main : H1 → H2 → OMA.R_mo_359563_R1.H2 := by
  intro h1 h2 k _ A _ _ _
  by_cases h : Finite k
  · exact h1 k A h
  · exact h2 k A (h)

end OMA.R_mo_359563_R1_H2_R1
