import OMAReductions.R_mo_373218_R1_H2_R1

/-!
Split H1 by SecondCountableTopology X vs ¬ SecondCountableTopology X.
-/

namespace OMA.R_mo_373218_R1_H2_R1_H1_R1

open OMA.S_mo_373218 (Atlas Fano SmoothMap)

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas 1 X), SecondCountableTopology X → Fano A → Fano B →
    ¬ ((∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) ∧
       (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ)) →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] (A B : Atlas 1 X), ¬ SecondCountableTopology X → Fano A → Fano B →
    ¬ ((∃ i p : X, (A i).source = ({p} : Set X)ᶜ ∧ (A i).target = Set.univ) ∧
       (∃ j q : X, (B j).source = ({q} : Set X)ᶜ ∧ (B j).target = Set.univ)) →
    ∃ f : X ≃ₜ X, SmoothMap A B f ∧ SmoothMap B A f.symm

theorem main : H1 → H2 → OMA.R_mo_373218_R1_H2_R1.H1 := by
  intro h1 h2 X _ _ _ _ A B
  by_cases h : SecondCountableTopology X
  · exact h1 X A B h
  · exact h2 X A B (h)

end OMA.R_mo_373218_R1_H2_R1_H1_R1
