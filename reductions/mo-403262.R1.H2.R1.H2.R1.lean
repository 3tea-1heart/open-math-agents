import OMAReductions.R_mo_403262_R1_H2_R1

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_mo_403262_R1_H2_R1_H2_R1

open AlgebraicGeometry CategoryTheory OMA.S_mo_403262
open scoped MonoidalCategory

def H1 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S], Finite K → IsUnit (ringExpChar K : S) →
    ∀ (X : Space K) (d : ℕ), 2 ≤ d → SmoothProjective X d →
    ∀ a b : Cycle (X ⊗ X).left S, Pure d a → Pure d b →
      CompositeIsIdentity X d a b → CompositeIsIdentity X d b a

def H2 : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (S : Type) [CommRing S], ¬ Finite K → IsUnit (ringExpChar K : S) →
    ∀ (X : Space K) (d : ℕ), 2 ≤ d → SmoothProjective X d →
    ∀ a b : Cycle (X ⊗ X).left S, Pure d a → Pure d b →
      CompositeIsIdentity X d a b → CompositeIsIdentity X d b a

theorem main : H1 → H2 → OMA.R_mo_403262_R1_H2_R1.H2 := by
  intro h1 h2 K _ _ S _
  by_cases h : Finite K
  · exact h1 K S h
  · exact h2 K S (h)

end OMA.R_mo_403262_R1_H2_R1_H2_R1
