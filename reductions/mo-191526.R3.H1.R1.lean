import OMAReductions.R_mo_191526_R3

/-!
Split H1 by F.card ≤ 10 vs 10 < F.card.
-/

namespace OMA.R_mo_191526_R3_H1_R1

open Finset OMA.S_mo_191526
open scoped symmDiff in

def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 49))), F.card ≤ 10 → TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).card = 1 →
      ∃ K ⊆ F, K.card = 4 ∧ A ∈ K ∧ B ∈ K ∧
        ∀ U ∈ K, ∀ V ∈ K, U ≠ V → (U ∩ V).card = 1

def H2 : Prop :=
  ∀ (F : Finset (Finset (Fin 49))), 10 < F.card → TwoIntersecting 49 13 1 4 F → F.card = 196 →
    (∀ p, (F.filter fun A => p ∈ A).card = 52) →
    (∀ p q, p ≠ q → (F.filter fun A => p ∈ A ∧ q ∈ A).card = 13) →
    ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).card = 1 →
      ∃ K ⊆ F, K.card = 4 ∧ A ∈ K ∧ B ∈ K ∧
        ∀ U ∈ K, ∀ V ∈ K, U ≠ V → (U ∩ V).card = 1

theorem main : H1 → H2 → OMA.R_mo_191526_R3.H1 := by
  intro h1 h2 F
  by_cases h : F.card ≤ 10
  · exact h1 F h
  · exact h2 F (Nat.lt_of_not_ge h)

end OMA.R_mo_191526_R3_H1_R1
