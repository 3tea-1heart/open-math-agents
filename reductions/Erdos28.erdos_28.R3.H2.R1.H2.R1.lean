import OMAReductions.R_Erdos28_erdos_28_R3_H2_R1

/-!
Split H2 by (1 : ℕ) ∈ A vs (1 : ℕ) ∉ A.
-/

namespace OMA.R_Erdos28_erdos_28_R3_H2_R1_H2_R1

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise

def H1 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), (1 : ℕ) ∈ A → (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * d < y-x)))

def H2 : Prop :=
  ∀ (A : Set ℕ) (M p q r : ℕ), (1 : ℕ) ∉ A → (A + A)ᶜ.Finite → (∀ n, sumRep A n ≤ M) →
    ¬ (∃ᶠ k : ℕ in atTop, ∃ L D : ℕ, ∃ᶠ X : ℕ in atTop,
      X ≤ D * #((range X).filter (fun d => 0 < d ∧
        ∃ V : Finset ℕ, k ≤ #V ∧
          (∀ x ∈ V, x ∈ A ∧ x+d ∈ A ∧ x+d < L*d) ∧
          ∀ x ∈ V, ∀ y ∈ V, x < y →
            sumRep A (x+y) = p ∧ sumRep A (x+y+d) = q ∧
            sumRep A (x+y+2*d) = r ∧ k * d < y-x)))

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R3_H2_R1.H2 := by
  intro h1 h2 A M p q r
  by_cases h : (1 : ℕ) ∈ A
  · exact h1 A M p q r h
  · exact h2 A M p q r (h)

end OMA.R_Erdos28_erdos_28_R3_H2_R1_H2_R1
