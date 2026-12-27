import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1

/-!
Split H1 on 0 ∈ A.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1_H1_R1

open Filter

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → A.Infinite →
    (∃ a ∈ A, a % 2 = 0) →
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ¬ ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) →
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p)

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → A.Infinite →
    (∃ a ∈ A, a % 2 = 0) →
    (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    ¬ ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100)) →
    ∃ m : ℕ, 0 < m ∧ ∃ b : ℤ, ∃ F : Finset ℕ,
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ a ∈ A, a ∉ F → IsSquare (((m : ℤ) * a + b : ℤ) : ZMod p)

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1.H1 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Green47_green_47_variants_finite_exceptions_R1_H2_R1_H1_R1
