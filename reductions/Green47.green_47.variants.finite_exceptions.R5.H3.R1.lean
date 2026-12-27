import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R5

/-!
Split H3 on 0 ∈ A.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R5_H3_R1

open Filter

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k) →
    ((fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) ≪
      (fun X : ℕ => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100))
    ∨ (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R5.H3 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Green47_green_47_variants_finite_exceptions_R5_H3_R1
