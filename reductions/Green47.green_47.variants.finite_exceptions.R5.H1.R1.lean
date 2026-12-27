import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R5

/-!
Split H1 on 0 ∈ A.
-/

namespace OMA.R_Green47_green_47_variants_finite_exceptions_R5_H1_R1

open Filter

def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∈ A → (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)
    ∨ (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k)
    ∨ (∀ P : Polynomial ℚ, P.degree = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X ∩ {a : ℕ | ∃ q : ℚ, (a : ℚ) = P.eval q}).ncard : ℝ) ≤
          (X : ℝ) ^ ((1 : ℝ) / 4 + ε))

def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → (∀ᶠ p in atTop, Nat.Prime p →
      Set.ncard (Set.image (fun a : ℕ => (a : ZMod p)) A) ≤ (p + 1) / 2) →
    (∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite)
    ∨ (∀ k : ℕ, ∃ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X).ncard : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ k)
    ∨ (∀ P : Polynomial ℚ, P.degree = 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
        ((A ∩ Set.Iic X ∩ {a : ℕ | ∃ q : ℚ, (a : ℚ) = P.eval q}).ncard : ℝ) ≤
          (X : ℝ) ^ ((1 : ℝ) / 4 + ε))

theorem main : H1 → H2 → OMA.R_Green47_green_47_variants_finite_exceptions_R5.H1 := by
  intro h1 h2 A
  by_cases h : 0 ∈ A
  · exact h1 A h
  · exact h2 A h

end OMA.R_Green47_green_47_variants_finite_exceptions_R5_H1_R1
