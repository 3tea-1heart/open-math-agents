import OMAReductions.R_Schanuel_schanuel_conjecture_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1

open IntermediateField

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (w : Fin n → ℂ), 2 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ¬ AlgebraicIndependent ℚ w → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (w : Fin n → ℂ), 2 ≤ n → LinearIndependent ℚ w →
    (∀ i : Fin n, 1 ≤ ‖w i‖) → (∀ i j : Fin n, i ≠ j → 1 ≤ ‖w i - w j‖) →
    ¬ AlgebraicIndependent ℚ w → ¬ AlgebraicIndependent ℚ (Complex.exp ∘ w) →
    ∃ t : Fin n → ℂ,
      (∀ i : Fin n, t i ∈ adjoin ℚ (Set.range w ∪ Set.range (Complex.exp ∘ w))) ∧
      AlgebraicIndependent ℚ t

theorem main : H1 → H2 → OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Schanuel_schanuel_conjecture_R1_H2_R2_H2_R1
