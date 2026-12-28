import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1

/-- Tail domination at even cutoffs `x`. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x → Even x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      2 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- Tail domination at odd cutoffs `x`. -/
def H2 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x → Odd x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      2 * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R1.H1 := by
  rintro ⟨X1, h1⟩ ⟨X2, h2⟩
  refine ⟨max X1 X2, ?_⟩
  intro x hx
  rcases Nat.even_or_odd x with he | ho
  · exact h1 x (le_trans (le_max_left X1 X2) hx) he
  · exact h2 x (le_trans (le_max_right X1 X2) hx) ho

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H1_R1
