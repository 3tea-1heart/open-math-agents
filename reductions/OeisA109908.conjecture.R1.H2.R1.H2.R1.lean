import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA109908_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 128 < 2*m+1 → ¬ (8*m-1).Prime → ¬ (16*m-9).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m+1 →
      ((2*s+1)^2+1) % q ≠ (2*m+1)^2 % q

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 128 < 2*m+1 → ¬ (8*m-1).Prime → ¬ (16*m-9).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m+1 →
      ((2*s+1)^2+1) % q ≠ (2*m+1)^2 % q

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA109908_conjecture_R1_H2_R1_H2_R1
