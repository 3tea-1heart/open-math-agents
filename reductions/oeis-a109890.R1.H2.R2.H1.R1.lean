import OMAReductions.R_oeis_a109890_R1_H2_R2

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a109890_R1_H2_R2_H1_R1

open OMA.S_oeis_a109890

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → OMA.S_oeis_a109890.IsA109890 a → ∀ p : ℕ, 30 < p → Nat.Prime p →
    Set.Infinite {n : ℕ | 2 ≤ n ∧ p ∣ OMA.S_oeis_a109890.prevSum a n}

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → OMA.S_oeis_a109890.IsA109890 a → ∀ p : ℕ, 30 < p → Nat.Prime p →
    Set.Infinite {n : ℕ | 2 ≤ n ∧ p ∣ OMA.S_oeis_a109890.prevSum a n}

theorem main : H1 → H2 → OMA.R_oeis_a109890_R1_H2_R2.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109890_R1_H2_R2_H1_R1
