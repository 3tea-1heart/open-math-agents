import OMAReductions.R_oeis_a109890_R1_H2_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a109890_R1_H2_R1_H1_R1

open OMA.S_oeis_a109890 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA109890 a → ∀ m : ℕ, 72 < m → Even m → ∃ n, 1 ≤ n ∧ a n = m

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA109890 a → ∀ m : ℕ, 72 < m → Even m → ∃ n, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a109890_R1_H2_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a109890_R1_H2_R1_H1_R1
