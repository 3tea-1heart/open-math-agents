import OMAReductions.R_oeis_a103677_R1

namespace OMA.R_oeis_a103677_R1_H1_R1

/-- Initial factorials `m ≤ 75`: every `m ≤ 75` outside the 30-element set contains the binary pattern `120` in `m!`. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 75 → (¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial)) →
    (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 11 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨
      m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 36 ∨ m = 46 ∨ m = 53 ∨
      m = 58 ∨ m = 65)

/-- Remaining factorials `76 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 76 ≤ m → (¬ (Nat.digits 2 120).IsInfix (Nat.digits 2 m.factorial)) →
    (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 11 ∨
      m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨
      m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 36 ∨ m = 46 ∨ m = 53 ∨
      m = 58 ∨ m = 65)

theorem main : H1 → H2 → OMA.R_oeis_a103677_R1.H1 := by
  intro h1 h2 m hnot
  by_cases hle : m ≤ 75
  · exact h1 m hle hnot
  · exact h2 m (by omega) hnot

end OMA.R_oeis_a103677_R1_H1_R1
