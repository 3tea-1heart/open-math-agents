import OMAReductions.R_oeis_a118202_R1

/-!
Split H1 at b 0 = 300.
-/

namespace OMA.R_oeis_a118202_R1_H1_R1

open OMA.S_oeis_a118202

def H1 : Prop :=
  ∀ b : ℕ → ℕ, b 0 ≤ 300 → OMA.S_oeis_a118202.IsA118201 b →
    ∀ m : ℕ, 4 ≤ m → Even m → m ≠ 6 → m ≠ 12 → m ≠ 20 →
      ∃ n : ℕ, b n = m

def H2 : Prop :=
  ∀ b : ℕ → ℕ, 300 < b 0 → OMA.S_oeis_a118202.IsA118201 b →
    ∀ m : ℕ, 4 ≤ m → Even m → m ≠ 6 → m ≠ 12 → m ≠ 20 →
      ∃ n : ℕ, b n = m

theorem main : H1 → H2 → OMA.R_oeis_a118202_R1.H1 := by
  intro h1 h2 b
  by_cases h : b 0 ≤ 300
  · exact h1 b h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a118202_R1_H1_R1
