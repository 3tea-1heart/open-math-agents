import OMAReductions.R_oeis_a330411_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a330411_R1_H2_R1

open OMA.S_oeis_a330411

def H1 : Prop :=
  ∀ (b d : ℕ), b ≤ 300 → ∀ (r : ℤ), 2 < b → 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b (b*d) ((b : ℤ)*r) k = 0

def H2 : Prop :=
  ∀ (b d : ℕ), 300 < b → ∀ (r : ℤ), 2 < b → 1 < d → 0 < r → r < (d : ℤ) →
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → z b (b*d) ((b : ℤ)*r) k = 0

theorem main : H1 → H2 → OMA.R_oeis_a330411_R1.H2 := by
  intro h1 h2 b d
  by_cases h : b ≤ 300
  · exact h1 b d h
  · exact h2 b d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a330411_R1_H2_R1
