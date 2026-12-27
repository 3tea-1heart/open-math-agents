import OMAReductions.R_oeis_a002149_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a002149_R1_H2_R1

open OMA.S_oeis_a002149

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 2 * n + 1 ≤ 41 → p.Prime → p % 8 = 3 →
    HasClassNumber p (2 * n + 1) → p ≤ 300000

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 2 * n + 1 ≤ 41 → p.Prime → p % 8 = 3 →
    HasClassNumber p (2 * n + 1) → p ≤ 300000

theorem main : H1 → H2 → OMA.R_oeis_a002149_R1.H2 := by
  intro h1 h2 n p
  by_cases h : n ≤ 300
  · exact h1 n p h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002149_R1_H2_R1
