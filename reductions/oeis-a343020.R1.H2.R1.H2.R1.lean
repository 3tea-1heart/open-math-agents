import OMAReductions.R_oeis_a343020_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a343020_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p : ℕ, 300 < n → n ≤ 600 → 8 ≤ n → n % 2 = 0 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

def H2 : Prop :=
  ∀ n p : ℕ, 600 < n → 8 ≤ n → n % 2 = 0 →
    IsLeast {q : ℕ | q.Prime ∧ OMA.S_oeis_a343020.tau (q + 1) = 2 ^ n} p →
    ∀ m : ℕ, 4 ≤ m → ¬ m.Prime → 4 ≤ OMA.S_oeis_a343020.tau m →
      2 ^ (4 * n - 2) ≤ m + 1 →
      OMA.S_oeis_a343020.tau (m + 1) = OMA.S_oeis_a343020.tau m ^ n → p ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a343020_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 600
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a343020_R1_H2_R1_H2_R1
