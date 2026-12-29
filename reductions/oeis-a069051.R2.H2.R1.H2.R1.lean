import OMAReductions.R_oeis_a069051_R2_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a069051_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p n : ℕ, 300 < p → p ≤ 600 → 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

def H2 : Prop :=
  ∀ p n : ℕ, 600 < p → 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

theorem main : H1 → H2 → OMA.R_oeis_a069051_R2_H2_R1.H2 := by
  intro h1 h2 p n hlo
  by_cases h : p ≤ 600
  · exact h1 p n hlo h
  · exact h2 p n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a069051_R2_H2_R1_H2_R1
