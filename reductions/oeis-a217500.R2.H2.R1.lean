import OMAReductions.R_oeis_a217500_R2

/-!
Split H2 at n = 351.
-/

namespace OMA.R_oeis_a217500_R2_H2_R1

open OMA.S_oeis_a217500

def H1 : Prop :=
  ∀ n : ℕ, 51 ≤ n → n ≤ 351 → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 7 →
    ¬ (2 ^ f n - 1).Prime

/-! ### Lemmas copied from the merged reduction `oeis-a217500.R1` (credit @loopstudioapp) -/

def H2 : Prop :=
  ∀ n : ℕ, 351 < n → (f n).Prime → f n % 3 = 2 → ¬ (2 * f n + 1).Prime → f n % 8 = 7 →
    ¬ (2 ^ f n - 1).Prime

/-! ### Lemmas copied from the merged reduction `oeis-a217500.R1` (credit @loopstudioapp) -/

theorem main : H1 → H2 → OMA.R_oeis_a217500_R2.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 351
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217500_R2_H2_R1
