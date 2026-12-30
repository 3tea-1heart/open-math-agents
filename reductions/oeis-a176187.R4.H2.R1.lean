import OMAReductions.R_oeis_a176187_R4

/-!
Split H2 at n₀ = 300.
-/

namespace OMA.R_oeis_a176187_R4_H2_R1

open OMA.S_oeis_a176187 hiding main

def H1 : Prop :=
  ∀ n₀ : ℕ, n₀ ≤ 300 → ∃ B : ℕ, ∀ m : ℕ,
    IsPrimePow (2 * f^[m] n₀ + 1) → ¬ (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

def H2 : Prop :=
  ∀ n₀ : ℕ, 300 < n₀ → ∃ B : ℕ, ∀ m : ℕ,
    IsPrimePow (2 * f^[m] n₀ + 1) → ¬ (2 * f^[m] n₀ + 1).Prime → f (f^[m] n₀) ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a176187_R4.H2 := by
  intro h1 h2 n₀
  by_cases h : n₀ ≤ 300
  · exact h1 n₀ h
  · exact h2 n₀ (Nat.lt_of_not_ge h)

end OMA.R_oeis_a176187_R4_H2_R1
