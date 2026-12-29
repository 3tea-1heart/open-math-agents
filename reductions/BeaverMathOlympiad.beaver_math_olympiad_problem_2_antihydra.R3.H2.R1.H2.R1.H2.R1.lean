import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1

/-!
Split H2 by d 1 ≤ 1 vs 1 < d 1.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ (d u : ℕ → ℕ), d 1 ≤ 1 → d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 200000 < k →
      ((List.range k).map d).sum + 5 ≤ 3 * k

def H2 : Prop :=
  ∀ (d u : ℕ → ℕ), 1 < d 1 → d 0 = 1 → u 0 = 11 → (∀ k, 1 ≤ d k) → (∀ k, u k % 2 = 1) →
    (∀ k, 2 ^ (d (k + 1)) * u (k + 1) = 3 ^ (d k) * u k + 1) →
    ∀ k : ℕ, 200000 < k →
      ((List.range k).map d).sum + 5 ≤ 3 * k

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 d u
  by_cases h : d 1 ≤ 1
  · exact h1 d u h
  · exact h2 d u (Nat.lt_of_not_ge h)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R3_H2_R1_H2_R1_H2_R1
