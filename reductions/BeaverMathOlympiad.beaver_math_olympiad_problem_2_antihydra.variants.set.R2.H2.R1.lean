import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, Even (a n) →
      Nat.count (fun i ↦ Odd (a i)) n ≤ 3 * Nat.count (fun i ↦ a i % 4 = 3) n

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → a 0 = 8 → (∀ n, a (n + 1) = 3 * a n / 2) →
    ∀ n, Even (a n) →
      Nat.count (fun i ↦ Odd (a i)) n ≤ 3 * Nat.count (fun i ↦ a i % 4 = 3) n

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R2_H2_R1
