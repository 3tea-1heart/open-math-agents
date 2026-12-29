import OMAReductions.R_oeis_a144953_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a144953_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ k : ℕ, B ≤ k ∧
    (∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3),
      ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) < -(2:ℝ)^(4*k) / 1000

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ k : ℕ, B ≤ k ∧
    (∑ n ∈ (Ico k (2^(4*k))).filter (fun n : ℕ => n % 72 = 3),
      ∑ d ∈ (n^3+2).divisors.filter (fun d => d ≤ 2^k),
        (moebius d : ℝ) * Real.log (d : ℕ)) < -(2:ℝ)^(4*k) / 1000

theorem main : H1 → H2 → OMA.R_oeis_a144953_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a144953_R1_H1_R1
