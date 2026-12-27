import OMAReductions.R_oeis_a219842_R1_H4_R1

/-!
Split H2 by k ≤ 500000 vs 500000 < k.
-/

namespace OMA.R_oeis_a219842_R1_H4_R1_H2_R1

open Finset
open Real (log exp)
open scoped ArithmeticFunction
open ArithmeticFunction (vonMangoldt)

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 500000 → 100000000 < 3 * k → (∀ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 ≠ k ^ 2) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

def H2 : Prop :=
  ∀ (k : ℕ), 500000 < k → 100000000 < 3 * k → (∀ t : ℕ, t ^ 2 + 4 * 11133551032220629355453523124015877441589896948887828374553288496100 ≠ k ^ 2) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ k = a + b ∧ (18 * a * b + 1).Prime ∧
      (18 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H4_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 500000
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a219842_R1_H4_R1_H2_R1
