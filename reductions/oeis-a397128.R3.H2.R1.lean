import OMAReductions.R_oeis_a397128_R3

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a397128_R3_H2_R1

open OMA.S_oeis_a397128
open OMA.S_oeis_a397128
open OMA.A397128Blocks

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexLeast a → ∀ T : Finset ℕ, 3 ≤ T.card →
    (∀ p ∈ T, p.Prime) → ∀ N : ℕ, ∃ K : ℕ, N < K ∧ 2 ≤ K ∧
      ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ T ∧ Disjoint ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) T

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexLeast a → ∀ T : Finset ℕ, 3 ≤ T.card →
    (∀ p ∈ T, p.Prime) → ∀ N : ℕ, ∃ K : ℕ, N < K ∧ 2 ≤ K ∧
      ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 1)) ⊆ T ∧ Disjoint ((fun (a : ℕ → ℕ) (n : ℕ) => if n = 0 then (a 0).primeFactors else (a n).primeFactors \ (a (n - 1)).primeFactors) a (K - 2)) T

theorem main : H1 → H2 → OMA.R_oeis_a397128_R3.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a397128_R3_H2_R1
