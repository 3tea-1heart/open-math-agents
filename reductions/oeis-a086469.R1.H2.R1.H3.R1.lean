import OMAReductions.R_oeis_a086469_R1_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a086469_R1_H2_R1_H3_R1

open Finset
open scoped Classical BigOperators
open OMA.S_oeis_a086469

def H1 : Prop :=
  ∀ (n P : ℕ), n ≤ 300 → 1 < n → P ∈ n.primeFactors → (∀ p ∈ n.primeFactors, p ≤ P) →
    2 ≤ n.factorization P → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) → psigma n ≠ 2*n

set_option maxHeartbeats 2000000 in

def H2 : Prop :=
  ∀ (n P : ℕ), 300 < n → 1 < n → P ∈ n.primeFactors → (∀ p ∈ n.primeFactors, p ≤ P) →
    2 ≤ n.factorization P → 3 ≤ n.primeFactors.card → 2 ≤ n.factorization n.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization n.minFac < n.factorization r) → psigma n ≠ 2*n

set_option maxHeartbeats 2000000 in

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1_H2_R1.H3 := by
  intro h1 h2 n P
  by_cases h : n ≤ 300
  · exact h1 n P h
  · exact h2 n P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a086469_R1_H2_R1_H3_R1
