import OMAReductions.R_oeis_a086469_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a086469_R1_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators
open OMA.S_oeis_a086469

def H1 : Prop :=
  ∀ (m P : ℕ), m ≤ 300 → 1 < m → m.primeFactors.card = 2 → 2 ≤ m.factorization m.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ m ∧ m.factorization m.minFac < m.factorization r) →
    P.Prime → (∀ p ∈ m.primeFactors, p < P) →
    psigma m ≠ P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
      (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}))

def H2 : Prop :=
  ∀ (m P : ℕ), 300 < m → 1 < m → m.primeFactors.card = 2 → 2 ≤ m.factorization m.minFac →
    (∃ r : ℕ, r.Prime ∧ r ∣ m ∧ m.factorization m.minFac < m.factorization r) →
    P.Prime → (∀ p ∈ m.primeFactors, p < P) →
    psigma m ≠ P * (2*m - (∑ s ∈ ((m.divisors.image primeSignature).filter
      (fun s => s.card = m.primeFactors.card)),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}))

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1_H2_R1.H1 := by
  intro h1 h2 m P
  by_cases h : m ≤ 300
  · exact h1 m P h
  · exact h2 m P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a086469_R1_H2_R1_H1_R1
