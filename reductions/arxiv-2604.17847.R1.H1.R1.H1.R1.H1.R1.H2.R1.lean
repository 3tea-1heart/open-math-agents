import OMAReductions.R_arxiv_2604_17847_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_arxiv_2604_17847

def H1 : Prop :=
  ∀ q r : ℕ, 300 < q → q ≤ 600 → q.Prime → 53 < q → r < pisano q → ¬ q ∣ (Nat.fib (pisano q)).totient →
    ¬ pisano q ∣ 96 → 48 < r → (Odd r → 4 * q < Nat.fib r) →
    (∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient) →
    ¬ q ∣ Nat.fib (r.gcd (pisano q)) →
    ∃ t : ℕ, 0 < t ∧ (r.gcd (pisano q)) * t ≡ r [MOD pisano q] ∧
      ¬ q ^ 2 ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q)) ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        ¬ p ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q))

def H2 : Prop :=
  ∀ q r : ℕ, 600 < q → q.Prime → 53 < q → r < pisano q → ¬ q ∣ (Nat.fib (pisano q)).totient →
    ¬ pisano q ∣ 96 → 48 < r → (Odd r → 4 * q < Nat.fib r) →
    (∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient) →
    ¬ q ∣ Nat.fib (r.gcd (pisano q)) →
    ∃ t : ℕ, 0 < t ∧ (r.gcd (pisano q)) * t ≡ r [MOD pisano q] ∧
      ¬ q ^ 2 ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q)) ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] →
        ¬ p ∣ Nat.fib ((r.gcd (pisano q)) * t) / Nat.fib (r.gcd (pisano q))

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q r hlo
  by_cases h : q ≤ 600
  · exact h1 q r hlo h
  · exact h2 q r (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2604_17847_R1_H1_R1_H1_R1_H1_R1_H2_R1
