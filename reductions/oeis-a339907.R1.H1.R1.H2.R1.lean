import OMAReductions.R_oeis_a339907_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a339907_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → Odd n → Squarefree n → 3 ≤ n.primeFactors.card → n.primeFactors.card ≤ 14 →
    2 ≤ k → (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) → k * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a339907_R1_H1_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a339907_R1_H1_R1_H2_R1
