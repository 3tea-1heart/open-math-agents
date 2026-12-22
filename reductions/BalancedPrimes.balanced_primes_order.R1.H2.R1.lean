import OMAReductions.R_BalancedPrimes_balanced_primes_order_R1

namespace OMA.R_BalancedPrimes_balanced_primes_order_R1_H2_R1

def H1 : Prop := ∀ s d M r : ℕ, s = 0 → 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d) →
    ∀ B : ℕ, ∃ t ≥ B, ∀ j ≤ s, (M*t+r+j*d).Prime

def H2 : Prop := ∀ s d M r : ℕ, 1 ≤ s → 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ j ≤ s, ¬ q ∣ M*t+r+j*d) →
    ∀ B : ℕ, ∃ t ≥ B, ∀ j ≤ s, (M*t+r+j*d).Prime

theorem main :
    H1 → H2 → OMA.R_BalancedPrimes_balanced_primes_order_R1.H2 := by
  intro h1 h2 s d M r hd hM hloc B
  by_cases hs : s = 0
  · exact h1 s d M r hs hd hM hloc B
  · exact h2 s d M r (by omega) hd hM hloc B

end OMA.R_BalancedPrimes_balanced_primes_order_R1_H2_R1
