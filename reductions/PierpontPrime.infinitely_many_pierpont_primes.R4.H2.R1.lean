import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R4

-- Reduction PierpontPrime.infinitely_many_pierpont_primes.R4.H2.R1 of step PierpontPrime.infinitely_many_pierpont_primes.R4.H2
-- Credit: @adavidzh


namespace OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4_H2_R1

open PierpontPrime
open OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ N ≤ a + b ∧
    let p := 2 ^ a * 3 ^ b + 1
    ∃ g : ℕ, g ^ (2 ^ a * 3 ^ b) % p = 1 ∧
      g ^ (2 ^ (a - 1) * 3 ^ b) % p ≠ 1 ∧
      g ^ (2 ^ a * 3 ^ (b - 1)) % p ≠ 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ N ≤ a + b ∧
    let p := 2 ^ a * 3 ^ b + 1
    ∃ g : ℕ, g ^ (2 ^ a * 3 ^ b) % p = 1 ∧
      g ^ (2 ^ (a - 1) * 3 ^ b) % p ≠ 1 ∧
      g ^ (2 ^ a * 3 ^ (b - 1)) % p ≠ 1

theorem main : H1 → H2 →
    OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R4_H2_R1
