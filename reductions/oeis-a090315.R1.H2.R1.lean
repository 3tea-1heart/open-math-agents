import OMAReductions.R_oeis_a090315_R1

namespace OMA.R_oeis_a090315_R1_H2_R1

open OMA.S_oeis_a090315

/-- Prime divisor-count classification: any positive integer `k` with prime divisor count `p` is necessarily a pure `(p - 1)`-th power `q^(p - 1)` of a prime `q`. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k → (Nat.divisors k).card = p →
    ∃ q : ℕ, q.Prime ∧ k = q ^ (p - 1)

/-- Infinitely many primes `p` admit no pair of primes `q, r` whose `(p - 1)`-th powers are base-10 digit reversals `revNum (q^(p - 1)) = r^(p - 1)`. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ revNum (q ^ (p - 1)) = r ^ (p - 1)}

theorem main : H1 → H2 → OMA.R_oeis_a090315_R1.H2 := by
  intro h1 h2
  refine h2.mono ?_
  intro p hp
  rcases hp with ⟨hp_prime, hno⟩
  refine ⟨hp_prime.pos, ?_⟩
  rintro ⟨k, hk, hdk, hdr⟩
  obtain ⟨q, hq, rfl⟩ := h1 p k hp_prime hk hdk
  have hrev_pos : 0 < revNum (q ^ (p - 1)) := by
    by_contra hle
    have hz : revNum (q ^ (p - 1)) = 0 := by omega
    rw [hz, Nat.divisors_zero, Finset.card_empty] at hdr
    exact hp_prime.ne_zero hdr.symm
  obtain ⟨r, hr, hrev_eq⟩ := h1 p (revNum (q ^ (p - 1))) hp_prime hrev_pos hdr
  exact hno ⟨q, r, hq, hr, hrev_eq⟩

end OMA.R_oeis_a090315_R1_H2_R1
