import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

/-!
# Minimum Composite Lower Bounds (`65 ≤ c` Odd, `130 ≤ c` Even) and Parity Split for Markov Uniqueness (`R1.H3`)

Unconditionally proves that any positive integer `c` with at least two distinct odd prime factors
all congruent to `1 (mod 4)` satisfies `65 ≤ c` (since the two smallest primes `≡ 1 mod 4` are
`5` and `13`), and if `Even c` then `130 ≤ c` (since `2 * 5 * 13 = 130 ∣ c`). Splits
`wp-uniqueness-conjecture-for-markov-numbers.R1.H3` into:
- `H1`: odd multi-prime Markov numbers (`Odd c`, `65 ≤ c`);
- `H2`: twice-odd multi-prime Markov numbers (`Even c`, `c % 4 = 2`, `130 ≤ c`).
-/

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R3

private lemma five_le_of_prime_mod4_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) : 5 ≤ p := by
  by_contra hlt
  interval_cases p
  all_goals first | omega | exact absurd hp (by decide)

private lemma thirteen_le_of_prime_mod4_eq_one_gt_five {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 1) (hgt : 5 < p) : 13 ≤ p := by
  by_contra hlt
  interval_cases p
  all_goals first | omega | exact absurd hp (by decide)

private lemma sixtyfive_le_of_two_odd_primes_mod4 {c : ℕ}
    (h2 : 2 ≤ (c.primeFactors.erase 2).card)
    (hmod : ∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) :
    65 ≤ c ∧ (Even c → 130 ≤ c) := by
  have hlt1 : 1 < (c.primeFactors.erase 2).card := by omega
  obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ := Finset.one_lt_card.mp hlt1
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_mem).1
  have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq_mem).1
  have hp_pf : p ∈ c.primeFactors := (Finset.mem_erase.mp hp_mem).2
  have hq_pf : q ∈ c.primeFactors := (Finset.mem_erase.mp hq_mem).2
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp_pf
  have hq_dvd : q ∣ c := Nat.dvd_of_mem_primeFactors hq_pf
  have hc_ne0 : c ≠ 0 := by
    intro h0
    subst h0
    simp at hp_pf
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc_ne0
  have hp5 : 5 ≤ p := five_le_of_prime_mod4_eq_one hp_prime (hmod p hp_pf hp_ne2)
  have hq5 : 5 ≤ q := five_le_of_prime_mod4_eq_one hq_prime (hmod q hq_pf hq_ne2)
  have h65_pq : 65 ≤ p * q := by
    by_cases hp_eq5 : p = 5
    · have hq13 : 13 ≤ q :=
        thirteen_le_of_prime_mod4_eq_one_gt_five hq_prime (hmod q hq_pf hq_ne2) (by omega)
      nlinarith
    · have hp13 : 13 ≤ p :=
        thirteen_le_of_prime_mod4_eq_one_gt_five hp_prime (hmod p hp_pf hp_ne2) (by omega)
      nlinarith
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hpq_dvd : p * q ∣ c := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have h65_c : 65 ≤ c := le_trans h65_pq (Nat.le_of_dvd hc_pos hpq_dvd)
  refine ⟨h65_c, fun hev => ?_⟩
  have h2_dvd : 2 ∣ c := even_iff_two_dvd.mp hev
  have hcop2p : (2 : ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp_prime).mpr hp_ne2.symm
  have hcop2q : (2 : ℕ).Coprime q := (Nat.coprime_primes Nat.prime_two hq_prime).mpr hq_ne2.symm
  have hcop2pq : (2 : ℕ).Coprime (p * q) := hcop2p.mul_right hcop2q
  have h2pq_dvd : 2 * (p * q) ∣ c := hcop2pq.mul_dvd_of_dvd_of_dvd h2_dvd hpq_dvd
  exact le_trans (by omega : 130 ≤ 2 * (p * q)) (Nat.le_of_dvd hc_pos h2pq_dvd)

/-- Odd multi-prime composite Markov numbers (`Odd c`, `65 ≤ c`, all prime factors `≡ 1 mod 4`). -/
def H1 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    Odd c → 65 ≤ c → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    a = a' ∧ b = b'

/-- Twice-odd multi-prime composite Markov numbers (`Even c`, `c % 4 = 2`, `130 ≤ c`). -/
def H2 : Prop :=
  ∀ a b c a' b' : ℕ,
    IsNormalizedMarkovTriple a b c →
    IsNormalizedMarkovTriple a' b' c →
    Even c → c % 4 = 2 → 130 ≤ c → 2 ≤ (c.primeFactors.erase 2).card →
    (∀ p ∈ c.primeFactors, p ≠ 2 → p % 4 = 1) →
    a = a' ∧ b = b'

theorem main : H1 → H2 → OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H3 := by
  intro h1 h2 a b c a' b' hm hm' hc4 h2pf hmod
  obtain ⟨h65, h130⟩ := sixtyfive_le_of_two_odd_primes_mod4 h2pf hmod
  rcases Nat.even_or_odd c with hev | hodd
  · have hc2 : c % 4 = 2 := by
      rcases hev with ⟨m, hm_eq⟩
      omega
    exact h2 a b c a' b' hm hm' hev hc2 (h130 hev) h2pf hmod
  · exact h1 a b c a' b' hm hm' hodd h65 h2pf hmod

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1_H3_R3
