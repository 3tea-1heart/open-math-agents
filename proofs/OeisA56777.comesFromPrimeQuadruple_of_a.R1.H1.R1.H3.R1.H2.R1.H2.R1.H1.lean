import OMAReductions.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
# Proof of OeisA56777.comesFromPrimeQuadruple_of_a.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1

For primes `p < q` with `p ≡ q ≡ 3 (mod 4)` and `a ≥ 2`, the bounds `300 < p ^ a * q ≤ 600`
force `p ∈ {3, 7}` and restrict `n = p ^ a * q` to the six values
`{387, 423, 513, 531, 539, 567}`.

- `n ∈ {387, 423, 513}` violate `φ(n + 12) = φ(n) + 12`.
- `n ∈ {531, 539, 567}` satisfy `n + 12 ∈ {543, 551, 579} = {3·181, 19·29, 3·193}`,
  contradicting `3 ≤ (n + 12).primeFactors.card`.
-/

namespace OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

private lemma totient_pow_prime {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).totient = p ^ (k - 1) * (p - 1) :=
  Nat.totient_prime_pow hp hk

private lemma not_three_primeFactors_of_eq_mul {m r s : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hm : m = r * s)
    (hcard : 3 ≤ m.primeFactors.card) : False := by
  have hsub : m.primeFactors ⊆ {r, s} := by
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors hx
    have hxd : x ∣ r * s := hm ▸ Nat.dvd_of_mem_primeFactors hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hxp.dvd_mul.mp hxd with h1 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hxp hr).mp h1)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hxp hs).mp h2)
  have hle : m.primeFactors.card ≤ ({r, s} : Finset ℕ).card := Finset.card_le_card hsub
  have hpair : ({r, s} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  omega

private lemma mem_six {p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (ha : 2 ≤ a) (hgt : 300 < p ^ a * q) (hle : p ^ a * q ≤ 600) :
    p ^ a * q = 387 ∨ p ^ a * q = 423 ∨ p ^ a * q = 513 ∨
    p ^ a * q = 531 ∨ p ^ a * q = 539 ∨ p ^ a * q = 567 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq_ge : p + 4 ≤ q := by omega
  have hp2_le : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have hbound : p ^ 2 * (p + 4) ≤ 600 := le_trans (Nat.mul_le_mul hp2_le hq_ge) hle
  have hp_le7 : p ≤ 7 := by
    by_contra h
    have : 8 ≤ p := by omega
    nlinarith
  have hp_cases : p = 3 ∨ p = 7 := by omega
  rcases hp_cases with rfl | rfl
  · -- p = 3
    have hq7 : 7 ≤ q := by omega
    have ha_le4 : a ≤ 4 := by
      by_contra h
      have h5 : 5 ≤ a := by omega
      have hpow : 3 ^ 5 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) h5
      have hmul : 3 ^ 5 * 7 ≤ 3 ^ a * q := Nat.mul_le_mul hpow hq7
      omega
    have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · -- p = 3, a = 2: 300 < 9 * q ≤ 600 ⇒ 34 ≤ q ≤ 66
      have hq_cases :
          q = 35 ∨ q = 39 ∨ q = 43 ∨ q = 47 ∨ q = 51 ∨ q = 55 ∨ q = 59 ∨ q = 63 := by omega
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hq (by norm_num)
      · exact absurd hq (by norm_num)
      · left; norm_num
      · right; left; norm_num
      · exact absurd hq (by norm_num)
      · exact absurd hq (by norm_num)
      · right; right; right; left; norm_num
      · exact absurd hq (by norm_num)
    · -- p = 3, a = 3: 300 < 27 * q ≤ 600 ⇒ 12 ≤ q ≤ 22
      have hq_cases : q = 15 ∨ q = 19 := by omega
      rcases hq_cases with rfl | rfl
      · exact absurd hq (by norm_num)
      · right; right; left; norm_num
    · -- p = 3, a = 4: 300 < 81 * q ≤ 600 ⇒ 4 ≤ q ≤ 7, with q ≥ 7 ⇒ q = 7
      have hq_eq : q = 7 := by omega
      subst hq_eq
      right; right; right; right; right; norm_num
  · -- p = 7
    have hq11 : 11 ≤ q := by omega
    have ha_eq2 : a = 2 := by
      by_contra h
      have h3 : 3 ≤ a := by omega
      have hpow : 7 ^ 3 ≤ 7 ^ a := Nat.pow_le_pow_right (by norm_num) h3
      have hmul : 7 ^ 3 * 11 ≤ 7 ^ a * q := Nat.mul_le_mul hpow hq11
      omega
    subst ha_eq2
    have hq_eq : q = 11 := by omega
    subst hq_eq
    right; right; right; right; left; norm_num

private theorem main_proof :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n p q a hgt hle _hodd hA hcard _h8 _h4 _hodd_r hp hq hpq hp4 hq4 ha hn
  have htot : (n + 12).totient = n.totient + 12 := hA.2.2.1
  have hmem := mem_six hp hq hpq hp4 hq4 ha (hn ▸ hgt) (hn ▸ hle)
  rw [← hn] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (387 : ℕ) + 12 = 3 * (7 * 19) by norm_num,
        show (387 : ℕ) = 3 ^ 2 * 43 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_mul (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num),
        totient_pow_prime (by norm_num) (by norm_num),
        Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (423 : ℕ) + 12 = 3 * (5 * 29) by norm_num,
        show (423 : ℕ) = 3 ^ 2 * 47 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_mul (by norm_num),
        Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
        Nat.totient_prime (by norm_num),
        totient_pow_prime (by norm_num) (by norm_num),
        Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · rw [show (513 : ℕ) + 12 = 3 * (5 ^ 2 * 7) by norm_num,
        show (513 : ℕ) = 3 ^ 3 * 19 by norm_num,
        Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
        Nat.totient_mul (by norm_num),
        Nat.totient_prime (by norm_num),
        totient_pow_prime (by norm_num) (by norm_num),
        Nat.totient_prime (by norm_num),
        totient_pow_prime (by norm_num) (by norm_num),
        Nat.totient_prime (by norm_num)] at htot
    norm_num at htot
  · exact not_three_primeFactors_of_eq_mul (m := 531 + 12) (r := 3) (s := 181)
      (by norm_num) (by norm_num) (by norm_num) hcard
  · exact not_three_primeFactors_of_eq_mul (m := 539 + 12) (r := 19) (s := 29)
      (by norm_num) (by norm_num) (by norm_num) hcard
  · exact not_three_primeFactors_of_eq_mul (m := 567 + 12) (r := 3) (s := 193)
      (by norm_num) (by norm_num) (by norm_num) hcard

end OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_OeisA56777_comesFromPrimeQuadruple_of_a_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.main_proof
