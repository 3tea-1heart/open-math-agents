import OMAReductions.R_oeis_a272817_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Divisors

/-!
# Eliminating Square Highly Composite Numbers (`oeis-a272817.R1.H2.R1`)

Unconditionally discharges the first conjunct `¬ IsSquare h` of `oeis-a272817.R1.H2` for every
highly composite number `h ≥ 48` with `12 ∣ h` (Ramanujan's theorem that the only square highly
composite numbers are `1, 4, 36`):

- Let `p` be the largest prime factor of `h`. Since `12 ∣ h` and `h` is a square, `v_2(h) ≥ 2`,
  `v_3(h) ≥ 2`, and `v_p(h) ≥ 2` are all even.
- If `p = 3`, then `h = 2^a · 3^b ≥ 48 > 36` forces `(a - 1)(b - 1) ≥ 3`, so `h' = h / 6 · 5 < h`
  has strictly more divisors: `2ab > (a + 1)(b + 1)`.
- If `p ≥ 5` and `v_2(h) = 2`, then `h' = h / p · 4 < h` has strictly more divisors:
  `5c > 3(c + 1)` for `c = v_p(h) ≥ 2`.
- If `p ≥ 5` and `v_2(h) ≥ 4`, Bertrand's postulate gives a prime `q` with `p < q < 2p` (so
  `q ∤ h`), and `h' = h / (2p) · q < h` has strictly more divisors: `2ac > (a + 1)(c + 1)`.

Splits the remaining composite-distance condition cleanly by whether the candidate witness
`h ± k` is prime (`H1`) or a perfect square (`H2`).
-/

namespace OMA.R_oeis_a272817_R1_H2_R1

open OMA.S_oeis_a272817

/-- No composite `k ≥ 4` achieves the minimal distance from a highly composite `h ≥ 48` (`12 ∣ h`)
to a **prime** `h ± k`. -/
def H1 : Prop :=
  ∀ h : ℕ, IsHighlyComposite h → 48 ≤ h → 12 ∣ h →
    ∀ k : ℕ, 4 ≤ k → ¬ k.Prime →
      ((h + k).Prime ∨ (k ≤ h ∧ (h - k).Prime)) →
      ∃ j : ℕ, j < k ∧ (PrimeOrSquare (h + j) ∨ (j ≤ h ∧ PrimeOrSquare (h - j)))

/-- No composite `k ≥ 4` achieves the minimal distance from a highly composite `h ≥ 48` (`12 ∣ h`)
to a **perfect square** `h ± k`. -/
def H2 : Prop :=
  ∀ h : ℕ, IsHighlyComposite h → 48 ≤ h → 12 ∣ h →
    ∀ k : ℕ, 4 ≤ k → ¬ k.Prime →
      (IsSquare (h + k) ∨ (k ≤ h ∧ IsSquare (h - k))) →
      ∃ j : ℕ, j < k ∧ (PrimeOrSquare (h + j) ∨ (j ≤ h ∧ PrimeOrSquare (h - j)))

lemma card_divisors_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  simpa [Nat.card_divisors] using hcop.card_divisors_mul

private lemma card_divisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma even_factorization_of_isSquare {h p : ℕ} (hh : h ≠ 0) (hsq : IsSquare h) :
    Even (h.factorization p) := by
  obtain ⟨m, rfl⟩ := hsq
  have hm : m ≠ 0 := by rintro rfl; exact hh (by simp)
  rw [Nat.factorization_mul hm hm, Finsupp.add_apply]
  exact ⟨m.factorization p, rfl⟩

private lemma two_le_factorization_of_dvd_of_isSquare {h p : ℕ} (hh : h ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ h) (hsq : IsSquare h) : 2 ≤ h.factorization p := by
  have hpos : 0 < h.factorization p := hp.factorization_pos_of_dvd hh hdvd
  obtain ⟨t, ht⟩ := even_factorization_of_isSquare (p := p) hh hsq
  omega

private lemma not_dvd_div_pow_factorization {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    ¬ p ∣ n / p ^ n.factorization p := by
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hdvd : p ^ (n.factorization p + 1) ∣ n := by
    have hmul : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    exact ⟨k, by
      calc n = p ^ n.factorization p * (n / p ^ n.factorization p) := hmul
        _ = p ^ n.factorization p * (p * k) := by rw [hk]
        _ = p ^ (n.factorization p + 1) * k := by rw [pow_succ]; ring⟩
  have hle : n.factorization p + 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  omega

/-- Unconditionally eliminates `IsSquare h` for all highly composite `h ≥ 48` with `12 ∣ h`. -/
theorem not_isSquare_of_isHighlyComposite {h : ℕ} (hhc : IsHighlyComposite h) (h48 : 48 ≤ h)
    (h12 : 12 ∣ h) : ¬ IsSquare h := by
  intro hsq
  have hpos : 0 < h := hhc.1
  have hne : h ≠ 0 := hpos.ne'
  have h2dvd : 2 ∣ h := dvd_trans (by norm_num : 2 ∣ 12) h12
  have h3dvd : 3 ∣ h := dvd_trans (by norm_num : 3 ∣ 12) h12
  have ha2 : 2 ≤ h.factorization 2 :=
    two_le_factorization_of_dvd_of_isSquare hne Nat.prime_two h2dvd hsq
  have hb2 : 2 ≤ h.factorization 3 :=
    two_le_factorization_of_dvd_of_isSquare hne Nat.prime_three h3dvd hsq
  set a := h.factorization 2
  have hpf_ne : h.primeFactors.Nonempty := ⟨2, Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hne⟩⟩
  set p := h.primeFactors.max' hpf_ne
  have hp_mem : p ∈ h.primeFactors := Finset.max'_mem h.primeFactors hpf_ne
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hpdvd : p ∣ h := (Nat.mem_primeFactors.mp hp_mem).2.1
  have h3mem : 3 ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hne⟩
  have h3le : 3 ≤ p := Finset.le_max' h.primeFactors 3 h3mem
  by_cases hp3 : p = 3
  · -- Case p = 3: h = 2^a * 3^b ≥ 48 > 36; replace 2 * 3 = 6 by 5.
    set b := h.factorization 3
    have hsplit : h = 2 ^ a * 3 ^ b := by
      have hprod := Nat.prod_factorization_pow_eq_self hne
      have hsub : h.factorization.support ⊆ ({2, 3} : Finset ℕ) := by
        intro r hr
        have hr' : r ∈ h.primeFactors := by rwa [← Nat.support_factorization]
        have hr_prime : r.Prime := (Nat.mem_primeFactors.mp hr').1
        have hr_le : r ≤ 3 := hp3 ▸ Finset.le_max' h.primeFactors r hr'
        have hr2 : 2 ≤ r := hr_prime.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [← hprod, Finsupp.prod_of_support_subset h.factorization hsub _ (fun _ _ => pow_zero _)]
      rw [Finset.prod_pair (by norm_num : (2 : ℕ) ≠ 3)]
    have hgt36 : ¬ (a = 2 ∧ b = 2) := by
      rintro ⟨ha, hb⟩
      rw [hsplit, ha, hb] at h48
      norm_num at h48
    have ha_even : Even a := even_factorization_of_isSquare hne hsq
    have hb_even : Even b := even_factorization_of_isSquare hne hsq
    have hab_big : (a + 1) * (b + 1) < a * b * 2 := by
      have hcases : 4 ≤ a ∨ 4 ≤ b := by
        obtain ⟨s, hs⟩ := ha_even
        obtain ⟨t, ht⟩ := hb_even
        by_contra hcon
        push Not at hcon
        exact hgt36 ⟨by omega, by omega⟩
      rcases hcases with ha4 | hb4 <;> nlinarith
    let h' : ℕ := 2 ^ (a - 1) * 3 ^ (b - 1) * 5
    have hh'_pos : 0 < h' := by positivity
    have hh'_lt : h' < h := by
      have h1 : 2 ^ a = 2 ^ (a - 1) * 2 := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      have h2 : 3 ^ b = 3 ^ (b - 1) * 3 := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      rw [hsplit, h1, h2]
      have hpos' : 0 < 2 ^ (a - 1) * 3 ^ (b - 1) := by positivity
      calc h' = 2 ^ (a - 1) * 3 ^ (b - 1) * 5 := rfl
        _ < 2 ^ (a - 1) * 3 ^ (b - 1) * 6 := by nlinarith
        _ = 2 ^ (a - 1) * 2 * (3 ^ (b - 1) * 3) := by ring
    have hcard_h : h.divisors.card = (a + 1) * (b + 1) := by
      rw [hsplit, card_divisors_mul_of_coprime
        (((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)).pow a b),
        card_divisors_prime_pow Nat.prime_two, card_divisors_prime_pow Nat.prime_three]
    have hcard_h' : h'.divisors.card = a * b * 2 := by
      have hc23 : (2 ^ (a - 1)).Coprime (3 ^ (b - 1)) :=
        ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num)).pow _ _
      have hc25 : (2 ^ (a - 1)).Coprime 5 :=
        ((Nat.coprime_primes Nat.prime_two (by norm_num)).mpr (by norm_num)).pow_left _
      have hc35 : (3 ^ (b - 1)).Coprime 5 :=
        ((Nat.coprime_primes Nat.prime_three (by norm_num)).mpr (by norm_num)).pow_left _
      rw [card_divisors_mul_of_coprime (hc25.mul_left hc35),
        card_divisors_mul_of_coprime hc23,
        card_divisors_prime_pow Nat.prime_two,
        card_divisors_prime_pow Nat.prime_three,
        show (5 : ℕ) = 5 ^ 1 by norm_num,
        card_divisors_prime_pow (by norm_num : Nat.Prime 5),
        show a - 1 + 1 = a by omega,
        show b - 1 + 1 = b by omega]
    have hlt_card := hhc.2 h' hh'_pos hh'_lt
    rw [hcard_h, hcard_h'] at hlt_card
    exact absurd hlt_card (not_lt.mpr hab_big.le)
  · -- Case p ≥ 5: isolate 2^a * p^c from the remaining coprime part m.
    have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; norm_num at hp
      omega
    set c := h.factorization p
    have hc2 : 2 ≤ c := two_le_factorization_of_dvd_of_isSquare hne hp hpdvd hsq
    set m1 := h / 2 ^ a
    have h2pow_dvd : 2 ^ a ∣ h := Nat.ordProj_dvd h 2
    have hm1_eq : h = 2 ^ a * m1 := (Nat.mul_div_cancel' h2pow_dvd).symm
    have h2_ndvd_m1 : ¬ 2 ∣ m1 := not_dvd_div_pow_factorization hne Nat.prime_two
    have hcop_2_m1 : (2 ^ a).Coprime m1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m1).pow_left a
    have hm1_ne : m1 ≠ 0 := fun h0 => hne (by rw [hm1_eq, h0, mul_zero])
    have hp_val_m1 : m1.factorization p = c := by
      have hf : h.factorization p = (2 ^ a).factorization p + m1.factorization p := by
        rw [hm1_eq, Nat.factorization_mul (by positivity) hm1_ne, Finsupp.add_apply]
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by omega)] at hf
      omega
    set m := m1 / p ^ c
    have hppow_dvd : p ^ c ∣ m1 := by
      rw [← hp_val_m1]
      exact Nat.ordProj_dvd m1 p
    have hm_eq : m1 = p ^ c * m := (Nat.mul_div_cancel' hppow_dvd).symm
    have hsplit : h = 2 ^ a * p ^ c * m := by rw [hm1_eq, hm_eq, mul_assoc]
    have hm_ne : m ≠ 0 := fun h0 => hne (by rw [hsplit, h0, mul_zero])
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
    have h2_ndvd_m : ¬ 2 ∣ m := fun hd => h2_ndvd_m1 (hm_eq ▸ dvd_mul_of_dvd_right hd _)
    have hp_ndvd_m : ¬ p ∣ m := by
      have hm_def : m = m1 / p ^ m1.factorization p := by
        change m1 / p ^ c = m1 / p ^ m1.factorization p
        rw [hp_val_m1]
      rw [hm_def]
      exact not_dvd_div_pow_factorization hm1_ne hp
    have hcop_2_p : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hcop_2_m : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_m
    have hcop_p_m : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hp_ndvd_m
    have hcard_h : h.divisors.card = (a + 1) * (c + 1) * m.divisors.card := by
      rw [hsplit, card_divisors_mul_of_coprime ((hcop_2_m.pow_left a).mul_left (hcop_p_m.pow_left c)),
        card_divisors_mul_of_coprime (hcop_2_p.pow a c),
        card_divisors_prime_pow Nat.prime_two,
        card_divisors_prime_pow hp]
    have hm_card_pos : 0 < m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm_ne⟩
    by_cases ha_eq2 : a = 2
    · -- Subcase v_2(h) = 2: replace p by 4 < p.
      let h' : ℕ := 2 ^ (a + 2) * p ^ (c - 1) * m
      have hh'_pos : 0 < h' := by positivity
      have hh'_lt : h' < h := by
        have hpc : p ^ c = p ^ (c - 1) * p := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
        dsimp only [h']
        rw [hsplit, hpc, show 2 ^ (a + 2) = 2 ^ a * 4 by rw [pow_add]; norm_num]
        have hpos' : 0 < 2 ^ a * p ^ (c - 1) * m := by positivity
        nlinarith
      have hcard_h' : h'.divisors.card = (a + 3) * c * m.divisors.card := by
        rw [card_divisors_mul_of_coprime
          ((hcop_2_m.pow_left (a + 2)).mul_left (hcop_p_m.pow_left (c - 1))),
          card_divisors_mul_of_coprime (hcop_2_p.pow (a + 2) (c - 1)),
          card_divisors_prime_pow Nat.prime_two,
          card_divisors_prime_pow hp]
        congr 1; congr 1 <;> omega
      have hlt_card := hhc.2 h' hh'_pos hh'_lt
      rw [hcard_h, hcard_h', ha_eq2] at hlt_card
      nlinarith
    · -- Subcase v_2(h) ≥ 4: by Bertrand take prime q ∈ (p, 2p) and replace 2 * p by q.
      have ha4 : 4 ≤ a := by
        obtain ⟨s, hs⟩ := even_factorization_of_isSquare (p := 2) hne hsq
        omega
      obtain ⟨q, hq_prime, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
      have hq_lt : q < 2 * p := by
        by_contra hge
        have hqeq : q = 2 * p := by omega
        subst hqeq
        rcases hq_prime.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 p) with h1 | h2 <;> omega
      have hq_ndvd_h : ¬ q ∣ h := by
        intro hdvd
        have hq_mem : q ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hne⟩
        have hq_le : q ≤ p := Finset.le_max' h.primeFactors q hq_mem
        omega
      have hq_ndvd_m : ¬ q ∣ m := fun hd => hq_ndvd_h (hsplit ▸ dvd_mul_of_dvd_right hd _)
      have hcop_2_q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq_prime).mpr (by omega)
      have hcop_p_q : Nat.Coprime p q := (Nat.coprime_primes hp hq_prime).mpr (by omega)
      have hcop_q_m : Nat.Coprime q m := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m
      let h' : ℕ := 2 ^ (a - 1) * p ^ (c - 1) * q * m
      have hq_pos : 0 < q := hq_prime.pos
      have hh'_pos : 0 < h' := by positivity
      have hh'_lt : h' < h := by
        have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
        have hpc : p ^ c = p ^ (c - 1) * p := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
        rw [hsplit, h2a, hpc]
        have hpos' : 0 < 2 ^ (a - 1) * p ^ (c - 1) * m := by positivity
        calc h' = (2 ^ (a - 1) * p ^ (c - 1) * m) * q := by ring
          _ < (2 ^ (a - 1) * p ^ (c - 1) * m) * (2 * p) := Nat.mul_lt_mul_of_pos_left hq_lt hpos'
          _ = 2 ^ (a - 1) * 2 * (p ^ (c - 1) * p) * m := by ring
      have hcard_h' : h'.divisors.card = a * c * 2 * m.divisors.card := by
        rw [card_divisors_mul_of_coprime
          (((hcop_2_m.pow_left (a - 1)).mul_left (hcop_p_m.pow_left (c - 1))).mul_left hcop_q_m),
          card_divisors_mul_of_coprime ((hcop_2_q.pow_left (a - 1)).mul_left (hcop_p_q.pow_left (c - 1))),
          card_divisors_mul_of_coprime (hcop_2_p.pow (a - 1) (c - 1)),
          card_divisors_prime_pow Nat.prime_two,
          card_divisors_prime_pow hp,
          show q = q ^ 1 by simp,
          card_divisors_prime_pow hq_prime,
          show a - 1 + 1 = a by omega,
          show c - 1 + 1 = c by omega]
      have hlt_card := hhc.2 h' hh'_pos hh'_lt
      rw [hcard_h, hcard_h'] at hlt_card
      have hineq : (a + 1) * (c + 1) < a * c * 2 := by nlinarith
      exact absurd hlt_card (not_lt.mpr (Nat.mul_le_mul_right _ hineq.le))

theorem main : H1 → H2 → OMA.R_oeis_a272817_R1.H2 := by
  intro h1 h2 h hhc h48 h12
  refine ⟨not_isSquare_of_isHighlyComposite hhc h48 h12, ?_⟩
  intro k hk4 hnp hps
  rcases hps with (hp | hsq) | ⟨hle, hp | hsq⟩
  · exact h1 h hhc h48 h12 k hk4 hnp (Or.inl hp)
  · exact h2 h hhc h48 h12 k hk4 hnp (Or.inl hsq)
  · exact h1 h hhc h48 h12 k hk4 hnp (Or.inr ⟨hle, hp⟩)
  · exact h2 h hhc h48 h12 k hk4 hnp (Or.inr ⟨hle, hsq⟩)

end OMA.R_oeis_a272817_R1_H2_R1
