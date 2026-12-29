import OMAReductions.R_oeis_a342358_R1

-- Reduction oeis-a342358.R1.H2.R1 of step oeis-a342358.R1.H2
-- Credit: @para1lel
-- Source: Sudharsan Rajendiran's conjecture on OEIS A342358, https://oeis.org/A342358
-- The parent reduction and the bridges sigma_eq and tau_eq are by @Value-DD.

namespace OMA.R_oeis_a342358_R1_H2_R1

/- Put e_p = ν_p(m). At odd exponents harmonicity forces p ≡ 1 (mod 4).
   Balancedness then requires some e_p ≡ 7 (mod 8) unless every prime has
   p ≡ 5 and e_p ≡ 3 (mod 8). In the latter case the normalized sums of
   divisors force an even number k of primes and τ ≥ 12^k. Since σ/φ is an
   odd integer greater than one, the product of (p/(p−1))² must be at least
   3. A kernel-checked small-prime sieve forces k ≥ 116. -/

/-- An exponent giving at least three factors of two in the divisor count,
    subject to the global two-adic constraint. -/
def H1 : Prop :=
  ∀ m : ℕ, OMA.S_oeis_a342358.IsTerm m → Odd m → 3 ≤ m.primeFactors.card →
    ¬ Squarefree m → ¬ IsSquare m →
    (∀ p ∈ m.primeFactors, Odd (m.factorization p) → p % 4 = 1) →
    (∑ p ∈ m.primeFactors, (p-1).factorization 2) ≤
      (∑ p ∈ m.primeFactors, (m.factorization p+1).factorization 2) →
    (∃ p ∈ m.primeFactors, m.factorization p % 8 = 7) → False

/-- Uniform residues. A prime divisor q_p ≡ 3 mod 4 of each (p+1)/2
    must be absorbed by the odd part of τ, counting multiplicity. -/
def H2 : Prop :=
  ∀ m : ℕ, OMA.S_oeis_a342358.IsTerm m → Odd m →
    (∀ p ∈ m.primeFactors, p % 8 = 5 ∧ m.factorization p % 8 = 3) →
    Even m.primeFactors.card → 116 ≤ m.primeFactors.card →
    3 * m.totient ≤ ArithmeticFunction.sigma 1 m →
    12^m.primeFactors.card ≤ ArithmeticFunction.sigma 0 m →
    (∃ q : ℕ → ℕ, (∀ p ∈ m.primeFactors, (q p).Prime ∧ q p % 4 = 3 ∧ q p ∣ (1+p)/2) ∧
      (∏ p ∈ m.primeFactors, q p) ∣ ∏ p ∈ m.primeFactors, ((m.factorization p+1)/4)) →
    False

open ArithmeticFunction Finset

section
variable {m p : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec495d6927dec6e707eaf615c9990e85c7a5280d/reductions/OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @rickmanelius
/-- Pairing consecutive terms: `∑_{i < 2m} q^i = (1 + q) ∑_{j < m} (q^2)^j`. -/
private lemma geom_pair (q m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), q ^ i = (1 + q) * ∑ j ∈ Finset.range m, (q ^ 2) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec495d6927dec6e707eaf615c9990e85c7a5280d/reductions/OeisA1599.eq_one_of_odd_of_a.R1.H2.R1.lean (via LTS Wiki)
-- Credit: @rickmanelius
/-- For odd `q`, `ν₂(m) ≤ ν₂(1 + q + ⋯ + q^(m-1))`, strictly when `q ≡ 3 (mod 4)` and `m` is
even. -/
private lemma geom_two_adic : ∀ m q : ℕ, 0 < m → q % 2 = 1 →
    padicValNat 2 m ≤ padicValNat 2 (∑ i ∈ Finset.range m, q ^ i) ∧
    (q % 4 = 3 → 2 ∣ m → padicValNat 2 m < padicValNat 2 (∑ i ∈ Finset.range m, q ^ i)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hm hq
    rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hodd
    · have hm2 : m = 2 * m' := by omega
      have hm'pos : 0 < m' := by omega
      have hq2 : (q ^ 2) % 2 = 1 := Nat.odd_iff.1 ((Nat.odd_iff.2 hq).pow)
      obtain ⟨h1, -⟩ := ih m' (by omega) (q ^ 2) hm'pos hq2
      have hS : ∑ i ∈ Finset.range m, q ^ i = (1 + q) * ∑ j ∈ Finset.range m', (q ^ 2) ^ j := by
        rw [hm2]
        exact geom_pair q m'
      have hpos : 0 < ∑ j ∈ Finset.range m', (q ^ 2) ^ j :=
        Finset.sum_pos (fun j _ => pow_pos (pow_pos (by omega) 2) j)
          ⟨0, Finset.mem_range.2 hm'pos⟩
      have hv : padicValNat 2 (∑ i ∈ Finset.range m, q ^ i) =
          padicValNat 2 (1 + q) + padicValNat 2 (∑ j ∈ Finset.range m', (q ^ 2) ^ j) := by
        rw [hS, padicValNat.mul (by omega) hpos.ne']
      have hvm : padicValNat 2 m = 1 + padicValNat 2 m' := by
        rw [hm2, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
      have h1q : 1 ≤ padicValNat 2 (1 + q) := one_le_padicValNat_of_dvd (by omega) (by omega)
      constructor
      · omega
      · intro hq4 _
        have h4 : 2 ^ 2 ∣ 1 + q := by
          rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
          omega
        have h2q : 2 ≤ padicValNat 2 (1 + q) := (padicValNat_dvd_iff_le (by omega)).1 h4
        omega
    · have hv0 : padicValNat 2 m = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        obtain ⟨k, hk⟩ := hodd
        omega
      constructor
      · rw [hv0]
        exact Nat.zero_le _
      · intro _ h2
        exfalso
        obtain ⟨k, hk⟩ := hodd
        omega

private lemma sigma_product (hm : 0 < m) :
    sigma 1 m = ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p+1), p^i := by
  rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hm.ne',
    Finsupp.prod, Nat.support_factorization]
  exact prod_congr rfl fun _ hp => sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

private lemma tau_product (hm : 0 < m) :
    sigma 0 m = ∏ p ∈ m.primeFactors, (m.factorization p+1) := by
  rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hm.ne',
    Finsupp.prod, Nat.support_factorization]
  exact prod_congr rfl fun _ hp => sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

private lemma parity_budget (hm : 0 < m) (ho : Odd m)
    (hb : m.totient ∣ sigma 1 m) (hh : sigma 1 m ∣ m * sigma 0 m) :
    (∀ p ∈ m.primeFactors, Odd (m.factorization p) → p % 4 = 1) ∧
    (∑ p ∈ m.primeFactors, (p-1).factorization 2) ≤
      ∑ p ∈ m.primeFactors, (m.factorization p+1).factorization 2 := by
  have h0 := (sigma_pos 0 m hm.ne').ne'
  have h1 := (sigma_pos 1 m hm.ne').ne'
  have h2 : (sigma 1 m).factorization 2 ≤ (sigma 0 m).factorization 2 := by
    have v := (Nat.factorization_le_iff_dvd h1 (mul_ne_zero hm.ne' h0)).mpr hh 2
    rw [Nat.factorization_mul hm.ne' h0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp ho)),
      zero_add] at v
    exact v
  have ht : (sigma 0 m).factorization 2 =
      ∑ p ∈ m.primeFactors, (m.factorization p+1).factorization 2 := by
    rw [tau_product hm]
    exact Nat.factorization_prod_apply fun p _ => Nat.succ_ne_zero _
  constructor
  · intro p hp he
    have po : ∀ q ∈ m.primeFactors, q % 2 = 1 :=
      fun q hq => Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    by_contra h
    have hp4 : p % 4 = 3 := by have := po p hp; omega
    have gs : ∀ q ∈ m.primeFactors, (∑ i ∈ range (m.factorization q+1), q^i) ≠ 0 := by
      intro q hq
      apply ne_of_gt
      exact sum_pos (fun _ _ => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
        ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
    rw [sigma_product hm, Nat.factorization_prod_apply gs, ht] at h2
    apply h2.not_gt
    apply sum_lt_sum
    · intro q hq
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
      exact (geom_two_adic _ q (Nat.succ_pos _) (po q hq)).1
    · refine ⟨p, hp, ?_⟩
      rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two]
      obtain ⟨e, he⟩ := he
      exact (geom_two_adic _ p (Nat.succ_pos _) (po p hp)).2 hp4 (by omega)
  · have hp : ∀ p ∈ m.primeFactors, p-1 ≠ 0 :=
      fun p hp => (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt).ne'
    have hd : (∏ p ∈ m.primeFactors, (p-1)) ∣ sigma 1 m := by
      rw [Nat.totient_eq_div_primeFactors_mul] at hb
      exact dvd_trans (dvd_mul_left _ _) hb
    have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hp) h1).mpr hd 2
    rw [Nat.factorization_prod_apply hp] at v
    exact v.trans (h2.trans_eq ht)

private lemma small_exponents (ho : Odd m)
    (hodd : ∀ p ∈ m.primeFactors, Odd (m.factorization p) → p % 4 = 1)
    (hv : (∑ p ∈ m.primeFactors, (p-1).factorization 2) ≤
      ∑ p ∈ m.primeFactors, (m.factorization p+1).factorization 2)
    (hsmall : ¬ ∃ p ∈ m.primeFactors, m.factorization p % 8 = 7) :
    ∀ p ∈ m.primeFactors, p % 8 = 5 ∧ m.factorization p % 8 = 3 := by
  have local_bound : ∀ p ∈ m.primeFactors,
      (m.factorization p+1).factorization 2 ≤ (p-1).factorization 2 ∧
      ((m.factorization p+1).factorization 2 = (p-1).factorization 2 →
        p % 8 = 5 ∧ m.factorization p % 8 = 3) := by
    intro p hp
    have po := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
    have pp := (Nat.prime_of_mem_primeFactors hp).two_le
    have pn : p-1 ≠ 0 := by omega
    have an := Nat.succ_ne_zero (m.factorization p)
    have a := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) pn
    have b := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) pn
    have c := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) pn
    have d := Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) an
    have e := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) an
    have f := Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) an
    have h4 : m.factorization p % 2 = 1 → p % 4 = 1 :=
      fun h => hodd p hp (Nat.odd_iff.mpr h)
    have h8 : m.factorization p % 8 ≠ 7 := fun h => hsmall ⟨p, hp, h⟩
    norm_num at a b c d e f
    omega
  have hle := fun p hp => (local_bound p hp).1
  have he := (sum_eq_sum_iff_of_le hle).mp (le_antisymm (sum_le_sum hle) hv)
  exact fun p hp => (local_bound p hp).2 (he p hp)

private lemma four_block {e : ℕ}
    (hp : p % 8 = 5) (he : e % 8 = 3) :
    let t := (e+1)/4
    let V := ((1+p)/2) * ((1+p^2)/2) * ∑ i ∈ range t, ((p^2)^2)^i
    e+1 = 4*t ∧ Odd t ∧
      (∑ i ∈ range (e+1), p^i) = 4*V ∧ V ≡ 3*t [MOD 4] ∧ (1+p)/2 ∣ V := by
  let t := (e+1)/4
  have ht : e+1 = 4*t := by dsimp [t]; omega
  have hp2 : p^2 % 8 = 1 := by rw [Nat.pow_mod, hp]
  have hp4 : (p^2)^2 % 8 = 1 := by rw [Nat.pow_mod (p^2), hp2]
  have h1 : (1+p)/2 ≡ 3 [MOD 4] := by change (1+p)/2 % 4 = 3 % 4; omega
  have h2 : (1+p^2)/2 ≡ 1 [MOD 4] := by change (1+p^2)/2 % 4 = 1 % 4; omega
  have h3 : (p^2)^2 ≡ 1 [MOD 4] := by change (p^2)^2 % 4 = 1 % 4; omega
  have h4 : (∑ i ∈ range t, ((p^2)^2)^i) ≡ t [MOD 4] := by
    have g : (∑ i ∈ range t, ((p^2)^2)^i) ≡ ∑ _i ∈ range t, 1 [MOD 4] :=
      Nat.ModEq.sum fun i _ => by simpa using h3.pow i
    simpa using g
  refine ⟨ht, Nat.odd_iff.mpr (by omega), ?_, ?_, ?_⟩
  · have E : e+1 = 2*(2*t) := by omega
    calc
      _ = ∑ i ∈ range (2*(2*t)), p^i := by rw [← E]
      _ = _ := by
        rw [geom_pair, geom_pair]
        conv_lhs => rw [show 1+p = 2*((1+p)/2) by omega, show 1+p^2 = 2*((1+p^2)/2) by omega]
        dsimp only [t]
        ring
  · simpa only [mul_one] using (h1.mul h2).mul h4
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private lemma three_factor {x : ℕ} (h : x % 4 = 3) :
    ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    obtain ⟨r, hr⟩ := Nat.minFac_dvd x
    by_cases hq : x.minFac % 4 = 3
    · exact ⟨_, hp, hq, Nat.minFac_dvd _⟩
    have e : x % 4 = x.minFac % 4 * (r % 4) % 4 := by
      calc
        _ = (x.minFac*r) % 4 := congrArg (· % 4) hr
        _ = _ := Nat.mul_mod _ _ _
    have rr : r % 4 = 3 := by
      have a := Nat.mod_lt x.minFac (by decide : 0 < 4)
      have b := Nat.mod_lt r (by decide : 0 < 4)
      interval_cases k : x.minFac % 4 <;> interval_cases j : r % 4 <;> omega
    have l := Nat.mul_le_mul_right r hp.two_le
    obtain ⟨q, hq', hq4, hqd⟩ := ih r (by omega) rr
    exact ⟨q, hq', hq4, hqd.trans (by rw [hr]; exact dvd_mul_left _ _)⟩

private lemma residue_of_dvd {a : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p % 8 = 5) (hd : a ∣ m) : a ≡ 1 [MOD 4] := by
  have ha := (Nat.pos_of_dvd_of_pos hd hm).ne'
  have hpow : (∏ p ∈ a.primeFactors, p^(a.factorization p)) ≡
      ∏ _p ∈ a.primeFactors, 1 [MOD 4] := by
    apply Nat.ModEq.prod
    intro p hp
    have e := h p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hd, hm.ne'⟩)
    have e' : p ≡ 1 [MOD 4] := by change p % 4 = 1 % 4; omega
    simpa using e'.pow (a.factorization p)
  have e := Nat.prod_factorization_pow_eq_self ha
  rw [Finsupp.prod, Nat.support_factorization] at e
  simpa only [e, prod_const_one] using hpow

private lemma three_power_even {k : ℕ} (he : 3^k ≡ 1 [MOD 4]) : Even k := by
  by_contra hn
  obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hn
  rw [ha, pow_succ, pow_mul] at he
  have e : (3^2 : ℕ) ≡ 1 [MOD 4] := by decide
  have g : (3 : ℕ) ≡ 1 [MOD 4] := by
    simpa using ((e.pow a).mul_right 3).symm.trans he
  exact (by decide : ¬ (3 : ℕ) ≡ 1 [MOD 4]) g

private lemma normalized_residues {s : Finset ℕ} {t V : ℕ → ℕ} {a : ℕ}
    (ht : ∀ p ∈ s, Odd (t p))
    (hv : ∀ p ∈ s, V p ≡ 3*t p [MOD 4])
    (ha : a ≡ 1 [MOD 4])
    (he : (∏ p ∈ s, V p) = (∏ p ∈ s, t p) * a) :
    Even s.card := by
  have h : (∏ p ∈ s, V p) ≡ ∏ p ∈ s, (3*t p) [MOD 4] := Nat.ModEq.prod hv
  rw [he, prod_mul_distrib, prod_const] at h
  have g : 3^s.card * (∏ p ∈ s, t p) ≡ 1 * (∏ p ∈ s, t p) [MOD 4] := by
    rw [mul_comm 1]
    exact h.symm.trans (ha.mul_left _)
  have cop : Nat.Coprime 4 (∏ p ∈ s, t p) := by
    have e := Nat.Coprime.prod_left (t := s) (s := t)
      (fun p hp => Nat.coprime_two_right.mpr (ht p hp))
    exact e.symm.pow_left 2
  exact three_power_even (Nat.ModEq.cancel_right_of_coprime cop.gcd_eq_one g)

private lemma forced_odd_factors {s : Finset ℕ} {V : ℕ → ℕ}
    (hs : s = m.primeFactors) (hm : 0 < m)
    (h : ∀ p ∈ s, p % 8 = 5)
    (hV : ∀ p ∈ s, (1+p)/2 ∣ V p)
    {T a : ℕ} (ha : a ∣ m) (he : (∏ p ∈ s, V p) = T * a)
    (hT : 0 < T) :
    3^s.card ≤ T ∧
      ∃ q : ℕ → ℕ, (∀ p ∈ s, (q p).Prime ∧ q p % 4 = 3 ∧ q p ∣ (1+p)/2) ∧
        (∏ p ∈ s, q p) ∣ T := by
  have exists_three : ∀ p ∈ s, ∃ q, q.Prime ∧ q % 4 = 3 ∧ q ∣ (1+p)/2 := by
    intro p hp
    have := h p hp
    exact three_factor (by omega)
  choose! q hq hq4 hqd using exists_three
  have cop : (∏ p ∈ s, q p).Coprime m := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply (hq p hp).coprime_iff_not_dvd.mpr
    intro d
    have ha := h (q p) (by rw [hs]; exact Nat.mem_primeFactors.mpr ⟨hq p hp, d, hm.ne'⟩)
    have hb := hq4 p hp
    omega
  have hv : (∏ p ∈ s, q p) ∣ ∏ p ∈ s, V p :=
    prod_dvd_prod_of_dvd _ _ fun p hp => (hqd p hp).trans (hV p hp)
  rw [he] at hv
  have hqt := (Nat.Coprime.of_dvd_right ha cop).dvd_of_dvd_mul_right hv
  refine ⟨?_, q, fun p hp => ⟨hq p hp, hq4 p hp, hqd p hp⟩, hqt⟩
  refine le_trans ?_ (Nat.le_of_dvd hT hqt)
  rw [← prod_const]
  refine prod_le_prod' fun p hp => ?_
  have := hq4 p hp
  omega

private lemma support_ratio (hm : 0 < m) (hb : 3*m.totient ≤ sigma 1 m) :
    3 * (∏ p ∈ m.primeFactors, (p-1))^2 ≤ (∏ p ∈ m.primeFactors, p)^2 := by
  let P := ∏ p ∈ m.primeFactors, p
  let Q := ∏ p ∈ m.primeFactors, (p-1)
  have upper : sigma 1 m * Q ≤ m * P := by
    dsimp only [Q, P]
    rw [sigma_product hm, ← prod_mul_distrib]
    conv_rhs => lhs; rw [Nat.prod_primeFactors_pow_factorization hm.ne']
    rw [← prod_mul_distrib]
    refine prod_le_prod' fun p hp => ?_
    have g := geom_sum_mul_add (p-1) (m.factorization p+1)
    rw [Nat.sub_add_cancel (Nat.prime_of_mem_primeFactors hp).one_lt.le, pow_succ] at g
    omega
  have hφ : m.totient * P = m * Q := Nat.totient_mul_prod_primeFactors m
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  change m * (3 * Q^2) ≤ m * P^2
  calc
    _ = 3 * (m * Q) * Q := by ring
    _ = 3 * m.totient * Q * P := by rw [← hφ]; ring
    _ ≤ sigma 1 m * Q * P := Nat.mul_le_mul_right P (Nat.mul_le_mul_right Q hb)
    _ ≤ m * P * P := Nat.mul_le_mul_right P upper
    _ = _ := by ring

/-- Exchanging small primes for larger ones only decreases the product of p/(p-1). -/
private lemma ratio_compare {s t : Finset ℕ}
    (hs : ∀ p ∈ s, 1 < p) (ht : ∀ p ∈ t, 1 < p)
    (hsmall : ∀ p ∈ s, p ≤ 3221)
    (hlarge : ∀ p ∈ t, p ∉ s → 3221 ≤ p)
    (hcard : t.card ≤ s.card) :
    (∏ p ∈ t, p) * (∏ p ∈ s, (p-1)) ≤ (∏ p ∈ s, p) * (∏ p ∈ t, (p-1)) := by
  let f := fun p : ℕ => (p : ℚ) / ((p-1 : ℕ) : ℚ)
  let c := (3221 : ℚ)/3220
  let u := s ∩ t
  have fp : ∀ p, 1 < p → 0 ≤ f p := fun p _ => by dsimp [f]; positivity
  have hs0 : u ⊆ s := inter_subset_left
  have ht0 : u ⊆ t := inter_subset_right
  have hsub : (t \ u).card ≤ (s \ u).card := by
    rw [card_sdiff_of_subset ht0, card_sdiff_of_subset hs0]
    omega
  have small : c^(s \ u).card ≤ ∏ p ∈ s \ u, f p := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by norm_num [c])
    intro p hp
    have h := hs p (mem_sdiff.mp hp).1
    have h' := hsmall p (mem_sdiff.mp hp).1
    dsimp [f, c]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hl : (1 : ℚ) < p := by exact_mod_cast h
    have hu : (p : ℚ) ≤ 3221 := by exact_mod_cast h'
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have large : (∏ p ∈ t \ u, f p) ≤ c^(t \ u).card := by
    rw [← prod_const]
    refine prod_le_prod (fun p hp => fp p (ht _ (mem_sdiff.mp hp).1)) ?_
    intro p hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    have h := hlarge p hp (fun hs => hn (mem_inter.mpr ⟨hs, hp⟩))
    dsimp [f, c]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hu : (3221 : ℚ) ≤ p := by exact_mod_cast h
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have sub := large.trans ((pow_le_pow_right₀ (by norm_num [c]) hsub).trans small)
  have h : (∏ p ∈ t, f p) ≤ ∏ p ∈ s, f p := by
    rw [← prod_sdiff ht0, ← prod_sdiff hs0]
    exact mul_le_mul_of_nonneg_right sub (prod_nonneg fun p hp => fp p (hs _ (hs0 hp)))
  dsimp only [f] at h
  rw [prod_div_distrib, prod_div_distrib] at h
  have po (r : Finset ℕ) (hr : ∀ p ∈ r, 1 < p) :
      (0 : ℚ) < ∏ p ∈ r, ((p-1 : ℕ) : ℚ) := by
    refine prod_pos fun p hp => ?_
    exact_mod_cast Nat.sub_pos_of_lt (hr _ hp)
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  exact (div_le_div_iff₀ (po t ht) (po s hs)).mp h

/- Every prime ≡ 5 mod 8 below 3221 is represented. Use a single gcd against
   small primes for entries above 53. The argument only needs a superset,
   so no formal verification of primality for the surviving entries is needed. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
private lemma sieve_table :
    let B : ℕ := 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53
    let s := (Finset.range 402).filter fun k =>
      if 8*k+5 ≤ 53 then Nat.Prime (8*k+5) else (8*k+5).Coprime B
    s.card = 114 ∧ (∏ k ∈ s, (8*k+5))^2 < 3 * (∏ k ∈ s, (8*k+5-1))^2 := by
  decide +kernel

private lemma sieve_bound :
    ∃ s : Finset ℕ, s.card = 114 ∧ (∀ p ∈ s, 1 < p) ∧ (∀ p ∈ s, p ≤ 3221) ∧
      (∀ p : ℕ, p.Prime → p % 8 = 5 → p < 3221 → p ∈ s) ∧
      (∏ p ∈ s, p)^2 < 3 * (∏ p ∈ s, (p-1))^2 := by
  let B : ℕ := 3*5*7*11*13*17*19*23*29*31*37*41*43*47*53
  let r := (Finset.range 402).filter fun k =>
    if 8*k+5 ≤ 53 then Nat.Prime (8*k+5) else (8*k+5).Coprime B
  let f : ℕ ↪ ℕ := ⟨fun k => 8*k+5, by intro k l he; dsimp at he; omega⟩
  refine ⟨r.map f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_map]
    exact sieve_table.1
  · intro p hp
    obtain ⟨k, _, rfl⟩ := mem_map.mp hp
    change 1 < 8*k+5
    omega
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hp
    have := mem_range.mp (mem_filter.mp hk).1
    change 8*k+5 ≤ 3221
    omega
  · intro p hp h hl
    have ep : 8*(p/8)+5 = p := by omega
    refine mem_map.mpr ⟨p/8, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ep⟩
    rw [ep]
    split
    · exact hp
    · have small : ∀ a : ℕ, 0 < a → a ≤ 53 → ¬ p ∣ a :=
        fun a ha ha' hd => by have := Nat.le_of_dvd ha hd; omega
      apply hp.coprime_iff_not_dvd.mpr
      simp only [B, hp.dvd_mul]
      simp [small]
  · rw [prod_map, prod_map]
    exact sieve_table.2

private lemma many_primes (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, p % 8 = 5)
    (hb : 3*m.totient ≤ sigma 1 m) (he : Even m.primeFactors.card) :
    116 ≤ m.primeFactors.card := by
  by_contra hn
  obtain ⟨s, hs, hs1, hs2, hs3, hs4⟩ := sieve_bound
  have ht : ∀ p ∈ m.primeFactors, 1 < p :=
    fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt
  have hlarge : ∀ p ∈ m.primeFactors, p ∉ s → 3221 ≤ p := by
    intro p hp nh
    exact le_of_not_gt fun lt => nh (hs3 p (Nat.prime_of_mem_primeFactors hp) (h p hp) lt)
  obtain ⟨a, ha⟩ := he
  have hr := ratio_compare hs1 ht hs2 hlarge (by omega)
  have hQ : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    prod_pos fun p hp => Nat.sub_pos_of_lt (ht p hp)
  have lo := Nat.mul_le_mul_right ((∏ p ∈ s, (p-1))^2) (support_ratio hm hb)
  have hi := Nat.mul_lt_mul_of_pos_right hs4 (pow_pos hQ 2)
  have mid := Nat.pow_le_pow_left hr 2
  rw [mul_pow, mul_pow] at mid
  linarith only [lo, hi, mid]

private lemma triple_totient (hm : 0 < m) (hc : 3 ≤ m.primeFactors.card)
    (h : ∀ p ∈ m.primeFactors, p % 8 = 5)
    (hb : m.totient ∣ sigma 1 m)
    {V : ℕ} (hs : sigma 1 m = 4^m.primeFactors.card * V)
    (hv : Odd V) : 3 * m.totient ≤ sigma 1 m := by
  have hφ : 4^m.primeFactors.card ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul, ← prod_const]
    apply dvd_mul_of_dvd_right
    refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have := h p hp
    omega
  obtain ⟨b, hb⟩ := hb
  have hodd : Odd b := by
    obtain ⟨d, hd⟩ := hφ
    rw [hd, mul_assoc, hs] at hb
    exact hv.of_dvd_nat ⟨d, (Nat.mul_left_cancel (by positivity) hb).trans (mul_comm _ _)⟩
  have hm' : 1 < m := by
    by_contra! ha
    have e : m = 1 := by omega
    simp [e] at hc
  have hlt : m.totient < sigma 1 m := by
    apply lt_of_lt_of_le (Nat.totient_lt m hm')
    rw [sigma_one_apply]
    exact single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self m hm.ne')
  rw [hb] at hlt ⊢
  have h1 : 1 < b := by
    by_contra! ha
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left m.totient ha)
  rw [mul_comm 3]
  exact Nat.mul_le_mul_left _ (by obtain ⟨a, ha⟩ := hodd; omega)

private lemma uniform_case (hm : 0 < m) (ho : Odd m) (hc : 3 ≤ m.primeFactors.card)
    (hb : m.totient ∣ sigma 1 m) (hts : sigma 0 m ∣ sigma 1 m)
    (hh : sigma 1 m ∣ m * sigma 0 m)
    (h : ∀ p ∈ m.primeFactors, p % 8 = 5 ∧ m.factorization p % 8 = 3) :
    Even m.primeFactors.card ∧ 116 ≤ m.primeFactors.card ∧
    3 * m.totient ≤ sigma 1 m ∧ 12^m.primeFactors.card ≤ sigma 0 m ∧
    ∃ q : ℕ → ℕ, (∀ p ∈ m.primeFactors, (q p).Prime ∧ q p % 4 = 3 ∧ q p ∣ (1+p)/2) ∧
      (∏ p ∈ m.primeFactors, q p) ∣ ∏ p ∈ m.primeFactors, ((m.factorization p+1)/4) := by
  let s := m.primeFactors
  let t := fun p => (m.factorization p+1)/4
  let V := fun p => ((1+p)/2) * ((1+p^2)/2) * ∑ i ∈ range (t p), ((p^2)^2)^i
  have hp : ∀ p ∈ s, p % 8 = 5 := fun p hp => (h p hp).1
  have hb' := fun p (h' : p ∈ s) => four_block (hp p h') (h p h').2
  have ht : ∀ p ∈ s, Odd (t p) := fun p h' => (hb' p h').2.1
  have hτ : sigma 0 m = 4^s.card * (∏ p ∈ s, t p) := by
    rw [tau_product hm, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun p h' => (hb' p h').1
  have hσ : sigma 1 m = 4^s.card * (∏ p ∈ s, V p) := by
    rw [sigma_product hm, ← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun p h' => (hb' p h').2.2.1
  obtain ⟨a, ha⟩ := hts
  have hd : a ∣ m := by
    rw [ha, mul_comm m] at hh
    exact Nat.dvd_of_mul_dvd_mul_left (sigma_pos 0 m hm.ne') hh
  have he : (∏ p ∈ s, V p) = (∏ p ∈ s, t p) * a := by
    rw [hσ, hτ, mul_assoc] at ha
    exact Nat.mul_left_cancel (by positivity) ha
  have hT : Odd (∏ p ∈ s, t p) :=
    prod_induction _ Odd (fun _ _ hx hy => hx.mul hy) odd_one ht
  have hV : Odd (∏ p ∈ s, V p) := by rw [he]; exact hT.mul (ho.of_dvd_nat hd)
  have h3 := triple_totient hm hc hp hb hσ hV
  have hx := normalized_residues ht (fun p h' => (hb' p h').2.2.2.1)
    (residue_of_dvd hm hp hd) he
  have ht0 : 0 < ∏ p ∈ s, t p := by obtain ⟨r, hr⟩ := hT; omega
  obtain ⟨qt, hq⟩ := forced_odd_factors rfl hm hp
    (fun p h' => (hb' p h').2.2.2.2) hd he ht0
  refine ⟨hx, many_primes hm hp h3 hx, h3, ?_, hq⟩
  rw [hτ, show (12 : ℕ) = 4*3 by decide, mul_pow]
  exact Nat.mul_le_mul_left _ qt

end

theorem main : H1 → H2 → OMA.R_oeis_a342358_R1.H2 := by
  intro h1 h2 m h ho hc hsf hsq
  have ht := h
  unfold OMA.S_oeis_a342358.IsTerm at ht
  rw [OMA.R_oeis_a342358_R1.sigma_eq, OMA.R_oeis_a342358_R1.tau_eq] at ht
  obtain ⟨hm, hb, ha, hh⟩ := ht
  obtain ⟨hodd, hv⟩ := parity_budget hm ho hb hh
  by_cases h7 : ∃ p ∈ m.primeFactors, m.factorization p % 8 = 7
  · exact h1 m h ho hc hsf hsq hodd hv h7
  have h' := small_exponents ho hodd hv h7
  obtain ⟨he, hk, h3, h12, hq⟩ := uniform_case hm ho hc hb ha hh h'
  exact h2 m h ho h' he hk h3 h12 hq

end OMA.R_oeis_a342358_R1_H2_R1
