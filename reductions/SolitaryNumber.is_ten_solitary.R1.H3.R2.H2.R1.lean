import OMAReductions.R_SolitaryNumber_is_ten_solitary_R1_H3_R2

/-!
# A pair of primes forced by the divisor sum

Reduction SolitaryNumber.is_ten_solitary.R1.H3.R2.H2.R1.

A prime power contributing a factor of five has exponent four modulo ten.
The fifth cyclotomic value at its base forces a second prime in the square
cofactor. Removing the entire power of five then gives two identities with
a common multiplier, with a fixed factor of 31 in the first case.
-/

namespace OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
private theorem five_prime : Nat.Prime 5 := by decide

private theorem source {b : ℕ} (hb : b ≠ 0) (hs : 5 ∣ σ 1 (b ^ 2)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ p % 5 = 1 ∧ 5 ∣ 2 * b.factorization p + 1 := by
  let : Fact (Nat.Prime 5) := ⟨five_prime⟩
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hb),
    Finsupp.prod, Nat.support_factorization] at hs
  obtain ⟨p, hp, hd⟩ := (five_prime.prime.dvd_finsetProd_iff _).mp hs
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdv := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    sigma_one_apply_prime_pow hpr] at hd
  let n := 2 * b.factorization p + 1
  have hz : (∑ i ∈ Finset.range n, (p : ZMod 5) ^ i) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ 5).mpr hd
  have hpow : (p : ZMod 5) ^ n = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hz, zero_mul]
  have hnz : (p : ZMod 5) ≠ 0 := by
    intro h
    rw [h, zero_pow (show n ≠ 0 by unfold n; omega)] at hpow
    exact zero_ne_one hpow
  have hcop : Nat.Coprime 4 n :=
    (Nat.coprime_two_left.mpr (show Odd n from ⟨_, rfl⟩)).pow_left 2
  have hord : orderOf (p : ZMod 5) ∣ 4 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hnz)
  have hp1 : (p : ZMod 5) = 1 := by
    apply orderOf_eq_one_iff.mp
    apply Nat.dvd_one.mp
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hord (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  refine ⟨p, hpr, hdv, ?_, ?_⟩
  · exact (ZMod.natCast_eq_natCast_iff p 1 5).mp (by simpa using hp1)
  · apply (ZMod.natCast_eq_zero_iff n 5).mp
    simpa [hp1] using hz

private def phiFive (p : ℕ) : ℕ := p ^ 4 + p ^ 3 + p ^ 2 + p + 1

private theorem other_factor {p : ℕ} (hp : p.Prime) (hp1 : p % 5 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q ∣ phiFive p := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 5 * k + 1 := ⟨p / 5, by omega⟩
  have hk1 : 0 < k := by have := hp.two_le; omega
  let u := 25 * k ^ 4 + 25 * k ^ 3 + 10 * k ^ 2 + 2 * k
  have heq : phiFive p = 5 * (5 * u + 1) := by
    unfold phiFive u
    rw [hk]
    ring
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show 5 * u + 1 ≠ 1 by omega)
  refine ⟨q, hq, ?_, heq.symm ▸ dvd_mul_of_dvd_right hqd 5⟩
  intro h
  subst q
  omega

private theorem companion {b p q : ℕ} (hp : p.Prime) (hpb : p ∣ b)
    (hn : 5 ∣ 2 * b.factorization p + 1) (hq : q.Prime) (hne : q ≠ 5)
    (hd : q ∣ phiFive p) (hb : b ≠ 0) :
    q ≠ p ∧ q % 5 = 1 ∧ q ∣ σ 1 (b ^ 2) := by
  let : Fact (Nat.Prime q) := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨five_prime⟩
  have hz : (p : ZMod q) ^ 4 + (p : ZMod q) ^ 3 + (p : ZMod q) ^ 2 + p + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    unfold phiFive at h
    push_cast at h
    exact h
  have hpow : (p : ZMod q) ^ 5 = 1 := by
    linear_combination ((p : ZMod q) - 1) * hz
  have h0 : (p : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  have h1 : (p : ZMod q) ≠ 1 := by
    intro h
    rw [h] at hz
    have h5 : ((5 : ℕ) : ZMod q) = 0 := by
      norm_num
      convert hz using 1
      ring
    exact hne ((Nat.dvd_prime five_prime).mp ((ZMod.natCast_eq_zero_iff 5 q).mp h5)
      |>.resolve_left hq.ne_one)
  have hord : orderOf (p : ZMod q) = 5 := orderOf_eq_prime hpow h1
  have h5q : 5 ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one h0)
  refine ⟨fun he => h0 ((ZMod.natCast_eq_zero_iff p q).mpr (he ▸ dvd_refl p)),
    by have := hq.two_le; omega, ?_⟩
  have hsum : (∑ i ∈ Finset.range (2 * b.factorization p + 1), (p : ZMod q) ^ i) = 0 := by
    apply (mul_eq_zero.mp (show _ * ((p : ZMod q) - 1) = 0 from ?_)).resolve_right
      (sub_ne_zero.mpr h1)
    rw [geom_sum_mul, orderOf_dvd_iff_pow_eq_one.mp (hord.symm ▸ hn), sub_self]
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hb),
    Finsupp.prod, Nat.support_factorization]
  apply (hq.prime.dvd_finsetProd_iff _).mpr
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, dvd_pow hpb (by decide), pow_ne_zero 2 hb⟩, ?_⟩
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, sigma_one_apply_prime_pow hp]
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact hsum

private theorem normalize_eq {s e x : ℕ} (he : Odd e) (hd : 5 ^ e ∣ s)
    (h : 25 * s = 36 * x + s / 5 ^ e) :
    ∃ d : ℕ, x = (∑ i ∈ Finset.range (e + 2), 5 ^ i) * d ∧ s = 9 * 5 ^ e * d := by
  let a := ∑ i ∈ Finset.range (e + 2), (5 : ℕ) ^ i
  have ha : a * 4 + 1 = 5 ^ (e + 2) := geom_sum_mul_add (4 : ℕ) (e + 2)
  have h3 : ¬ 3 ∣ a := by
    obtain ⟨k, hk⟩ := he
    have hm : 5 ^ (e + 2) ≡ 2 [MOD 3] := by
      rw [show e + 2 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]
      have hc := (show 5 ^ 2 ≡ 1 [MOD 3] by decide).pow (k + 1)
      rw [one_pow] at hc
      exact hc.mul (show 5 ≡ 2 [MOD 3] by decide)
    unfold Nat.ModEq at hm
    omega
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.mul_div_cancel_left _ (by positivity)] at h
  have hac : a * c = 9 * x := by
    rw [pow_add] at ha
    nlinarith only [h, congrArg (fun z => z * c) ha]
  have h9 : Nat.Coprime 9 a := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
  obtain ⟨d, rfl⟩ := h9.dvd_of_dvd_mul_left (show 9 ∣ a * c from ⟨x, hac⟩)
  refine ⟨d, ?_, by rw [hc]; ring⟩
  change x = a * d
  nlinarith only [hac]

/-- At valuation one, the square root has a factor of 31 and the divisor
sum is prescribed by the square of the remaining factor. -/
def H1 : Prop :=
  ∀ t p q : ℕ, (31 * t).Coprime 30 → p.Prime → q.Prime → p ≠ q →
    p % 5 = 1 → q % 5 = 1 → p ∣ 31 * t → 5 ∣ 2 * (31 * t).factorization p + 1 →
    q ∣ p ^ 4 + p ^ 3 + p ^ 2 + p + 1 → q ∣ 31 * t ^ 2 →
    σ 1 ((31 * t) ^ 2) ≠ 1395 * t ^ 2

/-- For larger odd valuations, the geometric sum must be completed to a
square, and the second prime must already divide the completing factor. -/
def H2 : Prop :=
  ∀ e d p q : ℕ, Odd e → 3 ≤ e →
    let x := (∑ i ∈ Finset.range (e + 2), 5 ^ i) * d
    IsSquare x → x.Coprime 30 → p.Prime → q.Prime → p ≠ q →
    p % 5 = 1 → q % 5 = 1 → p ∣ x → 5 ∣ x.factorization p + 1 →
    q ∣ p ^ 4 + p ^ 3 + p ^ 2 + p + 1 → q ∣ d →
    σ 1 x ≠ 9 * 5 ^ e * d

theorem main : H1 → H2 → OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2.H2 := by
  intro hsmall hlarge b hb s e he h
  have hb0 : b ≠ 0 := by
    intro h0
    rw [h0] at hb
    exact (by decide : ¬ Nat.Coprime 0 30) hb
  have hd : 5 ^ e ∣ s := Nat.ordProj_dvd s 5
  have h5 : 5 ∣ s := (dvd_pow_self 5 he.pos.ne').trans hd
  obtain ⟨p, hp, hpb, hp1, hn⟩ := source hb0 h5
  obtain ⟨q, hq, hne, hphi⟩ := other_factor hp hp1
  obtain ⟨hqp, hq1, hqs⟩ := companion hp hpb hn hq hne hphi hb0
  obtain ⟨d, hx, hs⟩ := normalize_eq he hd (x := b ^ 2) h
  have hqd : q ∣ d := by
    have hq3 : q ≠ 3 := by omega
    have hc9 : Nat.Coprime q 9 := ((Nat.coprime_primes hq Nat.prime_three).mpr hq3).pow_right 2
    have hc5 := ((Nat.coprime_primes hq five_prime).mpr hne).pow_right e
    apply (hc9.mul_right hc5).dvd_of_dvd_mul_left
    rw [← hs]
    exact hqs
  by_cases he1 : e = 1
  · rw [he1, show (∑ i ∈ Finset.range (1 + 2), (5 : ℕ) ^ i) = 31 by decide] at hx
    have h31 : 31 ∣ b := (show Nat.Prime 31 by decide).dvd_of_dvd_pow ⟨d, hx⟩
    obtain ⟨t, ht⟩ := h31
    have hdt : d = 31 * t ^ 2 := by
      rw [ht, mul_pow] at hx
      omega
    rw [ht] at hb hpb hn
    rw [hdt] at hqd
    apply hsmall t p q hb hp hq hqp.symm hp1 hq1 hpb hn hphi hqd
    rw [← ht]
    change s = _
    rw [hs, he1, hdt]
    ring
  · have he3 : 3 ≤ e := by obtain ⟨k, hk⟩ := he; omega
    have hh := hlarge e d p q he he3
    dsimp only at hh
    rw [← hx] at hh
    have hsq : IsSquare (b ^ 2) := ⟨b, pow_two b⟩
    have hfac : 5 ∣ (b ^ 2).factorization p + 1 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact hn
    exact hh hsq (hb.pow_left 2) hp hq hqp.symm hp1 hq1 (dvd_pow hpb (by decide)) hfac
      hphi hqd hs

end OMA.R_SolitaryNumber_is_ten_solitary_R1_H3_R2_H2_R1

