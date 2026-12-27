import OMAReductions.R_mo_461219_R3_H2_R1

/-
Source: https://mathoverflow.net/questions/461219
Credit: @1-13rm0d for the order split R3.H2.R1. Related earlier work by
Justin Dehorty: https://doi.org/10.5281/zenodo.25229233 (partial results).

Justin Dehorty (@jdehorty), with OpenAI Codex assistance.
Number Rosette framework: https://doi.org/10.5281/zenodo.24490947
Track which prime factors the center and its totient can supply.
At the largest center prime P, the order-one condition forces a full
P-term block. For P >= 7, its factors above P must fit in the quotient,
with multiplicities. The quotient bound rules this out.
-/

/-!
# Largest center prime dividing a block length in MO 461219

Adapted from Justin Dehorty's MO461219.Lengths.Branch and dependencies.
Given an order-one hit at a largest prime P of the center, isolate the
P-term geometric sum. Its primitive part divides the small quotient.
Bounds for that quotient and separate small-prime cases exclude the hit.
-/

-- MO461219.Statement
namespace MO461219

/-- Sum of the positive divisors, including the input itself. -/
def sigma (m : ℕ) : ℕ := ∑ d ∈ m.divisors, d

theorem neighbors_coprime {n : ℕ} (hn : 1 < n) :
    Nat.Coprime (2 * n - 1) (2 * n + 1) := by
  rw [show 2 * n + 1 = 2 + (2 * n - 1) by omega, Nat.coprime_add_self_right,
    Nat.coprime_two_right]
  exact ⟨n - 1, by omega⟩
end MO461219

-- MO461219.Valuations
namespace MO461219
open Finset

/-- The checked hypothesis in neighboring form. -/
def Covered (n : ℕ) : Prop :=
  n * (2 * n).totient ∣ sigma (2 * n - 1) * sigma (2 * n + 1)

/-- One divisor sum, for an exact prime power. -/
def block (q e : ℕ) : ℕ := ∑ i ∈ range (e + 1), q ^ i

/-- The contribution of all exact prime powers in m. -/
def supply (m ℓ : ℕ) : ℕ :=
  ∑ q ∈ m.primeFactors, (block q (m.factorization q)).factorization ℓ

theorem block_pos (q e : ℕ) : 0 < block q e :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

theorem sigma_pos {m : ℕ} (hm : 0 < m) : 0 < sigma m := by
  rw [sigma, ← ArithmeticFunction.sigma_one_apply]
  exact ArithmeticFunction.sigma_pos_iff.mpr hm

theorem sigma_mul {a b : ℕ} (h : a.Coprime b) :
    sigma (a * b) = sigma a * sigma b := h.sum_divisors_mul

theorem sigma_blocks {m : ℕ} (hm : 0 < m) :
    sigma m = ∏ q ∈ m.primeFactors, block q (m.factorization q) :=
  Nat.sum_divisors hm.ne'

theorem supply_eq {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    (sigma m).factorization ℓ = supply m ℓ := by
  rw [sigma_blocks hm, Nat.factorization_prod_apply (fun q _ => (block_pos q _).ne')]
  rfl
end MO461219

-- MO461219.Branches
namespace MO461219
open Finset

theorem block_identity {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q - 1) * block q e + 1 = q ^ (e + 1) := by
  induction e with
  | zero => simp [block, Nat.sub_add_cancel hq]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _,
      mul_add, add_right_comm, ih]
    conv_lhs => lhs; rw [← one_mul (q ^ (e + 1))]
    rw [← add_mul, Nat.add_sub_of_le hq, ← pow_succ']

/-- An exact test, including when a required prime divides q - 1. -/
theorem block_dvd_iff {q : ℕ} (hq : 1 < q) (e d : ℕ) :
    d ∣ block q e ↔ q ^ (e + 1) ≡ 1 [MOD (q - 1) * d] := by
  rw [← block_identity hq.le, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega),
    Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by omega)]

theorem block_at_one {q d : ℕ} (h : q ≡ 1 [MOD d]) (e : ℕ) :
    block q e ≡ e + 1 [MOD d] := by
  induction e with
  | zero => simp [block, Nat.ModEq.refl]
  | succ e ih =>
    rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
    simpa only [one_pow] using ih.add (h.pow (e + 1))
end MO461219

-- MO461219.TwoPart
namespace MO461219
open Finset
def twoPart (x : ℕ) := 2 ^ x.factorization 2

theorem twoPart_pos (x : ℕ) : 0 < twoPart x := Nat.ordProj_pos x 2

theorem twoPart_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoPart (a * b) = twoPart a * twoPart b :=
  Nat.ordProj_mul 2 ha.ne' hb.ne'

theorem twoPart_gap {x : ℕ} (hx : 0 < x) (h : twoPart x ≠ x) :
    3 * twoPart x ≤ x := by
  let t := x / twoPart x
  have ht : 0 < t := Nat.ordCompl_pos 2 hx.ne'
  have ho : ¬2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hx.ne'
  have he : twoPart x * t = x := Nat.ordProj_mul_ordCompl_eq_self x 2
  have ht1 : t ≠ 1 := fun hh => h (by simpa [hh] using he)
  calc
    _ ≤ t * twoPart x := Nat.mul_le_mul_right _ (by omega)
    _ = x := by rw [mul_comm, he]

theorem block_bound {q : ℕ} (hq : 1 < q) (e : ℕ) :
    (q - 1) * block q e < q * q ^ e := by
  rw [← pow_succ', ← block_identity hq.le]
  omega

theorem block_geometric_bound {q b : ℕ} (hb : 2 ≤ b) (hq : b ≤ q) (e : ℕ) :
    (b - 1) * block q e < b * q ^ e := by
  have hle : q ^ e ≤ block q e := by
    rw [block, sum_range_succ]
    exact Nat.le_add_left _ _
  have h := block_bound (show 1 < q by omega) e
  have hdiff' := Nat.mul_le_mul_right (block q e - q ^ e) hq
  have h1 : q - 1 + 1 = q := by omega
  have h2 : b - 1 + 1 = b := by omega
  have h3 : block q e - q ^ e + q ^ e = block q e := by omega
  nlinarith only [h, hdiff', congrArg (· * block q e) h1, congrArg (· * block q e) h2,
    congrArg (b * ·) h3, congrArg (q * ·) h3]

theorem block_odd_index (q s : ℕ) :
    block q (2 * s + 1) = (q + 1) * block (q ^ 2) s := by
  induction s with
  | zero => simp [block, sum_range_succ, add_comm]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 1 + 1 by omega,
      show block q (2 * s + 1 + 1 + 1) =
        block q (2 * s + 1 + 1) + q ^ (2 * s + 1 + 1 + 1) from sum_range_succ _ _,
      show block q (2 * s + 1 + 1) =
        block q (2 * s + 1) + q ^ (2 * s + 1 + 1) from sum_range_succ _ _,
      show block (q ^ 2) (s + 1) = block (q ^ 2) s + (q ^ 2) ^ (s + 1)
        from sum_range_succ _ _, ih, ← pow_mul, show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
      pow_succ q (2 * s + 1 + 1)]
    ring

theorem block_gt_one {q e : ℕ} (hq : 0 < q) (he : 0 < e) : 1 < block q e := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e + 1) = block q e + q ^ (e + 1) from sum_range_succ _ _]
  have := block_pos q e
  have := Nat.pow_pos hq (n := e + 1)
  omega

theorem block_even_length {q e a : ℕ} (hq : Odd q) (he : 0 < e)
    (h : block q e ∣ 2 ^ a) : Odd e := by
  have h1 : q ≡ 1 [MOD 2] := Nat.odd_iff.mp hq
  have ht := block_at_one h1 e
  have hgt := block_gt_one (show 0 < q by have := Nat.odd_iff.mp hq; omega) he
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hb0 : b ≠ 0 := by intro H; rw [H, pow_zero] at hb; omega
  have h2 : 2 ∣ block q e := hb.symm ▸ dvd_pow_self _ hb0
  have he2 := Nat.modEq_zero_iff_dvd.mp (ht.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))
  rw [Nat.odd_iff]
  omega

theorem pure_block {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) = block q e) :
    e = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ q + 1 = 2 ^ a := by
  have hd : block q e ∣ 2 ^ (block q e).factorization 2 := dvd_of_eq h.symm
  obtain ⟨s, hs⟩ := block_even_length hq he hd
  rw [show e = 2 * s + 1 by omega, block_odd_index] at hd
  have hd1 := dvd_trans (dvd_mul_right _ _) hd
  have hd2 := dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  refine ⟨?_, a, ?_, ha⟩
  · by_contra hn
    obtain ⟨r, hr⟩ := block_even_length (show Odd (q ^ 2) from hq.pow) (show 0 < s by omega) hd2
    rw [show s = 2 * r + 1 by omega, block_odd_index] at hd2
    have hd3 := dvd_trans (dvd_mul_right _ _) hd2
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd3
    have hb2 : 2 ≤ b := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      rw [← hb]
      nlinarith
    have h4 : 4 ∣ q ^ 2 + 1 := hb.symm ▸ pow_dvd_pow 2 hb2
    obtain ⟨v,hv⟩ := hq
    obtain ⟨z,hz⟩ := h4
    rw [hv, show (2 * v + 1) ^ 2 + 1 = 4 * (v ^ 2 + v) + 2 by ring] at hz
    omega
  · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [← ha]; omega)
end MO461219

-- MO461219.Mersenne
namespace MO461219
open Finset

/-- Weight of a potential exceptional prime. In particular 3 and 7 retain
their weights even when they occur with higher exponent. -/
def weight (q : ℕ) := if twoPart (q + 1) = q + 1 then q + 1 else q

theorem le_weight (q : ℕ) : q ≤ weight q := by unfold weight; split <;> omega

theorem odd_mersenne_exp {q a : ℕ} (hq : q.Prime) (h : 3 < q) (ha : q + 1 = 2 ^ a) :
    Odd a := by
  rcases Nat.even_or_odd a with he | ho
  · obtain ⟨b, hb⟩ := he
    have hv : 2 ∣ a := ⟨b, by omega⟩
    have hd : 3 ∣ q := by
      have := Nat.pow_sub_one_dvd_pow_sub_one 2 hv
      rw [← ha, Nat.add_sub_cancel] at this
      exact this
    have := (Nat.dvd_prime hq).mp hd
    omega
  · exact ho

/-- Induct over the actual primes, skipping all indices that are absent. -/
theorem weight_tail (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (b : ℕ) (hb : Odd b)
    (hb3 : 3 ≤ b) (hmin : ∀ q ∈ s, weight q ≠ q → 2 ^ b ≤ q + 1) :
    (3 * 2 ^ b - 4) * (∏ q ∈ s, weight q) ≤ 3 * 2 ^ b * ∏ q ∈ s, q := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s hfirst ih =>
    have hout : q ∉ s := fun h => (lt_irrefl _) (hfirst q h)
    have hp := hs q (mem_insert_self _ _)
    have H := ih (fun x hx => hs _ (mem_insert_of_mem hx))
    rw [prod_insert hout, prod_insert hout]
    by_cases hw : weight q = q
    · rw [hw]
      have H' := H b hb hb3 (fun x hx => hmin _ (mem_insert_of_mem hx))
      simpa only [mul_left_comm] using Nat.mul_le_mul_left q H'
    have hq := hmin q (mem_insert_self _ _) hw
    obtain ⟨a, ha, ha'⟩ : ∃ a, q + 1 = 2 ^ a ∧ weight q = 2 ^ a := by
      unfold weight at hw ⊢
      split at hw
      · rename_i he
        rw [if_pos he]
        exact ⟨(q + 1).factorization 2, he.symm, he.symm⟩
      · contradiction
    have hab : b ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have h8 : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ a by omega)
    have haodd := odd_mersenne_exp hp (by omega) ha
    have H' : (3 * 2 ^ (a + 2) - 4) * (∏ x ∈ s, weight x) ≤
        3 * 2 ^ (a + 2) * ∏ x ∈ s, x := by
      apply H (a + 2) (by rw [Nat.odd_iff] at haodd ⊢; omega) (by omega)
      intro x hx hwx
      have hxq := hfirst x hx
      have hxp := hs x (mem_insert_of_mem hx)
      unfold weight at hwx
      split at hwx
      · rename_i he
        let c := (x + 1).factorization 2
        have hc : x + 1 = 2 ^ c := he.symm
        have ho := odd_mersenne_exp hxp (by omega) hc
        have hca := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2 ^ a < 2 ^ c by omega)
        rw [hc]
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.odd_iff] at haodd ho
        omega
      · contradiction
    rw [pow_add, show 2 ^ 2 = 4 by decide] at H'
    let F := ∏ x ∈ s, weight x
    let G := ∏ x ∈ s, x
    have ht : (3 * 2 ^ a - 1) * F ≤ 3 * 2 ^ a * G := by
      rw [show 3 * (2 ^ a * 4) - 4 = 4 * (3 * 2 ^ a - 1) by omega,
          show 3 * (2 ^ a * 4) = 4 * (3 * 2 ^ a) by ring, mul_assoc, mul_assoc] at H'
      exact Nat.le_of_mul_le_mul_left H' (by decide)
    have hbig : (3 * 2 ^ a - 4) * (weight q * F) ≤ 3 * 2 ^ a * (q * G) := by
      have hnum : (3 * 2 ^ a - 4) * weight q ≤ q * (3 * 2 ^ a - 1) := by
        rw [ha']
        have h1 : 3 * 2 ^ a - 4 = 3 * q - 1 := by omega
        have h2 : 3 * 2 ^ a - 1 = 3 * q + 2 := by omega
        rw [h1, h2, ← ha]
        nlinarith only [congrArg (· * (q + 1)) (show 3 * q - 1 + 1 = 3 * q by omega)]
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right F hnum).trans ?_
      rw [mul_assoc]
      simpa only [mul_left_comm] using Nat.mul_le_mul_left q ht
    have h4 : 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) hb3
    have hGF : q * G ≤ weight q * F :=
      Nat.mul_le_mul (le_weight q) (prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => le_weight x))
    change (3 * 2 ^ b - 4) * (weight q * F) ≤ 3 * 2 ^ b * (q * G)
    have hswap := Nat.mul_le_mul_right (weight q * F - q * G)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
    nlinarith only [hbig, hswap,
      congrArg (· * (weight q * F)) (show 3 * 2 ^ b - 4 + 4 = 3 * 2 ^ b by omega),
      congrArg (· * (weight q * F)) (show 3 * 2 ^ a - 4 + 4 = 3 * 2 ^ a by omega),
      congrArg (2 ^ b * ·) (Nat.sub_add_cancel hGF),
      congrArg (2 ^ a * ·) (Nat.sub_add_cancel hGF)]

theorem weight_bound (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (ho : ∀ q ∈ s, 3 ≤ q) :
    5 * (∏ q ∈ s, weight q) ≤ 8 * ∏ q ∈ s, q := by
  have h : 5 * (∏ q ∈ s.erase 3, weight q) ≤ 6 * ∏ q ∈ s.erase 3, q := by
    have hx : ∀ q ∈ s.erase 3, weight q ≠ q → 2 ^ 3 ≤ q + 1 := by
      intro q hq hw
      have ⟨hne, hm⟩ := mem_erase.mp hq
      have h3 := ho q hm
      unfold weight at hw
      split at hw
      · rename_i hh
        unfold twoPart at hh
        rw [← hh]
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (show 2 ^ 2 < 2 ^ (q + 1).factorization 2 by omega)
      · contradiction
    have ht := weight_tail (s.erase 3) (fun q hq => hs _ (mem_erase.mp hq).2)
      3 (by decide) (by decide) hx
    norm_num at ht
    omega
  by_cases h3 : 3 ∈ s
  · rw [← mul_prod_erase _ _ h3, ← mul_prod_erase s (fun q => q) h3,
      show weight 3 = 4 by decide +kernel]
    omega
  · rw [erase_eq_of_notMem h3] at h
    omega
end MO461219
namespace MO461219
open Finset
def allowance (q e : ℕ) := weight q * q ^ (e - 1)

theorem le_allowance {q e : ℕ} (he : 0 < e) : q ^ e ≤ allowance q e := by
  calc
    _ = q * q ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he]
    _ ≤ _ := Nat.mul_le_mul_right _ (le_weight q)

theorem pure_allowance {q e : ℕ} (hq : Odd q) (hq3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) = block q e) : twoPart (block q e) = allowance q e := by
  obtain ⟨rfl, _⟩ := pure_block hq hq3 he h
  rw [show block q 1 = q + 1 by simp [block, sum_range_succ, add_comm]] at h ⊢
  simp [allowance, weight, h]

theorem nonpure_allowance {q e : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (he : 0 < e)
    (h : twoPart (block q e) ≠ block q e) :
    12 * twoPart (block q e) < 5 * allowance q e ∧
    (q ≠ 5 → 8 * twoPart (block q e) < 3 * allowance q e) := by
  have hg := twoPart_gap (block_pos q e) h
  have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hu : 8 * twoPart (block q e) < 3 * allowance q e ∨ q = 5 := by
    by_cases h9 : 9 ≤ q
    · have ht := block_geometric_bound (by decide : 2 ≤ 9) h9 e
      have := le_allowance (q := q) he
      left; omega
    have hcase : q = 3 ∨ q = 5 ∨ q = 7 := by omega
    rcases hcase with rfl | rfl | rfl
    · have ht := block_bound (by decide : 1 < 3) e
      rw [show 3 ^ e = 3 * 3 ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he]] at ht
      rw [allowance, show weight 3 = 4 by decide +kernel]
      left; omega
    · exact .inr rfl
    · have ht := block_bound (by decide : 1 < 7) e
      rw [show 7 ^ e = 7 * 7 ^ (e - 1) by rw [← pow_succ', Nat.sub_add_cancel he]] at ht
      rw [allowance, show weight 7 = 8 by decide +kernel]
      left; omega
  rcases hu with hgood | rfl
  · omega
  · have ht := block_bound (by decide : 1 < 5) e
    have := le_allowance (q := 5) he
    omega

theorem block_allowance {q e : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (he : 0 < e) :
    twoPart (block q e) ≤ allowance q e := by
  by_cases h : twoPart (block q e) = block q e
  · exact (pure_allowance (hq.odd_of_ne_two (by omega)) h3 he h).le
  · have := (nonpure_allowance hq h3 he h).1
    omega

theorem allowance_bound {x : ℕ} (hx : Odd x) :
    5 * (∏ q ∈ x.primeFactors, allowance q (x.factorization q)) ≤ 8 * x := by
  have hx0 : x ≠ 0 := by have := Nat.odd_iff.mp hx; omega
  have hq : ∀ q ∈ x.primeFactors, 3 ≤ q := by
    intro q h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    have hd := Nat.dvd_of_mem_primeFactors h
    have : q ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hx; omega
    omega
  have hv := weight_bound x.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) hq
  have hx' : (∏ q ∈ x.primeFactors, q) * (∏ q ∈ x.primeFactors, q ^ (x.factorization q - 1)) = x := by
    rw [← prod_mul_distrib]
    refine Eq.trans (prod_congr rfl (g := fun q => q ^ x.factorization q) ?_)
      (Nat.prod_factorization_pow_eq_self hx0)
    intro q h
    have hp := Nat.prime_of_mem_primeFactors h
    rw [← pow_succ', Nat.sub_add_cancel
      (hp.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors h))]
  unfold allowance
  rw [prod_mul_distrib, ← mul_assoc]
  exact (Nat.mul_le_mul_right _ hv).trans_eq (by rw [mul_assoc, hx'])
end MO461219

-- MO461219.Allocation
namespace MO461219
def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p
def predecessors (m : ℕ) := ∏ p ∈ m.primeFactors, (p - 1)

theorem radical_pos (m : ℕ) : 0 < radical m :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem covered_scaled (n : ℕ) : Covered n ↔
    (2 * n) * (2 * n).totient ∣ 2 * (sigma (2 * n - 1) * sigma (2 * n + 1)) := by
  rw [mul_assoc, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  rfl
end MO461219

-- MO461219.PowersOfTwo
namespace MO461219
open Finset

/-- The weights are multiplied only once per prime, even for high exponents. -/
def budget (x : ℕ) := ∏ q ∈ x.primeFactors, allowance q (x.factorization q)

theorem twoPart_sigma {x : ℕ} (hx : 0 < x) :
    twoPart (sigma x) = ∏ q ∈ x.primeFactors, twoPart (block q (x.factorization q)) := by
  unfold twoPart
  rw [supply_eq hx, supply, prod_pow_eq_pow_sum]

theorem odd_block_facts {x q : ℕ} (hx : Odd x) (h : q ∈ x.primeFactors) :
    q.Prime ∧ 3 ≤ q ∧ 0 < x.factorization q := by
  have hp := Nat.prime_of_mem_primeFactors h
  have hd := Nat.dvd_of_mem_primeFactors h
  have hm := Nat.odd_iff.mp hx
  have hq : q ≠ 2 := by rintro rfl; omega
  have := hp.two_le
  exact ⟨hp, by omega, hp.factorization_pos_of_dvd (by omega) hd⟩

theorem twoPart_le_budget {x : ℕ} (hx : Odd x) : twoPart (sigma x) ≤ budget x := by
  have := Nat.odd_iff.mp hx
  rw [twoPart_sigma (by omega : 0 < x), budget]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q h
  obtain ⟨hp, h3, he⟩ := odd_block_facts hx h
  exact block_allowance hp h3 he

theorem twoPart_sigma_bound {x : ℕ} (hx : Odd x) :
    5 * twoPart (sigma x) ≤ 8 * x :=
  (Nat.mul_le_mul_left _ (twoPart_le_budget hx)).trans (allowance_bound hx)

theorem budget_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    budget (x * y) = budget x * budget y := by
  unfold budget
  rw [Nat.primeFactors_mul hx.ne' hy.ne', prod_union h.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have hd : ¬p ∣ y := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (h.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have hd : ¬p ∣ x := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (h.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd, zero_add]

private theorem product_loss {s : Finset ℕ} {f g : ℕ → ℕ} {q a b : ℕ}
    (hf : ∀ p ∈ s, 0 < f p) (hle : ∀ p ∈ s, f p ≤ g p)
    (hq : q ∈ s) (h : a * f q < b * g q) :
    a * (∏ p ∈ s, f p) < b * ∏ p ∈ s, g p := by
  rw [← mul_prod_erase s f hq, ← mul_prod_erase s g hq, ← mul_assoc, ← mul_assoc]
  have hp : 0 < ∏ p ∈ s.erase q, g p := prod_pos fun p hm =>
    (hf p (mem_erase.mp hm).2).trans_le (hle p (mem_erase.mp hm).2)
  exact Nat.mul_lt_mul_of_lt_of_le h
    (prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hle p (mem_erase.mp hm).2)) hp

theorem odd_factor_loss {x : ℕ} (hx : Odd x) (h : twoPart (sigma x) ≠ sigma x) :
    12 * twoPart (sigma x) < 5 * budget x ∧
    (¬ 5 ∣ x → 8 * twoPart (sigma x) < 3 * budget x) := by
  have h0 : 0 < x := by have := Nat.odd_iff.mp hx; omega
  rw [twoPart_sigma h0, sigma_blocks h0] at h
  rw [twoPart_sigma h0, budget]
  obtain ⟨q, hq, hn⟩ : ∃ q ∈ x.primeFactors,
      twoPart (block q (x.factorization q)) ≠ block q (x.factorization q) := by
    by_contra! he
    exact h (prod_congr rfl he)
  obtain ⟨hp, h3, he⟩ := odd_block_facts hx hq
  have hn' := nonpure_allowance hp h3 he hn
  have hle : ∀ p ∈ x.primeFactors, twoPart (block p (x.factorization p)) ≤
      allowance p (x.factorization p) := by
    intro p hm
    obtain ⟨hpp, hp3, hpe⟩ := odd_block_facts hx hm
    exact block_allowance hpp hp3 hpe
  refine ⟨product_loss (fun _ _ => twoPart_pos _) hle hq hn'.1, fun h5 =>
    product_loss (fun _ _ => twoPart_pos _) hle hq (hn'.2 ?_)⟩
  exact fun hq5 => h5 (hq5 ▸ Nat.dvd_of_mem_primeFactors hq)

private theorem combine_loss {a b c d w : ℕ}
    (ha : 12 * a < 5 * c) (hb : 8 * b < 3 * d) (hw : 5 * (c * d) ≤ 8 * w) :
    4 * (a * b) < w := by
  have hm := Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega)
  nlinarith only [hm, hw]

theorem two_odd_factors {x y : ℕ} (hx : Odd x) (hy : Odd y) (hc : x.Coprime y)
    (hl : twoPart (sigma x) ≠ sigma x) (hr : twoPart (sigma y) ≠ sigma y) :
    4 * (twoPart (sigma x) * twoPart (sigma y)) < x * y := by
  have h0 : 0 < x := by have := Nat.odd_iff.mp hx; omega
  have h1 : 0 < y := by have := Nat.odd_iff.mp hy; omega
  have hw : 5 * budget (x * y) ≤ 8 * (x * y) :=
    allowance_bound (Nat.odd_mul.mpr ⟨hx, hy⟩)
  rw [budget_mul h0 h1 hc] at hw
  have hL := odd_factor_loss hx hl
  have hR := odd_factor_loss hy hr
  by_cases h5 : 5 ∣ y
  · have h5' : ¬ 5 ∣ x := Nat.prime_five.coprime_iff_not_dvd.mp (hc.of_dvd_right h5).symm
    rw [mul_comm (budget x)] at hw
    rw [mul_comm (twoPart (sigma x))]
    exact combine_loss hR.1 (hL.2 h5') hw
  · exact combine_loss hL.1 (hR.2 h5) hw

theorem sigma_lower {x : ℕ} (hx : 1 < x) : x + 1 ≤ sigma x := by
  have h1 : 1 ∈ x.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hx⟩
  have hs := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h1
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem sigma_strict {x : ℕ} (hx : 1 < x) (hc : ¬x.Prime) : x + 1 < sigma x := by
  have h := sigma_lower hx
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h ⊢
  rw [← Nat.sum_properDivisors_eq_one_iff_prime] at hc
  omega

theorem nonpure_near_power {x k : ℕ} (hx : Odd x)
    (hlo : 2 ^ k < sigma x) (hhi : 8 * x < 5 * 2 ^ (k + 1)) :
    twoPart (sigma x) ≠ sigma x := by
  intro he
  rw [← he] at hlo
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlo
  have hle : 2 ^ (k + 1) ≤ twoPart (sigma x) := Nat.pow_le_pow_right (by decide) hk
  have := twoPart_sigma_bound hx
  omega

/-- No upper bound on the exponent or on the prime counts of either neighbor. -/
theorem power_two {k : ℕ} (hk : 1 ≤ k) (h : Covered (2 ^ k)) :
    (2 * 2 ^ k - 1).Prime := by
  by_cases he : k = 1
  · subst k; decide
  have hk2 : 2 ≤ k := by omega
  have hn : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  let x := 2 * 2 ^ k - 1
  let y := 2 * 2 ^ k + 1
  have hx : Odd x := Nat.odd_iff.mpr (by unfold x; omega)
  have hy : Odd y := Nat.odd_iff.mpr (by unfold y; omega)
  have hx1 : 1 < x := by unfold x; omega
  have hy1 : 1 < y := by unfold y; omega
  by_contra hc
  have hl : twoPart (sigma x) ≠ sigma x := by
    apply nonpure_near_power (k := k + 1) hx
    · have := sigma_strict hx1 hc
      rw [pow_succ']
      unfold x at *
      omega
    · rw [pow_succ', pow_succ']
      unfold x; omega
  have hr : twoPart (sigma y) ≠ sigma y := by
    apply nonpure_near_power (k := k + 1) hy
    · have := sigma_lower hy1
      rw [pow_succ']
      unfold y at *
      omega
    · rw [pow_succ', pow_succ']
      unfold y; omega
  have hxy : x.Coprime y := neighbors_coprime (by omega : 1 < 2 ^ k)
  have hlt := two_odd_factors hx hy hxy hl hr
  have hφ : (2 * 2 ^ k).totient = 2 ^ k := by
    rw [← pow_succ', Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by rfl, mul_one]
  change 2 ^ k * (2 * 2 ^ k).totient ∣ sigma x * sigma y at h
  rw [hφ, ← pow_add] at h
  have hL := sigma_pos (show 0 < x by omega)
  have hU := sigma_pos (show 0 < y by omega)
  have hm : 2 ^ (k + k) ∣ twoPart (sigma x * sigma y) :=
    (Nat.prime_two.pow_dvd_iff_dvd_ordProj (Nat.mul_pos hL hU).ne').mp h
  rw [twoPart_mul hL hU, pow_add] at hm
  have hle := Nat.le_of_dvd (Nat.mul_pos (twoPart_pos _) (twoPart_pos _)) hm
  have eq : x + 1 = 2 * 2 ^ k := by unfold x; omega
  unfold y at hlt
  nlinarith only [hlt, hle, congrArg (· * (2 * 2 ^ k + 1)) eq, eq]
end MO461219

-- MO461219.Order
namespace MO461219

theorem block_order {q e p : ℕ} (hq : 1 < q) (hp : p.Prime) (h : p ∣ block q e) :
    orderOf (q : ZMod p) ∣ e + 1 ∧ orderOf (q : ZMod p) ∣ p - 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow : q ^ (e + 1) ≡ 1 [MOD p] :=
    Nat.ModEq.of_dvd (dvd_mul_left p _) ((block_dvd_iff hq e p).mp h)
  have hm : (q : ZMod p) ^ (e + 1) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hpow
  have hne : (q : ZMod p) ≠ 0 := by
    intro h0
    simp [h0] at hm
  exact ⟨orderOf_dvd_of_pow_eq_one hm, ZMod.orderOf_dvd_card_sub_one hne⟩

theorem block_order_one {q e p : ℕ} (hq : 1 < q) (hp : p.Prime)
    (hc : (e + 1).Coprime (p - 1)) (h : p ∣ block q e) : p ∣ q - 1 := by
  obtain ⟨hl, hr⟩ := block_order hq hp h
  have he := (hc.of_dvd_left hl).eq_one_of_dvd hr
  have h1 : (q : ZMod p) = 1 := orderOf_eq_one_iff.mp he
  rw [← Nat.modEq_iff_dvd' hq.le]
  exact ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using h1)).symm

theorem block_lte {q p : ℕ} (hq : 1 < q) (hp : p.Prime) (ho : Odd p)
    (h : p ∣ q - 1) (e : ℕ) :
    (block q e).factorization p = (e + 1).factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnot : ¬p ∣ q := by
    intro hd
    have hh := Nat.dvd_sub hd h
    rw [Nat.sub_sub_self hq.le] at hh
    exact hp.not_dvd_one hh
  have ht := padicValNat.pow_sub_pow ho hq h hnot (Nat.succ_ne_zero e)
  rw [one_pow, ← block_identity hq.le, Nat.add_sub_cancel,
    padicValNat.mul (by omega) (block_pos q e).ne'] at ht
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  exact Nat.add_left_cancel ht
end MO461219

-- MO461219.OddPart
namespace MO461219
open Finset
def part (p x : ℕ) := p ^ x.factorization p

theorem part_pos (p x : ℕ) : 0 < part p x := Nat.ordProj_pos x p
end MO461219

-- MO461219.Odd.Length
namespace MO461219.OddPower
open Finset
variable {q e p d g : ℕ}
def rest (p S : ℕ) := S / part p S

theorem rest_pos {S : ℕ} (p : ℕ) (hs : 0 < S) : 0 < rest p S :=
  Nat.ordCompl_pos p hs.ne'

theorem part_rest (p S : ℕ) : part p S * rest p S = S :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem rest_dvd (p S : ℕ) : rest p S ∣ S := Nat.ordCompl_dvd _ _

theorem rest_mul (p x y : ℕ) : rest p (x*y) = rest p x * rest p y :=
  Nat.ordCompl_mul _ _ _

theorem split_block (hq : 1 < q) (hg : 0 < g) (hd : 0 < d)
    (he : e+1 = g*d) :
    block q e = block q (g-1) * block (q^g) (d-1) := by
  have h₁ := block_identity hq.le (g-1)
  rw [Nat.sub_add_cancel hg] at h₁
  have hqg : 1 < q^g := one_lt_pow₀ hq hg.ne'
  have h₂ := block_identity hqg.le (d-1)
  rw [Nat.sub_add_cancel hd, ← pow_mul, ← he, ← block_identity hq.le] at h₂
  have h₃ : q^g-1 = (q-1)*block q (g-1) := by omega
  rw [h₃,mul_assoc] at h₂
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q-1) (Nat.add_right_cancel h₂.symm)

theorem prime_length_divisor {r : ℕ} (hq : 1 < q) (hl : (e+1).Prime)
    (hr : r.Prime) (hs : r ∣ block q e) : r = e+1 ∨ e+1 ∣ r-1 := by
  by_cases hh : (e+1).Coprime (r-1)
  · left
    have hd := block_order_one hq hr hh hs
    have hmod := (Nat.modEq_iff_dvd' hq.le).mpr hd
    have hh' := (block_at_one hmod.symm e).symm.trans hs.modEq_zero_nat
    exact (Nat.prime_dvd_prime_iff_eq hr hl).mp (Nat.modEq_zero_iff_dvd.mp hh')
  · exact .inr (not_not.mp (mt hl.coprime_iff_not_dvd.mpr hh))
end MO461219.OddPower

-- MO461219.Odd.Gap
namespace MO461219.OddPower
variable {p q r e j i a b l : ℕ}

theorem lift_lt (hp : p.Prime) (ho : Odd p) (hab : a < b) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hpa : ¬p ∣ b) (hm : a ≡ b [MOD p])
    (hh : a^l ≡ b^l [MOD p^j]) : a ≡ b [MOD p^j] := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hi := padicValNat.pow_sub_pow ho hab ((Nat.modEq_iff_dvd' hab.le).mp hm)
    hpa hle.ne'
  rw [← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp,Nat.factorization_eq_zero_of_not_dvd hpl,add_zero] at hi
  have hlt := Nat.pow_lt_pow_left hab hle.ne'
  rw [Nat.modEq_iff_dvd' hlt.le,hp.pow_dvd_iff_le_factorization (by omega),hi] at hh
  rw [Nat.modEq_iff_dvd' hab.le,hp.pow_dvd_iff_le_factorization (by omega)]
  exact hh

theorem lift (hp : p.Prime) (ho : Odd p) (hle : 0 < l)
    (hpl : ¬ p ∣ l) (hm : a ≡ b [MOD p]) (hj : 0 < j)
    (ha : a^l ≡ 1 [MOD p^j]) (hb : b^l ≡ 1 [MOD p^j]) : a ≡ b [MOD p^j] := by
  have hn (t : ℕ) (h : t^l ≡ 1 [MOD p^j]) : ¬p ∣ t := by
    intro ht
    have htp : t^l ≡ 0 [MOD p] := (ht.trans (dvd_pow_self t hle.ne')).modEq_zero_nat
    exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
      ((h.symm.of_dvd (dvd_pow_self p hj.ne')).trans htp))
  rcases lt_trichotomy a b with he | he | he
  · exact lift_lt hp ho he hle hpl (hn b hb) hm (ha.trans hb.symm)
  · rw [he]
  · exact (lift_lt hp ho he hle hpl (hn a ha) hm.symm (hb.trans ha.symm)).symm

theorem power_residue (hp : p.Prime) (ho : Odd p) (hl : l.Prime)
    (hpl : ¬p ∣ l) (hj : 0 < j) (hq : ¬ q ≡ 1 [MOD p])
    (hq' : q^l ≡ 1 [MOD p^j]) (hr' : r^l ≡ 1 [MOD p^j]) :
    ∃ u < l, q^u ≡ r [MOD p^j] := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact l.Prime := ⟨hl⟩
  letI : NeZero l := ⟨hl.ne_zero⟩
  have h (v : ℕ) (hv : v^l ≡ 1 [MOD p^j]) : (v : ZMod p)^l = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (hv.of_dvd (dvd_pow_self p hj.ne'))
  have hne : (q : ZMod p) ≠ 1 := by
    intro he
    exact hq ((ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using he))
  have hpr : IsPrimitiveRoot (q : ZMod p) l := by
    simpa only [orderOf_eq_prime (h q hq') hne] using IsPrimitiveRoot.orderOf (q : ZMod p)
  obtain ⟨u,hu,hu'⟩ := hpr.eq_pow_of_pow_eq_one (h r hr')
  have hm : q^u ≡ r [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hu')
  refine ⟨u,hu,lift hp ho hl.pos hpl hm hj ?_ hr'⟩
  rw [← pow_mul,mul_comm u l,pow_mul]
  simpa using hq'.pow u

theorem block_strict {q : ℕ} (he : 0 < e) : q^e < block q e := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show block q (e+1) = block q e + q^(e+1) from Finset.sum_range_succ _ _]
  change q^(e+1) < block q e + q^(e+1)
  have := block_pos q e
  omega
end MO461219.OddPower

-- MO461219.Pair
namespace MO461219

theorem odd_center_factor {n : ℕ} (hn : 1 < n) (h : Covered n)
    (hc : ¬ (2 * n - 1).Prime) : ∃ q ∈ (2 * n).primeFactors, q ≠ 2 := by
  by_contra hno
  push Not at hno
  have hn2 : 2 ∣ 2 * n := dvd_mul_right _ _
  have he : (2 * n).primeFactors = {2} := by
    ext q
    rw [Finset.mem_singleton]
    exact ⟨hno q, fun hq => hq.symm ▸ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,hn2,by omega⟩⟩
  have hx : (∏ q ∈ (2 * n).primeFactors, q ^ (2 * n).factorization q) = 2 * n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [he,Finset.prod_singleton] at hx
  have hp := Nat.prime_two.factorization_pos_of_dvd (by omega : 2 * n ≠ 0) hn2
  obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [he,pow_succ'] at hx
  have heq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hx
  rw [← heq] at h hc hn
  have hepos : 1 ≤ e := by
    by_contra! hk
    have he0 : e = 0 := by omega
    simp [he0] at hn
  exact hc (power_two hepos h)
end MO461219

-- MO461219.Surplus
namespace MO461219
open Finset
def AllPrimes (m : ℕ) := (m - 1).primeFactors ∪ m.primeFactors ∪ (m + 1).primeFactors

/-- J is the integer quotient after multiplying numerator and denominator by 2. -/
def QuotientAt (m J : ℕ) : Prop :=
  2 * (sigma (m - 1) * sigma (m + 1)) = m * m.totient * J

theorem has_quotient {n : ℕ} (h : Covered n) : ∃ J, QuotientAt (2 * n) J :=
  (covered_scaled n).mp h

theorem sigma_radical_bound {m : ℕ} (hm : 0 < m) :
    sigma m * predecessors m ≤ m * radical m := by
  have hprod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have he := prod_le_prod (s := m.primeFactors)
    (f := fun q => block q (m.factorization q) * (q - 1))
    (g := fun q => q ^ m.factorization q * q)
    (fun _ _ => Nat.zero_le _) (by
      intro q hq
      rw [mul_comm, mul_comm _ q]
      exact (block_bound (Nat.prime_of_mem_primeFactors hq).one_lt _).le)
  rwa [prod_mul_distrib,prod_mul_distrib,hprod,← sigma_blocks hm] at he

theorem quotient_bound {n J : ℕ} (hn : 1 < n) (h : QuotientAt (2 * n) J) :
    J * (∏ q ∈ AllPrimes (2 * n), (q - 1)) < 2 * ∏ q ∈ AllPrimes (2 * n), q := by
  let m := 2 * n
  have hm : 2 < m := by unfold m; omega
  have hlo : 0 < m - 1 := by omega
  have hhi : 0 < m + 1 := by omega
  have hpos : 0 < m := by omega
  have hc₁ : (m-1).Coprime m := by
    conv_rhs => rw [show m = m-1+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)|>.symm
  have hc₂ : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hc₃ : (m-1).Coprime (m+1) := neighbors_coprime hn
  have hdis : Disjoint ((m-1).primeFactors ∪ m.primeFactors) (m+1).primeFactors :=
    disjoint_union_left.mpr ⟨hc₃.disjoint_primeFactors,hc₂.disjoint_primeFactors⟩
  change J * (∏ q ∈ AllPrimes m, (q-1)) < 2 * ∏ q ∈ AllPrimes m, q
  rw [AllPrimes, prod_union hdis, prod_union hc₁.disjoint_primeFactors,
      prod_union hdis, prod_union hc₁.disjoint_primeFactors]
  change J * (predecessors (m-1) * predecessors m * predecessors (m+1)) <
    2 * (radical (m-1) * radical m * radical (m+1))
  have ht : m.totient * radical m = m * predecessors m := Nat.totient_mul_prod_primeFactors _
  have hs := Nat.mul_le_mul (sigma_radical_bound hlo) (sigma_radical_bound hhi)
  change 2 * (sigma (m-1) * sigma (m+1)) = m * m.totient * J at h
  have H := congrArg (fun v => v * radical m) h
  have hi := congrArg (fun v => v * (m * J)) ht
  have he : 2 * (sigma (m-1) * sigma (m+1)) * radical m = m ^ 2 * predecessors m * J := by
    nlinarith only [H,hi]
  have hlt : (m - 1) * (m + 1) < m ^ 2 := by
    nlinarith only [congrArg (· * (m+1)) (Nat.sub_add_cancel hpos)]
  have hlt' := Nat.mul_lt_mul_of_pos_right hlt
    (mul_pos (mul_pos (radical_pos (m-1)) (radical_pos m)) (radical_pos (m+1)))
  apply Nat.lt_of_mul_lt_mul_left (a := m ^ 2)
  nlinarith only [congrArg (fun z => z * (predecessors (m-1) * predecessors (m+1))) he,
    Nat.mul_le_mul_right (radical m) hs,hlt']
end MO461219

-- MO461219.Parity
namespace MO461219
open Finset

theorem odd_square_mod_eight {y : ℕ} (hy : Odd y) : y ^ 2 ≡ 1 [MOD 8] := by
  have ho := Nat.odd_iff.mp hy
  have h : y ≡ y % 8 [MOD 8] := by simp [Nat.ModEq]
  apply (h.pow 2).trans
  rcases (by omega : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7) with h | h | h | h <;>
    rw [h] <;> decide
end MO461219

-- MO461219.Scale.Two
namespace MO461219.Scale
open OddPower Finset
variable {x A k q j e t b u M : ℕ}

theorem two_lift (hq : 3 ≤ q) (ho : Odd q) (he : Even (e+1)) :
    2*part 2 (block q e) = part 2 (q+1)*part 2 (e+1) := by
  have hh := padicValNat.pow_two_sub_one (by omega : 1 < q) ho.not_two_dvd_nat
    (Nat.succ_ne_zero e) he
  rw [← block_identity (by omega : 1 ≤ q),Nat.add_sub_cancel,padicValNat.mul
    (by omega) (block_pos _ _).ne'] at hh
  have h : (block q e).factorization 2+1 = (q+1).factorization 2+(e+1).factorization 2 := by
    simp only [Nat.factorization_def _ Nat.prime_two]
    simp only [Nat.succ_eq_add_one] at hh
    omega
  rw [part,part,part,← pow_succ',h,pow_add]
end MO461219.Scale

-- MO461219.Six.Grid
namespace MO461219.Six
open Finset
def regular (x : ℕ) : Prop := ∃ i j : ℕ, x = 2^(i+1)*3^j
def value (ij : ℕ × ℕ) := 2^(ij.1+1)*3^ij.2

theorem halves (n : ℕ) : (∑ i ∈ range n, (1:ℚ)/2^(i+1)) + 1/2^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ _ n]
    apply Eq.trans _ ih
    ring

theorem thirds (n : ℕ) : (∑ j ∈ range n, (1:ℚ)/3^j) + 3/(2*3^n) = 3/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    apply Eq.trans _ ih
    ring

theorem rectangle (a b : ℕ) :
    (∑ v ∈ range a ×ˢ range b, (1:ℚ)/value v) ≤ 3/2 := by
  rw [sum_product]
  simp only [value,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,mul_inv]
  simp_rw [← mul_sum,← sum_mul,← one_div]
  apply le_trans (mul_le_mul (b:=(1:ℚ)) (d:=3/2) ?_ ?_ ?_ ?_) (by norm_num)
  · have := halves a
    have h : 0 ≤ (1:ℚ)/2^a := by positivity
    linarith
  · have := thirds b
    have h : 0 ≤ (3:ℚ)/(2*3^b) := by positivity
    linarith
  · exact sum_nonneg fun _ _ => by positivity
  · exact zero_le_one

theorem grid (s : Finset ℕ) (hs : ∀ x ∈ s, regular x) :
    (∑ x ∈ s, (1:ℚ)/x) ≤ 3/2 := by
  have h (x : ℕ) : ∃ v, x ∈ s → value v=x := by
    by_cases hx : x ∈ s
    · obtain ⟨i,j,h⟩ := hs x hx
      exact ⟨(i,j),fun _ => h.symm⟩
    exact ⟨(0,0),fun h => (hx h).elim⟩
  choose v hv using h
  obtain ⟨a,ha⟩ := exists_nat_subset_range (s.image (fun x => (v x).1))
  obtain ⟨b,hb⟩ := exists_nat_subset_range (s.image (fun x => (v x).2))
  have hsub : s.image v ⊆ range a ×ˢ range b := by
    intro ij hij
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hij
    exact mem_product.mpr ⟨ha (mem_image_of_mem _ hx), hb (mem_image_of_mem _ hx)⟩
  have hi : Set.InjOn v (↑s) :=
    fun x hx y hy h => (hv x hx).symm.trans ((congrArg value h).trans (hv y hy))
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun v => (1:ℚ)/value v) hsub
    (fun _ _ _ => by positivity)).trans (rectangle a b)
  rw [sum_image hi] at ht
  exact (sum_congr rfl (fun x hx => by rw [hv x hx])).symm.le.trans ht
set_option maxHeartbeats 900000 in
def small : Finset ℕ := {2,4,6,8,12,16,18,24,32,36,48,54,64,72,96,108,128,144,162,192,216,256,288}

set_option maxHeartbeats 900000 in
theorem tail (s : Finset ℕ) (hs : ∀ q ∈ s, regular (q+1) ∧ 288 < q+1) :
    (∑ q ∈ s, (1:ℚ)/↑(q+1)) ≤ 613/20736 := by
  have hsmall : ∀ x ∈ small, regular x := by
    have h : ∀ x ∈ small, ∃ i ∈ range 8, ∃ j ∈ range 6, x = 2^(i+1)*3^j := by decide +kernel
    intro x hx
    obtain ⟨i,_,j,_,he⟩ := h x hx
    exact ⟨i,j,he⟩
  have hsum : (∑ x ∈ small, (1:ℚ)/x)=30491/20736 := by
    norm_num [small,Finset.sum_insert]
  have hdis : Disjoint small (s.image (·+1)) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (hs q hq).2.not_ge ((by decide : ∀ a ∈ small, a ≤ 288) _ hx)
  have h := grid (small ∪ s.image (·+1)) (by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hsmall _ h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact (hs q hq).1)
  rw [sum_union hdis,hsum,sum_image (by intro a _ b _ h;exact Nat.add_right_cancel h)] at h
  linarith

set_option maxHeartbeats 900000 in
theorem loss (s : Finset ℕ) :
    ((↑(∏ q ∈ s, (q+1 : ℕ))) : ℚ)*(1-∑ q ∈ s, (1:ℚ)/↑(q+1)) ≤ ↑(∏ q ∈ s, q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq,sum_insert hq,prod_insert hq,Nat.cast_mul,Nat.cast_mul]
    let x : ℚ := ↑(∏ q ∈ s, (q+1 : ℕ))
    let y : ℚ := ∑ q ∈ s, (1:ℚ)/↑(q+1)
    have hz : 0 ≤ x*y := by
      have hy : 0 ≤ y := sum_nonneg (fun _ _ => by positivity)
      have hx : 0 ≤ x := Nat.cast_nonneg _
      exact mul_nonneg hx hy
    have he : (↑(q+1 : ℕ):ℚ)*(1/↑(q+1 : ℕ))=1 := by
      rw [one_div,mul_inv_cancel₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg q))
    change (↑(q+1 : ℕ) : ℚ)*x*(1-(1/↑(q+1 : ℕ)+y)) ≤ ↑q*(x*(1-y))
    push_cast at he ⊢
    nlinarith only [congrArg (x * ·) he, hz]

set_option maxHeartbeats 900000 in
theorem tail_ratio (s : Finset ℕ) (hs : ∀ q ∈ s, regular (q+1) ∧ 288 < q+1) :
    20123*(∏ q ∈ s, (q+1)) ≤ 20736*(∏ q ∈ s, q) := by
  have h := mul_le_mul_of_nonneg_left (tail s hs) (Nat.cast_nonneg (α:=ℚ) (∏ q ∈ s, (q+1 : ℕ)))
  apply (Nat.cast_le (α:=ℚ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [h,loss s]
set_option maxHeartbeats 900000 in
def first : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191}

set_option maxHeartbeats 900000 in
theorem first_mem {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q) (hr : regular (q+1)) (h : q+1 ≤ 288) :
    q ∈ first := by
  obtain ⟨i,j,hij⟩ := hr
  have h₁ := Nat.le_mul_of_pos_right (2^(i+1)) (by positivity : 0 < 3^j)
  have h₂ := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^(i+1))
  have hi := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2^(i+1) < 2^9)
  have hj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega : 3^j < 3^6)
  have he : ∀ i : Fin 8, ∀ j : Fin 6, let w := 2^(i.val+1)*3^j.val-1;
    w+1 ≤ 288 → 5 ≤ w → w.Prime → w ∈ first := by decide +kernel
  have hx := he ⟨i,by omega⟩ ⟨j,hj⟩
  dsimp only at hx
  rw [← hij,Nat.add_sub_cancel] at hx
  exact hx h hq hp

set_option maxHeartbeats 900000 in
theorem first_ratio (s : Finset ℕ) (hs : s ⊆ first) :
    10*20736*(∏ q ∈ s, (q+1)) < 19*20123*(∏ q ∈ s, q) := by
  have h : 10*20736*(∏ q ∈ first, (q+1)) < 19*20123*(∏ q ∈ first, q) := by decide +kernel
  have hi := prod_le_prod (s:= first \ s) (f:=fun i => i) (g:=fun i => i+1)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  rw [← prod_sdiff hs,← prod_sdiff hs] at h
  apply Nat.lt_of_mul_lt_mul_right (a:=∏ q ∈ first \ s, q)
  nlinarith only [h,Nat.mul_le_mul_right (∏ q ∈ s, (q+1)) hi]

set_option maxHeartbeats 900000 in
/-- A bound uniform in the number of bases, with no exponent cutoff. -/
theorem regular_ratio (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q ∧ regular (q+1)) :
    10*(∏ q ∈ s, (q+1)) < 19*(∏ q ∈ s, q) := by
  let t := s.filter (fun q => q+1 ≤ 288)
  have hsub : t ⊆ s := filter_subset _ _
  have hlo := first_ratio t (by
    intro q hq
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    obtain ⟨hp,h5,hr⟩ := hs q hm
    exact first_mem hp h5 hr he)
  have hhi := tail_ratio (s \ t) (by
    intro q hq
    obtain ⟨hm,he⟩ := mem_sdiff.mp hq
    exact ⟨(hs q hm).2.2,lt_of_not_ge fun h => he (mem_filter.mpr ⟨hm,h⟩)⟩)
  have hz : 0 < ∏ q ∈ s \ t, q := prod_pos fun q hq => (hs q (mem_sdiff.mp hq).1).1.pos
  rw [← prod_sdiff hsub,← prod_sdiff hsub]
  nlinarith only [Nat.mul_le_mul_right (∏ q ∈ t, (q+1)) hhi,Nat.mul_lt_mul_of_pos_right hlo hz]
end MO461219.Six

-- MO461219.Six.Part
namespace MO461219.Six
open OddPower Finset
variable {x q e i j n m : ℕ}
def outside (x : ℕ) := rest 3 (rest 2 x)

theorem outside_pos (hx : 0 < x) : 0 < outside x := rest_pos _ (rest_pos _ hx)

theorem outside_mul (x y : ℕ) : outside (x*y) = outside x * outside y := by
  rw [outside,rest_mul,rest_mul]
  rfl

theorem outside_dvd : outside x ∣ x := (rest_dvd 3 _).trans (rest_dvd 2 x)

theorem clean (hx : 0 < x) : ¬2 ∣ outside x ∧ ¬3 ∣ outside x :=
  ⟨fun h => Nat.not_dvd_ordCompl Nat.prime_two hx.ne' (h.trans (rest_dvd 3 _)),
    Nat.not_dvd_ordCompl Nat.prime_three (rest_pos 2 hx).ne'⟩

theorem outside_ge (hx : 0 < x) (h : outside x ≠ 1) : 5 ≤ outside x := by
  obtain ⟨_,_⟩ := clean hx
  have := outside_pos hx
  omega

theorem unpack (hx : 0 < x) : part 2 x * part 3 x * outside x = x := by
  have h3 : (rest 2 x).factorization 3 = x.factorization 3 := by
    have he := congrArg (fun y => Nat.factorization y 3) (part_rest 2 x)
    rw [Nat.factorization_mul (part_pos _ _).ne' (rest_pos _ hx).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬3 ∣ part 2 x from
        fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)),zero_add] at he
    exact he
  rw [outside,mul_assoc,show part 3 x=part 3 (rest 2 x) by rw [part,part,h3]]
  exact (congrArg (part 2 x * ·) (part_rest 3 (rest 2 x))).trans (part_rest 2 x)

theorem clean_dvd (hx : 0 < x) (hd : x ∣ n * (2^i*3^j)) : outside x ∣ n := by
  obtain ⟨h2,h3⟩ := clean hx
  have hc : (outside x).Coprime (2^i*3^j) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right i).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right j)
  exact hc.dvd_of_dvd_mul_right (outside_dvd.trans hd)

theorem three_length (hq : 1 < q) (he : Odd (e+1) ∨ 3 ∣ q-1) :
    part 3 (block q e) ∣ e+1 := by
  by_cases hh : 3 ∣ q-1
  · rw [part,block_lte hq Nat.prime_three (by decide) hh]
    exact Nat.ordProj_dvd _ _
  have hc : (e+1).Coprime (3-1) := Nat.coprime_two_right.mpr (he.resolve_right hh)
  have hn := mt (block_order_one hq Nat.prime_three hc (e:=e)) hh
  rw [part,Nat.factorization_eq_zero_of_not_dvd hn,pow_zero]
  exact one_dvd _

theorem two_length (hq : 3 ≤ q) (ho : Odd q) (he : Odd (e+1) ∨ 4 ∣ q-1) :
    part 2 (block q e) ∣ e+1 := by
  rcases Nat.even_or_odd (e+1) with h|h
  · have hv := he.resolve_left (by rw [Nat.even_iff] at h;rw [Nat.odd_iff];omega)
    have hp : part 2 (q+1)=2 := by
      have h1 := Nat.prime_two.factorization_pos_of_dvd (by omega : q+1 ≠ 0) (by omega)
      have hn : ¬2 ≤ (q+1).factorization 2 := fun ht => by
        have := (pow_dvd_pow 2 ht).trans (Nat.ordProj_dvd (q+1) 2)
        omega
      rw [part,show (q+1).factorization 2=1 by omega,pow_one]
    have hl := Scale.two_lift hq ho h
    rw [hp] at hl
    rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hl]
    exact Nat.ordProj_dvd _ _
  have hn : ¬2 ∣ block q e := fun h' =>
    h.not_two_dvd_nat (Nat.modEq_zero_iff_dvd.mp
      ((block_at_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp ho) e).symm.trans h'.modEq_zero_nat))
  rw [part,Nat.factorization_eq_zero_of_not_dvd hn,pow_zero]
  exact one_dvd _

theorem away (hq : 3 ≤ q) (ho : Odd q) (he : Odd (e+1) ∨ (4 ∣ q-1 ∧ 3 ∣ q-1)) :
    block q e ≤ (e+1)*outside (block q e) := by
  have h₂ := two_length hq ho (he.imp_right And.left)
  have h₃ := three_length (by omega : 1 < q) (he.imp_right And.right)
  have hc : (part 2 (block q e)).Coprime (part 3 (block q e)) :=
    (Nat.Coprime.pow_left _ (show Nat.Coprime 2 3 by decide)).pow_right _
  have hb := Nat.le_of_dvd (by omega : 0 < e+1) (hc.mul_dvd_of_dvd_of_dvd h₂ h₃)
  exact (unpack (block_pos q e)).symm.le.trans (Nat.mul_le_mul_right _ hb)

theorem high (hq : 5 ≤ q) (he : 3 ≤ e) : 13*(e+1) ≤ block q e := by
  apply le_trans _ (OddPower.block_strict (by omega : 0 < e)).le
  induction e,he using Nat.le_induction with
  | base => exact (by decide : 13*(3+1) ≤ 5^3).trans (Nat.pow_le_pow_left hq 3)
  | succ e he ih =>
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul ih hq,he]

theorem repeat_bound (hq : 5 ≤ q) (ho : Odd q) (h3 : ¬3 ∣ q) (he : 2 ≤ e) :
    13 ≤ outside (block q e) := by
  rcases Nat.even_or_odd (e+1) with h|h
  · obtain ⟨u,hu⟩ := h
    have hu' : 0 < u-1 := by omega
    have hq2 := Nat.pow_le_pow_left hq 2
    have h4 : 4 ∣ q^2-1 := by
      have h8 := odd_square_mod_eight ho
      unfold Nat.ModEq at h8
      omega
    have hthree : 3 ∣ q^2-1 := by
      rw [← Nat.modEq_iff_dvd' (by omega : 1 ≤ q^2)]
      unfold Nat.ModEq
      rw [Nat.pow_mod]
      rcases (show q%3=1 ∨ q%3=2 by omega) with h|h <;> rw [h]
    have ha := away (by omega : 3 ≤ q^2) ho.pow
      (Or.inr ⟨h4,hthree⟩ : Odd (u-1+1) ∨ _)
    have hb : 13*(u-1+1) ≤ block (q^2) (u-1) := by
      by_cases h1 : u-1=1
      · rw [h1,show block (q^2) 1=q^2+1 by simp [block,sum_range_succ,add_comm]]
        omega
      apply le_trans _ (OddPower.block_strict (q:=q^2) hu').le
      have hr : ∀ k ≥ 2, 13*(k+1) ≤ (q^2)^k := by
        intro k hk
        induction k,hk using Nat.le_induction with
        | base =>
          exact (by decide : 13*(2+1) ≤ 25^2).trans (Nat.pow_le_pow_left hq2 2)
        | succ k hk ih =>
          rw [pow_succ]
          nlinarith only [Nat.mul_le_mul ih hq2,hk]
      exact hr _ (by omega)
    have hh : 13 ≤ outside (block (q^2) (u-1)) := Nat.le_of_mul_le_mul_left
      (by rw [mul_comm _ 13];exact hb.trans ha)
      (by omega : 0 < u-1+1)
    rw [show e=2*(u-1)+1 by omega,block_odd_index,outside_mul]
    exact hh.trans (Nat.le_mul_of_pos_left _ (outside_pos (by omega)))
  have ha := away (e:=e) (by omega : 3 ≤ q) ho (.inl h)
  have hb : 13*(e+1) ≤ block q e ∨ 13 ≤ outside (block q e) := by
    by_cases h2 : e=2
    · subst e
      by_cases h5 : q=5
      · subst q;right;decide +kernel
      left
      have h7 := Nat.pow_le_pow_left (by have := Nat.odd_iff.mp ho;omega : 7 ≤ q) 2
      have := OddPower.block_strict (q:=q) (by decide : 0 < 2)
      omega
    exact .inl (high hq (by omega))
  rcases hb with hb|hb
  · exact Nat.le_of_mul_le_mul_left (by rw [mul_comm _ 13];exact hb.trans ha) (by omega : 0<e+1)
  exact hb
end MO461219.Six

-- MO461219.Predecessors.Length
namespace MO461219.Predecessors
open Finset
variable {q e p g h d U : ℕ}

theorem four_pow (ho : Odd q) (hg : 2 ∣ g) (hq : 3 ≤ q) : 4 ∣ q^g-1 := by
  obtain ⟨t,ht⟩ := hg
  have h : q^g ≡ 1 [MOD 4] := by
    rw [ht,pow_mul]
    simpa using ((odd_square_mod_eight ho).of_dvd (by decide : 4 ∣ 8)).pow t
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow g q (by omega))).mp h.symm
end MO461219.Predecessors

-- MO461219.Cut.Blocks
namespace MO461219.Cut
open Finset
variable {y q f g : ℕ} {s t : Finset ℕ} {u : Finset (ℕ ⊕ ℕ)}
def R (s : Finset ℕ) := ∏ q ∈ s, q
def W (s : Finset ℕ) := ∏ q ∈ s, (q-1)
end MO461219.Cut

-- MO461219.Prefix.Weights
namespace MO461219.Prefix
open Finset
variable {n m p J : ℕ}
def side (m : ℕ) := m^2-1
def support (m : ℕ) := m.primeFactors ∪ (side m).primeFactors
def cost (m p : ℕ) := if p ∣ m then 1 else (side m).factorization p

theorem side_eq (m : ℕ) : side m = (m-1)*(m+1) := by
  simpa [side, mul_comm] using Nat.sq_sub_sq m 1

theorem side_pos (hm : 2 < m) : 0 < side m := by
  rw [side_eq]
  exact mul_pos (by omega) (by omega)

theorem below (hm : 2 < m) : m+1 < side m := by
  rw [side_eq]
  exact lt_mul_of_one_lt_left (by omega) (by omega)

theorem exact_side (hm : 2 < m) : side m+1=m^2 :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))

theorem coprime (hm : 0 < m) : m.Coprime (side m) := by
  rw [side_eq]
  have h : (m-1).Coprime m := by
    conv_rhs => rw [show m = m-1+1 by omega]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)|>.symm
  exact Nat.coprime_mul_iff_right.mpr
    ⟨h.symm,
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)⟩

theorem center_test (hp : p ∈ (side m).primeFactors) : ¬ p ∣ m := by
  intro h
  have hm : 0 < m := by
    by_contra! h0
    have := Nat.pos_of_mem_primeFactors hp
    simp [side,show m = 0 by omega] at hp
  exact (Nat.prime_of_mem_primeFactors hp).ne_one
    (Nat.eq_one_of_dvd_coprimes (coprime hm) h (Nat.dvd_of_mem_primeFactors hp))

theorem mem (hm : 2 < m) (hp : p ∈ support m) :
    p.Prime ∧ p < side m ∧ 0 < cost m p := by
  rcases mem_union.mp hp with h|h
  · have hd := Nat.dvd_of_mem_primeFactors h
    exact ⟨Nat.prime_of_mem_primeFactors h,
      (Nat.le_of_dvd (by omega : 0 < m) hd).trans_lt (by have := below hm;omega),
      by simp [cost,hd]⟩
  · have hq := Nat.prime_of_mem_primeFactors h
    have hd := Nat.dvd_of_mem_primeFactors h
    have he := hq.factorization_pos_of_dvd (side_pos hm).ne' hd
    rw [cost,if_neg (center_test h)]
    refine ⟨hq,?_,he⟩
    rw [side_eq] at hd
    rcases hq.dvd_mul.mp hd with h'|h'
    · exact (Nat.le_of_dvd (by omega : 0 < m-1) h').trans_lt (by have := below hm;omega)
    · exact (Nat.le_of_dvd (by omega : 0 < m+1) h').trans_lt (below hm)
end MO461219.Prefix

-- MO461219.Joint.Equation
namespace MO461219.Joint
open Finset Cut Prefix
variable {n m J q : ℕ} {s t : Finset ℕ}

theorem combine (hn : 1 < n) (hj : QuotientAt (2*n) J) :
    2*R (2*n).primeFactors*sigma (side (2*n))=J*W (2*n).primeFactors*(2*n)^2 := by
  let m := 2*n
  have h₁ : 2*sigma (side m)=m*m.totient*J := by
    rw [side_eq,sigma_mul (neighbors_coprime hn)]
    exact hj
  have h₂ : m.totient*R m.primeFactors=m*W m.primeFactors := Nat.totient_mul_prod_primeFactors m
  calc
    _ = 2*sigma (side m)*R m.primeFactors := by unfold m;ring
    _ = m*J*(m.totient*R m.primeFactors) := by rw [h₁];ring
    _ = _ := by rw [h₂];unfold m;ring
end MO461219.Joint

-- MO461219.Predecessors.Smooth
namespace MO461219.Predecessors
open Finset
variable {P q r e x L : ℕ}
def Smooth (P x : ℕ) : Prop := ∀ p ∈ x.primeFactors, p ≤ P

theorem Smooth.of_dvd (h : Smooth P x) (hx : 0 < x) (hd : q ∣ x) : Smooth P q :=
  fun p hp => h p (Nat.primeFactors_mono hd hx.ne' hp)

theorem block_mono (he : 0 < e) (h : q < r) : block q e < block r e := by
  apply sum_lt_sum (fun i _ => Nat.pow_le_pow_left h.le i)
  exact ⟨1,mem_range.mpr (by omega),by simpa using h⟩
end MO461219.Predecessors

-- MO461219.Joint.Center
namespace MO461219.Joint
open Finset Cut Prefix
variable {m n J p q : ℕ} {s t : Finset ℕ}

theorem side_odd (hn : 0 < n) : Odd (side (2*n)) := by
  rw [side_eq]
  exact (Nat.odd_iff.mpr (by omega : (2*n-1)%2=1)).mul (Nat.odd_iff.mpr (by omega))
end MO461219.Joint

-- MO461219.Predecessors.Uniform
namespace MO461219.Predecessors
open Finset Prefix
variable {P m n J p q e y : ℕ}

theorem off_center (h : Smooth P m) (hm : 0 < m) (hp : p.Prime) (hgt : P < p) :
    p.Coprime (predecessors m * m^2) := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro r hr
    have := h r hr
    have := (Nat.prime_of_mem_primeFactors hr).one_lt
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by
      have := Nat.le_of_dvd (by omega : 0 < r-1) hd;omega)
  · apply Nat.Coprime.pow_right
    exact hp.coprime_iff_not_dvd.mpr (fun hd =>
      hgt.not_ge (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩)))

theorem to_quotient (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hd : p ∣ sigma (side (2*n))) (hc : p.Coprime (predecessors (2*n)*(2*n)^2)) :
    p ∣ J := by
  apply hc.dvd_of_dvd_mul_right
  change p ∣ J*(Cut.W (2*n).primeFactors*(2*n)^2)
  rw [←mul_assoc,←Joint.combine hn hj]
  exact dvd_mul_of_dvd_right hd _

theorem quotient_pos (hn : 1 < n) (hj : QuotientAt (2*n) J) : 0 < J := by
    have heq := Joint.combine hn hj
    have hpos : 0 < J*Cut.W (2*n).primeFactors*(2*n)^2 := by
      rw [←heq]
      exact mul_pos (mul_pos (by decide) (radical_pos _)) (sigma_pos (side_pos (by omega)))
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)

theorem factor_three (ho : Odd y) (hq : q ∈ y.primeFactors) : 3 ≤ q ∧ Odd q := by
  have h := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have := Nat.odd_iff.mp h
  have := (Nat.prime_of_mem_primeFactors hq).one_lt
  exact ⟨by omega,h⟩

theorem bounded_supply (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth P (2*n))
    (hp : p.Prime) (hd : p ∣ sigma (side (2*n))) : p ≤ P ∨ p ∣ J := by
  by_cases hh : p ≤ P
  · exact Or.inl hh
  exact Or.inr (to_quotient hn hj hd (off_center hm (by omega) hp (by omega)))
end MO461219.Predecessors

-- MO461219.Size.Log
namespace MO461219.Size
open Finset Real
variable {p K : ℕ} {s : Finset ℕ}

theorem base_cost (hp : p.Prime) (K : ℕ) : K/p ≤ K.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p K < Nat.log p K + 2 by omega)]
  simpa only [pow_one] using single_le_sum
    (f:=fun i => K/p^i) (fun _ _ => Nat.zero_le _) (mem_Ico.mpr
      (show 1 ≤ (1:ℕ) ∧ 1 < Nat.log p K+2 by omega))

theorem cost_factorial (hs : ∀ p ∈ s, p.Prime ∧ p ≤ K) :
    (∏ p ∈ s, p^(K/p)) ∣ K.factorial := by
  have hsub : s ⊆ K.factorial.primeFactors := by
    intro p h
    obtain ⟨hp,hle⟩ := hs p h
    exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_factorial hp.pos hle,(Nat.factorial_pos _).ne'⟩
  have h : (∏ p ∈ K.factorial.primeFactors, p^K.factorial.factorization p) = K.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_pos _).ne'
  refine dvd_trans ?_ ((prod_dvd_prod_of_subset _ _ _ hsub).trans h.dvd)
  apply prod_dvd_prod_of_dvd
  exact fun p hp => pow_dvd_pow _ (base_cost (hs p hp).1 _)

theorem log_budget (hs : ∀ p ∈ s, p.Prime ∧ p ≤ K) (hK : 0 < K) :
    (∑ p ∈ s, log (p : ℝ) / p) ≤ 2*log (K : ℝ) := by
  have hpos : ∀ p ∈ s, 0 < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hs p hp).1.pos
  have hprod := (Nat.le_of_dvd (Nat.factorial_pos K) (cost_factorial hs)).trans
    (Nat.factorial_le_pow K)
  have hcast : (∏ p ∈ s, (p:ℝ)^(K/p)) ≤ (K:ℝ)^K := by exact_mod_cast hprod
  have hlog := log_le_log (prod_pos fun p hp => pow_pos (hpos _ hp) _) hcast
  rw [log_prod (fun p hp => (pow_pos (hpos _ hp) _).ne'),log_pow] at hlog
  simp_rw [log_pow] at hlog
  apply le_of_mul_le_mul_left _ (show 0 < (K : ℝ) by exact_mod_cast hK)
  rw [mul_sum,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hple⟩ := hs p hp
  have hle : K ≤ 2*(K/p)*p := by
    have h1 := Nat.lt_div_mul_add (a:=K) hpr.pos
    have h2 := Nat.le_mul_of_pos_left p (Nat.div_pos hple hpr.pos)
    nlinarith
  have hh : (K : ℝ) / p ≤ 2*(↑(K/p : ℕ) : ℝ) :=
    (div_le_iff₀ (hpos p hp)).mpr (by exact_mod_cast hle)
  apply le_trans (le_of_eq (show (K:ℝ)*(log p/p)=K/p*log p by ring))
  exact (mul_le_mul_of_nonneg_right hh (log_natCast_nonneg _)).trans (le_of_eq (by ring))

theorem harmonic (K : ℕ) :
    (∑ i ∈ Icc 1 K, (i:ℝ)⁻¹) ≤ 1 + log (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    by_cases h0 : K=0
    · subst K;simp
    have hK : 0 < (K:ℝ) := by positivity
    rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]
    have h := log_le_sub_one_of_pos (show 0 < (K:ℝ)/(K+1) by positivity)
    rw [log_div hK.ne' (by positivity)] at h
    have he : (K:ℝ)/(K+1) - 1 = -(K+1:ℝ)⁻¹ := by field_simp;ring
    rw [he] at h
    linarith
end MO461219.Size

-- MO461219.Size.Moment
namespace MO461219.Size
open Finset Real
variable {s : Finset ℕ} {K : ℕ}
def base (s : Finset ℕ) := ∏ p ∈ s, p
noncomputable def part (s : Finset ℕ) : ℝ := (base s : ℝ)⁻¹
noncomputable def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1+(p:ℝ)⁻¹)
noncomputable def moment (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, log (base t : ℝ) * part t

theorem base_pos (hs : ∀ p ∈ s, p.Prime) : 0 < base s :=
  prod_pos (fun p hp => (hs p hp).pos)

theorem weight_pos (s : Finset ℕ) : 0 < weight s :=
  prod_pos fun p _ => by positivity

theorem expand (s : Finset ℕ) : weight s = ∑ t ∈ s.powerset, part t := by
  simp only [weight,prod_one_add,part,base,prod_inv_distrib,Nat.cast_prod]

theorem moment_bound (hs : ∀ p ∈ s, p.Prime) :
    moment s ≤ weight s * ∑ p ∈ s, log (p : ℝ) / p := by
  induction s using Finset.induction_on with
  | empty => simp [moment,base]
  | @insert p s hp ih =>
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hpr := hs p (mem_insert_self _ _)
    have hpp : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hsplit : moment (insert p s) =
        moment s + (p:ℝ)⁻¹ * (log p * weight s + moment s) := by
      rw [expand,moment,sum_powerset_insert hp,moment,mul_sum]
      apply congrArg (_ + ·)
      rw [←sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro t ht
      have hsub := mem_powerset.mp ht
      have hpt : p ∉ t := fun h => hp (hsub h)
      have hpos := base_pos (s:=t) (fun r hr => hs' r (hsub hr))
      have hbase : base (insert p t)=p*base t := prod_insert hpt
      rw [hbase,Nat.cast_mul,log_mul hpp.ne' (by positivity),part,hbase,Nat.cast_mul,
        mul_inv_rev,part]
      ring
    rw [hsplit,show weight (insert p s)=(1+(p:ℝ)⁻¹)*weight s from prod_insert hp,
      sum_insert hp,div_eq_mul_inv]
    have hne : 0 ≤ (p:ℝ)⁻¹ ^ 2 * log p * weight s :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (log_natCast_nonneg _)) (weight_pos _).le
    nlinarith only [ih hs',mul_le_mul_of_nonneg_left (ih hs') (inv_nonneg.mpr hpp.le),hne]

theorem head (hs : ∀ p ∈ s, p.Prime) (X : ℕ) :
    (∑ t ∈ s.powerset.filter (fun t => base t ≤ X), part t) ≤ 1 + log (X:ℝ) := by
  let u := s.powerset.filter (fun t => base t ≤ X)
  have hsub : ∀ t ∈ u, ∀ p ∈ t, p.Prime := fun _ ht p hp =>
    hs p (mem_powerset.mp (mem_filter.mp ht).1 hp)
  have hi : Set.InjOn base (u : Set (Finset ℕ)) := by
    intro t ht v hv he
    exact (Nat.primeFactors_prod (hsub _ ht)).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hsub _ hv)))
  have hmem : u.image base ⊆ Icc 1 X := by
    intro i h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨base_pos (hsub _ ht),(mem_filter.mp ht).2⟩
  apply le_trans _ (harmonic X)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ => (i:ℝ)⁻¹)
    hmem (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i)))
  rw [sum_image hi]
  exact le_rfl

theorem bound (hs : ∀ p ∈ s, p.Prime ∧ p ≤ K) (hK : 1 < K) :
    weight s ≤ 2*(1+4*log (K:ℝ)) := by
  have hpr := fun p hp => (hs p hp).1
  have hlog : 0 < log (K : ℝ) := log_pos (by exact_mod_cast hK)
  let t := s.powerset.filter (fun t => base t ≤ K^4)
  let u := s.powerset.filter (fun t => ¬base t ≤ K^4)
  have hm : 4*log K*(∑ a ∈ u, part a) ≤ moment s := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (f:=fun t => log (base t : ℝ)*part t)
      (show u ⊆ s.powerset from filter_subset _ _) (fun a _ _ =>
        mul_nonneg (log_natCast_nonneg _) (by unfold part;positivity)))
    apply sum_le_sum
    intro a ha
    apply mul_le_mul_of_nonneg_right _ (by unfold part;positivity)
    have hh : (K:ℝ)^4 ≤ base a := by
      exact_mod_cast (lt_of_not_ge (mem_filter.mp ha).2).le
    have h := log_le_log (by positivity) hh
    rw [log_pow] at h
    norm_num at h
    exact h
  have hl := hm.trans ((moment_bound hpr).trans (mul_le_mul_of_nonneg_left
    (log_budget hs (by omega)) (weight_pos s).le))
  have htail : 2 * (∑ a ∈ u, part a) ≤ weight s := by
    apply le_of_mul_le_mul_left _ hlog
    linarith only [hl]
  have he : (∑ a ∈ t, part a)+(∑ a ∈ u, part a)=weight s :=
    (sum_filter_add_sum_filter_not _ _ _).trans (expand s).symm
  have hh := head hpr (K^4)
  rw [Nat.cast_pow,log_pow] at hh
  norm_num at hh
  change (∑ a ∈ t, part a) ≤ _ at hh
  linarith
end MO461219.Size

-- MO461219.Size.Euler
namespace MO461219.Size
open Finset Real
variable {s t : Finset ℕ} {K p b : ℕ}
noncomputable def ratio (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p:ℝ)/(p-1))

theorem ratio_pos (hs : ∀ p ∈ s, 1 < p) : 0 < ratio s := by
  apply prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast hs p hp
  exact div_pos (by linarith) (by linarith)

theorem telescope (s : Finset ℕ) (hl : ∀ p ∈ s, b ≤ p) (hb : 1 < b) :
    ratio s ≤ (b:ℝ)/(b-1)*weight s := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    have hb' : (1:ℝ) < b := by exact_mod_cast hb
    rcases s.eq_empty_or_nonempty with he|hne
    · rw [he,ratio,weight,prod_empty,prod_empty,mul_one]
      exact (one_le_div (by linarith)).mpr (by linarith)
    obtain ⟨p,hp,hm⟩ := exists_min_image s (fun i => i) hne
    have hp' := hl p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast (lt_of_lt_of_le hb hp')
    have hp0 : 0 < (p:ℝ) := by linarith
    have hi := ih (s.erase p) (erase_ssubset hp) (b:=p+1) (by
      intro r hr
      have hh := hm r (mem_erase.mp hr).2
      have hne := (mem_erase.mp hr).1
      omega) (by omega)
    have hle : (p:ℝ)/(p-1) ≤ (b:ℝ)/(b-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith only [show (b:ℝ) ≤ p by exact_mod_cast hp']
    have hE : ratio s = (p:ℝ)/(p-1)*ratio (s.erase p) :=
      (mul_prod_erase _ (fun p : ℕ => (p:ℝ)/(p-1)) hp).symm
    have hW : weight s = (1+(p:ℝ)⁻¹)*weight (s.erase p) :=
      (mul_prod_erase _ (fun p : ℕ => 1+(p:ℝ)⁻¹) hp).symm
    rw [hE,hW]
    apply le_trans (mul_le_mul_of_nonneg_left hi (div_nonneg hp0.le (by linarith)))
    apply le_trans _ (mul_le_mul_of_nonneg_right hle (by have := weight_pos (s.erase p);positivity))
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact le_of_eq (by field_simp)

theorem euler (hs : ∀ p ∈ s, p.Prime ∧ p ≤ K) (hK : 1 < K) :
    ratio s ≤ 4 + 16*log (K:ℝ) := by
  have ht := telescope s (fun p hp => (hs p hp).1.two_le) (by decide)
  norm_num at ht
  linarith only [ht,bound hs hK]
end MO461219.Size

-- MO461219.Size.Mass
namespace MO461219.Size
open Finset Predecessors
variable {D P ℓ p : ℕ} {s t : Finset ℕ}
def depth (D : ℕ) := ∑ p ∈ D.primeFactors, D.factorization p
noncomputable def mass (ℓ D : ℕ) :=
  (ℓ:ℝ)^D.primeFactors.card * ((3/2:ℝ)^depth D / D)
noncomputable def localMass (ℓ p a : ℕ) : ℝ :=
  if a=0 then 1 else (ℓ:ℝ)*(3/(2*p))^a
noncomputable def ceiling (ℓ p : ℕ) : ℝ := 1+3*(ℓ:ℝ)/(2*p-3)

theorem cost_pos (ℓ p a : ℕ) : 0 ≤ localMass ℓ p a := by
  unfold localMass
  split <;> positivity

theorem mass_product (hD : 0 < D) (hs : D.primeFactors ⊆ s) :
    mass ℓ D = ∏ p ∈ s, localMass ℓ p (D.factorization p) := by
  have he : (∏ p ∈ D.primeFactors, p^D.factorization p)=D :=
    Nat.prod_factorization_pow_eq_self hD.ne'
  have hp : ∀ p ∈ D.primeFactors, D.factorization p ≠ 0 := fun p h =>
    ((Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hD.ne'
      (Nat.dvd_of_mem_primeFactors h)).ne'
  have hcast : (∏ p ∈ D.primeFactors, (p:ℝ)^D.factorization p)=(D:ℝ) := by exact_mod_cast he
  rw [← prod_subset (f:=fun p => localMass ℓ p (D.factorization p)) hs (by
    intro p _ hh
    have h : D.factorization p = 0 := by
      by_contra hn
      have ht : p ∈ D.factorization.support := Finsupp.mem_support_iff.mpr hn
      exact hh (by rwa [Nat.support_factorization] at ht)
    simp [localMass,h])]
  have h : ∀ p ∈ D.primeFactors, localMass ℓ p (D.factorization p) =
      (ℓ:ℝ)*((3/2:ℝ)^D.factorization p/(p:ℝ)^D.factorization p) := by
    intro p h
    rw [localMass,if_neg (hp p h),div_mul_eq_div_div,div_pow]
  rw [prod_congr rfl h,prod_mul_distrib,prod_const,prod_div_distrib,hcast,prod_pow_eq_pow_sum]
  rfl

theorem recover (hD : 0 < D) (hs : D.primeFactors ⊆ s) :
    (∏ p ∈ s, p^D.factorization p)=D := by
  refine Eq.trans ?_ (Nat.prod_factorization_pow_eq_self hD.ne')
  exact (Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization])
    (fun p a => p^a) (fun _ _ => pow_zero _)).symm

theorem mass_sum (ℓ : ℕ) (ht : ∀ D ∈ t, 0 < D ∧ D.primeFactors ⊆ s) :
    ∃ M : ℕ, (∑ D ∈ t, mass ℓ D) ≤ ∏ p ∈ s, ∑ a ∈ range (M+1), localMass ℓ p a := by
  classical
  let M := (t ×ˢ s).sup (fun x => x.1.factorization x.2)
  let f := fun (D : ℕ) (p : ℕ) (_ : p ∈ s) => D.factorization p
  let c := fun (g : (p : ℕ) → p ∈ s → ℕ) => ∏ x ∈ s.attach, localMass ℓ x.val (g x.val x.property)
  have hm : t.image f ⊆ s.pi (fun _ => range (M+1)) := by
    intro g h
    obtain ⟨D,hD,rfl⟩ := mem_image.mp h
    apply mem_pi.mpr
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=fun x : ℕ × ℕ => x.1.factorization x.2)
      (show (D,p) ∈ t ×ˢ s from mem_product.mpr ⟨hD,hp⟩)))
  have hi : Set.InjOn f (t : Set ℕ) := by
    intro D hD E hE he
    rw [←recover (ht D hD).1 (ht D hD).2,←recover (ht E hE).1 (ht E hE).2]
    exact prod_congr rfl (fun p hp => congrArg (p ^ ·) (congrFun (congrFun he p) hp))
  refine ⟨M,?_⟩
  rw [prod_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=c) hm
    (fun g _ _ => prod_nonneg (fun _ _ => cost_pos _ _ _)))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun D hD =>
    (mass_product (ht D hD).1 (ht D hD).2).trans
      (prod_attach s (fun p => localMass ℓ p (D.factorization p))).symm)

theorem geometric (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1) (m : ℕ) :
    (∑ i ∈ range m, a^(i+1)) ≤ a/(1-a) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-a)]
  simp_rw [pow_succ']
  rw [←mul_sum,mul_assoc]
  have h := geom_sum_mul a m
  have h1 : (∑ i ∈ range m, a^i)*(1-a) ≤ 1 := by
    nlinarith only [h,pow_nonneg ha m]
  exact (mul_le_mul_of_nonneg_left h1 ha).trans (mul_one _).le

theorem geometric_cost (hp : 2 ≤ p) (M ℓ : ℕ) :
    (∑ a ∈ range (M+1), localMass ℓ p a) ≤ ceiling ℓ p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h3 : 0 < 2*(p:ℝ)-3 := by linarith
  have h2 : 0 < 2*(p:ℝ) := by linarith
  have hh : (3:ℝ)/(2*p) < 1 := (div_lt_one h2).mpr (by linarith)
  rw [sum_range_succ',add_comm,ceiling]
  simp only [localMass,Nat.succ_ne_zero,if_false,if_true,←mul_sum]
  apply add_le_add_right
  apply le_trans (mul_le_mul_of_nonneg_left (geometric _ (by positivity) hh M) (Nat.cast_nonneg ℓ))
  have := sub_pos.mpr hh
  exact le_of_eq (by field_simp)

theorem sum_bound (ℓ : ℕ) (hs : ∀ p ∈ s, 2 ≤ p)
    (ht : ∀ D ∈ t, 0 < D ∧ D.primeFactors ⊆ s) :
    (∑ D ∈ t, mass ℓ D) ≤ ∏ p ∈ s, ceiling ℓ p := by
  obtain ⟨M,hM⟩ := mass_sum ℓ ht
  exact hM.trans (prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => cost_pos _ _ _))
    (fun p hp => geometric_cost (hs p hp) M ℓ))
end MO461219.Size

-- MO461219.Cyclotomic.Values
namespace MO461219.Cyclotomic
open Finset Polynomial
variable {q d p r g h : ℕ}
noncomputable def value (q d : ℕ) := ((cyclotomic d ℤ).eval ↑q).natAbs

theorem lower (hq : 3 ≤ q) (hd : 1 < d) : (q-1)^d.totient < value q d :=
  sub_one_pow_totient_lt_natAbs_cyclotomic_eval hd (by omega)

theorem large (hq : 3 ≤ q) (hd : 1 < d) : 1 < value q d :=
  lt_trans (by omega : 1 < q-1) (sub_one_lt_natAbs_cyclotomic_eval hd (by omega))

theorem nat_abs_prod (s : Finset ℕ) (f : ℕ → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,Int.natAbs_mul,ih]

theorem decomposition (q e : ℕ) :
    (∏ d ∈ (e+1).divisors.erase 1, value q d) = block q e := by
  have he := congrArg (eval (q : ℤ)) (prod_cyclotomic_eq_geom_sum (Nat.succ_pos e) ℤ)
  rw [eval_prod,eval_finsetSum] at he
  simp only [eval_pow,eval_X] at he
  have h : (∑ i ∈ range (e+1), (q : ℤ)^i)=↑(block q e) := by simp [block]
  rw [h] at he
  unfold value
  rw [←nat_abs_prod,he,Int.natAbs_natCast]

theorem value_dvd (q : ℕ) (hd : 1 < d) (h : d ∣ g+1) : value q d ∣ block q g := by
  rw [←decomposition]
  exact dvd_prod_of_mem _ (mem_erase.mpr ⟨ne_of_gt hd,Nat.mem_divisors.mpr ⟨h,by omega⟩⟩)

theorem root (hp : p.Prime) (h : p ∣ value q d) :
    (cyclotomic d (ZMod p)).IsRoot (q : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr h)
  have he := eval₂_at_apply (p:=cyclotomic d ℤ) (Int.castRingHom (ZMod p)) (q : ℤ)
  rw [eval₂_eq_eval_map,map_cyclotomic_int] at he
  rw [IsRoot.def]
  simpa using he.trans hcast

theorem order (hd : 0 < d) (hp : p.Prime) (h : p ∣ value q d) :
    orderOf (q : ZMod p) = d / p^d.factorization p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h0 := Nat.not_dvd_ordCompl hp hd.ne'
  letI : NeZero ((d / p^d.factorization p : ℕ) : ZMod p) := NeZero.of_not_dvd _ h0
  have hr := root hp h
  have hr' : (cyclotomic (p^d.factorization p*(d/p^d.factorization p)) (ZMod p)).IsRoot
      (q : ZMod p) := by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hr
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP (p:=p)).mp hr').eq_orderOf.symm

theorem proper (hq : 3 ≤ q) (hg : 0 < g) (hh : 1 < h) :
    value q (g*h) ∣ block (q^g) (h-1) := by
  have hmem : g ∈ (g*h).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, by nlinarith⟩
  have he := eval_dvd (x:=(q : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
  rw [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_sub,eval_pow,eval_X,eval_one] at he
  have hqg : 1 < q^g := one_lt_pow₀ (by omega : 1 < q) hg.ne'
  have h1 : 1 ≤ q^(g*h) := Nat.one_le_pow _ _ (by omega)
  rw [←Nat.cast_pow,←Nat.cast_one (R:=ℤ),←Nat.cast_sub hqg.le,←Nat.cast_pow,
    ←Nat.cast_sub h1,←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_natCast] at he
  have hb := block_identity hqg.le (h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h),←pow_mul] at hb
  rw [←hb,Nat.add_sub_cancel] at he
  exact (Nat.mul_dvd_mul_iff_left (Nat.sub_pos_of_lt hqg)).mp he
end MO461219.Cyclotomic

-- MO461219.Cyclotomic.Primitive
namespace MO461219.Cyclotomic
variable {q d p r : ℕ}

theorem order_pred (hq : 3 ≤ q) (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ value q d) : orderOf (q : ZMod p) ∣ p-1 := by
  have hb := value_dvd q hd (show d ∣ d-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)])
  exact (block_order (by omega : 1 < q) hp (h.trans hb)).2

theorem old_largest (hq : 3 ≤ q) (hd : 1 < d) (hp : p.Prime)
    (h : p ∣ value q d) (hr : r.Prime) (hrd : r ∣ d) : r ≤ p := by
  have hdiv := order_pred hq hd hp h
  rw [order (by omega) hp h] at hdiv
  rw [← Nat.ordProj_mul_ordCompl_eq_self d p] at hrd
  rcases hr.dvd_mul.mp hrd with hrp|hrc
  · exact Nat.le_of_dvd hp.pos (hr.dvd_of_dvd_pow hrp)
  have := hp.one_lt
  exact (Nat.le_of_dvd (by omega) (hrc.trans hdiv)).trans (Nat.sub_le _ _)

theorem old_lift (hq : 3 ≤ q) (ho : Odd q) (hd : 2 < d) (hp : p.Prime)
    (h : p ∣ value q d) (hold : p ∣ d) {a : ℕ} (ha : p^a ∣ value q d) :
    p^a ∣ p := by
  have hd' : 1 < d := by omega
  have hl : ∀ {r : ℕ}, r.Prime → r ∣ d → r ≤ p := fun hr => old_largest hq hd' hp h hr
  have hor := order_pred hq hd' hp h
  have ho' := order (by omega) hp h
  obtain ⟨g,he⟩ := hold
  have hg : 0 < g := by
    by_contra! h0
    rw [show g=0 by omega,mul_zero] at he
    omega
  have hgq : 3 ≤ q^g := hq.trans (Nat.le_self_pow hg.ne' _)
  have hval : value q d ∣ block (q^g) (p-1) := by
    rw [he,mul_comm];exact proper hq hg hp.one_lt
  have ha' := ha.trans hval
  by_cases h2 : p=2
  · subst p
    have hg2 : 2 ∣ g := by
      obtain ⟨r,hr,hrg⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
      have hdg : g ∣ d := he ▸ dvd_mul_left _ _
      have := hl hr (hrg.trans hdg)
      have := hr.two_le
      rwa [show 2=r by omega]
    have htt := Six.two_length (e:=2-1) hgq ho.pow
      (Or.inr (Predecessors.four_pow ho hg2 hq))
    exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization
      (block_pos (q^g) (2-1)).ne').mp ha')).trans htt
  have hdiv : orderOf (q : ZMod p) ∣ g := by
    have hc := ((hp.coprime_iff_not_dvd.mpr
      (show ¬p ∣ p-1 from fun h' => by
        have := hp.one_lt
        have := Nat.le_of_dvd (by omega) h'
        omega)).of_dvd_right hor).symm
    apply hc.dvd_of_dvd_mul_left
    rw [←he,ho']
    exact Nat.ordCompl_dvd _ _
  have hpow := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have h1 : p ∣ q^g-1 := by
    rw [←Nat.modEq_iff_dvd' (by omega : 1 ≤ q^g)]
    exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using hpow.symm)
  rw [hp.pow_dvd_iff_le_factorization (block_pos _ _).ne',
    block_lte (by omega) hp (hp.odd_of_ne_two h2) h1,
    Nat.sub_add_cancel hp.pos] at ha'
  exact (hp.pow_dvd_iff_le_factorization hp.ne_zero).mpr ha'

theorem larger_than_old (hq : 3 ≤ q) (hd : 1 < d) (hp : p.Prime)
    (hold : p ∣ d) : p < value q d := by
  have hφ : p-1 ≤ d.totient := by
    rw [← Nat.totient_prime hp]
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hold)
  have := hp.one_lt
  have h2 : p ≤ 2^(p-1) := by have h := Nat.lt_two_pow_self (n:=p-1);omega
  exact lt_of_le_of_lt (h2.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hφ).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ q-1) _))) (lower hq hd)

/-- A Zsigmondy theorem for the full range of indices needed here. -/
theorem primitive (hq : 3 ≤ q) (ho : Odd q) (hd : 2 < d) :
    ∃ p : ℕ, p.Prime ∧ p ∣ value q d ∧ orderOf (q : ZMod p)=d := by
  have hd' : 1 < d := by omega
  have hall : ∃ p : ℕ, p.Prime ∧ p ∣ value q d ∧ ¬p ∣ d := by
    by_contra! hn
    obtain ⟨p,hp,hpv⟩ := Nat.exists_prime_and_dvd (large hq hd').ne'
    have hpd := hn p hp hpv
    have hle := larger_than_old hq hd' hp hpd
    have hdv : value q d ∣ p := by
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro r k hr hk
      by_cases hk0 : k=0
      · simp [hk0]
      have hrv := (dvd_pow_self r hk0).trans hk
      have hrp := old_largest hq hd' hp hpv hr (hn r hr hrv)
      have hpr := old_largest hq hd' hr hrv hp hpd
      rw [show r=p by omega] at hk ⊢
      exact old_lift hq ho hd hp hpv hpd hk
    exact hle.not_ge (Nat.le_of_dvd hp.pos hdv)
  obtain ⟨p,hp,hpv,hpd⟩ := hall
  refine ⟨p,hp,hpv,?_⟩
  rw [order (by omega) hp hpv,Nat.factorization_eq_zero_of_not_dvd hpd,pow_zero,Nat.div_one]
end MO461219.Cyclotomic

-- MO461219.Cyclotomic.Transfer
namespace MO461219.Cyclotomic
open Finset Prefix Predecessors
variable {q e d m n J x P : ℕ}

theorem value_two (q : ℕ) : value q 2 = q+1 := by
  rw [value,Polynomial.cyclotomic_two,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,←Nat.cast_add_one,Int.natAbs_natCast]
end MO461219.Cyclotomic

-- MO461219.Size.Residues
namespace MO461219.Size
open Finset Predecessors
variable {q r p ℓ D a : ℕ}

theorem block_pow (hq : 1 < q) (hl : 0 < ℓ) (hd : D ∣ block q (ℓ-1)) :
    q^ℓ ≡ 1 [MOD D] := by
  have h := ((block_dvd_iff hq _ _).mp hd).of_dvd (dvd_mul_left _ _)
  rwa [Nat.sub_add_cancel hl] at h

theorem exceptional (hq : 1 < q) (hl : ℓ.Prime) (ho : Odd ℓ) (ha : 0 < a)
    (hd : ℓ^a ∣ block q (ℓ-1)) : q ≡ 1 [MOD ℓ^a] := by
  have hc : (ℓ-1+1).Coprime (ℓ-1) := by
    rw [Nat.sub_add_cancel hl.pos]
    apply hl.coprime_iff_not_dvd.mpr
    intro h
    have := hl.one_lt
    have := Nat.le_of_dvd (by omega) h
    omega
  have h1 := block_order_one hq hl hc ((dvd_pow_self ℓ ha.ne').trans hd)
  rw [hl.pow_dvd_iff_le_factorization (block_pos _ _).ne',
    block_lte hq hl ho h1,Nat.sub_add_cancel hl.pos,hl.factorization_self] at hd
  rw [show a=1 by omega,pow_one]
  exact ((Nat.modEq_iff_dvd' hq.le).mpr h1).symm

theorem residue (hq : 1 < q) (hr : 1 < r) (hl : ℓ.Prime) (hp : p.Prime)
    (ha : 0 < a) (hd : p^a ∣ block q (ℓ-1)) (hf : p^a ∣ block r (ℓ-1)) :
    ∃ i < ℓ, q^i ≡ r [MOD p^a] := by
  by_cases h2 : ℓ=2
  · subst ℓ
    have he (x : ℕ) : block x (2-1)=x+1 := by norm_num [block,sum_range_succ,add_comm]
    rw [he] at hd hf
    refine ⟨1,by decide,?_⟩
    rw [pow_one]
    exact Nat.ModEq.add_right_cancel' 1 (hd.modEq_zero_nat.trans hf.modEq_zero_nat.symm)
  have hprime : (ℓ-1+1).Prime := by rwa [Nat.sub_add_cancel hl.pos]
  have hdiv := (dvd_pow_self p ha.ne').trans hd
  by_cases he : p=ℓ
  · subst p
    exact ⟨0,hl.pos,by rw [pow_zero];exact (exceptional hr hl (hl.odd_of_ne_two h2) ha hf).symm⟩
  have hpl := mt (Nat.prime_dvd_prime_iff_eq hp hl).mp he
  have hpred := OddPower.prime_length_divisor hq hprime hp hdiv
  rw [Nat.sub_add_cancel hl.pos] at hpred
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hpred.resolve_left he)
  have hne : ¬q ≡ 1 [MOD p] := by
    intro hh
    have h := (block_at_one hh (ℓ-1)).symm.trans hdiv.modEq_zero_nat
    rw [Nat.sub_add_cancel hl.pos] at h
    exact hpl (Nat.modEq_zero_iff_dvd.mp h)
  have := hl.one_lt
  exact OddPower.power_residue hp (hp.odd_of_ne_two (by omega)) hl hpl ha hne
    (block_pow hq hl.pos hd) (block_pow hr hl.pos hf)

theorem all_powers (hD : 0 < D) (h : ∀ p ∈ D.primeFactors, q ≡ r [MOD p^D.factorization p]) :
    q ≡ r [MOD D] := by
  rw [Nat.modEq_iff_dvd]
  have h' : D ∣ (↑r-(q:ℤ)).natAbs := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp ha
    by_cases h0 : a=0
    · simp [h0]
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p h0).trans ha,hD.ne'⟩
    have hph := h p hmem
    rw [←Int.natCast_dvd,←Nat.modEq_iff_dvd]
    exact hph.of_dvd (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization hD.ne').mp ha))
  exact Int.natCast_dvd.mpr h'

theorem fiber (hl : ℓ.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, 1 < q ∧ q < D ∧ D ∣ block q (ℓ-1)) :
    s.card ≤ ℓ^D.primeFactors.card := by
  rcases s.eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hq1,hqD,hqv⟩ := hs q hq
  have hD : 0 < D := by omega
  have hex (r : s) (p : D.primeFactors) :
      ∃ i : Fin ℓ, q^i.val ≡ r.val [MOD p.val^D.factorization p.val] := by
    obtain ⟨hr1,_,hrv⟩ := hs r.val r.property
    have hp := Nat.prime_of_mem_primeFactors p.property
    have ha := hp.factorization_pos_of_dvd hD.ne' (Nat.dvd_of_mem_primeFactors p.property)
    have ht := Nat.ordProj_dvd D p.val
    obtain ⟨i,hi,h⟩ := residue hq1 hr1 hl hp ha (ht.trans hqv) (ht.trans hrv)
    exact ⟨⟨i,hi⟩,h⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro r t he
    have hmod : r.val ≡ t.val [MOD D] := by
      apply all_powers hD
      intro p hp
      have h := hf r ⟨p,hp⟩
      rw [he] at h
      exact h.symm.trans (hf t ⟨p,hp⟩)
    exact Subtype.ext (hmod.eq_of_lt_of_lt (hs r.val r.property).2.1 (hs t.val t.property).2.1)
  simpa using Fintype.card_le_of_injective f hinj
end MO461219.Size

-- MO461219.Size.Progression
namespace MO461219.Size
open Finset Predecessors
variable {ℓ P p i q e : ℕ} {t : Finset ℕ}
def allowed (ℓ P : ℕ) := insert ℓ ((Icc 1 P).image (fun i => ℓ*i+1))

theorem allowed_ge (hl : ℓ.Prime) (hp : p ∈ allowed ℓ P) : 2 ≤ p := by
  rcases mem_insert.mp hp with h|h
  · exact h ▸ hl.two_le
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := Nat.mul_pos hl.pos (mem_Icc.mp hi).1
  omega

theorem permitted (hl : ℓ.Prime) (hq : 1 < q) (hp : p.Prime)
    (hd : p ∣ block q (ℓ-1)) : p = ℓ ∨ ℓ ∣ p-1 := by
  have hprime : (ℓ-1+1).Prime := by rwa [Nat.sub_add_cancel hl.pos]
  have hh := OddPower.prime_length_divisor hq hprime hp hd
  rwa [Nat.sub_add_cancel hl.pos] at hh

theorem in_allowed (hl : ℓ.Prime) (hq : 1 < q) (hp : p.Prime)
    (hd : p ∣ block q (ℓ-1)) (hle : p ≤ P) : p ∈ allowed ℓ P := by
  apply mem_insert.mpr
  rcases permitted hl hq hp hd with h|h
  · exact Or.inl h
  obtain ⟨i,hi⟩ := h
  have := hp.one_lt
  have hi' : 0 < i := Nat.pos_of_mul_pos_left (show 0 < ℓ*i by omega)
  have := Nat.le_mul_of_pos_left i hl.pos
  exact Or.inr (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi',by omega⟩,by omega⟩)

theorem single_ceiling (hl : ℓ.Prime) : ceiling ℓ ℓ ≤ 7 := by
  have hh : (2:ℝ) ≤ ℓ := by exact_mod_cast hl.two_le
  rw [ceiling,← le_sub_iff_add_le']
  exact (div_le_iff₀ (by linarith : 0 < 2*(ℓ:ℝ)-3)).mpr (by linarith)

theorem progress_ceiling (hl : ℓ.Prime) (hi : 1 ≤ i) :
    ceiling ℓ (ℓ*i+1) ≤ (1+(i:ℝ)⁻¹)^3 := by
  have hl' : (2:ℝ) ≤ ℓ := by exact_mod_cast hl.two_le
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hpos : 0 < (i:ℝ) := by linarith
  have hm : (2:ℝ) ≤ ℓ*(i:ℝ) := by nlinarith
  unfold ceiling
  push_cast
  have hle : 3*(ℓ:ℝ)/(2*(ℓ*i+1)-3) ≤ 3/(i:ℝ) := by
    rw [div_le_div_iff₀ (by nlinarith) hpos]
    nlinarith
  rw [div_eq_mul_inv (3:ℝ)] at hle
  have h0 := inv_pos.mpr hpos
  nlinarith only [hle,sq_nonneg ((i:ℝ)⁻¹),pow_nonneg h0.le 3]

theorem progression (P : ℕ) : (∏ i ∈ Icc 1 P, (1+(i:ℝ)⁻¹)) = P+1 := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [prod_Icc_succ_top (by omega),ih,Nat.cast_add,Nat.cast_one]
    have h : (P:ℝ)+1 ≠ 0 := by positivity
    field_simp

theorem total_ceiling (hl : ℓ.Prime) (P : ℕ) :
    (∏ p ∈ allowed ℓ P, ceiling ℓ p) ≤ 7*((P:ℝ)+1)^3 := by
  have he : ℓ ∉ (Icc 1 P).image (fun i => ℓ*i+1) := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have := Nat.le_mul_of_pos_right ℓ (mem_Icc.mp hi).1
    omega
  have hinj : Set.InjOn (fun i : ℕ => ℓ*i+1) (↑(Icc 1 P)) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl.pos (Nat.add_right_cancel h)
  rw [allowed,prod_insert he,prod_image hinj,←progression,←prod_pow]
  have hp (i : ℕ) (hi : i ∈ Icc 1 P) : 0 ≤ ceiling ℓ (ℓ*i+1) := by
    have hle := allowed_ge hl (show ℓ*i+1 ∈ allowed ℓ P from
      mem_insert_of_mem (mem_image_of_mem (fun i => ℓ*i+1) hi))
    have h2 : (2:ℝ) ≤ ↑(ℓ*i+1:ℕ) := by exact_mod_cast hle
    have hpos : 0 < 2*(↑(ℓ*i+1:ℕ):ℝ)-3 := by linarith
    unfold ceiling
    positivity
  exact mul_le_mul (single_ceiling hl)
    (prod_le_prod hp (fun i hi => progress_ceiling hl (mem_Icc.mp hi).1))
    (prod_nonneg hp) (by norm_num)

theorem mass_progression (hl : ℓ.Prime) (ht : ∀ D ∈ t, 0 < D ∧ D.primeFactors ⊆ allowed ℓ P) :
    (∑ D ∈ t, mass ℓ D) ≤ 7*((P:ℝ)+1)^3 :=
  (sum_bound ℓ (fun _ h => allowed_ge hl h) ht).trans (total_ceiling hl _)
end MO461219.Size

-- MO461219.Size.Divisor
namespace MO461219.Size
open Finset Predecessors
variable {D ℓ P k q e : ℕ}
def threshold (P k : ℕ) := P^(24*k)

theorem threshold_le (P : ℕ) (hk : 1 ≤ k) : P ≤ threshold P k :=
  Nat.le_self_pow (by omega) _

theorem depth_bound (hD : 0 < D) (hs : Smooth P D) : D ≤ P^depth D := by
  unfold depth
  rw [←prod_pow_eq_pow_sum]
  have he : (∏ p ∈ D.primeFactors, p^D.factorization p)=D :=
    Nat.prod_factorization_pow_eq_self hD.ne'
  exact he.symm.le.trans (prod_le_prod' fun p hp => Nat.pow_le_pow_left (hs p hp) _)

theorem large_depth (hP : 2 ≤ P) (hk : P ≤ 2^k) (hs : Smooth P D)
    (hl : threshold P k < D) : (P:ℝ)^12 ≤ (3/2:ℝ)^depth D := by
  have hD : 0 < D := by omega
  have he : 24*k < depth D := by
    by_contra! hn
    exact hl.not_ge ((depth_bound hD hs).trans (Nat.pow_le_pow_right (by omega) hn))
  have hk' : (P:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
  calc
    _ ≤ ((2:ℝ)^k)^12 := pow_le_pow_left₀ (by positivity) hk' 12
    _ = (2:ℝ)^(12*k) := by rw [←pow_mul,mul_comm k]
    _ ≤ ((3/2:ℝ)^2)^(12*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/2:ℝ)^(24*k) := by rw [←pow_mul,←mul_assoc];norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he.le

theorem prime_block (hq : 1 < q) (hl : ℓ.Prime) (hd : ℓ ∣ e+1) :
    block q (ℓ-1) ∣ block q e := by
  obtain ⟨r,hr⟩ := hd
  have h : 0 < r := Nat.pos_of_mul_pos_left (show 0 < ℓ*r by omega)
  rw [OddPower.split_block hq hl.pos h hr]
  exact dvd_mul_right _ _

theorem prime_limit (hq : 1 < q) (hl : ℓ.Prime) (hs : Smooth P (block q (ℓ-1))) :
    ℓ ≤ P := by
  have := hl.one_lt
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (block_gt_one (by omega : 0 < q)
    (by omega : 0 < ℓ-1)).ne'
  have hle := hs p (Nat.mem_primeFactors.mpr ⟨hp,hd,(block_pos _ _).ne'⟩)
  rcases permitted hl hq hp hd with hh|hh
  · omega
  have := hp.one_lt
  have := Nat.le_of_dvd (by omega) hh
  omega

structure Witness (P ℓ q D : ℕ) : Prop where
  one : 1 < q
  above : q < D
  below : D ≤ P*q
  divides : D ∣ block q (ℓ-1)
  smooth : Smooth P D

theorem witness (hq : 1 < q) (hl : ℓ.Prime) (hs : Smooth P (block q (ℓ-1))) :
    ∃ D, Witness P ℓ q D := by
  let b := block q (ℓ-1)
  have h0 := hl.one_lt
  have hbig : q < b := (Nat.le_self_pow (by omega : ℓ-1 ≠ 0) q).trans_lt
    (OddPower.block_strict (by omega : 0 < ℓ-1))
  have h : ∃ D, q < D ∧ D ∣ b := ⟨b,hbig,dvd_rfl⟩
  let D := Nat.find h
  have hD : q < D ∧ D ∣ b := Nat.find_spec h
  have hd0 : 0 < D := by omega
  have hsd := hs.of_dvd (block_pos _ _) hD.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hpP := hsd p (Nat.mem_primeFactors.mpr ⟨hp,hd,hd0.ne'⟩)
  obtain ⟨r,hr⟩ := hd
  have hr0 : 0 < r := Nat.pos_of_mul_pos_left (show 0 < p*r by omega)
  have hrd : r < D := by rw [hr];exact lt_mul_of_one_lt_left hr0 hp.one_lt
  have hrq : r ≤ q := by
    by_contra! ht
    exact (Nat.find_min h hrd) ⟨ht,(show r ∣ D by rw [hr];exact dvd_mul_left _ _).trans hD.2⟩
  exact ⟨D,hq,hD.1,by rw [hr];exact Nat.mul_le_mul hpP hrq,hD.2,hsd⟩

theorem Witness.allowed_support (h : Witness P ℓ q D) (hl : ℓ.Prime) :
    D.primeFactors ⊆ allowed ℓ P := fun _ hp =>
  in_allowed hl h.one (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans h.divides) (h.smooth _ hp)

theorem Witness.charge (h : Witness P ℓ q D) (hP : 2 ≤ P) (hk : P ≤ 2^k)
    (hq : threshold P k < q) :
    (P:ℝ)^12 * (q:ℝ)⁻¹ ≤ P * ((3/2:ℝ)^depth D / D) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.one)
  have hD : 0 < (D:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt h.above)
  have hle : (D:ℝ) ≤ P*(q:ℝ) := by exact_mod_cast h.below
  have hh := large_depth hP hk h.smooth (hq.trans h.above)
  calc
    _ ≤ (3/2:ℝ)^depth D * (q:ℝ)⁻¹ := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := by
      rw [←div_eq_mul_inv,←mul_div_assoc,div_le_div_iff₀ hq' hD]
      exact (mul_le_mul_of_nonneg_left hle (show 0 ≤ (3/2:ℝ)^depth D by positivity)).trans
        (le_of_eq (by ring))
end MO461219.Size

-- MO461219.Size.Tail
namespace MO461219.Size
open Finset Predecessors
variable {P k D ℓ : ℕ} {s : Finset ℕ}

theorem fiber_sum (hP : 2 ≤ P) (hk : P ≤ 2^k) (hl : ℓ.Prime)
    (hs : ∀ q ∈ s, threshold P k < q ∧ Witness P ℓ q D) :
    (∑ q ∈ s, (P:ℝ)^12 * (q:ℝ)⁻¹) ≤ P * mass ℓ D := by
  have hf := fiber hl s (by
    intro q hq
    have h := (hs q hq).2
    exact ⟨h.one,h.above,h.divides⟩ : ∀ q ∈ s, 1 < q ∧ q < D ∧ D ∣ block q (ℓ-1))
  have hcast : (s.card:ℝ) ≤ (ℓ:ℝ)^D.primeFactors.card := by exact_mod_cast hf
  apply le_trans (sum_le_sum (fun q hq => (hs q hq).2.charge hP hk (hs q hq).1))
  rw [sum_const,nsmul_eq_mul,mass]
  exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans (le_of_eq (by ring))

theorem level_sum (hP : 2 ≤ P) (hk : P ≤ 2^k)
    (hs : ∀ q ∈ s, threshold P k < q ∧ 1 < q ∧ ℓ.Prime ∧ Smooth P (block q (ℓ-1))) :
    (∑ q ∈ s, (P:ℝ)^12 * (q:ℝ)⁻¹) ≤ P * (7*((P:ℝ)+1)^3) := by
  rcases s.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty];positivity
  obtain ⟨r,hr⟩ := hne
  have hl := (hs r hr).2.2.1
  have hex (q : ℕ) : ∃ D, q ∈ s → Witness P ℓ q D := by
    by_cases hq : q ∈ s
    · obtain ⟨D,hD⟩ := witness (hs q hq).2.1 hl (hs q hq).2.2.2
      exact ⟨D,fun _ => hD⟩
    exact ⟨1,fun h => (hq h).elim⟩
  choose f hf using hex
  have ht : ∀ D ∈ s.image f, 0 < D ∧ D.primeFactors ⊆ allowed ℓ P := by
    intro D hD
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
    exact ⟨Nat.zero_lt_of_lt (hf q hq).above,(hf q hq).allowed_support hl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_progression hl ht) (Nat.cast_nonneg P))
  have hmap : ∀ q ∈ s, f q ∈ s.image f := fun _ h => mem_image_of_mem f h
  rw [←sum_fiberwise_of_maps_to hmap (fun q => (P:ℝ)^12 * (q:ℝ)⁻¹),mul_sum]
  apply sum_le_sum
  intro D _
  apply fiber_sum hP hk hl
  intro q hq
  obtain ⟨hmq,rfl⟩ := mem_filter.mp hq
  exact ⟨(hs q hmq).1,hf q hmq⟩

theorem reciprocal (hP : 2 ≤ P) (hk : P ≤ 2^k) (e : ℕ → ℕ)
    (hs : ∀ q ∈ s, threshold P k < q ∧ 1 < q ∧ 0 < e q ∧ Smooth P (block q (e q))) :
    (∑ q ∈ s, (q:ℝ)⁻¹) ≤ 1/2 := by
  let f := fun q => (e q+1).minFac
  have hdata : ∀ q ∈ s, 1 < q ∧ (f q).Prime ∧ Smooth P (block q (f q-1)) := by
    intro q hq
    obtain ⟨_,h1,he,hsm⟩ := hs q hq
    have hpr : (f q).Prime := Nat.minFac_prime (by omega : e q+1 ≠ 1)
    exact ⟨h1,hpr,hsm.of_dvd (block_pos _ _) (prime_block h1 hpr (Nat.minFac_dvd _))⟩
  have hm : ∀ q ∈ s, f q ∈ Icc 1 P := by
    intro q hq
    obtain ⟨h1,hpr,hsm⟩ := hdata q hq
    exact mem_Icc.mpr ⟨hpr.pos,prime_limit h1 hpr hsm⟩
  have hp : (2:ℝ) ≤ P := by exact_mod_cast hP
  have hp0 : (0:ℝ) < P := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos hp0 12)
  rw [mul_sum,←sum_fiberwise_of_maps_to hm (fun q => (P:ℝ)^12 * (q:ℝ)⁻¹)]
  have hh (ℓ : ℕ) (_ : ℓ ∈ Icc 1 P) :
      (∑ q ∈ s.filter (fun q => f q=ℓ), (P:ℝ)^12 * (q:ℝ)⁻¹) ≤ P*(7*((P:ℝ)+1)^3) := by
    apply level_sum (ℓ:=ℓ) hP hk
    intro q hq
    obtain ⟨hmq,rfl⟩ := mem_filter.mp hq
    exact ⟨(hs q hmq).1,hdata q hmq⟩
  apply le_trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h₁ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (P:ℝ)+1)
    (by linarith : (P:ℝ)+1 ≤ 2*P) 3
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 7
  have h₃ := mul_le_mul_of_nonneg_left h₂ (pow_nonneg hp0.le 5)
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (P:ℝ)),h₃,pow_pos hp0 5]

theorem loss (hs : ∀ p ∈ s, 1 < p) :
    ratio s * (1 - ∑ p ∈ s, (p:ℝ)⁻¹) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp [ratio]
  | @insert p s hp ih =>
    have hh := fun r hr => hs r (mem_insert_of_mem hr)
    have h := ih hh
    have hpos := ratio_pos hh
    have hp' : (1:ℝ) < p := by exact_mod_cast hs p (mem_insert_self _ _)
    have hp0 : (0:ℝ) < p := by linarith
    have hz : 0 ≤ ratio s * (∑ r ∈ s, (r:ℝ)⁻¹) :=
      mul_nonneg hpos.le (sum_nonneg (fun _ _ => by positivity))
    rw [show ratio (insert p s)=(p:ℝ)/(p-1)*ratio s from prod_insert hp,sum_insert hp]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    have he := mul_inv_cancel₀ hp0.ne'
    nlinarith only [mul_le_mul_of_nonneg_left h (sub_pos.mpr hp').le,hz,
      congrArg (ratio s * ·) he]

theorem smooth_tail (hP : 2 ≤ P) (hk : P ≤ 2^k) (e : ℕ → ℕ)
    (hs : ∀ q ∈ s, threshold P k < q ∧ 1 < q ∧ 0 < e q ∧ Smooth P (block q (e q))) :
    ratio s ≤ 2 := by
  have h := reciprocal hP hk e hs
  have h1 := fun q hq => (hs q hq).2.1
  nlinarith only [loss h1,mul_le_mul_of_nonneg_left h (ratio_pos h1).le]
end MO461219.Size

-- MO461219.Size.Quotient
namespace MO461219.Size
open Finset Real Prefix Predecessors
variable {P J k n : ℕ}

theorem ratio_bound (hn : 1 < n) (hj : QuotientAt (2*n) J) :
    (J:ℝ) < 2 * ratio (support (2*n)) := by
  let s := support (2*n)
  have hm : 2 < 2*n := by omega
  have he : AllPrimes (2*n) = s := by
    unfold s support AllPrimes
    rw [side_eq,(neighbors_coprime hn).primeFactors_mul]
    rw [union_assoc,union_left_comm]
  have h := MO461219.quotient_bound hn hj
  rw [he] at h
  have hp (p : ℕ) (h : p ∈ s) := (Prefix.mem hm h).1.one_lt
  have hc : (∏ p ∈ s, ((p:ℝ)-1)) = ↑(∏ p ∈ s, (p-1)) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).le,Nat.cast_one]
  have hpos : 0 < ∏ p ∈ s, (p-1) := prod_pos (fun _ h => Nat.sub_pos_of_lt (hp _ h))
  change (J:ℝ) < 2 * ratio s
  rw [ratio,prod_div_distrib,hc,←Nat.cast_prod,←mul_div_assoc,lt_div_iff₀ (by positivity)]
  exact_mod_cast h

theorem tail_support (hn : 1 < n) (hP : 2 ≤ P) (hk : P ≤ 2^k)
    (hm : Smooth P (2*n)) (hs : Smooth P (sigma (side (2*n)))) :
    ratio ((support (2*n)).filter (fun q => ¬q ≤ threshold P k)) ≤ 2 := by
  have hk0 : 1 ≤ k := by
    by_contra! hh
    rw [show k=0 by omega,pow_zero] at hk
    omega
  apply smooth_tail hP hk (side (2*n)).factorization
  intro q hq
  obtain ⟨hmem,hgt⟩ := mem_filter.mp hq
  have hy : q ∈ (side (2*n)).primeFactors :=
    (mem_union.mp hmem).resolve_left (fun h => hgt ((hm q h).trans (threshold_le P hk0)))
  have hpr := Nat.prime_of_mem_primeFactors hy
  have hpos := side_pos (show 2 < 2*n by omega)
  refine ⟨lt_of_not_ge hgt,hpr.one_lt,hpr.factorization_pos_of_dvd hpos.ne'
    (Nat.dvd_of_mem_primeFactors hy),hs.of_dvd (sigma_pos hpos) ?_⟩
  rw [sigma_blocks hpos]
  exact dvd_prod_of_mem _ hy

theorem joint_bound (hn : 1 < n) (hj : QuotientAt (2*n) J) (hP : 2 ≤ P) (hk : P ≤ 2^k)
    (hm : Smooth P (2*n)) (hs : Smooth P (sigma (side (2*n)))) :
    J ≤ 16 + 1536*k^2 := by
  let s := support (2*n)
  let K := threshold P k
  let a := s.filter (fun q => q ≤ K)
  let b := s.filter (fun q => ¬q ≤ K)
  have hk0 : 1 ≤ k := by
    by_contra! hh
    rw [show k=0 by omega,pow_zero] at hk
    omega
  have hK : 1 < K := hP.trans (threshold_le P hk0)
  have ha : ∀ q ∈ a, q.Prime ∧ q ≤ K := by
    intro q hq
    obtain ⟨hmem,h⟩ := mem_filter.mp hq
    exact ⟨(Prefix.mem (by omega : 2 < 2*n) hmem).1,h⟩
  have hhead := euler ha hK
  have htail : ratio b ≤ 2 := tail_support hn hP hk hm hs
  have heq : ratio s=ratio a*ratio b := by
    unfold ratio a b
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  have hpos := ratio_pos (s:=a) (fun q hq => (ha q hq).1.one_lt)
  have hfull : (J:ℝ) < 2*ratio s := ratio_bound hn hj
  rw [heq] at hfull
  have hh : log (K:ℝ) ≤ 24*(k:ℝ)^2 := by
    have hp0 : (0:ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    have hlog := log_le_log hp0 (show (P:ℝ) ≤ 2^k by exact_mod_cast hk)
    rw [log_pow] at hlog
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hle : log (P:ℝ) ≤ k := hlog.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)])
    unfold K threshold
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)]
  have hle : (J:ℝ) ≤ 16+1536*(k:ℝ)^2 := by
    linarith only [hfull,hh,hhead,mul_le_mul_of_nonneg_left htail hpos.le]
  exact_mod_cast hle

theorem with_trial (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hk : 1 ≤ k) (hm : Smooth (2^k) (2*n)) (hJ : J ≤ 2^k) :
    J ≤ 16+1536*k^2 := by
  apply joint_bound hn hj (Nat.le_self_pow (show k ≠ 0 by omega) _) le_rfl hm
  intro p hp
  rcases bounded_supply hn hj hm (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) with h|h
  · exact h
  exact (Nat.le_of_dvd (quotient_pos hn hj) h).trans hJ

theorem bit_gap (hk : 20 ≤ k) : 16+1536*(k+1)^2 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith only [ih,hk,Nat.mul_le_mul hk hk]

theorem descend (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hk : 20 ≤ k) (hm : Smooth (2^k) (2*n)) (d : ℕ) (h : J ≤ 2^(k+d)) : J ≤ 2^k := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hsm : Smooth (2^(k+d+1)) (2*n) := fun p hp =>
      (hm p hp).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hle := with_trial hn hj (by omega) hsm h
    exact ih (hle.trans (bit_gap (by omega : 20 ≤ k+d)).le)

/-- No bound on any exponent or on either neighboring prime support. -/
theorem quadratic (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hk : 20 ≤ k) (hm : Smooth (2^k) (2*n)) : J ≤ 16+1536*k^2 :=
  with_trial hn hj (by omega) hm (descend hn hj hk hm J (by
    exact (Nat.lt_two_pow_self (n:=J)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
end MO461219.Size

-- MO461219.Size.Exact
namespace MO461219.Size
open Finset Prefix Predecessors
variable {n J P p k c d h x y H : ℕ}

theorem quotient_lt (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hm : Smooth P (2*n)) (hbig : 2^20 ≤ P) : J < P := by
  have hP : 0 < P := by omega
  have hb := Nat.le_log_of_pow_le (by decide : 1 < 2) hbig
  have hk : Smooth (2^(Nat.log 2 P+1)) (2*n) := fun q hq =>
    (hm q hq).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  exact (quadratic hn hj (by omega) hk).trans_lt
    ((bit_gap hb).trans_le (Nat.pow_log_le_self _ hP.ne'))
end MO461219.Size

-- MO461219.Lengths.Transfer
namespace MO461219.Lengths
open Finset Prefix Predecessors
variable {n J p q d ℓ e P : ℕ}

/-- The two ways that order d can be realized in the center budget. -/
def Reach (m d : ℕ) : Prop :=
  ∃ r ∈ m.primeFactors, d ∣ r-1 ∨ ∃ p : ℕ, p.Prime ∧ p ∣ r-1 ∧ d ∣ p-1

theorem off (h : ¬ Reach (2*n) d) (hp : p.Prime) (hd : d ∣ p-1) (hn : 1 < n) :
    p.Coprime (predecessors (2*n)*(2*n)^2) := by
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right
    intro r hr
    exact hp.coprime_iff_not_dvd.mpr fun hv => h ⟨r,hr,.inr ⟨p,hp,hv,hd⟩⟩
  · apply Nat.Coprime.pow_right
    exact hp.coprime_iff_not_dvd.mpr fun hv =>
      h ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hv,by omega⟩,.inl hd⟩

/-- At an odd prime length the only possible old factor is one copy of ℓ. -/
theorem diagonal (hl : ℓ.Prime) (ho : Odd ℓ) (hq : 1 < q) {a : ℕ}
    (ha : ℓ^a ∣ block q (ℓ-1)) : ℓ^a ∣ ℓ := by
  by_cases hz : a=0
  · simp [hz]
  have hd := (dvd_pow_self ℓ hz).trans ha
  have hc : (ℓ-1+1).Coprime (ℓ-1) := by
    rw [Nat.sub_add_cancel hl.pos]
    exact hl.coprime_iff_not_dvd.mpr fun h => by
      have := hl.one_lt
      have := Nat.le_of_dvd (by omega) h
      omega
  rw [hl.pow_dvd_iff_le_factorization (block_pos _ _).ne',
    block_lte hq hl ho (block_order_one hq hl hc hd),Nat.sub_add_cancel hl.pos] at ha
  exact (hl.pow_dvd_iff_le_factorization hl.ne_zero).mpr ha

theorem prime_transfer (hn : 1 < n) (hj : QuotientAt (2*n) J)
    (hl : ℓ.Prime) (ho : Odd ℓ) (hq : 1 < q) (h : ¬ Reach (2*n) ℓ)
    (hs : block q (ℓ-1) ∣ sigma (side (2*n))) : block q (ℓ-1) ∣ ℓ*J := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp ha
  by_cases hz : a=0
  · simp [hz]
  rcases Size.permitted hl hq hp ((dvd_pow_self p hz).trans ha) with he|he
  · subst p
    exact dvd_mul_of_dvd_left (diagonal hl ho hq ha) _
  exact dvd_mul_of_dvd_right (to_quotient hn hj (ha.trans hs) ((off h hp he hn).pow_left a)) _

theorem prime_bound (hn : 1 < n) (hj : QuotientAt (2*n) J) (hl : ℓ.Prime)
    (ho : Odd ℓ) (hq : 1 < q) (h : ¬ Reach (2*n) ℓ)
    (hs : block q (ℓ-1) ∣ sigma (side (2*n))) : q^(ℓ-1) < ℓ*J :=
  (OddPower.block_strict (by have := hl.one_lt;omega : 0 < ℓ-1)).trans_le
    (Nat.le_of_dvd (mul_pos hl.pos (quotient_pos hn hj)) (prime_transfer hn hj hl ho hq h hs))

theorem twice (hp : p.Prime) (ho : Odd d) (hd : 1 < d) (h : d ∣ p-1) :
    2*d < p := by
  have h1 := hp.one_lt
  have h2 := Nat.le_of_dvd (by omega) h
  have he : 2 ∣ p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega));omega
  exact lt_of_le_of_lt (Nat.le_of_dvd (by omega)
    ((Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd he h)) (by omega : p-1 < p)

theorem unreachable (hm : Smooth P (2*n)) (ho : Odd d) (hd : 1 < d) (hh : P ≤ 2*d) :
    ¬Reach (2*n) d := by
  rintro ⟨r,hr,h|⟨p,hp,hp',h⟩⟩
  · exact (twice (Nat.prime_of_mem_primeFactors hr) ho hd h).not_ge ((hm r hr).trans hh)
  have := (Nat.prime_of_mem_primeFactors hr).one_lt
  have := Nat.le_of_dvd (by omega) hp'
  have := hm r hr
  have := twice hp ho hd h
  omega
end MO461219.Lengths

-- MO461219.Lengths.Reciprocal
namespace MO461219.Lengths
open Finset Prefix Predecessors Size
variable {n J p q e P : ℕ} {s t : Finset ℕ}

theorem ratio_mono (hs : s ⊆ t) (ht : ∀ p ∈ t, 1 < p) : ratio s ≤ ratio t := by
  apply prod_le_prod_of_subset_of_one_le hs
  · intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast ht p (hs hp)
    exact div_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr h.le)
  intro p hp _
  have h : (1:ℝ) < p := by exact_mod_cast ht p hp
  exact (one_le_div (by linarith)).mpr (by linarith)

theorem recip_divisors (hn : 0 < n) :
    (∑ d ∈ n.divisors, (d:ℝ)⁻¹) ≤ ratio n.primeFactors := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).one_lt
  have hpos : 0 < predecessors n := prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h))
  have hpre : (∏ p ∈ n.primeFactors, ((p:ℝ)-1))=↑(predecessors n) := by
    rw [predecessors,Nat.cast_prod]
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).le,Nat.cast_one]
  have he : (n:ℝ)*(∑ d ∈ n.divisors, (d:ℝ)⁻¹)=↑(sigma n) := by
    rw [sigma,Nat.cast_sum,←Nat.sum_div_divisors n (fun i => (i:ℝ)),mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity),div_eq_mul_inv]
  rw [ratio,prod_div_distrib,hpre,←Nat.cast_prod,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [←mul_assoc,he]
  exact_mod_cast sigma_radical_bound hn

theorem recip_smooth (hs : ∀ d ∈ s, 0 < d ∧ d.primeFactors ⊆ t)
    (ht : ∀ p ∈ t, 1 < p) : (∑ d ∈ s, (d:ℝ)⁻¹) ≤ ratio t := by
  let N := ∏ d ∈ s, d
  have hN : 0 < N := prod_pos fun d h => (hs d h).1
  have hsub : N.primeFactors ⊆ t := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨d,hd,h⟩ := (hpr.prime.dvd_finsetProd_iff (S:=s) id).mp
      (Nat.dvd_of_mem_primeFactors hp)
    exact (hs d hd).2 (Nat.mem_primeFactors.mpr ⟨hpr,h,(hs d hd).1.ne'⟩)
  apply le_trans _ ((recip_divisors hN).trans (ratio_mono hsub ht))
  exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ hd,hN.ne'⟩) (fun _ _ _ => by positivity)
def first : Finset ℕ := {1,2,3,4,5,6,8,9,10,12,15,16,18,20,24,25,27,30}
def small : Finset ℕ := {2,3,5}

theorem five_sum (hs : ∀ x ∈ s, 30 < x ∧ Smooth 5 x) :
    (∑ x ∈ s, (x:ℝ)⁻¹) ≤ 1/2 := by
  have ht : ∀ p ∈ small, 1 < p := by unfold small;decide
  have hr : ratio small=15/4 := by norm_num [ratio,small,Finset.prod_insert]
  have hf : ∀ x ∈ first, 0 < x ∧ x.primeFactors ⊆ small := by decide +kernel
  have he : ∀ x ∈ first, x ≤ 30 := by decide
  have hi : Disjoint first s := disjoint_left.mpr (fun x hx h => (hs x h).1.not_ge (he x hx))
  have h := recip_smooth (s:=first ∪ s) (by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact hf x h
    refine ⟨by have := (hs x h).1;omega,?_⟩
    intro p hp
    have := (hs x h).2 p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have := hpr.two_le
    have h4 : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hpr)
    simp [small]
    omega) ht
  rw [sum_union hi,hr] at h
  have hle : (13:ℝ)/4 ≤ ∑ x ∈ first, (x:ℝ)⁻¹ := by
    norm_num [first,Finset.sum_insert]
  linarith

theorem half_sum (hs : ∀ q ∈ s, 60 < q ∧ Odd q ∧ Smooth 5 (q+1)) :
    (∑ q ∈ s, (q:ℝ)⁻¹) ≤ 13/50 := by
  let f := fun q : ℕ => (q+1)/2
  have hf (q : ℕ) (h : q ∈ s) : 2*f q = q+1 := by
    have := Nat.odd_iff.mp (hs q h).2.1
    unfold f
    omega
  have hi : Set.InjOn f (s:Set ℕ) := by
    intro q hq r hr he
    have := hf q hq
    have := hf r hr
    omega
  have h := five_sum (s:=s.image f) (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    have := (hs q hq).1
    have := hf q hq
    exact ⟨by omega,(hs q hq).2.2.of_dvd (by omega) ⟨2,by rw [mul_comm];omega⟩⟩)
  rw [sum_image hi] at h
  have hle : (∑ q ∈ s, (q:ℝ)⁻¹) ≤ 13/25*(∑ q ∈ s, (f q:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have h1 := (hs q hq).1
    have h2 := hf q hq
    have h3 : 0 < f q := by omega
    have h4 : (25:ℝ)*f q ≤ 13*q := by exact_mod_cast (by omega : 25*f q ≤ 13*q)
    have hq0 : 0 < q := by omega
    field_simp
    linarith
  linarith
end MO461219.Lengths

-- MO461219.Lengths.Five
namespace MO461219.Lengths
open Finset Prefix Predecessors Size
variable {n J P A B q e : ℕ} {s : Finset ℕ}

theorem smooth_plus_one (h3 : 3 ≤ q) (ho : Odd q) (he : 0 < e)
    (hs : Smooth 5 (block q e)) : Smooth 5 (q+1) := by
  have h : 2 ∣ e+1 := by
    by_contra heven
    have hodd : Odd (e+1) := Nat.odd_iff.mpr (by omega)
    have hlen : 2 < e+1 := by omega
    obtain ⟨p,hp,hv,heq⟩ := Cyclotomic.primitive h3 ho hlen
    have hdiv := Cyclotomic.order_pred h3 (by omega) hp hv
    rw [heq] at hdiv
    have hd := hv.trans (Cyclotomic.value_dvd q (by omega : 1 < e+1) dvd_rfl)
    have := hs p (Nat.mem_primeFactors.mpr ⟨hp,hd,(block_pos q e).ne'⟩)
    have := twice hp hodd (by omega) hdiv
    omega
  apply hs.of_dvd (block_pos _ _)
  rw [← Cyclotomic.value_two]
  exact Cyclotomic.value_dvd q (by decide) h

theorem rough_count (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth P (2*n))
    (hA : ∀ p : ℕ, p.Prime → P < p → A ≤ p)
    (hs : s ⊆ (side (2*n)).primeFactors)
    (hr : ∀ q ∈ s, ¬ Smooth P (block q ((side (2*n)).factorization q))) :
    A^s.card ≤ J := by
  let y := side (2*n)
  let f := fun q => block q (y.factorization q)
  have hex (q : ℕ) : ∃ p : ℕ, q ∈ s → p.Prime ∧ p ∣ f q ∧ P < p := by
    by_cases hh : q ∈ s
    · have h := hr q hh
      unfold Smooth at h
      push Not at h
      obtain ⟨p,hp,hle⟩ := h
      exact ⟨p,fun _ => ⟨Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,hle⟩⟩
    exact ⟨1,fun h => (hh h).elim⟩
  choose g hg using hex
  have hdiv : (∏ q ∈ s, g q) ∣ J := by
    apply to_quotient hn hj
    · rw [sigma_blocks (side_pos (by omega))]
      exact (prod_dvd_prod_of_dvd g f (fun q hq => (hg q hq).2.1)).trans
        (prod_dvd_prod_of_subset _ _ _ hs)
    exact Nat.Coprime.prod_left (fun q hq =>
      off_center hm (by omega) (hg q hq).1 (hg q hq).2.2)
  refine le_trans ?_ (Nat.le_of_dvd (quotient_pos hn hj) hdiv)
  rw [← prod_const]
  exact prod_le_prod' fun q hq => hA _ (hg q hq).1 (hg q hq).2.2

theorem rough_sum (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth 5 (2*n))
    (hJ : J < 7^(B+1)) (hs : s ⊆ (side (2*n)).primeFactors)
    (hr : ∀ q ∈ s, 60 < q ∧ ¬ Smooth 5 (q+1)) :
    (∑ q ∈ s, (q:ℝ)⁻¹) ≤ B/60 := by
  have h7 : ∀ p : ℕ, p.Prime → 5 < p → 7 ≤ p := by
    intro p hp h
    have h6 : p ≠ 6 := fun he => (by decide : ¬Nat.Prime 6) (he ▸ hp)
    omega
  have hh := rough_count hn hj hm h7 hs (by
    intro q hq h
    obtain ⟨h3,ho⟩ := factor_three (Joint.side_odd (by omega)) (hs hq)
    have he := (Nat.prime_of_mem_primeFactors (hs hq)).factorization_pos_of_dvd
      (side_pos (by omega : 2 < 2*n)).ne' (Nat.dvd_of_mem_primeFactors (hs hq))
    exact (hr q hq).2 (smooth_plus_one h3 ho he h))
  have hc : s.card ≤ B := by
    by_contra! h
    exact hJ.not_ge ((Nat.pow_le_pow_right (by decide) h).trans hh)
  have hle : (∑ q ∈ s, (q:ℝ)⁻¹) ≤ ∑ _q ∈ s, (60:ℝ)⁻¹ := by
    apply sum_le_sum
    intro q hq
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hr q hq).1.le)
      |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv] at hle
  exact hle.trans (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num))
def headPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59}

theorem head_bound (hs : ∀ q ∈ s, q.Prime ∧ q ≤ 60) : ratio s ≤ 15/2 := by
  have hmem : ∀ q ∈ range 61, Nat.Prime q → q ∈ headPrimes := by decide +kernel
  have hsub : s ⊆ headPrimes := fun q h =>
    hmem q (mem_range.mpr (Nat.lt_succ_of_le (hs q h).2)) (hs q h).1
  apply le_trans (ratio_mono hsub (by decide : ∀ p ∈ headPrimes, 1 < p))
  norm_num [ratio,headPrimes,Finset.prod_insert]

theorem five_step (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth 5 (2*n))
    (hJ : J < 7^(B+1)) (hB : B ≤ 6) : (J:ℝ)*(1-13/50-B/60) < 15 := by
  classical
  let s := support (2*n)
  let a := s.filter (fun q => q ≤ 60)
  let b := s.filter (fun q => ¬q ≤ 60)
  let c := b.filter (fun q => Smooth 5 (q+1))
  let d := b.filter (fun q => ¬ Smooth 5 (q+1))
  have hb (q : ℕ) (h : q ∈ b) : 60 < q ∧ q ∈ (side (2*n)).primeFactors := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨lt_of_not_ge h2,(mem_union.mp h1).resolve_left
      (fun hv => h2 ((hm q hv).trans (by decide)))⟩
  have hhead : ratio a ≤ 15/2 := head_bound (fun _ h =>
    ⟨(Prefix.mem (by omega : 2 < 2*n) (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hhalf : (∑ q ∈ c, (q:ℝ)⁻¹) ≤ 13/50 := half_sum (by
    intro q h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(hb q h1).1,(factor_three (Joint.side_odd (by omega)) (hb q h1).2).2,h2⟩)
  have hr : (∑ q ∈ d, (q:ℝ)⁻¹) ≤ B/60 := rough_sum hn hj hm hJ
    (fun q h => (hb q (mem_filter.mp h).1).2)
    (fun q h => ⟨(hb q (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hadd : (∑ q ∈ c, (q:ℝ)⁻¹)+(∑ q ∈ d, (q:ℝ)⁻¹) =
      ∑ q ∈ b, (q:ℝ)⁻¹ := sum_filter_add_sum_filter_not _ _ _
  have hpos (q : ℕ) (h : q ∈ b) : 1 < q := by have := (hb q h).1;omega
  have htail : ratio b * (1-13/50-B/60) ≤ 1 := by
    apply le_trans _ (loss hpos)
    apply mul_le_mul_of_nonneg_left _ (ratio_pos hpos).le
    linarith
  have heq : ratio s=ratio a*ratio b := (prod_filter_mul_prod_filter_not _ _ _).symm
  have hbound : (J:ℝ) < 2*ratio s := ratio_bound hn hj
  rw [heq] at hbound
  have hp : 0 < (1:ℝ)-13/50-B/60 := by linarith [show (B:ℝ) ≤ 6 by exact_mod_cast hB]
  have hu : (J:ℝ) < 15*ratio b := by
    linarith only [hbound,mul_le_mul_of_nonneg_right hhead (ratio_pos hpos).le]
  linarith only [mul_lt_mul_of_pos_right hu hp,htail]

theorem five (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth 5 (2*n)) :
    J ≤ 20 := by
  have h0 := quadratic hn hj (by decide : 20 ≤ 20) (fun q h =>
    (hm q h).trans (by decide : 5 ≤ 2^20))
  have h6 := five_step hn hj hm (by omega : J < 7^(6+1)) (by decide)
  have h1 : (J:ℝ) < 24 := by norm_num at h6;linarith
  have h1' : J < 24 := by exact_mod_cast h1
  have h := five_step hn hj hm (by omega : J < 7^(1+1)) (by decide)
  have h2 : (J:ℝ) < 21 := by norm_num at h;linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast h2 : J < 21)
end MO461219.Lengths

-- MO461219.Six.Ratio
namespace MO461219.Six
open Finset
variable {x q e : ℕ}

theorem block_one (q : ℕ) : block q 1 = q+1 := by simp [block,sum_range_succ,add_comm]

theorem express (hx : 0 < x) (h2 : 2 ∣ x) :
    ∃ i j : ℕ, x=2^(i+1)*3^j*outside x := by
  have hp := Nat.prime_two.factorization_pos_of_dvd hx.ne' h2
  refine ⟨x.factorization 2-1,x.factorization 3,?_⟩
  rw [Nat.sub_add_cancel hp]
  exact (unpack hx).symm

theorem small_reg (hq : q.Prime) (h5 : 5 ≤ q) (hl : q < 13) : regular (q+1) := by
  have hh : ∀ p : Fin 13, p.val.Prime → 5 ≤ p.val → p.val=5 ∨ p.val=7 ∨ p.val=11 :=
    by decide +kernel
  rcases hh ⟨q,hl⟩ hq h5 with h|h|h
  · change q=5 at h
    exact ⟨0,1,by rw [h];decide⟩
  · change q=7 at h
    exact ⟨2,0,by rw [h];decide⟩
  change q=11 at h
  exact ⟨1,1,by rw [h];decide⟩
noncomputable def allowance (q : ℕ) := by
  classical
  exact if regular (q+1) then q+1 else q

theorem allowance_reg (hr : regular (q+1)) : allowance q = q+1 := by simp [allowance,hr]

theorem allowance_sharp (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q) :
    10*(∏ q ∈ s, allowance q) < 19*(∏ q ∈ s, q) := by
  classical
  let t := s.filter (fun q => regular (q+1))
  have hsub : t ⊆ s := filter_subset _ _
  have hr := regular_ratio t (by
    intro q hq
    obtain ⟨hm,he⟩ := mem_filter.mp hq
    exact ⟨(hs _ hm).1,(hs _ hm).2,he⟩)
  have he : (∏ q ∈ t, allowance q) = ∏ q ∈ t, (q+1) :=
    prod_congr rfl (fun _ hq => allowance_reg (mem_filter.mp hq).2)
  have hf : (∏ q ∈ s \ t, allowance q) = ∏ q ∈ s \ t, q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨hm,he⟩ := mem_sdiff.mp hq
    have hn : ¬ regular (q+1) := fun h => he (mem_filter.mpr ⟨hm,h⟩)
    simp [allowance,hn]
  rw [← prod_sdiff hsub,← prod_sdiff hsub,hf,he,mul_left_comm 10,mul_left_comm 19]
  exact Nat.mul_lt_mul_of_pos_left hr (prod_pos fun _ hq =>
    (hs _ (mem_sdiff.mp hq).1).1.pos)

theorem allowance_ratio (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q) :
    (∏ q ∈ s, allowance q) < 2*(∏ q ∈ s, q) := by
  have := allowance_sharp s hs
  omega
def extra (x : ℕ) := if outside x=1 then 0 else 1

theorem cost (hq : q.Prime) (h5 : 5 ≤ q) (he : 0 < e) :
    12^extra (block q e) * (q * block q e) ≤
    13^extra (block q e) * (allowance q * q^e) := by
  have ho := hq.odd_of_ne_two (by omega)
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).not.mpr (by omega)
  unfold extra
  split
  · rename_i h
    have he1 : e=1 := by
      by_contra h'
      have := repeat_bound h5 ho h3 (show 2 ≤ e by omega)
      omega
    rw [he1,block_one] at h ⊢
    obtain ⟨i,j,hij⟩ := express (by omega : 0 < q+1) (by have := Nat.odd_iff.mp ho;omega)
    rw [h,mul_one] at hij
    rw [allowance_reg ⟨i,j,hij⟩,pow_one,mul_comm q]
    simp
  rw [pow_one,pow_one]
  by_cases h13 : 13 ≤ q
  · have h := block_geometric_bound (by decide : 2 ≤ 13) h13 e
    have ha : q ≤ allowance q := by unfold allowance;split <;> omega
    nlinarith only [Nat.mul_le_mul_right q h.le,Nat.mul_le_mul_right (q^e) ha]
  rw [allowance_reg (small_reg hq h5 (by omega))]
  have hb := block_bound hq.one_lt e
  have hh : 12*q*q ≤ 13*(q+1)*(q-1) := by
    nlinarith only [Nat.pow_le_pow_left h5 2,
      congrArg (fun x => (q+1)*x) (Nat.sub_add_cancel hq.one_lt.le)]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q-1)
  nlinarith only [Nat.mul_le_mul_left (12*q) hb.le,Nat.mul_le_mul_right (q^e) hh]

theorem cost_sum (hx : 0 < x) (hs : ∀ q ∈ x.primeFactors, 5 ≤ q) :
    let t := ∑ q ∈ x.primeFactors, extra (block q (x.factorization q))
    12^t*sigma x < 2*13^t*x := by
  intro t
  have h := prod_le_prod (s:=x.primeFactors) (fun _ _ => Nat.zero_le _) (fun q hq =>
    cost (Nat.prime_of_mem_primeFactors hq) (hs _ hq)
      ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hx.ne'
        (Nat.dvd_of_mem_primeFactors hq)))
  have hp : (∏ q ∈ x.primeFactors, q^x.factorization q) = x :=
    Nat.prod_factorization_pow_eq_self hx.ne'
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,← sigma_blocks hx,hp] at h
  have hh := allowance_ratio _ (fun q hq => ⟨Nat.prime_of_mem_primeFactors hq,hs q hq⟩)
  apply Nat.lt_of_mul_lt_mul_right (a:=∏ q ∈ x.primeFactors, q)
  change 12^t*((∏ q ∈ x.primeFactors, q)*sigma x) ≤
    13^t*((∏ q ∈ x.primeFactors, allowance q)*x) at h
  nlinarith only [h,Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hh hx)
    (by positivity : 0 < 13^t)]

theorem penalty (hx : 0 < x) :
    5^(∑ q ∈ x.primeFactors, extra (block q (x.factorization q))) ≤ outside (sigma x) := by
  have h (s : Finset ℕ) :
      5^(∑ q ∈ s, extra (block q (x.factorization q))) ≤
      outside (∏ q ∈ s, block q (x.factorization q)) := by
    induction s using Finset.induction_on with
    | empty => simp;decide +kernel
    | @insert q s hq ih =>
      rw [sum_insert hq,pow_add,prod_insert hq,outside_mul]
      apply Nat.mul_le_mul _ ih
      unfold extra
      split
      · rw [pow_zero];exact outside_pos (block_pos _ _)
      exact outside_ge (block_pos _ _) (by assumption)
  rw [sigma_blocks hx]
  exact h _
end MO461219.Six

-- MO461219.Six.Center
namespace MO461219.Six
open Finset Prefix
variable {a b q n m J x : ℕ}

structure Center (m a b J : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  form : m = 2^a*3^b
  sum : 6*sigma (side m)=J*m^2

theorem make (hn : 1 < n) (ha : 0 < a) (hb : 0 < b) (he : 2*n=2^a*3^b)
    (hj : QuotientAt (2*n) J) : Center (2*n) a b J := by
  refine ⟨ha,hb,he,?_⟩
  have hφ : 3*(2*n).totient=2*n := by
    have h := Nat.totient_mul_prod_primeFactors (2*n)
    have hs : (2*n).primeFactors={2,3} := by
      rw [he,Nat.primeFactors_mul (by positivity) (by positivity),
        Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,Nat.primeFactors_prime_pow hb.ne'
          Nat.prime_three]
      simp
    rw [hs,prod_pair (by decide : 2≠3),prod_pair (by decide : 2≠3)] at h
    omega
  rw [side_eq,sigma_mul (neighbors_coprime hn)]
  unfold QuotientAt at hj
  nlinarith only [hj,congrArg (fun u => (2*n)*u*J) hφ]

theorem outside_mono (h : x ∣ m) : outside x ∣ outside m := by
  obtain ⟨t,rfl⟩ := h
  rw [outside_mul];exact dvd_mul_right _ _
namespace Center
variable (f : Center m a b J)
include f

theorem two : 2 ∣ m := by rw [f.form];exact dvd_mul_of_dvd_left (dvd_pow_self 2 f.ap.ne') _

theorem three : 3 ∣ m := by rw [f.form];exact dvd_mul_of_dvd_right (dvd_pow_self 3 f.bp.ne') _

theorem gt : 2 < m := by
  have hp : 0 < m := by rw [f.form];positivity
  have := f.three
  omega

theorem pos : 0 < J := by
  have hz := sigma_pos (side_pos f.gt)
  exact Nat.pos_of_mul_pos_right (show 0 < J*m^2 by rw [← f.sum];omega)

theorem factors (hq : q ∈ (side m).primeFactors) :
    q.Prime ∧ 5 ≤ q ∧ Odd q ∧ ¬3 ∣ q ∧ 0 < (side m).factorization q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have he := hp.factorization_pos_of_dvd (side_pos f.gt).ne' (Nat.dvd_of_mem_primeFactors hq)
  have h2 : q ≠ 2 := fun h => center_test hq (h ▸ f.two)
  have h3 : q ≠ 3 := fun h => center_test hq (h ▸ f.three)
  have ho := hp.odd_of_ne_two h2
  have h5 : 5 ≤ q := by have := Nat.odd_iff.mp ho;have := hp.one_lt;omega
  exact ⟨hp,h5,ho,(Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr h3.symm,he⟩

theorem coprime_part : outside (sigma (side m)) ∣ J := by
  apply clean_dvd (i:=a*2) (j:=b*2) (sigma_pos (side_pos f.gt))
  rw [pow_mul,pow_mul,←mul_pow,←f.form,←f.sum]
  exact dvd_mul_left _ _

theorem bound : J ≤ 12 := by
  let y := side m
  let t := ∑ q ∈ y.primeFactors, extra (block q (y.factorization q))
  have hy : 0 < y := side_pos f.gt
  have h₁ : 5^t ≤ J := (penalty hy).trans (Nat.le_of_dvd f.pos f.coprime_part)
  have h₂ : 12^t*sigma y < 2*13^t*y :=
    cost_sum hy (fun _ h => (f.factors h).2.1)
  have he : 6*sigma y = J*(y+1) := by rw [show y+1=m^2 from exact_side f.gt];exact f.sum
  have h₃ : 12^t*J < 12*13^t := by
    apply Nat.lt_of_mul_lt_mul_right (a:=y+1)
    nlinarith only [congrArg (12^t * ·) he,h₂, Nat.zero_le (13^t)]
  have ht : t ≤ 1 := by
    by_contra! h
    have hf : 12*13^t ≤ 12^t*5^t := by
      have h' : ∀ i ≥ 2, 12*13^i ≤ 12^i*5^i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => decide
        | succ i _ ih =>
          rw [pow_succ,pow_succ,pow_succ]
          nlinarith only [ih, Nat.zero_le (12^i*5^i)]
      exact h' t h
    exact h₃.not_ge (hf.trans (Nat.mul_le_mul_left _ h₁))
  rcases (by omega : t=0 ∨ t=1) with h|h <;> rw [h] at h₃ <;> omega

theorem simple (hq : q ∈ (side m).primeFactors) : (side m).factorization q=1 := by
  obtain ⟨_,h5,ho,h3,hpos⟩ := f.factors hq
  by_contra h
  have hb := repeat_bound h5 ho h3 (show 2 ≤ (side m).factorization q by omega)
  have hd : block q ((side m).factorization q) ∣ sigma (side m) := by
    rw [sigma_blocks (side_pos f.gt)]
    exact dvd_prod_of_mem _ hq
  have := Nat.le_of_dvd f.pos ((outside_mono hd).trans f.coprime_part)
  have := f.bound
  omega
end Center
end MO461219.Six

-- MO461219.Lengths.Leader
namespace MO461219.Lengths
open Finset Prefix Predecessors Size
variable {n J P q ℓ e a r : ℕ}

theorem subblock (hn : 1 < n) (hq : q ∈ (side (2*n)).primeFactors)
    (hl : ℓ.Prime) (hd : ℓ ∣ (side (2*n)).factorization q+1) :
    block q (ℓ-1) ∣ sigma (side (2*n)) := by
  rw [sigma_blocks (side_pos (by omega))]
  exact (prime_block (Nat.prime_of_mem_primeFactors hq).one_lt hl hd).trans (dvd_prod_of_mem _ hq)

theorem trial (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth P (2*n)) :
    J ≤ 614416 ∨ J < P := by
  by_cases hh : 2^20 ≤ P
  · exact .inr (quotient_lt hn hj hm hh)
  exact .inl (quadratic hn hj (by decide : 20 ≤ 20) (fun p h => (hm p h).trans (by omega)))

theorem wide (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth (2*ℓ) (2*n))
    (hl : ℓ.Prime) (h7 : 7 ≤ ℓ) (hq : 2*ℓ < q)
    (hs : block q (ℓ-1) ∣ sigma (side (2*n))) : False := by
  have ho := hl.odd_of_ne_two (by omega)
  have h1 := prime_bound hn hj hl ho (by omega) (unreachable hm ho hl.one_lt le_rfl) hs
  have hle : ℓ*J ≤ q^6 := by
    rcases trial hn hj hm with h|h
    · rw [show 6=1+5 by decide,pow_add,pow_one]
      exact Nat.mul_le_mul (by omega) (le_trans (by omega : J ≤ 15^5)
        (Nat.pow_le_pow_left (by omega : 15 ≤ q) _))
    exact (Nat.mul_le_mul (by omega : ℓ ≤ q) (by omega : J ≤ q)).trans
      (by rw [←sq];exact Nat.pow_le_pow_right (by omega) (by decide))
  exact h1.not_ge (hle.trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem five_length (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth 5 (2*n))
    (hq : q ∈ (side (2*n)).primeFactors) :
    ¬ 5 ∣ (side (2*n)).factorization q+1 := by
  intro hd
  have h3 := (factor_three (Joint.side_odd (by omega)) hq).1
  have hp : Nat.Prime 5 := by decide
  have ho : Odd 5 := by decide
  have hdiv := prime_transfer hn hj hp ho (by omega : 1 < q)
    (unreachable hm ho hp.one_lt (by decide)) (subblock hn hq hp hd)
  have hh := Nat.le_of_dvd (mul_pos hp.pos (quotient_pos hn hj)) hdiv
  have hl : 121 ≤ block q (5-1) := by
    have h : block 3 (5-1) = 121 := by decide +kernel
    rcases h3.eq_or_lt with hq'|hq'
    · rw [←hq',h]
    rw [← h]
    exact (block_mono (by decide) hq').le
  have := five hn hj hm
  omega

theorem three_length (hn : 1 < n) (hj : QuotientAt (2*n) J) (hm : Smooth 3 (2*n))
    (h3 : 3 ∣ 2*n) (hq : q ∈ (side (2*n)).primeFactors) :
    (side (2*n)).factorization q=1 := by
  have hn0 : 2*n ≠ 0 := by omega
  have h2 : 2 ∣ 2*n := dvd_mul_right _ _
  have ha := Nat.prime_two.factorization_pos_of_dvd hn0 h2
  have hb := Nat.prime_three.factorization_pos_of_dvd hn0 h3
  have he : (2*n).primeFactors={2,3} := by
    ext p
    simp only [mem_insert,mem_singleton]
    constructor
    · intro h
      have := hm p h
      have := (Nat.prime_of_mem_primeFactors h).two_le
      omega
    rintro (rfl|rfl)
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn0⟩
  have hx : (∏ p ∈ (2*n).primeFactors, p^(2*n).factorization p) = 2*n :=
    Nat.prod_factorization_pow_eq_self hn0
  rw [he,prod_pair (by decide : 2≠3)] at hx
  exact (Six.make hn ha hb hx.symm hj).simple hq

theorem no_order_one (hn : 1 < n) (hc : Covered n) (hp : P.Prime) (hd : P ∣ 2*n)
    (hm : Smooth P (2*n)) (hq : q ∈ (side (2*n)).primeFactors)
    (hmod : q ≡ 1 [MOD P]) (hl : P ∣ (side (2*n)).factorization q+1) :
    (2*n-1).Prime := by
  by_contra hcomp
  obtain ⟨p,hh,hne⟩ := odd_center_factor hn hc hcomp
  have := hm p hh
  have := (Nat.prime_of_mem_primeFactors hh).two_le
  have hP : 3 ≤ P := by omega
  obtain ⟨J,hj⟩ := has_quotient hc
  by_cases h : P=3
  · subst P
    rw [three_length hn hj hm hd hq] at hl
    omega
  by_cases h5 : P=5
  · subst P
    exact five_length hn hj hm hq hl
  have hq' := Nat.prime_of_mem_primeFactors hq
  have ho := hp.odd_of_ne_two (by omega)
  have h7 : 7 ≤ P := by have := Nat.odd_iff.mp ho;omega
  have hlarge := twice hq' ho hp.one_lt ((Nat.modEq_iff_dvd' hq'.one_lt.le).mp hmod.symm)
  exact wide hn hj (fun r hr => (hm r hr).trans (by omega)) hp h7 hlarge (subblock hn hq hp hl)
end MO461219.Lengths

-- MO461219.Lengths.Branch
namespace MO461219.Lengths
open Finset Prefix Predecessors
variable {n a P q e r x y : ℕ}

theorem center_smooth (hp : P.Prime) (h : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ P) :
    Smooth P (2*(a*P)) := by
  intro p hmem
  have hpr := Nat.prime_of_mem_primeFactors hmem
  rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hmem) with h2|ha
  · exact (Nat.le_of_dvd (by decide : 0 < 2) h2).trans hp.two_le
  rcases hpr.dvd_mul.mp ha with h'|h'
  · exact h p hpr h'
  exact Nat.le_of_dvd hp.pos h'

theorem exact_power (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y)
    (hq : q.Prime) (he : 0 < e) (hr : 0 < r) (hne : ¬q ∣ r) (h : r*q^e=x) :
    q ∈ (x*y).primeFactors ∧ (x*y).factorization q=e := by
  have hd : q ∣ x := h ▸ dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
  have hny := hq.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_of_dvd_left hd _,(mul_pos hx hy).ne'⟩,?_⟩
  rw [Nat.factorization_mul hx.ne' hy.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hny,
    ←h,Nat.factorization_mul hr.ne' (pow_pos hq.pos _).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hne,Nat.factorization_pow_self hq,zero_add,add_zero]

theorem side_power (hn : 1 < n) (hq : q.Prime) (he : 0 < e) (hr : 0 < r) (hne : ¬q ∣ r)
    (h : r*q^e+1=2*n ∨ r*q^e=2*n+1) :
    q ∈ (side (2*n)).primeFactors ∧ (side (2*n)).factorization q=e := by
  rw [side_eq]
  rcases h with h|h
  · exact exact_power (by omega) (by omega) (neighbors_coprime hn) hq he hr hne (by omega)
  rw [mul_comm]
  exact exact_power (by omega) (by omega) (neighbors_coprime hn).symm hq he hr hne h

theorem order_one_branch (ha : 0 < a) (hp : P.Prime)
    (hs : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ P)
    (hq : q.Prime) (he : 0 < e) (hr : 0 < r) (hne : ¬q ∣ r)
    (hmod : q ≡ 1 [MOD P]) (hl : P ∣ e+1)
    (h : r*q^e+1=2*(a*P) ∨ r*q^e=2*(a*P)+1) (hc : Covered (a*P)) :
    (2*(a*P)-1).Prime := by
  have hn := hp.one_lt.trans_le (Nat.le_mul_of_pos_left P ha)
  obtain ⟨hmem,hval⟩ := side_power hn hq he hr hne h
  exact no_order_one hn hc hp (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    (center_smooth hp hs) hmem hmod (by rwa [hval])
end MO461219.Lengths
namespace MO461219
open Finset

/-- The hypotheses of mo-461219.R3.H2.R1.H1, in the public order. -/
theorem r3_h2_r1_h1 :
    ∀ a P q e r : ℕ,
    0 < a → P.Prime → (∀ p : ℕ, p.Prime → p ∣ a → p ≤ P) →
    P ≤ a → q.Prime → 2 ≤ e → 0 < r → ¬ q ∣ r →
    P ∣ ∑ i ∈ range (e+1), q^i →
    q ≡ 1 [MOD P] → P ∣ e+1 → q ≠ P →
    ((r*q^e+1 = 2*(a*P) ∧ P ∣ r+q) ∨
     (r*q^e = 2*(a*P)+1 ∧ r ≡ q [MOD P])) →
    (a*P*Nat.totient (2*(a*P)) ∣
      (∑ d ∈ (2*(a*P)-1).divisors, d)*(∑ d ∈ (2*(a*P)+1).divisors, d)) →
    (2*(a*P)-1).Prime := by
  intro a P q e r ha hp hs _ hq he hr hne _ hmod hl _ h hc
  exact Lengths.order_one_branch ha hp hs hq (by omega) hr hne hmod hl
    (h.imp And.left And.left) hc
end MO461219

theorem OMA.solution : OMA.R_mo_461219_R3_H2_R1.H1 := by
  exact MO461219.r3_h2_r1_h1
