import FormalConjectures.OEIS.«195441»
import Mathlib

/-!
# Bernoulli 系数分母的分类

分母公式和小范围计算改编自 @julianibarz 的 R3 和 R3.H1（Apache-2.0）。
由 Lucas 定理与 von Staudt–Clausen 定理，满足题设的 n 必须通过所有素数的数位和检验。
H1 和 H2 用素数对覆盖有限范围。其余范围中，H3 利用数位和限制素数个数，
H4 以阶乘对数的加权和给出同一区间上严格更大的下界。
-/

namespace OMA.BernoulliDenominator

private theorem digit_sum_split (p n : ℕ) (hp : 1 < p) :
    (p.digits n).sum = n % p + (p.digits (n / p)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_eq_cons_digits_div hp hn.ne', List.sum_cons]

/-- Reduce the digits of n in base p to obtain any prescribed sum at most their total.
Lucas's theorem ensures that the resulting index gives a binomial coefficient prime to p. -/
private theorem choose_digit_mass {p : ℕ} (hp : p.Prime) (n s : ℕ)
    (hs : s ≤ (p.digits n).sum) :
    ∃ m ≤ n, (p.digits m).sum = s ∧ ¬ p ∣ n.choose m := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hs
      exact ⟨0, by simp [hs, hp.not_dvd_one]⟩
    let a := min s (n % p)
    have ha : a ≤ n % p := min_le_right ..
    have ha' : a ≤ s := min_le_left ..
    have hap : a < p := ha.trans_lt (Nat.mod_lt _ hp.pos)
    rw [digit_sum_split p n hp.one_lt] at hs
    obtain ⟨b, hb, hbs, hbc⟩ :=
      ih (n / p) (Nat.div_lt_self hn hp.one_lt) (s - a) (by dsimp [a]; omega)
    let m := a + p * b
    have hm : m % p = a := by simp [m, Nat.mod_eq_of_lt hap]
    have hdiv : m / p = b := by simp [m, Nat.add_mul_div_left, hp.pos, Nat.div_eq_of_lt hap]
    let : Fact p.Prime := ⟨hp⟩
    refine ⟨m, (Nat.add_le_add ha (Nat.mul_le_mul_left p hb)).trans_eq (Nat.mod_add_div n p),
      ?_, ?_⟩
    · rw [digit_sum_split p m hp.one_lt, hm, hdiv, hbs]
      omega
    · have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := m)
      rw [hm, hdiv] at hl
      intro hd
      have hmul := (hl.dvd_iff (dvd_refl p)).mp hd
      exact (hp.dvd_mul.mp hmul).elim
        ((hp.coprime_iff_not_dvd).mp (hp.coprime_choose_of_lt (Nat.mod_lt _ hp.pos) ha)) hbc

/-- Lucas's congruence forces a strict drop in digit sum at a smaller index. -/
private theorem digit_sum_lt_of_not_dvd_choose {p : ℕ} (hp : p.Prime) {n m : ℕ}
    (hmn : m < n) (hc : ¬ p ∣ n.choose m) : (p.digits m).sum < (p.digits n).sum := by
  let : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := m)
    have hmul := fun hd => hc ((hl.dvd_iff (dvd_refl p)).mpr hd)
    have hmod : m % p ≤ n % p := by
      by_contra! h
      apply hmul
      rw [Nat.choose_eq_zero_of_lt h, zero_mul]
      exact dvd_zero p
    have hdiv : ¬ p ∣ (n / p).choose (m / p) := by
      intro h
      exact hmul (dvd_mul_of_dvd_right h _)
    have hle : m / p ≤ n / p := Nat.div_le_div_right hmn.le
    rw [digit_sum_split p m hp.one_lt, digit_sum_split p n hp.one_lt]
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hltSum := ih (n / p) (Nat.div_lt_self (by omega) hp.one_lt) hlt hdiv
      omega
    · have hmod' : m % p < n % p := by
        have hm := Nat.mod_add_div m p
        have hn := Nat.mod_add_div n p
        rw [heq] at hm
        omega
      rw [heq]
      omega

private theorem dvd_pred_iff_dvd_digit_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) ∣ m ↔ (p - 1) ∣ (p.digits m).sum := by
  by_cases htwo : p = 2
  · simp [htwo]
  · have := hp.two_le
    apply Nat.dvd_iff_dvd_digits_sum
    conv_lhs => lhs; rw [show p = 1 + (p - 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree

private theorem bernoulli_even_den_dvd_prod (k : ℕ) :
    (bernoulli (2 * k)).den ∣
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), p := by
  let S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ S, (1 : ℚ) / p at hz
  have hB : bernoulli (2 * k) = z - ∑ p ∈ S, (1 : ℚ) / p := by linarith
  rw [hB, Rat.intCast_sub_den]
  refine (Finset.Rat.den_sum_dvd_prod_den S _).trans ?_
  apply dvd_of_eq
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  simp [hprime.ne_zero]

private theorem bernoulli_one_den : (bernoulli 1).den = 2 := by
  norm_num [bernoulli_one]

private theorem bernoulli_den_properties (m : ℕ) :
    Squarefree (bernoulli m).den ∧
      ∀ p : ℕ, p.Prime → p ∣ (bernoulli m).den → 0 < m ∧ (p - 1) ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [bernoulli_zero, show (1 : ℚ).den = 1 by simp]
    exact ⟨by simp, fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  by_cases he : 2 ∣ m
  · obtain ⟨k, rfl⟩ := he
    let S := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
    have hS : ∀ q ∈ S, q.Prime := fun _ hq => (Finset.mem_filter.mp hq).2.1
    refine ⟨(squarefree_prod_primes hS).squarefree_of_dvd (bernoulli_even_den_dvd_prod k),
      fun p hp hd => ⟨hm, ?_⟩⟩
    have hpS : p ∈ S := by
      rw [← Nat.primeFactors_prod hS]
      exact hp.mem_primeFactors (hd.trans (bernoulli_even_den_dvd_prod k))
        (Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).ne_zero)
    exact (Finset.mem_filter.mp hpS).2.2
  · by_cases h1 : m = 1
    · subst m
      rw [bernoulli_one_den]
      refine ⟨Nat.prime_two.squarefree, fun p hp hd => ?_⟩
      have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      subst p
      simp
    · have ho : Odd m := ⟨m / 2, by omega⟩
      rw [bernoulli_eq_zero_of_odd ho (by omega), Rat.den_zero]
      exact ⟨by simp, fun p hp hd => (hp.not_dvd_one hd).elim⟩

/-- Isolate the reciprocal of p in the von Staudt–Clausen sum. -/
private theorem prime_dvd_bernoulli_den {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hd : p - 1 ∣ 2 * k) : p ∣ (bernoulli (2 * k)).den := by
  classical
  let S := (Finset.range (2 * k + 2)).filter (fun q : ℕ => q.Prime ∧ q - 1 ∣ 2 * k)
  have mem : p ∈ S := by
    have hle := Nat.le_of_dvd (show 0 < 2 * k by omega) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hd⟩
  let rest := ∑ q ∈ S.erase p, (1 : ℚ) / q
  have hc : rest.den.Coprime p := by
    apply Nat.Coprime.of_dvd_left (Finset.Rat.den_sum_dvd_prod_den _ _)
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
    have hprime : q.Prime := (Finset.mem_filter.mp hq').2.1
    rw [show ((1 : ℚ) / q).den = q by simp [hprime.ne_zero]]
    exact (Nat.coprime_primes hprime hp).mpr hne
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ) = bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q at hz
  rw [← Finset.sum_erase_add _ _ mem] at hz
  have hrat : (1 : ℚ) / p = z - (bernoulli (2 * k) + rest) := by dsimp [rest]; linarith
  have hdvd := Rat.add_den_dvd (bernoulli (2 * k)) rest
  have hden := congrArg Rat.den hrat
  simp [hp.ne_zero] at hden
  rw [← hden] at hdvd
  exact (hp.dvd_mul.mp hdvd).resolve_right (hp.coprime_iff_not_dvd.mp hc.symm)

private theorem scaled_den_dvd (c : ℕ) (q : ℚ) : ((c : ℚ) * q).den ∣ q.den := by
  simpa using Rat.mul_den_dvd (c : ℚ) q

private theorem prime_dvd_scaled_den {c p : ℕ} (q : ℚ) (hp : p.Prime)
    (hc : ¬ p ∣ c) (hd : p ∣ q.den) : p ∣ ((c : ℚ) * q).den := by
  have hc0 : c ≠ 0 := fun he => hc (he ▸ dvd_zero _)
  have hh := Rat.mul_den_dvd ((c : ℚ) * q) (1 / (c : ℚ))
  have hx : (c : ℚ) * q * (1 / (c : ℚ)) = q := by field_simp
  rw [hx, show ((1 : ℚ) / (c : ℚ)).den = c by simp [hc0]] at hh
  exact (hp.dvd_mul.mp (hd.trans hh)).resolve_right hc

private theorem not_dvd_scale_of_dvd_den {c p : ℕ} {q : ℚ} (hp : p.Prime)
    (hsf : Squarefree q.den) (h : p ∣ ((c : ℚ) * q).den) : ¬ p ∣ c := by
  intro hc
  have hq : p ∣ q.den := h.trans (scaled_den_dvd c q)
  have hg : p ∣ Nat.gcd (c * q.num.natAbs) q.den :=
    Nat.dvd_gcd (dvd_mul_of_dvd_left hc _) hq
  simp only [Rat.mul_den, Rat.den_natCast, Rat.num_natCast, one_mul, Int.natAbs_mul,
    Int.natAbs_natCast] at h
  have hsq := mul_dvd_mul h hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right (c * q.num.natAbs) q.den)] at hsq
  exact Nat.squarefree_iff_prime_squarefree.mp hsf p hp hsq

private theorem digit_sum_pos {p m : ℕ} (hm : 0 < m) : 0 < (p.digits m).sum := by
  by_contra! h
  have hall := List.sum_eq_zero_iff.mp (show (p.digits m).sum = 0 by omega)
  exact Nat.getLast_digit_ne_zero p hm.ne' (hall _ (List.getLast_mem _))

private theorem prime_dvd_bernoulli_of_digit_sum {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hs : (p.digits m).sum = p - 1) : p ∣ (bernoulli m).den := by
  have hdiv : (p - 1) ∣ m := (dvd_pred_iff_dvd_digit_sum hp m).mpr (by rw [hs])
  by_cases he : 2 ∣ m
  · obtain ⟨k, rfl⟩ := he
    exact prime_dvd_bernoulli_den hp (by omega) hdiv
  by_cases htwo : p = 2
  · subst p
    rw [digit_sum_split 2 m (by norm_num)] at hs
    have hq : m / 2 = 0 := by
      by_contra! hq
      have hpos := digit_sum_pos (p := 2) (m := m / 2) (by omega)
      omega
    have hm1 : m = 1 := by omega
    rw [hm1, bernoulli_one_den]
  · have hodd := hp.eq_two_or_odd.resolve_left htwo
    exact (he (dvd_trans (show 2 ∣ p - 1 by omega) hdiv)).elim

private theorem digits_large_of_dvd_coeff {n k p : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hp : p.Prime) (hd : p ∣ ((n.choose k : ℚ) * bernoulli (n - k)).den) :
    p ≤ (p.digits n).sum := by
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hsf, hB⟩ := bernoulli_den_properties (n - k)
  obtain ⟨hm, hdiv⟩ := hB p hp (hd.trans (scaled_den_dvd _ _))
  have hchoose : ¬ p ∣ n.choose (n - k) := by
    rw [Nat.choose_symm hkn]
    exact not_dvd_scale_of_dvd_den hp hsf hd
  have hlt := digit_sum_lt_of_not_dvd_choose hp (show n - k < n by omega) hchoose
  have hle := Nat.le_of_dvd (digit_sum_pos (p := p) hm)
    ((dvd_pred_iff_dvd_digit_sum hp (n - k)).mp hdiv)
  have := hp.two_le
  omega

private theorem denominator_formula (n : ℕ) (hn : 1 ≤ n) :
    OeisA195441.a (n - 1) = ∏ p ∈ (Nat.primesLE n).filter (fun p => p ≤ (p.digits n).sum), p := by
  let S := (Nat.primesLE n).filter (fun p => p ≤ (p.digits n).sum)
  let coeff := fun k : ℕ => ((n.choose k : ℚ) * bernoulli (n - k)).den
  rw [OeisA195441.a, show n - 1 + 1 = n by omega]
  change (Finset.Icc 1 n).lcm coeff = ∏ p ∈ S, p
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    have hsf : Squarefree (coeff k) :=
      (bernoulli_den_properties (n - k)).1.squarefree_of_dvd (scaled_den_dvd _ _)
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hs := digits_large_of_dvd_coeff hk hp' (Nat.dvd_of_mem_primeFactors hp)
    have hsum : (p.digits n).sum ≤ n := by
      simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (p.digits n) hp'.one_lt.le
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hs.trans hsum, hp'⟩, hs⟩
  · have hS : ∀ p ∈ S, p.Prime := fun _ hp =>
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hprod := Nat.primeFactors_prod hS
    have hL : (Finset.Icc 1 n).lcm coeff ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun k _ => Rat.den_nz _
    have hsub : S ⊆ ((Finset.Icc 1 n).lcm coeff).primeFactors := by
      intro p hp
      have hp' := hS p hp
      have hs := (Finset.mem_filter.mp hp).2
      have hp2 := hp'.two_le
      obtain ⟨m, hmn, hsum, hchoose⟩ := choose_digit_mass hp' n (p - 1) (by omega)
      have hlt : m < n := by
        by_contra! h
        have heq : m = n := by omega
        rw [heq] at hsum
        omega
      have hm : 0 < m := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hsum
        omega
      have hd := prime_dvd_bernoulli_of_digit_sum hp' hm hsum
      have hcoeff : p ∣ coeff (n - m) := by
        dsimp [coeff]
        rw [Nat.choose_symm hmn, show n - (n - m) = m by omega]
        exact prime_dvd_scaled_den _ hp' hchoose hd
      have hmem : n - m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hp'.mem_primeFactors (hcoeff.trans (Finset.dvd_lcm hmem)) hL
    have hdvd := (Nat.prod_primeFactors_dvd_iff (n := ∏ p ∈ S, p) hL).mpr (by rwa [hprod])
    simpa only [hprod] using hdvd

end OMA.BernoulliDenominator


namespace OMA.R_OeisA195441_conjecture_R4

private theorem forces_prime_dvd {n p : ℕ}
    (formula : OeisA195441.a (n-1) =
      ∏ q ∈ (Nat.primesLE n).filter (fun q => q ≤ (q.digits n).sum), q)
    (heq : OeisA195441.a (n-1) = UniqueFactorizationMonoid.radical (n+1))
    (hp : p.Prime) (hs : p ≤ (p.digits n).sum) : p ∣ n+1 := by
  have hp1 : 1 ≤ p := Nat.le_of_lt hp.one_lt
  have hsum : (p.digits n).sum ≤ n := by
    simpa only [Nat.ofDigits_digits] using Nat.sum_le_ofDigits (p.digits n) hp1
  have hmem : p ∈ (Nat.primesLE n).filter (fun q => q ≤ (q.digits n).sum) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hs.trans hsum, hp⟩, hs⟩
  have hdvd := Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem
  rw [← formula, heq] at hdvd
  exact hdvd.trans UniqueFactorizationMonoid.radical_dvd_self

private theorem small_cases (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 59) :
    ((∏ p ∈ (Nat.primesLE n).filter (fun p => p ≤ (p.digits n).sum), p) =
      ∏ p ∈ (n+1).primeFactors, p) ↔ n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ) := by
  interval_cases n <;>
    norm_num [Finset.mem_insert, Finset.mem_singleton, Nat.primeFactors, Nat.primeFactorsList]
  · change 1 ≠ 3; norm_num
  · rfl
  · change 1 ≠ 5; norm_num
  · rfl
  · change 2 ≠ 7; norm_num
  · change 6 ≠ 2; norm_num
  · rfl
  · rfl
  · change 2 ≠ 11; norm_num
  · rfl
  · change 2 ≠ 13; norm_num
  · change 210 ≠ 14; norm_num
  · change 30 ≠ 15; norm_num
  · change 6 ≠ 2; norm_num
  · change 3 ≠ 17; norm_num
  · change 30 ≠ 6; norm_num
  · change 10 ≠ 19; norm_num
  · change 210 ≠ 10; norm_num
  · change 42 ≠ 21; norm_num
  · change 330 ≠ 22; norm_num
  · change 30 ≠ 23; norm_num
  · change 30 ≠ 6; norm_num
  · change 30 ≠ 5; norm_num
  · change 546 ≠ 26; norm_num
  · change 42 ≠ 3; norm_num
  · rfl
  · change 2 ≠ 29; norm_num
  · rfl
  · change 2 ≠ 31; norm_num
  · change 462 ≠ 2; norm_num
  · change 231 ≠ 33; norm_num
  · change 3570 ≠ 34; norm_num
  · change 210 ≠ 35; norm_num
  · rfl
  · change 2 ≠ 37; norm_num
  · change 51870 ≠ 38; norm_num
  · change 2730 ≠ 39; norm_num
  · change 210 ≠ 10; norm_num
  · change 42 ≠ 41; norm_num
  · change 2310 ≠ 42; norm_num
  · change 330 ≠ 43; norm_num
  · change 2310 ≠ 22; norm_num
  · change 210 ≠ 15; norm_num
  · change 4830 ≠ 46; norm_num
  · change 210 ≠ 47; norm_num
  · change 210 ≠ 6; norm_num
  · change 210 ≠ 7; norm_num
  · change 6630 ≠ 10; norm_num
  · change 1326 ≠ 51; norm_num
  · change 858 ≠ 26; norm_num
  · change 66 ≠ 53; norm_num
  · change 330 ≠ 6; norm_num
  · change 110 ≠ 55; norm_num
  · change 798 ≠ 14; norm_num
  · change 114 ≠ 57; norm_num
  · change 870 ≠ 58; norm_num
  · change 30 ≠ 59; norm_num
  · rfl



def H1 : Prop :=
  ∀ n : ℕ, 59 < n → n < 260000000^25 → (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) → False

def H2 : Prop :=
  ∀ n : ℕ, 260000000^25 ≤ n → n < 260000000^50 → (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) → False

def H3 : Prop :=
  ∀ n x : ℕ, x = n.sqrt → 260000000^25 ≤ x →
    (∀ p : ℕ, p.Prime → p ≤ (p.digits n).sum → p ∣ n+1) →
    (↑((Finset.Ioc x ⌊13*(x:ℝ)/12⌋₊).filter Nat.Prime).card:ℝ) * Real.log x ≤ (x:ℝ)/24

def H4 : Prop :=
  ∀ x : ℕ, 260000000^25 ≤ x →
    (x:ℝ)/24 < (↑((Finset.Ioc x ⌊13*(x:ℝ)/12⌋₊).filter Nat.Prime).card:ℝ) * Real.log x

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA195441.conjecture := by
  intro h1 h2 h3 h4
  ext n
  change (1 ≤ n ∧ OeisA195441.a (n-1) = UniqueFactorizationMonoid.radical (n+1)) ↔
    n ∈ ({3,5,8,9,11,27,29,35,59} : Finset ℕ)
  by_cases hz : n = 0
  · subst n
    simp
  have hpos : 1 ≤ n := by omega
  have formula := OMA.BernoulliDenominator.denominator_formula n hpos
  by_cases hsmall : n ≤ 59
  · rw [and_iff_right hpos, formula, Nat.radical_eq_prod_primeFactors]
    exact small_cases n hpos hsmall
  constructor
  · rintro ⟨_, heq⟩
    exfalso
    have hd (p : ℕ) (hp : p.Prime) (hs : p ≤ (p.digits n).sum) : p ∣ n+1 :=
      forces_prime_dvd formula heq hp hs
    rcases lt_or_ge n (260000000^25) with h|h
    · exact h1 n (by omega) h hd
    rcases lt_or_ge n (260000000^50) with h'|h'
    · exact h2 n h h' hd
    have hx : 260000000^25 ≤ n.sqrt := Nat.le_sqrt.mpr h'
    exact (h4 _ hx).not_ge (h3 n _ rfl hx hd)
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega

end OMA.R_OeisA195441_conjecture_R4
