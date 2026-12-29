import OMAReductions.R_mo_49937_R3_H2_R1_H1_R1
import Mathlib

-- Step mo-49937.R3.H2.R1.H1.R1.H3: hypothesis H3 of reduction mo-49937.R3.H2.R1.H1.R1
-- Credit: @ordinarybob

namespace OMA.P_mo_49937_R3_H2_R1_H1_R1_H3

open WeierstrassCurve WeierstrassCurve.Affine Polynomial IntermediateField
open scoped Classical

abbrev K := AlgebraicClosure ℚ

-- ## Section 1: Elementary rational, 2-adic, and quadratic-field arithmetic

lemma rat_sq_nat_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b)
    {q : ℚ} (hq : (a : ℚ) / (b : ℚ) = q ^ 2 ∨ (a : ℚ) / (b : ℚ) = -(q ^ 2)) :
    ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    have hpos : (0 : ℚ) < (a : ℚ) / (b : ℚ) := div_pos (by positivity) (by positivity)
    rcases hq with h | h <;> linarith
  have hpos_rhs : (a : ℚ) / (b : ℚ) = q ^ 2 := by
    rcases hq with h | h
    · exact h
    · exfalso
      have hpos : (0 : ℚ) < (a : ℚ) / (b : ℚ) := div_pos (by positivity) (by positivity)
      have hsq : (0 : ℚ) ≤ q ^ 2 := sq_nonneg q
      linarith
  have hqnum : q.num.natAbs ≠ 0 := by
    intro h0
    exact hq0 (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
  have hqden : q.den ≠ 0 := q.den_nz
  have hqeq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hqeq, div_pow] at hpos_rhs
  have hcross : ((a : ℚ) * (q.den : ℚ) ^ 2) = (b : ℚ) * (q.num : ℚ) ^ 2 := by
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have hd0 : (q.den : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp at hpos_rhs
    linarith
  have hcrossZ : (a : ℤ) * (q.den : ℤ) ^ 2 = (b : ℤ) * q.num ^ 2 := by
    exact_mod_cast hcross
  have hcrossN : a * q.den ^ 2 = b * q.num.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hcopq : Nat.Coprime (q.num.natAbs ^ 2) (q.den ^ 2) :=
    (q.reduced.pow_left 2).pow_right 2
  have ha_dvd : a ∣ q.num.natAbs ^ 2 := by
    have h1 : a ∣ b * q.num.natAbs ^ 2 := ⟨q.den ^ 2, hcrossN.symm⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hq_dvd : q.num.natAbs ^ 2 ∣ a := by
    have h1 : q.num.natAbs ^ 2 ∣ a * q.den ^ 2 := ⟨b, by rw [hcrossN, mul_comm]⟩
    exact hcopq.dvd_of_dvd_mul_right h1
  have ha_eq : a = q.num.natAbs ^ 2 := Nat.dvd_antisymm ha_dvd hq_dvd
  have hb_eq : b = q.den ^ 2 := by
    rw [ha_eq, mul_comm] at hcrossN
    exact (Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero hqnum) 2) hcrossN.symm)
  exact ⟨q.num.natAbs, q.den, ha_eq, hb_eq⟩

lemma even_val2_of_eq_pm_sq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {q : ℚ} (hq : (a : ℚ) / (b : ℚ) = q ^ 2 ∨ (a : ℚ) / (b : ℚ) = -(q ^ 2)) :
    Even (a.factorization 2 + b.factorization 2) := by
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    have hpos : (0 : ℚ) < (a : ℚ) / (b : ℚ) := div_pos (by positivity) (by positivity)
    rcases hq with h | h <;> linarith
  have hpos_rhs : (a : ℚ) / (b : ℚ) = q ^ 2 := by
    rcases hq with h | h
    · exact h
    · exfalso
      have hpos : (0 : ℚ) < (a : ℚ) / (b : ℚ) := div_pos (by positivity) (by positivity)
      linarith [sq_nonneg q]
  have hqnum : q.num.natAbs ≠ 0 := by
    intro h0
    exact hq0 (Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
  have hqden : q.den ≠ 0 := q.den_nz
  rw [(Rat.num_div_den q).symm, div_pow] at hpos_rhs
  have hcross : (a : ℚ) * (q.den : ℚ) ^ 2 = (b : ℚ) * (q.num : ℚ) ^ 2 := by
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have hd0 : (q.den : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp at hpos_rhs
    linarith
  have hcrossZ : (a : ℤ) * (q.den : ℤ) ^ 2 = (b : ℤ) * q.num ^ 2 := by exact_mod_cast hcross
  have hcrossN : a * q.den ^ 2 = b * q.num.natAbs ^ 2 := by
    have h1 := congrArg Int.natAbs hcrossZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hcrossN
  rw [Nat.factorization_mul ha (pow_ne_zero 2 hqden),
      Nat.factorization_mul hb (pow_ne_zero 2 hqnum),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hfac
  rw [Nat.even_iff]
  omega

lemma not_sq_two_pow_odd (r : ℕ) : ¬ ∃ v : ℕ, 2 ^ (2 * r + 1) = v ^ 2 := by
  rintro ⟨v, hv⟩
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    have : 0 < 2 ^ (2 * r + 1) := by positivity
    omega
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hv
  rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two] at hfac
  omega

lemma two_pow_add_one_eq_sq {n y : ℕ} (h : 2 ^ n + 1 = y ^ 2) : n = 3 ∧ y = 3 := by
  have hy1 : 1 ≤ y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    subst hy0
    have : 0 < 2 ^ n := by positivity
    omega
  have hfac : (y - 1) * (y + 1) = 2 ^ n := by
    have h1 : (y - 1) * (y + 1) + 1 = y ^ 2 := by
      zify [hy1]
      ring
    omega
  have hdvd1 : y - 1 ∣ 2 ^ n := ⟨y + 1, hfac.symm⟩
  have hdvd2 : y + 1 ∣ 2 ^ n := ⟨y - 1, by rw [mul_comm, hfac]⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hdiff : 2 ^ b = 2 ^ a + 2 := by omega
  have ha_eq : a = 1 := by
    rcases a with _ | _ | a'
    · have : 2 ^ b = 3 := by simpa using hdiff
      rcases b with _ | b'
      · simp at this
      · rw [pow_succ] at this; omega
    · rfl
    · exfalso
      have hdiff' : 2 ^ b = 2 ^ (a' + 2) + 2 := hdiff
      have h4a : 4 ∣ 2 ^ (a' + 2) := ⟨2 ^ a', by rw [pow_add]; ring⟩
      have hb2 : 2 ≤ b := by
        by_contra hb'
        have : b ≤ 1 := by omega
        have h1 : 2 ^ b ≤ 2 := by
          interval_cases b <;> norm_num
        have h2 : 4 ≤ 2 ^ (a' + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (a' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h4b : 4 ∣ 2 ^ b := ⟨2 ^ (b - 2), by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (b - 2) = b by omega]⟩
      obtain ⟨xa, hxa⟩ := h4a
      obtain ⟨xb, hxb⟩ := h4b
      omega
  subst ha_eq
  have hb_eq : b = 2 := by
    have : 2 ^ b = 4 := by simpa using hdiff
    have : 2 ^ b = 2 ^ 2 := by simpa using this
    exact Nat.pow_right_injective (by norm_num) this
  subst hb_eq
  have hy3 : y = 3 := by omega
  subst hy3
  have hn3 : 2 ^ n = 2 ^ 3 := by omega
  exact ⟨Nat.pow_right_injective (by norm_num) hn3, rfl⟩

lemma not_sq_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) : ¬ ∃ y : ℕ, 2 ^ n - 1 = y ^ 2 := by
  rintro ⟨y, hy⟩
  have h4 : 4 ∣ 2 ^ n := ⟨2 ^ (n - 2), by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]⟩
  obtain ⟨t4, ht4⟩ := h4
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hmod : (2 ^ n - 1) % 4 = 3 := by omega
  have hsq : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    have hrem : y % 4 < 4 := Nat.mod_lt y (by norm_num)
    have : y ^ 2 % 4 = (y % 4) ^ 2 % 4 := by
      rw [sq, sq, Nat.mul_mod]
    rw [this]
    interval_cases (y % 4) <;> decide
  omega

lemma not_sq_four_pow_add_one (k : ℕ) : ¬ ∃ y : ℕ, 4 ^ k + 1 = y ^ 2 := by
  rintro ⟨y, hy⟩
  have hlo : (2 ^ k) ^ 2 < y ^ 2 := by
    have : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    omega
  have hhi : y ^ 2 < (2 ^ k + 1) ^ 2 := by
    have h2 : (2 ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  have h1 : 2 ^ k < y := by nlinarith
  have h2 : y < 2 ^ k + 1 := by nlinarith
  omega

lemma not_sq_four_pow_sub_one {k : ℕ} (hk : 1 ≤ k) : ¬ ∃ y : ℕ, 4 ^ k - 1 = y ^ 2 := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h4]
  exact not_sq_two_pow_sub_one (by omega)

lemma coprime_two_pow_add_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n + 1) (2 ^ n) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
  subst hp2
  have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  omega

lemma coprime_two_pow_sub_one (n : ℕ) (hn : 1 ≤ n) : Nat.Coprime (2 ^ n - 1) (2 ^ n) := by
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
  subst hp2
  have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

lemma not_pm_sq_four_add_even_pow (m : ℤ) :
    ¬ ∃ q : ℚ, (4 : ℚ) + (2 : ℚ) ^ (2 * m) = q ^ 2 ∨ (4 : ℚ) + (2 : ℚ) ^ (2 * m) = -(q ^ 2) := by
  rintro ⟨q, hq⟩
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rcases k with _ | k
    · -- m = 0: 4 + 1 = 5
      have h5 : ((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q ^ 2 ∨ ((5 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = -(q ^ 2) := by
        norm_num at hq ⊢; exact hq
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by norm_num) (by norm_num) (by decide) h5
      have : u ≤ 2 ∨ 3 ≤ u := by omega
      rcases this with h | h
      · interval_cases u <;> omega
      · nlinarith
    · -- m = k + 1: 4 + 2^(2k+2) = 4*(1 + 4^k)
      have hrew : (4 : ℚ) + (2 : ℚ) ^ (2 * ((k + 1 : ℕ) : ℤ)) =
          (((4 * (4 ^ k + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one, show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * (k + 1) : ℕ) : ℤ) by omega, zpow_natCast]
        push_cast
        have : (2 : ℚ) ^ (2 * (k + 1)) = 4 * (4 : ℚ) ^ k := by
          rw [mul_add, pow_add, pow_mul]; norm_num; ring
        linarith
      rw [hrew] at hq
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by norm_num) (Nat.coprime_one_right _) hq
      have h2u : 2 ∣ u := by
        have : 2 ∣ u ^ 2 := ⟨2 * (4 ^ k + 1), by omega⟩
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      obtain ⟨v, rfl⟩ := h2u
      exact not_sq_four_pow_add_one k ⟨v, by nlinarith⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hm_eq : m = -(k : ℤ) := by omega
    have hk1 : 1 ≤ k := by omega
    have hrew : (4 : ℚ) + (2 : ℚ) ^ (2 * m) =
        (((4 ^ (k + 1) + 1 : ℕ) : ℚ) / ((4 ^ k : ℕ) : ℚ)) := by
      rw [hm_eq, show (2 : ℤ) * -(k : ℤ) = -((2 * k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have h4k : ((4 : ℚ) ^ k) = (2 : ℚ) ^ (2 * k) := by rw [pow_mul]; norm_num
      have h4k1 : ((4 : ℚ) ^ (k + 1)) = 4 * (2 : ℚ) ^ (2 * k) := by rw [pow_succ, h4k]; ring
      have hpos : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
      push_cast
      rw [h4k, h4k1]
      field_simp
    rw [hrew] at hq
    have hcop : Nat.Coprime (4 ^ (k + 1) + 1) (4 ^ k) := by
      apply Nat.coprime_of_dvd
      intro p hp h1 h2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by rwa [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num] at h2))
      subst hp2
      have h24 : 2 ∣ 4 ^ (k + 1) := ⟨2 * 4 ^ k, by rw [pow_succ']; ring⟩
      omega
    obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by positivity) hcop hq
    exact not_sq_four_pow_add_one (k + 1) ⟨u, hu⟩

lemma not_pm_sq_four_sub_even_pow {m : ℤ} (hm1 : m ≠ 1) :
    ¬ ∃ q : ℚ, (4 : ℚ) - (2 : ℚ) ^ (2 * m) = q ^ 2 ∨ (4 : ℚ) - (2 : ℚ) ^ (2 * m) = -(q ^ 2) := by
  rintro ⟨q, hq⟩
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rcases k with _ | _ | k
    · -- m = 0: 4 - 1 = 3
      have h3 : ((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q ^ 2 ∨ ((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = -(q ^ 2) := by
        norm_num at hq ⊢; exact hq
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by norm_num) (by norm_num) (by decide) h3
      have : u ≤ 1 ∨ 2 ≤ u := by omega
      rcases this with h | h
      · interval_cases u <;> omega
      · nlinarith
    · exact hm1 rfl
    · -- m = k + 2: -(4 - 2^(2k+4)) = 4 * (4^(k+1) - 1)
      have hrew : -((4 : ℚ) - (2 : ℚ) ^ (2 * ((k + 2 : ℕ) : ℤ))) =
          (((4 * (4 ^ (k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one, show (2 : ℤ) * ((k + 2 : ℕ) : ℤ) = ((2 * (k + 2) : ℕ) : ℤ) by omega, zpow_natCast]
        have hle : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_mul, Nat.cast_sub hle]
        push_cast
        have : (2 : ℚ) ^ (2 * (k + 2)) = 4 * (4 : ℚ) ^ (k + 1) := by
          rw [mul_add, pow_add, pow_mul]; norm_num; ring
        linarith
      have hq' : (((4 * (4 ^ (k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = q ^ 2 ∨
          (((4 * (4 ^ (k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = -(q ^ 2) := by
        rw [← hrew]
        rcases hq with h | h
        · right; linarith
        · left; linarith
      have hpos : 4 * (4 ^ (k + 1) - 1) ≠ 0 := by
        have : 4 ≤ 4 ^ (k + 1) := by
          calc 4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime hpos (by norm_num) (Nat.coprime_one_right _) hq'
      have h2u : 2 ∣ u := by
        have : 2 ∣ u ^ 2 := ⟨2 * (4 ^ (k + 1) - 1), by omega⟩
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
      obtain ⟨v, rfl⟩ := h2u
      exact not_sq_four_pow_sub_one (k := k + 1) (by omega) ⟨v, by nlinarith⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hm_eq : m = -(k : ℤ) := by omega
    have hk1 : 1 ≤ k := by omega
    have hle : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hrew : (4 : ℚ) - (2 : ℚ) ^ (2 * m) =
        (((4 ^ (k + 1) - 1 : ℕ) : ℚ) / ((4 ^ k : ℕ) : ℚ)) := by
      rw [hm_eq, show (2 : ℤ) * -(k : ℤ) = -((2 * k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      have h4k : ((4 : ℚ) ^ k) = (2 : ℚ) ^ (2 * k) := by rw [pow_mul]; norm_num
      have h4k1 : ((4 : ℚ) ^ (k + 1)) = 4 * (2 : ℚ) ^ (2 * k) := by rw [pow_succ, h4k]; ring
      have hpos : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
      rw [Nat.cast_sub hle]
      push_cast
      rw [h4k, h4k1]
      field_simp
    rw [hrew] at hq
    have hcop : Nat.Coprime (4 ^ (k + 1) - 1) (4 ^ k) := by
      apply Nat.coprime_of_dvd
      intro p hp h1 h2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (by rwa [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num] at h2))
      subst hp2
      have h24 : 2 ∣ 4 ^ (k + 1) := ⟨2 * 4 ^ k, by rw [pow_succ']; ring⟩
      omega
    have hpos : 4 ^ (k + 1) - 1 ≠ 0 := by
      have : 4 ≤ 4 ^ (k + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime hpos (by positivity) hcop hq
    exact not_sq_four_pow_sub_one (k := k + 1) (by omega) ⟨u, hu⟩

lemma odd_k_c_pm_sq {sgn : Bool} {m : ℤ} {q : ℚ}
    (hq : (4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1) = q ^ 2 ∨
          (4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1) = -(q ^ 2)) :
    (sgn = true ∧ m = 2) ∨ (sgn = false ∧ m = 1) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rcases k with _ | k
    · -- m = 0: 4 ± 2 = 6 or 2
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, mul_zero, zero_add, zpow_one] at hq
        have h2 : ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q ^ 2 ∨ ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = -(q ^ 2) := by
          norm_num at hq ⊢; exact hq
        obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by norm_num) (by norm_num) (by decide) h2
        have : u ≤ 1 ∨ 2 ≤ u := by omega
        rcases this with h | h
        · interval_cases u <;> omega
        · nlinarith
      · simp only [↓reduceIte, Int.ofNat_zero, mul_zero, zero_add, zpow_one] at hq
        have h6 : ((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q ^ 2 ∨ ((6 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = -(q ^ 2) := by
          norm_num at hq ⊢; exact hq
        obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by norm_num) (by norm_num) (by decide) h6
        have : u ≤ 2 ∨ 3 ≤ u := by omega
        rcases this with h | h
        · interval_cases u <;> omega
        · nlinarith
    · -- m = k + 1: 4 ± 2^(2k+3) = 4*(1 ± 2^(2k+1))
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq
        have hle : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
        have hrew : -((4 : ℚ) + -1 * (2 : ℚ) ^ (2 * ((k + 1 : ℕ) : ℤ) + 1)) =
            (((4 * (2 ^ (2 * k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
          rw [Nat.cast_one, div_one, show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 3 : ℕ) : ℤ) by omega,
              zpow_natCast, Nat.cast_mul, Nat.cast_sub hle]
          push_cast
          have : (2 : ℚ) ^ (2 * k + 3) = 4 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add]; ring
          linarith
        have hq' : (((4 * (2 ^ (2 * k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = q ^ 2 ∨
            (((4 * (2 ^ (2 * k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = -(q ^ 2) := by
          rw [← hrew]
          rcases hq with h | h
          · right; linarith
          · left; linarith
        have hpos : 4 * (2 ^ (2 * k + 1) - 1) ≠ 0 := by
          have : 2 ≤ 2 ^ (2 * k + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime hpos (by norm_num) (Nat.coprime_one_right _) hq'
        have h2u : 2 ∣ u := by
          have : 2 ∣ u ^ 2 := ⟨2 * (2 ^ (2 * k + 1) - 1), by omega⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
        obtain ⟨v, rfl⟩ := h2u
        rcases k with _ | k'
        · right; exact ⟨rfl, rfl⟩
        · exfalso
          exact not_sq_two_pow_sub_one (n := 2 * (k' + 1) + 1) (by omega) ⟨v, by nlinarith⟩
      · simp only [↓reduceIte] at hq
        have hrew : (4 : ℚ) + 1 * (2 : ℚ) ^ (2 * ((k + 1 : ℕ) : ℤ) + 1) =
            (((4 * (2 ^ (2 * k + 1) + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
          rw [Nat.cast_one, div_one, show (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 3 : ℕ) : ℤ) by omega,
              zpow_natCast]
          push_cast
          have : (2 : ℚ) ^ (2 * k + 3) = 4 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add]; ring
          linarith
        rw [hrew] at hq
        obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by norm_num) (Nat.coprime_one_right _) hq
        have h2u : 2 ∣ u := by
          have : 2 ∣ u ^ 2 := ⟨2 * (2 ^ (2 * k + 1) + 1), by omega⟩
          exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two this
        obtain ⟨v, rfl⟩ := h2u
        have h3 := (two_pow_add_one_eq_sq (show 2 ^ (2 * k + 1) + 1 = v ^ 2 by nlinarith)).1
        left
        exact ⟨rfl, by omega⟩
  · -- m ≤ -1: write 2m + 1 = -(2r + 1)
    exfalso
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
    have h2m : 2 * m + 1 = -((2 * r + 1 : ℕ) : ℤ) := by omega
    rw [h2m, zpow_neg, zpow_natCast] at hq
    have hpos : (2 : ℚ) ^ (2 * r + 1) ≠ 0 := by positivity
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 2 ^ (2 * r + 3) := Nat.one_le_two_pow
      have hrew : (4 : ℚ) + -1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹ =
          (((2 ^ (2 * r + 3) - 1 : ℕ) : ℚ) / ((2 ^ (2 * r + 1) : ℕ) : ℚ)) := by
        rw [Nat.cast_sub hle]
        push_cast
        have : (2 : ℚ) ^ (2 * r + 3) = 4 * (2 : ℚ) ^ (2 * r + 1) := by
          rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, pow_add]; ring
        rw [this]; field_simp; ring
      rw [hrew] at hq
      have hcop : Nat.Coprime (2 ^ (2 * r + 3) - 1) (2 ^ (2 * r + 1)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 2 ^ (2 * r + 3) := dvd_pow_self 2 (by omega)
        omega
      have hnum : 2 ^ (2 * r + 3) - 1 ≠ 0 := by
        have : 8 ≤ 2 ^ (2 * r + 3) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (2 * r + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨_, v, _, hv⟩ := rat_sq_nat_coprime hnum (by positivity) hcop hq
      exact not_sq_two_pow_odd r ⟨v, hv⟩
    · simp only [↓reduceIte] at hq
      have hrew : (4 : ℚ) + 1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹ =
          (((2 ^ (2 * r + 3) + 1 : ℕ) : ℚ) / ((2 ^ (2 * r + 1) : ℕ) : ℚ)) := by
        push_cast
        have : (2 : ℚ) ^ (2 * r + 3) = 4 * (2 : ℚ) ^ (2 * r + 1) := by
          rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, pow_add]; ring
        rw [this]; field_simp
      rw [hrew] at hq
      have hcop : Nat.Coprime (2 ^ (2 * r + 3) + 1) (2 ^ (2 * r + 1)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 2 ^ (2 * r + 3) := dvd_pow_self 2 (by omega)
        omega
      obtain ⟨_, v, _, hv⟩ := rat_sq_nat_coprime (by positivity) (by positivity) hcop hq
      exact not_sq_two_pow_odd r ⟨v, hv⟩

lemma odd_k_D_pm_sq {sgn : Bool} {m : ℤ} {q : ℚ}
    (hq : ((if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1)) *
            ((4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1)) = q ^ 2 ∨
          ((if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1)) *
            ((4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * m + 1)) = -(q ^ 2)) :
    (sgn = true ∧ m = -1) ∨ (sgn = false ∧ m = 0) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rcases k with _ | k
    · -- m = 0: λ = ±2
      cases sgn
      · right; exact ⟨rfl, rfl⟩
      · exfalso
        simp only [↓reduceIte, Int.ofNat_zero, mul_zero, zero_add, zpow_one] at hq
        have h12 : ((12 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q ^ 2 ∨ ((12 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = -(q ^ 2) := by
          norm_num at hq ⊢; exact hq
        obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by norm_num) (by norm_num) (by decide) h12
        have : u ≤ 3 ∨ 4 ≤ u := by omega
        rcases this with h | h
        · interval_cases u <;> omega
        · nlinarith
    · -- m = k + 1: 2^(2k+3) * (4 ± 2^(2k+3)) = ± 2^(2k+5) * odd -> odd 2-valuation!
      exfalso
      have hexp : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 3 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast] at hq
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hq
        have hle : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
        have hrew : (-1 * (2 : ℚ) ^ (2 * k + 3)) * ((4 : ℚ) + -1 * (2 : ℚ) ^ (2 * k + 3)) =
            (((2 ^ (2 * k + 5) * (2 ^ (2 * k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
          rw [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_sub hle]
          push_cast
          have h1 : (2 : ℚ) ^ (2 * k + 3) = 4 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add]; ring
          have h2 : (2 : ℚ) ^ (2 * k + 5) = 16 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 5 = (2 * k + 1) + 4 by omega, pow_add]; ring
          rw [h1, h2]; ring
        rw [hrew] at hq
        have hodd_pos : 2 ^ (2 * k + 1) - 1 ≠ 0 := by
          have : 2 ≤ 2 ^ (2 * k + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hev := even_val2_of_eq_pm_sq (mul_ne_zero (by positivity) hodd_pos) (by norm_num) hq
        have hodd2 : (2 ^ (2 * k + 1) - 1).factorization 2 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          have : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
          omega
        rw [Nat.factorization_mul (by positivity) hodd_pos, Finsupp.add_apply, hodd2,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one,
            Finsupp.zero_apply] at hev
        rw [Nat.even_iff] at hev
        omega
      · simp only [↓reduceIte] at hq
        have hrew : (1 * (2 : ℚ) ^ (2 * k + 3)) * ((4 : ℚ) + 1 * (2 : ℚ) ^ (2 * k + 3)) =
            (((2 ^ (2 * k + 5) * (2 ^ (2 * k + 1) + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
          rw [Nat.cast_one, div_one]
          push_cast
          have h1 : (2 : ℚ) ^ (2 * k + 3) = 4 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add]; ring
          have h2 : (2 : ℚ) ^ (2 * k + 5) = 16 * (2 : ℚ) ^ (2 * k + 1) := by
            rw [show 2 * k + 5 = (2 * k + 1) + 4 by omega, pow_add]; ring
          rw [h1, h2]; ring
        rw [hrew] at hq
        have hev := even_val2_of_eq_pm_sq (by positivity) (by norm_num) hq
        have hodd2 : (2 ^ (2 * k + 1) + 1).factorization 2 = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          have : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
          omega
        rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, hodd2,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one,
            Finsupp.zero_apply] at hev
        rw [Nat.even_iff] at hev
        omega
  · -- m ≤ -1: write 2m + 1 = -(2r + 1)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m - 1 by omega)
    have h2m : 2 * m + 1 = -((2 * r + 1 : ℕ) : ℤ) := by omega
    rw [h2m, zpow_neg, zpow_natCast] at hq
    have hpos : (2 : ℚ) ^ (2 * r + 1) ≠ 0 := by positivity
    cases sgn
    · exfalso
      simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 2 ^ (2 * r + 3) := Nat.one_le_two_pow
      have hrew : -((-1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹) * ((4 : ℚ) + -1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹)) =
          (((2 ^ (2 * r + 3) - 1 : ℕ) : ℚ) / ((2 ^ (4 * r + 2) : ℕ) : ℚ)) := by
        rw [Nat.cast_sub hle]
        push_cast
        have h1 : (2 : ℚ) ^ (2 * r + 3) = 4 * (2 : ℚ) ^ (2 * r + 1) := by
          rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, pow_add]; ring
        have h2 : (2 : ℚ) ^ (4 * r + 2) = ((2 : ℚ) ^ (2 * r + 1)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2]; field_simp; ring
      have hq' : (((2 ^ (2 * r + 3) - 1 : ℕ) : ℚ) / ((2 ^ (4 * r + 2) : ℕ) : ℚ)) = q ^ 2 ∨
          (((2 ^ (2 * r + 3) - 1 : ℕ) : ℚ) / ((2 ^ (4 * r + 2) : ℕ) : ℚ)) = -(q ^ 2) := by
        rw [← hrew]
        rcases hq with h | h
        · right; linarith
        · left; linarith
      have hcop : Nat.Coprime (2 ^ (2 * r + 3) - 1) (2 ^ (4 * r + 2)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 2 ^ (2 * r + 3) := dvd_pow_self 2 (by omega)
        omega
      have hnum : 2 ^ (2 * r + 3) - 1 ≠ 0 := by
        have : 8 ≤ 2 ^ (2 * r + 3) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (2 * r + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime hnum (by positivity) hcop hq'
      exact not_sq_two_pow_sub_one (n := 2 * r + 3) (by omega) ⟨u, hu⟩
    · simp only [↓reduceIte] at hq
      have hrew : (1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹) * ((4 : ℚ) + 1 * ((2 : ℚ) ^ (2 * r + 1))⁻¹) =
          (((2 ^ (2 * r + 3) + 1 : ℕ) : ℚ) / ((2 ^ (4 * r + 2) : ℕ) : ℚ)) := by
        push_cast
        have h1 : (2 : ℚ) ^ (2 * r + 3) = 4 * (2 : ℚ) ^ (2 * r + 1) := by
          rw [show 2 * r + 3 = (2 * r + 1) + 2 by omega, pow_add]; ring
        have h2 : (2 : ℚ) ^ (4 * r + 2) = ((2 : ℚ) ^ (2 * r + 1)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2]; field_simp
      rw [hrew] at hq
      have hcop : Nat.Coprime (2 ^ (2 * r + 3) + 1) (2 ^ (4 * r + 2)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 2 ^ (2 * r + 3) := dvd_pow_self 2 (by omega)
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by positivity) hcop hq
      have h3 := (two_pow_add_one_eq_sq hu).1
      left
      exact ⟨rfl, by omega⟩

lemma not_two_mul_sq_four_sub_four_pow (r : ℤ) :
    ¬ ∃ q : ℚ, (4 : ℚ) - (2 : ℚ) ^ (4 * r) = 2 * q ^ 2 ∨
               (4 : ℚ) - (2 : ℚ) ^ (4 * r) = -(2 * q ^ 2) := by
  rintro ⟨q, hq⟩
  have hq' : ((4 : ℚ) - (2 : ℚ) ^ (4 * r)) / 2 = q ^ 2 ∨
      ((4 : ℚ) - (2 : ℚ) ^ (4 * r)) / 2 = -(q ^ 2) := by
    rcases hq with h | h
    · left; linarith
    · right; linarith
  by_cases hr : 0 ≤ r
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rcases k with _ | k
    · -- r = 0: 3 / 2
      have h32 : ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = q ^ 2 ∨ ((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = -(q ^ 2) := by
        norm_num at hq' ⊢; exact hq'
      have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) h32
      have h3 : (3 : ℕ).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd; decide
      rw [h3, Nat.Prime.factorization_self Nat.prime_two, zero_add] at hev
      exact Nat.not_even_one hev
    · -- r = k + 1: -(4 - 2^(4k+4))/2 = 2 * (2^(4k+2) - 1) -> val2 = 1!
      have hle : 1 ≤ 2 ^ (4 * k + 2) := Nat.one_le_two_pow
      have hrew : -(((4 : ℚ) - (2 : ℚ) ^ (4 * ((k + 1 : ℕ) : ℤ))) / 2) =
          (((2 * (2 ^ (4 * k + 2) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one, show (4 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((4 * k + 4 : ℕ) : ℤ) by omega,
            zpow_natCast, Nat.cast_mul, Nat.cast_sub hle]
        push_cast
        have : (2 : ℚ) ^ (4 * k + 4) = 4 * (2 : ℚ) ^ (4 * k + 2) := by
          rw [show 4 * k + 4 = (4 * k + 2) + 2 by omega, pow_add]; ring
        linarith
      have hq'' : (((2 * (2 ^ (4 * k + 2) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = q ^ 2 ∨
          (((2 * (2 ^ (4 * k + 2) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) = -(q ^ 2) := by
        rw [← hrew]
        rcases hq' with h | h
        · right; linarith
        · left; linarith
      have hodd_pos : 2 ^ (4 * k + 2) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (4 * k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (4 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hev := even_val2_of_eq_pm_sq (mul_ne_zero (by norm_num) hodd_pos) (by norm_num) hq''
      have hodd2 : (2 ^ (4 * k + 2) - 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        have : 2 ∣ 2 ^ (4 * k + 2) := dvd_pow_self 2 (by omega)
        omega
      rw [Nat.factorization_mul (by norm_num) hodd_pos, Finsupp.add_apply, hodd2,
          Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one,
          Finsupp.zero_apply] at hev
      exact Nat.not_even_one hev
  · -- r ≤ -1: write r = -k (k ≥ 1)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -r by omega)
    have hr_eq : r = -(k : ℤ) := by omega
    have hk1 : 1 ≤ k := by omega
    have hle : 1 ≤ 2 ^ (4 * k + 2) := Nat.one_le_two_pow
    have hrew : ((4 : ℚ) - (2 : ℚ) ^ (4 * r)) / 2 =
        (((2 ^ (4 * k + 2) - 1 : ℕ) : ℚ) / ((2 ^ (4 * k + 1) : ℕ) : ℚ)) := by
      rw [hr_eq, show (4 : ℤ) * -(k : ℤ) = -((4 * k : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, Nat.cast_sub hle]
      push_cast
      have h1 : (2 : ℚ) ^ (4 * k + 2) = 4 * (2 : ℚ) ^ (4 * k) := by
        rw [pow_add]; ring
      have h2 : (2 : ℚ) ^ (4 * k + 1) = 2 * (2 : ℚ) ^ (4 * k) := by
        rw [pow_add]; ring
      have hpos : (2 : ℚ) ^ (4 * k) ≠ 0 := by positivity
      rw [h1, h2]; field_simp
    rw [hrew] at hq'
    have hodd_pos : 2 ^ (4 * k + 2) - 1 ≠ 0 := by
      have : 4 ≤ 2 ^ (4 * k + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (4 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hev := even_val2_of_eq_pm_sq hodd_pos (by positivity) hq'
    have hodd2 : (2 ^ (4 * k + 2) - 1).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have : 2 ∣ 2 ^ (4 * k + 2) := dvd_pow_self 2 (by omega)
      omega
    rw [hodd2, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self Nat.prime_two, mul_one, Nat.even_iff] at hev
    omega

lemma odd_m_not_pm_sq_sub_add_two {r : ℤ} (hr : r ≠ 0) (eps : Bool) :
    ¬ ∃ q : ℚ, (2 : ℚ) ^ (2 * r + 1) + (if eps then 2 else -2) = q ^ 2 ∨
               (2 : ℚ) ^ (2 * r + 1) + (if eps then 2 else -2) = -(q ^ 2) := by
  rintro ⟨q, hq⟩
  by_cases hpos : 0 < r
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r - 1 by omega)
    have hr_eq : 2 * r + 1 = ((2 * k + 3 : ℕ) : ℤ) := by omega
    rw [hr_eq, zpow_natCast] at hq
    cases eps
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 2 ^ (2 * k + 2) := Nat.one_le_two_pow
      have hrew : (2 : ℚ) ^ (2 * k + 3) + -2 =
          (((2 * (2 ^ (2 * k + 2) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_sub hle]
        push_cast
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]; ring
      rw [hrew] at hq
      have hodd_pos : 2 ^ (2 * k + 2) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (2 * k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hev := even_val2_of_eq_pm_sq (mul_ne_zero (by norm_num) hodd_pos) (by norm_num) hq
      have hodd2 : (2 ^ (2 * k + 2) - 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        have : 2 ∣ 2 ^ (2 * k + 2) := dvd_pow_self 2 (by omega)
        omega
      rw [Nat.factorization_mul (by norm_num) hodd_pos, Finsupp.add_apply, hodd2,
          Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one,
          Finsupp.zero_apply] at hev
      exact Nat.not_even_one hev
    · simp only [↓reduceIte] at hq
      have hrew : (2 : ℚ) ^ (2 * k + 3) + 2 =
          (((2 * (2 ^ (2 * k + 2) + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one]; push_cast
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]; ring
      rw [hrew] at hq
      have hev := even_val2_of_eq_pm_sq (by positivity) (by norm_num) hq
      have hodd2 : (2 ^ (2 * k + 2) + 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        have : 2 ∣ 2 ^ (2 * k + 2) := dvd_pow_self 2 (by omega)
        omega
      rw [Nat.factorization_mul (by norm_num) (by positivity), Finsupp.add_apply, hodd2,
          Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one,
          Finsupp.zero_apply] at hev
      exact Nat.not_even_one hev
  · -- r ≤ -1: 2r + 1 = -(2k + 1)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -r - 1 by omega)
    have hr_eq : 2 * r + 1 = -((2 * k + 1 : ℕ) : ℤ) := by omega
    rw [hr_eq, zpow_neg, zpow_natCast] at hq
    have h2pos : (2 : ℚ) ^ (2 * k + 1) ≠ 0 := by positivity
    cases eps
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 2 ^ (2 * k + 2) := Nat.one_le_two_pow
      have hrew : -(((2 : ℚ) ^ (2 * k + 1))⁻¹ + -2) =
          (((2 ^ (2 * k + 2) - 1 : ℕ) : ℚ) / ((2 ^ (2 * k + 1) : ℕ) : ℚ)) := by
        rw [Nat.cast_sub hle]; push_cast
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; field_simp; ring
      have hq' : (((2 ^ (2 * k + 2) - 1 : ℕ) : ℚ) / ((2 ^ (2 * k + 1) : ℕ) : ℚ)) = q ^ 2 ∨
          (((2 ^ (2 * k + 2) - 1 : ℕ) : ℚ) / ((2 ^ (2 * k + 1) : ℕ) : ℚ)) = -(q ^ 2) := by
        rw [← hrew]
        rcases hq with h | h
        · right; linarith
        · left; linarith
      have hodd_pos : 2 ^ (2 * k + 2) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (2 * k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hev := even_val2_of_eq_pm_sq hodd_pos (by positivity) hq'
      have hodd2 : (2 ^ (2 * k + 2) - 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        have : 2 ∣ 2 ^ (2 * k + 2) := dvd_pow_self 2 (by omega)
        omega
      rw [hodd2, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one, Nat.even_iff] at hev
      omega
    · simp only [↓reduceIte] at hq
      have hrew : ((2 : ℚ) ^ (2 * k + 1))⁻¹ + 2 =
          (((2 ^ (2 * k + 2) + 1 : ℕ) : ℚ) / ((2 ^ (2 * k + 1) : ℕ) : ℚ)) := by
        push_cast
        rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]; field_simp; ring
      rw [hrew] at hq
      have hev := even_val2_of_eq_pm_sq (by positivity) (by positivity) hq
      have hodd2 : (2 ^ (2 * k + 2) + 1).factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        have : 2 ∣ 2 ^ (2 * k + 2) := dvd_pow_self 2 (by omega)
        omega
      rw [hodd2, zero_add, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self Nat.prime_two, mul_one, Nat.even_iff] at hev
      omega

lemma odd_m_not_pm_sq_mul_sub_add_two {r : ℤ} (hr : r ≠ 0) (eps : Bool) :
    ¬ ∃ q : ℚ, (2 : ℚ) ^ (2 * r + 1) * ((2 : ℚ) ^ (2 * r + 1) + (if eps then 2 else -2)) = q ^ 2 ∨
               (2 : ℚ) ^ (2 * r + 1) * ((2 : ℚ) ^ (2 * r + 1) + (if eps then 2 else -2)) = -(q ^ 2) := by
  rintro ⟨q, hq⟩
  by_cases hpos : 0 < r
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r - 1 by omega)
    have hr_eq : 2 * r + 1 = ((2 * k + 3 : ℕ) : ℤ) := by omega
    rw [hr_eq, zpow_natCast] at hq
    cases eps
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hrew : (2 : ℚ) ^ (2 * k + 3) * ((2 : ℚ) ^ (2 * k + 3) + -2) =
          (((2 ^ (2 * k + 4) * (4 ^ (k + 1) - 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_sub hle]; push_cast
        have h1 : (2 : ℚ) ^ (2 * k + 3) = 2 * (4 : ℚ) ^ (k + 1) := by
          rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
        have h2 : (2 : ℚ) ^ (2 * k + 4) = 2 * (2 : ℚ) ^ (2 * k + 3) := by
          rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, pow_succ]; ring
        rw [h2, h1]; ring
      rw [hrew] at hq
      have hodd_pos : 4 ^ (k + 1) - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ (k + 1) := by
          calc 4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (mul_ne_zero (by positivity) hodd_pos) (by norm_num)
        (Nat.coprime_one_right _) hq
      have hpow_sq : 2 ^ (2 * k + 4) = (2 ^ (k + 2)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      have hdv : 2 ^ (k + 2) ∣ u := by
        have h1 : (2 ^ (k + 2)) ^ 2 ∣ u ^ 2 := ⟨4 ^ (k + 1) - 1, by rw [← hpow_sq, hu]⟩
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
      obtain ⟨v, rfl⟩ := hdv
      have hv : 4 ^ (k + 1) - 1 = v ^ 2 := by
        rw [hpow_sq, mul_pow] at hu
        exact Nat.mul_left_cancel (pow_pos (by positivity) 2) hu
      exact not_sq_four_pow_sub_one (k := k + 1) (by omega) ⟨v, hv⟩
    · simp only [↓reduceIte] at hq
      have hrew : (2 : ℚ) ^ (2 * k + 3) * ((2 : ℚ) ^ (2 * k + 3) + 2) =
          (((2 ^ (2 * k + 4) * (4 ^ (k + 1) + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ)) := by
        rw [Nat.cast_one, div_one]; push_cast
        have h1 : (2 : ℚ) ^ (2 * k + 3) = 2 * (4 : ℚ) ^ (k + 1) := by
          rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num; ring
        have h2 : (2 : ℚ) ^ (2 * k + 4) = 2 * (2 : ℚ) ^ (2 * k + 3) := by
          rw [show 2 * k + 4 = (2 * k + 3) + 1 by omega, pow_succ]; ring
        rw [h2, h1]; ring
      rw [hrew] at hq
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by norm_num)
        (Nat.coprime_one_right _) hq
      have hpow_sq : 2 ^ (2 * k + 4) = (2 ^ (k + 2)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      have hdv : 2 ^ (k + 2) ∣ u := by
        have h1 : (2 ^ (k + 2)) ^ 2 ∣ u ^ 2 := ⟨4 ^ (k + 1) + 1, by rw [← hpow_sq, hu]⟩
        exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
      obtain ⟨v, rfl⟩ := hdv
      have hv : 4 ^ (k + 1) + 1 = v ^ 2 := by
        rw [hpow_sq, mul_pow] at hu
        exact Nat.mul_left_cancel (pow_pos (by positivity) 2) hu
      exact not_sq_four_pow_add_one (k + 1) ⟨v, hv⟩
  · -- r ≤ -1: 2r + 1 = -(2k + 1)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -r - 1 by omega)
    have hr_eq : 2 * r + 1 = -((2 * k + 1 : ℕ) : ℤ) := by omega
    rw [hr_eq, zpow_neg, zpow_natCast] at hq
    have h2pos : (2 : ℚ) ^ (2 * k + 1) ≠ 0 := by positivity
    cases eps
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq
      have hle : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hrew : -(((2 : ℚ) ^ (2 * k + 1))⁻¹ * (((2 : ℚ) ^ (2 * k + 1))⁻¹ + -2)) =
          (((4 ^ (k + 1) - 1 : ℕ) : ℚ) / ((2 ^ (4 * k + 2) : ℕ) : ℚ)) := by
        rw [Nat.cast_sub hle]; push_cast
        have h1 : (4 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ (2 * k + 1) := by
          rw [show (4 : ℚ) ^ (k + 1) = (2 : ℚ) ^ (2 * (k + 1)) by rw [pow_mul]; norm_num,
              show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
        have h2 : (2 : ℚ) ^ (4 * k + 2) = ((2 : ℚ) ^ (2 * k + 1)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2]; field_simp; ring
      have hq' : (((4 ^ (k + 1) - 1 : ℕ) : ℚ) / ((2 ^ (4 * k + 2) : ℕ) : ℚ)) = q ^ 2 ∨
          (((4 ^ (k + 1) - 1 : ℕ) : ℚ) / ((2 ^ (4 * k + 2) : ℕ) : ℚ)) = -(q ^ 2) := by
        rw [← hrew]
        rcases hq with h | h
        · right; linarith
        · left; linarith
      have hcop : Nat.Coprime (4 ^ (k + 1) - 1) (2 ^ (4 * k + 2)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 4 ^ (k + 1) := ⟨2 * 4 ^ k, by rw [pow_succ']; ring⟩
        omega
      have hodd_pos : 4 ^ (k + 1) - 1 ≠ 0 := by
        have : 4 ≤ 4 ^ (k + 1) := by
          calc 4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime hodd_pos (by positivity) hcop hq'
      exact not_sq_four_pow_sub_one (k := k + 1) (by omega) ⟨u, hu⟩
    · simp only [↓reduceIte] at hq
      have hrew : ((2 : ℚ) ^ (2 * k + 1))⁻¹ * (((2 : ℚ) ^ (2 * k + 1))⁻¹ + 2) =
          (((4 ^ (k + 1) + 1 : ℕ) : ℚ) / ((2 ^ (4 * k + 2) : ℕ) : ℚ)) := by
        push_cast
        have h1 : (4 : ℚ) ^ (k + 1) = 2 * (2 : ℚ) ^ (2 * k + 1) := by
          rw [show (4 : ℚ) ^ (k + 1) = (2 : ℚ) ^ (2 * (k + 1)) by rw [pow_mul]; norm_num,
              show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
        have h2 : (2 : ℚ) ^ (4 * k + 2) = ((2 : ℚ) ^ (2 * k + 1)) ^ 2 := by
          rw [← pow_mul]; congr 1; omega
        rw [h1, h2]; field_simp; ring
      rw [hrew] at hq
      have hcop : Nat.Coprime (4 ^ (k + 1) + 1) (2 ^ (4 * k + 2)) := by
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        have : 2 ∣ 4 ^ (k + 1) := ⟨2 * 4 ^ k, by rw [pow_succ']; ring⟩
        omega
      obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by positivity) hcop hq
      exact not_sq_four_pow_add_one (k + 1) ⟨u, hu⟩

lemma dyadic_of_pow_two_mul_j {lam : ℚ} (hlam : lam ≠ 0) {m : ℕ} {t : ℤ}
    (ht : (2 : ℚ) ^ m * (256 * (lam + 1) ^ 3 / lam) = (t : ℚ)) :
    ∃ (sgn : Bool) (k : ℤ), lam = (if sgn then 1 else -1) * (2 : ℚ) ^ k := by
  have hnum_ne : lam.num ≠ 0 := Rat.num_ne_zero.mpr hlam
  have hden_ne : lam.den ≠ 0 := lam.den_nz
  have hlam_eq : lam = (lam.num : ℚ) / (lam.den : ℚ) := (Rat.num_div_den lam).symm
  have hcross : (2 : ℚ) ^ (m + 8) * ((lam.num : ℚ) + (lam.den : ℚ)) ^ 3 =
      (t : ℚ) * (lam.num : ℚ) * (lam.den : ℚ) ^ 2 := by
    rw [hlam_eq] at ht
    have h1 : (lam.num : ℚ) ≠ 0 := by exact_mod_cast hnum_ne
    have h2 : (lam.den : ℚ) ≠ 0 := by positivity
    field_simp at ht
    have h256 : (256 : ℚ) = (2 : ℚ) ^ 8 := by norm_num
    rw [pow_add, ← h256]
    linarith
  have hcrossZ : (2 : ℤ) ^ (m + 8) * (lam.num + (lam.den : ℤ)) ^ 3 =
      t * lam.num * (lam.den : ℤ) ^ 2 := by exact_mod_cast hcross
  have hpow2 : ∀ {n : ℕ}, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ a : ℕ, n = 2 ^ a := by
    intro n hn hall
    refine ⟨n.factorization 2, ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self hn
    suffices h : n.factorization.prod (fun p k => p ^ k) = 2 ^ n.factorization 2 from hprod.symm.trans h
    by_cases h2 : 2 ∈ n.primeFactors
    · have hsub : n.primeFactors = {2} := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hd, _⟩; exact hall p hp hd
        · rintro rfl; exact Nat.mem_primeFactors.mp h2
      rw [Finsupp.prod, Nat.support_factorization, hsub, Finset.prod_singleton]
    · have hsub : n.primeFactors = ∅ := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
        rintro ⟨hp, hd, _⟩
        exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hall p hp hd ▸ hd, hn⟩)
      rw [Finsupp.prod, Nat.support_factorization, hsub, Finset.prod_empty]
      have hz : n.factorization 2 = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩)
      simp [hz]
  have hcop : Nat.Coprime lam.num.natAbs lam.den := lam.reduced
  have hnum_pow : ∃ a : ℕ, lam.num.natAbs = 2 ^ a := by
    apply hpow2 (Int.natAbs_ne_zero.mpr hnum_ne)
    intro p hp hd
    by_contra hp2
    have hpdZ : (p : ℤ) ∣ lam.num := Int.natCast_dvd.mpr hd
    have hpd_rhs : (p : ℤ) ∣ (2 : ℤ) ^ (m + 8) * (lam.num + (lam.den : ℤ)) ^ 3 := by
      rw [hcrossZ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpdZ t) _
    have hcop2 : IsCoprime (p : ℤ) ((2 : ℤ) ^ (m + 8)) := by
      have : Nat.Coprime p (2 ^ (m + 8)) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _
      exact_mod_cast this.isCoprime
    have hpd_cube : (p : ℤ) ∣ (lam.num + (lam.den : ℤ)) ^ 3 := hcop2.dvd_of_dvd_mul_left hpd_rhs
    have hpd_sum : (p : ℤ) ∣ lam.num + (lam.den : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpd_cube
    have hpd_denZ : (p : ℤ) ∣ (lam.den : ℤ) := (dvd_add_right hpdZ).mp hpd_sum
    have hpd_den : p ∣ lam.den := Int.ofNat_dvd.mp hpd_denZ
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd hpd_den)
  have hden_pow : ∃ b : ℕ, lam.den = 2 ^ b := by
    apply hpow2 hden_ne
    intro p hp hd
    by_contra hp2
    have hpdZ : (p : ℤ) ∣ (lam.den : ℤ) := Int.ofNat_dvd.mpr hd
    have hpd_rhs : (p : ℤ) ∣ (2 : ℤ) ^ (m + 8) * (lam.num + (lam.den : ℤ)) ^ 3 := by
      rw [hcrossZ]
      exact dvd_mul_of_dvd_right (dvd_pow hpdZ (by norm_num)) _
    have hcop2 : IsCoprime (p : ℤ) ((2 : ℤ) ^ (m + 8)) := by
      have : Nat.Coprime p (2 ^ (m + 8)) :=
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right _
      exact_mod_cast this.isCoprime
    have hpd_cube : (p : ℤ) ∣ (lam.num + (lam.den : ℤ)) ^ 3 := hcop2.dvd_of_dvd_mul_left hpd_rhs
    have hpd_sum : (p : ℤ) ∣ lam.num + (lam.den : ℤ) :=
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpd_cube
    have hpd_numZ : (p : ℤ) ∣ lam.num := (dvd_add_left hpdZ).mp hpd_sum
    have hpd_num : p ∣ lam.num.natAbs := Int.natCast_dvd.mp hpd_numZ
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpd_num hd)
  obtain ⟨a, ha⟩ := hnum_pow
  obtain ⟨b, hb⟩ := hden_pow
  rcases Int.natAbs_eq lam.num with hpos | hneg
  · refine ⟨true, (a : ℤ) - (b : ℤ), ?_⟩
    rw [if_pos rfl, one_mul, hlam_eq, hpos, ha, hb]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast; rfl
  · refine ⟨false, (a : ℤ) - (b : ℤ), ?_⟩
    rw [if_neg Bool.false_ne_true, hlam_eq, hneg, ha, hb]
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast; ring

-- ## Section 2: `ℚ(i)` subfield representation and Galois non-commutativity lemmas

lemma alg_i_not_rat {i : K} (hi : i ^ 2 = -1) : ∀ q : ℚ, algebraMap ℚ K q ≠ i := by
  intro q hq
  have h1 : algebraMap ℚ K (q ^ 2) = algebraMap ℚ K (-1) := by
    rw [map_pow, hq, hi, map_neg, map_one]
  have h2 : q ^ 2 = -1 := (algebraMap ℚ K).injective h1
  linarith [sq_nonneg q]

lemma alg_rat_add_mul_i_inj {i : K} (hi : i ^ 2 = -1) {a₁ b₁ a₂ b₂ : ℚ}
    (h : algebraMap ℚ K a₁ + algebraMap ℚ K b₁ * i =
         algebraMap ℚ K a₂ + algebraMap ℚ K b₂ * i) : a₁ = a₂ ∧ b₁ = b₂ := by
  by_cases hb : b₁ = b₂
  · subst hb
    have h1 : algebraMap ℚ K a₁ = algebraMap ℚ K a₂ := by linear_combination h
    exact ⟨(algebraMap ℚ K).injective h1, rfl⟩
  · exfalso
    have hne : (b₁ - b₂ : ℚ) ≠ 0 := sub_ne_zero.mpr hb
    have hneK : algebraMap ℚ K (b₁ - b₂) ≠ 0 := by
      intro hz; exact hne ((algebraMap ℚ K).injective (by simpa using hz))
    have hi_eq : algebraMap ℚ K ((a₂ - a₁) / (b₁ - b₂)) = i := by
      rw [map_div₀]
      apply (div_eq_iff hneK).mpr
      simp only [map_sub]
      linear_combination -h
    exact alg_i_not_rat hi _ hi_eq

lemma mem_adjoin_i_iff {i : K} (hi : i ^ 2 = -1) (z : K) :
    z ∈ (IntermediateField.adjoin ℚ ({i} : Set K) : Set K) ↔
      ∃ a b : ℚ, z = algebraMap ℚ K a + algebraMap ℚ K b * i := by
  let S : IntermediateField ℚ K :=
    { carrier := { z | ∃ a b : ℚ, z = algebraMap ℚ K a + algebraMap ℚ K b * i }
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [map_sub, map_add, map_mul]
        linear_combination (algebraMap ℚ K b₁ * algebraMap ℚ K b₂) * hi
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        by_cases h0 : a = 0 ∧ b = 0
        · refine ⟨0, 0, ?_⟩; simp [h0.1, h0.2]
        · have hden : a ^ 2 + b ^ 2 ≠ 0 := by
            intro hz
            have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
            have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
            exact h0 ⟨ha0, hb0⟩
          have hdenK : algebraMap ℚ K (a ^ 2 + b ^ 2) ≠ 0 := by
            intro hz; exact hden ((algebraMap ℚ K).injective (by simpa using hz))
          have hnz : algebraMap ℚ K a + algebraMap ℚ K b * i ≠ 0 := by
            intro hz
            have := alg_rat_add_mul_i_inj hi (hz.trans (by simp : (0 : K) = algebraMap ℚ K 0 + algebraMap ℚ K 0 * i))
            exact h0 this
          refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
          apply inv_eq_of_mul_eq_one_right
          simp only [map_div₀, map_neg, map_add, map_pow]
          have hmul : (algebraMap ℚ K a + algebraMap ℚ K b * i) *
              (algebraMap ℚ K a - algebraMap ℚ K b * i) =
              algebraMap ℚ K a ^ 2 + algebraMap ℚ K b ^ 2 := by
            linear_combination -(algebraMap ℚ K b ^ 2) * hi
          have hdenK' : algebraMap ℚ K a ^ 2 + algebraMap ℚ K b ^ 2 ≠ 0 := by
            simpa [map_add, map_pow] using hdenK
          field_simp [hdenK']
          linear_combination hmul
      algebraMap_mem' := fun r => ⟨r, 0, by simp⟩ }
  have hle : IntermediateField.adjoin ℚ ({i} : Set K) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, 1, by simp⟩
  have hge : S ≤ IntermediateField.adjoin ℚ ({i} : Set K) := by
    rintro _ ⟨a, b, rfl⟩
    exact add_mem (IntermediateField.algebraMap_mem _ a) (mul_mem (IntermediateField.algebraMap_mem _ b)
      (IntermediateField.subset_adjoin ℚ {i} (Set.mem_singleton i)))
  have heq : IntermediateField.adjoin ℚ ({i} : Set K) = S := le_antisymm hle hge
  rw [heq]
  rfl

lemma isSq_in_Qi_iff {i : K} (hi : i ^ 2 = -1) (a b : ℚ) :
    (∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K),
        z ^ 2 = algebraMap ℚ K a + algebraMap ℚ K b * i) ↔
      ∃ p q : ℚ, p ^ 2 - q ^ 2 = a ∧ 2 * p * q = b := by
  constructor
  · rintro ⟨z, hz, hsq⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_i_iff hi z).mp hz
    have h1 : (algebraMap ℚ K p + algebraMap ℚ K q * i) ^ 2 =
        algebraMap ℚ K (p ^ 2 - q ^ 2) + algebraMap ℚ K (2 * p * q) * i := by
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination (algebraMap ℚ K q ^ 2) * hi
    rw [h1] at hsq
    exact ⟨p, q, alg_rat_add_mul_i_inj hi hsq⟩
  · rintro ⟨p, q, h1, h2⟩
    refine ⟨algebraMap ℚ K p + algebraMap ℚ K q * i, (mem_adjoin_i_iff hi _).mpr ⟨p, q, rfl⟩, ?_⟩
    rw [← h1, ← h2]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K q ^ 2) * hi

lemma rat_isSq_in_Qi_iff {i : K} (hi : i ^ 2 = -1) (r : ℚ) :
    (∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K), z ^ 2 = algebraMap ℚ K r) ↔
      ∃ q : ℚ, r = q ^ 2 ∨ r = -(q ^ 2) := by
  have h0 : algebraMap ℚ K r = algebraMap ℚ K r + algebraMap ℚ K 0 * i := by simp
  rw [h0, isSq_in_Qi_iff hi r 0]
  constructor
  · rintro ⟨p, q, h1, h2⟩
    have hpq : p = 0 ∨ q = 0 := by
      have : p * q = 0 := by linarith
      exact mul_eq_zero.mp this
    rcases hpq with rfl | rfl
    · exact ⟨q, Or.inr (by linarith)⟩
    · exact ⟨p, Or.inl (by linarith)⟩
  · rintro ⟨q, h | h⟩
    · exact ⟨q, 0, by linarith, by ring⟩
    · exact ⟨0, q, by linarith, by ring⟩

lemma i_mul_rat_isSq_in_Qi_iff {i : K} (hi : i ^ 2 = -1) (r : ℚ) :
    (∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K), z ^ 2 = algebraMap ℚ K r * i) ↔
      ∃ q : ℚ, r = 2 * q ^ 2 ∨ r = -(2 * q ^ 2) := by
  have h0 : algebraMap ℚ K r * i = algebraMap ℚ K 0 + algebraMap ℚ K r * i := by simp
  rw [h0, isSq_in_Qi_iff hi 0 r]
  constructor
  · rintro ⟨p, q, h1, h2⟩
    have hpq : p = q ∨ p = -q := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases hpq with rfl | rfl
    · exact ⟨p, Or.inl (by linarith)⟩
    · exact ⟨q, Or.inr (by linarith)⟩
  · rintro ⟨q, h | h⟩
    · exact ⟨q, q, by ring, by linarith⟩
    · exact ⟨q, -q, by ring, by linarith⟩

lemma norm_sq_of_isSq_in_Qi {i : K} (hi : i ^ 2 = -1) {a b : ℚ}
    (h : ∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K),
        z ^ 2 = algebraMap ℚ K a + algebraMap ℚ K b * i) :
    ∃ q : ℚ, a ^ 2 + b ^ 2 = q ^ 2 := by
  obtain ⟨p, q, h1, h2⟩ := (isSq_in_Qi_iff hi a b).mp h
  refine ⟨p ^ 2 + q ^ 2, ?_⟩
  rw [← h1, ← h2]
  ring

lemma sq_mem (L : IntermediateField ℚ K) {x : K} (hx : x ∈ L) : x ^ 2 ∈ L := by
  rw [sq]; exact L.mul_mem hx hx

lemma two_mem (L : IntermediateField ℚ K) : (2 : K) ∈ L := by
  simpa using L.algebraMap_mem 2

lemma exists_aut_fix_neg {L : IntermediateField ℚ K} {s : K}
    (hs : s ∉ L) (hsq : s ^ 2 ∈ L) :
    ∃ σ : K ≃ₐ[ℚ] K, (∀ x ∈ L, σ x = x) ∧ σ s = -s := by
  haveI : Algebra.IsAlgebraic L K := ⟨fun x => by
    obtain ⟨p, hp0, hpx⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
    refine ⟨p.map (algebraMap ℚ L), ?_, ?_⟩
    · intro h0
      exact hp0 ((Polynomial.map_injective _ (algebraMap ℚ L).injective) (by simpa using h0))
    · rwa [Polynomial.aeval_map_algebraMap]⟩
  haveI : Normal L K :=
    { toIsAlgebraic := inferInstance
      splits' := fun x => IsAlgClosed.splits ((minpoly L x).map (algebraMap L K)) }
  have hquad : aeval s (X ^ 2 - C (⟨s ^ 2, hsq⟩ : L)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmon2 : (X ^ 2 - C (⟨s ^ 2, hsq⟩ : L) : L[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    exact (Polynomial.degree_C_le.trans_lt (by decide))
  have hint : IsIntegral L s := ⟨X ^ 2 - C (⟨s ^ 2, hsq⟩ : L), hmon2, hquad⟩
  have hdvd : minpoly L s ∣ X ^ 2 - C (⟨s ^ 2, hsq⟩ : L) := minpoly.dvd L s hquad
  have hdeg_le : (minpoly L s).natDegree ≤ 2 := by
    have hne : (X ^ 2 - C (⟨s ^ 2, hsq⟩ : L) : L[X]) ≠ 0 := hmon2.ne_zero
    calc (minpoly L s).natDegree ≤ (X ^ 2 - C (⟨s ^ 2, hsq⟩ : L)).natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd hne
      _ ≤ 2 := by compute_degree!
  have hdeg_ge : 2 ≤ (minpoly L s).natDegree := by
    by_contra hlt
    have hpos : 0 < (minpoly L s).natDegree := minpoly.natDegree_pos hint
    have h1 : (minpoly L s).natDegree = 1 := by omega
    have hmon := minpoly.monic hint
    have heq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    have hc1 : (minpoly L s).coeff 1 = 1 := by
      rw [← h1, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
    rw [hc1, map_one, one_mul] at heq
    have hrt := minpoly.aeval L s
    rw [heq] at hrt
    simp only [map_add, aeval_X, aeval_C] at hrt
    have hs_eq : s = -((minpoly L s).coeff 0 : K) := eq_neg_of_add_eq_zero_left hrt
    exact hs (hs_eq ▸ neg_mem ((minpoly L s).coeff 0).2)
  have hdeg2 : (minpoly L s).natDegree = 2 := le_antisymm hdeg_le hdeg_ge
  have hmon1 := minpoly.monic hint
  have hdeg_q : (X ^ 2 - C (⟨s ^ 2, hsq⟩ : L) : L[X]).natDegree = 2 := by compute_degree!
  have hmp_eq : minpoly L s = X ^ 2 - C (⟨s ^ 2, hsq⟩ : L) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq
      have := congrArg (fun p : L[X] => p.coeff 2) hq
      simp at this
    have hdq : q.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hmon1.ne_zero hq0
      rw [← hq, hdeg_q, hdeg2] at hmul
      omega
    have hqc : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdq
    have hlc : q.coeff 0 = 1 := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [hmon2.leadingCoeff, Polynomial.leadingCoeff_mul, hmon1.leadingCoeff, one_mul,
          hqc, Polynomial.leadingCoeff_C] at this
      exact this.symm
    rw [hq, hqc, hlc, map_one, mul_one]
  have hneg_rt : aeval (-s) (minpoly L s) = 0 := by
    rw [hmp_eq]
    simp only [map_sub, map_pow, aeval_X, aeval_C, neg_sq]
    exact sub_self _
  obtain ⟨σ₀, hσ₀⟩ := minpoly.exists_algEquiv_of_root' (K := L) (L := K)
    hint.isAlgebraic hneg_rt
  refine ⟨σ₀.restrictScalars ℚ, ?_, hσ₀⟩
  intro x hx
  exact σ₀.commutes ⟨x, hx⟩

lemma mem_adjoin_quad_iff {L : IntermediateField ℚ K} {s : K} (hsq : s ^ 2 ∈ L) (z : K) :
    z ∈ (IntermediateField.adjoin ℚ ((L : Set K) ∪ {s}) : Set K) ↔
      ∃ a ∈ L, ∃ b ∈ L, z = a + b * s := by
  by_cases hs : s ∈ L
  · have hEq : IntermediateField.adjoin ℚ ((L : Set K) ∪ {s}) = L := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro x (hx | rfl)
        · exact hx
        · exact hs
      · intro x hx
        exact IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
    rw [hEq]
    constructor
    · intro hz; exact ⟨z, hz, 0, L.zero_mem, by ring⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact L.add_mem ha (L.mul_mem hb hs)
  · let S : IntermediateField ℚ K :=
      { carrier := { z | ∃ a ∈ L, ∃ b ∈ L, z = a + b * s }
        zero_mem' := ⟨0, L.zero_mem, 0, L.zero_mem, by ring⟩
        one_mem' := ⟨1, L.one_mem, 0, L.zero_mem, by ring⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          exact ⟨a₁ + a₂, L.add_mem ha₁ ha₂, b₁ + b₂, L.add_mem hb₁ hb₂, by ring⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂ + b₁ * b₂ * s ^ 2,
            L.add_mem (L.mul_mem ha₁ ha₂) (L.mul_mem (L.mul_mem hb₁ hb₂) hsq),
            a₁ * b₂ + b₁ * a₂, L.add_mem (L.mul_mem ha₁ hb₂) (L.mul_mem hb₁ ha₂), ?_⟩
          ring
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          by_cases h0 : a = 0 ∧ b = 0
          · exact ⟨0, L.zero_mem, 0, L.zero_mem, by simp [h0.1, h0.2]⟩
          · have hden : a ^ 2 - b ^ 2 * s ^ 2 ≠ 0 := by
              intro hz
              by_cases hb0 : b = 0
              · subst hb0
                have ha0 : a = 0 := by
                  have : a ^ 2 = 0 := by simpa using hz
                  exact eq_zero_of_pow_eq_zero this
                exact h0 ⟨ha0, rfl⟩
              · have hs_sq : (a / b) ^ 2 = s ^ 2 := by
                  rw [div_pow, div_eq_iff (pow_ne_zero 2 hb0)]
                  linear_combination hz
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with h | h
                · exact hs (h ▸ L.div_mem ha hb)
                · exact hs (by
                    have : s = -(a / b) := by linear_combination h
                    rw [this]; exact L.neg_mem (L.div_mem ha hb))
            have hdenL : a ^ 2 - b ^ 2 * s ^ 2 ∈ L :=
              L.sub_mem (sq_mem L ha) (L.mul_mem (sq_mem L hb) hsq)
            refine ⟨a / (a ^ 2 - b ^ 2 * s ^ 2), L.div_mem ha hdenL,
              -b / (a ^ 2 - b ^ 2 * s ^ 2), L.div_mem (L.neg_mem hb) hdenL, ?_⟩
            apply inv_eq_of_mul_eq_one_right
            field_simp [hden]
            ring
        algebraMap_mem' := fun r => ⟨algebraMap ℚ K r, L.algebraMap_mem r, 0, L.zero_mem, by ring⟩ }
    have hle : IntermediateField.adjoin ℚ ((L : Set K) ∪ {s}) ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | rfl)
      · exact ⟨x, hx, 0, L.zero_mem, by ring⟩
      · exact ⟨0, L.zero_mem, 1, L.one_mem, by ring⟩
    have hge : S ≤ IntermediateField.adjoin ℚ ((L : Set K) ∪ {s}) := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact add_mem (IntermediateField.subset_adjoin ℚ _ (Or.inl ha))
        (mul_mem (IntermediateField.subset_adjoin ℚ _ (Or.inl hb))
          (IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)))
    rw [le_antisymm hle hge]
    rfl

lemma galois_noncomm_quad {i : K} (hi : i ^ 2 = -1)
    {d s a b w : K}
    (hdF : d ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hd_nsq : ¬ ∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K), z ^ 2 = d)
    (hs : s ^ 2 = d)
    (haF : a ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hbF : b ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hw : w ^ 2 = a + b * s)
    (hw0 : w ≠ 0)
    (hN_nsq : ¬ ∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K), z ^ 2 = a ^ 2 - d * b ^ 2)
    (hdN_nsq : ¬ ∃ z ∈ IntermediateField.adjoin ℚ ({i} : Set K), z ^ 2 = d * (a ^ 2 - d * b ^ 2)) :
    ∃ r σ : K ≃ₐ[ℚ] K, r i = i ∧ σ i = i ∧ (r * σ) w ≠ (σ * r) w := by
  set F := IntermediateField.adjoin ℚ ({i} : Set K)
  have hiF : i ∈ F := IntermediateField.subset_adjoin ℚ {i} rfl
  have hs_notF : s ∉ F := fun h => hd_nsq ⟨s, h, hs⟩
  obtain ⟨r, hrF, hrs⟩ := exists_aut_fix_neg (L := F) hs_notF (hs.symm ▸ hdF)
  have hri : r i = i := hrF i hiF
  -- Let L1 = F(s)
  set L1 := IntermediateField.adjoin ℚ ((F : Set K) ∪ {s})
  have hFL1 : ∀ x ∈ F, x ∈ L1 := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
  have hsL1 : s ∈ L1 := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hrw_sq : (r w) ^ 2 = a - b * s := by
    rw [← map_pow, hw, map_add, map_mul, hrF a haF, hrF b hbF, hrs]; ring
  -- N = a^2 - d*b^2 is not a square in L1 = F(s)
  have hN_not_L1 : ¬ ∃ v ∈ L1, v ^ 2 = a ^ 2 - d * b ^ 2 := by
    rintro ⟨v, hv, hvsq⟩
    obtain ⟨x, hxF, y, hyF, rfl⟩ := (mem_adjoin_quad_iff (L := F) (hs.symm ▸ hdF) v).mp hv
    have hxy : (x ^ 2 + y ^ 2 * d) + (2 * x * y) * s = a ^ 2 - d * b ^ 2 := by
      linear_combination hvsq - y ^ 2 * hs
    have h2xy : 2 * x * y = 0 := by
      by_contra hne
      have hsF : s = (a ^ 2 - d * b ^ 2 - (x ^ 2 + y ^ 2 * d)) / (2 * x * y) := by
        rw [eq_div_iff hne]; linear_combination hxy
      have hnum : a ^ 2 - d * b ^ 2 - (x ^ 2 + y ^ 2 * d) ∈ F :=
        F.sub_mem (F.sub_mem (sq_mem F haF) (F.mul_mem hdF (sq_mem F hbF)))
          (F.add_mem (sq_mem F hxF) (F.mul_mem (sq_mem F hyF) hdF))
      have hden : 2 * x * y ∈ F := F.mul_mem (F.mul_mem (two_mem F) hxF) hyF
      exact hs_notF (hsF ▸ F.div_mem hnum hden)
    rcases mul_eq_zero.mp (show x * y = 0 by linear_combination h2xy / 2) with rfl | rfl
    · exact hdN_nsq ⟨y * d, F.mul_mem hyF hdF, by linear_combination d * hxy⟩
    · exact hN_nsq ⟨x, hxF, by linear_combination hxy⟩
  have hw_not_L1 : w ∉ L1 := by
    intro hwL1
    have hrwL1 : r w ∈ L1 := by
      obtain ⟨x, hxF, y, hyF, hweq⟩ := (mem_adjoin_quad_iff (L := F) (hs.symm ▸ hdF) w).mp hwL1
      rw [hweq, map_add, map_mul, hrF x hxF, hrF y hyF, hrs]
      exact L1.add_mem (hFL1 x hxF) (L1.mul_mem (hFL1 y hyF) (L1.neg_mem hsL1))
    apply hN_not_L1
    refine ⟨w * r w, L1.mul_mem hwL1 hrwL1, ?_⟩
    rw [mul_pow, hw, hrw_sq]
    linear_combination -b ^ 2 * hs
  -- Let L2 = L1(w)
  have hw2L1 : w ^ 2 ∈ L1 := hw ▸ L1.add_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1)
  set L2 := IntermediateField.adjoin ℚ ((L1 : Set K) ∪ {w})
  have hrw_not_L2 : r w ∉ L2 := by
    intro hmem
    obtain ⟨p, hpL1, q, hqL1, heq⟩ := (mem_adjoin_quad_iff (L := L1) hw2L1 (r w)).mp hmem
    have hpq : (p ^ 2 + q ^ 2 * (a + b * s)) + (2 * p * q) * w = a - b * s := by
      linear_combination -(hrw_sq.symm.trans (congrArg (· ^ 2) heq)) - q ^ 2 * hw
    have h2pq : 2 * p * q = 0 := by
      by_contra hne
      have hw_eq : w = (a - b * s - (p ^ 2 + q ^ 2 * (a + b * s))) / (2 * p * q) := by
        rw [eq_div_iff hne]; linear_combination hpq
      have hnum : a - b * s - (p ^ 2 + q ^ 2 * (a + b * s)) ∈ L1 :=
        L1.sub_mem (L1.sub_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1))
          (L1.add_mem (sq_mem L1 hpL1) (L1.mul_mem (sq_mem L1 hqL1)
            (L1.add_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1))))
      have hden : 2 * p * q ∈ L1 := L1.mul_mem (L1.mul_mem (two_mem L1) hpL1) hqL1
      exact hw_not_L1 (hw_eq ▸ L1.div_mem hnum hden)
    rcases mul_eq_zero.mp (show p * q = 0 by linear_combination h2pq / 2) with rfl | rfl
    · apply hN_not_L1
      refine ⟨q * (a + b * s), L1.mul_mem hqL1 (L1.add_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1)), ?_⟩
      have h1 : w * r w = q * (a + b * s) := by rw [heq]; linear_combination q * hw
      rw [← h1, mul_pow, hw, hrw_sq]
      linear_combination -b ^ 2 * hs
    · have hrwL1 : r w ∈ L1 := by rw [heq]; simpa using hpL1
      have h1 : r.symm (r w) = w := r.symm_apply_apply w
      have hinvL1 : ∀ z ∈ L1, r.symm z ∈ L1 := by
        intro z hz
        obtain ⟨x, hxF, y, hyF, rfl⟩ := (mem_adjoin_quad_iff (L := F) (hs.symm ▸ hdF) z).mp hz
        have hrx : r.symm x = x := (r.symm_apply_eq).mpr (hrF x hxF).symm
        have hry : r.symm y = y := (r.symm_apply_eq).mpr (hrF y hyF).symm
        have hrs' : r.symm s = -s := (r.symm_apply_eq).mpr (by rw [map_neg, hrs, neg_neg])
        rw [map_add, map_mul, hrx, hry, hrs']
        exact L1.add_mem (hFL1 x hxF) (L1.mul_mem (hFL1 y hyF) (L1.neg_mem hsL1))
      exact hw_not_L1 (h1 ▸ hinvL1 (r w) hrwL1)
  have hrw2L2 : (r w) ^ 2 ∈ L2 := by
    rw [hrw_sq]
    exact IntermediateField.subset_adjoin ℚ _ (Or.inl (L1.sub_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1)))
  obtain ⟨σ, hσL2, hσrw⟩ := exists_aut_fix_neg (L := L2) hrw_not_L2 hrw2L2
  have hσi : σ i = i := hσL2 i (IntermediateField.subset_adjoin ℚ _ (Or.inl (hFL1 i hiF)))
  have hσw : σ w = w := hσL2 w (IntermediateField.subset_adjoin ℚ _ (Or.inr rfl))
  refine ⟨r, σ, hri, hσi, ?_⟩
  change r (σ w) ≠ σ (r w)
  rw [hσw, hσrw]
  intro heq
  have hrw0 : r w = 0 := by linear_combination heq / 2
  exact hw0 (r.injective (hrw0.trans (map_zero r).symm))

lemma galois_noncomm_quartic {i : K} (hi : i ^ 2 = -1)
    {d s a b γ u z : K}
    (hdF : d ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hd_nsq : ¬ ∃ v ∈ IntermediateField.adjoin ℚ ({i} : Set K), v ^ 2 = d)
    (hs : s ^ 2 = d)
    (haF : a ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hbF : b ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hγF : γ ∈ IntermediateField.adjoin ℚ ({i} : Set K))
    (hγ0 : γ ≠ 0)
    (hnorm : a ^ 2 - d * b ^ 2 = γ ^ 2)
    (hu : u ^ 2 = a + b * s)
    (hz : z ^ 2 = u)
    (h1 : ¬ ∃ v ∈ IntermediateField.adjoin ℚ ({i} : Set K), v ^ 2 = 2 * (a + γ))
    (h2 : ¬ ∃ v ∈ IntermediateField.adjoin ℚ ({i} : Set K), v ^ 2 = 2 * (a - γ))
    (h3 : ¬ ∃ v ∈ IntermediateField.adjoin ℚ ({i} : Set K), v ^ 2 = 2 * γ * (a + γ))
    (h4 : ¬ ∃ v ∈ IntermediateField.adjoin ℚ ({i} : Set K), v ^ 2 = 2 * γ * (a - γ)) :
    ∃ τ σ : K ≃ₐ[ℚ] K, τ i = i ∧ σ i = i ∧ (τ * σ) z ≠ (σ * τ) z := by
  set F := IntermediateField.adjoin ℚ ({i} : Set K)
  have hiF : i ∈ F := IntermediateField.subset_adjoin ℚ {i} rfl
  have hs_notF : s ∉ F := fun h => hd_nsq ⟨s, h, hs⟩
  have hu0 : u ≠ 0 := by
    intro h0
    have h1' : a + b * s = 0 := by rw [← hu, h0]; ring
    have : γ ^ 2 = 0 := by linear_combination -hnorm + (a - b * s) * h1' + b ^ 2 * hs
    exact hγ0 (eq_zero_of_pow_eq_zero this)
  have hz0 : z ≠ 0 := fun h0 => hu0 (by rw [← hz, h0]; ring)
  obtain ⟨τ, hτF, hτs⟩ := exists_aut_fix_neg (L := F) hs_notF (hs.symm ▸ hdF)
  have hτi : τ i = i := hτF i hiF
  have hτu_sq : (τ u) ^ 2 = (γ / u) ^ 2 := by
    rw [← map_pow, hu, map_add, map_mul, hτF a haF, hτF b hbF, hτs, div_pow, hu]
    have hab : a + b * s ≠ 0 := by rw [← hu]; exact pow_ne_zero 2 hu0
    rw [eq_div_iff hab]
    linear_combination hnorm - b ^ 2 * hs
  have hτu_cases : ∃ eps : K, (eps = 1 ∨ eps = -1) ∧ τ u = eps * γ / u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτu_sq with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨eps, heps, hτu⟩ := hτu_cases
  have hepsF : eps ∈ F := by
    rcases heps with rfl | rfl
    · exact F.one_mem
    · exact F.neg_mem F.one_mem
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (eps * γ) (by norm_num : 0 < 2)
  have hη_sq : η ^ 2 = eps * γ := hη
  have hτz_sq : (τ z) ^ 2 = (η / z) ^ 2 := by
    rw [← map_pow, hz, hτu, div_pow, hη_sq, hz]
  have hτz_cases : ∃ δ₁ : K, (δ₁ = 1 ∨ δ₁ = -1) ∧ τ z = δ₁ * η / z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτz_sq with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨δ₁, hδ₁, hτz⟩ := hτz_cases
  have hδ₁0 : δ₁ ≠ 0 := by rcases hδ₁ with rfl | rfl <;> norm_num
  have hη0 : η ≠ 0 := by
    intro h0
    have : eps * γ = 0 := by rw [← hη_sq, h0]; ring
    rcases mul_eq_zero.mp this with he | hg
    · rcases heps with rfl | rfl <;> norm_num at he
    · exact hγ0 hg
  -- Helper: a + b*s is not a square in F(s), and eps*γ*(a+b*s) is not a square in F(s)
  set L1 := IntermediateField.adjoin ℚ ((F : Set K) ∪ {s})
  have hFL1 : ∀ x ∈ F, x ∈ L1 := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inl hx)
  have hsL1 : s ∈ L1 := IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)
  have hsq_in_L1_crit : ∀ {c₁ c₂ g : K}, c₁ ∈ F → c₂ ∈ F → g ∈ F →
      c₁ ^ 2 - d * c₂ ^ 2 = g ^ 2 →
      (∃ v ∈ L1, v ^ 2 = c₁ + c₂ * s) →
      (∃ x ∈ F, x ^ 2 = 2 * (c₁ + g)) ∨ (∃ x ∈ F, x ^ 2 = 2 * (c₁ - g)) := by
    intro c₁ c₂ g hc₁ hc₂ hg hgn ⟨v, hvL1, hvsq⟩
    obtain ⟨x, hxF, y, hyF, rfl⟩ := (mem_adjoin_quad_iff (L := F) (hs.symm ▸ hdF) v).mp hvL1
    have hlin : (x ^ 2 + y ^ 2 * d - c₁) + (2 * x * y - c₂) * s = 0 := by
      linear_combination hvsq - y ^ 2 * hs
    have hcoeff : 2 * x * y - c₂ = 0 := by
      by_contra hne
      have hsF : s = -(x ^ 2 + y ^ 2 * d - c₁) / (2 * x * y - c₂) := by
        rw [eq_div_iff hne]; linear_combination hlin
      have hnum : -(x ^ 2 + y ^ 2 * d - c₁) ∈ F :=
        F.neg_mem (F.sub_mem (F.add_mem (sq_mem F hxF) (F.mul_mem (sq_mem F hyF) hdF)) hc₁)
      have hden : 2 * x * y - c₂ ∈ F :=
        F.sub_mem (F.mul_mem (F.mul_mem (two_mem F) hxF) hyF) hc₂
      exact hs_notF (hsF ▸ F.div_mem hnum hden)
    have hpart1 : x ^ 2 + y ^ 2 * d = c₁ := by linear_combination hlin - s * hcoeff
    have hpart2 : (x ^ 2 - y ^ 2 * d) ^ 2 = g ^ 2 := by
      linear_combination hgn + (x ^ 2 + y ^ 2 * d + c₁) * hpart1 - d * (2 * x * y + c₂) * hcoeff
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpart2 with hpm | hpm
    · left; exact ⟨2 * x, F.mul_mem (two_mem F) hxF, by linear_combination 2 * hpart1 + 2 * hpm⟩
    · right; exact ⟨2 * x, F.mul_mem (two_mem F) hxF, by linear_combination 2 * hpart1 + 2 * hpm⟩
  have hu_not_L1 : u ∉ L1 := by
    intro huL1
    rcases hsq_in_L1_crit haF hbF hγF hnorm ⟨u, huL1, hu⟩ with h | h
    · exact h1 h
    · exact h2 h
  have hηu_not_L1 : ¬ ∃ q ∈ L1, q ^ 2 = eps * γ * (a + b * s) := by
    rintro ⟨q, hqL1, hqsq⟩
    have hc1 : eps * γ * a ∈ F := F.mul_mem (F.mul_mem hepsF hγF) haF
    have hc2 : eps * γ * b ∈ F := F.mul_mem (F.mul_mem hepsF hγF) hbF
    have hg : eps * γ ^ 2 ∈ F := F.mul_mem hepsF (sq_mem F hγF)
    have hgn : (eps * γ * a) ^ 2 - d * (eps * γ * b) ^ 2 = (eps * γ ^ 2) ^ 2 := by
      linear_combination (eps * γ) ^ 2 * hnorm
    have hqsq' : q ^ 2 = eps * γ * a + (eps * γ * b) * s := by linear_combination hqsq
    rcases hsq_in_L1_crit hc1 hc2 hg hgn ⟨q, hqL1, hqsq'⟩ with ⟨x, hxF, hx⟩ | ⟨x, hxF, hx⟩
    · rcases heps with rfl | rfl
      · exact h3 ⟨x, hxF, by linear_combination hx⟩
      · exact h3 ⟨i * x, F.mul_mem hiF hxF, by linear_combination -hx + x ^ 2 * hi⟩
    · rcases heps with rfl | rfl
      · exact h4 ⟨x, hxF, by linear_combination hx⟩
      · exact h4 ⟨i * x, F.mul_mem hiF hxF, by linear_combination -hx + x ^ 2 * hi⟩
  -- Let L2 = L1(η); prove u ∉ L2
  have hη2L1 : η ^ 2 ∈ L1 := hη_sq.symm ▸ hFL1 (eps * γ) (F.mul_mem hepsF hγF)
  set L2 := IntermediateField.adjoin ℚ ((L1 : Set K) ∪ {η})
  have hu_not_L2 : u ∉ L2 := by
    intro huL2
    by_cases hηL1 : η ∈ L1
    · obtain ⟨p, hpL1, q, hqL1, heq⟩ := (mem_adjoin_quad_iff (L := L1) hη2L1 u).mp huL2
      exact hu_not_L1 (heq ▸ L1.add_mem hpL1 (L1.mul_mem hqL1 hηL1))
    · obtain ⟨p, hpL1, q, hqL1, heq⟩ := (mem_adjoin_quad_iff (L := L1) hη2L1 u).mp huL2
      have hpq : (p ^ 2 + q ^ 2 * (eps * γ) - (a + b * s)) + (2 * p * q) * η = 0 := by
        linear_combination (congrArg (· ^ 2) heq).symm + hu - q ^ 2 * hη_sq
      have h2pq : 2 * p * q = 0 := by
        by_contra hne
        have hη_eq : η = -(p ^ 2 + q ^ 2 * (eps * γ) - (a + b * s)) / (2 * p * q) := by
          rw [eq_div_iff hne]; linear_combination hpq
        have hnum : -(p ^ 2 + q ^ 2 * (eps * γ) - (a + b * s)) ∈ L1 :=
          L1.neg_mem (L1.sub_mem (L1.add_mem (sq_mem L1 hpL1)
            (L1.mul_mem (sq_mem L1 hqL1) (hFL1 (eps * γ) (F.mul_mem hepsF hγF))))
            (L1.add_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1)))
        have hden : 2 * p * q ∈ L1 := L1.mul_mem (L1.mul_mem (two_mem L1) hpL1) hqL1
        exact hηL1 (hη_eq ▸ L1.div_mem hnum hden)
      rcases mul_eq_zero.mp (show p * q = 0 by linear_combination h2pq / 2) with rfl | rfl
      · apply hηu_not_L1
        refine ⟨q * (eps * γ), L1.mul_mem hqL1 (hFL1 (eps * γ) (F.mul_mem hepsF hγF)), ?_⟩
        linear_combination (eps * γ) * hpq
      · exact hu_not_L1 (by rw [heq]; simpa using hpL1)
  have hu2L2 : u ^ 2 ∈ L2 := by
    rw [hu]
    exact IntermediateField.subset_adjoin ℚ _
      (Or.inl (L1.add_mem (hFL1 a haF) (L1.mul_mem (hFL1 b hbF) hsL1)))
  obtain ⟨σ, hσL2, hσu⟩ := exists_aut_fix_neg (L := L2) hu_not_L2 hu2L2
  have hσi : σ i = i := hσL2 i (IntermediateField.subset_adjoin ℚ _ (Or.inl (hFL1 i hiF)))
  have hση : σ η = η := hσL2 η (IntermediateField.subset_adjoin ℚ _ (Or.inr rfl))
  have hσδ₁ : σ δ₁ = δ₁ := by rcases hδ₁ with rfl | rfl <;> simp
  have hσz_sq : (σ z) ^ 2 = (i * z) ^ 2 := by
    rw [← map_pow, hz, hσu, mul_pow, hi, hz]; ring
  have hσz_cases : ∃ δ₂ : K, (δ₂ = 1 ∨ δ₂ = -1) ∧ σ z = δ₂ * i * z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσz_sq with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact h⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩
  obtain ⟨δ₂, hδ₂, hσz⟩ := hσz_cases
  have hδ₂0 : δ₂ ≠ 0 := by rcases hδ₂ with rfl | rfl <;> norm_num
  have hτδ₂ : τ δ₂ = δ₂ := by rcases hδ₂ with rfl | rfl <;> simp
  refine ⟨τ, σ, hτi, hσi, ?_⟩
  change τ (σ z) ≠ σ (τ z)
  rw [hσz, hτz, map_mul, map_mul, hτδ₂, hτi, hτz, map_div₀, map_mul, hσδ₁, hση, hσz]
  intro heq
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  have hδ₂sq : δ₂ ^ 2 = 1 := by rcases hδ₂ with rfl | rfl <;> norm_num
  have hmul : δ₂ * i * (δ₁ * η / z) * (δ₂ * i * z) = δ₁ * η := by
    have h1 := congrArg (· * (δ₂ * i * z)) heq
    have hnz : δ₂ * i * z ≠ 0 := mul_ne_zero (mul_ne_zero hδ₂0 hi0) hz0
    rwa [div_mul_cancel₀ _ hnz] at h1
  have hcontra : -(δ₁ * η) = δ₁ * η := by
    have h2 : δ₂ * i * (δ₁ * η / z) * (δ₂ * i * z) = -(δ₁ * η) := by
      have h2' : δ₂ * i * (δ₁ * η / z) * (δ₂ * i * z) = δ₂ ^ 2 * i ^ 2 * (δ₁ * η) := by
        field_simp [hz0]
      rw [h2', hδ₂sq, hi]; ring
    exact h2.symm.trans hmul
  have hzero : δ₁ * η = 0 := by linear_combination -hcontra / 2
  exact mul_ne_zero hδ₁0 hη0 hzero

-- ## Section 3: Explicit `E_c` model, point transport `Φ`, and explicit halving

noncomputable def EModel (c : K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := c
  a₃ := 0
  a₄ := c
  a₆ := 0

lemma EModel_equation_iff (c x y : K) :
    (EModel c).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + c * x ^ 2 + c * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [EModel]

lemma EModel_negY (c x y : K) : (EModel c).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, EModel]

lemma EModel_nonsingular_of_y_ne_zero {c x y : K}
    (heq : y ^ 2 = x ^ 3 + c * x ^ 2 + c * x) (hy : y ≠ 0) :
    (EModel c).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, EModel_equation_iff]
  refine ⟨heq, Or.inr ?_⟩
  simp only [EModel, zero_mul, add_zero]
  intro h0
  exact hy (by linear_combination h0 / 2)

lemma EModel_nonsingular_of_y_zero {c x : K}
    (heq : 0 = x ^ 3 + c * x ^ 2 + c * x) (hdx : 3 * x ^ 2 + 2 * c * x + c ≠ 0) :
    (EModel c).toAffine.Nonsingular x 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, EModel_equation_iff]
  refine ⟨by simpa using heq, Or.inl ?_⟩
  simp only [EModel, zero_mul]
  intro h0
  exact hdx (by linear_combination -h0)

lemma EModel_slope_self {c x y : K} (hy : y ≠ 0) :
    (EModel c).toAffine.slope x x y y = (3 * x ^ 2 + 2 * c * x + c) / (2 * y) := by
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
    rw [EModel_negY]; intro h; exact hy (by linear_combination h / 2))]
  simp [EModel]; ring

lemma EModel_addX_self (c x ℓ : K) :
    (EModel c).toAffine.addX x x ℓ = ℓ ^ 2 - c - 2 * x := by
  simp [WeierstrassCurve.Affine.addX, EModel]
  ring

lemma EModel_addY_self (c x y ℓ : K) :
    (EModel c).toAffine.addY x x y ℓ = ℓ * (x - (ℓ ^ 2 - c - 2 * x)) - y := by
  simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, EModel]
  ring

lemma EModel_two_nsmul_zero_y {c x : K} (h : (EModel c).toAffine.Nonsingular x 0) :
    (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) x 0 h) = 0 := by
  rw [two_nsmul]
  exact Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, EModel])

lemma EModel_two_nsmul_eq {c X Y xQ yQ : K}
    (hR : (EModel c).toAffine.Nonsingular X Y)
    (hQ : (EModel c).toAffine.Nonsingular xQ yQ)
    (hY : Y ≠ 0)
    (hx : ((3 * X ^ 2 + 2 * c * X + c) / (2 * Y)) ^ 2 - c - 2 * X = xQ)
    (hy : ((3 * X ^ 2 + 2 * c * X + c) / (2 * Y)) * (X - xQ) - Y = yQ) :
    (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y hR) =
      Point.some (W' := (EModel c).toAffine) xQ yQ hQ := by
  rw [two_nsmul]
  have hne : Y ≠ (EModel c).toAffine.negY X Y := by
    rw [EModel_negY]; intro h; exact hY (by linear_combination h / 2)
  rw [Point.add_self_of_Y_ne hne]
  congr 1
  · rw [EModel_addX_self, EModel_slope_self hY]; exact hx
  · rw [EModel_addY_self, EModel_slope_self hY, hx]; exact hy

/-- Explicit halving on `EModel c`: given `e₁ + e₂ = -c`, `e₁ * e₂ = c`, distinct `0, e₁, e₂`,
    and `Q = (xQ, yQ)` with `u₀^2 = xQ`, `u₁^2 = xQ - e₁`, `u₂^2 = xQ - e₂`, `u₀*u₁*u₂ = yQ`,
    constructs `R = (X, Y)` with `2 • R = Q`, `Y ≠ 0`, and `u₁ = ((X - e₁)^2 - e₁*(e₁ - e₂)) / (2*Y)`. -/
lemma EModel_exists_half {c e₁ e₂ xQ yQ u₀ u₁ u₂ : K}
    (he_sum : e₁ + e₂ = -c) (he_prod : e₁ * e₂ = c)
    (he₁0 : e₁ ≠ 0) (he₂0 : e₂ ≠ 0) (he₁₂ : e₁ ≠ e₂)
    (hQ : (EModel c).toAffine.Nonsingular xQ yQ)
    (hu₀ : u₀ ^ 2 = xQ) (hu₁ : u₁ ^ 2 = xQ - e₁) (hu₂ : u₂ ^ 2 = xQ - e₂)
    (hyQ : u₀ * u₁ * u₂ = yQ) :
    ∃ (X Y : K) (hR : (EModel c).toAffine.Nonsingular X Y),
      Y ≠ 0 ∧
      (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y hR) =
        Point.some (W' := (EModel c).toAffine) xQ yQ hQ ∧
      u₁ = ((X - e₁) ^ 2 - e₁ * (e₁ - e₂)) / (2 * Y) := by
  let xR : K := xQ + u₀ * u₁ + u₁ * u₂ + u₂ * u₀
  let yR : K := (u₀ + u₁) * (u₁ + u₂) * (u₂ + u₀)
  have hY0 : yR ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · intro h
      have : u₀ ^ 2 = u₁ ^ 2 := by linear_combination (u₀ - u₁) * h
      rw [hu₀, hu₁] at this
      exact he₁0 (by linear_combination this)
    · intro h
      have : u₁ ^ 2 = u₂ ^ 2 := by linear_combination (u₁ - u₂) * h
      rw [hu₁, hu₂] at this
      exact he₁₂ (by linear_combination -this)
    · intro h
      have : u₂ ^ 2 = u₀ ^ 2 := by linear_combination (u₂ - u₀) * h
      rw [hu₂, hu₀] at this
      exact he₂0 (by linear_combination -this)
  have hX0 : xR = (u₀ + u₁) * (u₀ + u₂) := by
    dsimp only [xR]
    linear_combination -hu₀
  have hX1 : xR - e₁ = (u₁ + u₀) * (u₁ + u₂) := by
    dsimp only [xR]
    linear_combination -hu₁
  have hX2 : xR - e₂ = (u₂ + u₀) * (u₂ + u₁) := by
    dsimp only [xR]
    linear_combination -hu₂
  have hEq : yR ^ 2 = xR ^ 3 + c * xR ^ 2 + c * xR := by
    have hpoly : xR ^ 3 + c * xR ^ 2 + c * xR = xR * (xR - e₁) * (xR - e₂) := by
      linear_combination xR ^ 2 * he_sum - xR * he_prod
    rw [hpoly, hX1, hX2, hX0]
    dsimp only [yR]
    ring
  have hR : (EModel c).toAffine.Nonsingular xR yR := EModel_nonsingular_of_y_ne_zero hEq hY0
  have hderiv : 3 * xR ^ 2 + 2 * c * xR + c = 2 * yR * (u₀ + u₁ + u₂) := by
    have h1 : 3 * xR ^ 2 + 2 * c * xR + c =
        xR * (xR - e₁) + (xR - e₁) * (xR - e₂) + (xR - e₂) * xR := by
      linear_combination 2 * xR * he_sum - he_prod
    rw [h1, hX1, hX2, hX0]
    dsimp only [yR]
    ring
  have hslope : (3 * xR ^ 2 + 2 * c * xR + c) / (2 * yR) = u₀ + u₁ + u₂ := by
    rw [hderiv, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hY0)]
  have hx2 : ((3 * xR ^ 2 + 2 * c * xR + c) / (2 * yR)) ^ 2 - c - 2 * xR = xQ := by
    rw [hslope]
    dsimp only [xR]
    linear_combination hu₀ + hu₁ + hu₂ - he_sum
  have hy2 : ((3 * xR ^ 2 + 2 * c * xR + c) / (2 * yR)) * (xR - xQ) - yR = yQ := by
    rw [hslope, ← hyQ]
    dsimp only [xR, yR]
    ring
  have hu1_rec : u₁ = ((xR - e₁) ^ 2 - e₁ * (e₁ - e₂)) / (2 * yR) := by
    symm
    rw [div_eq_iff (mul_ne_zero (by norm_num) hY0)]
    have he1_diff : e₁ = u₀ ^ 2 - u₁ ^ 2 := by linear_combination -hu₀ + hu₁
    have he12_diff : e₁ - e₂ = u₂ ^ 2 - u₁ ^ 2 := by linear_combination -hu₂ + hu₁
    rw [hX1, he12_diff, he1_diff]
    dsimp only [yR]
    ring
  exact ⟨xR, yR, hR, hY0, EModel_two_nsmul_eq hR hQ hY0 hx2 hy2, hu1_rec⟩

/-- Transport from `EModel c` to a general curve `E` over `ℚ` having a rational 2-torsion x-coord
    `q` and `A ≠ 0` after eliminating `a₁, a₃, a₆`. Proves that abelian action of `Gal(K/ℚ(i))`
    on `E[8]` transfers to commuting coordinates on all 8-torsion points of `EModel c`. -/
lemma transfer_abelian_to_EModel
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {i : K}
    {q : ℚ}
    (hq_root : 4 * q ^ 3 + E.b₂ * q ^ 2 + 2 * E.b₄ * q + E.b₆ = 0)
    (hA_ne : let C₁ : VariableChange ℚ := ⟨1, q, -E.a₁ / 2, -(E.a₁ * q + E.a₃) / 2⟩
             (C₁ • E).a₂ ≠ 0)
    (hAb : ∀ r s : K ≃ₐ[ℚ] K, r i = i → s i = i →
      ∀ P : (E.toAffine.baseChange K).Point, (8 : ℕ) • P = 0 →
        Point.map (W' := E.toAffine) (r * s).toAlgHom P =
          Point.map (W' := E.toAffine) (s * r).toAlgHom P) :
    let C₁ : VariableChange ℚ := ⟨1, q, -E.a₁ / 2, -(E.a₁ * q + E.a₃) / 2⟩
    let A : ℚ := (C₁ • E).a₂
    let B : ℚ := (C₁ • E).a₄
    let cQ : ℚ := A ^ 2 / B
    let c : K := algebraMap ℚ K cQ
    B ≠ 0 ∧ A ^ 2 - 4 * B ≠ 0 ∧
    E.j = 256 * ((A ^ 2 - 4 * B) / B + 1) ^ 3 / ((A ^ 2 - 4 * B) / B) ∧
    (∀ r s : K ≃ₐ[ℚ] K, r i = i → s i = i →
      ∀ (X Y : K) (h : (EModel c).toAffine.Nonsingular X Y),
        (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y h) = 0 →
        (r * s) X = (s * r) X ∧ (r * s) Y = (s * r) Y) := by
  intro C₁ A B cQ c
  change A ≠ 0 at hA_ne
  have hba₁ : (E.toAffine.baseChange K).a₁ = algebraMap ℚ K E.a₁ := rfl
  have hba₂ : (E.toAffine.baseChange K).a₂ = algebraMap ℚ K E.a₂ := rfl
  have hba₃ : (E.toAffine.baseChange K).a₃ = algebraMap ℚ K E.a₃ := rfl
  have hba₄ : (E.toAffine.baseChange K).a₄ = algebraMap ℚ K E.a₄ := rfl
  have hba₆ : (E.toAffine.baseChange K).a₆ = algebraMap ℚ K E.a₆ := rfl
  have hE1_a1 : (C₁ • E).a₁ = 0 := by simp [C₁, variableChange_a₁]; ring
  have hE1_a3 : (C₁ • E).a₃ = 0 := by simp [C₁, variableChange_a₃]; ring
  have hE1_a6 : (C₁ • E).a₆ = 0 := by
    simp only [C₁, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hq_root
    linarith
  have hE1_Δ : (C₁ • E).Δ = 16 * B ^ 2 * (A ^ 2 - 4 * B) := by
    change (C₁ • E).Δ = 16 * (C₁ • E).a₄ ^ 2 * ((C₁ • E).a₂ ^ 2 - 4 * (C₁ • E).a₄)
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, hE1_a1, hE1_a3, hE1_a6]
    ring
  have hΔ_ne : (C₁ • E).Δ ≠ 0 := (C₁ • E).Δ'.ne_zero
  rw [hE1_Δ] at hΔ_ne
  have hB0 : B ≠ 0 := by
    intro h0; apply hΔ_ne; simp [h0]
  have hD0 : A ^ 2 - 4 * B ≠ 0 := by
    intro h0; apply hΔ_ne; simp [h0]
  have hE1_c4 : (C₁ • E).c₄ = 16 * (A ^ 2 - 3 * B) := by
    change (C₁ • E).c₄ = 16 * ((C₁ • E).a₂ ^ 2 - 3 * (C₁ • E).a₄)
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      hE1_a1, hE1_a3]
    ring
  have hj_eq : E.j = 256 * ((A ^ 2 - 4 * B) / B + 1) ^ 3 / ((A ^ 2 - 4 * B) / B) := by
    rw [← variableChange_j E C₁, WeierstrassCurve.j, Units.val_inv_eq_inv_val,
        WeierstrassCurve.coe_Δ', hE1_c4, hE1_Δ]
    field_simp [hB0, hD0]
    ring
  refine ⟨hB0, hD0, hj_eq, ?_⟩
  -- Construct δ ∈ K with δ^2 = algebraMap ℚ K (cQ / A)
  have hcQ0 : cQ ≠ 0 := div_ne_zero (pow_ne_zero 2 hA_ne) hB0
  obtain ⟨δ, hδ_sq⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ K (cQ / A)) (by norm_num : 0 < 2)
  have hδ0 : δ ≠ 0 := by
    intro h0
    rw [h0] at hδ_sq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hδ_sq
    exact div_ne_zero hcQ0 hA_ne ((algebraMap ℚ K).injective (by simpa using hδ_sq.symm))
  -- Define coordinate map (X, Y) on EModel c -> (x, y) on E_K
  let sQ : ℚ := -E.a₁ / 2
  let tQ : ℚ := -(E.a₁ * q + E.a₃) / 2
  let toX (X : K) : K := δ⁻¹ ^ 2 * X + algebraMap ℚ K q
  let toY (X Y : K) : K := δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ
  -- Verify key coefficient identities in K
  have hδ2_eq : δ⁻¹ ^ 2 = algebraMap ℚ K (A / cQ) := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [hδ_sq, ← map_mul, show cQ / A * (A / cQ) = 1 by field_simp [hA_ne, hcQ0], map_one]
  have hc_A : c * δ⁻¹ ^ 2 = algebraMap ℚ K A := by
    rw [hδ2_eq, ← map_mul]
    congr 1; field_simp [hcQ0]
  have hc_B : c * δ⁻¹ ^ 4 = algebraMap ℚ K B := by
    rw [show δ⁻¹ ^ 4 = (δ⁻¹ ^ 2) ^ 2 by ring, hδ2_eq, ← map_pow, ← map_mul]
    congr 1
    have h1 : cQ * (A / cQ) ^ 2 = A ^ 2 / cQ := by field_simp [hcQ0]
    rw [h1]; dsimp [cQ]; field_simp [hA_ne, hB0]
  have hA_def : algebraMap ℚ K A = algebraMap ℚ K E.a₂ - algebraMap ℚ K sQ * algebraMap ℚ K E.a₁ +
      3 * algebraMap ℚ K q - algebraMap ℚ K sQ ^ 2 := by
    have : A = E.a₂ - sQ * E.a₁ + 3 * q - sQ ^ 2 := by
      simp [A, C₁, sQ, variableChange_a₂]
    rw [this]; push_cast; rfl
  have hB_def : algebraMap ℚ K B = algebraMap ℚ K E.a₄ - algebraMap ℚ K sQ * algebraMap ℚ K E.a₃ +
      2 * algebraMap ℚ K q * algebraMap ℚ K E.a₂ -
      (algebraMap ℚ K tQ + algebraMap ℚ K q * algebraMap ℚ K sQ) * algebraMap ℚ K E.a₁ +
      3 * algebraMap ℚ K q ^ 2 - 2 * algebraMap ℚ K sQ * algebraMap ℚ K tQ := by
    have : B = E.a₄ - sQ * E.a₃ + 2 * q * E.a₂ - (tQ + q * sQ) * E.a₁ + 3 * q ^ 2 - 2 * sQ * tQ := by
      simp [B, C₁, sQ, tQ, variableChange_a₄]
    rw [this]; push_cast; rfl
  have ha1_s : algebraMap ℚ K E.a₁ + 2 * algebraMap ℚ K sQ = 0 := by
    have : E.a₁ + 2 * sQ = 0 := by dsimp [sQ]; ring
    simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg (algebraMap ℚ K) this
  have ha3_t : algebraMap ℚ K E.a₃ + algebraMap ℚ K q * algebraMap ℚ K E.a₁ + 2 * algebraMap ℚ K tQ = 0 := by
    have : E.a₃ + q * E.a₁ + 2 * tQ = 0 := by dsimp [tQ]; ring
    simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg (algebraMap ℚ K) this
  have ha6_0 : algebraMap ℚ K E.a₆ + algebraMap ℚ K q * algebraMap ℚ K E.a₄ +
      algebraMap ℚ K q ^ 2 * algebraMap ℚ K E.a₂ + algebraMap ℚ K q ^ 3 -
      algebraMap ℚ K tQ * algebraMap ℚ K E.a₃ - algebraMap ℚ K tQ ^ 2 -
      algebraMap ℚ K q * algebraMap ℚ K tQ * algebraMap ℚ K E.a₁ = 0 := by
    have : E.a₆ + q * E.a₄ + q ^ 2 * E.a₂ + q ^ 3 - tQ * E.a₃ - tQ ^ 2 - q * tQ * E.a₁ = 0 := by
      simpa [C₁, tQ, variableChange_a₆] using hE1_a6
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg (algebraMap ℚ K) this
  -- Prove Equation and Nonsingular transfer
  have hEq_trans : ∀ X Y : K, (EModel c).toAffine.Equation X Y →
      (E.toAffine.baseChange K).Equation (toX X) (toY X Y) := by
    intro X Y hXY
    rw [EModel_equation_iff] at hXY
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [hba₁, hba₂, hba₃, hba₄, hba₆]
    dsimp only [toX, toY]
    have h1 : (δ⁻¹ ^ 3 * Y) ^ 2 - ((δ⁻¹ ^ 2 * X) ^ 3 + algebraMap ℚ K A * (δ⁻¹ ^ 2 * X) ^ 2 +
        algebraMap ℚ K B * (δ⁻¹ ^ 2 * X)) = 0 := by
      rw [← hc_A, ← hc_B]
      linear_combination δ⁻¹ ^ 6 * hXY
    linear_combination h1 +
      (δ⁻¹ ^ 3 * Y * (δ⁻¹ ^ 2 * X)) * ha1_s +
      (δ⁻¹ ^ 3 * Y) * ha3_t +
      (δ⁻¹ ^ 2 * X) ^ 2 * hA_def + (δ⁻¹ ^ 2 * X) * hB_def - ha6_0
  have hNonsing_trans : ∀ X Y : K, (EModel c).toAffine.Nonsingular X Y →
      (E.toAffine.baseChange K).Nonsingular (toX X) (toY X Y) := by
    intro X Y hXY
    rw [WeierstrassCurve.Affine.nonsingular_iff] at hXY ⊢
    refine ⟨hEq_trans X Y hXY.1, ?_⟩
    simp only [EModel, hba₁, hba₂, hba₃, hba₄, zero_mul, sub_zero] at hXY ⊢
    dsimp only [toX, toY]
    have hpy : 2 * (δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) +
        algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) + algebraMap ℚ K E.a₃ =
        2 * δ⁻¹ ^ 3 * Y := by
      linear_combination (δ⁻¹ ^ 2 * X) * ha1_s + ha3_t
    have hpx : algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) -
        (3 * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) ^ 2 + 2 * algebraMap ℚ K E.a₂ * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) +
          algebraMap ℚ K E.a₄) =
        -(δ⁻¹ ^ 4 * (3 * X ^ 2 + 2 * c * X + c)) + algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 3 * Y) := by
      have h1 : δ⁻¹ ^ 4 * (3 * X ^ 2 + 2 * c * X + c) =
          3 * (δ⁻¹ ^ 2 * X) ^ 2 + 2 * algebraMap ℚ K A * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K B := by
        rw [← hc_A, ← hc_B]; ring
      rw [h1]
      linear_combination 2 * (δ⁻¹ ^ 2 * X) * hA_def + hB_def -
        (algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X)) * ha1_s -
        algebraMap ℚ K sQ * ha3_t
    rcases hXY.2 with hx_ne | hy_ne
    · by_cases hy0 : Y = 0
      · left
        intro h0
        apply hx_ne
        have h1 : δ⁻¹ ^ 4 * (3 * X ^ 2 + 2 * c * X + c) = 0 := by
          rw [hy0] at hpx h0
          linear_combination hpx - h0
        have h2 : 3 * X ^ 2 + 2 * c * X + c = 0 :=
          (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 4 (inv_ne_zero hδ0))
        linear_combination -h2
      · right
        intro h0
        have : 2 * δ⁻¹ ^ 3 * Y = 0 := by linear_combination -hpy + h0
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (inv_ne_zero hδ0))) hy0 this
    · right
      have hy0 : Y ≠ 0 := fun h => hy_ne (by simp [h])
      intro h0
      have : 2 * δ⁻¹ ^ 3 * Y = 0 := by linear_combination -hpy + h0
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (inv_ne_zero hδ0))) hy0 this
  -- Define Φ on points
  let Φ : (EModel c).toAffine.Point → (E.toAffine.baseChange K).Point
    | 0 => 0
    | Point.some X Y h => Point.some (toX X) (toY X Y) (hNonsing_trans X Y h)
  -- Prove Φ preserves doubling: Φ (2 • P) = 2 • Φ P
  have hΦ_double : ∀ P : (EModel c).toAffine.Point, Φ ((2 : ℕ) • P) = (2 : ℕ) • Φ P := by
    intro P
    rcases P with _ | ⟨X, Y, h⟩
    · change Φ ((2 : ℕ) • (0 : (EModel c).toAffine.Point)) = (2 : ℕ) • Φ 0
      rw [nsmul_zero]
      change (0 : (E.toAffine.baseChange K).Point) = (2 : ℕ) • (0 : (E.toAffine.baseChange K).Point)
      rw [nsmul_zero]
    · rw [two_nsmul, two_nsmul]
      by_cases hy0 : Y = 0
      · subst hy0
        rw [Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, EModel])]
        have hneg : toY X 0 = (E.toAffine.baseChange K).negY (toX X) (toY X 0) := by
          simp only [WeierstrassCurve.Affine.negY, hba₁, hba₃, toX, toY]
          linear_combination (δ⁻¹ ^ 2 * X) * ha1_s + ha3_t
        exact (Point.add_self_of_Y_eq hneg).symm
      · have hne1 : Y ≠ (EModel c).toAffine.negY X Y := by
          rw [EModel_negY]; intro h0; exact hy0 (by linear_combination h0 / 2)
        have hne2 : toY X Y ≠ (E.toAffine.baseChange K).negY (toX X) (toY X Y) := by
          simp only [WeierstrassCurve.Affine.negY, hba₁, hba₃, toX, toY]
          intro h0
          have : 2 * δ⁻¹ ^ 3 * Y = 0 := by
            linear_combination h0 - (δ⁻¹ ^ 2 * X) * ha1_s - ha3_t
          exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (inv_ne_zero hδ0))) hy0 this
        rw [Point.add_self_of_Y_ne hne1]
        dsimp only [Φ]
        rw [Point.add_self_of_Y_ne hne2]
        have hslope_rel : (E.toAffine.baseChange K).slope (toX X) (toX X) (toY X Y) (toY X Y) =
            δ⁻¹ * (EModel c).toAffine.slope X X Y Y + algebraMap ℚ K sQ := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne2, EModel_slope_self hy0]
          simp only [WeierstrassCurve.Affine.negY, hba₁, hba₂, hba₃, hba₄, toX, toY]
          have hden : (δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) -
              (-(δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) -
                algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) - algebraMap ℚ K E.a₃) =
              2 * δ⁻¹ ^ 3 * Y := by
            linear_combination (δ⁻¹ ^ 2 * X) * ha1_s + ha3_t
          have hnum : 3 * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) ^ 2 +
              2 * algebraMap ℚ K E.a₂ * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) + algebraMap ℚ K E.a₄ -
              algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) =
              δ⁻¹ ^ 4 * (3 * X ^ 2 + 2 * c * X + c) + 2 * algebraMap ℚ K sQ * (δ⁻¹ ^ 3 * Y) := by
            have h1 : δ⁻¹ ^ 4 * (3 * X ^ 2 + 2 * c * X + c) =
                3 * (δ⁻¹ ^ 2 * X) ^ 2 + 2 * algebraMap ℚ K A * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K B := by
              rw [← hc_A, ← hc_B]; ring
            rw [h1]
            linear_combination -2 * (δ⁻¹ ^ 2 * X) * hA_def - hB_def +
              (algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) - δ⁻¹ ^ 3 * Y) * ha1_s +
              algebraMap ℚ K sQ * ha3_t
          have h2Y : 2 * Y ≠ 0 := mul_ne_zero (by norm_num) hy0
          have hδ3 : δ⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hδ0)
          have hden0 : (δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) -
              (-(δ⁻¹ ^ 3 * Y + algebraMap ℚ K sQ * (δ⁻¹ ^ 2 * X) + algebraMap ℚ K tQ) -
                algebraMap ℚ K E.a₁ * (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) - algebraMap ℚ K E.a₃) ≠ 0 := by
            rw [hden]; exact mul_ne_zero (mul_ne_zero (by norm_num) hδ3) hy0
          rw [div_eq_iff hden0, hden, hnum]
          field_simp [h2Y, hδ3, hδ0]
        congr 1
        · rw [EModel_addX_self, WeierstrassCurve.Affine.addX, hslope_rel]
          simp only [hba₁, hba₂, toX]
          linear_combination -hA_def - hc_A - (δ⁻¹ * (EModel c).toAffine.slope X X Y Y) * ha1_s
        · set ℓ := (EModel c).toAffine.slope X X Y Y
          rw [EModel_addY_self, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
              WeierstrassCurve.Affine.negY, hslope_rel]
          simp only [WeierstrassCurve.Affine.addX, EModel, hba₁, hba₂, hba₃, toX, toY]
          have hx_eq : (δ⁻¹ * ℓ + algebraMap ℚ K sQ) ^ 2 +
              algebraMap ℚ K E.a₁ * (δ⁻¹ * ℓ + algebraMap ℚ K sQ) - algebraMap ℚ K E.a₂ -
              (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) - (δ⁻¹ ^ 2 * X + algebraMap ℚ K q) =
              δ⁻¹ ^ 2 * (ℓ ^ 2 - c - 2 * X) + algebraMap ℚ K q := by
            linear_combination hA_def + hc_A + (δ⁻¹ * ℓ) * ha1_s
          linear_combination (δ⁻¹ * ℓ + algebraMap ℚ K sQ + algebraMap ℚ K E.a₁) * hx_eq +
            (δ⁻¹ ^ 2 * (ℓ ^ 2 - c - 2 * X)) * ha1_s + ha3_t
  have hΦ_eight : ∀ P : (EModel c).toAffine.Point, (8 : ℕ) • P = 0 → (8 : ℕ) • Φ P = 0 := by
    intro P hP
    have h8 : (8 : ℕ) = 2 * (2 * 2) := by norm_num
    rw [h8, mul_nsmul, mul_nsmul, ← hΦ_double, ← hΦ_double, ← hΦ_double]
    rw [← mul_nsmul, ← mul_nsmul, ← h8, hP]
  -- Now prove coordinate commutation on EModel c!
  intro r s hri hsi X Y h h8
  have hcomm := hAb r s hri hsi (Φ (Point.some X Y h)) (hΦ_eight _ h8)
  dsimp only [Φ] at hcomm
  rw [Point.map_some, Point.map_some] at hcomm
  have hxy := Point.some.inj hcomm
  have hδ_sign : ∀ g : K ≃ₐ[ℚ] K, g δ = δ ∨ g δ = -δ := by
    intro g
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hδ_sq, g.commutes]
  have hδ_comm : (r * s) δ = (s * r) δ := by
    change r (s δ) = s (r δ)
    rcases hδ_sign r with hr | hr <;> rcases hδ_sign s with hs' | hs' <;> simp [hr, hs']
  have hδ2_fix : ∀ g : K ≃ₐ[ℚ] K, g (δ⁻¹ ^ 2) = δ⁻¹ ^ 2 := by
    intro g
    rw [hδ2_eq, g.commutes]
  have hx_eq : (r * s) X = (s * r) X := by
    have h1 := hxy.1
    change (r * s) (toX X) = (s * r) (toX X) at h1
    simp only [toX, map_add, map_mul, hδ2_fix, AlgEquiv.commutes] at h1
    have h2 : δ⁻¹ ^ 2 * (r * s) X = δ⁻¹ ^ 2 * (s * r) X := by linear_combination h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero hδ0)) h2
  have hy_eq : (r * s) Y = (s * r) Y := by
    have h1 := hxy.2
    change (r * s) (toY X Y) = (s * r) (toY X Y) at h1
    simp only [toY, map_add, map_mul, map_pow, map_inv₀, hδ2_fix, AlgEquiv.commutes, hδ_comm, hx_eq] at h1
    have h2 : ((s * r) δ)⁻¹ ^ 3 * (r * s) Y = ((s * r) δ)⁻¹ ^ 3 * (s * r) Y := by
      linear_combination h1
    have hsrδ : (s * r) δ ≠ 0 := by
      intro h0
      exact hδ0 ((s * r).injective (h0.trans (map_zero (s * r)).symm))
    exact mul_left_cancel₀ (pow_ne_zero 3 (inv_ne_zero hsrδ)) h2
  exact ⟨hx_eq, hy_eq⟩

-- ## Section 4: Constructing explicit 4-torsion and 8-torsion witnesses on `EModel c`

lemma EModel_Q0_comm {i c : K} (hc0 : c ≠ 0) (hc4 : c - 4 ≠ 0)
    (hcomm : ∀ (X Y : K) (h : (EModel c).toAffine.Nonsingular X Y),
      (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y h) = 0 →
      ∀ r s : K ≃ₐ[ℚ] K, r i = i → s i = i → (r * s) X = (s * r) X ∧ (r * s) Y = (s * r) Y)
    {s w : K} (hs : s ^ 2 = c) (hw : w ^ 2 = c + 2 * s) :
    ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') w = (s' * r) w := by
  have hs0 : s ≠ 0 := fun h0 => hc0 (by rw [← hs, h0]; ring)
  have hw0 : w ≠ 0 := by
    intro h0
    have hc2s : c + 2 * s = 0 := by rw [← hw, h0]; ring
    have : c * (c - 4) = 0 := by linear_combination (c - 2 * s) * hc2s + 4 * hs
    exact mul_ne_zero hc0 hc4 this
  let y₀ : K := s * w
  have hy₀0 : y₀ ≠ 0 := mul_ne_zero hs0 hw0
  have hQ0_eq : y₀ ^ 2 = s ^ 3 + c * s ^ 2 + c * s := by
    dsimp [y₀]; linear_combination s ^ 2 * hw + s * hs
  have hQ0 : (EModel c).toAffine.Nonsingular s y₀ := EModel_nonsingular_of_y_ne_zero hQ0_eq hy₀0
  have hP0 : (EModel c).toAffine.Nonsingular 0 0 := EModel_nonsingular_of_y_zero (by ring) (by simpa using hc0)
  have h2Q0 : (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) s y₀ hQ0) =
      Point.some (W' := (EModel c).toAffine) 0 0 hP0 := by
    apply EModel_two_nsmul_eq hQ0 hP0 hy₀0
    · have h2 : (3 * s ^ 2 + 2 * c * s + c) ^ 2 = (c + 2 * s) * (2 * y₀) ^ 2 := by
        rw [mul_pow, hQ0_eq, ← hs]; ring
      field_simp [hy₀0]; linear_combination h2
    · have h3 : (3 * s ^ 2 + 2 * c * s + c) * (s - 0) = 2 * y₀ ^ 2 := by
        rw [hQ0_eq, ← hs]; ring
      field_simp [hy₀0]; linear_combination h3
  have h8Q0 : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) s y₀ hQ0) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, h2Q0, EModel_two_nsmul_zero_y, nsmul_zero]
  intro r s' hri hsi
  obtain ⟨hxs, hys⟩ := hcomm s y₀ hQ0 h8Q0 r s' hri hsi
  have h1 : (r * s') (y₀ / s) = (s' * r) (y₀ / s) := by
    rw [map_div₀, map_div₀, hxs, hys]
  simpa [y₀, mul_div_cancel_left₀ w hs0] using h1

lemma EModel_R0_u1_comm {i c e₁ e₂ s u₁ : K} (hc0 : c ≠ 0) (hc4 : c - 4 ≠ 0)
    (he_sum : e₁ + e₂ = -c) (he_prod : e₁ * e₂ = c)
    (hs : s ^ 2 = c) (hu₁ : u₁ ^ 2 = s - e₁)
    (hcomm : ∀ (X Y : K) (h : (EModel c).toAffine.Nonsingular X Y),
      (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y h) = 0 →
      ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') X = (s' * r) X ∧ (r * s') Y = (s' * r) Y) :
    ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') u₁ = (s' * r) u₁ := by
  have hs0 : s ≠ 0 := fun h0 => hc0 (by rw [← hs, h0]; ring)
  have he₁0 : e₁ ≠ 0 := fun h0 => hc0 (by rw [← he_prod, h0]; ring)
  have he₂0 : e₂ ≠ 0 := fun h0 => hc0 (by rw [← he_prod, h0]; ring)
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    have : c * (c - 4) = 0 := by
      have h1 : (e₁ - e₂) ^ 2 = c * (c - 4) := by
        linear_combination (e₁ + e₂ - c) * he_sum - 4 * he_prod
      rw [h, sub_self, zero_pow (by norm_num)] at h1
      exact h1.symm
    exact mul_ne_zero hc0 hc4 this
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq s (by norm_num : 0 < 2)
  obtain ⟨u₂, hu₂⟩ := IsAlgClosed.exists_pow_nat_eq (s - e₂) (by norm_num : 0 < 2)
  let y₀ : K := u₀ * u₁ * u₂
  have hy₀_sq : y₀ ^ 2 = s ^ 3 + c * s ^ 2 + c * s := by
    dsimp [y₀]
    rw [mul_pow, mul_pow, hu₀, hu₁, hu₂]
    linear_combination -s ^ 2 * he_sum + s * he_prod
  have hy₀0 : y₀ ≠ 0 := by
    intro h0
    have h1 : c * (c + 2 * s) = 0 := by
      linear_combination -(congrArg (· ^ 2) h0).symm.trans hy₀_sq - (s + c) * hs
    have h2 : c + 2 * s = 0 := (mul_eq_zero.mp h1).resolve_left hc0
    have : c * (c - 4) = 0 := by linear_combination (c - 2 * s) * h2 + 4 * hs
    exact mul_ne_zero hc0 hc4 this
  have hQ0 : (EModel c).toAffine.Nonsingular s y₀ := EModel_nonsingular_of_y_ne_zero hy₀_sq hy₀0
  have hP0 : (EModel c).toAffine.Nonsingular 0 0 := EModel_nonsingular_of_y_zero (by ring) (by simpa using hc0)
  have hP1 : (EModel c).toAffine.Nonsingular e₁ 0 := by
    apply EModel_nonsingular_of_y_zero
    · linear_combination -e₁ ^ 2 * he_sum + e₁ * he_prod
    · intro h0
      have h1 : e₁ * (e₁ - e₂) = 0 := by
        linear_combination h0 - 2 * e₁ * he_sum + he_prod
      exact mul_ne_zero he₁0 (sub_ne_zero.mpr he₁₂) h1
  have hP2 : (EModel c).toAffine.Nonsingular e₂ 0 := by
    apply EModel_nonsingular_of_y_zero
    · linear_combination -e₂ ^ 2 * he_sum + e₂ * he_prod
    · intro h0
      have h1 : e₂ * (e₂ - e₁) = 0 := by
        linear_combination h0 - 2 * e₂ * he_sum + he_prod
      exact mul_ne_zero he₂0 (sub_ne_zero.mpr he₁₂.symm) h1
  have h2Q0 : (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) s y₀ hQ0) =
      Point.some (W' := (EModel c).toAffine) 0 0 hP0 := by
    apply EModel_two_nsmul_eq hQ0 hP0 hy₀0
    · have h2 : (3 * s ^ 2 + 2 * c * s + c) ^ 2 = (c + 2 * s) * (2 * y₀) ^ 2 := by
        rw [mul_pow, hy₀_sq, ← hs]; ring
      field_simp [hy₀0]; linear_combination h2
    · have h3 : (3 * s ^ 2 + 2 * c * s + c) * (s - 0) = 2 * y₀ ^ 2 := by
        rw [hy₀_sq, ← hs]; ring
      field_simp [hy₀0]; linear_combination h3
  obtain ⟨X, Y, hR, hY0, h2R, hu1_rec⟩ :=
    EModel_exists_half he_sum he_prod he₁0 he₂0 he₁₂ hQ0 hu₀ hu₁ hu₂ rfl
  have h8R : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y hR) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, h2R, h2Q0,
        EModel_two_nsmul_zero_y]
  have h8P1 : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) e₁ 0 hP1) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, EModel_two_nsmul_zero_y, nsmul_zero, nsmul_zero]
  have h8P2 : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) e₂ 0 hP2) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, EModel_two_nsmul_zero_y, nsmul_zero, nsmul_zero]
  intro r s' hri hsi
  obtain ⟨hX, hY⟩ := hcomm X Y hR h8R r s' hri hsi
  obtain ⟨he1, _⟩ := hcomm e₁ 0 hP1 h8P1 r s' hri hsi
  obtain ⟨he2, _⟩ := hcomm e₂ 0 hP2 h8P2 r s' hri hsi
  rw [hu1_rec]
  simp only [map_div₀, map_sub, map_pow, map_mul, map_ofNat, hX, hY, he1, he2]

lemma EModel_R1_u1_comm {i c e₁ e₂ u z : K} (hc0 : c ≠ 0) (hc4 : c - 4 ≠ 0)
    (he_sum : e₁ + e₂ = -c) (he_prod : e₁ * e₂ = c)
    (hu : u ^ 2 = e₁ * (e₁ - e₂)) (hz : z ^ 2 = u)
    (hcomm : ∀ (X Y : K) (h : (EModel c).toAffine.Nonsingular X Y),
      (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y h) = 0 →
      ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') X = (s' * r) X ∧ (r * s') Y = (s' * r) Y) :
    ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') z = (s' * r) z := by
  have he₁0 : e₁ ≠ 0 := fun h0 => hc0 (by rw [← he_prod, h0]; ring)
  have he₂0 : e₂ ≠ 0 := fun h0 => hc0 (by rw [← he_prod, h0]; ring)
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    have h1 : (e₁ - e₂) ^ 2 = c * (c - 4) := by
      linear_combination (e₁ + e₂ - c) * he_sum - 4 * he_prod
    rw [h, sub_self, zero_pow (by norm_num)] at h1
    exact mul_ne_zero hc0 hc4 h1.symm
  let xQ : K := e₁ + u
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq xQ (by norm_num : 0 < 2)
  obtain ⟨u₂, hu₂⟩ := IsAlgClosed.exists_pow_nat_eq (xQ - e₂) (by norm_num : 0 < 2)
  let yQ : K := u₀ * z * u₂
  have hyQ_sq : yQ ^ 2 = xQ ^ 3 + c * xQ ^ 2 + c * xQ := by
    have hpoly : xQ ^ 3 + c * xQ ^ 2 + c * xQ = xQ * (xQ - e₁) * (xQ - e₂) := by
      linear_combination xQ ^ 2 * he_sum - xQ * he_prod
    rw [hpoly]
    dsimp [yQ]
    rw [mul_pow, mul_pow, hu₀, hz, hu₂]
    dsimp [xQ]; ring
  have hyQ0 : yQ ≠ 0 := by
    intro h0
    have h1 : xQ * (xQ - e₁) * (xQ - e₂) = 0 := by
      have hpoly : xQ ^ 3 + c * xQ ^ 2 + c * xQ = xQ * (xQ - e₁) * (xQ - e₂) := by
        linear_combination xQ ^ 2 * he_sum - xQ * he_prod
      rw [← hpoly, ← hyQ_sq, h0]; ring
    have hu0 : u ≠ 0 := fun h => mul_ne_zero he₁0 (sub_ne_zero.mpr he₁₂) (by rw [← hu, h]; ring)
    rcases mul_eq_zero.mp h1 with hx01 | hx2
    · rcases mul_eq_zero.mp hx01 with hx0 | hx1
      · have : e₁ * e₂ = 0 := by
          have : u = -e₁ := by dsimp [xQ] at hx0; linear_combination hx0
          have : e₁ ^ 2 = e₁ * (e₁ - e₂) := by rw [← hu, this]; ring
          linear_combination this
        exact hc0 (he_prod.symm.trans this)
      · exact hu0 (by dsimp [xQ] at hx1; linear_combination hx1)
    · have : u = -(e₁ - e₂) := by dsimp [xQ] at hx2; linear_combination hx2
      have : (e₁ - e₂) ^ 2 = e₁ * (e₁ - e₂) := by rw [← hu, this]; ring
      have : e₂ * (e₁ - e₂) = 0 := by linear_combination -this
      exact mul_ne_zero he₂0 (sub_ne_zero.mpr he₁₂) this
  have hQ1 : (EModel c).toAffine.Nonsingular xQ yQ := EModel_nonsingular_of_y_ne_zero hyQ_sq hyQ0
  have hP1 : (EModel c).toAffine.Nonsingular e₁ 0 := by
    apply EModel_nonsingular_of_y_zero
    · linear_combination -e₁ ^ 2 * he_sum + e₁ * he_prod
    · intro h0
      have h1 : e₁ * (e₁ - e₂) = 0 := by
        linear_combination h0 - 2 * e₁ * he_sum + he_prod
      exact mul_ne_zero he₁0 (sub_ne_zero.mpr he₁₂) h1
  have hP2 : (EModel c).toAffine.Nonsingular e₂ 0 := by
    apply EModel_nonsingular_of_y_zero
    · linear_combination -e₂ ^ 2 * he_sum + e₂ * he_prod
    · intro h0
      have h1 : e₂ * (e₂ - e₁) = 0 := by
        linear_combination h0 - 2 * e₂ * he_sum + he_prod
      exact mul_ne_zero he₂0 (sub_ne_zero.mpr he₁₂.symm) h1
  have h2Q1 : (2 : ℕ) • (Point.some (W' := (EModel c).toAffine) xQ yQ hQ1) =
      Point.some (W' := (EModel c).toAffine) e₁ 0 hP1 := by
    apply EModel_two_nsmul_eq hQ1 hP1 hyQ0
    · have hy_fac : yQ ^ 2 = (e₁ + u) * u * (e₁ - e₂ + u) := by
        have hpoly : xQ ^ 3 + c * xQ ^ 2 + c * xQ = xQ * (xQ - e₁) * (xQ - e₂) := by
          linear_combination xQ ^ 2 * he_sum - xQ * he_prod
        rw [hyQ_sq, hpoly]; dsimp [xQ]; ring
      have hd_fac : 3 * xQ ^ 2 + 2 * c * xQ + c =
          (e₁ + u) * u + u * (e₁ - e₂ + u) + (e₁ - e₂ + u) * (e₁ + u) := by
        dsimp [xQ]; linear_combination 2 * (e₁ + u) * he_sum - he_prod
      have hd_simp : 3 * xQ ^ 2 + 2 * c * xQ + c = 2 * u * (2 * u + 2 * e₁ - e₂) := by
        rw [hd_fac]; linear_combination -hu
      have hy_simp : yQ ^ 2 = u ^ 2 * (2 * u + 2 * e₁ - e₂) := by
        rw [hy_fac]; linear_combination -u * hu
      have hc_eq : c = -(e₁ + e₂) := by linear_combination he_sum
      have h1 : (3 * xQ ^ 2 + 2 * c * xQ + c) ^ 2 = (c + 2 * xQ + e₁) * (2 * yQ) ^ 2 := by
        rw [hd_simp]; simp only [mul_pow, hy_simp, hc_eq]; dsimp [xQ]; ring
      field_simp [hyQ0]; linear_combination h1
    · have hy_fac : yQ ^ 2 = (e₁ + u) * u * (e₁ - e₂ + u) := by
        have hpoly : xQ ^ 3 + c * xQ ^ 2 + c * xQ = xQ * (xQ - e₁) * (xQ - e₂) := by
          linear_combination xQ ^ 2 * he_sum - xQ * he_prod
        rw [hyQ_sq, hpoly]; dsimp [xQ]; ring
      have hd_fac : 3 * xQ ^ 2 + 2 * c * xQ + c =
          (e₁ + u) * u + u * (e₁ - e₂ + u) + (e₁ - e₂ + u) * (e₁ + u) := by
        dsimp [xQ]; linear_combination 2 * (e₁ + u) * he_sum - he_prod
      have hd_simp : 3 * xQ ^ 2 + 2 * c * xQ + c = 2 * u * (2 * u + 2 * e₁ - e₂) := by
        rw [hd_fac]; linear_combination -hu
      have hy_simp : yQ ^ 2 = u ^ 2 * (2 * u + 2 * e₁ - e₂) := by
        rw [hy_fac]; linear_combination -u * hu
      have h1 : (3 * xQ ^ 2 + 2 * c * xQ + c) * (xQ - e₁) = 2 * yQ ^ 2 := by
        rw [hd_simp, hy_simp]; dsimp [xQ]; ring
      field_simp [hyQ0]; linear_combination h1
  have hz_eq : z ^ 2 = xQ - e₁ := by dsimp [xQ]; rw [add_sub_cancel_left]; exact hz
  obtain ⟨X, Y, hR, hY0, h2R, hz_rec⟩ :=
    EModel_exists_half he_sum he_prod he₁0 he₂0 he₁₂ hQ1 hu₀ hz_eq hu₂ rfl
  have h8R : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y hR) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, h2R, h2Q1,
        EModel_two_nsmul_zero_y]
  have h8P1 : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) e₁ 0 hP1) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, EModel_two_nsmul_zero_y, nsmul_zero, nsmul_zero]
  have h8P2 : (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) e₂ 0 hP2) = 0 := by
    rw [show (8 : ℕ) = 2 * (2 * 2) by norm_num, mul_nsmul, mul_nsmul, EModel_two_nsmul_zero_y, nsmul_zero, nsmul_zero]
  intro r s' hri hsi
  obtain ⟨hX, hY⟩ := hcomm X Y hR h8R r s' hri hsi
  obtain ⟨he1, _⟩ := hcomm e₁ 0 hP1 h8P1 r s' hri hsi
  obtain ⟨he2, _⟩ := hcomm e₂ 0 hP2 h8P2 r s' hri hsi
  rw [hz_rec]
  simp only [map_div₀, map_sub, map_pow, map_mul, map_ofNat, hX, hY, he1, he2]

end OMA.P_mo_49937_R3_H2_R1_H1_R1_H3

open OMA.P_mo_49937_R3_H2_R1_H1_R1_H3 WeierstrassCurve WeierstrassCurve.Affine IntermediateField
open scoped Classical

theorem OMA.solution : OMA.R_mo_49937_R3_H2_R1_H1_R1.H3 := by
  intro E hEll i hi ⟨q, hq_rootK⟩ ⟨m, t, ht_j⟩ hAb
  have hq_root : 4 * q ^ 3 + E.b₂ * q ^ 2 + 2 * E.b₄ * q + E.b₆ = 0 := by
    apply (algebraMap ℚ K).injective
    have hba₁ : (E.toAffine.baseChange K).a₁ = algebraMap ℚ K E.a₁ := rfl
    have hba₂ : (E.toAffine.baseChange K).a₂ = algebraMap ℚ K E.a₂ := rfl
    have hba₃ : (E.toAffine.baseChange K).a₃ = algebraMap ℚ K E.a₃ := rfl
    have hba₄ : (E.toAffine.baseChange K).a₄ = algebraMap ℚ K E.a₄ := rfl
    have hba₆ : (E.toAffine.baseChange K).a₆ = algebraMap ℚ K E.a₆ := rfl
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      hba₁, hba₂, hba₃, hba₄, hba₆] at hq_rootK ⊢
    simpa only [map_add, map_mul, map_pow, map_ofNat, map_zero] using hq_rootK
  let C₁ : VariableChange ℚ := ⟨1, q, -E.a₁ / 2, -(E.a₁ * q + E.a₃) / 2⟩
  let A : ℚ := (C₁ • E).a₂
  let B : ℚ := (C₁ • E).a₄
  by_cases hA0 : A = 0
  · left
    have hE1_a1 : (C₁ • E).a₁ = 0 := by simp [C₁, variableChange_a₁]; ring
    have hE1_a3 : (C₁ • E).a₃ = 0 := by simp [C₁, variableChange_a₃]; ring
    have hE1_a6 : (C₁ • E).a₆ = 0 := by
      simp only [C₁, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hq_root
      linarith
    have hE1_Δ : (C₁ • E).Δ = -64 * B ^ 3 := by
      change (C₁ • E).Δ = -64 * (C₁ • E).a₄ ^ 3
      have hA0' : (C₁ • E).a₂ = 0 := hA0
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, hE1_a1, hE1_a3, hE1_a6, hA0']
      ring
    have hE1_c4 : (C₁ • E).c₄ = -48 * B := by
      change (C₁ • E).c₄ = -48 * (C₁ • E).a₄
      have hA0' : (C₁ • E).a₂ = 0 := hA0
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        hE1_a1, hE1_a3, hA0']
      ring
    have hB0 : B ≠ 0 := by
      intro h0
      have hΔ0 : (C₁ • E).Δ ≠ 0 := (C₁ • E).Δ'.ne_zero
      rw [hE1_Δ, h0] at hΔ0
      norm_num at hΔ0
    rw [← variableChange_j E C₁, WeierstrassCurve.j, Units.val_inv_eq_inv_val,
        WeierstrassCurve.coe_Δ', hE1_c4, hE1_Δ]
    field_simp [hB0]
    ring
  · obtain ⟨hB0, hD0, hj_eq, hcomm_raw⟩ := transfer_abelian_to_EModel E hq_root hA0 hAb
    change B ≠ 0 at hB0
    change A ^ 2 - 4 * B ≠ 0 at hD0
    let lam : ℚ := (A ^ 2 - 4 * B) / B
    let cQ : ℚ := A ^ 2 / B
    have hcQ_eq : cQ = lam + 4 := by dsimp [cQ, lam]; field_simp [hB0]; ring
    have hlam0 : lam ≠ 0 := div_ne_zero hD0 hB0
    have hcQ0 : cQ ≠ 0 := div_ne_zero (pow_ne_zero 2 hA0) hB0
    let c : K := algebraMap ℚ K cQ
    have hc0 : c ≠ 0 := by
      intro h0; exact hcQ0 ((algebraMap ℚ K).injective (by simpa [c] using h0))
    have hc4 : c - 4 ≠ 0 := by
      intro h0
      have : cQ - 4 = 0 := (algebraMap ℚ K).injective (by simpa [c] using h0)
      exact hlam0 (by linarith [hcQ_eq])
    have hcomm : ∀ (X Y : K) (h : (EModel c).toAffine.Nonsingular X Y),
        (8 : ℕ) • (Point.some (W' := (EModel c).toAffine) X Y h) = 0 →
        ∀ r s' : K ≃ₐ[ℚ] K, r i = i → s' i = i → (r * s') X = (s' * r) X ∧ (r * s') Y = (s' * r) Y :=
      fun X Y h h8 r s' hri hsi => hcomm_raw r s' hri hsi X Y h h8
    rw [hj_eq] at ht_j
    obtain ⟨sgn, k, hlam_dyad⟩ := dyadic_of_pow_two_mul_j hlam0 ht_j
    set F := IntermediateField.adjoin ℚ ({i} : Set K)
    have hmemF : ∀ q' : ℚ, algebraMap ℚ K q' ∈ F := fun q' => F.algebraMap_mem q'
    have hiF : i ∈ F := IntermediateField.subset_adjoin ℚ {i} rfl
    -- Case split on parity of k
    rcases Int.even_or_odd k with ⟨km, rfl⟩ | ⟨km, rfl⟩
    · -- EVEN k = km + km = 2 * km
      have hk2 : km + km = 2 * km := by omega
      rw [hk2] at hlam_dyad
      cases sgn
      · -- lam = - 2^(2*km)
        simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hlam_dyad
        have hkm1 : km ≠ 1 := by
          intro h1
          subst h1
          have : cQ = 0 := by rw [hcQ_eq, hlam_dyad]; norm_num
          exact hcQ0 this
        have hcQ_val : cQ = 4 - (2 : ℚ) ^ (2 * km) := by linarith [hcQ_eq, hlam_dyad]
        have hc_nsq : ¬ ∃ v ∈ F, v ^ 2 = c := by
          rw [rat_isSq_in_Qi_iff hi cQ, hcQ_val]
          exact not_pm_sq_four_sub_even_pow hkm1
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
        let tK : K := i * algebraMap ℚ K ((2 : ℚ) ^ km)
        have htK_sq : tK ^ 2 = algebraMap ℚ K lam := by
          dsimp [tK]
          rw [mul_pow, hi, ← map_pow, hlam_dyad]
          have : ((2 : ℚ) ^ km) ^ 2 = (2 : ℚ) ^ (2 * km) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          rw [this, map_neg]; ring
        let e₁ : K := (-c + tK * s) / 2
        let e₂ : K := (-c - tK * s) / 2
        have he_sum : e₁ + e₂ = -c := by dsimp [e₁, e₂]; ring
        have he_prod : e₁ * e₂ = c := by
          dsimp [e₁, e₂]
          have hcl : c - algebraMap ℚ K lam = 4 := by
            dsimp [c]; rw [hcQ_eq, map_add]; norm_num
          linear_combination -(s ^ 2 / 4) * htK_sq - (algebraMap ℚ K lam / 4) * hs + (c / 4) * hcl
        rcases Int.even_or_odd km with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · -- km = 2*r EVEN: Mech 2 on R0 (u1^2 = s - e1 = c/2 + ((2 - tK)/2)*s)
          exfalso
          have hr2 : r + r = 2 * r := by omega
          rw [hr2] at hcQ_val hlam_dyad
          obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_pow_nat_eq (s - e₁) (by norm_num : 0 < 2)
          have hu₁_eq : u₁ ^ 2 = (c / 2) + ((2 - tK) / 2) * s := by
            rw [hu₁]; dsimp [e₁]; ring
          have hu₁0 : u₁ ≠ 0 := by
            intro h0
            have h1 : c + (2 - tK) * s = 0 := by
              have : (c / 2) + ((2 - tK) / 2) * s = 0 := by rw [← hu₁_eq, h0]; ring
              linear_combination 2 * this
            have h2 : c * tK = 0 := by
              have hcl : c - tK ^ 2 = 4 := by
                rw [htK_sq]; dsimp [c]; rw [hcQ_eq, map_add]; norm_num
              linear_combination ((c - (2 - tK) * s) * h1 + (2 - tK) ^ 2 * hs - c * hcl) / 4
            have htK0 : tK ≠ 0 := by
              intro ht0; rw [ht0] at htK_sq
              exact hlam0 ((algebraMap ℚ K).injective (by simpa using htK_sq.symm))
            exact mul_ne_zero hc0 htK0 h2
          have hnorm_eq : (c / 2) ^ 2 - c * ((2 - tK) / 2) ^ 2 =
              algebraMap ℚ K (cQ * (2 : ℚ) ^ (2 * r)) * i := by
            have hcl : c - tK ^ 2 = 4 := by
              rw [htK_sq]; dsimp [c]; rw [hcQ_eq, map_add]; norm_num
            have htK_def : tK = i * algebraMap ℚ K ((2 : ℚ) ^ (2 * r)) := by
              dsimp [tK]; rw [hr2]
            have hrhs : algebraMap ℚ K (cQ * (2 : ℚ) ^ (2 * r)) * i = c * tK := by
              dsimp [c]; rw [map_mul, htK_def]; ring
            rw [hrhs]
            linear_combination (c / 4) * hcl
          have hN_nsq : ¬ ∃ z ∈ F, z ^ 2 = (c / 2) ^ 2 - c * ((2 - tK) / 2) ^ 2 := by
            rw [hnorm_eq, i_mul_rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · apply not_two_mul_sq_four_sub_four_pow r
              refine ⟨q' / (2 : ℚ) ^ r, Or.inl ?_⟩
              have h2r : (2 : ℚ) ^ (2 * r) = ((2 : ℚ) ^ r) ^ 2 := by
                rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
              have h22r0 : (2 : ℚ) ^ (2 * r) ≠ 0 := zpow_ne_zero _ (by norm_num)
              have hc4r : (4 : ℚ) - (2 : ℚ) ^ (4 * r) = cQ := by
                rw [hcQ_val]; congr 2; omega
              rw [hc4r, div_pow, ← h2r]
              field_simp [h22r0]; linarith
            · apply not_two_mul_sq_four_sub_four_pow r
              refine ⟨q' / (2 : ℚ) ^ r, Or.inr ?_⟩
              have h2r : (2 : ℚ) ^ (2 * r) = ((2 : ℚ) ^ r) ^ 2 := by
                rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
              have h22r0 : (2 : ℚ) ^ (2 * r) ≠ 0 := zpow_ne_zero _ (by norm_num)
              have hc4r : (4 : ℚ) - (2 : ℚ) ^ (4 * r) = cQ := by
                rw [hcQ_val]; congr 2; omega
              rw [hc4r, div_pow, ← h2r]
              field_simp [h22r0]; linarith
          have hdN_nsq : ¬ ∃ z ∈ F, z ^ 2 = c * ((c / 2) ^ 2 - c * ((2 - tK) / 2) ^ 2) := by
            rw [hnorm_eq, show c * (algebraMap ℚ K (cQ * (2 : ℚ) ^ (2 * r)) * i) =
                algebraMap ℚ K (cQ ^ 2 * (2 : ℚ) ^ (2 * r)) * i by
                dsimp [c]; simp only [map_mul, map_pow]; ring,
              i_mul_rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · have h2r : (2 : ℚ) ^ (2 * r) = ((2 : ℚ) ^ r) ^ 2 := by
                rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
              have hden0 : cQ * (2 : ℚ) ^ r ≠ 0 := mul_ne_zero hcQ0 (zpow_ne_zero r (by norm_num))
              have h1 : ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = ((cQ * (2 : ℚ) ^ r) / q') ^ 2 := by
                have hq'0 : q' ≠ 0 := by
                  intro h0; subst h0
                  have : cQ ^ 2 * (2 : ℚ) ^ (2 * r) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcQ0) (zpow_ne_zero _ (by norm_num))
                  apply this; linarith
                rw [Nat.cast_one, div_one, Nat.cast_ofNat, div_pow, mul_pow, ← h2r]
                field_simp [hq'0]; linarith
              have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h1)
              rw [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one, Finsupp.zero_apply] at hev
              exact Nat.not_even_one hev
            · have h2r : (2 : ℚ) ^ (2 * r) = ((2 : ℚ) ^ r) ^ 2 := by
                rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
              have hpos : (0 : ℚ) < cQ ^ 2 * (2 : ℚ) ^ (2 * r) := by
                rw [h2r]; exact mul_pos (sq_pos_of_ne_zero hcQ0) (sq_pos_of_ne_zero (zpow_ne_zero r (by norm_num)))
              linarith [sq_nonneg q']
          have haF : c / 2 ∈ F := F.div_mem (hmemF cQ) (two_mem F)
          have hbF : (2 - tK) / 2 ∈ F :=
            F.div_mem (F.sub_mem (two_mem F) (F.mul_mem hiF (hmemF _))) (two_mem F)
          obtain ⟨r', s', hri, hsi, hne⟩ :=
            galois_noncomm_quad hi (hmemF cQ) hc_nsq hs haF hbF hu₁_eq hu₁0 hN_nsq hdN_nsq
          exact hne (EModel_R0_u1_comm hc0 hc4 he_sum he_prod hs hu₁ hcomm r' s' hri hsi)
        · -- km = 2*r + 1 ODD (r ≠ 0 since km ≠ 1): Mech 3 on R1 (z^2 = u, u^2 = e1*(e1 - e2))
          exfalso
          have hr0 : r ≠ 0 := by intro h0; apply hkm1; omega
          obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e₁ * (e₁ - e₂)) (by norm_num : 0 < 2)
          obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
          have hu_eq : u ^ 2 = (c * tK ^ 2 / 2) + (-(c * tK / 2)) * s := by
            rw [hu]; dsimp [e₁, e₂]; linear_combination (tK ^ 2 / 2) * hs
          let aK : K := c * tK ^ 2 / 2
          let bK : K := -(c * tK / 2)
          let γK : K := i * c * tK
          have htKF : tK ∈ F := F.mul_mem hiF (hmemF _)
          have haKF : aK ∈ F := F.div_mem (F.mul_mem (hmemF cQ) (sq_mem F htKF)) (two_mem F)
          have hbKF : bK ∈ F := F.neg_mem (F.div_mem (F.mul_mem (hmemF cQ) htKF) (two_mem F))
          have hγKF : γK ∈ F := F.mul_mem (F.mul_mem hiF (hmemF cQ)) htKF
          have hγK0 : γK ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero ?_ hc0) ?_
            · intro h0; rw [h0] at hi; norm_num at hi
            · intro ht0; rw [ht0] at htK_sq
              exact hlam0 ((algebraMap ℚ K).injective (by simpa using htK_sq.symm))
          have hnormK : aK ^ 2 - c * bK ^ 2 = γK ^ 2 := by
            dsimp [aK, bK, γK]
            have hcl : c - tK ^ 2 = 4 := by
              rw [htK_sq]; dsimp [c]; rw [hcQ_eq, map_add]; norm_num
            linear_combination -(c ^ 2 * tK ^ 2 / 4) * hcl - (c ^ 2 * tK ^ 2) * hi
          set tQ : ℚ := (2 : ℚ) ^ (2 * r + 1)
          have htK_val : tK = i * algebraMap ℚ K tQ := rfl
          have hcQ_fac : cQ = -(tQ - 2) * (tQ + 2) := by
            rw [hcQ_val]; dsimp [tQ]
            have : (2 : ℚ) ^ (2 * (2 * r + 1)) = ((2 : ℚ) ^ (2 * r + 1)) ^ 2 := by
              rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
            rw [this]; ring
          have htQ_pm : ∀ eps : Bool, tQ + (if eps then 2 else -2) ≠ 0 := by
            intro eps h0
            cases eps
            · simp only [Bool.false_eq_true, ↓reduceIte] at h0
              have : (2 : ℚ) ^ (2 * r + 1) = (2 : ℚ) ^ (1 : ℤ) := by dsimp [tQ] at h0; linarith
              have := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) this
              omega
            · simp only [↓reduceIte] at h0
              have : (0 : ℚ) < (2 : ℚ) ^ (2 * r + 1) := zpow_pos (by norm_num) _
              dsimp [tQ] at h0; linarith
          have h1 : ¬ ∃ v ∈ F, v ^ 2 = 2 * (aK + γK) := by
            have heq : 2 * (aK + γK) = algebraMap ℚ K ((tQ + 2) ^ 2 * (tQ * (tQ - 2))) := by
              dsimp [aK, γK, c]; rw [htK_val, hcQ_fac]
              simp only [map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat]
              linear_combination -(algebraMap ℚ K tQ - 2) * (algebraMap ℚ K tQ + 2) ^ 2 *
                algebraMap ℚ K tQ * hi
            rw [heq, rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · apply odd_m_not_pm_sq_mul_sub_add_two hr0 false
              refine ⟨q' / (tQ + 2), Or.inl ?_⟩
              have hne : tQ + 2 ≠ 0 := by simpa using htQ_pm true
              change tQ * (tQ + (if false then 2 else -2)) = (q' / (tQ + 2)) ^ 2
              simp only [Bool.false_eq_true, ↓reduceIte, div_pow]; field_simp [hne]; linarith
            · apply odd_m_not_pm_sq_mul_sub_add_two hr0 false
              refine ⟨q' / (tQ + 2), Or.inr ?_⟩
              have hne : tQ + 2 ≠ 0 := by simpa using htQ_pm true
              change tQ * (tQ + (if false then 2 else -2)) = -((q' / (tQ + 2)) ^ 2)
              simp only [Bool.false_eq_true, ↓reduceIte, div_pow]; field_simp [hne]; linarith
          have h2 : ¬ ∃ v ∈ F, v ^ 2 = 2 * (aK - γK) := by
            have heq : 2 * (aK - γK) = algebraMap ℚ K ((tQ - 2) ^ 2 * (tQ * (tQ + 2))) := by
              dsimp [aK, γK, c]; rw [htK_val, hcQ_fac]
              simp only [map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat]
              linear_combination -(algebraMap ℚ K tQ - 2) ^ 2 * (algebraMap ℚ K tQ + 2) *
                algebraMap ℚ K tQ * hi
            rw [heq, rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · apply odd_m_not_pm_sq_mul_sub_add_two hr0 true
              refine ⟨q' / (tQ - 2), Or.inl ?_⟩
              have hne : tQ - 2 ≠ 0 := by simpa [sub_eq_add_neg] using htQ_pm false
              change tQ * (tQ + (if true then 2 else -2)) = (q' / (tQ - 2)) ^ 2
              rw [if_pos rfl, div_pow]; field_simp [hne]; linarith
            · apply odd_m_not_pm_sq_mul_sub_add_two hr0 true
              refine ⟨q' / (tQ - 2), Or.inr ?_⟩
              have hne : tQ - 2 ≠ 0 := by simpa [sub_eq_add_neg] using htQ_pm false
              change tQ * (tQ + (if true then 2 else -2)) = -((q' / (tQ - 2)) ^ 2)
              rw [if_pos rfl, div_pow]; field_simp [hne]; linarith
          have htQ0 : tQ ≠ 0 := zpow_ne_zero _ (by norm_num)
          have h3 : ¬ ∃ v ∈ F, v ^ 2 = 2 * γK * (aK + γK) := by
            have heq : 2 * γK * (aK + γK) = algebraMap ℚ K ((cQ * tQ) ^ 2 * (tQ + 2)) := by
              dsimp [aK, γK, c]; rw [htK_val]
              simp only [map_mul, map_pow, map_add, map_ofNat]
              linear_combination algebraMap ℚ K cQ ^ 2 * algebraMap ℚ K tQ ^ 2 *
                (algebraMap ℚ K tQ + 2) * (i ^ 2 - 1) * hi
            rw [heq, rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · apply odd_m_not_pm_sq_sub_add_two hr0 true
              refine ⟨q' / (cQ * tQ), Or.inl ?_⟩
              change tQ + (if true then 2 else -2) = (q' / (cQ * tQ)) ^ 2
              rw [if_pos rfl, div_pow]; field_simp [hcQ0, htQ0]; linarith
            · apply odd_m_not_pm_sq_sub_add_two hr0 true
              refine ⟨q' / (cQ * tQ), Or.inr ?_⟩
              change tQ + (if true then 2 else -2) = -((q' / (cQ * tQ)) ^ 2)
              rw [if_pos rfl, div_pow]; field_simp [hcQ0, htQ0]; linarith
          have h4 : ¬ ∃ v ∈ F, v ^ 2 = 2 * γK * (aK - γK) := by
            have heq : 2 * γK * (aK - γK) = algebraMap ℚ K ((cQ * tQ) ^ 2 * (tQ - 2)) := by
              dsimp [aK, γK, c]; rw [htK_val]
              simp only [map_mul, map_pow, map_sub, map_ofNat]
              linear_combination algebraMap ℚ K cQ ^ 2 * algebraMap ℚ K tQ ^ 2 *
                (algebraMap ℚ K tQ - 2) * (i ^ 2 - 1) * hi
            rw [heq, rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · apply odd_m_not_pm_sq_sub_add_two hr0 false
              refine ⟨q' / (cQ * tQ), Or.inl ?_⟩
              change tQ + (if false then 2 else -2) = (q' / (cQ * tQ)) ^ 2
              simp only [Bool.false_eq_true, ↓reduceIte, div_pow]; field_simp [hcQ0, htQ0]; linarith
            · apply odd_m_not_pm_sq_sub_add_two hr0 false
              refine ⟨q' / (cQ * tQ), Or.inr ?_⟩
              change tQ + (if false then 2 else -2) = -((q' / (cQ * tQ)) ^ 2)
              simp only [Bool.false_eq_true, ↓reduceIte, div_pow]; field_simp [hcQ0, htQ0]; linarith
          obtain ⟨τ, σ, hτi, hσi, hne⟩ :=
            galois_noncomm_quartic hi (hmemF cQ) hc_nsq hs haKF hbKF hγKF hγK0 hnormK hu_eq hz h1 h2 h3 h4
          exact hne (EModel_R1_u1_comm hc0 hc4 he_sum he_prod hu hz hcomm τ σ hτi hσi)
      · -- lam = + 2^(2*km): Mech 3 on R1 (works for ALL km : ℤ uniformly!)
        exfalso
        simp only [↓reduceIte, one_mul] at hlam_dyad
        have hcQ_val : cQ = 4 + (2 : ℚ) ^ (2 * km) := by linarith [hcQ_eq, hlam_dyad]
        have hc_nsq : ¬ ∃ v ∈ F, v ^ 2 = c := by
          rw [rat_isSq_in_Qi_iff hi cQ, hcQ_val]
          exact not_pm_sq_four_add_even_pow km
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
        let tQ : ℚ := (2 : ℚ) ^ km
        let tK : K := algebraMap ℚ K tQ
        have htQ0 : tQ ≠ 0 := zpow_ne_zero km (by norm_num)
        have htK_sq : tK ^ 2 = algebraMap ℚ K lam := by
          dsimp [tK, tQ]
          rw [← map_pow, hlam_dyad]
          congr 1; rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
        let e₁ : K := (-c + tK * s) / 2
        let e₂ : K := (-c - tK * s) / 2
        have he_sum : e₁ + e₂ = -c := by dsimp [e₁, e₂]; ring
        have he_prod : e₁ * e₂ = c := by
          dsimp [e₁, e₂]
          have hcl : c - algebraMap ℚ K lam = 4 := by
            dsimp [c]; rw [hcQ_eq, map_add]; norm_num
          linear_combination -(s ^ 2 / 4) * htK_sq - (algebraMap ℚ K lam / 4) * hs + (c / 4) * hcl
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e₁ * (e₁ - e₂)) (by norm_num : 0 < 2)
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
        have hu_eq : u ^ 2 = (c * tK ^ 2 / 2) + (-(c * tK / 2)) * s := by
          rw [hu]; dsimp [e₁, e₂]; linear_combination (tK ^ 2 / 2) * hs
        let aK : K := c * tK ^ 2 / 2
        let bK : K := -(c * tK / 2)
        let γK : K := i * c * tK
        have htKF : tK ∈ F := hmemF tQ
        have haKF : aK ∈ F := F.div_mem (F.mul_mem (hmemF cQ) (sq_mem F htKF)) (two_mem F)
        have hbKF : bK ∈ F := F.neg_mem (F.div_mem (F.mul_mem (hmemF cQ) htKF) (two_mem F))
        have hγKF : γK ∈ F := F.mul_mem (F.mul_mem hiF (hmemF cQ)) htKF
        have hγK0 : γK ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ hc0) ?_
          · intro h0; rw [h0] at hi; norm_num at hi
          · intro ht0; exact htQ0 ((algebraMap ℚ K).injective (by simpa [tK] using ht0))
        have hnormK : aK ^ 2 - c * bK ^ 2 = γK ^ 2 := by
          dsimp [aK, bK, γK]
          have hcl : c - tK ^ 2 = 4 := by
            rw [htK_sq]; dsimp [c]; rw [hcQ_eq, map_add]; norm_num
          linear_combination -(c ^ 2 * tK ^ 2 / 4) * hcl - (c ^ 2 * tK ^ 2) * hi
        have hcQ_tQ : tQ ^ 2 + 4 = cQ := by
          rw [hcQ_val]; dsimp [tQ]
          have : ((2 : ℚ) ^ km) ^ 2 = (2 : ℚ) ^ (2 * km) := by
            rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
          linarith
        have h_cQ_not_sq : ¬ ∃ q' : ℚ, cQ = q' ^ 2 := by
          rintro ⟨q', hq'⟩
          exact not_pm_sq_four_add_even_pow km ⟨q', Or.inl (by linarith [hcQ_val])⟩
        have h1 : ¬ ∃ v ∈ F, v ^ 2 = 2 * (aK + γK) := by
          have heq : 2 * (aK + γK) = algebraMap ℚ K (cQ * tQ ^ 2) + algebraMap ℚ K (2 * cQ * tQ) * i := by
            dsimp [aK, γK, c, tK]; simp only [map_mul, map_pow, map_ofNat]; ring
          rw [heq]
          intro hsq
          obtain ⟨q', hq'⟩ := norm_sq_of_isSq_in_Qi hi hsq
          apply h_cQ_not_sq
          refine ⟨q' / (cQ * tQ), ?_⟩
          rw [div_pow, ← hq']
          field_simp [hcQ0, htQ0]
          linear_combination -hcQ_tQ
        have h2 : ¬ ∃ v ∈ F, v ^ 2 = 2 * (aK - γK) := by
          have heq : 2 * (aK - γK) = algebraMap ℚ K (cQ * tQ ^ 2) + algebraMap ℚ K (-(2 * cQ * tQ)) * i := by
            dsimp [aK, γK, c, tK]; simp only [map_mul, map_pow, map_neg, map_ofNat]; ring
          rw [heq]
          intro hsq
          obtain ⟨q', hq'⟩ := norm_sq_of_isSq_in_Qi hi hsq
          apply h_cQ_not_sq
          refine ⟨q' / (cQ * tQ), ?_⟩
          rw [div_pow, ← hq']
          field_simp [hcQ0, htQ0]
          linear_combination -hcQ_tQ
        have h3 : ¬ ∃ v ∈ F, v ^ 2 = 2 * γK * (aK + γK) := by
          have heq : 2 * γK * (aK + γK) =
              algebraMap ℚ K (-(2 * cQ ^ 2 * tQ ^ 2)) + algebraMap ℚ K (cQ ^ 2 * tQ ^ 3) * i := by
            dsimp [aK, γK, c, tK]; simp only [map_mul, map_pow, map_neg, map_ofNat]
            linear_combination (2 * algebraMap ℚ K cQ ^ 2 * algebraMap ℚ K tQ ^ 2) * hi
          rw [heq]
          intro hsq
          obtain ⟨q', hq'⟩ := norm_sq_of_isSq_in_Qi hi hsq
          apply h_cQ_not_sq
          refine ⟨q' / (cQ ^ 2 * tQ ^ 2), ?_⟩
          rw [div_pow, ← hq']
          field_simp [hcQ0, htQ0]
          linear_combination -hcQ_tQ
        have h4 : ¬ ∃ v ∈ F, v ^ 2 = 2 * γK * (aK - γK) := by
          have heq : 2 * γK * (aK - γK) =
              algebraMap ℚ K (2 * cQ ^ 2 * tQ ^ 2) + algebraMap ℚ K (cQ ^ 2 * tQ ^ 3) * i := by
            dsimp [aK, γK, c, tK]; simp only [map_mul, map_pow, map_ofNat]
            linear_combination -(2 * algebraMap ℚ K cQ ^ 2 * algebraMap ℚ K tQ ^ 2) * hi
          rw [heq]
          intro hsq
          obtain ⟨q', hq'⟩ := norm_sq_of_isSq_in_Qi hi hsq
          apply h_cQ_not_sq
          refine ⟨q' / (cQ ^ 2 * tQ ^ 2), ?_⟩
          rw [div_pow, ← hq']
          field_simp [hcQ0, htQ0]
          linear_combination -hcQ_tQ
        obtain ⟨τ, σ, hτi, hσi, hne⟩ :=
          galois_noncomm_quartic hi (hmemF cQ) hc_nsq hs haKF hbKF hγKF hγK0 hnormK hu_eq hz h1 h2 h3 h4
        exact hne (EModel_R1_u1_comm hc0 hc4 he_sum he_prod hu hz hcomm τ σ hτi hσi)
    · -- ODD k = 2 * km + 1
      by_cases hc_sq : ∃ q' : ℚ, cQ = q' ^ 2 ∨ cQ = -(q' ^ 2)
      · obtain ⟨q', hq'⟩ := hc_sq
        have hq'' : (4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1) = q' ^ 2 ∨
            (4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1) = -(q' ^ 2) := by
          simpa [hcQ_eq, hlam_dyad, add_comm] using hq'
        rcases odd_k_c_pm_sq hq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · -- lam = 32 -> j = 287496!
          right
          have hlam32 : lam = 32 := by rw [hlam_dyad]; norm_num
          change E.j = 287496
          rw [hj_eq]
          change 256 * (lam + 1) ^ 3 / lam = 287496
          rw [hlam32]; norm_num
        · -- lam = -8 (cQ = -4): Mech 4 on R0!
          exfalso
          have hlam_m8 : lam = -8 := by rw [hlam_dyad]; norm_num
          have hcQ_m4 : cQ = -4 := by linarith [hcQ_eq, hlam_m8]
          have hc_m4 : c = -4 := by dsimp [c]; rw [hcQ_m4]; norm_num
          obtain ⟨s2, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 2)
          have h2_nsq : ¬ ∃ v ∈ F, v ^ 2 = (2 : K) := by
            have h2K : (2 : K) = algebraMap ℚ K 2 := by norm_num
            rw [h2K, rat_isSq_in_Qi_iff hi 2]
            rintro ⟨q₂, hq₂ | hq₂⟩
            · have h21 : ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; exact hq₂
              have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h21)
              rw [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one, Finsupp.zero_apply] at hev
              exact Nat.not_even_one hev
            · linarith [sq_nonneg q₂]
          let e₁ : K := 2 + 2 * s2
          let e₂ : K := 2 - 2 * s2
          have he_sum : e₁ + e₂ = -c := by dsimp [e₁, e₂]; rw [hc_m4]; ring
          have he_prod : e₁ * e₂ = c := by dsimp [e₁, e₂]; rw [hc_m4]; linear_combination -4 * hs2
          let s0 : K := 2 * i
          have hs0 : s0 ^ 2 = c := by dsimp [s0]; rw [hc_m4]; linear_combination 4 * hi
          obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_pow_nat_eq (s0 - e₁) (by norm_num : 0 < 2)
          have hu₁_eq : u₁ ^ 2 = (-2 + 2 * i) + (-2) * s2 := by
            rw [hu₁]; dsimp [s0, e₁]; ring
          have hu₁0 : u₁ ≠ 0 := by
            intro h0
            have h1 : (-2 + 2 * i) + (-2) * s2 = 0 := by rw [← hu₁_eq, h0]; ring
            have : (s2 : K) = -1 + i := by linear_combination -h1 / 2
            exact h2_nsq ⟨-1 + i, F.add_mem (F.neg_mem F.one_mem) hiF, by rw [← this, hs2]⟩
          have hN_eq : (-2 + 2 * i) ^ 2 - 2 * (-2 : K) ^ 2 =
              algebraMap ℚ K (-8) + algebraMap ℚ K (-8) * i := by
            simp only [map_neg, map_ofNat]; linear_combination 4 * hi
          have hN_nsq : ¬ ∃ v ∈ F, v ^ 2 = (-2 + 2 * i) ^ 2 - 2 * (-2 : K) ^ 2 := by
            rw [hN_eq]; intro hsq
            obtain ⟨q₂, hq₂⟩ := norm_sq_of_isSq_in_Qi hi hsq
            have h128 : ((128 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; linarith
            have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h128)
            have h128f : (128 : ℕ).factorization 2 = 7 := by
              rw [show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                  smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
            rw [h128f, Nat.factorization_one, Finsupp.zero_apply, add_zero, Nat.even_iff] at hev
            omega
          have hdN_nsq : ¬ ∃ v ∈ F, v ^ 2 = 2 * ((-2 + 2 * i) ^ 2 - 2 * (-2 : K) ^ 2) := by
            rw [hN_eq, show (2 : K) * (algebraMap ℚ K (-8) + algebraMap ℚ K (-8) * i) =
                algebraMap ℚ K (-16) + algebraMap ℚ K (-16) * i by
                simp only [map_neg, map_ofNat]; ring]
            intro hsq
            obtain ⟨q₂, hq₂⟩ := norm_sq_of_isSq_in_Qi hi hsq
            have h512 : ((512 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; linarith
            have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h512)
            have h512f : (512 : ℕ).factorization 2 = 9 := by
              rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                  smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
            rw [h512f, Nat.factorization_one, Finsupp.zero_apply, add_zero, Nat.even_iff] at hev
            omega
          have haF : (-2 + 2 * i : K) ∈ F :=
            F.add_mem (F.neg_mem (two_mem F)) (F.mul_mem (two_mem F) hiF)
          have hbF : (-2 : K) ∈ F := F.neg_mem (two_mem F)
          obtain ⟨r', s', hri, hsi, hne⟩ :=
            galois_noncomm_quad hi (two_mem F) h2_nsq hs2 haF hbF hu₁_eq hu₁0 hN_nsq hdN_nsq
          exact hne (EModel_R0_u1_comm hc0 hc4 he_sum he_prod hs0 hu₁ hcomm r' s' hri hsi)
      · by_cases hD_sq : ∃ q' : ℚ, lam * cQ = q' ^ 2 ∨ lam * cQ = -(q' ^ 2)
        · obtain ⟨q', hq'⟩ := hD_sq
          have hq'' : ((if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1)) *
                ((4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1)) = q' ^ 2 ∨
              ((if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1)) *
                ((4 : ℚ) + (if sgn then 1 else -1) * (2 : ℚ) ^ (2 * km + 1)) = -(q' ^ 2) := by
            simpa [hcQ_eq, hlam_dyad, add_comm] using hq'
          rcases odd_k_D_pm_sq hq'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- lam = 1/2 -> j = 1728!
            left
            have hlam_half : lam = 1 / 2 := by rw [hlam_dyad]; norm_num
            rw [hj_eq]
            change 256 * (lam + 1) ^ 3 / lam = 1728
            rw [hlam_half]; norm_num
          · -- lam = -2 (cQ = 2): Mech 4 on R0!
            exfalso
            have hlam_m2 : lam = -2 := by rw [hlam_dyad]; norm_num
            have hcQ_2 : cQ = 2 := by linarith [hcQ_eq, hlam_m2]
            have hc_2 : c = 2 := by dsimp [c]; rw [hcQ_2]; norm_num
            obtain ⟨s2, hs2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 2)
            have h2_nsq : ¬ ∃ v ∈ F, v ^ 2 = (2 : K) := by
              have h2K : (2 : K) = algebraMap ℚ K 2 := by norm_num
              rw [h2K, rat_isSq_in_Qi_iff hi 2]
              rintro ⟨q₂, hq₂ | hq₂⟩
              · have h21 : ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; exact hq₂
                have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h21)
                rw [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_one, Finsupp.zero_apply] at hev
                exact Nat.not_even_one hev
              · linarith [sq_nonneg q₂]
            let e₁ : K := -1 + i
            let e₂ : K := -1 - i
            have he_sum : e₁ + e₂ = -c := by dsimp [e₁, e₂]; rw [hc_2]; ring
            have he_prod : e₁ * e₂ = c := by dsimp [e₁, e₂]; rw [hc_2]; linear_combination -hi
            have hs0 : s2 ^ 2 = c := by rw [hc_2]; exact hs2
            obtain ⟨u₁, hu₁⟩ := IsAlgClosed.exists_pow_nat_eq (s2 - e₁) (by norm_num : 0 < 2)
            have hu₁_eq : u₁ ^ 2 = (1 - i) + 1 * s2 := by
              rw [hu₁]; dsimp [e₁]; ring
            have hu₁0 : u₁ ≠ 0 := by
              intro h0
              have h1 : (1 - i) + 1 * s2 = 0 := by rw [← hu₁_eq, h0]; ring
              have : s2 = -1 + i := by linear_combination h1
              exact h2_nsq ⟨-1 + i, F.add_mem (F.neg_mem F.one_mem) hiF, by rw [← this, hs2]⟩
            have hN_eq : (1 - i) ^ 2 - 2 * (1 : K) ^ 2 =
                algebraMap ℚ K (-2) + algebraMap ℚ K (-2) * i := by
              simp only [map_neg, map_ofNat]; linear_combination hi
            have hN_nsq : ¬ ∃ v ∈ F, v ^ 2 = (1 - i) ^ 2 - 2 * (1 : K) ^ 2 := by
              rw [hN_eq]; intro hsq
              obtain ⟨q₂, hq₂⟩ := norm_sq_of_isSq_in_Qi hi hsq
              have h8 : ((8 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; linarith
              have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h8)
              have h8f : (8 : ℕ).factorization 2 = 3 := by
                rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                    smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
              rw [h8f, Nat.factorization_one, Finsupp.zero_apply, add_zero, Nat.even_iff] at hev
              omega
            have hdN_nsq : ¬ ∃ v ∈ F, v ^ 2 = 2 * ((1 - i) ^ 2 - 2 * (1 : K) ^ 2) := by
              rw [hN_eq, show (2 : K) * (algebraMap ℚ K (-2) + algebraMap ℚ K (-2) * i) =
                  algebraMap ℚ K (-4) + algebraMap ℚ K (-4) * i by
                  simp only [map_neg, map_ofNat]; ring]
              intro hsq
              obtain ⟨q₂, hq₂⟩ := norm_sq_of_isSq_in_Qi hi hsq
              have h32 : ((32 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = q₂ ^ 2 := by norm_num; linarith
              have hev := even_val2_of_eq_pm_sq (by norm_num) (by norm_num) (Or.inl h32)
              have h32f : (32 : ℕ).factorization 2 = 5 := by
                rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.factorization_pow, Finsupp.smul_apply,
                    smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one]
              rw [h32f, Nat.factorization_one, Finsupp.zero_apply, add_zero, Nat.even_iff] at hev
              omega
            have haF : (1 - i : K) ∈ F := F.sub_mem F.one_mem hiF
            obtain ⟨r', s', hri, hsi, hne⟩ :=
              galois_noncomm_quad hi (two_mem F) h2_nsq hs2 haF F.one_mem hu₁_eq hu₁0 hN_nsq hdN_nsq
            exact hne (EModel_R0_u1_comm hc0 hc4 he_sum he_prod hs0 hu₁ hcomm r' s' hri hsi)
        · -- Generic odd k: Mech 1 on Q0 (w^2 = c + 2*s)!
          exfalso
          have hc_nsq : ¬ ∃ v ∈ F, v ^ 2 = c := by
            rw [rat_isSq_in_Qi_iff hi cQ]; exact hc_sq
          obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c + 2 * s) (by norm_num : 0 < 2)
          have hw0 : w ≠ 0 := by
            intro h0
            have hc2s : c + 2 * s = 0 := by rw [← hw, h0]; ring
            have : c * (c - 4) = 0 := by linear_combination (c - 2 * s) * hc2s + 4 * hs
            exact mul_ne_zero hc0 hc4 this
          have hN_eq : c ^ 2 - c * (2 : K) ^ 2 = algebraMap ℚ K (lam * cQ) := by
            dsimp [c]; rw [map_mul, hcQ_eq, map_add]; norm_num; ring
          have hN_nsq : ¬ ∃ v ∈ F, v ^ 2 = c ^ 2 - c * (2 : K) ^ 2 := by
            rw [hN_eq, rat_isSq_in_Qi_iff hi]; exact hD_sq
          have hdN_nsq : ¬ ∃ v ∈ F, v ^ 2 = c * (c ^ 2 - c * (2 : K) ^ 2) := by
            rw [hN_eq, show c * algebraMap ℚ K (lam * cQ) = algebraMap ℚ K (lam * cQ ^ 2) by
                dsimp [c]; simp only [map_mul, map_pow]; ring,
              rat_isSq_in_Qi_iff hi]
            rintro ⟨q', hq' | hq'⟩
            · have hlam_sq : lam = (q' / cQ) ^ 2 := by
                rw [div_pow]; field_simp [hcQ0]; linarith
              -- lam = ± 2^(2*km + 1) cannot be a rational square (odd 2-valuation!)
              have hpos_lam : (0 : ℚ) < lam := by
                rw [hlam_sq]; exact sq_pos_of_ne_zero (fun h0 => hlam0 (by rw [hlam_sq, h0]; ring))
              have hsgn : sgn = true := by
                cases sgn
                · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hlam_dyad
                  have : (0 : ℚ) < (2 : ℚ) ^ (2 * km + 1) := zpow_pos (by norm_num) _
                  linarith
                · rfl
              subst hsgn
              simp only [↓reduceIte, one_mul] at hlam_dyad
              by_cases hkm0 : 0 ≤ km
              · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hkm0
                have h2eq : ((2 ^ (2 * r + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = (q' / cQ) ^ 2 := by
                  rw [Nat.cast_one, div_one, ← hlam_sq, hlam_dyad,
                      show (2 : ℤ) * (r : ℤ) + 1 = ((2 * r + 1 : ℕ) : ℤ) by omega, zpow_natCast]
                  push_cast; rfl
                obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by norm_num)
                  (Nat.coprime_one_right _) (Or.inl h2eq)
                exact not_sq_two_pow_odd r ⟨u, hu⟩
              · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -km - 1 by omega)
                have h2eq : ((1 : ℕ) : ℚ) / ((2 ^ (2 * r + 1) : ℕ) : ℚ) = (q' / cQ) ^ 2 := by
                  rw [← hlam_sq, hlam_dyad,
                      show (2 : ℤ) * km + 1 = -((2 * r + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
                  push_cast; ring
                obtain ⟨_, v, _, hv⟩ := rat_sq_nat_coprime (by norm_num) (by positivity)
                  (Nat.coprime_one_left _) (Or.inl h2eq)
                exact not_sq_two_pow_odd r ⟨v, hv⟩
            · have hlam_sq : lam = -((q' / cQ) ^ 2) := by
                rw [div_pow]; field_simp [hcQ0]; linarith
              have hneg_lam : lam < 0 := by
                rw [hlam_sq]
                have : (0 : ℚ) < (q' / cQ) ^ 2 :=
                  sq_pos_of_ne_zero (fun h0 => hlam0 (by rw [hlam_sq, h0]; ring))
                linarith
              have hsgn : sgn = false := by
                cases sgn
                · rfl
                · simp only [↓reduceIte, one_mul] at hlam_dyad
                  have : (0 : ℚ) < (2 : ℚ) ^ (2 * km + 1) := zpow_pos (by norm_num) _
                  linarith
              subst hsgn
              simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hlam_dyad
              by_cases hkm0 : 0 ≤ km
              · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hkm0
                have h2eq : ((2 ^ (2 * r + 1) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) = (q' / cQ) ^ 2 := by
                  rw [Nat.cast_one, div_one]
                  push_cast
                  rw [show (2 : ℚ) ^ (2 * r + 1) = -lam by
                      rw [hlam_dyad, show (2 : ℤ) * (r : ℤ) + 1 = ((2 * r + 1 : ℕ) : ℤ) by omega,
                          zpow_natCast]; ring]
                  linarith [hlam_sq]
                obtain ⟨u, _, hu, _⟩ := rat_sq_nat_coprime (by positivity) (by norm_num)
                  (Nat.coprime_one_right _) (Or.inl h2eq)
                exact not_sq_two_pow_odd r ⟨u, hu⟩
              · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -km - 1 by omega)
                have h2eq : ((1 : ℕ) : ℚ) / ((2 ^ (2 * r + 1) : ℕ) : ℚ) = (q' / cQ) ^ 2 := by
                  have h1 : -lam = ((2 : ℚ) ^ (2 * r + 1))⁻¹ := by
                    rw [hlam_dyad, show (2 : ℤ) * km + 1 = -((2 * r + 1 : ℕ) : ℤ) by omega,
                        zpow_neg, zpow_natCast]; ring
                  push_cast; rw [one_div, ← h1]; linarith [hlam_sq]
                obtain ⟨_, v, _, hv⟩ := rat_sq_nat_coprime (by norm_num) (by positivity)
                  (Nat.coprime_one_left _) (Or.inl h2eq)
                exact not_sq_two_pow_odd r ⟨v, hv⟩
          obtain ⟨r', s', hri, hsi, hne⟩ :=
            galois_noncomm_quad hi (hmemF cQ) hc_nsq hs (hmemF cQ) (two_mem F) hw hw0 hN_nsq hdN_nsq
          exact hne (EModel_Q0_comm hc0 hc4 hcomm hs hw r' s' hri hsi)
