import OMAReductions.R_oeis_a214618_R1
import Mathlib

/-!
# Proof of `oeis-a214618.R1.H2`

Derives the Fermat–Catalan conjecture (finitely many values `z^r = x^p + y^q`
with pairwise coprime positive `x, y, z` and `1/p + 1/q + 1/r < 1`) from the
abc conjecture at `ε = 1 / 84`, via the sharp bound `1/p + 1/q + 1/r ≤ 41/42`.
-/

private lemma sum_inv_le_41_42_sorted {p q r : ℕ}
    (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hlt : (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) < 1) :
    (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) ≤ 41 / 42 := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hq' : (0 : ℚ) < q := by exact_mod_cast lt_of_lt_of_le hp hpq
  have hr' : (0 : ℚ) < r := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hp hpq) hqr
  have hinv : ∀ {a b : ℕ}, 0 < a → a ≤ b → (1 : ℚ) / b ≤ 1 / a := fun ha hab =>
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  by_cases h1 : p = 1
  · subst h1
    have hpos : (0 : ℚ) < 1 / (q : ℚ) + 1 / (r : ℚ) := by positivity
    simp only [Nat.cast_one, div_one] at hlt; linarith
  by_cases h2 : p = 2
  · subst h2
    have hq3 : 3 ≤ q := by
      by_contra hqlt; push Not at hqlt
      have hq2 : q = 2 := by omega
      subst hq2
      have hpos : (0 : ℚ) < 1 / (r : ℚ) := by positivity
      norm_num at hlt; linarith
    by_cases hq3' : q = 3
    · subst hq3'
      have hr7 : 7 ≤ r := by
        by_contra hrlt; push Not at hrlt
        interval_cases r <;> norm_num at hlt
      linarith [hinv (by omega : 0 < 7) hr7]
    · by_cases hq4 : q = 4
      · subst hq4
        have hr5 : 5 ≤ r := by
          by_contra hrlt; push Not at hrlt
          interval_cases r <;> norm_num at hlt
        linarith [hinv (by omega : 0 < 5) hr5]
      · have hq5 : 5 ≤ q := by omega
        linarith [hinv (by omega : 0 < 5) hq5, hinv (by omega : 0 < 5) (hq5.trans hqr)]
  by_cases h3 : p = 3
  · subst h3
    by_cases hq3' : q = 3
    · subst hq3'
      have hr4 : 4 ≤ r := by
        by_contra hrlt; push Not at hrlt
        interval_cases r <;> norm_num at hlt
      linarith [hinv (by omega : 0 < 4) hr4]
    · have hq4 : 4 ≤ q := by omega
      linarith [hinv (by omega : 0 < 4) hq4, hinv (by omega : 0 < 4) (hq4.trans hqr)]
  · have hp4 : 4 ≤ p := by omega
    linarith [hinv (by omega : 0 < 4) hp4, hinv (by omega : 0 < 4) (hp4.trans hpq),
              hinv (by omega : 0 < 4) ((hp4.trans hpq).trans hqr)]

private lemma sum_inv_le_41_42 {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hlt : (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) < 1) :
    (1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ)) ≤ 41 / 42 := by
  by_cases hpq : p ≤ q
  · by_cases hqr : q ≤ r
    · exact sum_inv_le_41_42_sorted hp hpq hqr hlt
    · by_cases hpr : p ≤ r
      · have := sum_inv_le_41_42_sorted hp hpr (show r ≤ q by omega) (by linarith); linarith
      · have := sum_inv_le_41_42_sorted hr (show r ≤ p by omega) hpq (by linarith); linarith
  · by_cases hpr : p ≤ r
    · have := sum_inv_le_41_42_sorted hq (show q ≤ p by omega) hpr (by linarith); linarith
    · by_cases hqr : q ≤ r
      · have := sum_inv_le_41_42_sorted hq hqr (show r ≤ p by omega) (by linarith); linarith
      · have := sum_inv_le_41_42_sorted hr (show r ≤ q by omega) (show q ≤ p by omega) (by linarith); linarith

private lemma prod_pf_le_of_dvd {a b : ℕ} (hb : b ≠ 0)
    (hd : ∀ p ∈ a.primeFactors, p ∣ b) :
    (∏ p ∈ a.primeFactors, p) ≤ b := by
  have hsub : a.primeFactors ⊆ b.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd p hp, hb⟩
  have hle : (∏ p ∈ a.primeFactors, p) ≤ ∏ p ∈ b.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  exact hle.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.prod_primeFactors_dvd b))

theorem OMA.solution : OMA.R_oeis_a214618_R1.H2 := by
  intro habc
  obtain ⟨K, hK⟩ := habc (1 / 84) (by norm_num)
  let K0 : ℝ := max K 1
  have hK0_ge : (1 : ℝ) ≤ K0 := le_max_right _ _
  let M : ℕ := Nat.ceil (K0 ^ (83 : ℕ))
  refine (Set.finite_Iic M).subset ?_
  intro m hm
  rcases hm with ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hxy, hyz, hxz, hsum_inv, heq, rfl⟩
  have hxp : 0 < x ^ p := pow_pos hx p
  have hyq : 0 < y ^ q := pow_pos hy q
  have hzr : 0 < z ^ r := pow_pos hz r
  have hpair : ({x ^ p, y ^ q, z ^ r} : Set ℕ).Pairwise Nat.Coprime := by
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact (hxy.pow_left p).pow_right q
    · exact (hxz.pow_left p).pow_right r
    · exact (hxy.symm.pow_left q).pow_right p
    · exact (huv rfl).elim
    · exact (hyz.pow_left q).pow_right r
    · exact (hxz.symm.pow_left r).pow_right p
    · exact (hyz.symm.pow_left r).pow_right q
    · exact (huv rfl).elim
  have hrad_nat : (∏ w ∈ (x ^ p * y ^ q * z ^ r).primeFactors, w) ≤ x * y * z := by
    refine prod_pf_le_of_dvd (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hz.ne') fun w hw => ?_
    have hwp := Nat.prime_of_mem_primeFactors hw
    have hd := Nat.dvd_of_mem_primeFactors hw
    rcases hwp.dvd_mul.mp hd with h1 | h3
    · rcases hwp.dvd_mul.mp h1 with h1' | h2'
      · exact (hwp.dvd_of_dvd_pow h1').trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      · exact (hwp.dvd_of_dvd_pow h2').trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · exact (hwp.dvd_of_dvd_pow h3).trans (dvd_mul_left _ _)
  have hle_sum : (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) ≤ 41 / 42 := by
    have hq41 := sum_inv_le_41_42 hp hq hr hsum_inv
    have hr41 : ((1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) : ℚ) : ℝ) ≤ ((41 / 42 : ℚ) : ℝ) := by
      exact_mod_cast hq41
    push_cast at hr41; exact hr41
  have hm_ge1 : (1 : ℝ) ≤ ((z ^ r : ℕ) : ℝ) := by exact_mod_cast hzr
  have hm_pos : (0 : ℝ) < ((z ^ r : ℕ) : ℝ) := by positivity
  have hx_le : (x : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ)) := by
    have h1 : (x : ℝ) ^ (p : ℝ) ≤ ((z ^ r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (by omega : x ^ p ≤ z ^ r)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
    calc (x : ℝ) = ((x : ℝ) ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hy_le : (y : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (q : ℝ)) := by
    have h1 : (y : ℝ) ^ (q : ℝ) ≤ ((z ^ r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (by omega : y ^ q ≤ z ^ r)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    calc (y : ℝ) = ((y : ℝ) ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (q : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hz_le : (z : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (r : ℝ)) := by
    have h1 : (z : ℝ) ^ (r : ℝ) ≤ ((z ^ r : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast le_refl (z ^ r)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    calc (z : ℝ) = ((z : ℝ) ^ (r : ℝ)) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr_pos.ne', Real.rpow_one]
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hxyz : ((x * y * z : ℕ) : ℝ) ≤ ((z ^ r : ℕ) : ℝ) ^ (41 / 42 : ℝ) := by
    have hcast : ((x * y * z : ℕ) : ℝ) = (x : ℝ) * y * z := by push_cast; rfl
    rw [hcast]
    calc (x : ℝ) * y * z
        ≤ ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ)) * ((z ^ r : ℕ) : ℝ) ^ (1 / (q : ℝ)) *
            ((z ^ r : ℕ) : ℝ) ^ (1 / (r : ℝ)) := by
          exact mul_le_mul (mul_le_mul hx_le hy_le (by positivity) (by positivity))
            hz_le (by positivity) (by positivity)
      _ = ((z ^ r : ℕ) : ℝ) ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      _ ≤ ((z ^ r : ℕ) : ℝ) ^ (41 / 42 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 hle_sum
  have habc_lt := hK (x ^ p) (y ^ q) (z ^ r) hxp hyq hzr hpair heq
  have hrad_r : ((∏ w ∈ (x ^ p * y ^ q * z ^ r).primeFactors, w : ℕ) : ℝ) ≤
      ((z ^ r : ℕ) : ℝ) ^ (41 / 42 : ℝ) :=
    (by exact_mod_cast hrad_nat : _ ≤ ((x * y * z : ℕ) : ℝ)).trans hxyz
  have hlt_r : ((z ^ r : ℕ) : ℝ) < K0 * ((z ^ r : ℕ) : ℝ) ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by
    calc ((z ^ r : ℕ) : ℝ)
        < K * ((∏ w ∈ (x ^ p * y ^ q * z ^ r).primeFactors, w : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) := habc_lt
      _ ≤ K0 * ((∏ w ∈ (x ^ p * y ^ q * z ^ r).primeFactors, w : ℕ) : ℝ) ^ (1 + 1 / 84 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ K0 * (((z ^ r : ℕ) : ℝ) ^ (41 / 42 : ℝ)) ^ (1 + 1 / 84 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad_r (by norm_num)) (by positivity)
      _ = K0 * ((z ^ r : ℕ) : ℝ) ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by
          rw [← Real.rpow_mul (by positivity)]
  have hstep : ((z ^ r : ℕ) : ℝ) ^ (1 / 83 : ℝ) < K0 := by
    have hexp_le : (41 / 42 : ℝ) * (1 + 1 / 84) + 1 / 83 ≤ 1 := by norm_num
    have hmul : ((z ^ r : ℕ) : ℝ) ^ (1 / 83 : ℝ) *
        ((z ^ r : ℕ) : ℝ) ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) ≤ ((z ^ r : ℕ) : ℝ) := by
      rw [← Real.rpow_add hm_pos, add_comm]
      calc ((z ^ r : ℕ) : ℝ) ^ ((41 / 42 : ℝ) * (1 + 1 / 84) + 1 / 83)
          ≤ ((z ^ r : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp_le
        _ = ((z ^ r : ℕ) : ℝ) := Real.rpow_one _
    have hpos_pow : 0 < ((z ^ r : ℕ) : ℝ) ^ ((41 / 42 : ℝ) * (1 + 1 / 84)) := by positivity
    nlinarith
  have hbound : ((z ^ r : ℕ) : ℝ) ≤ K0 ^ (83 : ℕ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hstep.le (by norm_num : (0 : ℝ) ≤ 83)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num : (83 : ℝ) ≠ 0),
        Real.rpow_one] at h1
    simpa [Real.rpow_natCast] using h1
  exact_mod_cast (hbound.trans (Nat.le_ceil _))
