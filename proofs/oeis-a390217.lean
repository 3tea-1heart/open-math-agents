import OMAStatements.S_oeis_a390217
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4b85fd0737474990d43daa318e473060b764126b/proofs/oeis-a389343.lean (geometric factors and coefficient extraction)
open OMA.S_oeis_a390217 Finset PowerSeries

abbrev PS := PowerSeries ℂ

/-- Truncation of a geometric factor. -/
lemma geom (n j : ℕ) (z : ℂ) : (X : PS) ^ (n + 1) ∣
    (∑ k : Fin (n + 1), (C z * X ^ (j + 1) : PS) ^ k.val) - (1 - C z * X ^ (j + 1))⁻¹ := by
  let y : PS := C z * X ^ (j + 1)
  change _ ∣ (∑ k : Fin (n + 1), y ^ k.val) - (1 - y)⁻¹
  rw [Fin.sum_univ_eq_sum_range]
  have hc : constantCoeff (1 - y) ≠ 0 := by simp [y, pow_succ]
  have e := (eq_mul_inv_iff_mul_eq hc).2 (geom_sum_mul_neg y (n + 1))
  rw [e, sub_mul, one_mul, sub_sub_cancel_left, dvd_neg]
  apply Dvd.dvd.mul_right
  exact pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [y, pow_succ])) _

/-- Transport the product through the quotient by the truncation ideal. -/
lemma prod_dvd {ι : Type*} [Fintype ι] (r : PS) (f g : ι → PS) (h : ∀ i, r ∣ f i - g i) :
    r ∣ (∏ i, f i) - ∏ i, g i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at *
  simpa only [map_prod] using prod_congr rfl (fun i _ => h i)

noncomputable def F (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 4, ∑ k : Fin (n + 1), (C (z ^ c.val) * X ^ (j.val + 1)) ^ k.val

noncomputable def G (n : ℕ) (z : ℂ) : PS :=
  ∏ j : Fin n, ∏ c : Fin 4, (1 - C (z ^ c.val) * X ^ (j.val + 1))⁻¹

lemma coeff_eq (n : ℕ) (z : ℂ) : coeff n (F n z) = coeff n (G n z) := by
  have hd : (X : PS) ^ (n + 1) ∣ F n z - G n z :=
    prod_dvd _ _ _ fun j => prod_dvd _ _ _ fun c => geom n j.val _
  simpa only [map_sub, sub_eq_zero] using X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)

lemma expand (n : ℕ) (z : ℂ) : coeff n (F n z) =
    ∑ m : Fin n → Fin 4 → Fin (n + 1),
      if (∑ j : Fin n, ∑ c : Fin 4, (j.val + 1) * (m j c).val) = n then
        z ^ (∑ j : Fin n, ∑ c : Fin 4, c.val * (m j c).val) else 0 := by
  simp only [F, Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_pow, ← map_pow, ← pow_mul, prod_mul_distrib, ← map_prod,
    prod_pow_eq_pow_sum, coeff_C_mul_X_pow, eq_comm]

lemma fourth (q : ℂ) (hq : q ^ 2 = -1) : q ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, hq]
  norm_num

lemma periodic (q : ℂ) (hq : q ^ 4 = 1) (c : ℕ) : q ^ c = q ^ (c % 4) := by
  conv_lhs => rw [← Nat.mod_add_div c 4]
  rw [pow_add, pow_mul, hq, one_pow, mul_one]

lemma fourth_filter (c : ℕ) :
    1 + Complex.I ^ c + (-1 : ℂ) ^ c + (-Complex.I) ^ c = if c % 4 = 0 then 4 else 0 := by
  have hi := fourth Complex.I Complex.I_sq
  have hni := fourth (-Complex.I) (by simp [Complex.I_sq])
  rw [periodic Complex.I hi, periodic (-1 : ℂ) (by norm_num), periodic (-Complex.I) hni]
  have hlt : c % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases c % 4 <;> norm_num [pow_succ, Complex.I_mul_I]

lemma sign (j : ℕ) :
    (∏ c : Fin 4, (1 - C ((-1 : ℂ) ^ c.val) * (X : PS) ^ (j + 1))⁻¹) =
      ((1 - (X : PS) ^ (2 * (j + 1)))⁻¹) ^ 2 := by
  rw [Fin.prod_univ_four,Nat.mul_comm 2,pow_mul]
  norm_num
  rw [←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev]
  rw [sq ((1-((X:PS)^(j+1))^2)⁻¹),←PowerSeries.mul_inv_rev]
  congr 1
  ring

lemma quad (q : ℂ) (hq : q^2 = -1) (j : ℕ) :
    (∏ c : Fin 4, (1 - C (q ^ c.val) * (X : PS) ^ (j + 1))⁻¹) =
      (1 - (X : PS) ^ (4 * (j + 1)))⁻¹ := by
  have h : (C q : PS)^2 = -1 := by rw [← map_pow,hq,map_neg,map_one]
  have h3 : q^3 = -q := by rw [pow_succ,hq,neg_one_mul]
  rw [Fin.prod_univ_four,Nat.mul_comm 4,pow_mul]
  norm_num [hq,h3]
  rw [←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev,←PowerSeries.mul_inv_rev]
  congr 1
  let Y := (X : PS) ^ (j+1)
  change (1+C q*Y)*((1+Y)*((1-C q*Y)*(1-Y)))=1-Y^4
  linear_combination (Y^4-Y^2)*h

theorem OMA.solution : type_of% @OMA.S_oeis_a390217.main := by
  intro n
  have h : coeff n (F n 1) + coeff n (F n Complex.I) + coeff n (F n (-1)) +
      coeff n (F n (-Complex.I)) = 4*(a n:ℂ) := by
    simp only [expand,←sum_add_distrib,a,natCast_card_filter,mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> simp_all [fourth_filter]
  rw [prod_range,prod_range,prod_range,map_add,map_add,two_mul,map_add]
  simp only [coeff_eq,G,sign,quad Complex.I Complex.I_sq,quad (-Complex.I) (by simp [Complex.I_sq])] at h
  simp only [one_pow,map_one,one_mul,prod_const,card_univ,Fintype.card_fin] at h
  linear_combination -h / 4
