import OMAReductions.R_mo_496227_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- General weight, away from any level. The second-order recurrence gives
-- the inverse factor after removing the first two terms of the series.
-- Compare the weight-two treatment in constantterm/gln,
-- GaussianModel/QuaternionForms/ModularCurves/CuspForms/EulerProduct.lean.

namespace HeckeProduct
open Complex

theorem quadratic_series (b : ℕ → ℂ) (c d : ℂ) (h0 : b 0 = 1) (h1 : b 1 = c)
    (recurs : ∀ j, b (j+2) = c * b (j+1) - d * b j) (hb : Summable b) :
    ∑' j, b j = (1 - c + d)⁻¹ := by
  have h := hb.hasSum
  have one := (hasSum_nat_add_iff' 1).2 h
  have two := (hasSum_nat_add_iff' 2).2 h
  have r := two.unique (((one.mul_left c).sub (h.mul_left d)).congr_fun
    (fun j => recurs j))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1] at r
  apply eq_inv_of_mul_eq_one_left
  linear_combination r

theorem local_coeff {a : ℕ → ℂ} {w p : ℕ} (hp : p.Prime)
    (h : ∀ m n : ℕ, 0 < m → 0 < n →
      a m * a n = ∑ d ∈ (Nat.gcd m n).divisors, (d : ℂ) ^ w * a (m*n/d^2))
    (j : ℕ) : a (p^(j+2)) = a p * a (p^(j+1)) - (p:ℂ)^w * a (p^j) := by
  have hd : p ∣ p^(j+1) := dvd_pow_self p (Nat.succ_ne_zero j)
  have hprod : p * p^(j+1) = p^(j+2) := (pow_succ' _ _).symm
  have hquot : p^(j+2) / p^2 = p^j := by rw [pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos 2)]
  have hv := h p (p^(j+1)) hp.pos (pow_pos hp.pos _)
  rw [Nat.gcd_eq_left hd,hp.divisors,Finset.sum_pair (Ne.symm hp.ne_one)] at hv
  simp only [hprod,hquot,one_pow,Nat.div_one,Nat.cast_one,one_mul] at hv
  exact eq_sub_of_add_eq hv.symm

end HeckeProduct

open Complex HeckeProduct in
theorem OMA.solution : OMA.R_mo_496227_R2.H3 := by
  intro w a h1 h z S hz hs
  let b (n : ℕ) := a n / (n:ℂ) ^ z
  change HasSum b S at hs
  have h0 : b 0 = 0 := by simp [b,zero_cpow hz]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → b (m*n) = b m * b n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [h0]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [h0]
    have ht : a (m*n) = a m * a n := by
      simpa [hmn.gcd_eq_one] using (h m n hm hn).symm
    simp only [b, ht, Nat.cast_mul, natCast_mul_natCast_cpow, div_mul_div_comm]
  have ep := EulerProduct.eulerProduct_hasProd (f := b) (by simp [b,h1]) hmul hs.summable.norm h0
  rw [hs.tsum_eq] at ep
  apply ep.congr_fun
  intro p
  let t := ((p.val:ℂ)^z)⁻¹
  have ht (j : ℕ) : b (p.val^j) = a (p.val^j) * t^j := by
    simp only [b, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul,t,inv_pow,div_eq_mul_inv]
  symm
  apply quadratic_series (fun j => b (p.val^j)) (a p.val * t) ((p.val:ℂ)^w * t^2)
    (by simp [b,h1]) (by simpa using ht 1) _ (hs.summable.comp_injective
      (Nat.pow_right_injective p.property.two_le))
  intro j
  simp only [ht, local_coeff p.property h j]
  rw [pow_add,pow_succ]
  ring
