import OMAStatements.S_mo_303773
import Mathlib

-- Problem: mo-303773
-- Upstream: https://mathoverflow.net/questions/303773
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_303773
open OMA.S_mo_303773
open scoped Real

theorem bandSum {n k : ℕ} {A : Fin n → Fin n → ℂ}
    (hb : IsBandMatrix k A) (i : Fin n) (f : ℂ → ℝ) (hf : f 0 = 0)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, f (A i j) ≤ C) :
    ∑ j, f (A i j) ≤ (2 * k + 1) * C := by
  have hcard : (Finset.univ.filter fun j => A i j ≠ 0).card ≤ 2 * k + 1 := by
    refine (Finset.card_le_card_of_injOn Fin.val (t := Finset.Icc (i.val - k) (i.val + k))
      (fun j hj => ?_) Fin.val_injective.injOn).trans (by simp; omega)
    have := mt (hb i j) (Finset.mem_filter.1 hj).2
    simp; omega
  rw [← Finset.sum_filter_of_ne (p := fun j => A i j ≠ 0) fun j _ h e => h (by rw [e, hf])]
  refine (Finset.sum_le_card_nsmul _ _ C fun j _ => hc j).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hcard

theorem energy {n k : ℕ} {A : Fin n → Fin n → ℂ} {M : ℝ}
    (hn : 0 < n) (hb : IsBandMatrix k A) (hm : ∀ i j, ‖A i j‖ ≤ M) :
    normalizedFrobeniusEnergy A ≤ (2 * k + 1) * M ^ 2 := by
  rw [normalizedFrobeniusEnergy, one_div, inv_mul_le_iff₀ (by positivity)]
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ =>
    bandSum hb i (‖·‖ ^ 2) (by simp) _ (sq_nonneg M) fun j => by gcongr; exact hm i j).trans_eq (by simp)

theorem eigenBound {n k : ℕ} {A : Fin n → Fin n → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hb : IsBandMatrix k A) (hm : ∀ i j, ‖A i j‖ ≤ M)
    (lam : ℂ) (he : IsEigenvalue A lam) :
    (∃ i : Fin n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) ∧
    ‖lam‖ ≤ (2 * k + 1) * M := by
  obtain ⟨v, ⟨j, hj⟩, hv⟩ := he
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (‖v ·‖) ⟨j, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := (norm_pos_iff.2 hj).trans_le (hi j (Finset.mem_univ _))
  have hsum : ∑ j, A i j * v j = lam * v i := congrFun hv i
  have key (s : Finset (Fin n)) : ‖∑ j ∈ s, A i j * v j‖ ≤ (∑ j ∈ s, ‖A i j‖) * ‖v i‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
  refine ⟨⟨i, le_of_mul_le_mul_right ?_ hvi⟩, le_of_mul_le_mul_right ?_ hvi⟩ <;> rw [← norm_mul]
  · rw [Finset.filter_ne', sub_mul, ← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      add_sub_cancel_right]
    exact key _
  · rw [← hsum]
    exact (key _).trans (mul_le_mul_of_nonneg_right (bandSum hb i _ norm_zero M hM (hm i)) hvi.le)

theorem diagonal {n : ℕ} (d : Fin n → ℂ) :
    IsBandMatrix 0 (diagMat d) ∧ (∀ lam : ℂ, IsEigenvalue (diagMat d) lam ↔ ∃ i : Fin n, lam = d i) := by
  have hrow (v : Fin n → ℂ) (i : Fin n) : matMulVec (diagMat d) v i = d i * v i := by
    simp [matMulVec, diagMat, ite_mul]
  refine ⟨fun i j h => if_neg (by rintro rfl; omega), fun lam => ⟨fun ⟨v, ⟨i, hi⟩, hv⟩ =>
    ⟨i, mul_right_cancel₀ hi ((congrFun hv i).symm.trans (hrow v i))⟩, ?_⟩⟩
  rintro ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ⟨i, by simp⟩, funext fun j => ?_⟩
  rw [hrow]
  by_cases h : j = i <;> simp [h]

theorem variance {n m : ℕ} (w : Fin m → ℝ) (X : Fin m → Fin n → ℂ) (phi : ℂ → ℝ)
    (mu sigmaSq : ℝ) (hn : 0 < n)
    (hvar : ∀ i, ∑ om, w om * (phi (X om i) - mu) ^ 2 ≤ sigmaSq)
    (hcov : ∀ i j, i ≠ j → ∑ om, w om * (phi (X om i) - mu) * (phi (X om j) - mu) = 0) :
    ∑ om, w om * (empiricalMean (X om) phi - mu) ^ 2 ≤ sigmaSq / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hmean (om) : empiricalMean (X om) phi - mu = (∑ i, (phi (X om i) - mu)) / n := by
    simp [empiricalMean, Finset.sum_sub_distrib]
    field_simp
  have heq : ∑ om, w om * (empiricalMean (X om) phi - mu) ^ 2 =
      (∑ i, ∑ j, ∑ om, w om * (phi (X om i) - mu) * (phi (X om j) - mu)) / n ^ 2 := by
    simp_rw [hmean, div_pow, mul_div_assoc', ← Finset.sum_div, sq, Finset.sum_mul_sum,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [heq, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_card_nsmul Finset.univ _ sigmaSq fun i _ => ?_).trans_eq (by simp; field_simp)
  rw [Finset.sum_eq_single i (fun j _ h => hcov i j h.symm) (by simp)]
  simpa [sq, mul_assoc] using hvar i

theorem pick {n k : ℕ} (F : ℕ → ℂ) (h0 : F 0 = 0) (hn : F (n + 1) = 0) (hk : k < n + 2) :
    ∑ j : Fin n, (if j.val + 1 = k then F (j.val + 1) else 0) = F k := by
  have := Finset.sum_ite_eq' (Finset.range (n + 2)) k F
  rw [if_pos (Finset.mem_range.2 hk), Finset.sum_range_succ, Finset.sum_range_succ'] at this
  simpa [h0, hn, Fin.sum_univ_eq_sum_range fun j => if j + 1 = k then F (j + 1) else 0] using this

theorem trigRow {n : ℕ} (a b c : ℝ) (F : ℕ → ℂ) (h0 : F 0 = 0) (hn : F (n + 1) = 0) (i : Fin n) :
    matMulVec (tridiagToeplitz n a b c) (fun j => F (j.val + 1)) i =
      a * F (i.val + 1) + b * F (i.val + 2) + c * F i.val := by
  have := i.isLt
  have e (j : Fin n) : tridiagToeplitz n a b c i j * F (j.val + 1) =
      a * (if j.val + 1 = i.val + 1 then F (j.val + 1) else 0) +
      b * (if j.val + 1 = i.val + 2 then F (j.val + 1) else 0) +
      c * (if j.val + 1 = i.val then F (j.val + 1) else 0) := by
    unfold tridiagToeplitz
    split_ifs <;> first | omega | simp
  simp only [matMulVec, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pick F h0 hn, pick F h0 hn, pick F h0 hn] <;> omega

theorem trigEigen (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (m : Fin n) :
    IsEigenvalue (tridiagToeplitz n a b c) (tridiagEigenval n a b c m) := by
  let q := √(b * c)
  let r := q / b
  let t := (m.val + 1) * π / (n + 1)
  have hr : 0 < r := by positivity
  have hqr : b * r = q := mul_div_cancel₀ _ hb.ne'
  have hcr : q * r = c := by
    rw [mul_div, Real.mul_self_sqrt (by positivity), mul_div_cancel_left₀ _ hb.ne']
  have ht0 : 0 < t := by positivity
  have htpi : t < π := by
    rw [div_lt_iff₀ (by positivity), mul_comm π]
    gcongr
    exact_mod_cast m.isLt
  let F (j : ℕ) : ℂ := (r ^ j * Real.sin (j * t) : ℝ)
  have h0 : F 0 = 0 := by simp [F]
  have hn : F (n + 1) = 0 := by
    have he : (n + 1 : ℕ) * t = (m.val + 1 : ℕ) * π := by
      push_cast; simp only [t]; field_simp
    simp only [F, he, Real.sin_nat_mul_pi, mul_zero, Complex.ofReal_zero]
  refine ⟨fun j => F (j.val + 1), ⟨⟨0, m.pos⟩, Complex.ofReal_ne_zero.2 (mul_pos (pow_pos hr _)
    (Real.sin_pos_of_pos_of_lt_pi (by simpa) (by simpa))).ne'⟩, funext fun i => ?_⟩
  rw [trigRow a b c F h0 hn]
  change _ = ((a + 2 * q * Real.cos t : ℝ) : ℂ) * _
  simp only [F, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  have H : Real.sin ((i.val + 2 : ℕ) * t) + Real.sin (i.val * t) =
      2 * Real.cos t * Real.sin ((i.val + 1 : ℕ) * t) := by
    rw [Real.sin_add_sin]
    push_cast
    ring_nf
  linear_combination r ^ (i.val + 1) * Real.sin ((i.val + 2 : ℕ) * t) * hqr -
    r ^ i.val * Real.sin (i.val * t) * hcr + q * r ^ (i.val + 1) * H

theorem trigInjective (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Function.Injective (tridiagEigenval n a b c) := by
  intro i j h
  have ht (m : Fin n) : (m.val + 1) * π / (n + 1) ∈ Set.Icc 0 π := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity), mul_comm π]
    gcongr
    exact_mod_cast m.isLt.le
  have he := Real.injOn_cos (ht i) (ht j)
    (mul_left_cancel₀ (by positivity) (add_left_cancel (Complex.ofReal_injective h)))
  rw [div_left_inj' (by positivity), mul_left_inj' Real.pi_ne_zero, add_left_inj, Nat.cast_inj] at he
  exact Fin.ext he

theorem arcBound (n : ℕ) (a b c : ℝ) (hn : 0 < n) (phi : ℂ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hlip : ∀ z w : ℂ, |phi z - phi w| ≤ L * ‖z - w‖) :
    |empiricalMean (tridiagEigenval n a b c) phi - arcsineIntegral a b c phi| ≤
      2 * π * L * √(b * c) / n := by
  let q := √(b * c)
  let g (t : ℝ) := phi (a + 2 * q * Real.cos t : ℝ)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hg (x y : ℝ) : |g x - g y| ≤ 2 * L * q * |x - y| := by
    refine (hlip _ _).trans ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show a + 2 * q * Real.cos x - (a + 2 * q * Real.cos y) = 2 * q * (Real.cos x - Real.cos y) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y)
      (by positivity)) hL).trans_eq (by ring)
  have hc : Continuous g := (LipschitzWith.of_dist_le' hg).continuous
  let d := π / n
  let x (k : ℕ) := k * d
  let y (k : ℕ) := (k + 1) * π / (n + 1)
  have hd : 0 < d := by positivity
  have hx (k : ℕ) : x (k + 1) = x k + d := by simp only [x]; push_cast; ring
  have htot : ‖∑ k ∈ Finset.range n, (d * g (y k) - ∫ t in x k..x (k + 1), g t)‖ ≤
      ∑ _k ∈ Finset.range n, 2 * L * q * d * d := by
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : x k ≤ y k := by
      simp only [x, y, d]
      rw [mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 hk.le))]
    have h2 : y k ≤ x (k + 1) := by
      simp only [x, y, d]
      push_cast
      rw [mul_div]
      gcongr
      linarith
    rw [show d * g (y k) = ∫ _t in x k..x (k + 1), g (y k) by simp [hx],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * L * q * d) fun t ht => ?_).trans_eq
      (by simp [hx, abs_of_pos hd])
    rw [Set.uIoc_of_le (by linarith [hx k])] at ht
    refine (hg _ _).trans (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity)) <;>
      linarith [ht.1, ht.2, hx k]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals fun k _ => hc.intervalIntegrable _ _,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, show x 0 = 0 by simp [x],
    show x n = π by simp only [x, d]; field_simp] at htot
  change |1 / n * ∑ k : Fin n, g (y k) - 1 / π * ∫ t in 0..π, g t| ≤ 2 * π * L * q / n
  rw [Fin.sum_univ_eq_sum_range fun k => g (y k)]
  generalize ∑ k ∈ Finset.range n, g (y k) = S at htot ⊢
  generalize ∫ t in 0..π, g t = I at htot ⊢
  rw [show 1 / n * S - 1 / π * I = (d * S - I) / π by simp only [d]; field_simp,
    abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  refine htot.trans_eq ?_
  simp only [d]; field_simp

theorem shiftRow {n : ℕ} (hn : 0 < n) (eps : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    matMulVec (perturbedShift n eps) v i =
      if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else eps * v ⟨0, hn⟩ := by
  have := i.isLt
  unfold matMulVec perturbedShift
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨i.val + 1, h⟩ fun j hj => ?_]
    · simp
    · simp [Fin.ext_iff] at hj
      split_ifs <;> first | omega | simp
  · rw [Fintype.sum_eq_single ⟨0, hn⟩ fun j hj => ?_]
    · rw [if_neg (Nat.succ_ne_zero _), if_pos ⟨by omega, rfl⟩]
    · simp [Fin.ext_iff] at hj
      have := j.isLt
      split_ifs <;> first | omega | simp

theorem shiftZero (n : ℕ) (hn : 0 < n) (lam : ℂ) :
    IsEigenvalue (perturbedShift n 0) lam ↔ lam = 0 := by
  constructor
  · rintro ⟨v, ⟨j, hj⟩, hv⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (v · ≠ 0)) Fin.val ⟨j, by simpa⟩
    have e := congrFun hv i
    rw [shiftRow hn] at e
    refine (mul_eq_zero.1 (e.symm.trans ?_)).resolve_right (Finset.mem_filter.1 hi).2
    split_ifs with h
    · by_contra hh
      simpa using hmax ⟨i.val + 1, h⟩ (by simpa)
    · exact zero_mul _
  · rintro rfl
    refine ⟨Pi.single ⟨0, hn⟩ 1, ⟨⟨0, hn⟩, by simp⟩, funext fun i => ?_⟩
    simp [shiftRow hn, Pi.single_apply, Fin.ext_iff]

theorem shiftEigen (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (m : Fin n) :
    let lam : ℂ := r * Complex.exp (2 * π * Complex.I * m.val / n)
    IsEigenvalue (perturbedShift n (r ^ n)) lam ∧ ‖lam‖ = r := by
  intro lam
  have hp : lam ^ n = r ^ n := by
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'),
      mul_comm (2 * π * Complex.I : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  refine ⟨⟨fun i => lam ^ i.val, ⟨⟨0, hn⟩, by simp⟩, funext fun i => ?_⟩, ?_⟩
  · rw [shiftRow hn, ← pow_succ']
    split_ifs
    · rfl
    · rw [pow_zero, mul_one, show i.val + 1 = n by omega, hp]
  · simp [lam, Complex.norm_exp, Complex.div_natCast_re, abs_of_pos hr]

end OMA.Aux_mo_303773

theorem OMA.solution : type_of% @OMA.S_mo_303773.main := by
  open OMA.S_mo_303773 OMA.Aux_mo_303773 in
  exact ⟨fun _ _ _ hn hM hb hm => ⟨energy hn hb hm, eigenBound hM hb hm⟩, diagonal,
    fun w X phi mu s hn _ _ _ _ => variance w X phi mu s hn,
    fun n a b c hn hb hc =>
      ⟨fun i j h => by rw [tridiagToeplitz, if_neg, if_neg, if_neg] <;> omega,
        trigEigen n a b c hb hc, trigInjective n a b c hb hc, arcBound n a b c hn⟩,
    fun n hn =>
      ⟨fun i j h => by rw [perturbedShift, if_neg, ite_self]; omega,
        shiftZero n (by omega), shiftEigen n (by omega)⟩⟩
