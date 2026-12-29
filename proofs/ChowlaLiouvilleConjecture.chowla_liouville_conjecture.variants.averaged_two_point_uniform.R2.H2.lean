import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2
-- Re-wrapped proof: the statement of this step is identical to the merged step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H2
-- (proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H2.lean, PR 32210 by @justusklocke-cloud). Only the import and the target name were changed;
-- all credit for the mathematics and the Lean proof goes to the original author.
-- That proof has since been condensed here (same argument, using Mathlib's discrete Fourier transform).

/-!
# Finite Fourier bound for the shift correlations

Averaging short shifts moves the boundary by at most a quadratic error.
The smoothed sum is bounded by finite Cauchy–Schwarz. Its convolution
energy is estimated by Parseval on the cyclic group of size twice the
window length, with zero padding for the sign sequence.

For the Fourier approach to the averaged Chowla theorem, see Matomäki,
Radziwiłł and Tao, *An averaged form of Chowla's conjecture* (2015),
Lemma 1.4 and Section 4. https://arxiv.org/abs/1503.05121
-/

section

open Finset ZMod
open scoped ComplexConjugate

variable {Q : ℕ} [NeZero Q]

theorem sum_zmod_range {β : Type*} [AddCommMonoid β] (f : ZMod Q → β) :
    ∑ z, f z = ∑ r ∈ range Q, f r :=
  sum_nbij' (·.val) Nat.cast (by simp [val_lt]) (by simp) (by simp)
    (fun _ hr => val_natCast_of_lt (mem_range.mp hr)) (by simp)

theorem parseval_cyclic (f : ZMod Q → ℂ) :
    ∑ k, ‖𝓕 f k‖ ^ 2 = Q * ∑ r, ‖f r‖ ^ 2 := by
  have h : ∑ k, 𝓕 f k * conj (𝓕 f k) = ∑ r, 𝓕 (𝓕 f) (-r) * conj (f r) := by
    simp only [dft_apply (𝓕 f), sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    nth_rw 2 [dft_apply]
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [smul_eq_mul, map_mul, ← AddChar.map_neg_eq_conj]
    ring_nf
  simp only [dft_dft, neg_neg, smul_eq_mul, mul_assoc, ← mul_sum, Complex.mul_conj'] at h
  exact mod_cast h

theorem transform_correlation (a g : ZMod Q → ℂ) (k : ZMod Q) :
    𝓕 (fun y => ∑ h, a h * g (y + h)) k = 𝓕 g k * 𝓕 a (-k) := by
  simp only [dft_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => Fintype.sum_equiv (Equiv.addRight h) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  rw [show -(y*k) = -((y+h)*k) + -(h * -k) by ring, AddChar.map_add_eq_mul]
  ring

theorem cyclic_energy_bound (a : ZMod Q → ℂ) (g : ℕ → ZMod Q → ℂ)
    (N : ℕ) (M : ℝ) (hG : ∀ k, ∑ x ∈ range N, ‖𝓕 (g x) k‖ ^ 2 ≤ M) :
    ∑ x ∈ range N, ∑ y, ‖∑ h, a h * g x (y + h)‖ ^ 2 ≤ M * ∑ h, ‖a h‖ ^ 2 := by
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr (NeZero.pos Q) : (0:ℝ) < Q)
  calc
    _ = ∑ k, (∑ x ∈ range N, ‖𝓕 (g x) k‖ ^ 2) * ‖𝓕 a (-k)‖ ^ 2 := by
      rw [mul_sum]
      simp only [← parseval_cyclic, transform_correlation, norm_mul, mul_pow, sum_mul]
      exact sum_comm
    _ ≤ ∑ k, M * ‖𝓕 a (-k)‖ ^ 2 :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hG k) (sq_nonneg _)
    _ = _ := by
      rw [← mul_sum, mul_left_comm, ← parseval_cyclic]
      exact congrArg _ (Equiv.sum_comp (Equiv.neg _) fun k => ‖𝓕 a k‖ ^ 2)

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R2.H2 := by
  intro f g hf hg N m b e hm _ he hSpectrum
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let a h : ℝ := SignType.sign (∑ x ∈ range N, f (x+1) * g (b+x+h+1))
  have ha h : |a h| ≤ 1 := by simp only [a, sign_apply]; split_ifs <;> simp
  let B x y := ∑ h ∈ range m, a h * g (b+x+y+h+1)
  have hE : ∑ x ∈ range N, ∑ y ∈ range m, B x y ^ 2 ≤ e * (m : ℝ)^3 * N := by
    have : NeZero (2*m) := ⟨by omega⟩
    let A (z : ZMod (2*m)) : ℂ := if z.val < m then a z.val else 0
    let G (x : ℕ) (z : ZMod (2*m)) : ℂ := g (b+x+z.val+1)
    have key {β : Type} [AddCommMonoid β] (φ : ℕ → β) :
        ∑ z : ZMod (2*m), (if z.val < m then φ z.val else 0) = ∑ h ∈ range m, φ h := by
      rw [sum_zmod_range, show range m = (range (2*m)).filter (· < m) by ext; simp; omega, sum_filter]
      exact sum_congr rfl fun r hr => by rw [val_natCast_of_lt (mem_range.mp hr)]
    have hG (k : ZMod (2*m)) : ∑ x ∈ range N, ‖𝓕 (G x) k‖^2 ≤ e * (m : ℝ)^2 * N := by
      refine (le_of_eq (sum_congr rfl fun x _ => ?_)).trans (hSpectrum ((-k).val / (2*m : ℕ)))
      rw [dft_apply, sum_zmod_range]
      refine congrArg (‖·‖^2) (sum_congr rfl fun r hr => ?_)
      rw [← mul_neg, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, stdAddChar_apply, toCircle_apply,
        ← Complex.exp_nat_mul, smul_eq_mul, mul_comm]
      simp only [G, val_natCast_of_lt (mem_range.mp hr)]
      congr 2
      push_cast; ring
    have hsign : ∑ z, ‖A z‖^2 ≤ (m : ℝ) := by
      refine (sum_le_sum (g := fun z => if z.val < m then (1:ℝ) else 0) fun z _ => ?_).trans_eq ?_
      · simp only [A]; split_ifs <;> simp [ha]
      · rw [key fun _ => (1:ℝ)]; simp
    have hcorr x y (hy : y ∈ range m) : ∑ z, A z * G x (y+z) = B x y := by
      have := mem_range.mp hy
      simp only [B, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← key]
      refine sum_congr rfl fun z _ => ?_
      simp only [A, G]
      split_ifs
      · rw [val_add, val_natCast, Nat.mod_add_mod, Nat.mod_eq_of_lt (show y + z.val < 2*m by omega)]
        ring_nf
      · exact zero_mul _
    refine le_trans (sum_le_sum fun x _ => ?_) <| (cyclic_energy_bound A G N _ hG).trans <|
      (mul_le_mul_of_nonneg_left hsign (by positivity)).trans_eq (by ring)
    rw [sum_zmod_range]
    refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (show m ≤ 2*m by omega)) fun _ _ _ => sq_nonneg _)
    simp [hcorr x y hy]
  have hCS : ∑ x ∈ range N, ∑ y ∈ range m, f (x+y+1) * B x y ≤ √e * m * N * m := by
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    simp only [← sum_product'] at hE ⊢
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul (sum_le_card_nsmul _ _ 1 fun _ _ =>
      (sq_le_one_iff_abs_le_one _).2 (hf _)) hE (by positivity) (by positivity)).trans_eq ?_)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt he]; simp; ring
  have hshift (F : ℕ → ℝ) (hF : ∀ x, |F x| ≤ 1) y :
      ∑ x ∈ range N, F x ≤ ∑ x ∈ range N, F (x+y) + 2*y := by
    have := sum_le_sum (s := range y) fun x _ =>
      (le_abs_self _).trans ((abs_sub (F x) (F (N+x))).trans (add_le_add (hF _) (hF _)))
    have h := sum_range_add F N y
    rw [add_comm, sum_range_add] at h
    simp [add_comm y, sum_sub_distrib] at h this
    linarith
  have habs h : |∑ x ∈ range N, f (x+1) * g (b+x+h+1)| =
      ∑ x ∈ range N, a h * (f (x+1) * g (b+x+h+1)) := by
    rw [← mul_sum]; exact (sign_mul_self _).symm
  have hS y : ∑ h ∈ range m, |∑ x ∈ range N, f (x+1) * g (b+x+h+1)| ≤
      ∑ x ∈ range N, f (x+y+1) * B x y + m * (2*y) := by
    refine (sum_le_sum fun h _ => (habs h).trans_le (hshift _ (fun x => ?_) y)).trans_eq ?_
    · rw [abs_mul, abs_mul]
      exact mul_le_one₀ (ha h) (by positivity) (mul_le_one₀ (hf _) (abs_nonneg _) (hg _))
    · rw [sum_add_distrib, sum_comm]; simp [B, mul_sum, mul_left_comm, ← add_assoc]
  have hSum := sum_le_sum (s := range m) fun y _ => hS y
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_comm, ← mul_sum] at hSum
  have hsq : ∑ y ∈ range m, 2 * (y:ℝ) ≤ m^2 := by
    rw [← mul_sum, ← Nat.cast_sum, mul_comm, sq]
    exact mod_cast (sum_range_id_mul_two m).trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact le_of_mul_le_mul_left ((hSum.trans (add_le_add hCS
    (mul_le_mul_of_nonneg_left hsq hm'.le))).trans_eq (by ring)) hm'

end
