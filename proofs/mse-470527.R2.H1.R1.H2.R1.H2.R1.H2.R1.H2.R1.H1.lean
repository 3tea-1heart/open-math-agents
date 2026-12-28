import OMAReductions.R_mse_470527_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Copyright 2026 OpenAI. Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents 在 f69eacf417e77c42f18472fdb33070a247ef58db
的 FlintCooksonHills.flint_hills_series_converges.R2 所用的插值库和分析估计。
本题改用 11/4 次权重，按正切比较、整数间距和行列式估计重新分步。
-/
namespace Mse470527

namespace PiExponent

noncomputable def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

theorem integerDistance_le (x : ℝ) (p : ℤ) : integerDistance x ≤ |x - p| :=
  round_le x p

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 :=
  abs_sub_round x

theorem integerDistance_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ}
    (hq : 0 < q) : 0 < integerDistance (q * α) := by
  exact abs_pos.mpr (sub_ne_zero.mpr ((hα.natCast_mul hq.ne').ne_int _))

end PiExponent

end Mse470527

namespace Mse470527

open scoped BigOperators

namespace PiExponent.FiniteSpacing

theorem lower_bound_of_spacing {N : ℕ} (x : Fin N → ℝ) {d : ℝ}
    (hmin : ∀ i, d ≤ x i)
    (hsep : ∀ i j, i < j → d ≤ x j - x i) :
    ∀ i, ((i.val : ℝ) + 1) * d ≤ x i := by
  have aux : ∀ k (hk : k < N), ((k : ℝ) + 1) * d ≤ x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa using hmin ⟨0, hk⟩
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_trans (Nat.lt_succ_self k) hk
      have hp := ih hk'
      have hs := hsep ⟨k, hk'⟩ ⟨k + 1, hk⟩ (by simp)
      push_cast
      linarith
  intro i
  exact aux i.val i.isLt

theorem sum_inv_succ_sq_le_two_sub (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2) ≤
      2 - 2 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hterm : 1 / ((N : ℝ) + 1) ^ 2 ≤
        2 / ((N : ℝ) + 1) - 2 / ((N : ℝ) + 2) := by
      field_simp
      nlinarith
    push_cast
    rw [show (N : ℝ) + 1 + 1 = N + 2 by ring]
    linarith

theorem sum_inv_succ_sq_le_two (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2) ≤ 2 := by
  have h := sum_inv_succ_sq_le_two_sub N
  have hnonneg : 0 ≤ 2 / ((N : ℝ) + 1) := by positivity
  linarith

theorem sum_inv_sq_le_two_div_sq_of_spacing {N : ℕ}
    (x : Fin N → ℝ) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ i, d ≤ x i)
    (hsep : ∀ i j, i < j → d ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ 2) ≤ 2 / d ^ 2 := by
  have hlower := lower_bound_of_spacing x hmin hsep
  calc
    (∑ i, 1 / (x i) ^ 2) ≤
        ∑ i : Fin N, 1 / ((((i.val : ℝ) + 1) * d) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hpos : 0 < ((i.val : ℝ) + 1) * d := by positivity
      exact one_div_le_one_div_of_le (sq_pos_of_pos hpos)
        (pow_le_pow_left₀ hpos.le (hlower i) 2)
    _ = (1 / d ^ 2) * ∑ i : Fin N, 1 / ((i.val : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, one_div_mul_one_div]
      ring
    _ ≤ (1 / d ^ 2) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2)]
      exact sum_inv_succ_sq_le_two N
    _ = 2 / d ^ 2 := by ring

theorem sum_inv_sq_le_two_div_sq (s : Finset ℝ) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ x ∈ s, d ≤ x)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |x - y|) :
    (∑ x ∈ s, 1 / x ^ 2) ≤ 2 / d ^ 2 := by
  classical
  let e := s.orderEmbOfFin rfl
  have hmem : ∀ i, e i ∈ s := fun i => s.orderEmbOfFin_mem rfl i
  have hstep : ∀ i j, i < j → d ≤ e j - e i := by
    intro i j hij
    have hij' : e i < e j := e.strictMono hij
    have h := hsep (e j) (hmem j) (e i) (hmem i) (ne_of_gt hij')
    rwa [abs_of_pos (sub_pos.mpr hij')] at h
  have hbound := sum_inv_sq_le_two_div_sq_of_spacing e hd
    (fun i => hmin (e i) (hmem i)) hstep
  have hsum : (∑ i : Fin s.card, 1 / (e i) ^ 2) = ∑ x ∈ s, 1 / x ^ 2 := by
    have himage : Finset.univ.image e = s := s.image_orderEmbOfFin_univ rfl
    calc
      _ = ∑ y ∈ Finset.univ.image e, 1 / y ^ 2 :=
        (Finset.sum_image e.injective.injOn).symm
      _ = _ := congrArg (fun t : Finset ℝ => ∑ y ∈ t, 1 / y ^ 2) himage
  rwa [hsum] at hbound

theorem sum_inv_sq_le_two_div_sq_indexed {ι : Type*}
    (rows : Finset ι) (x : ι → ℝ) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ i ∈ rows, d ≤ x i)
    (hsep : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → d ≤ |x i - x j|) :
    (∑ i ∈ rows, 1 / (x i) ^ 2) ≤ 2 / d ^ 2 := by
  classical
  have hinj : Set.InjOn x (rows : Set ι) := by
    intro i hi j hj h
    by_contra hij
    have hs := hsep i hi j hj hij
    rw [h, sub_self, abs_zero] at hs
    exact (not_le_of_gt hd) hs
  have h := sum_inv_sq_le_two_div_sq (rows.image x) hd
    (by intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha; exact hmin i hi)
    (by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact hsep i hi j hj (fun hij => hab (congrArg x hij)))
  rwa [Finset.sum_image hinj] at h

end PiExponent.FiniteSpacing

end Mse470527


namespace Mse470527

noncomputable section

open scoped BigOperators

namespace PiExponent

def centeredResidue (alpha : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) * alpha - (round ((q : ℝ) * alpha) : ℝ)

theorem abs_centeredResidue (alpha : ℝ) (q : ℕ) :
    |centeredResidue alpha q| = integerDistance ((q : ℝ) * alpha) := rfl

theorem integerDistance_sub_le (x y : ℝ) :
    integerDistance (x - y) ≤ |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
  have h := integerDistance_le (x - y) (round x - round y)
  push_cast at h
  convert h using 1
  congr 1
  ring

theorem centeredResidue_separation {alpha c nu : ℝ} (hc : 0 < c) (hnu : 1 < nu)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - nu) ≤ integerDistance ((q : ℝ) * alpha))
    {K q r : ℕ} (hq : q ∈ Finset.Ico K (2 * K))
    (hr : r ∈ Finset.Ico K (2 * K)) (hqr : q < r) :
    c * (2 * (K : ℝ)) ^ (1 - nu) ≤
      |centeredResidue alpha r - centeredResidue alpha q| := by
  have hdiff : 0 < r - q := Nat.sub_pos_of_lt hqr
  have hdiffR : (0 : ℝ) < (r - q : ℕ) := by exact_mod_cast hdiff
  have hdiffle : ((r - q : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
    have hqK := (Finset.mem_Ico.mp hq).1
    have hrK := (Finset.mem_Ico.mp hr).2
    have hlt : r - q < K := by omega
    exact_mod_cast hlt.le.trans (by omega : K ≤ 2 * K)
  have hpower := Real.rpow_le_rpow_of_nonpos hdiffR hdiffle (by linarith : 1 - nu ≤ 0)
  have hsep := integerDistance_sub_le ((r : ℝ) * alpha) ((q : ℝ) * alpha)
  have hcast : ((r - q : ℕ) : ℝ) * alpha = (r : ℝ) * alpha - (q : ℝ) * alpha := by
    rw [Nat.cast_sub hqr.le]
    ring
  calc
    c * (2 * (K : ℝ)) ^ (1 - nu) ≤ c * ((r - q : ℕ) : ℝ) ^ (1 - nu) :=
      mul_le_mul_of_nonneg_left hpower hc.le
    _ ≤ integerDistance (((r - q : ℕ) : ℝ) * alpha) := hlower (r - q) hdiff
    _ ≤ |centeredResidue alpha r - centeredResidue alpha q| := by
      rw [hcast]
      exact hsep

theorem integerDistance_block_lower {alpha c nu : ℝ} (hc : 0 < c) (hnu : 1 < nu)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - nu) ≤ integerDistance ((q : ℝ) * alpha))
    {K q : ℕ} (hK : 0 < K) (hq : q ∈ Finset.Ico K (2 * K)) :
    c * (2 * (K : ℝ)) ^ (1 - nu) ≤ integerDistance ((q : ℝ) * alpha) := by
  have hqpos : 0 < q := hK.trans_le (Finset.mem_Ico.mp hq).1
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqle : (q : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq).2.le
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hqR hqle (by linarith : 1 - nu ≤ 0)) hc.le).trans
    (hlower q hqpos)

theorem integerDistance_block_sum {alpha c nu : ℝ} (hc : 0 < c) (hnu : 1 < nu)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - nu) ≤ integerDistance ((q : ℝ) * alpha))
    {K : ℕ} (hK : 0 < K) :
    (∑ q ∈ Finset.Ico K (2 * K), 1 / (integerDistance ((q : ℝ) * alpha)) ^ 2) ≤
      4 / (c * (2 * (K : ℝ)) ^ (1 - nu)) ^ 2 := by
  classical
  let rows := Finset.Ico K (2 * K)
  let d : ℝ := c * (2 * (K : ℝ)) ^ (1 - nu)
  have hd : 0 < d := by dsimp [d]; positivity
  have hmin : ∀ q ∈ rows, d ≤ integerDistance ((q : ℝ) * alpha) :=
    fun q hq => integerDistance_block_lower hc hnu hlower hK hq
  have hsep : ∀ q ∈ rows, ∀ r ∈ rows, q ≠ r →
      d ≤ |centeredResidue alpha q - centeredResidue alpha r| := by
    intro q hq r hr hqr
    rcases lt_or_gt_of_ne hqr with hqr | hrq
    · simpa only [abs_sub_comm] using centeredResidue_separation hc hnu hlower hq hr hqr
    · exact centeredResidue_separation hc hnu hlower hr hq hrq
  have hpos := FiniteSpacing.sum_inv_sq_le_two_div_sq_indexed
    (rows.filter fun q => 0 ≤ centeredResidue alpha q)
    (fun q => integerDistance ((q : ℝ) * alpha)) hd
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (by
      intro q hq r hr hqr
      change d ≤ abs (abs (centeredResidue alpha q) - abs (centeredResidue alpha r))
      rw [abs_of_nonneg (Finset.mem_filter.mp hq).2,
        abs_of_nonneg (Finset.mem_filter.mp hr).2]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  have hneg := FiniteSpacing.sum_inv_sq_le_two_div_sq_indexed
    (rows.filter fun q => ¬ 0 ≤ centeredResidue alpha q)
    (fun q => integerDistance ((q : ℝ) * alpha)) hd
    (fun q hq => hmin q (Finset.mem_filter.mp hq).1)
    (by
      intro q hq r hr hqr
      change d ≤ abs (abs (centeredResidue alpha q) - abs (centeredResidue alpha r))
      rw [abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hq).2),
        abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hr).2), neg_sub_neg, abs_sub_comm]
      exact hsep q (Finset.mem_filter.mp hq).1 r (Finset.mem_filter.mp hr).1 hqr)
  change (∑ q ∈ rows, 1 / (integerDistance ((q : ℝ) * alpha)) ^ 2) ≤ 4 / d ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not rows (fun q => 0 ≤ centeredResidue alpha q)]
  calc
    _ ≤ 2 / d ^ 2 + 2 / d ^ 2 := add_le_add hpos hneg
    _ = _ := by ring

theorem inverse_weighted_integerDistance_block_sum {alpha c nu : ℝ}
    (hc : 0 < c) (hnu : 1 < nu)
    (hlower : ∀ q : ℕ, 0 < q →
      c * (q : ℝ) ^ (1 - nu) ≤ integerDistance ((q : ℝ) * alpha))
    {K : ℕ} (hK : 0 < K) :
    (∑ q ∈ Finset.Ico K (2 * K),
      1 / ((q : ℝ) ^ (11 / 4 : ℝ) * (integerDistance ((q : ℝ) * alpha)) ^ 2)) ≤
      4 / ((K : ℝ) ^ (11 / 4 : ℝ) * (c * (2 * (K : ℝ)) ^ (1 - nu)) ^ 2) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  calc
    _ ≤ ∑ q ∈ Finset.Ico K (2 * K),
        (1 / (K : ℝ) ^ (11 / 4 : ℝ)) * (1 / (integerDistance ((q : ℝ) * alpha)) ^ 2) := by
      apply Finset.sum_le_sum
      intro q hq
      have hKq : (K : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp hq).1
      have hdist : 0 < integerDistance ((q : ℝ) * alpha) :=
        (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)).trans_le
          (integerDistance_block_lower hc hnu hlower hK hq)
      rw [one_div_mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hKR.le hKq (by norm_num : (0:ℝ) ≤ 11 / 4)) (sq_nonneg _))
    _ = (1 / (K : ℝ) ^ (11 / 4 : ℝ)) *
        ∑ q ∈ Finset.Ico K (2 * K), 1 / (integerDistance ((q : ℝ) * alpha)) ^ 2 := by
      rw [Finset.mul_sum]
    _ ≤ (1 / (K : ℝ) ^ (11 / 4 : ℝ)) * (4 / (c * (2 * (K : ℝ)) ^ (1 - nu)) ^ 2) :=
      mul_le_mul_of_nonneg_left (integerDistance_block_sum hc hnu hlower hK) (by positivity)
    _ = _ := by ring

end PiExponent

end

end Mse470527

theorem OMA.solution : OMA.R_mse_470527_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc hlower K hK
  exact Mse470527.PiExponent.inverse_weighted_integerDistance_block_sum
    (alpha := Real.pi) (nu := 9 / 4) hc (by norm_num) hlower hK
