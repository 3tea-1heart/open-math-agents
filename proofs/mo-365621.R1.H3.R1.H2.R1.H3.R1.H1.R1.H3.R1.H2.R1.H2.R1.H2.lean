import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

open Complex Filter
open scoped BigOperators Topology

private noncomputable def mertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)

private lemma mertens_zero : mertens 0 = 0 := by
  simp [mertens]

private lemma mertens_succ (n : ℕ) :
    mertens (n + 1) = mertens n + (ArithmeticFunction.moebius (n + 1) : ℝ) := by
  unfold mertens
  have hunion : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_insert hnot, add_comm]

private lemma abs_mertens_le (n : ℕ) : |mertens n| ≤ (n : ℝ) := by
  unfold mertens
  calc |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := ArithmeticFunction.abs_moebius_le_one (n := k)
        exact_mod_cast h
    _ = (n : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have : n + 1 - 1 = n := by omega
        rw [this]

private lemma norm_cpow_neg_sub_succ_le {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : 0 < w.re) :
    ‖(n : ℂ) ^ (-w) - ((n + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  have hnegw : (-w : ℂ) ≠ 0 := by
    intro h
    have hre : (-w).re = 0 := by rw [h]; simp
    simp only [Complex.neg_re] at hre
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set S : Set ℝ := Set.Icc (n : ℝ) ((n : ℝ) + 1)
  have hS_conv : Convex ℝ S := convex_Icc (n : ℝ) ((n : ℝ) + 1)
  have hderiv : ∀ t ∈ S,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-w)) ((-w) * (t : ℂ) ^ (-w - 1)) S t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    exact (hasDerivAt_ofReal_cpow_const ht_pos.ne' hnegw).hasDerivWithinAt
  have hbound : ∀ t ∈ S, ‖(-w) * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-w - 1).re = -w.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
    exact Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
  have hx_mem : ((n : ℝ) + 1) ∈ S := ⟨by linarith, le_rfl⟩
  have hy_mem : (n : ℝ) ∈ S := ⟨le_rfl, by linarith⟩
  have hmvt := hS_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx_mem hy_mem
  have hdist : ‖(n : ℝ) - ((n : ℝ) + 1)‖ = 1 := by
    rw [Real.norm_eq_abs]
    have : (n : ℝ) - ((n : ℝ) + 1) = -1 := by ring
    rw [this, abs_neg, abs_one]
  have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, hdist, mul_one] at hmvt
  exact hmvt

private lemma finite_abel_sum (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))) =
      (∑ n ∈ Finset.range (N + 1),
        LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) s n) -
      (mertens N : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero =>
    simp [mertens_zero, LSeries.term_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hterm : LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) s (N + 1) =
        (ArithmeticFunction.moebius (N + 1) : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N), Complex.cpow_neg, div_eq_mul_inv]
    have hm : (mertens (N + 1) : ℂ) =
        (mertens N : ℂ) + (ArithmeticFunction.moebius (N + 1) : ℂ) := by
      rw [mertens_succ]
      push_cast
      rfl
    rw [hterm, hm]
    ring

private lemma summable_mertens_diff {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) := by
  have hbase : Summable (fun n : ℕ => ‖s‖ * ((n : ℝ) ^ s.re)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left ‖s‖
  refine Summable.of_norm_bounded hbase fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mertens_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hM : ‖(mertens n : ℂ)‖ ≤ (n : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_mertens_le n
    have hdiff := norm_cpow_neg_sub_succ_le hn1 (by linarith : 0 < s.re)
    have heq : (n : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) = ‖s‖ * ((n : ℝ) ^ s.re)⁻¹ := by
      have hpow : (n : ℝ) * (n : ℝ) ^ (-s.re - 1) = ((n : ℝ) ^ s.re)⁻¹ := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
        congr 1
        ring
      calc (n : ℝ) * (‖s‖ * (n : ℝ) ^ (-s.re - 1))
          = ‖s‖ * ((n : ℝ) * (n : ℝ) ^ (-s.re - 1)) := by ring
        _ = ‖s‖ * ((n : ℝ) ^ s.re)⁻¹ := by rw [hpow]
    rw [norm_mul, ← heq]
    exact mul_le_mul hM hdiff (norm_nonneg _) hn_pos.le

private lemma tendsto_boundary_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => (mertens N : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s)))
      Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrpow : Tendsto (fun x : ℝ => x ^ (1 - s.re)) Filter.atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re)) |>.congr fun x => by
      congr 1; ring
  have hnat : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have hupper : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) Filter.atTop (𝓝 0) :=
    hrpow.comp hnat
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hupper
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hM : ‖(mertens N : ℂ)‖ ≤ ((N + 1 : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_mertens_le N
    have h2 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
    linarith
  have hcpow : ‖(((N + 1 : ℕ) : ℂ) ^ (-s))‖ = ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
    have := Complex.norm_cpow_eq_rpow_re_of_pos hN1_pos (-s)
    simpa [Complex.neg_re] using this
  rw [norm_mul, hcpow]
  calc ‖(mertens N : ℂ)‖ * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
      ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hN1_pos.le _)
    _ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((N + 1 : ℕ) : ℝ)]
        rw [← Real.rpow_add hN1_pos, sub_eq_add_neg]

theorem prove_H2 :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro s hs
  have hsum_lhs : Summable (fun n : ℕ =>
      (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s)))) :=
    summable_mertens_diff hs
  have hsum_rhs : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s := by
    have h := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    exact (LSeriesSummable_congr s fun {n} _ => by simp).mpr h
  have htend_lhs :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
          (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))
        Filter.atTop
        (𝓝 (∑' n : ℕ, (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))) :=
    hsum_lhs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_rhs_base :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
          LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) s n)
        Filter.atTop
        (𝓝 (LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s)) :=
    hsum_rhs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_rhs :
      Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.range (N + 1),
            LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) s n) -
          (mertens N : ℂ) * (((N + 1 : ℕ) : ℂ) ^ (-s)))
        Filter.atTop
        (𝓝 (LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s)) := by
    simpa [sub_zero] using htend_rhs_base.sub (tendsto_boundary_zero hs)
  have htend_lhs' :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
          (mertens n : ℂ) * (((n : ℂ) ^ (-s)) - (((n + 1 : ℕ) : ℂ) ^ (-s))))
        Filter.atTop
        (𝓝 (LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s)) :=
    htend_rhs.congr fun N => (finite_abel_sum s N).symm
  exact tendsto_nhds_unique htend_lhs htend_lhs'

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2.prove_H2
