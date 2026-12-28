import OMAStatements.S_arxiv_2609_28509
import Mathlib

/-!
# A reduction through harmonic rigidity for Conjecture 1.2 at level 31

Credit to @PythonProgrammer77. The strategy is based on C. Hakimoglu-Brown,
"Three mixed-base Rogers–Ramanujan identities of modulus thirteen", hexagon 2612.02952v1,
in particular Theorem 1. The divisor and radial calculations for level 31 are separate
obligations. A proposed mathematical proof is available in the linked problem discussion.

We construct a common holomorphic majorant for the logarithms on each smaller disk.
The kernel (1 + log w - log(1-r)) / w handles all powers of q at once. The value of
the majorant at the center is quadratic in 1 - log(1-r), so the harmonic mean value
property supplies the input to the analytic form of the rigidity theorem. We also
derive holomorphy, normalization, and the uniform quotient estimate from the two
individual radial estimates.
-/

namespace OMA.R_arxiv_2609_28509_R2

open OMA.S_arxiv_2609_28509
open Filter Topology

lemma sin_sq_le_arg (x : ℝ) (h₁ : -Real.pi ≤ x) (h₂ : x ≤ Real.pi) :
    Real.sin x ^ 2 ≤ x * Real.sin x := by
  have aux (y : ℝ) (a : 0 ≤ y) (b : y ≤ Real.pi) :
      Real.sin y ^ 2 ≤ y * Real.sin y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Real.sin_le a) (Real.sin_nonneg_of_nonneg_of_le_pi a b)
  rcases le_total 0 x with h | h
  · exact aux x h h₂
  · simpa using aux (-x) (by linarith) (by linarith)

/-- The holomorphic kernel has real part at least the reciprocal distance. -/
lemma bound_kernel {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    1 / ‖1 - z‖ ≤
      (((1 - (Real.log (1 - r) : ℂ)) + Complex.log (1 - z)) / (1 - z)).re := by
  let w : ℂ := 1 - z
  have hp : 0 < 1 - r := sub_pos.mpr hr
  have hw : 1 - r ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    exact le_trans (by linarith : 1 - r ≤ 1 - ‖z‖) h
  have hn := hp.trans_le hw
  have hwr : 0 ≤ w.re := by
    simp only [w, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  have ht := sin_sq_le_arg w.arg (Complex.neg_pi_lt_arg w).le (Complex.arg_le_pi w)
  rw [Complex.sin_arg] at ht
  field_simp at ht
  have hl := Real.log_le_log hp hw
  change 1 / ‖w‖ ≤ (((1 - (Real.log (1 - r) : ℂ)) + Complex.log w) / w).re
  simp only [Complex.div_re, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.ofReal_re, Complex.log_re, Complex.add_im, Complex.sub_im, Complex.one_im,
    Complex.ofReal_im, Complex.log_im, Complex.normSq_eq_norm_sq]
  field_simp
  nlinarith [Complex.sq_norm_sub_sq_re w, mul_le_mul_of_nonneg_right (Complex.re_le_norm w) hwr,
    mul_le_mul_of_nonneg_right hl hwr, mul_le_mul_of_nonneg_right hl (mul_nonneg hwr hn.le)]

lemma one_sub_pow_nonzero {z : ℂ} (hz : ‖z‖ < 1) {k : ℕ} (hk : k ≠ 0) : 1 - z^k ≠ 0 := by
  intro h
  have h' : ‖z^k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hk
  rw [← sub_eq_zero.mp h, norm_one] at h'
  exact lt_irrefl _ h'

lemma kernel_diff (r : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ =>
      ((1 - (Real.log (1 - r) : ℂ)) + Complex.log (1 - z)) / (1 - z)) (Metric.ball 0 1) := by
  have h : DifferentiableOn ℂ (fun z : ℂ => 1 - z) (Metric.ball 0 1) :=
    differentiableOn_id.const_sub 1
  refine ((h.clog ?_).const_add _).div h ?_
  · intro z hz
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact mem_ball_zero_iff.mp hz)
  · intro z hz
    simpa using one_sub_pow_nonzero (mem_ball_zero_iff.mp hz) (k := 1) one_ne_zero

/-- Sum powers over the factors of a finite Pochhammer symbol before bounding them. -/
lemma log_coeff_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) (n k : ℕ) :
    (∑ j ∈ Finset.range n, (z ^ (j + 1)) ^ (k + 1) / ((k : ℂ) + 1)).re ≤
      (2 * (r ^ (k + 1) / ((k : ℝ) + 1))) * (1 / ‖1 - z ^ (k + 1)‖) := by
  let x := z ^ (k + 1)
  have hx : ‖x‖ ≤ r ^ (k + 1) := by
    rw [show x = _ from rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have h0 : 0 ≤ r := (norm_nonneg _).trans hz
  have hx1 : ‖x‖ < 1 := hx.trans_lt (pow_lt_one₀ h0 hr (Nat.succ_ne_zero _))
  have hn : x ≠ 1 := fun h => by rw [h, norm_one] at hx1; exact lt_irrefl _ hx1
  have ht : ‖x ^ n - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_one]
    linarith [show ‖x‖ ^ n ≤ 1 from pow_le_one₀ (norm_nonneg x) hx1.le]
  have hE (j : ℕ) : (z ^ (j + 1)) ^ (k + 1) = x ^ j * x := by
    rw [← pow_succ, ← pow_mul, Nat.mul_comm]
    exact pow_mul z _ _
  have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    exact_mod_cast (Complex.norm_of_nonneg (show (0 : ℝ) ≤ k + 1 by positivity))
  refine (Complex.re_le_norm _).trans ?_
  simp_rw [hE]
  rw [← Finset.sum_div, ← Finset.sum_mul, geom_sum_eq hn n, norm_div, norm_mul,
    norm_div, hden, norm_sub_rev x]
  calc
    _ ≤ (2 / ‖1 - x‖) * r ^ (k + 1) / (k + 1 : ℝ) := by gcongr
    _ = _ := by dsimp [x]; ring

lemma log_poch_sum {z : ℂ} (hz : ‖z‖ < 1) (n : ℕ) :
    HasSum (fun k : ℕ =>
      (∑ j ∈ Finset.range n, (z ^ (j + 1)) ^ (k + 1) / ((k : ℂ) + 1)).re)
      (-Real.log ‖qPochhammer z 1 n‖) := by
  have h : HasSum (fun k : ℕ =>
        ∑ j ∈ Finset.range n, (z ^ (j + 1)) ^ (k + 1) / ((k : ℂ) + 1))
      (∑ j ∈ Finset.range n, -Complex.log (1 - z ^ (j + 1))) := by
    refine hasSum_sum (f := fun j k : ℕ => (z ^ (j + 1)) ^ (k + 1) / ((k : ℂ) + 1)) ?_
    intro j _
    exact Complex.hasSum_taylorSeries_neg_log' (by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero _))
  have hne (j : ℕ) (_ : j ∈ Finset.range n) : ‖1 - z ^ (j + 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_pow_nonzero hz (Nat.succ_ne_zero _))
  have h' := Complex.hasSum_re h
  simp only [qPochhammer, one_mul, norm_prod, Real.log_prod hne]
  simpa only [Complex.re_sum, Complex.neg_re, Complex.log_re, Finset.sum_neg_distrib] using h'

/-- A common holomorphic upper bound for all finite reciprocal products. -/
lemma poch_majorant {r ρ : ℝ} (hr : 0 < r) (h : r < ρ) (hρ : ρ < 1) :
    ∃ W : ℂ → ℂ, DifferentiableOn ℂ W (Metric.ball 0 ρ) ∧
      (W 0).re = 2 * (-Real.log (1-r)) * (1 - Real.log (1-r)) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ∀ n : ℕ,
        ‖(qPochhammer z 1 n)⁻¹‖ ≤ Real.exp (W z).re := by
  let K (z : ℂ) := ((1 - (Real.log (1 - r) : ℂ)) + Complex.log (1 - z)) / (1 - z)
  have kd : DifferentiableOn ℂ K (Metric.ball 0 1) := kernel_diff r
  let w (k : ℕ) : ℝ := 2 * (r ^ (k+1) / ((k : ℝ)+1))
  let f (k : ℕ) (z : ℂ) := (w k : ℂ) * K (z ^ (k+1))
  have hw : HasSum w (2 * (-Real.log (1-r))) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hr]; exact h.trans hρ)).mul_left 2
  have hw0 (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (kd.continuousOn.mono (Metric.closedBall_subset_ball hρ))
  have hbound (k : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) ρ) :
      ‖f k z‖ ≤ w k * C := by
    have hz' := mem_ball_zero_iff.mp hz
    rw [show f k z = _ from rfl, norm_mul, Complex.norm_of_nonneg (hw0 k)]
    apply mul_le_mul_of_nonneg_left _ (hw0 k)
    apply hC
    rw [mem_closedBall_zero_iff, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (hz'.trans hρ).le (Nat.succ_ne_zero _)).trans hz'.le
  refine ⟨fun z => ∑' k, f k z, ?_, ?_, ?_⟩
  · apply Complex.differentiableOn_tsum_of_summable_norm (hw.summable.mul_right C)
      _ Metric.isOpen_ball hbound
    intro k
    refine (kd.comp (differentiable_pow (k+1)).differentiableOn ?_).const_mul (w k : ℂ)
    intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ((mem_ball_zero_iff.mp hz).trans hρ) (Nat.succ_ne_zero _)
  · have hzero (k : ℕ) : f k 0 = (w k : ℂ) * K 0 := by simp [f]
    simp_rw [hzero]
    rw [((Complex.hasSum_ofReal.mpr hw).mul_right (K 0)).tsum_eq]
    simp [K]
  · intro z hz n
    have hz' : z ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr (hz.trans_lt h)
    have hf : Summable (fun k => f k z) :=
      .of_norm_bounded (hw.summable.mul_right C) (fun k => hbound k z hz')
    have hlt := hz.trans_lt (h.trans hρ)
    have hle : -Real.log ‖qPochhammer z 1 n‖ ≤ (∑' k, f k z).re := by
      refine hasSum_le ?_ (log_poch_sum hlt n) (Complex.hasSum_re hf.hasSum)
      intro k
      have ha : ‖z ^ (k+1)‖ ≤ r := by
        rw [norm_pow]
        exact (pow_le_of_le_one (norm_nonneg _) hlt.le (Nat.succ_ne_zero _)).trans hz
      refine (log_coeff_bound hz (h.trans hρ) n k).trans ?_
      simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (bound_kernel (h.trans hρ) ha) (hw0 k)
    have hne : qPochhammer z 1 n ≠ 0 := by
      simp only [qPochhammer, one_mul]
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => one_sub_pow_nonzero hlt (Nat.succ_ne_zero _))
    simpa only [norm_inv, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hne)] using
      (Real.exp_le_exp.mpr hle)

lemma p_step (q : ℂ) (d n : ℕ) : qPochhammer q d n = qPochhammer (q ^ d) 1 n := by
  simp only [qPochhammer, pow_mul, one_mul]

lemma p_ne {q : ℂ} (h : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    qPochhammer q d n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ =>
    one_sub_pow_nonzero h (Nat.mul_pos hd (Nat.succ_pos j)).ne'

lemma p_diff (d n : ℕ) : Differentiable ℂ (fun q : ℂ => qPochhammer q d n) :=
  Differentiable.fun_finsetProd (f := fun j q => 1 - q ^ (d * (j + 1)))
    (fun _ _ => (differentiable_const _).sub (differentiable_pow _))

lemma uniform_products {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, ‖q‖ ≤ r → ∀ d : ℕ, 0 < d → ∀ n,
      ‖(qPochhammer q d n)⁻¹‖ ≤ B := by
  obtain ⟨ρ,h,hρ⟩ := exists_between hr1
  obtain ⟨W,hW,_,hB⟩ := poch_majorant hr h hρ
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hW.continuousOn.mono (Metric.closedBall_subset_ball h))
  refine ⟨Real.exp C, (Real.exp_pos _).le, ?_⟩
  intro q hq d hd n
  have hp : ‖q ^ d‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (hq.trans hr1.le) hd.ne').trans hq
  rw [p_step]
  exact (hB _ hp n).trans (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans
    (hC _ (mem_closedBall_zero_iff.mpr hp))))

lemma rr_term {q : ℂ} {r B : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1)
    (hB : ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ B) (a n : ℕ) :
    ‖q ^ (n ^ 2 + a*n) / qPochhammer q 1 n‖ ≤ r ^ n * B := by
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have h0 := (norm_nonneg _).trans hq
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg q) hq _).trans
    (pow_le_pow_of_le_one h0 hr.le (by nlinarith [Nat.zero_le (a*n)]))) (hB n)
      (norm_nonneg _) (pow_nonneg h0 _)

lemma nahm_term {q : ℂ} {r A B : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1)
    (hA : ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ A)
    (hB : ∀ n, ‖(qPochhammer q 31 n)⁻¹‖ ≤ B) (a b i j : ℕ) :
    ‖q ^ (3*i^2+31*i*j+93*j^2+a*i+b*j) / (qPochhammer q 1 i * qPochhammer q 31 j)‖
      ≤ (r ^ i * A) * (r ^ j * B) := by
  have h0 := (norm_nonneg _).trans hq
  have hA0 := (norm_nonneg _).trans (hA i)
  have hdeg : i+j ≤ 3*i^2+31*i*j+93*j^2+a*i+b*j := by
    nlinarith [Nat.zero_le (a*i), Nat.zero_le (b*j), Nat.zero_le (i*j)]
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_pow, norm_mul,
    mul_mul_mul_comm (r^i) A, ← pow_add]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg q) hq _).trans
    (pow_le_pow_of_le_one h0 hr.le hdeg)) (mul_le_mul (hA i) (hB j) (norm_nonneg _) hA0)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg h0 _)

lemma sum_majorant {ι : Type} {f : ι → ℂ} {g : ι → ℝ} (hs : Summable g)
    (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have ht := (Summable.of_norm_bounded hs h).norm
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum h hs)

lemma norm_rr {q : ℂ} {r B : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1)
    (hB : ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ B) (a : ℕ) :
    ‖rogersRamanujan q a‖ ≤ (1-r)⁻¹ * B := by
  have h0 := (norm_nonneg _).trans hq
  have hs := (hasSum_geometric_of_lt_one h0 hr).mul_right B
  exact (sum_majorant hs.summable (rr_term hq hr hB a)).trans_eq hs.tsum_eq

lemma norm_nahm {q : ℂ} {r A B : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1)
    (hA : ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ A)
    (hB : ∀ n, ‖(qPochhammer q 31 n)⁻¹‖ ≤ B) (a b : ℕ) :
    ‖nahm q a b‖ ≤ ((1-r)⁻¹ * A) * ((1-r)⁻¹ * B) := by
  have h0 := (norm_nonneg _).trans hq
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hs := hasSum_geometric_of_lt_one h0 hr
  have ha := hs.mul_right A
  have hb := hs.mul_right B
  have ht := ha.summable.mul_of_nonneg hb.summable (fun n => by positivity)
    (fun n => by positivity)
  rw [← ha.tsum_eq, ← hb.tsum_eq, ha.summable.tsum_mul_tsum hb.summable ht]
  exact sum_majorant ht (fun ⟨i,j⟩ => nahm_term hq hr hA hB a b i j)

/- The holomorphy argument uses the same locally uniform convergence criterion as
   the earlier reduction R1, with geometric majorants from the kernel estimate.
   Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2609.28509.R1.lean -/
lemma diff_rr (a : ℕ) :
    DifferentiableOn ℂ (fun q => rogersRamanujan q a) (Metric.ball 0 1) := by
  intro q hq
  obtain ⟨r,h,h'⟩ := exists_between (mem_ball_zero_iff.mp hq)
  have hr := (norm_nonneg q).trans_lt h
  obtain ⟨B,_,hB⟩ := uniform_products hr h'
  have H : DifferentiableOn ℂ (fun z => rogersRamanujan z a) (Metric.ball 0 r) := by
    unfold rogersRamanujan
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hr.le h').mul_right B) ?_ Metric.isOpen_ball ?_
    · intro n
      exact (differentiable_pow _).differentiableOn.div (p_diff 1 n).differentiableOn
        (fun _ hz => p_ne ((mem_ball_zero_iff.mp hz).trans h') one_pos n)
    · intro n z hz
      have hzr := (mem_ball_zero_iff.mp hz).le
      exact rr_term hzr h' (hB z hzr 1 one_pos) a n
  exact (H.differentiableAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr h))).differentiableWithinAt

lemma diff_nahm (a b : ℕ) :
    DifferentiableOn ℂ (fun q => nahm q a b) (Metric.ball 0 1) := by
  intro q hq
  obtain ⟨r,h,h'⟩ := exists_between (mem_ball_zero_iff.mp hq)
  have hr := (norm_nonneg q).trans_lt h
  obtain ⟨B,h0,hB⟩ := uniform_products hr h'
  have hs := (summable_geometric_of_lt_one hr.le h').mul_right B
  have ht := hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)
  have H : DifferentiableOn ℂ (fun z => nahm z a b) (Metric.ball 0 r) := by
    unfold nahm
    refine Complex.differentiableOn_tsum_of_summable_norm ht ?_ Metric.isOpen_ball ?_
    · rintro ⟨i,j⟩
      refine (differentiable_pow _).differentiableOn.div
        ((p_diff 1 i).mul (p_diff 31 j)).differentiableOn ?_
      intro z hz
      have hz1 := (mem_ball_zero_iff.mp hz).trans h'
      exact mul_ne_zero (p_ne hz1 one_pos i) (p_ne hz1 (by norm_num) j)
    · rintro ⟨i,j⟩ z hz
      have hzr := (mem_ball_zero_iff.mp hz).le
      exact nahm_term hzr h' (hB z hzr 1 one_pos) (hB z hzr 31 (by norm_num)) a b i j
  exact (H.differentiableAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr h))).differentiableWithinAt

lemma pow_maps_ball {r : ℝ} (hr : r ≤ 1) {d : ℕ} (hd : 0 < d) :
    Set.MapsTo (fun q : ℂ => q ^ d) (Metric.ball 0 r) (Metric.ball 0 r) := by
  intro q hq
  rw [mem_ball_zero_iff] at hq ⊢
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hq.le.trans hr) hd.ne').trans_lt hq

lemma analytic_sums :
    AnalyticOnNhd ℂ (fun q : ℂ => nahm q 0 0 + q^2 * nahm q 5 31 +
        q^8 * nahm q 9 62 + q^9 * nahm q 11 62) (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ (fun q : ℂ => rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
        q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1) (Metric.ball 0 1) := by
  have rr (a : ℕ) : DifferentiableOn ℂ (fun q : ℂ => rogersRamanujan (q^31) a)
      (Metric.ball 0 1) :=
    (diff_rr a).comp (differentiable_pow 31).differentiableOn (pow_maps_ball le_rfl (by norm_num))
  constructor
  · exact ((((diff_nahm 0 0).add
        ((differentiable_pow 2).differentiableOn.mul (diff_nahm 5 31))).add
        ((differentiable_pow 8).differentiableOn.mul (diff_nahm 9 62))).add
        ((differentiable_pow 9).differentiableOn.mul (diff_nahm 11 62))).analyticOnNhd
          Metric.isOpen_ball
  · exact (((diff_rr 1).mul (rr 0)).sub
        (((differentiable_pow 6).differentiableOn.mul (diff_rr 0)).mul (rr 1))).analyticOnNhd
          Metric.isOpen_ball

lemma at_zero_rr (a : ℕ) : rogersRamanujan 0 a = 1 := by
  unfold rogersRamanujan
  rw [tsum_eq_single 0]
  · simp [qPochhammer]
  · intro n hn
    have hp : n ^ 2 + a * n ≠ 0 := by positivity
    rw [zero_pow hp, zero_div]

lemma at_zero_nahm : nahm 0 0 0 = 1 := by
  unfold nahm
  rw [tsum_eq_single (0,0)]
  · simp [qPochhammer]
  · rintro ⟨i,j⟩ h
    have hp : 3*i^2 + 31*i*j + 93*j^2 + 0*i + 0*j ≠ 0 := by
      by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj => h (by simp [hi,hj])
        positivity
      · positivity
    dsimp only
    rw [zero_pow hp, zero_div]

lemma norm_weight {q z : ℂ} (hq : ‖q‖ ≤ 1) (k : ℕ) : ‖q ^ k * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)

lemma combined_bound {q : ℂ} {r A B : ℝ} (hq : ‖q‖ ≤ r) (hr : r < 1)
    (hA : ∀ n, ‖(qPochhammer q 1 n)⁻¹‖ ≤ A)
    (hB : ∀ n, ‖(qPochhammer (q^31) 1 n)⁻¹‖ ≤ B) :
    ‖nahm q 0 0 + q^2 * nahm q 5 31 + q^8 * nahm q 9 62 + q^9 * nahm q 11 62‖ +
    ‖rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
      q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1‖ ≤
    6 * (((1-r)⁻¹ * A) * ((1-r)⁻¹ * B)) := by
  have hq1 := hq.trans hr.le
  have hp : ‖q ^ 31‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hq1 (by norm_num : (31 : ℕ) ≠ 0)).trans hq
  have hB' : ∀ n, ‖(qPochhammer q 31 n)⁻¹‖ ≤ B := by
    intro n
    rw [p_step q 31]
    exact hB n
  have hn := norm_nahm hq hr hA hB'
  have hprod (a b : ℕ) : ‖rogersRamanujan q a * rogersRamanujan (q^31) b‖ ≤
      ((1-r)⁻¹ * A) * ((1-r)⁻¹ * B) := by
    rw [norm_mul]
    exact mul_le_mul (norm_rr hq hr hA a) (norm_rr hp hr hB b) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_rr hq hr hA a))
  rw [mul_assoc (q ^ 6)]
  refine (add_le_add (norm_add_le _ _) (norm_sub_le _ _)).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _)
    ((norm_weight hq1 9).trans (hn 11 62))) (add_le_add (hprod 1 0)
    ((norm_weight hq1 6).trans (hprod 0 1)))).trans ?_
  have hh := (norm_add_le _ _).trans
    (add_le_add (hn 0 0) ((norm_weight hq1 2).trans (hn 5 31)))
  linarith only [hh, (norm_weight hq1 8).trans (hn 9 62)]

/-- The circle means of the positive logarithms are bounded by the center value
    of the real part of this holomorphic function. -/
lemma growth_condition (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (Metric.closedBall 0 r) ∧
      (W 0).re ≤ 12 * (1 - Real.log (1 - r))^2 ∧
      ∀ q : ℂ, ‖q‖ ≤ r → 0 ≤ (W q).re ∧
        ‖nahm q 0 0 + q^2 * nahm q 5 31 + q^8 * nahm q 9 62 + q^9 * nahm q 11 62‖ +
        ‖rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
          q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1‖ ≤ Real.exp (W q).re := by
  obtain ⟨ρ,h,hρ⟩ := exists_between hr1
  obtain ⟨F,hF,h0,hB⟩ := poch_majorant hr h hρ
  let b := Real.log 6 + (-Real.log (1-r)) + (-Real.log (1-r))
  let W (z : ℂ) := (b : ℂ) + F z + F (z^31)
  have hpos := sub_pos.mpr hr1
  have hlog := Real.log_nonpos hpos.le (by linarith)
  refine ⟨W, ?_, ?_, ?_⟩
  · have hp : DifferentiableOn ℂ (fun z : ℂ => F (z^31)) (Metric.ball 0 ρ) :=
      hF.comp (differentiable_pow 31).differentiableOn (pow_maps_ball hρ.le (by norm_num))
    exact (((hF.const_add (b : ℂ)).add hp).analyticOnNhd Metric.isOpen_ball).mono
      (Metric.closedBall_subset_ball h)
  · simp only [W, zero_pow (by norm_num : (31 : ℕ) ≠ 0), Complex.add_re,
      Complex.ofReal_re, h0, b]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6),
      sq_nonneg (Real.log (1-r))]
  intro q hq
  have hp : ‖q ^ 31‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (hq.trans hr1.le) (by norm_num : (31 : ℕ) ≠ 0)).trans hq
  have hn (z : ℂ) (hz : ‖z‖ ≤ r) : 0 ≤ (F z).re := by
    apply Real.exp_le_exp.mp
    simpa [qPochhammer] using hB z hz 0
  constructor
  · simp only [W, Complex.add_re, Complex.ofReal_re, b]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6), hn q hq, hn (q^31) hp]
  · refine (combined_bound hq hr1 (hB q hq) (hB _ hp)).trans_eq ?_
    simp only [W, b, Complex.add_re, Complex.ofReal_re, Real.exp_add, Real.exp_neg,
      Real.exp_log hpos, Real.exp_log (by norm_num : (0 : ℝ) < 6)]
    ring

/-- Division is stable under small numerator and denominator errors when
    the model denominator stays away from zero. -/
lemma ratio_bound {A B u v : ℂ} {X Y : ℝ}
    (hu : ‖A - u‖ ≤ X) (hv : ‖B - v‖ ≤ Y) (hB : 1/2 ≤ ‖B‖)
    (hv0 : v ≠ 0) (huv : ‖u / v‖ ≤ 2) :
    ‖A / B - u / v‖ ≤ 2 * (X + 2*Y) := by
  have hB0 : 0 < ‖B‖ := by linarith
  have hne := norm_pos_iff.mp hB0
  have heq : A / B - u / v = ((A-u) - (u/v)*(B-v)) / B := by
    field_simp
    ring
  rw [heq, norm_div, div_le_iff₀ hB0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hx := (norm_nonneg _).trans hu
  have hy := (norm_nonneg _).trans hv
  refine (add_le_add hu (mul_le_mul huv hv (norm_nonneg _) (by norm_num))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*(X + 2*Y) by positivity)]

lemma rate_limit {δ : ℝ} (hδ : 0 < δ) {L : ℕ} (hL : 0 < L) :
    Tendsto (fun h : ℝ => Real.exp (-(δ/(L:ℝ)^2) * h⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
    (show 0 < δ/(L:ℝ)^2 by positivity)
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

lemma rate_mono {δ δ' h : ℝ} (hδ : δ ≤ δ') (hh : 0 < h) (L : ℕ) :
    Real.exp (-(δ'/(L:ℝ)^2) * h⁻¹) ≤ Real.exp (-(δ/(L:ℝ)^2) * h⁻¹) := by
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right hδ (sq_nonneg _))) (by positivity)

lemma preserves_ratio (a b : ℂ) (x y h : ℝ) :
    (a * (Real.exp (x*h) : ℂ)) / (b * (Real.exp (y*h) : ℂ)) =
      (a/b) * (Real.exp ((x-y)*h) : ℂ) := by
  rw [sub_mul, Real.exp_sub, Complex.ofReal_div, mul_div_mul_comm]

lemma model_limit {a : ℂ} (ha : ‖a‖ = 1) (x : ℝ) :
    Tendsto (fun h : ℝ => ‖a * (Real.exp (x*h) : ℂ)‖) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun t : ℝ => ‖a * (Real.exp (x*t) : ℂ)‖) := by fun_prop
  simpa [ha] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma quotient_expansion {F G s : ℝ → ℂ} {a b : ℂ} {x y M N δ δ₁ δ₂ : ℝ} {L : ℕ}
    (hL : 0 < L) (hδ : 0 < δ) (h₁ : δ ≤ δ₁) (h₂ : δ ≤ δ₂)
    (hs : ∀ h, s h ≠ 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hF : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖s h * F h - a * (Real.exp (x*h) : ℂ)‖ ≤
        M * Real.exp (-(δ₁/(L:ℝ)^2) * h⁻¹))
    (hG : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖s h * G h - b * (Real.exp (y*h) : ℂ)‖ ≤
        N * Real.exp (-(δ₂/(L:ℝ)^2) * h⁻¹)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, G h ≠ 0 ∧
      ‖F h / G h - (a/b) * (Real.exp ((x-y)*h) : ℂ)‖ ≤
      (2*(M+2*N)) * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹) := by
  have hab : ‖a/b‖ = 1 := by rw [norm_div, ha, hb, div_one]
  have ht : Tendsto (fun h : ℝ => N * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (rate_limit hδ hL).const_mul N
  filter_upwards [self_mem_nhdsWithin, hF, hG,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (model_limit hb y).eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)),
    (model_limit hab (x-y)).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with h hh hf hg he hv hu
  have ha' := hf.trans (mul_le_mul_of_nonneg_left (rate_mono h₁ hh L) hM)
  have hb' := hg.trans (mul_le_mul_of_nonneg_left (rate_mono h₂ hh L) hN)
  have hB : 1/2 ≤ ‖s h * G h‖ := by
    have hk := norm_le_norm_sub_add (b * (Real.exp (y*h) : ℂ)) (s h * G h)
    rw [norm_sub_rev] at hk
    linarith
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have hv0 : b * (Real.exp (y*h) : ℂ) ≠ 0 :=
    mul_ne_zero hb0 (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  constructor
  · intro hz
    rw [hz, mul_zero, norm_zero] at hB
    norm_num at hB
  · have hq := ratio_bound ha' hb' hB hv0 (by rw [preserves_ratio]; exact hu.le)
    rw [mul_div_mul_left _ _ (hs h), preserves_ratio] at hq
    exact hq.trans_eq (by ring)

/-- The disk form of harmonic rigidity. A nonnegative harmonic majorant of the
positive logarithms on each smaller disk has circle mean equal to its center
value, so the majorant hypothesis is sufficient for the mean bound in Theorem 1
of Hakimoglu-Brown, hexagon 2612.02952v1. -/
def H1 : Prop :=
  ∀ f g : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 1) →
    AnalyticOnNhd ℂ g (Metric.ball 0 1) → f 0 = 1 → g 0 = 1 →
    (∀ z : ℂ, ‖z‖ < 1 → analyticOrderAt f z = analyticOrderAt g z) →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ W : ℂ → ℂ, AnalyticOnNhd ℂ W (Metric.closedBall 0 r) ∧
      (W 0).re ≤ 12 * (1 - Real.log (1 - r))^2 ∧
      ∀ z : ℂ, ‖z‖ ≤ r → 0 ≤ (W z).re ∧ ‖f z‖ + ‖g z‖ ≤ Real.exp (W z).re) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L → ∀ ξ : ℂ, IsPrimitiveRoot ξ L →
      ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ b M : ℝ, 0 ≤ M ∧
        ∀ᶠ h : ℝ in 𝓝[>] 0,
          let z := ξ * (Real.exp (-h) : ℂ)
          g z ≠ 0 ∧ ‖f z / g z - a * (Real.exp (b*h) : ℂ)‖ ≤
            M * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹)) →
    ∀ q : ℂ, ‖q‖ < 1 → f q = g q

/-- Multiplicities of the two functions in the open disk. -/
def H2 : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    analyticOrderAt (fun q : ℂ => nahm q 0 0 + q^2 * nahm q 5 31 +
      q^8 * nahm q 9 62 + q^9 * nahm q 11 62) z =
    analyticOrderAt (fun q : ℂ => rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
      q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1) z

/-- Cusp estimate for the sum side. The order of the second base is L/gcd(L,31). -/
def H3 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L → ∀ ξ : ℂ, IsPrimitiveRoot ξ L →
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ b M : ℝ, 0 ≤ M ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let q := ξ * (Real.exp (-h) : ℂ)
        let s := Real.exp (-(4 * Real.pi^2 * (Nat.gcd L 31 : ℝ)) / (93 * (L:ℝ)^2 * h))
        ‖(s : ℂ) * (nahm q 0 0 + q^2 * nahm q 5 31 + q^8 * nahm q 9 62 + q^9 * nahm q 11 62) -
          a * (Real.exp (b*h) : ℂ)‖ ≤ M * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹)

/-- Cusp estimate for the Rogers–Ramanujan side, via Proposition 3.2 of arXiv 2609.28509. -/
def H4 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L : ℕ, 0 < L → ∀ ξ : ℂ, IsPrimitiveRoot ξ L →
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let q := ξ * (Real.exp (-h) : ℂ)
        let s := Real.exp (-(4 * Real.pi^2 * (Nat.gcd L 31 : ℝ)) / (93 * (L:ℝ)^2 * h))
        ‖(s : ℂ) * (rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
          q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1) -
          a * (Real.exp ((-(1:ℝ)/3)*h) : ℂ)‖ ≤ M * Real.exp (-(δ/(L:ℝ)^2) * h⁻¹)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2609_28509.main := by
  intro h1 h2 h3 h4
  let f (q : ℂ) := nahm q 0 0 + q^2 * nahm q 5 31 + q^8 * nahm q 9 62 + q^9 * nahm q 11 62
  let g (q : ℂ) := rogersRamanujan q 1 * rogersRamanujan (q^31) 0 -
      q^6 * rogersRamanujan q 0 * rogersRamanujan (q^31) 1
  refine h1 f g analytic_sums.1 analytic_sums.2 ?_ ?_ h2 growth_condition ?_
  · simp [f, at_zero_nahm]
  · simp [g, at_zero_rr]
  obtain ⟨δ₁,hδ₁,hC⟩ := h3
  obtain ⟨δ₂,hδ₂,hU⟩ := h4
  have hδ := lt_min hδ₁ hδ₂
  refine ⟨min δ₁ δ₂,hδ,?_⟩
  intro L hL ξ hξ
  obtain ⟨a,ha,x,M,hM,hF⟩ := hC L hL ξ hξ
  obtain ⟨b,hb,N,hN,hG⟩ := hU L hL ξ hξ
  refine ⟨a/b, by rw [norm_div, ha, hb, div_one], x - (-1/3), 2*(M+2*N), by positivity, ?_⟩
  exact quotient_expansion
    (F := fun h => f (ξ * (Real.exp (-h) : ℂ))) (G := fun h => g (ξ * (Real.exp (-h) : ℂ)))
    (s := fun h => (Real.exp (-(4 * Real.pi^2 * (Nat.gcd L 31 : ℝ)) /
        (93 * (L:ℝ)^2 * h)) : ℂ))
    (x := x) (y := -1/3) hL hδ (min_le_left _ _) (min_le_right _ _)
    (fun _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ha hb hM hN hF hG

end OMA.R_arxiv_2609_28509_R2
