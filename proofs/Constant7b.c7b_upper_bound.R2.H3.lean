import OMAReductions.R_Constant7b_c7b_upper_bound_R2
import Mathlib
/-!
本步把 H1 与 H2 封装成局部假设 AnalyticData。通过椭圆曲线上的
接触阶估计证明插值矩阵满秩，再比较非零子式的高度下界与解析上界。
整数参数使用竖直次数 64M、初始阶数尺度 24t、分离常数 65000t³。
区间运算对整个次数范围验证余量，所需的最小公倍数估计由
Chebyshev.psi_le 直接推出。最后只取方格情形。

改编自 Prajay Basu, github.com/prajaybasu/gamma-measure, 8ffad043。
适配 Lean 4.33.1 并重新选取估计常数。
Gamma irrationality measures
Copyright (c) 2026 Prajay Basu

Original contributions are supplied under the MIT License in LICENSE.
The following adaptations retain the Apache License, Version 2.0. Its
full text is included in Constant7b.c7b_upper_bound.R2.H1.lean.

Shawn Krisman and contributors, telaviv/waldschmidt-subgroup-theorem
https://github.com/telaviv/waldschmidt-subgroup-theorem
Revision e116a28c34810a802868965d00d2ae986fa627e7
The files under lean/LSG/ and the adaptations in GammaCMPeriods.lean
and GammaAnalyticRows.lean use this work. Changes include module and
Mathlib API updates and normalization to full periods.


MIT License
Copyright (c) 2026 Prajay Basu
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.
THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
noncomputable section
section
open Module Filter
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
def zetaSummand (l z : ℂ) : ℂ := 1 / (z - l) + 1 / l + z / l ^ 2
lemma zetaSummand_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) :
    zetaSummand l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  unfold zetaSummand
  field_simp
  ring
lemma zetaSummand_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ)
    (h : 2 * r ≤ ‖l‖) : ‖zetaSummand l z‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hzl : z ≠ l := by rintro rfl; linarith
  have hzl' : ‖l‖ / 2 ≤ ‖z - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l z
    linarith
  rw [zetaSummand_eq l z hl hzl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_le_iff₀ (mul_pos (by positivity) (by linarith))]
  have hz2 : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖z‖ ^ 2 ≤ r ^ 2 := hz2
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖z - l‖) := by gcongr
def zeta (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand l z
lemma hasSumLocallyUniformly_zeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zetaSummand l z) (zeta L) := by
  refine PeriodPair.hasSumLocallyUniformly_aux L (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zetaSummand_bound r hr s hs l h
lemma hasSum_zeta (z : ℂ) : HasSum (fun l : L.lattice ↦ zetaSummand l z) (zeta L z) :=
  (hasSumLocallyUniformly_zeta L).hasSum
lemma summable_zetaSummand (z : ℂ) : Summable (fun l : L.lattice ↦ zetaSummand l z) :=
  (hasSum_zeta L z).summable
lemma isOpen_compl_coe_lattice : IsOpen (L.latticeᶜ : Set ℂ) :=
  L.isClosed_lattice.isOpen_compl
lemma hasDerivAt_zetaSummand (l x : ℂ) (hxl : x - l ≠ 0) :
    HasDerivAt (zetaSummand l) (-(1 / (x - l) ^ 2 - 1 / l ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const _
  have h2 : HasDerivAt (fun y : ℂ ↦ 1 / (y - l)) (-(1 : ℂ) / (x - l) ^ 2) x := by
    have := h1.inv hxl
    simp only [one_div]
    exact this
  have h3 : HasDerivAt (fun y : ℂ ↦ y / l ^ 2) (1 / l ^ 2) x :=
    (hasDerivAt_id x).div_const _
  have h4 : HasDerivAt (fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2)
      (-(1 : ℂ) / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
    (h2.add (hasDerivAt_const x (1 / l))).add h3
  have : zetaSummand l = fun y ↦ 1 / (y - l) + 1 / l + y / l ^ 2 := rfl
  rw [this]
  convert h4 using 1
  ring
lemma sub_coe_ne_zero {x : ℂ} (hx : x ∉ L.lattice) (l : L.lattice) : x - l ≠ 0 :=
  fun e ↦ hx (by rw [sub_eq_zero.mp e]; exact l.property)
lemma differentiableOn_zetaSummand (l : L.lattice) :
    DifferentiableOn ℂ (zetaSummand l) L.latticeᶜ := fun x hx ↦
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).differentiableAt.differentiableWithinAt
lemma deriv_zetaSummand (l : L.lattice) (x : ℂ) (hx : x ∉ L.lattice) :
    deriv (zetaSummand l) x = -(1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) :=
  (hasDerivAt_zetaSummand l x (sub_coe_ne_zero L hx l)).deriv
lemma differentiableOn_zeta : DifferentiableOn ℂ (zeta L) L.latticeᶜ := by
  refine (hasSumLocallyUniformly_zeta L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i)
    (isOpen_compl_coe_lattice L)
lemma hasSumLocallyUniformly_neg_weierstrassP :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
      (fun z ↦ -℘[L] z) := by
  have := PeriodPair.hasSumLocallyUniformly_aux L
    (fun (l : L.lattice) (z : ℂ) ↦ -(1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2))
    (u := fun r l ↦ 10 * r * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, by
      rintro _ h s hs l rfl
      rw [norm_neg]
      exact PeriodPair.weierstrassP_bound r hr s hs l h⟩
  convert this using 2 with z
  rw [tsum_neg, PeriodPair.weierstrassP]
lemma eqOn_deriv_zeta : Set.EqOn (deriv (zeta L)) (fun z ↦ -℘[L] z) L.latticeᶜ := by
  refine ((hasSumLocallyUniformly_zeta L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) (isOpen_compl_coe_lattice L)).unique ?_
  · exact .fun_sum fun i _ ↦ differentiableOn_zetaSummand L i
  · have := (hasSumLocallyUniformly_neg_weierstrassP L).tendstoLocallyUniformlyOn
      (s := L.latticeᶜ)
    refine this.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum (fun i _ ↦ (differentiableOn_zetaSummand L i x hx).differentiableAt
      ((isOpen_compl_coe_lattice L).mem_nhds hx))]
    exact Finset.sum_congr rfl fun i _ ↦ (deriv_zetaSummand L i x hx).symm
lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) : HasDerivAt (zeta L) (-℘[L] z) z := by
  have hd : DifferentiableAt ℂ (zeta L) z :=
    (differentiableOn_zeta L z hz).differentiableAt ((isOpen_compl_coe_lattice L).mem_nhds hz)
  have := hd.hasDerivAt
  rwa [eqOn_deriv_zeta L hz] at this
lemma zetaSummand_neg (l z : ℂ) : zetaSummand (-l) (-z) = -zetaSummand l z := by
  unfold zetaSummand
  have h1 : -z - -l = -(z - l) := by ring
  rw [h1]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring
lemma zeta_neg (z : ℂ) : zeta L (-z) = -zeta L z := by
  calc zeta L (-z) = ∑' l : L.lattice, zetaSummand ((Equiv.neg L.lattice l : L.lattice) : ℂ) (-z) :=
        ((Equiv.neg L.lattice).tsum_eq (fun l : L.lattice ↦ zetaSummand (l : ℂ) (-z))).symm
    _ = ∑' l : L.lattice, -zetaSummand (l : ℂ) z := by
        congr 1 with l
        simp only [Equiv.neg_apply, NegMemClass.coe_neg, zetaSummand_neg]
    _ = -zeta L z := tsum_neg
end LSG.Weierstrass
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
def weierstrassFactor (u : ℂ) : ℂ := (1 - u) * exp (u + u ^ 2 / 2)
@[simp] lemma weierstrassFactor_zero : weierstrassFactor 0 = 1 := by
  simp [weierstrassFactor]
@[simp] lemma weierstrassFactor_one : weierstrassFactor 1 = 0 := by
  simp [weierstrassFactor]
lemma weierstrassFactor_eq_zero_iff {u : ℂ} : weierstrassFactor u = 0 ↔ u = 1 := by
  rw [weierstrassFactor, mul_eq_zero, sub_eq_zero, or_iff_left (exp_ne_zero _), eq_comm]
lemma differentiable_weierstrassFactor : Differentiable ℂ weierstrassFactor := by
  unfold weierstrassFactor; fun_prop
lemma hasDerivAt_weierstrassFactor (u : ℂ) :
    HasDerivAt weierstrassFactor (-u ^ 2 * exp (u + u ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + u) u :=
    ((hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun v : ℂ ↦ (1 - v) * exp (v + v ^ 2 / 2))
      ((0 - 1) * exp (u + u ^ 2 / 2) + (1 - u) * (exp (u + u ^ 2 / 2) * (1 + u))) u :=
    ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id' u)).mul h1.cexp
  exact h2.congr_deriv (by ring)
lemma logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]
  ring
lemma norm_weierstrassFactor_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖weierstrassFactor u - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [← hw, norm_neg] at hwb
  have hw' : w = log (1 - u) + (u + u ^ 2 / 2) := by
    rw [hw, show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three, ← sub_eq_add_neg]; ring
  have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hwle : ‖w‖ ≤ ‖u‖ ^ 3 := by
    calc ‖w‖ ≤ ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) := by exact_mod_cast hwb
      _ ≤ ‖u‖ ^ 3 * 2 / 3 := by
          norm_num
          gcongr
      _ ≤ ‖u‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg u) 3]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hexp : weierstrassFactor u = exp w := by
    rw [hw', exp_add, exp_log hne, weierstrassFactor]
  rw [hexp]
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (hwle.trans hu3)
    _ ≤ 2 * ‖u‖ ^ 3 := by gcongr
variable (L : PeriodPair)
lemma eventually_le_norm (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  rw [Filter.eventually_cofinite]
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  simp only [Set.mem_ofPred_eq, not_le] at hl
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hl.le
lemma summable_norm_rpow_neg_three :
    Summable (fun l : L.lattice ↦ ‖(l : ℂ)‖ ^ (-3 : ℝ)) :=
  ZLattice.summable_norm_rpow _ _ (by simp; norm_num)
lemma norm_weierstrassFactor_div_sub_one_le {r : ℝ} (hr : 0 < r) {z l : ℂ} (hz : ‖z‖ ≤ r)
    (hl : 2 * r ≤ ‖l‖) : ‖weierstrassFactor (z / l) - 1‖ ≤ 2 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hzl : ‖z / l‖ ≤ r / ‖l‖ := by rw [norm_div]; gcongr
  have hrl : r / ‖l‖ ≤ 1 / 2 := by rw [div_le_iff₀ hl0]; linarith
  refine (norm_weierstrassFactor_sub_one_le (hzl.trans hrl)).trans ?_
  rw [Real.rpow_neg hl0.le, show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ 3 by norm_cast]
  calc 2 * ‖z / l‖ ^ 3 ≤ 2 * (r / ‖l‖) ^ 3 := by gcongr
    _ = 2 * r ^ 3 * (‖l‖ ^ 3)⁻¹ := by field_simp
lemma summable_norm_weierstrassFactor_div_sub_one (z : ℂ) :
    Summable (fun l : L.lattice ↦ ‖weierstrassFactor (z / l) - 1‖) := by
  set r := ‖z‖ + 1
  have hr : 0 < r := by positivity
  refine ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)).of_norm_bounded_eventually ?_
  filter_upwards [eventually_le_norm L (2 * r)] with l hl
  rw [norm_norm]
  exact norm_weierstrassFactor_div_sub_one_le hr (by simp [r]) hl
def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, weierstrassFactor (z / l)
def sigma (z : ℂ) : ℂ := z * sigmaProd L z
lemma hasProdLocallyUniformlyOn_sigmaProd :
    HasProdLocallyUniformlyOn (fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
      (sigmaProd L) Set.univ := by
  have key : HasProdLocallyUniformlyOn
      (fun (l : L.lattice) (z : ℂ) ↦ 1 + (weierstrassFactor (z / l) - 1))
      (fun z ↦ ∏' l : L.lattice, (1 + (weierstrassFactor (z / l) - 1))) Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall 0
    set r := max r₀ 1
    have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.hasProdUniformlyOn_one_add hK
      ((summable_norm_rpow_neg_three L).mul_left (2 * r ^ 3)) ?_ fun l ↦ ?_
    · filter_upwards [eventually_le_norm L (2 * r)] with l hl x hx
      refine norm_weierstrassFactor_div_sub_one_le hr ?_ hl
      have := hr₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    · exact ((differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).sub_const
        _).continuous.continuousOn
  rw [show sigmaProd L = fun z ↦ ∏' l : L.lattice, weierstrassFactor (z / l) from rfl]
  simpa only [add_sub_cancel] using key
lemma differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have := (hasProdLocallyUniformlyOn_sigmaProd L).differentiableOn
    (.of_forall fun s ↦ ?_) isOpen_univ
  · exact fun x ↦ (this x (Set.mem_univ x)).differentiableAt (isOpen_univ.mem_nhds trivial)
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
lemma differentiable_sigma : Differentiable ℂ (sigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)
lemma weierstrassFactor_div_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (l : L.lattice) :
    weierstrassFactor (z / l) ≠ 0 := by
  rw [Ne, weierstrassFactor_eq_zero_iff]
  intro h
  have hl : (l : ℂ) ≠ 0 := by rintro h'; rw [h', div_zero] at h; exact zero_ne_one h
  rw [div_eq_one_iff_eq hl] at h
  exact hz (h ▸ l.property)
lemma sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable
    (f := fun l : L.lattice ↦ weierstrassFactor (z / l) - 1)
    (fun l ↦ by simpa using weierstrassFactor_div_ne_zero L hz l)
    (summable_norm_weierstrassFactor_div_sub_one L z)
  simpa only [add_sub_cancel, sigmaProd] using this
lemma sigmaProd_coe (l : L.lattice) (hl : (l : ℂ) ≠ 0) : sigmaProd L l = 0 :=
  tprod_of_exists_eq_zero ⟨l, by simp [div_self hl]⟩
@[simp] lemma sigmaProd_zero : sigmaProd L 0 = 1 := by
  simp [sigmaProd]
lemma sigma_eq_zero_iff {z : ℂ} : sigma L z = 0 ↔ z ∈ L.lattice := by
  constructor
  · intro h
    by_contra hz
    have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ L.lattice.zero_mem)
    exact mul_ne_zero hz0 (sigmaProd_ne_zero L hz) h
  · intro hz
    by_cases hz0 : z = 0
    · simp [sigma, hz0]
    · simp [sigma, sigmaProd_coe L ⟨z, hz⟩ hz0]
lemma sigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigma L z ≠ 0 :=
  fun h ↦ hz ((sigma_eq_zero_iff L).mp h)
@[simp] lemma sigma_zero : sigma L 0 = 0 := by simp [sigma]
lemma sigma_coe (l : L.lattice) : sigma L l = 0 := (sigma_eq_zero_iff L).mpr l.property
lemma sigmaProd_neg (z : ℂ) : sigmaProd L (-z) = sigmaProd L z := by
  unfold sigmaProd
  rw [← (Equiv.neg L.lattice).tprod_eq (fun l : L.lattice ↦ weierstrassFactor (z / (l : ℂ)))]
  apply tprod_congr
  intro l
  simp only [Equiv.neg_apply, Submodule.coe_neg, div_neg, neg_div]
lemma sigma_neg (z : ℂ) : sigma L (-z) = -sigma L z := by
  simp [sigma, sigmaProd_neg]
lemma hasDerivAt_sigma_zero : HasDerivAt (sigma L) 1 0 := by
  have := (hasDerivAt_id' (0 : ℂ)).mul (differentiable_sigmaProd L 0).hasDerivAt
  simp only [one_mul, zero_mul, add_zero, sigmaProd_zero] at this
  exact this
lemma deriv_sigma_zero : deriv (sigma L) 0 = 1 := (hasDerivAt_sigma_zero L).deriv
lemma hasDerivAt_weierstrassFactor_div (l x : ℂ) :
    HasDerivAt (fun z ↦ weierstrassFactor (z / l))
      (-(x / l) ^ 2 * exp (x / l + (x / l) ^ 2 / 2) * (1 / l)) x := by
  have h := (hasDerivAt_weierstrassFactor (x / l)).comp x ((hasDerivAt_id' x).div_const l)
  exact h
lemma logDeriv_weierstrassFactor_div (l x : ℂ) (hx : x ≠ l) :
    logDeriv (fun z ↦ weierstrassFactor (z / l)) x = if l = 0 then 0 else zetaSummand l x := by
  rw [logDeriv_apply, (hasDerivAt_weierstrassFactor_div l x).deriv]
  split_ifs with hl
  · simp [hl]
  · rw [zetaSummand_eq l x hl hx, weierstrassFactor]
    have h1 : (1 : ℂ) - x / l ≠ 0 := by
      rw [sub_ne_zero, ne_eq, eq_div_iff hl, one_mul]; exact fun h ↦ hx h.symm
    have h2 : x - l ≠ 0 := sub_ne_zero.mpr hx
    have h3 : (1 : ℂ) - x / l = -(x - l) / l := by field_simp; ring
    rw [h3]
    field_simp
lemma summable_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    Summable fun l : L.lattice ↦ logDeriv (fun z ↦ weierstrassFactor (z / l)) x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  refine (summable_zetaSummand L x).congr_cofinite ?_
  filter_upwards [eventually_le_norm L 1] with l hl
  have : (l : ℂ) ≠ 0 := by rintro h; rw [h, norm_zero] at hl; norm_num at hl
  simp [this]
lemma tsum_logDeriv_weierstrassFactor_div {x : ℂ} (hx : x ∉ L.lattice) :
    ∑' l : L.lattice, logDeriv (fun z ↦ weierstrassFactor (z / l)) x = zeta L x - 1 / x := by
  have hxl : ∀ l : L.lattice, x ≠ l := fun l h ↦ hx (h ▸ l.property)
  simp_rw [logDeriv_weierstrassFactor_div _ _ (hxl _)]
  have hs := summable_zetaSummand L x
  have e : ∀ l : L.lattice, (if (l : ℂ) = 0 then 0 else zetaSummand l x) =
      zetaSummand l x - if l = 0 then 1 / x else 0 := by
    intro l
    by_cases hl : l = 0
    · simp [hl, zetaSummand]
    · have : (l : ℂ) ≠ 0 := fun h ↦ hl (Subtype.ext h)
      simp [hl, this]
  simp_rw [e]
  rw [hs.tsum_sub (summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset (by
    intro l hl; by_contra h; simp_all))), tsum_ite_eq]
  rfl
lemma logDeriv_sigmaProd {x : ℂ} (hx : x ∉ L.lattice) :
    logDeriv (sigmaProd L) x = zeta L x - 1 / x := by
  have h := logDeriv_tprod_eq_tsum (isOpen_compl_coe_lattice L) hx
    (f := fun (l : L.lattice) (z : ℂ) ↦ weierstrassFactor (z / l))
    (weierstrassFactor_div_ne_zero L hx)
    (fun l ↦
      (differentiable_weierstrassFactor.comp (differentiable_id.div_const _)).differentiableOn)
    (summable_logDeriv_weierstrassFactor_div L hx)
    ((hasProdLocallyUniformlyOn_sigmaProd L).multipliableLocallyUniformlyOn.mono
      (Set.subset_univ _))
    (sigmaProd_ne_zero L hx)
  rw [← tsum_logDeriv_weierstrassFactor_div L hx, ← h]
  rfl
lemma logDeriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : logDeriv (sigma L) x = zeta L x := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ L.lattice.zero_mem)
  have := logDeriv_mul (f := id) (g := sigmaProd L) x hx0 (sigmaProd_ne_zero L hx)
    differentiableAt_id (differentiable_sigmaProd L x)
  rw [show sigma L = (fun z => id z * sigmaProd L z) from rfl, this, logDeriv_id, logDeriv_sigmaProd L hx]
  ring
lemma deriv_sigma {x : ℂ} (hx : x ∉ L.lattice) : deriv (sigma L) x = zeta L x * sigma L x := by
  have := logDeriv_sigma L hx
  rw [logDeriv_apply, div_eq_iff (sigma_ne_zero L hx)] at this
  exact this
end LSG.Weierstrass
end
end
section
open Module Filter Complex
open scoped Topology
noncomputable section
namespace LSG.Weierstrass
open PeriodPair
variable (L : PeriodPair)
lemma countable_lattice : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this
lemma isConnected_compl_lattice : IsConnected (L.lattice : Set ℂ)ᶜ :=
  Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (countable_lattice L)
lemma add_notMem_lattice {z ω : ℂ} (hz : z ∉ L.lattice) (hω : ω ∈ L.lattice) :
    z + ω ∉ L.lattice := fun h ↦ hz ((Submodule.add_mem_iff_left _ hω).mp h)
end LSG.Weierstrass
end
end
section
open Complex Filter Topology PeriodPair Real
namespace LSG.Weierstrass
variable (L : PeriodPair)
lemma intCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℤ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa [zsmul_eq_mul] using L.lattice.smul_mem k hω
lemma natCast_mul_mem {ω : ℂ} (hω : ω ∈ L.lattice) (k : ℕ) : (k : ℂ) * ω ∈ L.lattice := by
  simpa using (intCast_mul_mem L) hω k
lemma ω₁_ne_zero : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
lemma ω₂_ne_zero : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
lemma int_coords_eq {a b c d : ℤ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.mp L.indep ((a : ℝ) - c) ((b : ℝ) - d)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  constructor
  · have h1 := this.1; rw [sub_eq_zero] at h1; exact_mod_cast h1
  · have h2 := this.2; rw [sub_eq_zero] at h2; exact_mod_cast h2
lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : (L.lattice : Set ℂ) ⊆ Set.range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
    exact ⟨(m, n), h⟩
  exact (Set.countable_range _).mono this
lemma isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
lemma isOpen_compl_lattice : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
lemma add_mem_lattice_iff {z ω : ℂ} (hω : ω ∈ L.lattice) : z + ω ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left hω
lemma exists_norm_weierstrassP_gt (M : ℝ) : ∃ z, z ∉ L.lattice ∧ M < ‖℘[L] z‖ := by
  have hc : ContinuousAt (L.weierstrassPExcept 0) 0 :=
    (L.analyticAt_weierstrassPExcept 0).continuousAt
  obtain ⟨δ₁, hδ₁, hb⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  set B := ‖(L.weierstrassPExcept 0) 0‖ + 1
  have hB : 0 ≤ B := by positivity
  set A := |M| + B + 2
  have hA : 2 ≤ A := by have := abs_nonneg M; linarith
  set t : ℝ := min (min δ₁ δ₂ / 2) (1 / A)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htδ : t < min δ₁ δ₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htA : t ≤ 1 / A := min_le_right _ _
  have htn : ‖(t : ℂ)‖ = t := by simp [abs_of_pos ht0]
  have ht1 : ‖(t : ℂ)‖ < δ₁ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_left _ _)
  have ht2 : ‖(t : ℂ)‖ < δ₂ := by rw [htn]; exact lt_of_lt_of_le htδ (min_le_right _ _)
  have hnot : (t : ℂ) ∉ L.lattice := by
    have := hball (show (t : ℂ) ∈ Metric.ball 0 δ₂ by
      rw [Metric.mem_ball, dist_zero_right]; exact ht2)
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at this
    intro hm
    have := this hm
    exact (ne_of_gt ht0) (by exact_mod_cast this)
  refine ⟨t, hnot, ?_⟩
  have hbd : ‖(L.weierstrassPExcept 0) t‖ ≤ B := by
    have := hb (x := (t : ℂ)) (by rw [dist_zero_right]; exact ht1)
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (L.weierstrassPExcept 0 t) (L.weierstrassPExcept 0 0)
    simp only [B]
    linarith
  have hdecomp : ℘[L] t = (L.weierstrassPExcept 0) t + 1 / (t : ℂ) ^ 2 := by
    rw [← L.weierstrassPExcept_add ⟨0, L.lattice.zero_mem⟩]; simp
  have hinv : A ≤ 1 / t ^ 2 := by
    have h1 : A * t ≤ 1 := by rw [le_div_iff₀ (by linarith)] at htA; linarith
    have ht1' : t ≤ 1 := by
      have : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hnorm : ‖1 / (t : ℂ) ^ 2‖ = 1 / t ^ 2 := by
    simp [norm_pow, abs_of_pos ht0]
  rw [hdecomp]
  have := norm_sub_norm_le (1 / (t : ℂ) ^ 2) (-(L.weierstrassPExcept 0) t)
  rw [sub_neg_eq_add, norm_neg, hnorm, add_comm] at this
  have hM := le_abs_self M
  linarith
lemma infinite_image_weierstrassP : (℘[L] '' (L.lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) R
  exact absurd (hR _ ⟨z, hz, rfl⟩) (not_le.mpr hM)
lemma hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘[L] (℘'[L] z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    ((isOpen_compl_lattice L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this
lemma differentiableAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    DifferentiableAt ℂ ℘'[L] z :=
  L.differentiableOn_derivWeierstrassP.differentiableAt ((isOpen_compl_lattice L).mem_nhds hz)
lemma derivWeierstrassP_not_eventually_zero {z₀ : ℂ} (hz₀ : z₀ ∉ L.lattice) :
    ¬ (℘'[L] =ᶠ[𝓝 z₀] 0) := by
  intro h
  have hEq := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_compl_lattice L) hz₀ h
  have hconst : ∀ x ∈ (L.lattice : Set ℂ)ᶜ, ℘[L] x = ℘[L] z₀ := fun x hx =>
    (isOpen_compl_lattice L).is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
      L.differentiableOn_weierstrassP (by intro y hy; simp [hEq hy]) hx hz₀
  obtain ⟨z, hz, hM⟩ := (exists_norm_weierstrassP_gt L) ‖℘[L] z₀‖
  rw [hconst z hz] at hM
  exact lt_irrefl _ hM
theorem hasDerivAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  have key : ∀ w, w ∉ L.lattice →
      ℘'[L] w * (deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2)) = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => ℘'[L] x ^ 2) (↑2 * ℘'[L] w ^ (2 - 1) * deriv ℘'[L] w) w :=
      ((differentiableAt_derivWeierstrassP L) hw).hasDerivAt.pow 2
    have hP := (hasDerivAt_weierstrassP L) hw
    have h2 : HasDerivAt (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃)
        (4 * (↑3 * ℘[L] w ^ (3 - 1) * ℘'[L] w) - L.g₂ * ℘'[L] w) w :=
      (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
    have hev : (fun x => ℘'[L] x ^ 2) =ᶠ[𝓝 w] (fun x => 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hw] with x hx
      exact L.derivWeierstrassP_sq x hx
    have := h1.unique (h2.congr_of_eventuallyEq hev)
    norm_num at this
    linear_combination this / 2
  set F : ℂ → ℂ := fun w => deriv ℘'[L] w - (6 * ℘[L] w ^ 2 - L.g₂ / 2) with hF
  have hFa : AnalyticAt ℂ F z := by
    have h1 := (L.analyticOnNhd_derivWeierstrassP z hz).deriv
    have h2 := L.analyticOnNhd_weierstrassP z hz
    exact h1.sub ((analyticAt_const.mul (h2.pow 2)).sub analyticAt_const)
  have hne : ∀ᶠ w in 𝓝[≠] z, ℘'[L] w ≠ 0 :=
    (L.analyticOnNhd_derivWeierstrassP z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      ((derivWeierstrassP_not_eventually_zero L) hz)
  have hU : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice :=
    nhdsWithin_le_nhds ((isOpen_compl_lattice L).mem_nhds hz)
  have hfreq : ∃ᶠ w in 𝓝[≠] z, F w = 0 := by
    refine (hne.and hU).mono ?_ |>.frequently
    rintro w ⟨h1, h2⟩
    exact (mul_eq_zero.mp (key w h2)).resolve_left h1
  have hFz : F z = 0 := (hFa.frequently_zero_iff_eventually_zero.mp hfreq).self_of_nhds
  have hd := ((differentiableAt_derivWeierstrassP L) hz).hasDerivAt
  rwa [sub_eq_zero.mp hFz] at hd
lemma derivWeierstrassP_half {ω : ℂ} (hω : ω ∈ L.lattice) : ℘'[L] (ω / 2) = 0 := by
  have h1 : ℘'[L] (ω / 2) = ℘'[L] (-(ω / 2)) := by
    rw [← L.derivWeierstrassP_sub_coe (ω / 2) ⟨ω, hω⟩]
    congr 1; ring
  rw [L.derivWeierstrassP_neg] at h1
  linear_combination h1 / 2
lemma weierstrassP_half_cubic {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) :
    4 * ℘[L] (ω / 2) ^ 3 - L.g₂ * ℘[L] (ω / 2) - L.g₃ = 0 := by
  have := L.derivWeierstrassP_sq (ω / 2) h2
  rw [(derivWeierstrassP_half L) hω] at this
  linear_combination -this
end LSG.Weierstrass
end
section
namespace LSG.LemniscateIndep
open scoped Real
noncomputable def varpi : ℝ := Real.Gamma (1 / 4) ^ 2 / (2 * Real.sqrt (2 * π))
lemma varpi_pos : 0 < varpi := by
  unfold varpi
  have := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1/4)
  positivity
end LSG.LemniscateIndep
open Complex Module Real PeriodPair LSG.Weierstrass
namespace GammaMeasure.CM
abbrev varpi := LSG.LemniscateIndep.varpi
theorem varpi_pos : 0 < varpi := LSG.LemniscateIndep.varpi_pos
noncomputable def omegaRho : ℝ := Real.Gamma (1 / 3) ^ 3 / (2 * π)
lemma varpi_ne_zero : varpi ≠ 0 := varpi_pos.ne'
noncomputable def etaLem (m n : ℤ) : ℂ := ((m : ℂ) - n * I) * (Real.pi / varpi)
lemma linearIndependent_varpi : LinearIndependent ℝ ![(varpi : ℂ), I * varpi] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [real_smul, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re,
        zero_mul, I_im, sub_self, mul_im, one_mul, zero_add, add_zero, zero_re,
        mul_eq_zero] at hre
  simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
        add_zero, I_re, I_im, one_mul, zero_add, mul_re, sub_self, zero_im, mul_eq_zero]
        at him
  exact ⟨by simpa [varpi_ne_zero] using hre, by simpa [varpi_ne_zero] using him⟩
noncomputable def lemniscatic : PeriodPair where
  ω₁ := varpi
  ω₂ := I * varpi
  indep := linearIndependent_varpi
lemma omegaRho_pos : 0 < omegaRho := by
  unfold omegaRho
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : (0 : ℝ) < 2 ^ ((4 : ℝ) / 3) := by positivity
  have h3 := Real.pi_pos
  positivity
noncomputable def r3 : ℂ := (Real.sqrt 3 : ℂ)
noncomputable def rho : ℂ := (-1 + I * r3) / 2
noncomputable def rhoBar : ℂ := (-1 - I * r3) / 2
lemma linearIndependent_rho : LinearIndependent ℝ ![(omegaRho : ℂ), rho * omegaRho] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hO := omegaRho_pos
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have e1 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).im = t * (Real.sqrt 3 / 2 * omegaRho) := by
    simp [rho, r3]
  have e2 : (s • (omegaRho : ℂ) + t • (rho * omegaRho)).re = s * omegaRho - t * (omegaRho / 2) := by
    simp [rho, r3]; ring
  rw [e1] at him; rw [e2] at hre
  simp only [Complex.zero_im, Complex.zero_re] at him hre
  have ht : t = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · exfalso; have : 0 < Real.sqrt 3 / 2 * omegaRho := by positivity
      linarith
  subst ht
  refine ⟨?_, rfl⟩
  rcases mul_eq_zero.mp (by linarith : s * omegaRho = 0) with h1 | h1
  · exact h1
  · linarith
noncomputable def equianharmonic : PeriodPair where
  ω₁ := omegaRho
  ω₂ := rho * omegaRho
  indep := linearIndependent_rho
noncomputable def etaRho : ℂ := 2 * Real.pi / (r3 * omegaRho)
def hexNode : ℂ := (2 * equianharmonic.ω₁ + equianharmonic.ω₂) / 3
theorem hex_node_regular : hexNode ∉ equianharmonic.lattice := by
  intro hm
  have h : ((2 / 3 : ℚ) : ℂ) * equianharmonic.ω₁ +
      ((1 / 3 : ℚ) : ℂ) * equianharmonic.ω₂ ∈ equianharmonic.lattice := by
    convert hm using 1 ; unfold hexNode ; push_cast ; ring
  have := equianharmonic.mul_ω₁_add_mul_ω₂_mem_lattice.mp h
  norm_num at this
end GammaMeasure.CM
end
open scoped Real in
open Complex in
class AnalyticData : Prop where
  elliptic : ∀ (b : Bool) (L : PeriodPair),
      let w : ℝ := if b then Real.Gamma (1/3)^3/(2*π) else Real.Gamma (1/4)^2/(2*√(2*π))
      let v : ℂ := √(3:ℝ)
      L.ω₁ = w → L.ω₂ = (if b then (-1+I*v)/2 else I)*w →
      let u := if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
      let θ := if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
      let S := fun z : ℂ => z * ∏' l : L.lattice,
        (1-z/l)*Complex.exp (z/l+(z/l)^2/2)
      let Z := fun z : ℂ => ∑' l : L.lattice, (1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
      (L.g₂ = (if b then 0 else 4) ∧ L.g₃ = (if b then 1 else 0)) ∧
      (L.weierstrassP u = (if b then 0 else 1) ∧
        (if b then L.derivWeierstrassP u = I ∨ L.derivWeierstrassP u = -I
         else L.derivWeierstrassP u = 0)) ∧
      (∀ m n : ℤ, let z := u+(m*L.ω₁+n*L.ω₂);
                  (Z z-θ*z)/I = -2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w) ∧ 1 < ‖S z‖) ∧
      ∀ z : ℂ, ‖S z‖ ≤ w * Real.exp (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)
  obstacle : ∀ (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ),
      AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ → AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z) →
      (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z) →
      ∀ z₀ : ℂ, ∀ R : ℝ, 0 < R →
      (∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) →
      ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z
section
variable [hc7 : AnalyticData]
namespace GammaMeasure
open Complex LSG.Weierstrass
theorem no_periodic_quotient_primitive : ∀ (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ),
    AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ → AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ →
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z) →
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z) →
    ∀ z₀ : ℂ, ∀ R : ℝ, 0 < R →
    (∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) →
    ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z := hc7.obstacle
namespace CM
theorem square_invariants : lemniscatic.g₂ = 4 ∧ lemniscatic.g₃ = 0 :=
  (hc7.elliptic false lemniscatic rfl rfl).1
theorem square_torsion :
    lemniscatic.weierstrassP (lemniscatic.ω₁ / 2) = 1 ∧
    lemniscatic.derivWeierstrassP (lemniscatic.ω₁ / 2) = 0 :=
  (hc7.elliptic false lemniscatic rfl rfl).2.1
theorem hex_invariants : equianharmonic.g₂ = 0 ∧ equianharmonic.g₃ = 1 :=
  (hc7.elliptic true equianharmonic rfl rfl).1
theorem hex_torsion :
    equianharmonic.weierstrassP hexNode = 0 ∧
    (equianharmonic.derivWeierstrassP hexNode = I ∨
     equianharmonic.derivWeierstrassP hexNode = -I) :=
  (hc7.elliptic true equianharmonic rfl rfl).2.1
theorem square_sigma_rows (m n : ℤ) :
    1 < ‖sigma lemniscatic (lemniscatic.ω₁/2 + (m*lemniscatic.ω₁+n*lemniscatic.ω₂))‖ :=
  ((hc7.elliptic false lemniscatic rfl rfl).2.2.1 m n).2
theorem hex_sigma_rows (m n : ℤ) :
    1 < ‖sigma equianharmonic (hexNode + (m*equianharmonic.ω₁+n*equianharmonic.ω₂))‖ :=
  ((hc7.elliptic true equianharmonic rfl rfl).2.2.1 m n).2
theorem square_row_value (m n : ℤ) :
    let L := lemniscatic
    let z := L.ω₁/2 + (m*L.ω₁+n*L.ω₂)
    (zeta L z - (Real.pi : ℂ)/(varpi:ℂ)^2*z)/I =
      -2*(n:ℂ)*((Real.pi : ℂ)/varpi) :=
  ((hc7.elliptic false lemniscatic rfl rfl).2.2.1 m n).1
theorem hex_row_value (m n : ℤ) :
    let L := equianharmonic
    let z := hexNode + (m*L.ω₁+n*L.ω₂)
    (zeta L z - etaRho/(omegaRho : ℂ)*z)/I =
      -2*((n:ℂ)+1/3)*((Real.pi : ℂ)/omegaRho) :=
  ((hc7.elliptic true equianharmonic rfl rfl).2.2.1 m n).1
end CM
end GammaMeasure
end
-- GammaScalarArithmetic
section
namespace GammaMeasure.Scalar
open Real
structure Value where
  val : ℝ
  lo : ℚ
  hi : ℚ
  ok : Bool
  sound : ok = true → (lo : ℝ) ≤ val ∧ val ≤ hi
def rat (q : ℚ) : Value := ⟨q,q,q,true,fun _ => ⟨le_rfl,le_rfl⟩⟩
def plus (a b : Value) : Value :=
  ⟨a.val+b.val,a.lo+b.lo,a.hi+b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨add_le_add (a.sound ha).1 (b.sound hb).1,add_le_add (a.sound ha).2 (b.sound hb).2⟩⟩
def minus (a b : Value) : Value :=
  ⟨a.val-b.val,a.lo-b.hi,a.hi-b.lo,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨sub_le_sub (a.sound ha).1 (b.sound hb).2,sub_le_sub (a.sound ha).2 (b.sound hb).1⟩⟩
def times (a b : Value) : Value :=
  ⟨a.val*b.val,
    min (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*min 0 b.lo,
    max (a.lo*b.lo) (a.lo*b.hi) + (a.hi-a.lo)*max 0 b.hi, a.ok && b.ok, by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨al,au⟩ := a.sound ha
    obtain ⟨bl,bu⟩ := b.sound hb
    push_cast
    have pre : min ((a.lo:ℝ)*b.lo) (a.lo*b.hi) ≤ a.lo*b.val ∧
        (a.lo:ℝ)*b.val ≤ max ((a.lo:ℝ)*b.lo) ((a.lo:ℝ)*b.hi) := by
      by_cases s : 0 ≤ (a.lo:ℝ)
      · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left bl s),
          (mul_le_mul_of_nonneg_left bu s).trans (le_max_right ..)⟩
      · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left bu (le_of_not_ge s)),
          (mul_le_mul_of_nonpos_left bl (le_of_not_ge s)).trans (le_max_left ..)⟩
    have low := mul_le_mul_of_nonneg_left ((min_le_right 0 (b.lo:ℝ)).trans bl) (sub_nonneg.mpr al)
    have high := mul_le_mul_of_nonneg_left (bu.trans (le_max_right 0 (b.hi:ℝ))) (sub_nonneg.mpr al)
    constructor
    · nlinarith only [pre.1,low,mul_le_mul_of_nonpos_right (sub_le_sub_right au (a.lo:ℝ))
        (min_le_left 0 (b.lo:ℝ))]
    · nlinarith only [pre.2,high,mul_le_mul_of_nonneg_right (sub_le_sub_right au (a.lo:ℝ))
        (le_max_left 0 (b.hi:ℝ))]⟩
def inv (a : Value) : Value :=
  ⟨a.val⁻¹,a.hi⁻¹,a.lo⁻¹,a.ok && decide (0 < a.lo),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have p : (0:ℝ) < a.lo := by exact_mod_cast of_decide_eq_true pos
    have ⟨l,u⟩ := a.sound ok
    push_cast
    exact ⟨inv_anti₀ (p.trans_le l) u,inv_anti₀ p l⟩⟩
def divide (a b : Value) := times a (inv b)
def maximum (a b : Value) : Value :=
  ⟨max a.val b.val,max a.lo b.lo,max a.hi b.hi,a.ok && b.ok,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    push_cast
    exact ⟨max_le_max (a.sound ha).1 (b.sound hb).1,max_le_max (a.sound ha).2 (b.sound hb).2⟩⟩
def enclose (a : Value) (lo hi : ℚ) : Value :=
  ⟨a.val,lo,hi,a.ok && decide (lo ≤ a.lo ∧ a.hi ≤ hi),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    have ⟨l,u⟩ := of_decide_eq_true cmp
    exact ⟨(by exact_mod_cast l : (lo:ℝ) ≤ a.lo).trans (a.sound ok).1,
      (a.sound ok).2.trans (by exact_mod_cast u)⟩⟩
def precision : ℕ := 10^12
def rounded (a : Value) : Value :=
  enclose a (⌊a.lo*precision⌋ / (precision:ℚ)) (⌈a.hi*precision⌉ / (precision:ℚ))
def root (a : Value) : Value :=
  let floorRoot (q : ℚ) := (⌊q*precision^2⌋₊.sqrt : ℚ) / precision
  let l := floorRoot a.lo
  let u := floorRoot a.hi + 1/precision
  ⟨sqrt a.val,l,u,a.ok && decide (0 ≤ l ∧ 0 ≤ u ∧ l^2 ≤ a.lo ∧ a.hi ≤ u^2),by
    intro h
    obtain ⟨ok,cmp⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,up,low,high⟩ := of_decide_eq_true cmp
    have ⟨al,au⟩ := a.sound ok
    have ls : (l:ℝ)^2 ≤ a.lo := by exact_mod_cast low
    refine ⟨le_sqrt_of_sq_le (ls.trans al),(sqrt_le_iff).2 ⟨by exact_mod_cast up,?_⟩⟩
    exact au.trans (by exact_mod_cast high)⟩
def piBox : Value := ⟨π,3.141592653589793,3.141592653589794,true,by
  intro _
  norm_num
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]⟩
def logTwo : Value := ⟨log 2,0.6931471803,0.6931471808,true,by
  intro _
  norm_num
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]⟩
instance : Add Value := ⟨plus⟩
instance : Sub Value := ⟨minus⟩
instance : Mul Value := ⟨times⟩
instance : Div Value := ⟨divide⟩
instance (n : ℕ) : OfNat Value n := ⟨rat n⟩
def powN (a : Value) : ℕ → Value
  | 0 => rat 1
  | n + 1 => powN a n * a
instance : HPow Value ℕ Value := ⟨powN⟩
@[simp] theorem rat_val (q : ℚ) : (rat q).val = q := rfl
@[simp] theorem val_num (n : ℕ) : (ofNat(n) : Value).val = n := by
  change ((n:ℚ):ℝ) = n
  norm_cast
@[simp] theorem val_add (a b : Value) : (a+b).val = a.val+b.val := rfl
@[simp] theorem val_sub (a b : Value) : (a-b).val = a.val-b.val := rfl
@[simp] theorem val_mul (a b : Value) : (a*b).val = a.val*b.val := rfl
@[simp] theorem val_div (a b : Value) : (a/b).val = a.val/b.val := by
  change a.val * b.val⁻¹ = _
  rw [div_eq_mul_inv]
@[simp] theorem val_pow (a : Value) (n : ℕ) : (a^n).val = a.val^n := by
  induction n with
  | zero => change ((1:ℚ):ℝ) = _; simp
  | succ n ih => exact (congrArg (· * a.val) ih).trans (pow_succ _ _).symm
@[simp] theorem val_rounded (a : Value) : (rounded a).val = a.val := rfl
def logSeries (z : ℚ) := ∑ i ∈ Finset.range 12, z^(2*i+1) / (2*(i:ℚ)+1)
def logMantissa (y : ℚ) : Value :=
  let z := (y-1)/(y+1)
  let s := logSeries z
  ⟨log y,2*s,2*(s+z^25/(1-z^2)),decide (0 ≤ z ∧ z < 1 ∧ (1+z)/(1-z) = y),by
    intro h
    obtain ⟨p,u,eq⟩ := of_decide_eq_true h
    have p' : (0:ℝ) ≤ z := by exact_mod_cast p
    have u' : (z:ℝ) < 1 := by exact_mod_cast u
    have eq' : (1+(z:ℝ))/(1-z) = y := by exact_mod_cast eq
    have l := sum_range_le_log_div p' u' 12
    have r := log_div_le_sum_range_add p' u' 12
    rw [eq'] at l r
    dsimp only [s,logSeries]
    push_cast
    norm_num1 at r
    constructor <;> linarith⟩
def logRat (q : ℚ) : Value :=
  let k₀ : ℤ := (q.num.natAbs.log2:ℤ) - q.den.log2
  let k := if q < (2:ℚ)^k₀ then k₀-1 else k₀
  let y := q/(2:ℚ)^k
  let v := plus (times (rat k) logTwo) (logMantissa y)
  ⟨log q,v.lo,v.hi,v.ok && decide (0 < q),by
    intro h
    obtain ⟨ok,pos⟩ := Bool.and_eq_true_iff.mp h
    have qp : (0:ℝ) < q := by exact_mod_cast of_decide_eq_true pos
    have hval : v.val = log q := by
      change ((k:ℚ):ℝ)*log 2 + log (y:ℝ) = _
      dsimp only [y]
      push_cast
      rw [Real.log_div qp.ne' (by positivity), Real.log_zpow]
      ring
    exact hval ▸ v.sound ok⟩
def logarithm (a : Value) : Value :=
  let l := logRat a.lo
  let u := logRat a.hi
  rounded ⟨log a.val,l.lo,u.hi,(a.ok && l.ok && u.ok) && decide (0 < a.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨av,lv⟩,uv⟩,p⟩ := h
    have p' : (0:ℝ) < a.lo := by exact_mod_cast p
    have ⟨al,au⟩ := a.sound av
    exact ⟨(l.sound lv).1.trans (log_le_log p' al),
      (log_le_log (p'.trans_le al) au).trans (u.sound uv).2⟩⟩
def sinSmall (x : Value) : Value :=
  let p := x - (x^(3:ℕ))/6
  let m := max |x.lo| |x.hi|
  let e := m^5/100
  ⟨sin x.val,p.lo-e,p.hi+e,(x.ok && p.ok) && decide (m ≤ 1),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨hx,hp⟩,hm⟩ := h
    have mm : |x.val| ≤ (m:ℝ) := by
      dsimp only [m]
      push_cast
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left ..)).trans ((neg_abs_le _).trans (x.sound hx).1)
      · exact (x.sound hx).2.trans ((le_abs_self _).trans (le_max_right ..))
    have ht := abs_le.mp (sin_bound (mm.trans (by exact_mod_cast hm)))
    have bd := pow_le_pow_left₀ (abs_nonneg _) mm 5
    have ⟨l,u⟩ := p.sound hp
    simp only [p,val_sub,val_div,val_pow,val_num] at l u
    dsimp only [e]
    push_cast
    constructor <;> linarith⟩
def triple (a : Value) := rounded (3*a - 4*(a^(3:ℕ)))
def sine (x : Value) : Value :=
  let y := x / 243
  let s := triple (triple (triple (triple (triple (rounded (sinSmall y))))))
  ⟨sin x.val,s.lo,s.hi,s.ok,by
    intro ok
    have tri (a : Value) : (triple a).val = 3*a.val-4*a.val^3 := by
      norm_num [triple,val_rounded,val_sub,val_mul,val_num,val_pow]
    have hs : s.val = sin x.val := by
      dsimp only [s]
      repeat rw [tri]
      rw [show (rounded (sinSmall y)).val = sin (x.val / 243) by change sin (x / 243).val = _; simp]
      repeat rw [← sin_three_mul]
      congr 1
      ring
    exact hs ▸ s.sound ok⟩
def arcsine (x : Value) (l u : ℚ) : Value :=
  let sl := sine (rat l)
  let su := sine (rat u)
  ⟨arcsin x.val,l,u,(x.ok && sl.ok && su.ok) && decide
    (0 ≤ l ∧ l ≤ 3/2 ∧ 0 ≤ u ∧ u ≤ 3/2 ∧ -1 ≤ x.lo ∧ x.hi ≤ 1 ∧
       sl.hi ≤ x.lo ∧ x.hi ≤ su.lo),by
    intro h
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hx,hl⟩,hu⟩,lp,lu,up,uu,xl,xu,slx,xsu⟩ := h
    have ang (q : ℚ) (p : 0 ≤ q) (b : q ≤ 3/2) :
        (q:ℝ) ∈ Set.Icc (-(π/2)) (π/2) := by
      have p' : (0:ℝ) ≤ q := by exact_mod_cast p
      have b' : (q:ℝ) ≤ 3/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr b
      constructor <;> linarith [pi_gt_three]
    have ⟨lo,hi⟩ := x.sound hx
    have ran : x.val ∈ Set.Icc (-1:ℝ) 1 :=
      ⟨(by exact_mod_cast xl : (-1:ℝ) ≤ x.lo).trans lo, hi.trans (by exact_mod_cast xu)⟩
    exact ⟨(le_arcsin_iff_sin_le (ang _ lp lu) ran).2
        ((sl.sound hl).2.trans ((by exact_mod_cast slx : (sl.hi:ℝ) ≤ x.lo).trans lo)),
      (arcsin_le_iff_le_sin ran (ang _ up uu)).2
        (hi.trans ((by exact_mod_cast xsu : (x.hi:ℝ) ≤ su.lo).trans (su.sound hu).1))⟩⟩
end GammaMeasure.Scalar
end
-- GammaLatticePacking
section
namespace GammaMeasure
open Finset Real Set
open scoped Interval
theorem quarter_circle_integral :
    (∫ x : ℝ in 0..1, sqrt (1-x^2)) = π/4 := by
  let f := fun x : ℝ => sqrt (1-x^2)
  have h : Continuous f := by unfold f; fun_prop
  have reflection : (∫ x : ℝ in -1..0, f x) = ∫ x : ℝ in 0..1, f x := by
    have sub := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 0) f
    simpa [f] using sub
  have sum := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ := MeasureTheory.volume) (-1) 0) (h.intervalIntegrable 0 1)
  rw [reflection] at sum
  change _ + _ = ∫ x : ℝ in -1..1, sqrt (1-x^2) at sum
  rw [integral_sqrt_one_sub_sq] at sum
  change (∫ x : ℝ in 0..1, f x) = π/4
  linarith
theorem lattice_chord_sum {R v : ℝ} (hr : 0 < R) (hv : 0 < v) {n : ℕ} (hn : v * n ≤ R) :
    ∑ k ∈ range n, sqrt (R^2-(v*(k+1:ℝ))^2) ≤ π*R^2/(4*v) := by
  let c := v/R
  let f := fun x : ℝ => sqrt (1-x^2)
  have hc : 0<c := div_pos hv hr
  have h : Continuous f := by unfold f; fun_prop
  have hcn : c*n≤1 := by dsimp [c]; rw [div_mul_eq_mul_div,div_le_one hr]; exact hn
  have anti : AntitoneOn (fun x : ℝ => f (c*x)) (Icc 0 (0+n)) := by
    intro x hx y _ hxy
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg hc.le hx.1) (mul_le_mul_of_nonneg_left
        hxy hc.le) 2) 1
  have sum := anti.sum_le_integral
  simp only [zero_add,Nat.cast_add,Nat.cast_one] at sum
  have comp := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (n:ℝ)) (f := f) c
  rw [mul_zero] at comp
  have mono : (∫ x in (0:ℝ)..c*n, f x) ≤ ∫ x in (0:ℝ)..1, f x := by
    apply intervalIntegral.integral_mono_interval le_rfl (by positivity) hcn
    · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
    · exact h.intervalIntegrable 0 1
  have expr (q : ℝ) : sqrt (R^2-(v*q)^2) = R*f (c*q) := by
    rw [show R^2-(v*q)^2 = R^2*(1-(c*q)^2) by dsimp [c]; field_simp]
    rw [Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr.le]
  simp_rw [expr,← mul_sum]
  have hi : c*(∑ k ∈ range n, f (c*((k:ℝ)+1))) ≤ π/4 := by
    calc _ ≤ c*(∫ x in (0:ℝ)..n, f (c*x)) := mul_le_mul_of_nonneg_left sum hc.le
         _ = _ := comp
         _ ≤ _ := mono
         _ = _ := quarter_circle_integral
  apply (le_div_iff₀ (by positivity : 0<4*v)).mpr
  have cv : c*R=v := div_mul_cancel₀ _ hr.ne'
  nlinarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg (2*R)),
    congrArg (fun x : ℝ => (4*R)*(∑ k ∈ range n, f (c*((k:ℝ)+1)))*x) cv]
theorem shifted_row_card (I : Finset ℤ) (x w : ℝ) (hw : 0 ≤ w)
    (positions : ∀ j ∈ I, |(j : ℝ) - x| ≤ w) : (I.card:ℝ) ≤ 2*w+1 := by
  by_cases h : I.Nonempty
  · let a := I.min' h
    let b := I.max' h
    have sub : I ⊆ Finset.Icc a b := fun i hi =>
      Finset.mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
    have ab : a≤b := le_max' _ _ (min'_mem _ h)
    have count : (I.card:ℤ) ≤ b+1-a := by
      rw [← Int.card_Icc_of_le a b (by omega)]
      exact_mod_cast Finset.card_le_card sub
    have count' : (I.card:ℝ) ≤ (b:ℝ)+1-a := by exact_mod_cast count
    have lo := (abs_le.mp (positions a (min'_mem _ h))).1
    have hi := (abs_le.mp (positions b (max'_mem _ h))).2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; linarith
theorem lattice_disk_count (I : Finset (ℤ × ℤ)) (offset : ℤ → ℝ)
    {R v : ℝ} (hr : 0 < R) (hv : 0 < v) (hv' : v ≤ 1)
    (inside : ∀ i ∈ I, ((i.1 : ℝ) - offset i.2) ^ 2 + (v * i.2) ^ 2 ≤ R ^ 2) :
    (I.card:ℝ) ≤ π/v*(R+9/10)^2 := by
  let n := ⌊R/v⌋₊
  have dn : v*n≤R := by
    have bound := Nat.floor_le (div_nonneg hr.le hv.le)
    exact (by simpa [mul_comm,n] using (le_div_iff₀ hv).mp bound)
  let w := fun j : ℤ => sqrt (R^2-(v*j)^2)
  let f := fun j : ℤ => 2*w j+1
  have symm : f.Even := by intro j; simp [f,w]
  have Maps : (I:Set (ℤ × ℤ)).MapsTo Prod.snd (Finset.Icc (-(n:ℤ)) n) := by
    intro i hi
    have hit := inside i hi
    have half : v*(i.2.natAbs:ℝ) ≤ R := by
      rw [Nat.cast_natAbs,Int.cast_abs,← abs_of_pos hv,← abs_mul]
      exact (sq_le_sq.mp (by nlinarith [sq_nonneg ((i.1:ℝ)-offset i.2)] :
          (v*(i.2:ℝ))^2 ≤ R^2)).trans_eq (abs_of_pos hr)
    have bound : i.2.natAbs≤n := Nat.le_floor ((le_div_iff₀ hv).mpr (by linarith))
    apply Finset.mem_Icc.mpr
    omega
  have row (j : ℤ) : ((I.filter (fun i => i.2=j)).card:ℝ) ≤ f j := by
    let S := I.filter (fun i => i.2=j)
    have inject : Set.InjOn Prod.fst (S:Set (ℤ × ℤ)) := by
      intro i hi k hk h
      exact Prod.ext h ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
    rw [← card_image_of_injOn inject]
    apply shifted_row_card _ (offset j) (w j) (Real.sqrt_nonneg _)
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    apply Real.abs_le_sqrt
    linarith [inside i hit]
  have all : (I.card:ℝ) ≤ ∑ j ∈ Finset.Icc (-(n:ℤ)) n, f j := by
    exact (by simpa only [← Nat.cast_sum, ← card_eq_sum_card_fiberwise Maps] using
      sum_le_sum (fun j (_ : j ∈ Finset.Icc (-(n:ℤ)) n) => row j))
  rw [sum_Icc_of_even_eq_range symm, sum_range_succ'] at all
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
      sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one,
      CharP.cast_eq_zero, Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, Real.sqrt_sq hr.le, smul_add, Nat.cast_ofNat, f,
      w] at all
  have chords := lattice_chord_sum hr hv dn
  have upper : v*(I.card:ℝ) ≤ π*R^2 + (2*v+2)*R+v := by
    nlinarith [mul_le_mul_of_nonneg_left all hv.le,(le_div_iff₀ (by positivity : 0<4*v)).mp chords]
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  have linear : (2*v+2)*R ≤ ((18/10:ℝ)*π)*R := by
    gcongr; linarith [Real.pi_gt_three]
  nlinarith [Real.pi_gt_three]
end GammaMeasure
end
-- GammaUniformChord
section
namespace GammaMeasure.UniformLaw
open Real Set
open scoped Interval
def chord (R y : ℝ) := sqrt (R^2 - y^2)
def chordEnergy (R y : ℝ) := 2 * (chord R y)^3/3 + 2 * y^2 * chord R y
private theorem trig_subst (g : ℝ → ℝ) (hg : Continuous g) (R u : ℝ) :
    (∫ y in -(R * sin u)..(R * sin u), g y) =
    ∫ a in -u..u, g (R * sin a) * (R * cos a) := by
  have changeVar := intervalIntegral.integral_comp_mul_deriv (a := -u) (b := u)
    (fun a _ => (Real.hasDerivAt_sin a).const_mul R) (by fun_prop) hg
  simpa [Function.comp_def] using changeVar.symm
private theorem chord_at {R u a : ℝ} (r : 0 ≤ R) (u0 : 0 ≤ u) (u1 : u ≤ π / 2)
    (ha : a ∈ uIcc (-u) u) : chord R (R*sin a) = R*cos a := by
  rw [uIcc_of_le (by linarith)] at ha
  have ca := Real.cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  have ident : R^2 - (R*sin a)^2 = (R*cos a)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).le (sq_nonneg R),
      mul_le_mul_of_nonneg_left (Real.sin_sq_add_cos_sq a).ge (sq_nonneg R)]
  rw [chord, ident, sqrt_sq (mul_nonneg r ca)]
private theorem cos4 (u : ℝ) : cos (4*u) = 2*(2*(cos u)^2-1)^2-1 := by
  rw [show 4*u = 2*(2*u) by ring, cos_two_mul, cos_two_mul]
theorem chord_integrals {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    let u := arcsin (h/R)
    (∫ y in -h..h, 2 * chord R y) = R^2*(2*u + sin (2*u)) ∧
    (∫ y in -h..h, chordEnergy R y) = R^4*(u + sin (2*u)/3 - sin (4*u)/12) := by
  intro u
  have ratio := div_nonneg hp rp.le
  have endpt : R*sin u = h := by
    dsimp [u]
    rw [sin_arcsin (by linarith) ((div_le_one rp).2 cap)]
    field_simp
  have u0 := Real.arcsin_nonneg.mpr ratio
  have u1 := Real.arcsin_le_pi_div_two (h/R)
  have two (z : ℝ) := (Real.hasDerivAt_sin (2*z)).comp z ((hasDerivAt_id z).const_mul 2)
  have four (z : ℝ) := (Real.hasDerivAt_sin (4*z)).comp z ((hasDerivAt_id z).const_mul 4)
  constructor
  · rw [← endpt, trig_subst (fun y => 2*chord R y) (by unfold chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^2*(z + sin (2*z)/2)) (2*chord R (R*sin a)*(R*cos a)) a := by
      rw [chord_at rp.le u0 u1 ha]
      convert! (((hasDerivAt_id a).add ((two a).div_const 2)).const_mul (R^2)) using 1
      rw [cos_two_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring
  · rw [← endpt, trig_subst (chordEnergy R) (by unfold chordEnergy chord; fun_prop)]
    have der (a : ℝ) (ha : a ∈ uIcc (-u) u) : HasDerivAt
        (fun z => R^4*(z/2 + sin (2*z)/6 - sin (4*z)/24))
        (chordEnergy R (R*sin a)*(R*cos a)) a := by
      rw [chordEnergy, chord_at rp.le u0 u1 ha]
      convert! (((((hasDerivAt_id a).div_const 2).add ((two a).div_const 6)).sub
        ((four a).div_const 24)).const_mul (R^4)) using 1
      rw [cos4, cos_two_mul]
      have eqn : sin a^2 = 1-cos a^2 := by linarith [Real.sin_sq_add_cos_sq a]
      ring_nf
      rw [eqn]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (by
      apply Continuous.intervalIntegrable; unfold chordEnergy chord; fun_prop)]
    simp only [mul_neg, sin_neg]; ring
end GammaMeasure.UniformLaw
end
-- GammaAnalyticRows
section
open Filter Complex PeriodPair LSG.Weierstrass
open scoped Topology
namespace GammaMeasure
theorem sigma_times_wp (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    sigma L z ^ 2 * ℘[L] z =
      deriv (sigma L) z ^ 2 - sigma L z * deriv (deriv (sigma L)) z := by
  have hs := sigma_ne_zero L hz
  have h0 := (differentiable_sigma L z).hasDerivAt
  have h1 := ((differentiable_sigma L).deriv z).hasDerivAt
  have heq : zeta L =ᶠ[𝓝 z] fun w => deriv (sigma L) w / sigma L w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [deriv_sigma L hw, mul_div_cancel_right₀ _ (sigma_ne_zero L hw)]
  have h := (hasDerivAt_zeta L hz).unique ((h1.div h0 hs).congr_of_eventuallyEq heq)
  field_simp at h
  linear_combination -h
def entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) (z : ℂ) : ℂ :=
  sigma L z^(2*a+b-2*i-j) * (deriv (sigma L) z^2 - sigma L z * deriv (deriv (sigma L)) z)^i *
    ((deriv (sigma L) z-θ*z*sigma L z)/I)^j
theorem differentiable_entireMonomial (L : PeriodPair) (θ : ℂ) (a b i j : ℕ) :
    Differentiable ℂ (entireMonomial L θ a b i j) := by
  unfold entireMonomial
  have h := differentiable_sigma L
  have h' := h.deriv
  have h'' := h'.deriv
  fun_prop
theorem entireMonomial_eq (L : PeriodPair) (θ : ℂ) {a b i j : ℕ} (hi : i ≤ a)
    (hj : j ≤ b) {z : ℂ} (hz : z ∉ L.lattice) :
    entireMonomial L θ a b i j z =
    sigma L z^(2*a+b) * (℘[L] z)^i * ((zeta L z-θ*z)/I)^j := by
  unfold entireMonomial
  rw [← sigma_times_wp L hz, deriv_sigma L hz, ← sub_mul,
    show (zeta L z - θ*z)*sigma L z/I = sigma L z*((zeta L z-θ*z)/I) by ring]
  rw [mul_pow,mul_pow,← pow_mul]
  have hn : 2*a+b = (2*a+b-2*i-j) + 2*i + j := by omega
  conv_rhs => rw [hn,pow_add,pow_add]
  ring
end GammaMeasure
end
-- GammaMeasure
section
namespace GammaMeasure
open Finset
theorem integration_denominator {b t : ℕ} (n : Fin b → ℕ) (h : ∑ i, n i ≤ t) :
    (∏ i, max 1 (n i)) ∣ ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  let σ := Tuple.sort (fun j => OrderDual.toDual (n j))
  have hs : ∑ i, n (σ i) ≤ t := by rwa [Equiv.sum_comp σ n]
  rw [← Equiv.prod_comp σ (fun i ↦ max 1 (n i))]
  apply prod_dvd_prod_of_dvd
  intro i _
  have hsum : (i.val+1)*n (σ i) ≤ t := calc
    _ = ∑ _j ∈ Iic i, n (σ i) := by simp [Fin.card_Iic]
    _ ≤ ∑ j ∈ Iic i, n (σ j) :=
      sum_le_sum (fun j hj ↦ Tuple.monotone_sort (fun j => OrderDual.toDual (n j)) (mem_Iic.mp hj))
    _ ≤ ∑ j, n (σ j) := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ ≤ t := hs
  by_cases hn : n (σ i) = 0
  · simp [hn]
  have hpos : 1 ≤ n (σ i) := Nat.pos_of_ne_zero hn
  rw [max_eq_right hpos]
  apply dvd_lcm (f := id) (b := n (σ i))
  exact mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rwa [Nat.mul_comm])⟩
theorem blaschke_log_lower (w : ℂ) (hw : ‖w‖ < 1) :
    -w.re - ‖w‖^2 / (2*(1-‖w‖)) ≤ Real.log ‖1-w‖ := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -w) (by simpa)
  let z := Complex.log (1 + -w) - -w
  have hr := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
  dsimp [z] at hr
  simp only [Complex.log_re, ← sub_eq_add_neg] at hr
  rw [norm_neg, ← sub_eq_add_neg] at h
  have he : ‖w‖^2 * (1-‖w‖)⁻¹ / 2 = ‖w‖^2 / (2*(1-‖w‖)) := by
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [he] at h
  linarith
theorem disk_product {ι : Type*} (I : Finset ι) (hI : I.Nonempty) (z : ℂ)
    (nodes : ι → ℂ) (V : ℝ)
    (h : ∑ i ∈ I, ‖z - nodes i‖ ^ 2 ≤ I.card * V) :
    ∏ i ∈ I, ‖z-nodes i‖ ≤ V^((I.card : ℝ)/2) := by
  have hc : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hg := Real.geom_mean_le_arith_mean I (fun _ ↦ (1 : ℝ))
    (fun i ↦ ‖z-nodes i‖^2) (by simp) (by simpa) (fun _ _ ↦ sq_nonneg _)
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at hg
  have hg' := hg.trans ((div_le_iff₀ hc).mpr (show ∑ i ∈ I, ‖z - nodes i‖^2 ≤ V * I.card by
    linarith))
  rw [prod_pow] at hg'
  have hp : 0 ≤ ∏ i ∈ I, ‖z-nodes i‖ := prod_nonneg (fun _ _ ↦ norm_nonneg _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg _) _) hg' (by positivity : 0 ≤
      (I.card:ℝ)/2)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hp, ← Real.rpow_mul hp,
    show (↑(2:ℕ):ℝ)*(I.card:ℝ)⁻¹*((I.card:ℝ)/2) = 1 by push_cast; field_simp,
    Real.rpow_one] at hh
theorem determinant_comparison (L r d Φ₀ Φ ρ C Δ B q : ℝ)
    (hL : r < L) (hd : 0 ≤ d) (hΦ₀ : 0 ≤ Φ₀)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hB : 0 < B) (hq : r ≤ q * (L - r))
    (lower : -d * (r * Φ₀ + (L - r) * Φ) - d / 2 * L * C ≤ Δ)
    (upper : Δ ≤ L / 2 * C + r * ρ + (L - r) * Real.log B) :
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*C)) ≤ B := by
  rw [← Real.exp_log hB]
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_right ?_ (sub_pos.mpr hL)
  nlinarith [lower.trans upper, mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ d*Φ₀ + ρ + (d+1)/2*C by positivity)]
open scoped ComplexConjugate in
theorem disk_second_moment {ι : Type*} (I : Finset ι) (nodes : ι → ℂ) (z : ℂ) :
    ∑ i ∈ I, ‖z-nodes i‖^2 ≤ I.card * ‖z‖^2 + (∑ i ∈ I, ‖nodes i‖^2) +
      2*‖z‖*‖∑ i ∈ I, nodes i‖ := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, sum_sub_distrib,
    sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum,
    ← mul_sum, ← map_sum]
  have h := (neg_le_abs (z * conj (∑ i ∈ I, nodes i)).re).trans
    (Complex.abs_re_le_norm _)
  rw [norm_mul, Complex.norm_conj] at h
  linarith
open PowerSeries in
theorem horizontal_contact {K : Type*} [Field K] (x : K⟦X⟧) (u : K) (ν : ℕ)
    (hx : constantCoeff x = u) (hν : (x - C u).order = ν)
    (p : Polynomial K) (hp : p ≠ 0) :
    (p.eval₂ C x).order = (p.rootMultiplicity u * ν : ℕ) := by
  obtain ⟨q, he, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp u
  have hq' : q.eval u ≠ 0 := fun h ↦ hq (Polynomial.dvd_iff_isRoot.mpr h)
  have hconst : constantCoeff (q.eval₂ C x) = q.eval u := by
    clear he hq hq'
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [ha,hb]
    | monomial n a => simp [Polynomial.eval₂_monomial, hx]
  have hu : IsUnit (q.eval₂ C x) := isUnit_iff_constantCoeff.mpr (hconst ▸
      isUnit_iff_ne_zero.mpr hq')
  conv_lhs => rw [he]
  simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    order_mul, order_pow, order_zero_of_unit hu, hν, nsmul_eq_mul]
theorem column_denominator {b t : ℕ} (n d : Fin b → ℕ) (hn : ∑ i, n i ≤ t)
    (hd : ∀ i, d i ∣ 3 * max 1 (n i)) :
    (∏ i, d i) ∣ 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id := by
  apply (prod_dvd_prod_of_dvd d (fun i ↦ 3*max 1 (n i)) (fun i _ ↦ hd i)).trans
  simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  exact Nat.mul_dvd_mul_left _ (integration_denominator n hn)
open InnerProductSpace in
theorem projected_determinant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ E)
    (f : Fin n → E) (hd : Module.finrank ℂ E = Fintype.card (Fin n))
    (budget : Fin n → ℝ)
    (proj : ∀ i, ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) i) (f i)‖ ≤ budget i) :
    ‖b.toBasis.det f‖ ≤ ∏ i, budget i := by
  let g := gramSchmidtOrthonormalBasis hd f
  have changeBasis : b.toBasis.det f = b.toBasis.det g * g.toBasis.det f := by
    conv_lhs => rw [b.toBasis.det.eq_smul_basis_det g.toBasis]
    rfl
  rw [changeBasis, norm_mul, OrthonormalBasis.det_to_matrix_orthonormalBasis,one_mul]
  change ‖(gramSchmidtOrthonormalBasis hd f).toBasis.det f‖ ≤ _
  rw [gramSchmidtOrthonormalBasis_det, norm_prod]
  exact prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ proj i)
open scoped Classical in
open NumberField in
theorem distinguished_place_lower {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (x : K) (hx : x ≠ 0) (H : ℝ) (hH : 0 ≤ H)
    (other : (∏ v ∈ (univ.erase w), v x ^ InfinitePlace.mult v) *
      (∏ᶠ v : FinitePlace K, v x) ≤ Real.exp H) : -H ≤ Real.log (w x) := by
  classical
  have prod := NumberField.prod_abs_eq_one hx
  have hsplit := prod_erase_mul (univ : Finset (InfinitePlace K))
    (fun v ↦ v x ^ InfinitePlace.mult v) (mem_univ w)
  rw [← hsplit] at prod
  have combined : (w x ^ InfinitePlace.mult w)*((∏ v ∈ univ.erase w, v x ^ InfinitePlace.mult v)*
      (∏ᶠ v : FinitePlace K, v x)) = 1 := by convert prod using 1; ring
  have wp : 0 < w x := by
    rw [← InfinitePlace.norm_embedding_eq]; exact norm_pos_iff.mpr ((map_ne_zero _).mpr hx)
  have hle := mul_le_mul_of_nonneg_left other (pow_nonneg wp.le (InfinitePlace.mult w))
  rw [combined] at hle
  have hlog := Real.log_le_log zero_lt_one hle
  rw [Real.log_one,Real.log_mul (pow_ne_zero _ wp.ne') (Real.exp_ne_zero _),
    Real.log_pow,Real.log_exp] at hlog
  by_cases pos : 0 ≤ Real.log (w x)
  · linarith
  · have mult : (1:ℝ) ≤ InfinitePlace.mult w := InfinitePlace.one_le_mult
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mult) (le_of_not_ge pos)]
end GammaMeasure
end
-- GammaDiskInterpolation
section
namespace GammaMeasure
open Finset
open scoped ComplexConjugate Topology
section DiskDefinitions
variable {ι : Type*}
noncomputable def diskMu1 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  ‖∑ s ∈ I, nodes s‖ / (I.card : ℝ)
noncomputable def diskMu2 (I : Finset ι) (nodes : ι → ℂ) : ℝ :=
  (∑ s ∈ I, ‖nodes s‖ ^ 2) / (I.card : ℝ)
noncomputable def diskV (I : Finset ι) (nodes : ι → ℂ) (R : ℝ) : ℝ :=
  R ^ 2 + diskMu2 I nodes + 2 * R * diskMu1 I nodes
noncomputable def diskGain (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ : ℝ) : ℝ :=
  let vstar := R₀ / R₁ ^ 2
  (I.card : ℝ) *
    (Real.log (R₁ / Real.sqrt (diskV I nodes R₀)) -
      vstar * diskMu1 I nodes -
      vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))
noncomputable def diskCardX (I : Finset ι) (nodes : ι → ℂ) (rstar Lstar R : ℝ) : ℝ :=
  ((I.card : ℝ) - 1) / 2 *
      Real.log ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) +
    Real.log (R + rstar) - Lstar
noncomputable def diskG0 (I : Finset ι) (nodes : ι → ℂ)
    (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ) : ℝ :=
  (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) *
    Real.exp ((t₀ : ℝ) *
      (max (diskCardX I nodes rstar Lstar R₀)
          (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
        S₁ / 2 + S₂ / 4))
lemma log_diskG0 (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ : ℝ) (t₀ : ℕ)
    (hI : I.Nonempty) (ht₀ : 0 < t₀) :
    Real.log (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀) =
      (t₀ : ℝ) *
        (max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
          S₁ / 2 + S₂ / 4) +
      Real.log (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2) := by
  have hN : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have ht : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  unfold diskG0
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp, add_comm]
lemma diskMu1_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu1 I nodes := by
  unfold diskMu1; positivity
lemma diskMu2_nonneg (I : Finset ι) (nodes : ι → ℂ) : 0 ≤ diskMu2 I nodes := by
  unfold diskMu2
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
lemma diskV_pos (I : Finset ι) (nodes : ι → ℂ) {R : ℝ} (hR : 0 < R) :
    0 < diskV I nodes R := by
  unfold diskV
  have h1 : 0 ≤ diskMu1 I nodes := diskMu1_nonneg I nodes
  have h2 : 0 ≤ diskMu2 I nodes := diskMu2_nonneg I nodes
  nlinarith [sq_pos_of_pos hR]
lemma disk_sum_sq_le_card_mul_V (I : Finset ι) (hI : I.Nonempty) (nodes : ι → ℂ)
    {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    ∑ s ∈ I, ‖z - nodes s‖ ^ 2 ≤ (I.card : ℝ) * diskV I nodes R := by
  have hN : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hI).ne'
  have hsm := disk_second_moment I nodes z
  rw [hz] at hsm
  refine hsm.trans_eq ?_
  unfold diskV diskMu1 diskMu2
  field_simp [hN]
end DiskDefinitions
section ElementaryAnalyticBounds
lemma neg_log_one_sub_le {u : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + u ^ 2 := by
  have hbl := blaschke_log_lower (u : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]; linarith)
  have hnorm : ‖(u : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu₀]
  have h1u : ‖(1 : ℂ) - (u : ℂ)‖ = 1 - u := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [Complex.ofReal_re, hnorm, h1u] at hbl
  have hden : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
  have hquad : u ^ 2 / (2 * (1 - u)) ≤ u ^ 2 :=
    div_le_self (sq_nonneg u) hden
  linarith
end ElementaryAnalyticBounds
section BlaschkeProduct
variable {ι : Type*}
noncomputable def blaschkeFactor (R₁ : ℝ) (a z : ℂ) : ℂ :=
  (R₁ : ℂ) * (z - a) / ((R₁ : ℂ) ^ 2 - conj a * z)
noncomputable def blaschkeProd (I : Finset ι) (nodes : ι → ℂ) (R₁ : ℝ) (z : ℂ) : ℂ :=
  ∏ s ∈ I, blaschkeFactor R₁ (nodes s) z
lemma blaschkeDenom_ne_zero {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ ≤ R₁) :
    (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 := by
  intro h
  have heq : (R₁ : ℂ) ^ 2 = conj a * z := sub_eq_zero.mp h
  have hn := congrArg norm heq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁,
    norm_mul, Complex.norm_conj] at hn
  have hlt : ‖a‖ * ‖z‖ < R₁ ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg z]
  linarith
lemma norm_blaschkeFactor_eq_one {R₁ : ℝ} {a z : ℂ} (hR₁ : 0 < R₁)
    (ha : ‖a‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeFactor R₁ a z‖ = 1 := by
  unfold blaschkeFactor
  have hden_ne : (R₁ : ℂ) ^ 2 - conj a * z ≠ 0 :=
    blaschkeDenom_ne_zero hR₁ ha hz.le
  have hsq : (R₁ : ℂ) ^ 2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    push_cast
    rfl
  have hfac : (R₁ : ℂ) ^ 2 - conj a * z = z * conj (z - a) := by
    rw [hsq, map_sub]
    ring
  rw [norm_div, hfac, norm_mul, norm_mul, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁, hz]
  have hpos : R₁ * ‖z - a‖ ≠ 0 := by
    have hza : z - a ≠ 0 := by
      intro h0
      have : z = a := sub_eq_zero.mp h0
      rw [this] at hz
      linarith
    exact mul_ne_zero hR₁.ne' (norm_ne_zero_iff.mpr hza)
  exact div_self hpos
lemma norm_blaschkeProd_eq_one (I : Finset ι) (nodes : ι → ℂ) {R₁ : ℝ} {z : ℂ}
    (hR₁ : 0 < R₁) (hin : ∀ s ∈ I, ‖nodes s‖ < R₁) (hz : ‖z‖ = R₁) :
    ‖blaschkeProd I nodes R₁ z‖ = 1 := by
  unfold blaschkeProd
  rw [norm_prod]
  exact prod_eq_one fun s hs ↦ norm_blaschkeFactor_eq_one hR₁ (hin s hs) hz
lemma norm_blaschkeProd_le_exp_neg_gain (I : Finset ι) (nodes : ι → ℂ)
    {rstar R₀ R₁ : ℝ} (hI : I.Nonempty) (hr : 0 ≤ rstar) (hR₀ : rstar < R₀) (hR₁ : R₀ < R₁)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar) {z : ℂ} (hz : ‖z‖ = R₀) :
    ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) := by
  have hR₀pos : 0 < R₀ := hr.trans_lt hR₀
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hNpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr hI)
  have hVpos : 0 < diskV I nodes R₀ := diskV_pos I nodes hR₀pos
  let vstar := R₀ / R₁ ^ 2
  have hvstar_pos : 0 < vstar := by dsimp [vstar]; positivity
  have hvr_lt : vstar * rstar < 1 := by
    dsimp [vstar]
    rw [div_mul_eq_mul_div, div_lt_one (pow_pos hR₁pos 2)]
    nlinarith
  have h1vr_pos : 0 < 1 - vstar * rstar := sub_pos.mpr hvr_lt
  let w : ι → ℂ := fun s ↦ conj (nodes s) * z / (R₁ : ℂ) ^ 2
  have hw_norm (s : ι) : ‖w s‖ = vstar * ‖nodes s‖ := by
    dsimp [w, vstar]
    rw [norm_div, norm_mul, Complex.norm_conj, hz, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    ring
  have hw_lt (s : ι) (hs : s ∈ I) : ‖w s‖ < 1 := by
    rw [hw_norm s]
    exact (mul_le_mul_of_nonneg_left (hin s hs) hvstar_pos.le).trans_lt hvr_lt
  have hfactor (s : ι) :
      blaschkeFactor R₁ (nodes s) z = ((z - nodes s) / (R₁ : ℂ)) / (1 - w s) := by
    unfold blaschkeFactor
    dsimp [w]
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    field_simp [hR₁c]
  have hprod_eq :
      ‖blaschkeProd I nodes R₁ z‖ =
        (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) := by
    unfold blaschkeProd
    simp_rw [hfactor]
    rw [norm_prod]
    simp_rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
    rw [prod_div_distrib, prod_div_distrib, prod_const, div_div]
  have hnum_le : ∏ s ∈ I, ‖z - nodes s‖ ≤ diskV I nodes R₀ ^ ((I.card : ℝ) / 2) :=
    disk_product I hI z nodes (diskV I nodes R₀) (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have h1w_pos (s : ι) (hs : s ∈ I) : 0 < ‖1 - w s‖ := by
    have hlt := hw_lt s hs
    have hne : (1 : ℂ) - w s ≠ 0 := by
      intro h0
      have : w s = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hlt
      exact lt_irrefl 1 hlt
    exact norm_pos_iff.mpr hne
  have hden_pos : 0 < ∏ s ∈ I, ‖1 - w s‖ := prod_pos fun s hs ↦ h1w_pos s hs
  have hden_log_lower :
      -(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) ≤
        Real.log (∏ s ∈ I, ‖1 - w s‖) := by
    rw [Real.log_prod fun s hs ↦ (h1w_pos s hs).ne']
    have hterm (s : ι) (hs : s ∈ I) :
        -(w s).re - vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) ≤
          Real.log ‖1 - w s‖ := by
      have hbl := blaschke_log_lower (w s) (hw_lt s hs)
      have hsub : 1 - vstar * rstar ≤ 1 - ‖w s‖ := by
        rw [hw_norm s]
        nlinarith [hin s hs]
      have hfrac : ‖w s‖ ^ 2 / (2 * (1 - ‖w s‖)) ≤
          vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) := by
        rw [hw_norm s] at hsub
        rw [hw_norm s, mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      linarith
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, sum_neg_distrib] at hsum
    have hre : ∑ s ∈ I, (w s).re ≤ (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
      have hsum_w : ∑ s ∈ I, w s = conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2) := by
        dsimp [w]
        rw [map_sum, sum_mul]
        refine sum_congr rfl fun s _ ↦ ?_
        ring
      rw [← Complex.re_sum, hsum_w]
      calc
        (conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)).re
            ≤ ‖conj (∑ s ∈ I, nodes s) * (z / (R₁ : ℂ) ^ 2)‖ := Complex.re_le_norm _
        _ = ‖∑ s ∈ I, nodes s‖ * vstar := by
            rw [norm_mul, Complex.norm_conj, norm_div, hz, norm_pow,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁pos]
        _ = (I.card : ℝ) * (vstar * diskMu1 I nodes) := by
            unfold diskMu1
            field_simp [hNpos.ne']
    have hsq_sum :
        ∑ s ∈ I, vstar ^ 2 * ‖nodes s‖ ^ 2 / (2 * (1 - vstar * rstar)) =
          (I.card : ℝ) * (vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))) := by
      unfold diskMu2
      rw [← sum_div, ← mul_sum]
      field_simp [hNpos.ne']
    linarith
  have hden_exp :
      Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar)))) ≤
        ∏ s ∈ I, ‖1 - w s‖ := by
    rw [← Real.exp_log hden_pos]
    exact Real.exp_le_exp.mpr hden_log_lower
  rw [hprod_eq]
  have hstep :
      (∏ s ∈ I, ‖z - nodes s‖) / (R₁ ^ I.card * ∏ s ∈ I, ‖1 - w s‖) ≤
        diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
          (R₁ ^ I.card *
            Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
              vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by
    exact div_le_div₀ (by positivity) hnum_le
      (by positivity)
      (mul_le_mul_of_nonneg_left hden_exp (pow_nonneg hR₁pos.le _))
  refine hstep.trans_eq ?_
  have hrhs_pos : 0 < diskV I nodes R₀ ^ ((I.card : ℝ) / 2) /
      (R₁ ^ I.card *
        Real.exp (-(I.card : ℝ) * (vstar * diskMu1 I nodes +
          vstar ^ 2 * diskMu2 I nodes / (2 * (1 - vstar * rstar))))) := by positivity
  rw [← Real.exp_log hrhs_pos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hVpos,
    Real.log_mul (pow_ne_zero _ hR₁pos.ne') (Real.exp_ne_zero _),
    Real.log_pow, Real.log_exp]
  unfold diskGain
  dsimp only [vstar]
  rw [Real.log_div hR₁pos.ne' (Real.sqrt_pos.mpr hVpos).ne', Real.log_sqrt hVpos.le]
  ring
end BlaschkeProduct
section CardinalPolynomials
variable {ι : Type*} [DecidableEq ι]
noncomputable def lagrangePoly (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (z : ℂ) : ℂ :=
  ∏ s ∈ I.erase w₀, (z - nodes s) / (nodes w₀ - nodes s)
noncomputable def lagrangeInvPow (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ) (ζ : ℂ) : ℂ :=
  (lagrangePoly I nodes w₀ (nodes w₀ + ζ))⁻¹ ^ t₀
noncomputable def cardinalCoeff (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ l : ℕ) : ℂ :=
  iteratedDeriv l (lagrangeInvPow I nodes w₀ t₀) 0 / (l.factorial : ℂ)
noncomputable def hermiteCardinal (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ)
    (z : ℂ) : ℂ :=
  lagrangePoly I nodes w₀ z ^ t₀ * (z - nodes w₀) ^ t *
    ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l
noncomputable def hermiteInterpolant (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ)
    (G : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ w₀ ∈ I, ∑ t ∈ range t₀,
    (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
      hermiteCardinal I nodes w₀ t₀ t z
private lemma differentiable_finset_prod {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∏ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
private lemma differentiable_finset_sum {α : Type*} (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, Differentiable ℂ (f a)) :
    Differentiable ℂ (fun z ↦ ∑ a ∈ s, f a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (mem_insert_of_mem hb))
lemma lagrangePoly_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) :
    Differentiable ℂ (lagrangePoly I nodes w₀) := by
  unfold lagrangePoly
  exact differentiable_finset_prod _ _ fun s _ ↦
    (differentiable_id.sub (differentiable_const _)).div_const _
lemma hermiteCardinal_differentiable (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ t : ℕ) :
    Differentiable ℂ (hermiteCardinal I nodes w₀ t₀ t) := by
  unfold hermiteCardinal
  refine (((lagrangePoly_differentiable I nodes w₀).pow t₀).mul
    ((differentiable_id.sub (differentiable_const _)).pow t)).mul ?_
  exact differentiable_finset_sum _ _ fun l _ ↦
    (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)
lemma hermiteInterpolant_differentiable (I : Finset ι) (nodes : ι → ℂ) (t₀ : ℕ) (G : ℂ → ℂ) :
    Differentiable ℂ (hermiteInterpolant I nodes t₀ G) := by
  unfold hermiteInterpolant
  exact differentiable_finset_sum _ _ fun w₀ _ ↦
    differentiable_finset_sum _ _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀ t)
lemma norm_lagrangePoly_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {rstar Lstar R : ℝ} (hN : 2 ≤ I.card) (hw₀ : w₀ ∈ I) (hr : 0 ≤ rstar) (hR : 0 < R)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖lagrangePoly I nodes w₀ z‖ ≤ Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar) := by
  have hI : I.Nonempty := ⟨w₀, hw₀⟩
  have hcard_erase : (I.erase w₀).card = I.card - 1 := card_erase_of_mem hw₀
  have hcard_pos : 0 < (I.erase w₀).card := by omega
  have hI' : (I.erase w₀).Nonempty := card_pos.mp hcard_pos
  have hN1_pos : (0 : ℝ) < (I.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hcard_cast : ((I.erase w₀).card : ℝ) = (I.card : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub (by omega : 1 ≤ I.card), Nat.cast_one]
  have hVpos : 0 < diskV I nodes R := diskV_pos I nodes hR
  have hNpos : (0 : ℝ) < I.card := by
    have : (2 : ℝ) ≤ I.card := by exact_mod_cast hN
    linarith
  have hsum_erase :
      ∑ s ∈ I.erase w₀, ‖z - nodes s‖ ^ 2 ≤
        ((I.erase w₀).card : ℝ) * ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) := by
    rw [hcard_cast, mul_div_cancel₀ _ hN1_pos.ne']
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset w₀ I) fun _ _ _ ↦ sq_nonneg _).trans
      (disk_sum_sq_le_card_mul_V I hI nodes hz)
  have hnum_le :
      ∏ s ∈ I.erase w₀, ‖z - nodes s‖ ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) := by
    have hdp := disk_product (I.erase w₀) hI' z nodes
      ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) hsum_erase
    rwa [hcard_cast] at hdp
  have hdiff_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < ‖nodes w₀ - nodes s‖ :=
    lt_of_lt_of_le (by norm_num) (hsep s hs)
  have hden_pos : 0 < ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ :=
    prod_pos fun s hs ↦ hdiff_pos s hs
  have hden_lower : Real.exp Lstar ≤ ∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖ := by
    rw [← Real.exp_log hden_pos, Real.log_prod fun s hs ↦ (hdiff_pos s hs).ne']
    exact Real.exp_le_exp.mpr hL
  unfold lagrangePoly
  rw [norm_prod]
  simp_rw [norm_div]
  rw [prod_div_distrib]
  have hquot :
      (∏ s ∈ I.erase w₀, ‖z - nodes s‖) / (∏ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖) ≤
        ((I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1)) ^ (((I.card : ℝ) - 1) / 2) /
          Real.exp Lstar :=
    div_le_div₀ (by positivity) hnum_le (Real.exp_pos _) hden_lower
  refine hquot.trans_eq ?_
  have hRr_pos : 0 < R + rstar := by linarith
  have hbase_pos : 0 < (I.card : ℝ) * diskV I nodes R / ((I.card : ℝ) - 1) := by positivity
  unfold diskCardX
  rw [Real.exp_sub, Real.exp_add, Real.exp_log hRr_pos,
    Real.rpow_def_of_pos hbase_pos, mul_comm (Real.log _)]
  field_simp [hRr_pos.ne']
lemma lagrangePoly_shift_ne_zero (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 := by
  unfold lagrangePoly
  rw [prod_ne_zero_iff]
  intro s hs
  have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
  have hden : nodes w₀ - nodes s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h2; linarith
  have hnum : nodes w₀ + ζ - nodes s ≠ 0 := by
    intro h0
    have heq : nodes w₀ - nodes s = -ζ := by
      have : (nodes w₀ - nodes s) + ζ = 0 := by
        simpa only [add_sub_right_comm] using h0
      exact eq_neg_of_add_eq_zero_left this
    rw [heq, norm_neg] at h2
    linarith
  exact div_ne_zero hnum hden
lemma lagrangeInvPow_differentiableOn (I : Finset ι) (nodes : ι → ℂ) (w₀ : ι) (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    DifferentiableOn ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 2) := by
  intro ζ hζ
  have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
  have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
    lagrangePoly_shift_ne_zero I nodes hsep hnorm
  have hd : DifferentiableAt ℂ (fun ξ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ξ)) ζ :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).differentiableAt
  exact ((hd.inv hne).pow t₀).differentiableWithinAt
lemma norm_lagrangeInvPow_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold lagrangeInvPow lagrangePoly
  rw [norm_pow, norm_inv, norm_prod]
  have hfactor (s : ι) (hs : s ∈ I.erase w₀) :
      1 - ‖nodes w₀ - nodes s‖⁻¹ ≤ ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hne : nodes w₀ - nodes s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h2; linarith
    have heq : (nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s) =
        1 + ζ / (nodes w₀ - nodes s) := by
      field_simp [hne]; ring
    rw [heq]
    have htri : 1 - ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖(1 : ℂ) + ζ / (nodes w₀ - nodes s)‖ := by
      have h1 := norm_add_le ((1 : ℂ) + ζ / (nodes w₀ - nodes s)) (-(ζ / (nodes w₀ - nodes s)))
      rw [add_neg_cancel_right, norm_one, norm_neg] at h1
      linarith
    have hdiv : ‖ζ / (nodes w₀ - nodes s)‖ ≤ ‖nodes w₀ - nodes s‖⁻¹ := by
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hζ
    linarith
  have hu_pos (s : ι) (hs : s ∈ I.erase w₀) : 0 < 1 - ‖nodes w₀ - nodes s‖⁻¹ := by
    have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
    have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
      inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
    linarith
  have hprod_ge :
      ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
        ∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖ :=
    prod_le_prod (fun s hs ↦ (hu_pos s hs).le) hfactor
  have hprod_pos : 0 < ∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹) :=
    prod_pos hu_pos
  have hlog_bound :
      -Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹)) ≤ S₁ / 2 + S₂ / 4 := by
    rw [Real.log_prod fun s hs ↦ (hu_pos s hs).ne', ← sum_neg_distrib]
    have hterm (s : ι) (hs : s ∈ I.erase w₀) :
        -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹) ≤
          ‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := by
      have h2 : 2 ≤ ‖nodes w₀ - nodes s‖ := hsep s hs
      have hhalf : ‖nodes w₀ - nodes s‖⁻¹ ≤ 1 / 2 :=
        inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact h2)
      exact neg_log_one_sub_le (inv_nonneg.mpr (norm_nonneg _)) hhalf
    calc
      ∑ s ∈ I.erase w₀, -Real.log (1 - ‖nodes w₀ - nodes s‖⁻¹)
          ≤ ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹ + (‖nodes w₀ - nodes s‖⁻¹) ^ 2) :=
            sum_le_sum hterm
      _ = (∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹) +
            ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 := sum_add_distrib
      _ ≤ S₁ / 2 + S₂ / 4 := add_le_add hS₁ hS₂
  have hinv_le :
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹ ≤
        Real.exp (S₁ / 2 + S₂ / 4) := by
    calc
      (∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹
          ≤ (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))⁻¹ :=
            inv_anti₀ hprod_pos hprod_ge
      _ = Real.exp (-Real.log (∏ s ∈ I.erase w₀, (1 - ‖nodes w₀ - nodes s‖⁻¹))) := by
            rw [Real.exp_neg, Real.exp_log hprod_pos]
      _ ≤ Real.exp (S₁ / 2 + S₂ / 4) := Real.exp_le_exp.mpr hlog_bound
  calc
    ((∏ s ∈ I.erase w₀, ‖(nodes w₀ + ζ - nodes s) / (nodes w₀ - nodes s)‖)⁻¹) ^ t₀
        ≤ (Real.exp (S₁ / 2 + S₂ / 4)) ^ t₀ :=
          pow_le_pow_left₀ (inv_nonneg.mpr (prod_nonneg fun _ _ ↦ norm_nonneg _)) hinv_le t₀
    _ = Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by rw [← Real.exp_nat_mul]
lemma norm_cardinalCoeff_le (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {S₁ S₂ : ℝ} (t₀ l : ℕ)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hS₁ : ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4) :
    ‖cardinalCoeff I nodes w₀ t₀ l‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
  unfold cardinalCoeff
  have hdiff : DiffContOnCl ℂ (lagrangeInvPow I nodes w₀ t₀) (Metric.ball 0 1) := by
    have hd2 := lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
    refine ⟨hd2.mono (Metric.ball_subset_ball (by norm_num)), ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hd2.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  have hsphere (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
      ‖lagrangeInvPow I nodes w₀ t₀ ζ‖ ≤ Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
    have h1 : ‖ζ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
    exact norm_lagrangeInvPow_le I nodes t₀ hsep hS₁ hS₂ h1.le
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l
    (by norm_num : (0 : ℝ) < 1) hdiff hsphere
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using hbound
lemma norm_hermiteInterpolant_le (I : Finset ι) (nodes : ι → ℂ)
    {rstar Lstar S₁ S₂ R J₀ : ℝ} {t₀ : ℕ}
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR : 0 < R) (hRr1 : 1 ≤ R + rstar) (hJ₀ : 0 ≤ J₀)
    (hin : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀)
    {z : ℂ} (hz : ‖z‖ = R) :
    ‖hermiteInterpolant I nodes t₀ G z‖ ≤
      (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
        Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
  have hRr_pos : 0 < R + rstar := by linarith
  have hcard_bound (w₀ : ι) (hw₀ : w₀ ∈ I) (t : ℕ) (ht : t < t₀) :
      ‖hermiteCardinal I nodes w₀ t₀ t z‖ ≤
        (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
    unfold hermiteCardinal
    have hA := norm_lagrangePoly_le I nodes hN hw₀ hr hR (hsep w₀ hw₀) (hL w₀ hw₀) hz
    have hzw : ‖z - nodes w₀‖ ≤ R + rstar := by
      calc
        ‖z - nodes w₀‖ ≤ ‖z‖ + ‖nodes w₀‖ := norm_sub_le _ _
        _ ≤ R + rstar := by rw [hz]; linarith [hin w₀ hw₀]
    have hsum_inner :
        ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖ ≤
          (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm (l : ℕ) (hl : l ∈ range (t₀ - t)) :
          ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖ ≤
            (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := by
        have hlt : t + l < t₀ := by
          have := mem_range.mp hl
          omega
        rw [show (z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l) =
            (z - nodes w₀) ^ (t + l) * cardinalCoeff I nodes w₀ t₀ l by rw [pow_add]; ring,
          norm_mul, norm_pow]
        have hpow : ‖z - nodes w₀‖ ^ (t + l) ≤ (R + rstar) ^ t₀ :=
          (pow_le_pow_left₀ (norm_nonneg _) hzw (t + l)).trans
            (pow_le_pow_right₀ hRr1 hlt.le)
        exact mul_le_mul hpow
          (norm_cardinalCoeff_le I nodes t₀ l (hsep w₀ hw₀) (hS₁ w₀ hw₀) (hS₂ w₀ hw₀))
          (norm_nonneg _) (pow_nonneg hRr_pos.le _)
      calc
        ∑ l ∈ range (t₀ - t),
            ‖(z - nodes w₀) ^ t * (cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l)‖
            ≤ ∑ _l ∈ range (t₀ - t),
                (R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)) := sum_le_sum hterm
        _ = ((t₀ - t : ℕ) : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              simp
        _ ≤ (t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4))) := by
              gcongr
              exact Nat.sub_le t₀ t
    rw [mul_assoc, norm_mul, norm_pow]
    have hApow : ‖lagrangePoly I nodes w₀ z‖ ^ t₀ ≤
        Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
      calc
        ‖lagrangePoly I nodes w₀ z‖ ^ t₀
            ≤ (Real.exp (diskCardX I nodes rstar Lstar R) / (R + rstar)) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hA t₀
        _ = Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀ := by
              rw [div_pow, ← Real.exp_nat_mul]
    calc
      ‖lagrangePoly I nodes w₀ z‖ ^ t₀ *
          ‖(z - nodes w₀) ^ t *
            ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l‖
          ≤ (Real.exp ((t₀ : ℝ) * diskCardX I nodes rstar Lstar R) / (R + rstar) ^ t₀) *
              ((t₀ : ℝ) * ((R + rstar) ^ t₀ * Real.exp ((t₀ : ℝ) * (S₁ / 2 + S₂ / 4)))) :=
            mul_le_mul hApow hsum_inner (norm_nonneg _) (by positivity)
      _ = (t₀ : ℝ) * Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) := by
            have hne : (R + rstar) ^ t₀ ≠ 0 := pow_ne_zero t₀ hRr_pos.ne'
            rw [show (t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4) =
                (t₀ : ℝ) * diskCardX I nodes rstar Lstar R + (t₀ : ℝ) * (S₁ / 2 + S₂ / 4) by ring,
              Real.exp_add]
            field_simp [hne]
  unfold hermiteInterpolant
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ w₀ ∈ I, ‖∑ t ∈ range t₀,
        (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) * hermiteCardinal I nodes w₀ t₀ t z‖
        ≤ ∑ w₀ ∈ I, ∑ t ∈ range t₀,
            J₀ * ((t₀ : ℝ) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4))) := by
          refine sum_le_sum fun w₀ hw₀ ↦ (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hJets w₀ hw₀ t (mem_range.mp ht))
            (hcard_bound w₀ hw₀ t (mem_range.mp ht)) (norm_nonneg _) hJ₀
    _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R + S₁ / 2 + S₂ / 4)) * J₀ := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
end CardinalPolynomials
section JetMatching
variable {ι : Type*} [DecidableEq ι]
lemma iteratedDeriv_pow_sub_at_self (k m : ℕ) (a : ℂ) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m) a = if k = m then (m.factorial : ℂ) else 0 := by
  have h := congrFun (iteratedDeriv_comp_sub_const k (fun z : ℂ ↦ z ^ m) a) a
  rw [sub_self, iteratedDeriv_fun_pow_zero] at h
  rw [h]
  split_ifs <;> simp
lemma iteratedDeriv_pow_sub_mul_eq_zero {k m : ℕ} {a : ℂ} {q : ℂ → ℂ}
    (hq : ContDiffAt ℂ k q a) (hkm : k < m) :
    iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * q z) a = 0 := by
  have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) a :=
    ((contDiff_id.sub contDiff_const).pow m).contDiffAt
  rw [iteratedDeriv_fun_mul hp hq]
  refine sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hne : i ≠ m := ne_of_lt (hik.trans_lt hkm)
  rw [iteratedDeriv_pow_sub_at_self, if_neg hne, mul_zero, zero_mul]
lemma iteratedDeriv_pow_sub_mul_self {n : ℕ} {a : ℂ} {g : ℂ → ℂ}
    (hg : ContDiffAt ℂ n g a) :
    iteratedDeriv n (fun z : ℂ ↦ (z - a) ^ n * g z) a = (n.factorial : ℂ) * g a := by
  have hp : ContDiffAt ℂ n (fun z : ℂ ↦ (z - a) ^ n) a :=
    ((contDiff_id.sub contDiff_const).pow n).contDiffAt
  rw [iteratedDeriv_fun_mul hp hg]
  rw [sum_eq_single n]
  · simp [iteratedDeriv_pow_sub_at_self]
  · intro i hi hne
    rw [iteratedDeriv_pow_sub_at_self, if_neg hne, mul_zero, zero_mul]
  · intro hn
    exact absurd (mem_range.mpr (Nat.lt_succ_self n)) hn
lemma iteratedDeriv_hermiteCardinal_ne (I : Finset ι) (nodes : ι → ℂ) {w₀ s : ι}
    {t₀ t k : ℕ} (hs : s ∈ I) (hne : s ≠ w₀) (hk : k < t₀) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes s) = 0 := by
  have hsmem : s ∈ I.erase w₀ := mem_erase.mpr ⟨hne, hs⟩
  let Q : ℂ → ℂ := fun z ↦
    ((nodes w₀ - nodes s)⁻¹ *
        ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ *
      (z - nodes w₀) ^ t *
      ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * (z - nodes w₀) ^ l
  have hQdiff : Differentiable ℂ Q := by
    dsimp [Q]
    refine (((((differentiable_const _).mul
      (differentiable_finset_prod _ _ fun u _ ↦
        (differentiable_id.sub (differentiable_const _)).div_const _)).pow t₀).mul
      ((differentiable_id.sub (differentiable_const _)).pow t)).mul
      (differentiable_finset_sum _ _ fun l _ ↦
        (differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow l)))
  have hQcont : ContDiffAt ℂ k Q (nodes s) :=
    (hQdiff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have heq : hermiteCardinal I nodes w₀ t₀ t = fun z ↦ (z - nodes s) ^ t₀ * Q z := by
    funext z
    unfold hermiteCardinal lagrangePoly
    rw [← mul_prod_erase (I.erase w₀) _ hsmem]
    dsimp [Q]
    have hfac :
        ((z - nodes s) / (nodes w₀ - nodes s) *
            ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ =
          (z - nodes s) ^ t₀ *
            ((nodes w₀ - nodes s)⁻¹ *
              ∏ u ∈ (I.erase w₀).erase s, (z - nodes u) / (nodes w₀ - nodes u)) ^ t₀ := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hfac]
    ring
  rw [heq]
  exact iteratedDeriv_pow_sub_mul_eq_zero hQcont hk
lemma iteratedDeriv_hermiteCardinal_self (I : Finset ι) (nodes : ι → ℂ) {w₀ : ι}
    {t₀ t k : ℕ} (ht : t < t₀) (hk : k < t₀)
    (hsep : ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖) :
    iteratedDeriv k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀) =
      if k = t then (t.factorial : ℂ) else 0 := by
  have hshift := congrFun
    (iteratedDeriv_comp_const_add k (hermiteCardinal I nodes w₀ t₀ t) (nodes w₀)) 0
  rw [add_zero] at hshift
  rw [← hshift]
  let f : ℂ → ℂ := fun ζ ↦ lagrangePoly I nodes w₀ (nodes w₀ + ζ) ^ t₀
  let ψ : ℂ → ℂ := lagrangeInvPow I nodes w₀ t₀
  let T : ℂ → ℂ := fun ζ ↦ ∑ l ∈ range (t₀ - t), cardinalCoeff I nodes w₀ t₀ l * ζ ^ l
  have hf_diff : Differentiable ℂ f :=
    ((lagrangePoly_differentiable I nodes w₀).comp
      ((differentiable_const _).add differentiable_id)).pow t₀
  have hf_cont : ContDiffAt ℂ k f 0 :=
    (hf_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hψ_diffOn : DifferentiableOn ℂ ψ (Metric.ball 0 2) :=
    lagrangeInvPow_differentiableOn I nodes w₀ t₀ hsep
  have hψ_cont (n : ℕ) : ContDiffAt ℂ n ψ 0 :=
    (hψ_diffOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hT_diff : Differentiable ℂ T :=
    differentiable_finset_sum _ _ fun l _ ↦ (differentiable_const _).mul (differentiable_id.pow l)
  have hT_cont (n : ℕ) : ContDiffAt ℂ n T 0 :=
    (hT_diff.differentiableOn.contDiffOn isOpen_univ).contDiffAt Filter.univ_mem
  have hT_deriv (m : ℕ) (hm : m < t₀ - t) :
      iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 = 0 := by
    have hsub : iteratedDeriv m (fun ζ ↦ T ζ - ψ ζ) 0 =
        iteratedDeriv m T 0 - iteratedDeriv m ψ 0 :=
      iteratedDeriv_fun_sub (hT_cont m) (hψ_cont m)
    rw [hsub]
    have hTm : iteratedDeriv m T 0 = iteratedDeriv m ψ 0 := by
      dsimp [T]
      rw [iteratedDeriv_fun_sum fun l _ ↦
        (contDiff_const.mul (contDiff_id.pow l)).contDiffAt]
      rw [sum_eq_single m]
      · rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_pos rfl]
        unfold cardinalCoeff
        have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        exact div_mul_cancel₀ _ hfac
      · intro l _ hne
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, if_neg hne.symm,
          Nat.cast_zero, mul_zero]
      · intro hm'
        exact absurd (mem_range.mpr hm) hm'
    rw [hTm, sub_self]
  have hev : (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) =ᶠ[𝓝 (0 : ℂ)]
      (fun ζ ↦ f ζ * (ζ ^ t * (T ζ - ψ ζ))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 2))]
      with ζ hζ
    have hnorm : ‖ζ‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have hne : lagrangePoly I nodes w₀ (nodes w₀ + ζ) ≠ 0 :=
      lagrangePoly_shift_ne_zero I nodes hsep hnorm
    have hfψ : f ζ * ψ ζ = 1 := by
      dsimp [f, ψ, lagrangeInvPow]
      rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
    unfold hermiteCardinal
    simp only [add_sub_cancel_left]
    calc
      f ζ * ζ ^ t * T ζ - ζ ^ t
          = f ζ * ζ ^ t * T ζ - (f ζ * ψ ζ) * ζ ^ t := by rw [hfψ, one_mul]
      _ = f ζ * (ζ ^ t * (T ζ - ψ ζ)) := by ring
  have hpow_cont (n : ℕ) : ContDiffAt ℂ n (fun ζ : ℂ ↦ ζ ^ t) 0 :=
    (contDiff_id.pow t).contDiffAt
  have hdiff_zero :
      iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ) - ζ ^ t) 0 = 0 := by
    rw [hev.iteratedDeriv_eq k]
    have hprod_cont : ContDiffAt ℂ k (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 :=
      (hpow_cont k).mul ((hT_cont k).sub (hψ_cont k))
    rw [iteratedDeriv_fun_mul hf_cont hprod_cont]
    refine sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmid : iteratedDeriv (k - i) (fun ζ ↦ ζ ^ t * (T ζ - ψ ζ)) 0 = 0 := by
      rw [iteratedDeriv_fun_mul (hpow_cont (k - i)) ((hT_cont (k - i)).sub (hψ_cont (k - i)))]
      refine sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hjt : j = t
      · subst hjt
        have hm : k - i - j < t₀ - j := by omega
        rw [hT_deriv (k - i - j) hm, mul_zero]
      · rw [iteratedDeriv_fun_pow_zero, if_neg hjt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hmid, mul_zero]
  have hH_cont : ContDiffAt ℂ k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 :=
    (((hermiteCardinal_differentiable I nodes w₀ t₀ t).comp
      ((differentiable_const _).add differentiable_id)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hsub := iteratedDeriv_fun_sub hH_cont (hpow_cont k)
  rw [hdiff_zero] at hsub
  have heq : iteratedDeriv k (fun ζ ↦ hermiteCardinal I nodes w₀ t₀ t (nodes w₀ + ζ)) 0 =
      iteratedDeriv k (fun ζ : ℂ ↦ ζ ^ t) 0 := sub_eq_zero.mp hsub.symm
  rw [heq, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp
lemma iteratedDeriv_sub_hermiteInterpolant_eq_zero (I : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} {t₀ : ℕ}
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    {s : ι} (hs : s ∈ I) (hs_in : nodes s ∈ Metric.ball 0 R₁) {k : ℕ} (hk : k < t₀) :
    iteratedDeriv k (fun z ↦ G z - hermiteInterpolant I nodes t₀ G z) (nodes s) = 0 := by
  have hG_cont : ContDiffAt ℂ k G (nodes s) :=
    (hG.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds hs_in)
  have hH_cont : ContDiffAt ℂ k (hermiteInterpolant I nodes t₀ G) (nodes s) :=
    ((hermiteInterpolant_differentiable I nodes t₀ G).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  rw [iteratedDeriv_fun_sub hG_cont hH_cont]
  have hterm_cont (w₀ : ι) (t : ℕ) :
      ContDiffAt ℂ k
        (fun z ↦ (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
          hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    (((differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
        t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hinner_cont (w₀ : ι) :
      ContDiffAt ℂ k
        (fun z ↦ ∑ t ∈ range t₀,
          (iteratedDeriv t G (nodes w₀) / (t.factorial : ℂ)) *
            hermiteCardinal I nodes w₀ t₀ t z) (nodes s) :=
    ((differentiable_finset_sum (range t₀) _ fun t _ ↦
      (differentiable_const _).mul (hermiteCardinal_differentiable I nodes w₀ t₀
          t)).differentiableOn.contDiffOn
      isOpen_univ).contDiffAt Filter.univ_mem
  have hH_val : iteratedDeriv k (hermiteInterpolant I nodes t₀ G) (nodes s) =
      iteratedDeriv k G (nodes s) := by
    unfold hermiteInterpolant
    rw [iteratedDeriv_fun_sum fun w₀ _ ↦ hinner_cont w₀]
    rw [sum_eq_single s]
    · rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont s t]
      rw [sum_eq_single k]
      · rw [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes hk hk (hsep s hs), if_pos rfl]
        have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact div_mul_cancel₀ _ hfac
      · intro t ht hne
        simp [iteratedDeriv_const_mul_field,
          iteratedDeriv_hermiteCardinal_self I nodes (mem_range.mp ht) hk (hsep s hs),
          if_neg hne.symm]
      · intro hk'
        exact absurd (mem_range.mpr hk) hk'
    · intro w₀ _ hne
      rw [iteratedDeriv_fun_sum fun t _ ↦ hterm_cont w₀ t]
      refine sum_eq_zero fun t _ ↦ ?_
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_hermiteCardinal_ne I nodes hs hne.symm hk, mul_zero]
    · intro hs'
      exact absurd hs hs'
  rw [hH_val, sub_self]
end JetMatching
section DivisionAndMaxModulus
lemma diffContOnCl_dslope_ball {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁) :
    DiffContOnCl ℂ (dslope f a) (Metric.ball 0 R₁) := by
  have hnhds : Metric.ball (0 : ℂ) R₁ ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha
  have hcl_nhds : closure (Metric.ball (0 : ℂ) R₁) ∈ 𝓝 a :=
    Filter.mem_of_superset hnhds subset_closure
  refine ⟨(Complex.differentiableOn_dslope hnhds).mpr hf.differentiableOn, ?_⟩
  exact (continuousOn_dslope hcl_nhds).mpr
    ⟨hf.continuousOn, hf.differentiableOn.differentiableAt hnhds⟩
lemma factor_out_single_node {f : ℂ → ℂ} {R₁ : ℝ} {a : ℂ} (t₀ : ℕ)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁)) (ha : a ∈ Metric.ball 0 R₁)
    (hzero : ∀ k < t₀, iteratedDeriv k f a = 0) :
    ∃ q : ℂ → ℂ, DiffContOnCl ℂ q (Metric.ball 0 R₁) ∧ ∀ z, f z = (z - a) ^ t₀ * q z := by
  induction t₀ with
  | zero =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hfq⟩ := ih (fun k hk ↦ hzero k (Nat.lt_succ_of_lt hk))
    have hq_cont : ContDiffAt ℂ n q a :=
      (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
        (Metric.isOpen_ball.mem_nhds ha)
    have hqa : q a = 0 := by
      have hn : iteratedDeriv n f a = 0 := hzero n (Nat.lt_succ_self n)
      have heq : f = fun z ↦ (z - a) ^ n * q z := funext hfq
      rw [heq, iteratedDeriv_pow_sub_mul_self hq_cont] at hn
      exact (mul_eq_zero.mp hn).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    refine ⟨dslope q a, diffContOnCl_dslope_ball hq ha, fun z ↦ ?_⟩
    have hd : (z - a) * dslope q a z = q z := by
      simpa [smul_eq_mul, hqa] using sub_smul_dslope q a z
    rw [hfq z, pow_succ, mul_assoc, hd]
lemma iteratedDeriv_eq_zero_of_mul_pow_ne {m : ℕ} {a b : ℂ} {g : ℂ → ℂ}
    (hne : b ≠ a) {n : ℕ}
    (hg : ∀ k < n, ContDiffAt ℂ k g b)
    (hzero : ∀ k < n, iteratedDeriv k (fun z : ℂ ↦ (z - a) ^ m * g z) b = 0) :
    ∀ k < n, iteratedDeriv k g b = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hp : ContDiffAt ℂ k (fun z : ℂ ↦ (z - a) ^ m) b :=
      ((contDiff_id.sub contDiff_const).pow m).contDiffAt
    have h0 := hzero k hk
    rw [iteratedDeriv_fun_mul hp (hg k hk)] at h0
    rw [sum_eq_single 0] at h0
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
        Nat.sub_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hne))
    · intro i hi hi0
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hlt : k - i < k := Nat.sub_lt_self (Nat.pos_of_ne_zero hi0) hik
      rw [ih (k - i) hlt (hlt.trans hk), mul_zero]
    · intro h0'
      exact absurd (mem_range.mpr (Nat.succ_pos k)) h0'
lemma factor_out_nodes {ι : Type*} (S : Finset ι) (nodes : ι → ℂ)
    {R₁ : ℝ} (t₀ : ℕ) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R₁))
    (hin : ∀ s ∈ S, nodes s ∈ Metric.ball 0 R₁)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, nodes a = nodes b → a = b)
    (hzero : ∀ s ∈ S, ∀ k < t₀, iteratedDeriv k f (nodes s) = 0) :
    ∃ Q : ℂ → ℂ, DiffContOnCl ℂ Q (Metric.ball 0 R₁) ∧
      ∀ z, f z = (∏ s ∈ S, (z - nodes s) ^ t₀) * Q z := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f, hf, fun z ↦ by simp⟩
  | insert a S ha ih =>
    obtain ⟨q, hq, hfq⟩ := factor_out_single_node t₀ hf (hin a (mem_insert_self a S))
      (hzero a (mem_insert_self a S))
    have hq_zero (s : ι) (hs : s ∈ S) : ∀ k < t₀, iteratedDeriv k q (nodes s) = 0 := by
      have hne : nodes s ≠ nodes a := by
        intro heq
        exact ha (hinj s (mem_insert_of_mem hs) a (mem_insert_self a S) heq ▸ hs)
      have hqs_in : nodes s ∈ Metric.ball 0 R₁ := hin s (mem_insert_of_mem hs)
      refine iteratedDeriv_eq_zero_of_mul_pow_ne (m := t₀) hne
        (fun k _ ↦ (hq.differentiableOn.contDiffOn Metric.isOpen_ball).contDiffAt
          (Metric.isOpen_ball.mem_nhds hqs_in))
        (fun k hk ↦ ?_)
      have heq : (fun z ↦ (z - nodes a) ^ t₀ * q z) = f := (funext hfq).symm
      rw [heq]
      exact hzero s (mem_insert_of_mem hs) k hk
    obtain ⟨Q, hQ, hqQ⟩ := ih hq
      (fun s hs ↦ hin s (mem_insert_of_mem hs))
      (fun x hx y hy ↦ hinj x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
      hq_zero
    refine ⟨Q, hQ, fun z ↦ ?_⟩
    rw [prod_insert ha, mul_assoc, ← hqQ z, hfq z]
theorem disk_interpolation_bound {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ J₀ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar)
    (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁) (hJ₀ : 0 ≤ J₀)
    (hinDisk : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (hsep : ∀ w₀ ∈ I, ∀ s ∈ I.erase w₀, 2 ≤ ‖nodes w₀ - nodes s‖)
    (hL : ∀ w₀ ∈ I, Lstar ≤ ∑ s ∈ I.erase w₀, Real.log ‖nodes w₀ - nodes s‖)
    (hS₁ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, ‖nodes w₀ - nodes s‖⁻¹ ≤ S₁ / 2)
    (hS₂ : ∀ w₀ ∈ I, ∑ s ∈ I.erase w₀, (‖nodes w₀ - nodes s‖⁻¹) ^ 2 ≤ S₂ / 4)
    (G : ℂ → ℂ) (hG : DiffContOnCl ℂ G (Metric.ball 0 R₁))
    (hOuter : ∀ z : ℂ, ‖z‖ = R₁ → ‖G z‖ ≤ M₁)
    (hJets : ∀ s ∈ I, ∀ l < t₀, ‖iteratedDeriv l G (nodes s) / (l.factorial : ℂ)‖ ≤ J₀) :
    ∀ z : ℂ, ‖z‖ ≤ R₀ →
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
  have hI : I.Nonempty := card_pos.mp (by omega)
  have hR₀pos : 0 < R₀ := by linarith
  have hR₁pos : 0 < R₁ := hR₀pos.trans hR₁
  have hRr₀ : 1 ≤ R₀ + rstar := by linarith
  have hRr₁ : 1 ≤ R₁ + rstar := by linarith
  have hin_ball (s : ι) (hs : s ∈ I) : nodes s ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hinDisk s hs]
  have hinj (a : ι) (ha : a ∈ I) (b : ι) (hb : b ∈ I) (heq : nodes a = nodes b) : a = b := by
    by_contra hne
    have h2 := hsep a ha b (mem_erase.mpr ⟨Ne.symm hne, hb⟩)
    rw [heq, sub_self, norm_zero] at h2
    linarith
  let H : ℂ → ℂ := hermiteInterpolant I nodes t₀ G
  have hH_diff : Differentiable ℂ H := hermiteInterpolant_differentiable I nodes t₀ G
  have hsub_diff : DiffContOnCl ℂ (fun z ↦ G z - H z) (Metric.ball 0 R₁) :=
    hG.sub hH_diff.diffContOnCl
  have hsub_zero (s : ι) (hs : s ∈ I) (k : ℕ) (hk : k < t₀) :
      iteratedDeriv k (fun z ↦ G z - H z) (nodes s) = 0 :=
    iteratedDeriv_sub_hermiteInterpolant_eq_zero I nodes hsep G hG hs (hin_ball s hs) hk
  obtain ⟨Q, hQ, hGQ⟩ := factor_out_nodes I nodes t₀ hsub_diff hin_ball hinj hsub_zero
  let D : ℂ → ℂ := fun z ↦ ∏ s ∈ I, (((R₁ : ℂ) ^ 2 - conj (nodes s) * z) / (R₁ : ℂ)) ^ t₀
  have hD_diff : Differentiable ℂ D :=
    differentiable_finset_prod I _ fun s _ ↦
      (((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).div_const
          _).pow t₀
  let Φ : ℂ → ℂ := fun z ↦ Q z * D z
  have hΦ_diff : DiffContOnCl ℂ Φ (Metric.ball 0 R₁) :=
    ⟨hQ.differentiableOn.mul hD_diff.differentiableOn,
      hQ.continuousOn.mul hD_diff.continuous.continuousOn⟩
  have hBΦ (z : ℂ) (hz : ‖z‖ ≤ R₁) :
      G z - H z = blaschkeProd I nodes R₁ z ^ t₀ * Φ z := by
    rw [hGQ z]
    dsimp [Φ, D]
    unfold blaschkeProd blaschkeFactor
    rw [← prod_pow, mul_comm (Q z), ← mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun s hs ↦ ?_
    have hden_ne : (R₁ : ℂ) ^ 2 - conj (nodes s) * z ≠ 0 :=
      blaschkeDenom_ne_zero hR₁pos (by linarith [hinDisk s hs]) hz
    have hden_ne' : (R₁ : ℂ) ^ 2 - z * conj (nodes s) ≠ 0 := by
      simpa only [mul_comm] using hden_ne
    have hR₁c : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁pos.ne'
    rw [← mul_pow]
    congr 1
    field_simp [hden_ne, hden_ne', hR₁c]
  let MH0 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
  let MH1 := (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
    Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀
  have hΦ_frontier (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₁)) :
      ‖Φ z‖ ≤ M₁ + MH1 := by
    rw [frontier_ball (0 : ℂ) hR₁pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB1 : ‖blaschkeProd I nodes R₁ z‖ = 1 :=
      norm_blaschkeProd_eq_one I nodes hR₁pos (fun s hs ↦ by linarith [hinDisk s hs]) hz
    have hEq := hBΦ z hz.le
    have hnorm : ‖G z - H z‖ = ‖Φ z‖ := by
      rw [hEq, norm_mul, norm_pow, hB1, one_pow, one_mul]
    rw [← hnorm]
    exact (norm_sub_le _ _).trans
      (add_le_add (hOuter z hz)
        (norm_hermiteInterpolant_le I nodes hN hr hR₁pos hRr₁ hJ₀ hinDisk hsep hL hS₁ hS₂ G
            hJets hz))
  have hΦ_ball (z : ℂ) (hz : ‖z‖ ≤ R₁) : ‖Φ z‖ ≤ M₁ + MH1 := by
    have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₁) := by
      rw [closure_ball (0 : ℂ) hR₁pos.ne', Metric.mem_closedBall, dist_zero_right]
      exact hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hΦ_diff
        hΦ_frontier hcl
  have hG_sphere0 (z : ℂ) (hz : z ∈ frontier (Metric.ball (0 : ℂ) R₀)) :
      ‖G z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * J₀ := by
    rw [frontier_ball (0 : ℂ) hR₀pos.ne', Metric.mem_sphere, dist_zero_right] at hz
    have hB0 : ‖blaschkeProd I nodes R₁ z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) :=
      norm_blaschkeProd_le_exp_neg_gain I nodes hI hr (by linarith) hR₁ hinDisk hz
    have hB0pow : ‖blaschkeProd I nodes R₁ z‖ ^ t₀ ≤
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
      calc
        ‖blaschkeProd I nodes R₁ z‖ ^ t₀
            ≤ Real.exp (-diskGain I nodes rstar R₀ R₁) ^ t₀ :=
              pow_le_pow_left₀ (norm_nonneg _) hB0 t₀
        _ = Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) := by
              rw [← Real.exp_nat_mul, mul_comm]
    have hH0 : ‖H z‖ ≤ MH0 :=
      norm_hermiteInterpolant_le I nodes hN hr hR₀pos hRr₀ hJ₀ hinDisk hsep hL hS₁ hS₂ G hJets hz
    have hΦ0 : ‖Φ z‖ ≤ M₁ + MH1 := hΦ_ball z (hz.le.trans hR₁.le)
    have hG_split : ‖G z‖ ≤ ‖G z - H z‖ + ‖H z‖ := by
      simpa using norm_add_le (G z - H z) (H z)
    have hdiff_le : ‖G z - H z‖ ≤ Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * (M₁ + MH1) := by
      rw [hBΦ z (hz.le.trans hR₁.le), norm_mul, norm_pow]
      exact mul_le_mul hB0pow hΦ0 (norm_nonneg _) (Real.exp_pos _).le
    have hM0_half :
        MH0 ≤ (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH0, diskG0]
      have hmax : diskCardX I nodes rstar Lstar R₀ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_left _ _
      have hexp :
          Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
            Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₀ + S₁ / 2 + S₂ / 4)) * J₀
            ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                Real.exp ((t₀ : ℝ) *
                  (max (diskCardX I nodes rstar Lstar R₀)
                      (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                    S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    have hM1_half :
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * MH1 ≤
          (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ / 2) * J₀ := by
      dsimp [MH1, diskG0]
      have hcombine :
          Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) =
            Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hmax : diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁ ≤
          max (diskCardX I nodes rstar Lstar R₀)
            (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) :=
        le_max_right _ _
      have hexp :
          Real.exp ((t₀ : ℝ) *
              ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) ≤
            Real.exp ((t₀ : ℝ) *
              (max (diskCardX I nodes rstar Lstar R₀)
                  (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                S₁ / 2 + S₂ / 4)) := by
        apply Real.exp_le_exp.mpr
        gcongr
      calc
        Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
            ((I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4)) * J₀)
            = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
                (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) *
                  Real.exp ((t₀ : ℝ) * (diskCardX I nodes rstar Lstar R₁ + S₁ / 2 + S₂ / 4))) *
                      J₀ := by
              ring
        _ = (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                ((diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by rw [hcombine]
        _ ≤ (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) * J₀ := by gcongr
        _ = (2 * (I.card : ℝ) * (t₀ : ℝ) ^ 2 *
              Real.exp ((t₀ : ℝ) *
                (max (diskCardX I nodes rstar Lstar R₀)
                    (diskCardX I nodes rstar Lstar R₁ - diskGain I nodes rstar R₀ R₁) +
                  S₁ / 2 + S₂ / 4)) / 2) * J₀ := by ring
    linarith [mul_add (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀)) M₁ MH1]
  have hG_ball0 : DiffContOnCl ℂ G (Metric.ball 0 R₀) := by
    refine ⟨hG.differentiableOn.mono (Metric.ball_subset_ball hR₁.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR₀pos.ne']
    exact hG.continuousOn.mono
      ((Metric.closedBall_subset_ball hR₁).trans subset_closure)
  intro z hz
  have hcl : z ∈ closure (Metric.ball (0 : ℂ) R₀) := by
    rw [closure_ball (0 : ℂ) hR₀pos.ne', Metric.mem_closedBall, dist_zero_right]
    exact hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hG_ball0 hG_sphere0 hcl
end DivisionAndMaxModulus
end GammaMeasure
end
-- GammaDiskNodes
section
namespace GammaMeasure
open Complex Finset
def ordinate (hex : Bool) (n : ℤ) : ℤ := if hex then 3*n+1 else 6*n
def diskEnergy (hex : Bool) (s n : ℤ) : ℤ :=
  9*s^2 + (if hex then 3 else 1)*ordinate hex n^2
def nodeScale (hex : Bool) : ℝ := if hex then Real.sqrt 3 else 1
def columnNode (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) : ℂ :=
  ⟨ω*(3*i.1)/6, ω*(nodeScale hex)*(ordinate hex i.2)/6⟩
def diskColumns (hex : Bool) (M W : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(W:ℤ)) W) ×ˢ (Icc (-(↑(M/2):ℤ)) (M/2:ℕ))).filter
    (fun i => (i.1 + (if hex then i.2 else 0)) % 2 = 1 ∧ diskEnergy hex i.1 i.2 ≤ 9*(W:ℤ)^2)
theorem column_node_norm_sq (hex : Bool) (ω : ℝ) (i : ℤ × ℤ) :
    ‖columnNode hex ω i‖^2 = ω^2*(diskEnergy hex i.1 i.2:ℝ)/36 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases hex <;> simp [columnNode, diskEnergy, nodeScale, ordinate] <;>
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
theorem column_node_in_disk (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : ‖columnNode hex ω i‖ ≤ ω*W/2 := by
  have bound : (diskEnergy hex i.1 i.2:ℝ) ≤ 9*(W:ℝ)^2 := by
    exact_mod_cast (mem_filter.mp hi).2.2
  have sq := column_node_norm_sq hex ω i
  nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg ω),
    show 0 ≤ ω*(W:ℝ)/2 by positivity]
theorem square_column_translate (m n : ℤ) :
    columnNode false CM.varpi (2*m+1,n) =
      CM.lemniscatic.ω₁/2 + (m*CM.lemniscatic.ω₁+n*CM.lemniscatic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.lemniscatic,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im] <;> ring
theorem hex_column_translate (m n : ℤ) :
    columnNode true CM.omegaRho (2*m-n+1,n) =
      CM.hexNode + (m*CM.equianharmonic.ω₁+n*CM.equianharmonic.ω₂) := by
  apply Complex.ext <;>
    simp [columnNode,ordinate,nodeScale,CM.hexNode,CM.equianharmonic,CM.rho,CM.r3,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
theorem column_translate_exists (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    ∃ m : ℤ, i.1 = 2*m-(if hex then i.2 else 0)+1 := by
  have parity := (mem_filter.mp hi).2.1
  refine ⟨(i.1+(if hex then i.2 else 0))/2,?_⟩
  omega
theorem lattice_step (hex : Bool) (j n : ℤ) (hne : j ≠ 0 ∨ n ≠ 0) :
    1 ≤ j^2 + n^2 - (if hex then j*n else 0) := by
  have pos : 0 < j^2+n^2 := by
    rcases hne with hj|hn
    · nlinarith [sq_pos_of_ne_zero hj,sq_nonneg n]
    · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg j]
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero]; omega
  · change 0 < j^2+n^2-j*n
    nlinarith [sq_nonneg (j-n)]
theorem column_separation (hex : Bool) {M W : ℕ} {i j : ℤ × ℤ} {ω : ℝ}
    (hi : i ∈ diskColumns hex M W) (hj : j ∈ diskColumns hex M W) (hne : i ≠ j) :
    ω ≤ ‖columnNode hex ω i-columnNode hex ω j‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  obtain ⟨n,hn⟩ := column_translate_exists hex hj
  have different : m-n ≠ 0 ∨ i.2-j.2 ≠ 0 := by
    by_contra! eqn
    apply hne
    apply Prod.ext
    · rw [hm,hn,sub_eq_zero.mp eqn.1,sub_eq_zero.mp eqn.2]
    · exact sub_eq_zero.mp eqn.2
  have bound := lattice_step hex (m-n) (i.2-j.2) different
  let normForm := (m-n)^2+(i.2-j.2)^2-(if hex then (m-n)*(i.2-j.2) else 0)
  have eqsq : ‖columnNode hex ω i-columnNode hex ω j‖^2 = ω^2*(normForm:ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    cases hex <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,normForm,columnNode,
      ordinate,nodeScale,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_one,
      Int.cast_zero,Int.cast_ofNat]
    · ring
    · ring_nf
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      ring
  have h : (1:ℝ) ≤ normForm := by exact_mod_cast bound
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ω),norm_nonneg (columnNode hex ω
      i-columnNode hex ω j)]
theorem disk_has_row (hex : Bool) {M W : ℕ} (odd : M % 2 = 1) (size : 3 ≤ M)
    (width : M ≤ W) (n : ℤ) (lo : -(↑(M / 2) : ℤ) ≤ n) (hi : n ≤ (M / 2 : ℕ)) :
    ∃ s : ℤ, (s,n) ∈ diskColumns hex M W := by
  let k : ℤ := (M/2 : ℕ)
  have splitM : (M:ℤ) = 2*k+1 := by unfold k; omega
  have wk : 2*k+1 ≤ (W:ℤ) := by omega
  have wk2 : (2*k+1)^2 ≤ (W:ℤ)^2 := by
    apply (sq_le_sq₀ (by omega) (by omega)).mpr wk
  have bounds : -k ≤ n ∧ n ≤ k := ⟨lo,hi⟩
  have s : n^2 ≤ k^2 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ k-n) (by omega : 0 ≤ k+n)]
  cases hex
  · refine ⟨1,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_false,
      Bool.false_eq_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by norm_num,?_⟩
    nlinarith
  · let u : ℤ := (1-n)%2
    have hu : u = 0 ∨ u = 1 := by dsimp [u]; omega
    refine ⟨u,?_⟩
    simp only [diskColumns,mem_filter,mem_product,mem_Icc,diskEnergy,ordinate,ite_true]
    refine ⟨⟨⟨by omega,by omega⟩,lo,hi⟩,by dsimp [u]; omega,?_⟩
    rcases hu with h|h <;> rw [h] <;> nlinarith
theorem matrix_rows (M : ℕ) : Function.Injective (fun r : Fin M => (r.val:ℤ)-(M/2:ℕ)) := by
  intro r s h
  apply Fin.ext
  change (r.val:ℤ) - (M/2:ℕ) = (s.val:ℤ) - (M/2:ℕ) at h
  omega
private theorem column_reflection (hex : Bool) {i : ℤ × ℤ} {M W : ℕ}
    (hi : i ∈ diskColumns hex M W) : (-i.1,i.2) ∈ diskColumns hex M W := by
  simp only [diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
  obtain ⟨⟨⟨lo,up⟩,rows⟩,par,energy⟩ := hi
  refine ⟨⟨⟨by omega,by omega⟩,rows⟩,by omega,?_⟩
  simpa only [diskEnergy,neg_sq] using energy
theorem column_horizontal_sum (hex : Bool) (M W : ℕ) :
    ∑ i ∈ diskColumns hex M W, i.1 = 0 := by
  let I := diskColumns hex M W
  let f (i : ℤ × ℤ) : ℤ × ℤ := (-i.1,i.2)
  have refl (i : ℤ × ℤ) : f (f i) = i := by simp [f]
  have eqn : ∑ i ∈ I, i.1 = ∑ i ∈ I, -i.1 := by
    apply Finset.sum_nbij' f f
    · exact fun _ => column_reflection hex
    · exact fun _ => column_reflection hex
    · exact fun i _ => refl i
    · exact fun i _ => refl i
    · intro i _; simp [f]
  rw [Finset.sum_neg_distrib] at eqn
  change ∑ i ∈ I, i.1 = 0
  omega
theorem column_first_moment (hex : Bool) {ω : ℝ} (hω : 0 ≤ ω) (M W : ℕ) :
    let I := diskColumns hex M W
    diskMu1 I (columnNode hex ω) = ω*nodeScale hex*
      |((∑ i ∈ I, ordinate hex i.2 : ℤ):ℝ)|/(6*I.card) := by
  intro I
  have horiz : ∑ i ∈ I, (i.1:ℝ) = 0 := by exact_mod_cast column_horizontal_sum hex M W
  let v := ∑ i ∈ I, ordinate hex i.2
  have z : ∑ i ∈ I, columnNode hex ω i = (ω*nodeScale hex*v/6:ℝ)*Complex.I := by
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [columnNode,Complex.mul_re,Complex.ofReal_re,Complex.I_re,
        Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero]
      rw [← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,horiz]
      ring
    · rw [Complex.im_sum]
      simp only [columnNode,Complex.mul_im,Complex.ofReal_re,Complex.I_im,
        Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero]
      simp [v,Finset.sum_div,Finset.mul_sum]
  have hscale : 0 ≤ nodeScale hex := by cases hex <;> simp [nodeScale]
  unfold diskMu1
  rw [z,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_nonneg (mul_nonneg hω hscale),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  ring
theorem column_second_moment (hex : Bool) (ω : ℝ) (I : Finset (ℤ × ℤ)) :
    diskMu2 I (columnNode hex ω) =
      ω^2 * ((∑ i ∈ I, diskEnergy hex i.1 i.2 : ℤ):ℝ)/(36*I.card) := by
  unfold diskMu2
  simp_rw [column_node_norm_sq]
  push_cast
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring
end GammaMeasure
end
-- GammaUniformDisk
section
namespace GammaMeasure
open Finset Real
private theorem row_interval (k : ℕ) :
    (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := by rw [Int.card_Icc]; omega
theorem strip_disk_upper (hex : Bool) (k W : ℕ) :
    (diskColumns hex (2 * k + 1) W).card ≤ (2 * k + 1) * (W + 1) := by
  let J := (Finset.Icc (0 : ℤ) W) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let f (i : ℤ × ℤ) := ((i.1 + W) / 2, i.2)
  have block (i : ℤ × ℤ) (hi : i ∈ diskColumns hex (2 * k + 1) W) :
      -(W : ℤ) ≤ i.1 ∧ i.1 ≤ W ∧ - (k : ℤ) ≤ i.2 ∧ i.2 ≤ k ∧
        (i.1 + (if hex then i.2 else 0)) % 2 = 1 := by
    rcases mem_filter.mp hi with ⟨h, he, _⟩
    rcases mem_product.mp h with ⟨hx, hy⟩
    rw [mem_Icc] at hx hy
    simpa [show (2 * k + 1) / 2 = k by omega] using
      And.intro hx.1 (And.intro hx.2 (And.intro hy.1 (And.intro hy.2 he)))
  have maps : Set.MapsTo f (diskColumns hex (2 * k + 1) W) J := by
    intro i hi
    obtain ⟨a,b,c,d,_⟩ := block i hi
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
      mem_Icc.mpr ⟨c,d⟩⟩
  have inj : Set.InjOn f (diskColumns hex (2 * k + 1) W) := by
    rintro ⟨s,n⟩ hi ⟨s',n'⟩ hj eq
    obtain rfl : n = n' := congrArg Prod.snd eq
    have e : (s + W) / 2 = (s' + W) / 2 := congrArg Prod.fst eq
    have h := (block _ hi).2.2.2.2
    have h' := (block _ hj).2.2.2.2
    change (s + (if hex then n else 0)) % 2 = 1 at h
    change (s' + (if hex then n else 0)) % 2 = 1 at h'
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  have width : (Finset.Icc (0 : ℤ) W).card = W + 1 := by rw [Int.card_Icc]; omega
  simpa only [J, card_product, width, row_interval, Nat.mul_comm (W + 1)] using count
theorem strip_disk_lower (hex : Bool) (k j W : ℕ)
    (fits : (2 * j + 1) ^ 2 + (2 * k + 1) ^ 2 ≤ W ^ 2) :
    (2*k+1) * (2*j+1) ≤ (diskColumns hex (2*k+1) W).card := by
  let J := (Finset.Icc (-(j : ℤ)) j) ×ˢ (Finset.Icc (-(k : ℤ)) k)
  let shift (n : ℤ) := (1 - (if hex then n else 0)) % 2
  let f (i : ℤ × ℤ) := (2*i.1 + shift i.2, i.2)
  have fits' : (2*(j:ℤ)+1)^2 + (2*(k:ℤ)+1)^2 ≤ (W:ℤ)^2 := by exact_mod_cast fits
  have maps : Set.MapsTo f J (diskColumns hex (2*k+1) W) := by
    rintro ⟨s,n⟩ hi
    obtain ⟨hs,hn⟩ := mem_product.mp hi
    rw [mem_Icc] at hs hn
    have horizontal : |2*s + shift n| ≤ 2*(j:ℤ)+1 := by
      rw [abs_le]; dsimp [shift]; omega
    have hw : 2*(j:ℤ)+1 ≤ W := by nlinarith [sq_nonneg (2*(k:ℤ)+1)]
    have hsq := sq_le_sq.mpr (horizontal.trans_eq (abs_of_nonneg (by positivity)).symm)
    apply mem_filter.mpr
    constructor
    · apply mem_product.mpr
      exact ⟨mem_Icc.mpr (abs_le.mp (horizontal.trans hw)),
        by simpa [show (2*k+1)/2=k by omega] using mem_Icc.mpr hn⟩
    · constructor
      · dsimp [f,shift]; omega
      · have hrow : |n| ≤ k := abs_le.mpr hn
        have hsquare : n^2 ≤ (k:ℤ)^2 := sq_le_sq.mpr (by simpa using hrow)
        rcases hex with _ | _
        · change 9*(2*s + shift n)^2 + 1*(6*n)^2 ≤ 9*(W:ℤ)^2
          nlinarith
        · change 9*(2*s + shift n)^2 + 3*(3*n+1)^2 ≤ 9*(W:ℤ)^2
          nlinarith [hn.2]
  have inj : Set.InjOn f J := by
    rintro ⟨s,n⟩ _ ⟨s',n'⟩ _ h
    obtain rfl : n = n' := congrArg Prod.snd h
    have a : 2*s + shift n = 2*s' + shift n := congrArg Prod.fst h
    congr 1; omega
  have count := Finset.card_le_card_of_injOn f maps inj
  simpa only [J, card_product, row_interval, Nat.mul_comm (2 * j + 1)] using count
theorem support_moments {ι : Type*} (I : Finset ι) (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (inside : ∀ i ∈ I, ‖z i‖ ≤ r) :
    diskMu1 I z ≤ r ∧ diskMu2 I z ≤ r^2 := by
  by_cases h : I.Nonempty
  · have N : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos.mpr h)
    constructor
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ i ∈ I, ‖z i‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ I, r := sum_le_sum inside
        _ = _ := by simp [mul_comm]
    · apply (div_le_iff₀ N).2
      calc
        _ ≤ ∑ _ ∈ I, r^2 := sum_le_sum fun i hi =>
          pow_le_pow_left₀ (norm_nonneg _) (inside i hi) 2
        _ = _ := by simp [mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, diskMu1, diskMu2, hr]
private theorem reflected_sum_nonpos {α : Type*} (I : Finset α)
    (f : α → ℤ) (r : α → α) (inj : Function.Injective r)
    (flip : ∀ a, f (r a) = -f a) (stay : ∀ a ∈ I, 0 < f a → r a ∈ I) :
    ∑ a ∈ I, f a ≤ 0 := by
  classical
  let P := I.filter (fun a => 0 < f a)
  let N := I.filter (fun a => ¬ 0 < f a)
  have image : P.image r ⊆ N := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨mem,pos⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨stay b mem pos, by rw [flip]; omega⟩
  have cmp : ∑ i ∈ P, f i ≤ ∑ i ∈ N, -f i := by
    calc
      _ = ∑ i ∈ P.image r, -f i := by rw [sum_image inj.injOn]; simp [flip]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg image (fun a ha _ => by have := (mem_filter.mp ha).2; omega)
  rw [sum_neg_distrib] at cmp
  have split := I.sum_filter_add_sum_filter_not (fun a => 0 < f a) f
  change (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = _ at split
  omega
private theorem reflect_index (c : ℤ) : Function.Injective
    (fun i : ℤ × ℤ => (i.1,c-i.2)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ eqn
  have hx : x=x' := congrArg Prod.fst eqn
  have hy : c-y=c-y' := congrArg Prod.snd eqn
  exact Prod.ext hx (by omega)
theorem disk_ordinate_bounds (hex : Bool) (M W : ℕ) :
    let I := diskColumns hex M W
    if hex then -(2 * I.card : ℤ) ≤ ∑ i ∈ I, ordinate hex i.2 ∧
      ∑ i ∈ I, ordinate hex i.2 ≤ (I.card : ℤ)
    else ∑ i ∈ I, ordinate hex i.2 = 0 := by
  let I := diskColumns hex M W
  have top : (∑ i ∈ I, i.2) ≤ 0 := by
    apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
    intro i hi pos
    obtain ⟨⟨hx,hl,hu⟩,par,en⟩ :
        _ ∧ _ ∧ _ := by simpa only [I,diskColumns,mem_filter,mem_product,mem_Icc] using hi
    simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub]
    refine ⟨⟨hx,by omega,by omega⟩,?_,?_⟩
    · cases hex <;> simp_all; omega
    · cases hex <;> simp only [diskEnergy, ordinate, Bool.false_eq_true, ↓reduceIte] at en ⊢ <;>
        nlinarith
  cases hex
  · change (∑ i ∈ I, ordinate false i.2) = 0
    have bot : (∑ i ∈ I, -i.2) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index 0) (fun _ => by simp)
      intro i hi _
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc,zero_sub] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      exact ⟨⟨hx,by omega,by omega⟩,par, by simpa [diskEnergy,ordinate] using en⟩
    rw [sum_neg_distrib] at bot
    have eqn : (∑ i ∈ I, i.2) = 0 := by omega
    simp [ordinate, ← mul_sum, eqn]
  · change -(2 * I.card : ℤ) ≤ _ ∧ _ ≤ (I.card : ℤ)
    have bot : (∑ i ∈ I, (-i.2 - 1)) ≤ 0 := by
      apply reflected_sum_nonpos _ _ _ (reflect_index (-2)) (fun _ => by dsimp; omega)
      intro i hi pos
      simp only [I,diskColumns,mem_filter,mem_product,mem_Icc] at hi ⊢
      obtain ⟨⟨hx,lo,hi⟩,par,en⟩ := hi
      refine ⟨⟨hx,by omega,by omega⟩,by simp_all; omega,?_⟩
      simp only [diskEnergy,ordinate,↓reduceIte] at en ⊢
      nlinarith
    simp only [sum_sub_distrib,sum_neg_distrib,sum_const,nsmul_eq_mul,mul_one] at bot
    simp only [ordinate, ↓reduceIte, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    dsimp only [I] at bot top ⊢
    omega
theorem disk_centroid_uniform (hex : Bool) {ω : ℝ} (hp : 0 ≤ ω) (M W : ℕ) :
    diskMu1 (diskColumns hex M W) (columnNode hex ω) ≤
      if hex then ω * sqrt 3 / 3 else 0 := by
  rw [column_first_moment hex hp]
  have h := disk_ordinate_bounds hex M W
  cases hex
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp [h]
  · simp only [↓reduceIte] at h ⊢
    let I := diskColumns true M W
    have ha : |(∑ i ∈ I, ordinate true i.2 : ℤ)| ≤ 2*(I.card : ℤ) := by
      rw [abs_le]
      exact ⟨h.1,by linarith [h.2]⟩
    have hr : |((∑ i ∈ I, ordinate true i.2 : ℤ):ℝ)| ≤ 2*(I.card:ℝ) := by exact_mod_cast ha
    by_cases empty : I.card = 0
    · change _ / (6 * (I.card:ℝ)) ≤ _
      simp only [empty, Nat.cast_zero, mul_zero, div_zero]
      positivity
    · have : (0:ℝ) < I.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero empty)
      change ω * sqrt 3 * _ / (6 * (I.card:ℝ)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hp (sqrt_nonneg 3))]
end GammaMeasure
end
-- GammaPlaceHeight
section
namespace GammaMeasure
open Finset NumberField Height
section AffineHeight
def affineLift {R : Type*} [One R] {α : Type*} (c : α → R) : Option α → R :=
  Option.elim' 1 c
lemma affineLift_ne_zero {K : Type*} [Field K] {ι : Type*} (c : ι → K) :
    affineLift c ≠ 0 := by
  intro h
  have h0 : affineLift c none = 0 := congrFun h none
  simp [affineLift] at h0
section BasicBounds
variable {K : Type*} [Field K] {ι : Type*} [Finite ι]
lemma one_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) :
    1 ≤ ⨆ i, v (affineLift c i) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun i ↦ v (affineLift c i)) none le_rfl
lemma apply_le_iSup_affineLift (v : AbsoluteValue K ℝ) (c : ι → K) (i : ι) :
    v (c i) ≤ ⨆ k, v (affineLift c k) := by
  simpa [affineLift] using Finite.le_ciSup_of_le (f := fun k ↦ v (affineLift c k)) (some i) le_rfl
lemma iSup_affineLift_nonneg (v : AbsoluteValue K ℝ) (c : ι → K) :
    0 ≤ ⨆ i, v (affineLift c i) :=
  zero_le_one.trans (one_le_iSup_affineLift v c)
end BasicBounds
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
noncomputable def mulAffHeight (c : ι → K) : ℝ :=
  Height.mulHeight (affineLift c)
noncomputable def relAffLogHeight (c : ι → K) : ℝ :=
  Height.logHeight (affineLift c)
noncomputable def absAffLogHeight (c : ι → K) : ℝ :=
  relAffLogHeight c / (Module.finrank ℚ K : ℝ)
lemma relAffLogHeight_eq_log_mulAffHeight (c : ι → K) :
    relAffLogHeight c = Real.log (mulAffHeight c) :=
  rfl
lemma relAffLogHeight_eq_finrank_mul_abs (c : ι → K) :
    relAffLogHeight c = (Module.finrank ℚ K : ℝ) * absAffLogHeight c := by
  have hd : (Module.finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  dsimp [absAffLogHeight]
  field_simp [hd]
lemma mulAffHeight_eq (c : ι → K) :
    mulAffHeight c =
      (∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift c i) :=
  NumberField.mulHeight_eq (affineLift_ne_zero c)
lemma one_le_mulAffHeight [Finite ι] (c : ι → K) : 1 ≤ mulAffHeight c := by
  rw [mulAffHeight_eq]
  have hinf : (1 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (affineLift c i)) ^ v.mult :=
    Finset.prod_induction _ (fun x : ℝ ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun v _ ↦ one_le_pow₀ (one_le_iSup_affineLift v.val c))
  exact one_le_mul_of_one_le_of_one_le hinf
    (one_le_finprod fun v ↦ one_le_iSup_affineLift v.val c)
lemma mulAffHeight_pos [Finite ι] (c : ι → K) : 0 < mulAffHeight c :=
  zero_lt_one.trans_le (one_le_mulAffHeight c)
lemma zero_le_relAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ relAffLogHeight c :=
  Real.log_nonneg (one_le_mulAffHeight c)
lemma zero_le_absAffLogHeight [Finite ι] (c : ι → K) : 0 ≤ absAffLogHeight c :=
  div_nonneg (zero_le_relAffLogHeight c) (Nat.cast_nonneg _)
lemma hasFiniteMulSupport_iSup_affineLift [Finite ι] (c : ι → K) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) := by
  classical
  have hsub :
      Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift c i)) ⊆
        ⋃ i : ι, {v : FinitePlace K | c i ≠ 0 ∧ v (c i) ≠ 1} := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    have hgt : 1 < ⨆ k, v (affineLift c k) :=
      lt_of_le_of_ne (one_le_iSup_affineLift v.val c) (Ne.symm hv)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift c k))
    rw [← hk] at hgt
    cases k with
    | none =>
      simp [affineLift] at hgt
    | some i =>
      simp only [affineLift, Option.elim'_some] at hgt
      refine Set.mem_iUnion.mpr ⟨i, ?_, ne_of_gt hgt⟩
      intro hci
      rw [hci, map_zero] at hgt
      linarith
  refine Set.Finite.subset (Set.finite_iUnion fun i ↦ ?_) hsub
  by_cases hci : c i = 0
  · simp [hci]
  · refine (FinitePlace.hasFiniteMulSupport hci).subset fun v hv ↦ ?_
    exact hv.2
end AffineHeight
section ArchimedeanHadamard
open InnerProductSpace in
theorem hadamard_det_norm_le {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) (C : Fin L → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hM : ∀ i j, ‖M i j‖ ≤ C j) :
    ‖M.det‖ ≤ (Real.sqrt L) ^ L * ∏ j, C j := by
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  let f : Fin L → EuclideanSpace ℂ (Fin L) := fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hmat : b.toBasis.toMatrix f = M := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have hdet : b.toBasis.det f = M.det := by
    rw [b.toBasis.det_apply, hmat]
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) = Fintype.card (Fin L) := by
    simp
  have hproj (j : Fin L) :
      ‖inner ℂ ((gramSchmidtOrthonormalBasis hd f) j) (f j)‖ ≤ Real.sqrt L * C j := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) ((gramSchmidtOrthonormalBasis hd f) j) (f j)
    have hunit : ‖(gramSchmidtOrthonormalBasis hd f) j‖ = 1 :=
      (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
    rw [hunit, one_mul] at hcs
    refine hcs.trans ?_
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2 ≤ (L : ℝ) * (C j) ^ 2 := by
      calc
        ∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin L, (C j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hij : ‖M i j‖ ≤ C j := hM i j
              simpa [f] using pow_le_pow_left₀ (norm_nonneg _) hij 2
        _ = (L : ℝ) * (C j) ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin L, ‖(f j).ofLp i‖ ^ 2)
          ≤ Real.sqrt ((L : ℝ) * (C j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * Real.sqrt ((C j) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg L) _
      _ = Real.sqrt L * C j := by rw [Real.sqrt_sq (hC j)]
  have hpd := projected_determinant b f hd (fun j ↦ Real.sqrt L * C j) hproj
  rw [hdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpd
  exact hpd
theorem infinitePlace_det_le {K : Type*} [Field K] [NumberField K] {L : ℕ}
    (v : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ (Real.sqrt L) ^ L * ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det]
  refine hadamard_det_norm_le (v.embedding.mapMatrix A)
    (fun j ↦ ⨆ i, v (affineLift (fun r ↦ A r j) i))
    (fun j ↦ iSup_affineLift_nonneg v.val _) (fun i j ↦ ?_)
  change ‖v.embedding (A i j)‖ ≤ _
  rw [InfinitePlace.norm_embedding_eq]
  exact apply_le_iSup_affineLift v.val (fun r ↦ A r j) i
end ArchimedeanHadamard
section FinitePlaces
variable {K : Type*} [Field K] [NumberField K]
lemma finitePlace_finset_sum_le {α : Type*} (v : FinitePlace K) (s : Finset α)
    (g : α → K) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ a ∈ s, v (g a) ≤ B) :
    v (∑ a ∈ s, g a) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)))
theorem finitePlace_det_le {L : ℕ} (v : FinitePlace K) (A : Matrix (Fin L) (Fin L) K) :
    v A.det ≤ ∏ j, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  rw [Matrix.det_apply]
  have hprod_nonneg : 0 ≤ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
    Finset.prod_nonneg fun j _ ↦ iSup_affineLift_nonneg v.val _
  refine finitePlace_finset_sum_le v Finset.univ _ _ hprod_nonneg fun σ _ ↦ ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ j : Fin L, A (σ j) j) = v (∏ j : Fin L, A (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, map_prod]
  exact Finset.prod_le_prod (fun j _ ↦ apply_nonneg v.val _)
    (fun j _ ↦ apply_le_iSup_affineLift v.val (fun r ↦ A r j) (σ j))
theorem finprod_finitePlace_det_le {L : ℕ} (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    (∏ᶠ v : FinitePlace K, v A.det) ≤
      ∏ j, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) := by
  have hsupp : ∀ j : Fin L,
      Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ ⨆ i, v (affineLift (fun r ↦
        A r j) i)) :=
    fun j ↦ hasFiniteMulSupport_iSup_affineLift (fun r ↦ A r j)
  have hprod_supp :
      Function.HasFiniteMulSupport
        (fun v : FinitePlace K ↦ ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) :=
    Function.HasFiniteMulSupport.prod hsupp Finset.univ
  calc
    (∏ᶠ v : FinitePlace K, v A.det)
        ≤ ∏ᶠ v : FinitePlace K, ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_le_finprod (FinitePlace.hasFiniteMulSupport hA)
            (fun v ↦ apply_nonneg v.val _) hprod_supp (fun v ↦ finitePlace_det_le v A)
    _ = ∏ j : Fin L, ∏ᶠ v : FinitePlace K, ⨆ i, v (affineLift (fun r ↦ A r j) i) :=
          finprod_prod_comm Finset.univ _ (fun j _ ↦ hsupp j)
end FinitePlaces
section ProductFormulaLower
variable {K : Type*} [Field K] [NumberField K]
private lemma sqrt_pow_mul_eq_exp (L m : ℕ) :
    ((Real.sqrt L) ^ L) ^ m = Real.exp ((m : ℝ) / 2 * (L : ℝ) * Real.log L) := by
  by_cases hL : L = 0
  · simp [hL]
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le, Real.rpow_def_of_pos hLpos]
    congr 1
    ring
open scoped Classical in
theorem other_places_det_le {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) :
    (∏ v ∈ univ.erase w, v A.det ^ v.mult) * (∏ᶠ v : FinitePlace K, v A.det) ≤
      Real.exp (((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
        ∑ j, relAffLogHeight (fun i ↦ A i j)) := by
  classical
  have hsum_mult : ∑ v ∈ univ.erase w, v.mult = Module.finrank ℚ K - w.mult := by
    have h := Finset.sum_erase_add (univ : Finset (InfinitePlace K)) (fun v ↦ v.mult) (mem_univ w)
    rw [InfinitePlace.sum_mult_eq] at h
    omega
  have harch :
      ∏ v ∈ univ.erase w, v A.det ^ v.mult ≤
        ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
          ∏ j : Fin L, ∏ v : InfinitePlace K, (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
    calc
      ∏ v ∈ univ.erase w, v A.det ^ v.mult
          ≤ ∏ v ∈ univ.erase w,
              ((Real.sqrt L) ^ L * ∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult :=
            Finset.prod_le_prod (fun v _ ↦ pow_nonneg (apply_nonneg v.val _) _)
              (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg v.val _) (infinitePlace_det_le v A) _)
      _ = (∏ v ∈ univ.erase w, ((Real.sqrt L) ^ L) ^ v.mult) *
            ∏ v ∈ univ.erase w, (∏ j : Fin L, ⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            simp_rw [mul_pow, Finset.prod_mul_distrib]
      _ = ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v ∈ univ.erase w,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            rw [Finset.prod_pow_eq_pow_sum, hsum_mult]
            congr 1
            simp_rw [← Finset.prod_pow]
            exact Finset.prod_comm
      _ ≤ ((Real.sqrt L) ^ L) ^ (Module.finrank ℚ K - w.mult) *
            ∏ j : Fin L, ∏ v : InfinitePlace K,
              (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Finset.prod_le_prod (fun j _ ↦ Finset.prod_nonneg fun v _ ↦
              pow_nonneg (iSup_affineLift_nonneg v.val _) _) fun j _ ↦ ?_
            have hsplit := Finset.prod_erase_mul (univ : Finset (InfinitePlace K))
              (fun v ↦ (⨆ i, v (affineLift (fun r ↦ A r j) i)) ^ v.mult) (mem_univ w)
            rw [← hsplit]
            exact le_mul_of_one_le_right
              (Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _)
              (one_le_pow₀ (one_le_iSup_affineLift w.val _))
  have hfin := finprod_finitePlace_det_le A hA
  have hfin_nonneg : 0 ≤ ∏ᶠ v : FinitePlace K, v A.det :=
    finprod_nonneg fun v ↦ apply_nonneg v.val _
  have hcomb := mul_le_mul harch hfin hfin_nonneg (by
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val _) _))
  refine hcomb.trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← mulAffHeight_eq]
  rw [sqrt_pow_mul_eq_exp, Real.exp_add, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [relAffLogHeight_eq_log_mulAffHeight, Real.exp_log (mulAffHeight_pos _)]
theorem det_distinguished_place_lower_rel {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) :
    -(∑ j, relAffLogHeight (fun i ↦ A i j)) -
        ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  let H := ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L +
    ∑ j, relAffLogHeight (fun i ↦ A i j)
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hH : 0 ≤ H := by
    dsimp [H]
    refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ zero_le_relAffLogHeight _)
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hLlog
  have hlow := distinguished_place_lower w A.det hA H hH (other_places_det_le w A hA)
  dsimp [H] at hlow
  linarith
theorem det_distinguished_place_lower {L : ℕ} (w : InfinitePlace K)
    (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0) (d : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) :
    -d * (∑ j, absAffLogHeight (fun i ↦ A i j)) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  have hrel := det_distinguished_place_lower_rel w A hA
  have hsum_eq :
      ∑ j : Fin L, relAffLogHeight (fun i ↦ A i j) =
        (Module.finrank ℚ K : ℝ) * ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) := by
    simp_rw [relAffLogHeight_eq_finrank_mul_abs, ← Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) :=
    Finset.sum_nonneg fun j _ ↦ zero_le_absAffLogHeight _
  have hLlog : 0 ≤ (L : ℝ) * Real.log L := by
    by_cases hL : L = 0
    · simp [hL]
    · exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
  have hdeg : ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) ≤ d :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hd
  have hterm1 :
      (Module.finrank ℚ K : ℝ) * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) ≤
        d * (∑ j : Fin L, absAffLogHeight (fun i ↦ A i j)) :=
    mul_le_mul_of_nonneg_right hd hsum_nonneg
  have hterm2 :
      ((Module.finrank ℚ K - w.mult : ℕ) : ℝ) / 2 * L * Real.log L ≤
        d / 2 * L * Real.log L := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdeg (by norm_num)) hLlog
  rw [hsum_eq] at hrel
  linarith
theorem lemma4_det_lower {L : ℕ} (w : InfinitePlace K) (A : Matrix (Fin L) (Fin L) K)
    (hA : A.det ≠ 0) (d Φ₀ Φ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d)
    (I₀ : Finset (Fin L))
    (h₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    -d * ((I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ) - d / 2 * L * Real.log L ≤
      Real.log (w A.det) := by
  classical
  have hd0 : 0 ≤ d := (Nat.cast_nonneg _).trans hd
  have hsplit :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) =
        (∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)) +
          (∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ I₀)]
  have hs0 : ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ (I₀.card : ℝ) * Φ₀ := by
    calc
      ∑ j ∈ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ I₀, Φ₀ := Finset.sum_le_sum h₀
      _ = (I₀.card : ℝ) * Φ₀ := by simp
  have hcard : ((univ \ I₀).card : ℝ) = (L : ℝ) - I₀.card := by
    have hle : I₀.card ≤ L := by
      simpa using Finset.card_le_univ I₀
    rw [Finset.card_sdiff_of_subset (subset_univ I₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hle]
  have hs1 : ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j) ≤ ((L : ℝ) - I₀.card) * Φ := by
    calc
      ∑ j ∈ univ \ I₀, absAffLogHeight (fun i ↦ A i j)
          ≤ ∑ _j ∈ univ \ I₀, Φ :=
            Finset.sum_le_sum fun j hj ↦ h₁ j (Finset.mem_sdiff.mp hj).2
      _ = ((univ \ I₀).card : ℝ) * Φ := by simp
      _ = ((L : ℝ) - I₀.card) * Φ := by rw [hcard]
  have hsum :
      ∑ j : Fin L, absAffLogHeight (fun i ↦ A i j) ≤
        (I₀.card : ℝ) * Φ₀ + ((L : ℝ) - I₀.card) * Φ := by
    rw [hsplit]
    exact add_le_add hs0 hs1
  have hbase := det_distinguished_place_lower w A hA d hd
  nlinarith [mul_le_mul_of_nonneg_left hsum hd0]
end ProductFormulaLower
end GammaMeasure
end
-- GammaExtrapolation
section
namespace GammaMeasure
open Finset NumberField InnerProductSpace
open scoped ContDiff
theorem projected_jet_error {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (c : Fin L → ℂ) (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    let u := gramSchmidtOrthonormalBasis hd f j
    ‖inner ℂ u (f j)‖ ≤ ‖inner ℂ u jet‖ + ‖err‖ := by
  intro u
  have early : inner ℂ u (∑ i ∈ Iio j, c i • f i) = 0 := by
    rw [inner_sum]
    apply sum_eq_zero
    intro i hi
    rw [inner_smul_right, gramSchmidtOrthonormalBasis_inv_triangular hd f (mem_Iio.mp hi),
      mul_zero]
  have rel : diagonal * inner ℂ u (f j) = inner ℂ u jet - inner ℂ u err := by
    rw [identity, inner_add_right, inner_add_right, early, zero_add, inner_smul_right]
    abel
  have unit : ‖u‖ = 1 := (gramSchmidtOrthonormalBasis hd f).orthonormal.norm_eq_one j
  have rest := norm_inner_le_norm (𝕜 := ℂ) u err
  rw [unit, one_mul] at rest
  calc
    ‖inner ℂ u (f j)‖ ≤ ‖diagonal‖ * ‖inner ℂ u (f j)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hdiag
    _ = ‖inner ℂ u jet - inner ℂ u err‖ := by rw [← norm_mul, rel]
    _ ≤ ‖inner ℂ u jet‖ + ‖inner ℂ u err‖ := norm_sub_le _ _
    _ ≤ ‖inner ℂ u jet‖ + ‖err‖ := add_le_add le_rfl rest
theorem normalized_jet_at_node {F : ℂ → ℂ} {z : ℂ} {R B : ℝ} (t : ℕ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (onDisk : ∀ w : ℂ, ‖w‖ ≤ R → ‖F w‖ ≤ B) :
    ‖iteratedDeriv t F z / (t.factorial : ℂ)‖ ≤ B := by
  have circle (w : ℂ) (hw : w ∈ Metric.sphere z 1) : ‖F w‖ ≤ B := by
    have dist : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    apply onDisk
    calc
      ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have bound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le t
    (by norm_num : (0 : ℝ) < 1) analytic circle
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using bound
theorem projected_column_from_disk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {L : ℕ} (f : Fin L → E)
    (hd : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L) (c : Fin L → ℂ)
    (diagonal : ℂ) (jet err : E) (hdiag : 1 ≤ ‖diagonal‖)
    (identity : jet = (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err)
    (F : ℂ → ℂ) (z : ℂ) (t : ℕ) (R decay outer δ gain initial last : ℝ)
    (analytic : DiffContOnCl ℂ F (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (interp : ∀ w : ℂ, ‖w‖ ≤ R →
      ‖F w‖ ≤ Real.sqrt L * (decay * outer + δ * gain * initial))
    (residual : ‖err‖ ≤ Real.sqrt L * δ * last)
    (scalarJet : inner ℂ (gramSchmidtOrthonormalBasis hd f j) jet =
      iteratedDeriv t F z / (t.factorial : ℂ)) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis hd f j) (f j)‖ ≤
      Real.sqrt L * (decay * outer + δ * (gain * initial + last)) := by
  have projected := projected_jet_error f hd j c diagonal jet err hdiag identity
  dsimp only at projected
  rw [scalarJet] at projected
  have bound := add_le_add (normalized_jet_at_node t analytic node interp) residual
  apply (projected.trans bound).trans_eq
  ring
theorem extrapolation_at_embedding {K : Type*} [Field K] [NumberField K]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I : Finset (Fin L)) (hr : I.card ≤ cap) (hcap : cap < L) (d Φ₀ Φ ρ B : ℝ)
    (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ) (hB : 0 < B)
    (h₀ : ∀ j ∈ I, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (h₁ : ∀ j, j ∉ I → absAffLogHeight (fun i ↦ A i j) ≤ Φ) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let g := gramSchmidtOrthonormalBasis (show Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) =
      Fintype.card (Fin L) by simp) f
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j, ‖inner ℂ (g j) (f j)‖ ≤ Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) →
      Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤ B := by
  classical
  intro f g q projected
  let w := InfinitePlace.mk φ
  let b := EuclideanSpace.basisFun (Fin L) ℂ
  have mat : b.toBasis.toMatrix f = φ.mapMatrix A := by
    ext i j
    rw [b.toBasis.toMatrix_apply]
    rfl
  have det : ‖b.toBasis.det f‖ = w A.det := by
    rw [b.toBasis.det_apply, mat, ← RingHom.map_det, InfinitePlace.apply]
  have bound := projected_determinant b f (by simp) _ projected
  rw [det] at bound
  have hl : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le cap).trans_lt hcap
  have pos : 0 < w A.det := by
    rw [← InfinitePlace.norm_embedding_eq]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr hA)
  have budget (j : Fin L) : 0 < Real.sqrt L * (if j ∈ I then Real.exp ρ else B) := by
    apply mul_pos (Real.sqrt_pos.mpr hl)
    split <;> positivity
  have upper := Real.log_le_log pos bound
  rw [Real.log_prod (fun j _ ↦ (budget j).ne')] at upper
  have logs (j : Fin L) :
      Real.log (Real.sqrt L * (if j ∈ I then Real.exp ρ else B)) =
      Real.log L / 2 + (if j ∈ I then ρ else Real.log B) := by
    by_cases hj : j ∈ I
    · rw [if_pos hj, if_pos hj,
        Real.log_mul (Real.sqrt_pos.mpr hl).ne' (Real.exp_ne_zero _),
        Real.log_exp, Real.log_sqrt hl.le]
    · rw [if_neg hj, if_neg hj, Real.log_mul (Real.sqrt_pos.mpr hl).ne' hB.ne',
        Real.log_sqrt hl.le]
  simp_rw [logs] at upper
  rw [Finset.sum_add_distrib, Finset.sum_ite] at upper
  have filt : univ.filter (fun j : Fin L ↦ j ∈ I) = I := by ext; simp
  have comp : univ.filter (fun j : Fin L ↦ j ∉ I) = Iᶜ := by ext; simp
  have hcard : I.card ≤ L := hr.trans hcap.le
  simp only [filt, comp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    card_compl, Nat.cast_sub hcard] at upper
  have hrc : (I.card : ℝ) ≤ cap := by exact_mod_cast hr
  have hcl : (cap : ℝ) < L := by exact_mod_cast hcap
  have qq : (I.card : ℝ) ≤ q * ((L : ℝ) - I.card) := by
    dsimp [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hcl)]
    nlinarith [mul_le_mul_of_nonneg_right hrc hl.le]
  apply determinant_comparison L I.card d Φ₀ Φ ρ (Real.log L) (Real.log (w A.det)) B q
    (hrc.trans_lt hcl) ((Nat.cast_nonneg _).trans hd) hΦ₀ hρ
    (Real.log_nonneg (by exact_mod_cast (Nat.zero_le cap).trans_lt hcap)) hB qq
    (lemma4_det_lower w A hA d Φ₀ Φ hd I h₀ h₁)
  linarith
theorem normalized_jet_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E →L[ℂ] ℂ) (F : ℂ → E) (smooth : ContDiff ℂ ∞ F) (t : ℕ) (z : ℂ) :
    iteratedDeriv t (u ∘ F) z / (t.factorial : ℂ) =
      u ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F z) := by
  have commute (n : ℕ) : iteratedDeriv n (u ∘ F) = u ∘ iteratedDeriv n F := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
      funext x
      have hd := smooth.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
      exact (u.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv
  rw [commute, Function.comp_apply, map_smul]
  simp [div_eq_inv_mul]
theorem projected_column_of_disk_jets {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {L : ℕ}
    (f : Fin L → E) (dim : Module.finrank ℂ E = Fintype.card (Fin L)) (j : Fin L)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → E) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁)
    (initial : ∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' Set.Iio j),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀)
    (a : ι) (ha : a ∈ I) (t : ℕ) (c : Fin L → ℂ) (diagonal : ℂ) (hdiag : 1 ≤ ‖diagonal‖)
    (err : E) (residual : ‖err‖ ≤ Real.sqrt L * δ * E₁)
    (jet : (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
      (∑ i ∈ Iio j, c i • f i) + diagonal • f j + err) :
    ‖inner ℂ (gramSchmidtOrthonormalBasis dim f j) (f j)‖ ≤ Real.sqrt L *
      (Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁)) := by
  let u := innerSL ℂ (gramSchmidtOrthonormalBasis dim f j)
  have unit : ‖u‖ = 1 := (innerSL_apply_norm ℂ _).trans
    ((gramSchmidtOrthonormalBasis dim f).orthonormal.norm_eq_one j)
  have contract (x : E) : ‖u x‖ ≤ ‖x‖ := by simpa only [unit, one_mul] using u.le_opNorm x
  have kill : Submodule.span ℂ (f '' Set.Iio j) ≤ LinearMap.ker u.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, hi, rfl⟩
    exact gramSchmidtOrthonormalBasis_inv_triangular dim f hi
  have jets (s : ι) (hs : s ∈ I) (l : ℕ) (hl : l < t₀) :
      ‖iteratedDeriv l (u ∘ F) (nodes s) / (l.factorial : ℂ)‖ ≤ Real.sqrt L * δ * E₀ := by
    obtain ⟨v, hv, he⟩ := initial s hs l hl
    have zero : u v = 0 := kill hv
    rw [normalized_jet_map u F smooth]
    exact (by simpa only [map_sub, zero, sub_zero] using
      (contract ((l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v)).trans he)
  have hol : Differentiable ℂ (u ∘ F) := u.differentiable.comp (smooth.differentiable (by simp))
  have onDisk := disk_interpolation_bound I nodes rstar R₀ R₁ Lstar S₁ S₂
    (Real.sqrt L * M₁) (Real.sqrt L * δ * E₀) t₀ hN hr hR₀ hR₁ (by positivity)
    inside sep lower sum₁ sum₂ (u ∘ F) hol.diffContOnCl
    (fun z hz ↦ (contract (F z)).trans (outer z hz)) jets
  apply projected_column_from_disk f dim j c diagonal _ err hdiag jet (u ∘ F) (nodes a) t
    R₀ _ M₁ δ _ E₀ E₁ hol.diffContOnCl (by linarith [inside a ha]) _ residual
    (normalized_jet_map u F smooth t (nodes a)).symm
  intro z hz
  exact (onDisk z hz).trans_eq (by ring)
theorem determinant_of_disk_jets_at_embedding {K ι : Type*} [Field K] [NumberField K]
    [DecidableEq ι]
    {L cap : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin L) K) (hA : A.det ≠ 0)
    (I₀ : Finset (Fin L)) (hcap : cap < L) (hrank : I₀.card ≤ cap)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ j ∈ I₀, absAffLogHeight (fun i ↦ A i j) ≤ Φ₀)
    (height₁ : ∀ j, j ∉ I₀ → absAffLogHeight (fun i ↦ A i j) ≤ Φ)
    (ordered : ∀ j ∉ I₀, ∀ i ∈ I₀, i < j)
    (I : Finset ι) (nodes : ι → ℂ) (rstar R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ) (t₀ : ℕ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ rstar) (hR₀ : rstar + 1 ≤ R₀) (hR₁ : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ rstar)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s - nodes a‖)
    (lower : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s - nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s - nodes a‖⁻¹ ≤ S₁ / 2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s - nodes a‖⁻¹) ^ 2 ≤ S₂ / 4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ‖F z‖ ≤ Real.sqrt L * M₁) :
    let f (j : Fin L) : EuclideanSpace ℂ (Fin L) :=
      WithLp.toLp 2 (fun i ↦ φ (A i j))
    let q := (cap : ℝ) / ((L : ℝ) - cap)
    (∀ j ∈ I₀, ‖f j‖ ≤ Real.sqrt L * Real.exp ρ) →
    (∀ s ∈ I, ∀ l < t₀, ∃ v ∈ Submodule.span ℂ (f '' (I₀ : Set (Fin L))),
      ‖(l.factorial : ℂ)⁻¹ • iteratedDeriv l F (nodes s) - v‖ ≤ Real.sqrt L * δ * E₀) →
    (∀ j ∉ I₀, ∃ a ∈ I, ∃ (t : ℕ) (c : Fin L → ℂ) (u : ℂ) (e : EuclideanSpace ℂ (Fin L)),
      1 ≤ ‖u‖ ∧ ‖e‖ ≤ Real.sqrt L * δ * E₁ ∧
        (t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes a) =
          (∑ i ∈ Iio j, c i • f i) + u • f j + e) →
    Real.exp (-(d * (Φ + q * Φ₀) + q * ρ + (1 + q) * (d + 1) / 2 * Real.log L)) ≤
      Real.exp (-diskGain I nodes rstar R₀ R₁ * t₀) * M₁ +
        δ * (diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ * E₀ + E₁) := by
  classical
  intro f q early initial late
  have gpos : 0 ≤ diskG0 I nodes rstar R₀ R₁ Lstar S₁ S₂ t₀ := by unfold diskG0; positivity
  apply extrapolation_at_embedding φ A hA I₀ hrank hcap d Φ₀ Φ ρ _ hd hΦ₀ hρ
    (by positivity) height₀ height₁
  intro j
  by_cases hj : j ∈ I₀
  · rw [if_pos hj]
    apply le_trans (norm_inner_le_norm _ _) _
    rw [OrthonormalBasis.norm_eq_one, one_mul]
    exact early j hj
  · rw [if_neg hj]
    obtain ⟨a, ha, t, c, u, e, hu, he, eqn⟩ := late j hj
    apply projected_column_of_disk_jets f (by simp) j I nodes rstar R₀ R₁ Lstar S₁ S₂
      M₁ δ E₀ E₁ t₀ hN hr hR₀ hR₁ hδ hE₀ inside sep lower sum₁ sum₂ F smooth outer _
      a ha t c u hu e he eqn
    intro s hs l hl
    obtain ⟨v, hv, ev⟩ := initial s hs l hl
    exact ⟨v, Submodule.span_mono (Set.image_mono (fun i hi ↦ ordered j hj i hi)) hv, ev⟩
theorem ordered_jet_pivots {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) :
    ∃ P : Finset (Fin N), ∀ b : ℕ,
      let S := {i : Fin N | i ∈ P ∧ i.val < b}
      LinearIndepOn K f S ∧ Submodule.span K (f '' S) =
        Submodule.span K (f '' {i : Fin N | i.val < b}) := by
  classical
  let U (b : ℕ) := {i : Fin N | i.val < b}
  let P := Finset.univ.filter (fun i : Fin N ↦ f i ∉ Submodule.span K (f '' U i.val))
  let S (b : ℕ) := {i : Fin N | i ∈ P ∧ i.val < b}
  refine ⟨P, ?_⟩
  change ∀ b, LinearIndepOn K f (S b) ∧ Submodule.span K (f '' S b) = Submodule.span K (f '' U b)
  intro b
  induction b with
  | zero => simp [S, U]
  | succ b ih =>
    by_cases hb : b < N
    · let i : Fin N := ⟨b, hb⟩
      have eqi (x : Fin N) : x = i ↔ x.val = b := Fin.ext_iff
      have nextU : U (b + 1) = insert i (U b) := by
        ext x
        change x.val < b + 1 ↔ x = i ∨ x.val < b
        rw [eqi]; omega
      by_cases h : i ∈ P
      · have nextS : S (b + 1) = insert i (S b) := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x = i ∨ (x ∈ P ∧ x.val < b)
          by_cases hx : x = i
          · subst x
            exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨h, Nat.lt_succ_self b⟩⟩
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            simp only [hx, false_or, ltiff]
        have outside : f i ∉ Submodule.span K (f '' S b) := by
          rw [ih.2]
          exact (Finset.mem_filter.mp h).2
        rw [nextU, nextS]
        exact ⟨ih.1.insert outside, by simp only [Set.image_insert_eq, Submodule.span_insert, ih.2]⟩
      · have nextS : S (b + 1) = S b := by
          ext x
          change x ∈ P ∧ x.val < b + 1 ↔ x ∈ P ∧ x.val < b
          by_cases hx : x = i
          · subst x; simp [h]
          · have ne := (eqi x).not.mp hx
            have ltiff : x.val < b + 1 ↔ x.val < b := by omega
            rw [ltiff]
        have inside : f i ∈ Submodule.span K (f '' U b) := by
          by_contra out
          exact h (mem_filter.mpr ⟨mem_univ _,out⟩)
        rw [nextS, nextU, Set.image_insert_eq, Submodule.span_insert_eq_span inside]
        exact ih
    · have lo (x : Fin N) : x.val < b := lt_of_lt_of_le x.isLt (Nat.le_of_not_gt hb)
      simpa [S, U, lo, fun x ↦ (lo x).trans (Nat.lt_succ_self b)] using ih
theorem ordered_jet_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : ℕ} (f : Fin N → V) (full : Submodule.span K (Set.range f) = ⊤) :
    ∃ (e : Fin (Module.finrank K V) ↪o Fin N) (b : Module.Basis (Fin (Module.finrank K V)) K V),
      (∀ j, b j = f (e j)) ∧ ∀ c : ℕ,
        Submodule.span K (f '' {i : Fin N | i ∈ Set.range e ∧ i.val < c}) =
        Submodule.span K (f '' {i : Fin N | i.val < c}) := by
  classical
  obtain ⟨P, prefixes⟩ := ordered_jet_pivots (K := K) f
  have all := prefixes N
  have endSet : {i : Fin N | i ∈ P ∧ i.val < N} = (P : Set (Fin N)) := by
    ext i; simp
  have allSet : {i : Fin N | i.val < N} = Set.univ := Set.eq_univ_of_forall Fin.isLt
  dsimp only at all
  rw [endSet, allSet, Set.image_univ, full] at all
  let b : Module.Basis P K V := Module.Basis.mk all.1 (by
    rw [← Set.image_eq_range f (P : Set (Fin N)), all.2])
  have card := (Module.finrank_eq_card_finset_basis b).symm
  refine ⟨P.orderEmbOfFin card, b.reindex (P.orderIsoOfFin card).symm.toEquiv, ?_, ?_⟩
  · intro j
    simp [b, Finset.coe_orderIsoOfFin_apply]
  · intro c
    rw [P.range_orderEmbOfFin card]
    exact (prefixes c).2
end GammaMeasure
end
-- GammaOuterGrowth
section
namespace GammaMeasure
open Complex LSG.Weierstrass
theorem outer_monomial_bound (L : PeriodPair) (θ z : ℂ) {a b i j : ℕ}
    (hi : i ≤ a) (hj : j ≤ b) {R W : ℝ} (hz : ‖z‖ ≤ R)
    (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W) (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) :
    ‖entireMonomial L θ a b i j z‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  have hR := (norm_nonneg z).trans hz
  have hs := outer z (by linarith)
  have d (k : ℕ) := normalized_jet_at_node k (F := sigma L) (z := z)
    (differentiable_sigma L).differentiableOn.diffContOnCl (by linarith : ‖z‖+1 ≤ R+1) outer
  have h1 : ‖deriv (sigma L) z‖ ≤ W := by simpa using d 1
  have h2 : ‖deriv (deriv (sigma L)) z‖ ≤ 2*W := by
    have two := d 2
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)] at two
    simpa [iteratedDeriv_succ, mul_comm] using two
  have x : ‖deriv (sigma L) z^2 - sigma L z*deriv (deriv (sigma L)) z‖ ≤ 3*W^2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_mul]
    nlinarith [mul_le_mul hs h2 (norm_nonneg _) hW, pow_le_pow_left₀ (norm_nonneg _) h1 2]
  have y : ‖(deriv (sigma L) z-θ*z*sigma L z)/I‖ ≤ (1+2*R)*W := by
    rw [norm_div,norm_I,div_one]
    apply (norm_sub_le _ _).trans
    simp only [norm_mul]
    have hp := mul_le_mul (mul_le_mul hθ hz (norm_nonneg _) (by norm_num)) hs
      (norm_nonneg _) (by positivity)
    linarith
  have deg : 2*a+b-2*i-j + 2*i+j=2*a+b := by omega
  unfold entireMonomial
  simp only [norm_mul,norm_pow] at *
  calc
    _ ≤ W^(2*a+b-2*i-j)*(3*W^2)^i*((1+2*R)*W)^j :=
      mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (pow_le_pow_left₀
          (norm_nonneg _) x _)
        (by positivity) (by positivity)) (pow_le_pow_left₀ (norm_nonneg _) y _) (by positivity)
            (by positivity)
    _ = W^(2*a+b)*3^i*(1+2*R)^j := by
      rw [mul_pow,mul_pow,← pow_mul]
      conv_rhs => rw [← deg,pow_add,pow_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) (by
        positivity))
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*R) hj) (by positivity) (by positivity)
theorem euclidean_norm_of_component_bounds {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℂ ι) {B : ℝ} (hB : 0 ≤ B) (components : ∀ i, ‖f i‖ ≤ B) :
    ‖f‖ ≤ Real.sqrt (Fintype.card ι) * B := by
  have squares := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg (f i)) (components i) 2)
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℂ) f] at squares
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at squares
  have bound : 0 ≤ Real.sqrt (Fintype.card ι) * B := by positivity
  have sq : (Real.sqrt (Fintype.card ι) * B)^2 = Fintype.card ι * B^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith
end GammaMeasure
end
-- GammaLocalContact
section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section
theorem derivative_contact {K : Type*} [Field K] (F : K⟦X⟧) (n : ℕ)
    (h : X ^ (n + 1) ∣ F) : X ^ n ∣ PowerSeries.derivative _ F := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_derivative, X_pow_dvd_iff.mp h (j + 1) (by omega), zero_mul]
theorem contact_budget_of_intersections {K : Type*} [Field K] (M a b : ℕ)
    (c : Fin M → K) (hc : Function.Injective c)
    (P : Polynomial K) (hP : P ≠ 0) (hb : P.natDegree ≤ b)
    (l e : Fin M → ℕ) (meets : ∀ i, 0 < l i → P.eval (c i) = 0)
    (localBound : ∀ i, l i - 1 ≤ e i) (total : ∑ i, e i ≤ 4 * a * b + 2 * b) :
    ∑ i, l i ≤ 4*a*b + 2*b + min M b := by
  classical
  let Z := univ.filter (fun i : Fin M ↦ 0 < l i)
  have image : Z.image c ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cardRoots := (card_le_card image).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hc] at cardRoots
  have hz : Z.card ≤ min M b := le_min (by simpa using card_le_univ Z)
    (cardRoots.trans (P.card_roots'.trans hb))
  have h : ∑ i, l i ≤ ∑ i : Fin M, (e i + if i ∈ Z then 1 else 0) := by
    apply sum_le_sum; intro i _
    by_cases h : i ∈ Z
    · simp [h]; have := localBound i; omega
    · have hi : l i = 0 := by simpa [Z] using h
      simp [hi]
  simp only [sum_add_distrib] at h
  have cnt : (∑ i : Fin M, if i ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
  rw [cnt] at h
  exact h.trans (Nat.add_le_add total hz)
theorem det_row_orders {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (π : R) (e : Fin m → ℕ) (h : ∀ i j, π ^ e i ∣ A i j) : π ^ (∑ i, e i) ∣ A.det := by
  classical
  choose B eq using h
  have ha : A = Matrix.of (fun i j ↦ π ^ e i * B i j) := Matrix.ext fun i j ↦ eq i j
  rw [ha]
  change π ^ (∑ i, e i) ∣ (Matrix.of (fun i j ↦ π ^ e i * (Matrix.of B) i j)).det
  rw [Matrix.det_mul_column, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _
theorem evaluated_columns_contact {K : Type*} [Field K] {m : ℕ}
    (P : Fin m → Polynomial K⟦X⟧) (z : Fin m → K⟦X⟧) (e : Fin m → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (deg : ∀ j, (P j).degree < m) (hit : ∀ i j, X ^ e i ∣ (P j).eval (z i)) :
    X ^ (∑ i, e i) ∣ (Matrix.of fun (i j : Fin m) ↦ (P j).coeff i).det := by
  classical
  let A := Matrix.of fun (i j : Fin m) ↦ (P j).coeff i
  have unit : IsUnit (Matrix.vandermonde z).det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have hm : constantCoeff.mapMatrix (Matrix.vandermonde z) =
        Matrix.vandermonde (fun i ↦ constantCoeff (z i)) := by ext; simp [Matrix.vandermonde]
    rw [hm]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  apply unit.dvd_mul_left.mp
  rw [← Matrix.det_mul]
  apply det_row_orders
  intro i j
  change X ^ e i ∣ ∑ k : Fin m, (z i)^k.val * (P j).coeff k.val
  by_cases hp : P j = 0
  · simp [hp]
  have hdeg : (P j).natDegree < m := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (deg j)
  have hv := hit i j
  rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range] at hv
  simpa only [mul_comm] using hv
theorem sylvester_coeff_columns {R : Type*} [CommRing R] (f g : Polynomial R)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    f.sylvester g m n = Matrix.of (fun (i j : Fin (m+n)) ↦
      (j.addCases (fun k ↦ g * Polynomial.X ^ k.val)
        (fun k ↦ f * Polynomial.X ^ k.val) : Polynomial R).coeff i) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        Polynomial.coeff_mul_X_pow',
      Set.mem_Icc]
    split_ifs <;> first | rfl | omega | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        omega)).symm
theorem resultant_parallel_contact {K : Type*} [Field K] (f g : Polynomial K⟦X⟧)
    (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin (m + n) → K⟦X⟧) (e : Fin (m + n) → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  rw [Polynomial.resultant, sylvester_coeff_columns f g m n hf hg]
  apply evaluated_columns_contact _ z e hz
  · intro j
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      by_cases h : g = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
    | right j =>
      simp only [Fin.addCases_right]
      by_cases h : f = 0
      · simp [h]
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero h (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul_X_pow _ h, Nat.cast_lt]
      omega
  · intro i j
    induction j using Fin.addCases with
    | left j => simpa only [Fin.addCases_left, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₂ i) _
    | right j =>
        simpa only [Fin.addCases_right, Polynomial.eval_mul] using Dvd.dvd.mul_right (h₁ i) _
theorem pad_contact_nodes {K : Type*} [Field K] [Infinite K] {M N : ℕ} (h : M ≤ N)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (P : K⟦X⟧ → ℕ → Prop) (hit : ∀ i, P (z i) (e i)) (zero : ∀ w, P w 0) :
    ∃ (w : Fin N → K⟦X⟧) (n : Fin N → ℕ), Function.Injective (fun i ↦ constantCoeff (w i)) ∧
      (∑ i, n i) = ∑ i, e i ∧ ∀ i, P (w i) (n i) := by
  classical
  induction N, h using Nat.le_induction with
  | base => exact ⟨z, e, hz, rfl, hit⟩
  | succ k _ ih =>
    obtain ⟨w, v, hw, hsum, hp⟩ := ih
    obtain ⟨c, hc⟩ := (Set.finite_range (fun i ↦ constantCoeff (w i))).exists_notMem
    refine ⟨Fin.snoc w (C c), Fin.snoc v 0, ?_, ?_, ?_⟩
    · have eq : (fun i ↦ constantCoeff (Fin.snoc (α := fun _ ↦ K⟦X⟧) w (C c) i)) =
          Fin.snoc (fun i ↦ constantCoeff (w i)) c := by
        funext i; induction i using Fin.lastCases <;> simp
      rw [eq]; exact Fin.snoc_injective_iff.mpr ⟨hw, hc⟩
    · simpa [Fin.sum_univ_castSucc] using hsum
    · intro i; induction i using Fin.lastCases with
      | last => simpa using zero (C c)
      | cast i => simpa using hp i
theorem resultant_germ_orders {K : Type*} [Field K] [Infinite K] (f g : Polynomial K⟦X⟧)
    (m n M : ℕ) (hm : M ≤ m + n) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ f.eval (z i)) (h₂ : ∀ i, X ^ e i ∣ g.eval (z i)) :
    X ^ (∑ i, e i) ∣ f.resultant g m n := by
  obtain ⟨w, n', hconst, hsum, hval⟩ := pad_contact_nodes hm z e hz
    (fun w r ↦ X ^ r ∣ f.eval w ∧ X ^ r ∣ g.eval w)
    (fun i ↦ ⟨h₁ i, h₂ i⟩) (by simp)
  rw [← hsum]
  exact resultant_parallel_contact f g m n hf hg w n' hconst (fun i ↦ (hval i).1) (fun i ↦
    (hval i).2)
end
end GammaMeasure
end
-- GammaInvariantFactor
section
namespace GammaMeasure
open Polynomial
open scoped Differential
section
variable {K : Type*} [CommRing K] [Differential K]
noncomputable abbrev leafDeriv (v : K) := Differential.implicitDeriv (C v)
theorem leafDeriv_coeff (v : K) (p : Polynomial K) (i : ℕ) :
    (leafDeriv v p).coeff i = (p.coeff i)′ + v * (p.coeff (i + 1) * (i + 1 : ℕ)) := by
  simp [leafDeriv, Differential.implicitDeriv, Polynomial.coeff_derivative]
theorem leafDeriv_map {B : Type*} [CommRing B] [Differential B] [Algebra K B]
    [DifferentialAlgebra K B] (v : K) (p : Polynomial K) :
    (leafDeriv v p).map (algebraMap K B) =
      leafDeriv (algebraMap K B v) (p.map (algebraMap K B)) := by
  ext i
  simp [leafDeriv_coeff, deriv_algebraMap]
end
variable {K : Type*} [Field K] [Differential K]
theorem leafDeriv_natDegree_le (v : K) (p : Polynomial K) :
    (leafDeriv v p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]
theorem leafDeriv_degree_lt (v : K) {p : Polynomial K} (hp : p.Monic) :
    (leafDeriv v p).degree < p.natDegree := by
  apply (Polynomial.degree_lt_iff_coeff_zero ..).mpr
  intro i hi
  rw [leafDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i + 1)]
  rcases eq_or_lt_of_le hi with rfl | h
  · simp [coeff_natDegree, hp.leadingCoeff]
  · simp [coeff_eq_zero_of_natDegree_lt h]
variable [CharZero K]
theorem primitive_of_invariant (v : K) {p : Polynomial K}
    (hp : p.Monic) (hn : 0 < p.natDegree) (hd : p ∣ leafDeriv v p) :
    ∃ c : K, c′ = v := by
  have dz : leafDeriv v p = 0 := by
    by_contra h
    have bound := Polynomial.natDegree_le_of_dvd hd h
    have lt := leafDeriv_degree_lt v hp
    rw [Polynomial.degree_eq_natDegree h, Nat.cast_lt] at lt
    omega
  have coef := congrArg (fun f : Polynomial K ↦ f.coeff (p.natDegree - 1)) dz
  rw [leafDeriv_coeff, Nat.sub_add_cancel hn, coeff_natDegree, hp.leadingCoeff,
    Polynomial.coeff_zero, one_mul] at coef
  refine ⟨-p.coeff (p.natDegree - 1) / (p.natDegree : K), ?_⟩
  rw [Derivation.leibniz_div_const _ _ _ (Derivation.map_natCast _ _), map_neg, smul_eq_mul]
  have nz : (p.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  linear_combination -coef
theorem coprime_leafDeriv (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) : IsCoprime f (leafDeriv v f) := by
  classical
  apply isRelPrime_iff_isCoprime.mp
  intro d hd hD
  by_contra hunit
  obtain ⟨p, hp, hirr, hpd⟩ := exists_monic_irreducible_factor d hunit
  have hits := hpd.trans hD
  obtain ⟨g, rfl⟩ := hpd.trans hd
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hits
  have hprod := (dvd_add_right (dvd_mul_right p _)).mp hits
  have hnot : ¬ p ∣ g := fun h ↦ hirr.not_isUnit (sf p (mul_dvd_mul_left p h))
  have inv : p ∣ leafDeriv v p := (hirr.prime.dvd_mul.mp hprod).resolve_left hnot
  exact noPrimitive (primitive_of_invariant v hp hirr.natDegree_pos inv)
theorem leaf_resultant_ne (v : K) (noPrimitive : ¬ ∃ c : K, c′ = v)
    (f : Polynomial K) (sf : Squarefree f) (hf : f ≠ 0) :
    f.resultant (leafDeriv v f) f.natDegree f.natDegree ≠ 0 := by
  have bound := leafDeriv_natDegree_le v f
  let g := leafDeriv v f
  have h := resultant_add_right_deg f g f.natDegree g.natDegree
    (f.natDegree - g.natDegree) le_rfl
  rw [Nat.add_sub_of_le bound, coeff_natDegree] at h
  rw [show f.resultant (leafDeriv v f) f.natDegree f.natDegree = _ from h]
  exact mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
    (resultant_ne_zero _ _ (coprime_leafDeriv v noPrimitive f sf))
end GammaMeasure
end
-- GammaFractionLeaf
section
namespace GammaMeasure
open scoped Differential Topology
open Filter Set Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Differential R] [Differential K] [DifferentialAlgebra R K]
theorem elliptic_fraction_no_primitive [hc7 : AnalyticData] (L : PeriodPair) (α : ℂ) (u : R)
    (ev : ℂ → R →+* ℂ)
    (regular : ∀ a z, z ∉ L.lattice → HasDerivAt (fun w ↦ ev w a) (ev z a′) z)
    (period : ∀ a ω, ω ∈ L.lattice → ∀ z ∉ L.lattice, ev (z + ω) a = ev z a)
    (detect : ∀ b : R, b ≠ 0 → ∃ z ∉ L.lattice, ev z b ≠ 0)
    (velocity : ∀ z ∉ L.lattice, ev z u = -L.weierstrassP z - α) :
    ¬ ∃ c : K, c′ = algebraMap R K u := by
  rintro ⟨c, hc⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R c
  have bn : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have bk := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr bn
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← algebraMap.coe_deriv,
    ← algebraMap.coe_deriv] at hc
  have ident : b * a′ - a * b′ = u * b^2 := by
    apply IsFractionRing.injective R K
    simp only [map_sub, map_mul, map_pow]
    field_simp [bk] at hc
    linear_combination hc
  obtain ⟨z₀, hz₀, hden⟩ := detect b bn
  have analytics (a : R) : AnalyticOnNhd ℂ (fun z ↦ ev z a) (L.lattice : Set ℂ)ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ (LSG.Weierstrass.isOpen_compl_coe_lattice L)
    exact fun z hz ↦ (regular a z hz).differentiableAt.differentiableWithinAt
  have nb := (regular b z₀ hz₀).continuousAt.eventually_ne hden
  have dom : ∀ᶠ z in 𝓝 z₀, z ∉ L.lattice :=
    (LSG.Weierstrass.isOpen_compl_coe_lattice L).mem_nhds hz₀
  have both := dom.and nb
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp both
  apply no_periodic_quotient_primitive L α _ _ (analytics a) (analytics b)
    (period a) (period b) z₀ r hr (fun z hz ↦ ball hz)
  intro z hz
  obtain ⟨off, nz⟩ := ball hz
  apply ((regular a z off).div (regular b z off) nz).congr_deriv
  rw [← velocity z off]
  apply (div_eq_iff (pow_ne_zero 2 nz)).mpr
  have eq := congrArg (ev z) ident
  simpa [mul_comm, map_sub, map_mul, map_pow] using eq
end GammaMeasure
end
-- GammaExtendDeriv
section
namespace GammaMeasure
open scoped Differential
variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Differential R]
noncomputable abbrev fractionDifferential : Differential K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K
  let D := ((Algebra.linearMap R K).compDer Differential.deriv).liftKaehlerDifferential
  exact ⟨((D.liftBaseChange K).comp E.symm.toLinearMap).compDer (KaehlerDifferential.D ℤ K)⟩
theorem fractionDifferential_compatible :
    letI := fractionDifferential R K
    DifferentialAlgebra R K := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors R)
  let := fractionDifferential R K
  constructor
  intro r
  change LinearMap.liftBaseChange K _
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R K).symm
      (KaehlerDifferential.D ℤ K (algebraMap R K r))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl
end GammaMeasure
end
-- GammaPeriodicField
section
noncomputable section
namespace GammaMeasure
open scoped Topology Differential
open Set Filter LSG.Weierstrass
namespace Periodic
variable (L : PeriodPair)
def Ring : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ ∧
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) ∧
    (∀ z ∈ L.lattice, f z = f (L.ω₁ / 2))}
  zero_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩
  one_mem' := ⟨analyticOnNhd_const, by simp, by simp⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1, fun ω h z hz ↦ congrArg₂ (· + ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· + ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩
  neg_mem' := fun hf ↦ ⟨hf.1.neg, fun ω h z hz ↦ congrArg Neg.neg (hf.2.1 ω h z hz),
    fun z hz ↦ congrArg Neg.neg (hf.2.2 z hz)⟩
  mul_mem' := fun hf hg ↦ ⟨hf.1.mul hg.1, fun ω h z hz ↦ congrArg₂ (· * ·)
    (hf.2.1 ω h z hz) (hg.2.1 ω h z hz), fun z hz ↦ congrArg₂ (· * ·)
    (hf.2.2 z hz) (hg.2.2 z hz)⟩
def ev (z : ℂ) : Ring L →+* ℂ := (Pi.evalRingHom _ z).comp (Ring L).subtype
theorem ext_regular {a b : Ring L} (h : ∀ z ∉ L.lattice, ev L z a = ev L z b) : a = b := by
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ L.lattice
  · rw [a.property.2.2 z hz, b.property.2.2 z hz]
    exact h _ L.ω₁_div_two_notMem_lattice
  · exact h z hz
instance : NoZeroDivisors (Ring L) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have zero : ∀ z ∈ (L.lattice : Set ℂ)ᶜ, a.val z * b.val z = 0 :=
      fun z _ ↦ congrArg (ev L z) hab
    rcases a.property.1.eq_zero_or_eq_zero_of_mul_eq_zero b.property.1 zero
      (isConnected_compl_lattice L).isPreconnected with h | h
    · exact Or.inl (ext_regular L h)
    · exact Or.inr (ext_regular L h)
instance : IsDomain (Ring L) := NoZeroDivisors.to_isDomain _
def ofRegular (f : ℂ → ℂ) (ha : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ)
    (hp : ∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, f (z + ω) = f z) : Ring L := by
  classical
  let g := fun z ↦ if z ∈ L.lattice then f (L.ω₁ / 2) else f z
  refine ⟨g, fun z hz ↦ (ha z hz).congr ?_, ?_, ?_⟩
  · filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
    simp [g, show w ∉ L.lattice from hw]
  · intro ω hω z hz
    simpa [g, hz, add_notMem_lattice L hz hω] using hp ω hω z hz
  · intro z hz
    simp [g, hz]
@[simp] theorem ofRegular_apply (f ha hp z) (hz : z ∉ L.lattice) :
    ev L z (ofRegular L f ha hp) = f z := by
  classical
  change (if z ∈ L.lattice then _ else _) = _
  simp [hz]
def diff (a : Ring L) : Ring L := ofRegular L (deriv a.val)
  (fun z hz ↦ (a.property.1 z hz).deriv) (by
    intro ω hω z hz
    have same : (fun w ↦ a.val (w + ω)) =ᶠ[𝓝 z] a.val := by
      filter_upwards [(isOpen_compl_coe_lattice L).mem_nhds hz] with w hw
      exact a.property.2.1 ω hω w hw
    have hd := (a.property.1 _ (add_notMem_lattice L hz hω)).differentiableAt.hasDerivAt
    have hc := hd.comp z ((hasDerivAt_id z).add_const ω)
    simpa using ((hc.congr_of_eventuallyEq same.symm).deriv.symm))
theorem hasDerivAt_ev (a : Ring L) (z : ℂ) (hz : z ∉ L.lattice) :
    HasDerivAt (fun w ↦ ev L w a) (ev L z (diff L a)) z := by
  classical
  change HasDerivAt a.val (if z ∈ L.lattice then _ else deriv a.val z) z
  rw [if_neg hz]
  exact (a.property.1 z hz).differentiableAt.hasDerivAt
instance : Differential (Ring L) where
  deriv := Derivation.mk'
    (AddMonoidHom.toIntLinearMap
      { toFun := diff L
        map_zero' := by
          apply ext_regular L
          intro z hz
          exact (hasDerivAt_ev L 0 z hz).unique (hasDerivAt_const z 0)
        map_add' := by
          intro a b
          apply ext_regular L
          intro z hz
          rw [map_add]
          exact (hasDerivAt_ev L (a + b) z hz).unique ((hasDerivAt_ev L a z hz).add
            (hasDerivAt_ev L b z hz)) })
    (by
      intro a b
      apply ext_regular L
      intro z hz
      change ev L z (diff L (a * b)) = _
      simp only [smul_eq_mul, map_add, map_mul]
      have h := (hasDerivAt_ev L (a * b) z hz).unique
        ((hasDerivAt_ev L a z hz).mul (hasDerivAt_ev L b z hz))
      change ev L z (diff L (a * b)) = ev L z (diff L a) * ev L z b +
        ev L z a * ev L z (diff L b) at h
      change ev L z (diff L (a * b)) = ev L z a * ev L z (diff L b) +
        ev L z b * ev L z (diff L a)
      linear_combination h)
end Periodic
end GammaMeasure
end
end
-- GammaLeafResultant
section
noncomputable section
namespace GammaMeasure.Periodic
open Polynomial LSG.Weierstrass
open scoped Differential
variable (L : PeriodPair)
def constants : ℂ →+* Ring L where
  toFun a := ⟨fun _ ↦ a, analyticOnNhd_const, by simp, by simp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
def wp : Ring L := ofRegular L L.weierstrassP
  L.analyticOnNhd_weierstrassP
  (fun ω hω z _ ↦ L.weierstrassP_add_coe z ⟨ω,hω⟩)
def horizontal : Polynomial ℂ →+* Ring L := eval₂RingHom (constants L) (wp L)
theorem horizontal_injective : Function.Injective (horizontal L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  apply p.eq_zero_of_infinite_isRoot
  apply (infinite_image_weierstrassP L).mono
  rintro _ ⟨z, hz, rfl⟩
  have h := congrArg (ev L z) hp
  change ev L z (p.eval₂ (constants L) (wp L)) = ev L z 0 at h
  rw [hom_eval₂, map_zero] at h
  change p.eval₂ (RingHom.id ℂ) (ev L z (wp L)) = 0 at h
  have hw : ev L z (wp L) = L.weierstrassP z := ofRegular_apply L _ _ _ z hz
  simpa [Polynomial.IsRoot, hw] using h
abbrev CoeffField := FractionRing (Ring L)
instance : CharZero (Ring L) := RingHom.charZero (ev L 0)
local instance : Differential (CoeffField L) := fractionDifferential (Ring L) (CoeffField L)
local instance : DifferentialAlgebra (Ring L) (CoeffField L) :=
  fractionDifferential_compatible (Ring L) (CoeffField L)
def slope (α : ℂ) : Ring L := -wp L - constants L α
theorem slope_no_primitive [hc7 : AnalyticData] (α : ℂ) :
    ¬ ∃ c : CoeffField L, c′ = algebraMap _ _ (slope L α) := by
  apply elliptic_fraction_no_primitive L α (slope L α) (ev L) (hasDerivAt_ev L)
    (fun a ↦ a.property.2.1)
  · intro b hb
    by_contra! h
    exact hb (ext_regular L h)
  · intro z hz
    simp only [slope, map_sub, map_neg]
    change -(ev L z (wp L)) - α = _
    rw [show ev L z (wp L) = L.weierstrassP z from ofRegular_apply L _ _ _ z hz]
theorem squarefree_horizontal_map {K : Type*} [Field K] [CharZero K]
    (ρ : Polynomial ℂ →+* K) (inj : Function.Injective ρ)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    Squarefree (Q.map ρ) := by
  let F := FractionRing (Polynomial ℂ)
  let j : F →+* K := IsFractionRing.lift inj
  have hj : j.comp (algebraMap _ F) = ρ := RingHom.ext (IsFractionRing.lift_algebraMap inj)
  have ir := ((irr.isPrimitive hb).irreducible_iff_irreducible_map_fraction_map (K := F)).mp irr
  have sep := ir.separable.map (f := j)
  rw [Polynomial.map_map, hj] at sep
  exact sep.squarefree
theorem resultant_over_domain {A K : Type*} [CommRing A] [Field K] [CharZero K]
    [Algebra A K] [Differential A] [Differential K] [DifferentialAlgebra A K]
    (hι : Function.Injective (algebraMap A K))
    (x : Polynomial ℂ →+* A) (hx : Function.Injective x)
    (v : A) (hv : ¬ ∃ c : K, c′ = algebraMap A K v)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map x).resultant (leafDeriv v (Q.map x)) Q.natDegree Q.natDegree ≠ 0 := by
  let ρ := (algebraMap A K).comp x
  have inj : Function.Injective ρ := hι.comp hx
  have nd := Polynomial.natDegree_map_eq_of_injective (p := Q) inj
  have nz : Q.map ρ ≠ 0 := by
    intro h
    exact hb (by simpa [h] using nd.symm)
  have h := leaf_resultant_ne _ hv _ (squarefree_horizontal_map ρ inj Q irr hb) nz
  rw [nd] at h
  intro bad
  apply h
  have hm := congrArg (algebraMap A K) bad
  rw [← Polynomial.resultant_map_map, leafDeriv_map, Polynomial.map_map, map_zero] at hm
  exact hm
theorem elliptic_leaf_resultant [hc7 : AnalyticData] (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (horizontal L)).resultant (leafDeriv (slope L α) (Q.map (horizontal L)))
      Q.natDegree Q.natDegree ≠ 0 :=
  resultant_over_domain (K := CoeffField L) (IsFractionRing.injective _ _)
    (horizontal L) (horizontal_injective L) (slope L α) (slope_no_primitive L α) Q irr hb
end GammaMeasure.Periodic
end
end
-- GammaEllipticContact
section
namespace GammaMeasure
noncomputable section
open PowerSeries Finset
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
def poleBound (d : ℕ) (r : W.CoordinateRing) : Prop :=
  (Algebra.norm (Polynomial K) r).degree ≤ d
theorem pole_zero (d : ℕ) : poleBound W d 0 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : Polynomial K) (0 : Polynomial K)
  simpa [poleBound] using h.le.trans (show max (2 • (0 : Polynomial K).degree)
      (2 • (0 : Polynomial K).degree + 3) ≤ (d : WithBot ℕ) by simp)
theorem pole_one : poleBound W 0 1 := by simp [poleBound]
theorem pole_add {p q : W.CoordinateRing} {d : ℕ}
    (hp : poleBound W d p) (hq : poleBound W d q) : poleBound W d (p+q) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  obtain ⟨c,e,rfl⟩ := CoordinateRing.exists_smul_basis_eq q
  have comb : (a • (1 : W.CoordinateRing) + b • CoordinateRing.mk W Polynomial.X) +
      (c • 1 + e • CoordinateRing.mk W Polynomial.X) =
      (a+c) • 1 + (b+e) • CoordinateRing.mk W Polynomial.X := by
    rw [add_smul,add_smul]; abel
  rw [comb]
  simp only [poleBound,CoordinateRing.degree_norm_smul_basis,max_le_iff] at hp hq ⊢
  constructor
  · grw [Polynomial.degree_add_le]
    rcases le_total a.degree c.degree with h | h
    · simpa [max_eq_right h] using hq.1
    · simpa [max_eq_left h] using hp.1
  · grw [Polynomial.degree_add_le]
    rcases le_total b.degree e.degree with h | h
    · simpa [max_eq_right h] using hq.2
    · simpa [max_eq_left h] using hp.2
theorem pole_mul {p q : W.CoordinateRing} {a b : ℕ}
    (hp : poleBound W a p) (hq : poleBound W b q) : poleBound W (a+b) (p*q) := by
  unfold poleBound at *
  rw [map_mul, Polynomial.degree_mul, Nat.cast_add]
  exact add_le_add hp hq
theorem pole_neg {p : W.CoordinateRing} {d : ℕ} (hp : poleBound W d p) :
    poleBound W d (-p) := by
  obtain ⟨a,b,rfl⟩ := CoordinateRing.exists_smul_basis_eq p
  rw [neg_add,← neg_smul,← neg_smul]
  simpa only [poleBound,CoordinateRing.degree_norm_smul_basis,Polynomial.degree_neg] using hp
theorem pole_det {m : ℕ} (A : Matrix (Fin m) (Fin m) W.CoordinateRing) (d : Fin m → ℕ)
    (bound : ∀ i j, poleBound W (d j) (A i j)) : poleBound W (∑ i, d i) A.det := by
  classical
  have terms (σ : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
      poleBound W (∑ j ∈ s, d j) (∏ j ∈ s, A (σ j) j) := by
    induction s using Finset.induction_on with
    | empty => simpa using pole_one W
    | insert j s hj ih => simpa [hj] using pole_mul W (bound (σ j) j) ih
  rw [Matrix.det_apply]
  apply sum_induction _ (fun z ↦ poleBound W (∑ i, d i) z) (fun _ _ ↦ pole_add W) (pole_zero W _)
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using terms σ univ
  · simpa [h] using pole_neg W (terms σ univ)
set_option maxHeartbeats 1000000 in
theorem elliptic_resultant_pole (f g : Polynomial W.CoordinateRing) (m n a b : ℕ)
    (hf : ∀ j, poleBound W a (f.coeff j)) (hg : ∀ j, poleBound W b (g.coeff j)) :
    poleBound W (m*b+n*a) (f.resultant g m n) := by
  let d (j : Fin (m+n)) := Fin.addCases (m := m) (n := n) (motive := fun _ ↦ ℕ) (fun _ ↦
    b) (fun _ ↦ a) j
  have sumd : ∑ i, d i = m*b+n*a := by simp [d, Fin.sum_univ_add]
  rw [← sumd,Polynomial.resultant]
  apply pole_det
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_left]
    split <;> first | apply hg | apply pole_zero
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, d, Fin.addCases_right]
    split <;> first | apply hf | apply pole_zero
theorem elliptic_order_le_norm (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u r : W.CoordinateRing) (hu : φ u = X) (hr : r ≠ 0) (n : ℕ)
    (ord : X ^ n ∣ φ r) : n ≤ (Algebra.norm (Polynomial K) r).natDegree := by
  classical
  let I : Ideal W.CoordinateRing := Ideal.span {r}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hr
  let basis := CoordinateRing.basis W
  let : Module.Finite K (W.CoordinateRing ⧸ I) :=
    Module.Finite.equiv (I.quotientEquivDirectSum K basis hI).symm
  let jets : W.CoordinateRing →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i : Fin n ↦ (coeff i).comp φ.toLinearMap
  have ker : I.restrictScalars K ≤ LinearMap.ker jets := by
    intro v hv
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (show v ∈ I from hv)
    funext i
    change coeff i (φ (r*s)) = 0
    rw [map_mul]
    exact X_pow_dvd_iff.mp (ord.mul_right _) i i.isLt
  let L := (I.restrictScalars K).liftQ jets ker
  have surj : Function.Surjective L := by
    intro a
    refine ⟨Submodule.Quotient.mk (∑ j : Fin n, algebraMap K _ (a j) * u^j.val), ?_⟩
    funext i
    change coeff i (φ _) = a i
    simp only [map_sum,map_mul, AlgHom.commutes,map_pow,hu, PowerSeries.algebraMap_apply,
      coeff_C_mul, coeff_X_pow]
    simp [Fin.val_inj, mul_ite]
  let E := Submodule.Quotient.restrictScalarsEquiv K I
  have h := LinearMap.finrank_le_finrank_of_surjective (f := L.comp E.symm.toLinearMap)
    (surj.comp E.symm.surjective)
  rw [← finrank_quotient_span_eq_natDegree_norm basis hr]
  simpa [Module.finrank_fintype_fun_eq_card, I] using h
theorem elliptic_parallel_budget [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (m n a b M : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (cf : ∀ j, poleBound W a (f.coeff j)) (cg : ∀ j, poleBound W b (g.coeff j))
    (hne : f.resultant g m n ≠ 0) (hm : M ≤ m + n)
    (z : Fin M → K⟦X⟧) (e : Fin M → ℕ)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (h₁ : ∀ i, X ^ e i ∣ (f.map φ.toRingHom).eval (z i))
    (h₂ : ∀ i, X ^ e i ∣ (g.map φ.toRingHom).eval (z i)) :
    ∑ i, e i ≤ m*b+n*a := by
  have ord := resultant_germ_orders _ _ m n M hm (Polynomial.natDegree_map_le.trans hf)
      (Polynomial.natDegree_map_le.trans hg) z e hz h₁ h₂
  rw [Polynomial.resultant_map_map] at ord
  have first := elliptic_order_le_norm W φ u _ hu hne _ ord
  exact first.trans (Polynomial.natDegree_le_of_degree_le (elliptic_resultant_pole W f g m n a b
      cf cg))
theorem elliptic_factor_contact [Infinite K] (φ : W.CoordinateRing →ₐ[K] K⟦X⟧)
    (u : W.CoordinateRing) (hu : φ u = X) (f g : Polynomial W.CoordinateRing)
    (a b M : ℕ) (hf : f.natDegree ≤ b) (hg : g.natDegree ≤ b)
    (cf : ∀ j, poleBound W (2 * a) (f.coeff j))
    (cg : ∀ j, poleBound W (2 * a + 2) (g.coeff j)) (hne : f.resultant g b b ≠ 0)
    (z : Fin M → K⟦X⟧) (l : Fin M → ℕ) (s : Fin M → K⟦X⟧)
    (hz : Function.Injective (fun i ↦ constantCoeff (z i)))
    (special : (f.map φ.toRingHom).map constantCoeff ≠ 0)
    (hit : ∀ i, X ^ l i ∣ (f.map φ.toRingHom).eval (z i))
    (chain : ∀ i, (g.map φ.toRingHom).eval (z i) =
      PowerSeries.derivative _ ((f.map φ.toRingHom).eval (z i)) * s i) :
    ∑ i, l i ≤ 4*a*b+2*b+min M b := by
  classical
  let P := (f.map φ.toRingHom).map constantCoeff
  have hP : P ≠ 0 := special
  let c := fun i ↦ constantCoeff (z i)
  have hb : P.natDegree ≤ b := Polynomial.natDegree_map_le.trans
      (Polynomial.natDegree_map_le.trans hf)
  have meets (i) (pos : 0 < l i) : P.eval (c i) = 0 := by
    rw [show P.eval (c i) = constantCoeff ((f.map φ.toRingHom).eval (z i)) by
      simp [P, c, Polynomial.eval_map, Polynomial.eval₂_at_apply]]
    simpa using X_pow_dvd_iff.mp (hit i) 0 pos
  let Z := univ.filter fun i : Fin M ↦ 0 < l i
  have sub : Z.image c ⊆ P.roots.toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    simpa [Polynomial.mem_roots hP] using meets i (mem_filter.mp hi).2
  have cnt := (card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ hz] at cnt
  have size : Fintype.card ↥Z ≤ b+b := by
    rw [Fintype.card_coe]
    exact (cnt.trans (P.card_roots'.trans hb)).trans (by omega)
  let E := (Fintype.equivFin ↥Z).symm
  let idx := fun i ↦ (E i).val
  let e := fun i ↦ l i - 1
  have bound := elliptic_parallel_budget W φ u hu f g b b (2*a) (2*a+2) _ hf hg cf cg hne size
      (z ∘ idx) (e ∘ idx) (hz.comp (Subtype.val_injective.comp E.injective))
      (fun i ↦ (pow_dvd_pow X (Nat.sub_le _ _)).trans (hit (idx i))) (by
        intro i
        change X ^ (l (idx i) - 1) ∣ _
        simp only [Function.comp_apply, chain]
        apply Dvd.dvd.mul_right
        apply derivative_contact
        have hp := (mem_filter.mp (E i).property).2
        convert hit (idx i) using 1
        simp [idx, Nat.sub_add_cancel (show 1 ≤ l (E i).val from hp)])
  have eq : ∑ i, (e ∘ idx) i = ∑ i, e i := by
    calc
      _ = ∑ i : ↥Z, e i.val := E.sum_comp _
      _ = ∑ i ∈ Z, e i := sum_attach Z e
      _ = ∑ i, e i := sum_subset (subset_univ _) (by
        intro i _ hi; have hh : l i = 0 := by simpa [Z] using hi
        simp [e, hh])
  rw [eq] at bound
  apply contact_budget_of_intersections M a b c hz P special hb l e meets (fun _ ↦ le_rfl)
  convert bound using 1
  ring
end
end GammaMeasure
end
-- GammaCoordinateResultant
section
namespace GammaMeasure
namespace EllipticModel
open Polynomial Periodic LSG.Weierstrass
open scoped Differential
variable (L : PeriodPair)
def model : WeierstrassCurve.Affine ℂ := ⟨0,0,0,-L.g₂/4,-L.g₃/4⟩
abbrev R := (model L).CoordinateRing
abbrev coord : Polynomial ℂ →+* R L := AdjoinRoot.of _
def ordinate : R L := AdjoinRoot.root (model L).polynomial
def analyticY : Periodic.Ring L := diff L (wp L) * constants L (1/2)
theorem wp_val (z : ℂ) (hz : z ∉ L.lattice) : ev L z (wp L) = L.weierstrassP z :=
  ofRegular_apply L _ _ _ _ hz
theorem analyticY_val (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (analyticY L) = L.derivWeierstrassP z * (1/2) := by
  rw [analyticY,map_mul]
  congr 1
  have := (hasDerivAt_ev L (wp L) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (wp_val L w hw).symm))
  exact this.unique (hasDerivAt_weierstrassP L hz)
@[simp] theorem horizontal_val (p : Polynomial ℂ) (z : ℂ) (hz : z ∉ L.lattice) :
    ev L z (horizontal L p) = p.eval (L.weierstrassP z) := by
  change ev L z (p.eval₂ (constants L) (wp L)) = _
  rw [hom_eval₂,wp_val L z hz]
  rfl
theorem analyticY_equation : (model L).polynomial.eval₂ (horizontal L) (analyticY L) = 0 := by
  apply ext_regular L
  intro z hz
  simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,
    eval₂_C,map_sub,map_add,map_pow,map_mul,map_zero,horizontal_val _ _ _ hz,analyticY_val _ _ hz,
    eval_X,eval_C,model]
  simp only [eval₂_zero,map_zero] at *
  linear_combination (L.derivWeierstrassP_sq z hz)/4
def uniformize : R L →+* Periodic.Ring L :=
  AdjoinRoot.lift (horizontal L) (analyticY L) (analyticY_equation L)
theorem uniformize_coord (p : Polynomial ℂ) : uniformize L (coord L p) = horizontal L p :=
  AdjoinRoot.lift_of (analyticY_equation L)
theorem uniformize_ordinate : uniformize L (ordinate L) = analyticY L :=
  AdjoinRoot.lift_root (analyticY_equation L)
theorem diff_horizontal (p : Polynomial ℂ) :
    diff L (horizontal L p) = 2 * analyticY L * horizontal L p.derivative := by
  apply ext_regular L
  intro z hz
  have h₁ := (hasDerivAt_ev L (horizontal L p) z hz).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_compl_lattice L).mem_nhds hz)
      (fun w hw => (horizontal_val L p w hw).symm))
  have h₂ := (p.hasDerivAt (L.weierstrassP z)).comp z (hasDerivAt_weierstrassP L hz)
  rw [h₁.unique h₂,map_mul,map_mul,map_ofNat,analyticY_val L z hz,horizontal_val L _ z hz]
  ring
def derivativeCoeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) : R L :=
  2 * ordinate L * coord L (Q.coeff i).derivative +
    coord L (-X-C α) * (coord L (Q.coeff (i+1)) * (i+1 : ℕ))
def leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) : Polynomial (R L) :=
  ∑ i ∈ Finset.range (Q.natDegree+1), monomial i (derivativeCoeff L Q α i)
theorem leaf_coeff (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (i : ℕ) :
    (leaf L Q α).coeff i = derivativeCoeff L Q α i := by
  classical
  simp only [leaf,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
  by_cases hi : i < Q.natDegree + 1
  · simp [hi]
  · have hz := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)
    have hz' := Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i+1 by omega)
    simp [hi,derivativeCoeff,hz,hz']
theorem uniformize_leaf (Q : Polynomial (Polynomial ℂ)) (α : ℂ) :
    (leaf L Q α).map (uniformize L) = leafDeriv (slope L α) (Q.map (horizontal L)) := by
  apply Polynomial.ext
  intro i
  simp only [coeff_map,leaf_coeff,leafDeriv_coeff,derivativeCoeff,map_add,map_mul,map_natCast,
    map_ofNat,uniformize_coord,uniformize_ordinate]
  change _ = diff L (horizontal L _) + _
  rw [diff_horizontal]
  simp [Periodic.slope,horizontal]
theorem coordinate_resultant_ne [hc7 : AnalyticData] (α : ℂ) (Q : Polynomial (Polynomial ℂ))
    (irr : Irreducible Q) (hb : Q.natDegree ≠ 0) :
    (Q.map (coord L)).resultant (leaf L Q α) Q.natDegree Q.natDegree ≠ 0 := by
  intro h
  have H := congrArg (uniformize L) h
  have id : (uniformize L).comp (coord L) = horizontal L := RingHom.ext (uniformize_coord L)
  rw [← resultant_map_map,Polynomial.map_map,id,uniformize_leaf,map_zero] at H
  exact elliptic_leaf_resultant L α Q irr hb H
theorem primitive_fibre_ne (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q)
    (hb : Q.natDegree ≠ 0) (x : ℂ) : Q.map (evalRingHom x) ≠ 0 := by
  intro h
  apply not_isUnit_X_sub_C x ((irr.isPrimitive hb) (X-C x) _)
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply dvd_iff_isRoot.mpr
  have := congrArg (fun q : Polynomial ℂ => q.coeff i) h
  simpa [Polynomial.IsRoot] using this
theorem coord_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a) (coord L p) := by
  have eqn : coord L p = p • (1 : R L) + (0 : Polynomial ℂ) • ordinate L := by
    rw [zero_smul,add_zero,Algebra.smul_def,mul_one]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero, two_nsmul, WithBot.bot_add, WithBot.add_bot, max_bot_right, two_mul,
      Nat.cast_add]
  exact add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)
theorem ordinate_pole (p : Polynomial ℂ) (a : ℕ) (hp : p.natDegree ≤ a) :
    poleBound (model L) (2*a+3) (coord L p * ordinate L) := by
  have eqn : coord L p * ordinate L = (0 : Polynomial ℂ) • (1 : R L) + p • ordinate L := by
    rw [zero_smul,zero_add,Algebra.smul_def]; rfl
  rw [eqn]
  unfold poleBound
  rw [show ordinate L = WeierstrassCurve.Affine.CoordinateRing.mk (model L) Polynomial.X from rfl,
    WeierstrassCurve.Affine.CoordinateRing.degree_norm_smul_basis]
  simp only [degree_zero,two_nsmul,WithBot.bot_add,max_bot_left,two_mul,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (add_le_add (degree_le_of_natDegree_le hp) (degree_le_of_natDegree_le hp)) le_rfl
theorem leaf_pole (Q : Polynomial (Polynomial ℂ)) (α : ℂ) (a i : ℕ)
    (ha : ∀ j, (Q.coeff j).natDegree ≤ a) :
    poleBound (model L) (2*a+2) ((leaf L Q α).coeff i) := by
  rw [leaf_coeff,derivativeCoeff]
  apply pole_add
  · let p := Q.coeff i
    by_cases hp : p.natDegree = 0
    · have hconst := eq_C_of_natDegree_eq_zero hp
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [hconst,derivative_C,map_zero,mul_zero]
      exact pole_zero _ _
    · have hp' : p.derivative.natDegree ≤ a-1 := (natDegree_derivative_le p).trans
          (Nat.sub_le_sub_right (ha i) 1)
      have hb : ((2:Polynomial ℂ)*p.derivative).natDegree ≤ a-1 := by
        apply natDegree_mul_le.trans
        simpa using hp'
      have h := ordinate_pole L _ _ hb
      have hdeg : 2*(a-1)+3 ≤ 2*a+2 := by have := ha i; change p.natDegree ≤ a at this; omega
      change poleBound _ _ (2*ordinate L*coord L p.derivative)
      rw [show 2*ordinate L*coord L p.derivative =
          coord L ((2:Polynomial ℂ)*p.derivative)*ordinate L by rw [map_mul,map_ofNat]; ring]
      exact h.trans (by exact_mod_cast hdeg)
  · let b : Polynomial ℂ := -X-C α
    have hb : b.natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hi : ((i+1 : ℕ) : Polynomial ℂ).natDegree ≤ 0 := by rw [natDegree_natCast]
    have hd := (natDegree_mul_le (p := b) (q := (Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))).trans
      (add_le_add hb ((natDegree_mul_le.trans (add_le_add (ha _) hi))))
    have bound := coord_pole L (b*((Q.coeff (i+1))*((i+1 : ℕ):Polynomial ℂ))) (a+1) (by omega)
    simpa [b,map_mul, Nat.mul_add] using bound
end EllipticModel
end GammaMeasure
end
-- GammaHexJets
section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section
def hexKernelCoeff (n : ℕ) : ℕ := if 3 ∣ n then (n / 3).centralBinom else 0
theorem hex_kernel_recurrence (n : ℕ) :
    (n + 3) * hexKernelCoeff (n + 3) = (4 * n + 6) * hexKernelCoeff n := by
  by_cases h : 3 ∣ n
  · obtain ⟨k, rfl⟩ := h
    have step := Nat.succ_mul_centralBinom_succ k
    have h : 3 ∣ 3*k + 3 := by omega
    simp only [hexKernelCoeff, if_pos h, Nat.dvd_mul_right, ite_true,
      show (3*k+3)/3=k+1 by omega, show 3*k/3=k by omega]
    nlinarith only [step]
  · have hn : ¬ 3 ∣ n + 3 := by omega
    simp [hexKernelCoeff, h, hn]
theorem hex_kernel_le (n : ℕ) : hexKernelCoeff n ≤ 2^n := by
  unfold hexKernelCoeff
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact (Nat.centralBinom_le_four_pow k).trans (by
      rw [show 4=2^2 by decide, ← pow_mul]; gcongr <;> omega)
  · exact Nat.zero_le _
def hexLinear {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y h : K) : K⟦X⟧ :=
  PowerSeries.mk fun t ↦ match t with
    | 0 => -2 * ((row : K) + 1/3) * x
    | n+1 => sign * (y * hexKernelCoeff n +
        h * (if n = 0 then 0 else (hexKernelCoeff (n-1) : K))) / (n+1)
abbrev hexVertical {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) : K⟦X⟧ :=
  hexLinear row sign x y 1
def hexRawJet {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) (i j t : ℕ) : K :=
  coeff t (X^i * (hexVertical row sign x y)^j)
theorem hex_primitive_ode {K : Type*} [Field K] [CharZero K] (row : ℤ) (sign x y : K) :
    PowerSeries.derivative _ (hexVertical row sign x y) = C sign * (C y + X) *
      PowerSeries.mk (fun n ↦ (hexKernelCoeff n : K)) := by
  ext n
  rw [coeff_derivative]
  rw [mul_assoc, coeff_C_mul, add_mul, map_add, coeff_C_mul, coeff_mk]
  simp only [hexVertical, hexLinear, coeff_mk]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        one_mul, Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, coeff_mk]
    exact div_mul_cancel₀ _ (by exact_mod_cast (Nat.succ_ne_zero (n+1)))
theorem hex_raw_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (e : K →+* L) (row : ℤ) (sign x y : K) (i j t : ℕ) :
    e (hexRawJet row sign x y i j t) = hexRawJet row (e sign) (e x) (e y) i j t := by
  have hmap : (hexVertical row sign x y).map e = hexVertical row (e sign) (e x) (e y) := by
    ext n
    cases n with
    | zero => norm_num [hexVertical, hexLinear,map_ofNat]
    | succ n => by_cases h : n = 0 <;> simp [hexVertical, hexLinear,h]
  simp only [hexRawJet, ← coeff_map, map_mul, map_pow, map_X, hmap]
theorem jet_mul_bound (f g : ℂ⟦X⟧) (U V : ℝ) (hU : 0 ≤ U)
    (hf : ∀ n, ‖coeff n f‖ ≤ 4 ^ n * U)
    (hg : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l g‖ / 4 ^ l ≤ V) (t : ℕ) :
    ‖coeff t (f*g)‖ ≤ 4^t * (U*V) := by
  rw [mul_comm f g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ range (t+1), (4^t*U) * (‖coeff l g‖ / 4^l) := by
      apply sum_le_sum; intro l hl
      have le : l ≤ t := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans_eq
      rw [show (4:ℝ)^t = 4^(t-l)*4^l by rw [← pow_add, Nat.sub_add_cancel le]]
      field_simp
    _ ≤ _ := by rw [← mul_sum, ← mul_assoc]; gcongr; exact hg t
private theorem geometric_half (t : ℕ) : ∑ l ∈ range t, ((1/2:ℝ)^l) ≤ 2 := by
  have h := geom_sum_mul ((1/2):ℝ) t
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t]
theorem hex_vertical_mass (row : ℤ) (s x y h : ℂ) (M A : ℝ)
    (hs : ‖s‖ ≤ 1) (hA : 0 ≤ A) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hh : ‖h‖ ≤ A)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (t : ℕ) :
    ∑ l ∈ range (t+1), ‖coeff l (hexLinear row s x y h)‖ / 4^l ≤ (M+4)*A := by
  rw [sum_range_succ']
  have base : ‖coeff 0 (hexLinear row s x y h)‖ ≤ M*A := by
    have eq : ((row:ℂ)+1/3) = (((row:ℝ)+1/3:ℝ):ℂ) := by push_cast; rfl
    simp only [hexLinear, coeff_mk, norm_mul, norm_neg, eq, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    exact mul_le_mul hr hx (norm_nonneg _) (by linarith [abs_nonneg ((row:ℝ)+1/3)])
  have pos (n : ℕ) : ‖coeff (n+1) (hexLinear row s x y h)‖ ≤ (2:ℝ)^n*(2*A) := by
    simp only [hexLinear, coeff_mk, norm_div, norm_mul]
    have k (i : ℕ) : ‖(hexKernelCoeff i : ℂ)‖ ≤ (2:ℝ)^i := by
      rw [Complex.norm_natCast]; exact_mod_cast hex_kernel_le i
    have m : ‖(if n = 0 then 0 else (hexKernelCoeff (n-1):ℂ))‖ ≤ (2:ℝ)^n := by
      split
      · simp
      · exact (k _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have num := (norm_add_le (y*(hexKernelCoeff n:ℂ))
      (h*(if n=0 then 0 else (hexKernelCoeff (n-1):ℂ)))).trans (add_le_add
        ((norm_mul _ _).le.trans (mul_le_mul hy (k n) (norm_nonneg _) hA))
        ((norm_mul _ _).le.trans (mul_le_mul hh m (norm_nonneg _) hA)))
    have den : ‖(n:ℂ)+1‖ = n+1 := by simpa using Complex.norm_natCast (n+1)
    rw [den,div_le_iff₀ (by positivity)]
    calc
      _ ≤ 1 * (A * 2^n + A * 2^n) := mul_le_mul hs num (norm_nonneg _) zero_le_one
      _ = 2^n*(2*A) := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have term (n : ℕ) : ‖coeff (n+1) (hexLinear row s x y h)‖ / 4^(n+1) ≤ A*(1/2:ℝ)^n := by
    apply (div_le_iff₀ (by positivity)).mpr
    apply (pos n).trans
    rw [div_pow, one_pow, pow_succ, show (4:ℝ)^n = 2^n*2^n by rw [← mul_pow]; norm_num]
    field_simp
    nlinarith [mul_nonneg hA (sq_nonneg ((2:ℝ)^n))]
  have ht : (∑ n ∈ range t, ‖coeff (n+1) (hexLinear row s x y h)‖ / 4^(n+1)) ≤ A*2 := by
    apply (sum_le_sum (fun n (_ : n ∈ range t) ↦ term n)).trans
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (geometric_half t) hA
  simp only [pow_zero,div_one]
  linarith
private theorem power_jet_bound (f : ℂ⟦X⟧) (U : ℝ) (hU : 0 ≤ U)
    (mass : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l f‖ / 4 ^ l ≤ U) (j t : ℕ) :
    ‖coeff t (f^j)‖ ≤ 4^t*U^j := by
  induction j generalizing t with
  | zero => cases t <;> simp [coeff_one]
  | succ j ih =>
    simpa [pow_succ] using jet_mul_bound (f^j) f (U^j) U (pow_nonneg hU _) ih mass t
private theorem hex_vertical_sub (row : ℤ) (s x y x' y' : ℂ) :
    hexVertical row s x y - hexVertical row s x' y' = hexLinear row s (x-x') (y-y') 0 := by
  ext t
  cases t <;> simp [hexVertical,hexLinear,div_eq_mul_inv] <;> ring
theorem hex_raw_arch (row : ℤ) (s x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (i j t : ℕ) :
    ‖hexRawJet row s x y i j t‖ ≤ 4^t * ((M+4)*A)^j := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have mass := hex_vertical_mass row s x y 1 M A hs (by linarith) hx hy (by simpa using hA) hr
  rw [hexRawJet,coeff_X_pow_mul']
  split
  · exact (power_jet_bound _ _ (by positivity) mass j _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by
          positivity))
  · simp only [norm_zero, Nat.ofNat_pos, pow_pos, mul_nonneg_iff_of_pos_left, ge_iff_le]; positivity
private theorem power_jet_difference (f g : ℂ⟦X⟧) (U δ : ℝ) (hU : 0 ≤ U) (hδ : 0 ≤ δ)
    (mf : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l f‖ / 4 ^ l ≤ U)
    (mg : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l g‖ / 4 ^ l ≤ U)
    (md : ∀ t, ∑ l ∈ range (t + 1), ‖coeff l (f - g)‖ / 4 ^ l ≤ U * δ) (j t : ℕ) :
    ‖coeff t (f^j - g^j)‖ ≤ 4^t * (j * U^j * δ) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [show f^(j+1)-g^(j+1) = (f^j-g^j)*f + g^j*(f-g) by ring, map_add]
    apply (norm_add_le _ _).trans
    have a := jet_mul_bound _ _ _ U (by positivity) ih mf t
    have b := jet_mul_bound _ _ _ (U*δ) (pow_nonneg hU j) (power_jet_bound g U hU mg j) md t
    exact (add_le_add a b).trans_eq (by push_cast; ring)
theorem hex_raw_error (row : ℤ) (s x y x' y' : ℂ) (M δ : ℝ)
    (hs : ‖s‖ ≤ 1) (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M)
    (i j b t : ℕ) (hj : j ≤ b) :
    ‖hexRawJet row s x y i j t - hexRawJet row s x' y' i j t‖ ≤
      4^t * b * (4*(M+4))^b * δ := by
  have hd := (norm_nonneg _).trans dx
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  let U := (M+4)*4
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have mass := hex_vertical_mass row s x y 1 M 4 hs (by norm_num) hx hy (by norm_num) hr
  have mass' := hex_vertical_mass row s x' y' 1 M 4 hs (by norm_num) hx' hy' (by norm_num) hr
  have diff (n : ℕ) : ∑ l ∈ range (n+1),
      ‖coeff l (hexVertical row s x y - hexVertical row s x' y')‖ / 4^l ≤ U*δ := by
    rw [hex_vertical_sub]
    apply (hex_vertical_mass row s (x-x') (y-y') 0 M δ hs hd dx dy (by simpa using hd) hr n).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [U]; linarith) hd
  simp only [hexRawJet, coeff_X_pow_mul']
  split
  · rw [← map_sub]
    have res := power_jet_difference _ _ U δ (by linarith) hd mass mass' diff j (t-i)
    rw [mul_comm 4 (M+4)]
    apply res.trans
    change _ ≤ 4^t * b * U^b * δ
    calc
      _ = 4^(t-i) * j * U^j * δ := by ring
      _ ≤ _ := by gcongr <;> first | exact Nat.sub_le _ _ | norm_num
  · simp only [sub_self, norm_zero, ge_iff_le]; positivity
theorem hex_leibniz_error (t : ℕ) (a e : ℕ → ℂ) (W B δ : ℝ) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hd : 0 ≤ δ) (ha : ∀ l ≤ t, ‖a l‖ ≤ 16 ^ t * W * (1 / 8 : ℝ) ^ l)
    (he : ∀ l ≤ t, ‖e l‖ ≤ 4 ^ l * B * δ) :
    ‖∑ l ∈ range (t+1), a l * e l‖ ≤ (8/7) * 64^t * W * B * δ := by
  have series := geom_sum_mul ((1/8):ℝ) (t+1)
  have total : ∑ l ∈ range (t+1), (1/8:ℝ)^l ≤ 8/7 := by
    linarith [pow_nonneg (by norm_num : 0 ≤ (1/8:ℝ)) (t+1)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ range (t+1), (64^t*W*B*δ) * (1/8:ℝ)^l := by
      apply sum_le_sum; intro l hl
      have lt := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [norm_mul]
      have u := (he l lt).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) lt) hB) hd)
      apply (mul_le_mul (ha l lt) u (norm_nonneg _) (by positivity)).trans_eq
      rw [show (64:ℝ)^t=16^t*4^t by rw [← mul_pow]; norm_num]; ring
    _ ≤ _ := by rw [← mul_sum]; nlinarith [mul_le_mul_of_nonneg_left total
                  (show 0 ≤ (64:ℝ)^t*W*B*δ by positivity)]
end
end GammaMeasure
end
-- GammaHexHeight
section
namespace GammaMeasure
open Finset PowerSeries NumberField
noncomputable section
def jetDen (b t : ℕ) := 3^b * ∏ j : Fin b, (Icc 1 (t/(j.val+1))).lcm id
theorem jetDen_succ (b t : ℕ) :
    jetDen (b+1) t = jetDen b t * (3*(Icc 1 (t/(b+1))).lcm id) := by
  unfold jetDen
  rw [Fin.prod_univ_castSucc, pow_succ]
  simp only [Fin.val_castSucc, Fin.val_last]; ring
theorem jetDen_dvd {j b : ℕ} (h : j ≤ b) (t : ℕ) : jetDen j t ∣ jetDen b t := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => exact ih.trans (by rw [jetDen_succ]; exact dvd_mul_right _ _)
theorem jetDen_pos (b t : ℕ) : 0 < jetDen b t := by
  induction b with
  | zero => simp [jetDen]
  | succ b ih =>
    rw [jetDen_succ]
    apply Nat.mul_pos ih (Nat.mul_pos (by decide) _)
    apply Nat.pos_of_ne_zero
    simp [Finset.lcm_eq_zero_iff]
variable {K : Type*} [Field K] [NumberField K]
theorem finite_nat (v : FinitePlace K) (n : ℕ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_natCast_le_one
theorem finite_integer (v : FinitePlace K) (n : ℤ) : v (n:K) ≤ 1 :=
  (show IsNonarchimedean (v ·) from FinitePlace.add_le v).apply_intCast_le_one
theorem hex_vertical_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A) (l : ℕ) :
    v (((3*max 1 l : ℕ):K) * coeff l (hexVertical row s x y)) ≤ A := by
  have hA₀ := zero_le_one.trans hA
  cases l with
  | zero =>
    have eq : (((3*max 1 0 : ℕ):K) * coeff 0 (hexVertical row s x y)) =
        (((-2*(3*row+1):ℤ):K) * x) := by simp [hexVertical,hexLinear]; ring
    rw [eq,map_mul]
    exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val x) zero_le_one).trans_eq
        (one_mul _)
  | succ n =>
    let z : ℕ := if n=0 then 0 else hexKernelCoeff (n-1)
    have eq : (((3*max 1 (n+1):ℕ):K) * coeff (n+1) (hexVertical row s x y)) =
        (3:K)*s*(y*hexKernelCoeff n + z) := by
      have nz : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp [hexVertical, hexLinear, z, apply_ite Nat.cast]
      field_simp
    rw [eq,map_mul,map_mul]
    have h3 : v (3:K) ≤ 1 := by exact_mod_cast finite_nat v 3
    have h3s := (mul_le_mul h3 hs (apply_nonneg v.val s) zero_le_one).trans_eq (one_mul _)
    have hyc : v (y * (hexKernelCoeff n : K)) ≤ A := by
      rw [map_mul]
      exact (mul_le_mul hy (finite_nat v _) (apply_nonneg v.val _) hA₀).trans_eq (mul_one _)
    have hz := (FinitePlace.add_le v (y*(hexKernelCoeff n:K)) (z:K)).trans
      (max_le hyc ((finite_nat v z).trans hA))
    exact (mul_le_mul h3s hz (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)
theorem jetDen_power (v : FinitePlace K) (f : K⟦X⟧) (A : ℝ) (hA : 1 ≤ A)
    (boundCoeff : ∀ l, v (((3 * max 1 l : ℕ) : K) * coeff l f) ≤ A)
    (j b q t : ℕ) (hj : j ≤ b) (hq : q ≤ t) :
    v ((jetDen b t : K) * coeff q (f^j)) ≤ A^b := by
  classical
  have hA₀ := zero_le_one.trans hA
  rw [show f^j = ∏ _a : Fin j, f by simp, coeff_prod, mul_sum]
  apply finitePlace_finset_sum_le _ _ _ _ (pow_nonneg hA₀ _)
  intro l hl
  let d (a : Fin j) := 3*max 1 (l a)
  have ht : ∑ a : Fin j, l a ≤ t  := (mem_finsuppAntidiag.mp hl).1.le.trans hq
  obtain ⟨c,hc⟩ := (column_denominator (fun a ↦ l a) d ht (fun _ ↦ dvd_refl _)).trans
    (jetDen_dvd hj t)
  have eq : (jetDen b t : K) * (∏ a : Fin j, coeff (l a) f) =
      (c:K) * ∏ a : Fin j, (d a : K) * coeff (l a) f := by
    rw [hc, Nat.cast_mul, Nat.cast_prod, prod_mul_distrib]; ring
  rw [eq,map_mul,map_prod]
  have bound := Finset.prod_le_prod (s := univ) (fun (a : Fin j) _ ↦
    apply_nonneg v.val ((d a : K)*coeff (l a) f))
    (fun a _ ↦ boundCoeff (l a))
  simp only [prod_const,card_univ,Fintype.card_fin] at bound
  exact ((mul_le_mul (finite_nat v c) bound (prod_nonneg fun a _ ↦ apply_nonneg v.val _) zero_le_one
    ).trans_eq (one_mul _)).trans (pow_le_pow_right₀ hA hj)
theorem hex_raw_finite (v : FinitePlace K) (row : ℤ) (s x y : K) (A : ℝ)
    (hA : 1 ≤ A) (hs : v s ≤ 1) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) :
    v ((jetDen b t : K) * hexRawJet row s x y i j t) ≤ A^b := by
  rw [hexRawJet, coeff_X_pow_mul']
  split
  · exact jetDen_power v _ A hA (hex_vertical_finite v row s x y A hA hs hx hy) j b _ t hj
      (Nat.sub_le _ _)
  · simpa using pow_nonneg (zero_le_one.trans hA) b
theorem height_of_local_budgets {ι κ : Type*} [Finite ι] [Finite κ]
    (raw : ι → K) (param : κ → K) (D b : ℕ) (C : ℝ) (hD : 0 < D) (hC : 1 ≤ C)
    (arch : ∀ (v : InfinitePlace K) i, v (raw i) ≤ C * (⨆ k, v (affineLift param k)) ^ b)
    (finite : ∀ (v : FinitePlace K) i, v ((D : K) * raw i) ≤ (⨆ k, v (affineLift param k)) ^ b) :
    absAffLogHeight raw ≤ Real.log D + Real.log C + b * absAffLogHeight param := by
  classical
  let a (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift param k)
  let u (v : AbsoluteValue K ℝ) := ⨆ k, v (affineLift raw k)
  let n := Module.finrank ℚ K
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hc₀ := zero_lt_one.trans_le hC
  have arch' (v : InfinitePlace K) : u v.val ≤ C*(a v.val)^b := by
    apply ciSup_le; intro i
    cases i with
    | none =>
      simpa [a, affineLift, InfinitePlace.coe_apply] using one_le_mul_of_one_le_of_one_le hC
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => exact arch v i
  have finite' (v : FinitePlace K) : v (D:K)*u v.val ≤ (a v.val)^b := by
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ v (affineLift raw k))
    change v _ * (⨆ k, v (affineLift raw k)) ≤ _
    rw [← hi]
    cases i with
    | none =>
      simpa [a, affineLift, FinitePlace.coe_apply] using (finite_nat v D).trans
        (one_le_pow₀ (one_le_iSup_affineLift v.val param) (n:=b))
    | some i => simpa [a, affineLift,map_mul, FinitePlace.coe_apply] using finite v i
  have hu : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ u v.val) :=
    hasFiniteMulSupport_iSup_affineLift raw
  have ha : Function.HasFiniteMulSupport (fun v : FinitePlace K ↦ a v.val) :=
    hasFiniteMulSupport_iSup_affineLift param
  have hdv := FinitePlace.hasFiniteMulSupport hd
  have hf : (∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (∏ᶠ v : FinitePlace K, a v.val)^b := by
    rw [← finprod_mul_distrib hdv hu, finprod_pow ha]
    apply finprod_le_finprod (hdv.mul hu) (fun v ↦ mul_nonneg (apply_nonneg v.val _)
      (iSup_affineLift_nonneg v.val raw)) _ finite'
    exact ha.pow b
  have hi : (∏ v : InfinitePlace K, (u v.val)^v.mult) ≤
      C^n * (∏ v : InfinitePlace K, (a v.val)^v.mult)^b := by
    calc
      _ ≤ ∏ v : InfinitePlace K, (C*(a v.val)^b)^v.mult :=
        prod_le_prod (fun v _ ↦ pow_nonneg (iSup_affineLift_nonneg v.val raw) _)
          (fun v _ ↦ pow_le_pow_left₀ (iSup_affineLift_nonneg v.val raw) (arch' v) _)
      _ = _ := by simp_rw [mul_pow, pow_right_comm (a _ ) b]; rw [prod_mul_distrib,
                       prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, prod_pow]
  have pf := NumberField.prod_abs_eq_one hd
  have dinf (v : InfinitePlace K) : v (D:K) = D := by
    rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  simp_rw [dinf] at pf
  rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at pf
  have mulbd : mulAffHeight raw ≤ (D:ℝ)^n * C^n * (mulAffHeight param)^b := by
    rw [mulAffHeight_eq, mulAffHeight_eq, mul_pow]
    change (∏ v : InfinitePlace K, (u v.val)^v.mult) * (∏ᶠ v : FinitePlace K, u v.val) ≤
      (D:ℝ)^n*C^n*((∏ v : InfinitePlace K, (a v.val)^v.mult)^b * (∏ᶠ v : FinitePlace K, a v.val)^b)
    calc
      _ = (D:ℝ)^n * ((∏ v : InfinitePlace K, (u v.val)^v.mult) *
          ((∏ᶠ v : FinitePlace K, v (D:K)) * (∏ᶠ v : FinitePlace K, u v.val))) := by
            have h := congrArg (fun z : ℝ ↦ z * (∏ v : InfinitePlace K, (u v.val)^v.mult) *
                (∏ᶠ v : FinitePlace K, u v.val)) pf
            simp only [one_mul] at h
            simpa only [mul_assoc,mul_left_comm,mul_comm,n] using h.symm
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (mul_le_mul hi hf
          (mul_nonneg (finprod_nonneg fun v ↦ apply_nonneg v.val _)
            (finprod_nonneg fun v ↦ iSup_affineLift_nonneg v.val raw))
          (mul_nonneg (pow_nonneg hc₀.le _) (pow_nonneg (prod_nonneg fun v _ ↦
            pow_nonneg (iSup_affineLift_nonneg v.val param) _) _))) (by positivity)).trans_eq
        ring
  have logs := Real.log_le_log (mulAffHeight_pos raw) mulbd
  rw [Real.log_mul (by positivity) (pow_pos (mulAffHeight_pos param) b).ne',
      Real.log_mul (by positivity) (pow_pos hc₀ n).ne', Real.log_pow, Real.log_pow,
          Real.log_pow] at logs
  change Real.log (mulAffHeight raw) / n ≤ _ + _ + _ * (Real.log (mulAffHeight param) / n)
  rw [div_le_iff₀ hn]
  refine logs.trans_eq ?_
  field_simp
theorem jetDen_log (b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n) :
    Real.log (jetDen b t) ≤ b*Real.log 3 + 3*t*(1+Real.log b) := by
  have positive (n : ℕ) : (0:ℝ) < ((Icc 1 n).lcm id : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by simp [Finset.lcm_eq_zero_iff])
  have denom (j : Fin b) : Real.log ((Icc 1 (t/(j.val+1))).lcm id : ℕ) ≤
      (3*t)*((j.val:ℝ)+1)⁻¹ := by
    apply (rs _).trans
    convert mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=t) (n:=j.val+1)) (by norm_num :
      (0:ℝ) ≤ 3) using 1
    push_cast; rw [div_eq_mul_inv]; ring
  have harmonic' : ∑ j : Fin b, ((j.val:ℝ)+1)⁻¹ ≤ 1+Real.log b := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((j:ℝ)+1)⁻¹)]
    simpa [harmonic] using harmonic_le_one_add_log b
  simp only [jetDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (prod_pos (fun _ _ ↦ positive _)).ne', Real.log_pow,
    Real.log_prod (fun _ _ ↦ (positive _).ne')]
  apply add_le_add_right
  apply (sum_le_sum (fun j _ ↦ denom j)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left harmonic' (by positivity)
theorem hex_column_height (row : ℤ) (sign : Bool) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ) + 1 / 3| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      hexRawJet row (if sign then 1 else -1) (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+3*(1+Real.log b)) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let s : K := if sign then 1 else -1
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ hexRawJet row s (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(M+4)^b := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    have hs : ‖v.embedding s‖ ≤ 1 := by cases sign <;> simp [s]
    change v (hexRawJet row s (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq, hex_raw_map]
    apply (hex_raw_arch row _ _ _ M A hA hs
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1)
      hr ij.1 ij.2 t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hb : ij.2.val ≤ b := Nat.le_of_lt_succ ij.2.isLt
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hb) (by positivity : (0:ℝ) ≤
        4^t)).trans_eq
    rw [mul_pow,mul_assoc]
  · intro v ij
    have hs : v s ≤ 1 := by cases sign <;> simp [s]
    exact hex_raw_finite v row s _ _ _ (one_le_iSup_affineLift v.val p) hs
      (apply_le_iSup_affineLift v.val p 0) (apply_le_iSup_affineLift v.val p 1)
      ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)
end
end GammaMeasure
end
-- GammaHexGerm
section
namespace GammaMeasure
open PowerSeries Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
abbrev hexKernel (K : Type*) [Field K] := PowerSeries.mk (fun n ↦ (hexKernelCoeff n : K))
theorem hex_kernel_ode :
    PowerSeries.derivative _ (hexKernel K) - C 4 * (X^3 * PowerSeries.derivative _ (hexKernel K)) =
      C 6 * (X^2 * hexKernel K) := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul', coeff_derivative]
  cases n with
  | zero => norm_num [hexKernel,hexKernelCoeff]
  | succ n =>
    cases n with
    | zero => norm_num [hexKernel,hexKernelCoeff]
    | succ n =>
      cases n with
      | zero => norm_num [hexKernel,hexKernelCoeff,Nat.centralBinom]
      | succ n =>
        simp only [hexKernel, coeff_mk, Nat.cast_add, Nat.cast_one, le_add_iff_nonneg_left, zero_le,
            ↓reduceIte, Nat.reduceSubDiff, coeff_derivative]
        have hn : ((n:K)+3+1)*(hexKernelCoeff (n+1+3):K) =
            (4*((n:K)+1)+6)*(hexKernelCoeff (n+1):K) := by
          exact_mod_cast hex_kernel_recurrence (n+1)
        simp only [show n+1+3=n+3+1 by omega] at hn
        linear_combination hn
theorem series_eq_of_derivative {f g : K⟦X⟧}
    (h : PowerSeries.derivative _ f = PowerSeries.derivative _ g) (h0 : coeff 0 f = coeff 0 g) : f = g := by
  ext n
  cases n with
  | zero => exact h0
  | succ n =>
    have he := congrArg (coeff (R:=K) n) h
    simp only [coeff_derivative] at he
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) he
theorem hex_kernel_square :
    (1 - C (4:K) * X^3) * hexKernel K ^ 2 = 1 := by
  apply series_eq_of_derivative
  · have he := hex_kernel_ode (K:=K)
    norm_num [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_X] at he ⊢
    simp only [map_ofNat] at he ⊢
    linear_combination 2 * hexKernel K * he
  · norm_num [coeff_zero_eq_constantCoeff,hexKernel,hexKernelCoeff]
theorem hex_kernel_unique (B : K⟦X⟧) (hb : coeff 0 B = 1)
    (hsq : (1 - C (4 : K) * X ^ 3) * B ^ 2 = 1) : B = hexKernel K := by
  have h₁ := hex_kernel_square (K:=K)
  have hz : (1-C (4:K)*X^3)*(B-hexKernel K)*(B+hexKernel K) = 0 := by
    linear_combination hsq - h₁
  rcases mul_eq_zero.mp hz with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rw [h,zero_mul] at hsq; exact (zero_ne_one hsq).elim
    · exact sub_eq_zero.mp h
  · have h := congrArg (coeff (R:=K) 0) h
    rw [coeff_zero_eq_constantCoeff] at hb
    norm_num [hexKernel,hexKernelCoeff,hb] at h
theorem hex_distinct_rows {K : Type*} [Field K] [CharZero K] (s x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (hexVertical row s x y)) := by
  intro row row' he
  simp only [hexVertical,hexLinear,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi
theorem hex_parameter_coeff (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : PowerSeries.derivative _ (PowerSeries.derivative _ V) = C 6 * V ^ 2) (n : ℕ) :
    ‖coeff n V‖ ≤ 8^(n-1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · simp [atZero]
    rcases n with _ | n
    · simpa using unit
    have recur := congrArg (coeff (R:=ℂ) n) ode
    rw [coeff_C_mul] at recur
    simp only [coeff_derivative,pow_two,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at recur
    have le8 (k : ℕ) (hk : k ≤ n) : ‖coeff k V‖ ≤ 8^k :=
      (ih k (by omega)).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    have prodBound : ‖∑ l ∈ range (n+1), coeff l V * coeff (n-l) V‖ ≤ (n+1)*8^n := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _l ∈ range (n+1), (8:ℝ)^n := by
          apply sum_le_sum; intro l hl
          have hl' : l ≤ n := by simpa using hl
          rw [norm_mul]
          exact (mul_le_mul (le8 l hl') (le8 _ (Nat.sub_le _ _)) (norm_nonneg _) (by
              positivity)).trans_eq
            (by rw [← pow_add]; congr 1; omega)
        _ = _ := by simp
    have hnorm := congrArg norm recur
    have toR (k : ℕ) : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
    simp only [norm_mul,toR] at hnorm
    norm_num at hnorm
    have h := mul_le_mul_of_nonneg_left prodBound (by norm_num : (0:ℝ) ≤ 6)
    rw [← hnorm] at h
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h' : ‖coeff (n+1+1) V‖ * ((n:ℝ)+1+1) ≤ 6*8^n := by
      apply le_of_mul_le_mul_right (a:= (n:ℝ)+1) _ (by positivity)
      convert h using 1
      ring
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n,
      norm_nonneg (coeff (n+1+1) V), mul_nonneg (norm_nonneg (coeff (n+1+1) V)) hn]
theorem hex_parameter_mass (V : ℂ⟦X⟧) (atZero : coeff 0 V = 0)
    (unit : ‖coeff 1 V‖ ≤ 1) (ode : PowerSeries.derivative _ (PowerSeries.derivative _ V) = C 6 * V ^ 2) (t : ℕ) :
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  rw [sum_range_succ']; simp only [atZero,norm_zero,zero_div,add_zero]
  have h := sum_le_sum (s:=range t) (fun n _ ↦
    div_le_div_of_nonneg_right (hex_parameter_coeff V atZero unit ode (n+1)) (by positivity :
      (0:ℝ) ≤ 16^(n+1)))
  apply h.trans
  simp only [Nat.add_sub_cancel]
  have eq (n:ℕ) : (8:ℝ)^n/16^(n+1) = (1/16)*(1/2)^n := by
    rw [pow_succ, ← show (8:ℝ)/16 = 1/2 by norm_num, div_pow]; ring
  simp_rw [eq]
  rw [← mul_sum]
  have geom := geom_sum_mul (1/2:ℝ) t
  linarith [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) t]
theorem scaled_power_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (mass : ∀ n, ∑ k ∈ range (n + 1), ‖coeff k V‖ / 16 ^ k ≤ 1 / 8) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l := by
  induction l generalizing t with
  | zero => simpa using hS t
  | succ l ih =>
    rw [pow_succ,mul_comm (V^l) V, ← mul_assoc, mul_right_comm S V (V^l), mul_comm _ V,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ k ∈ range (t+1), (16^t*W*(1/8:ℝ)^l)*(‖coeff k V‖/16^k) := by
        apply sum_le_sum; intro k hk
        have le : k ≤ t := by simpa using hk
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_left (ih (t-k)) (norm_nonneg _)).trans_eq
        rw [show (16:ℝ)^t = 16^(t-k)*16^k by rw [← pow_add,Nat.sub_add_cancel le]]
        field_simp
      _ ≤ _ := by
        rw [← mul_sum,pow_succ]
        apply (mul_le_mul_of_nonneg_left (mass t) (by positivity)).trans_eq
        ring
theorem hex_sigma_coeff (S V : ℂ⟦X⟧) (W : ℝ) (hW : 0 ≤ W)
    (hS : ∀ n, ‖coeff n S‖ ≤ 16 ^ n * W)
    (atZero : coeff 0 V = 0) (unit : ‖coeff 1 V‖ ≤ 1)
    (ode : PowerSeries.derivative _ (PowerSeries.derivative _ V) = C 6 * V ^ 2) (l t : ℕ) :
    ‖coeff t (S*V^l)‖ ≤ 16^t*W*(1/8:ℝ)^l :=
  scaled_power_coeff S V W hW hS (hex_parameter_mass V atZero unit ode) l t
theorem scaled_jet_subst {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S * subst V F) =
      ∑ l ∈ range (t+1), coeff t (S*V^l) * coeff l F := by
  have const0 : constantCoeff V = 0 := by simpa only [coeff_zero_eq_constantCoeff] using h0
  have hV := HasSubst.of_constantCoeff_zero' const0
  have trunc (n : ℕ) (hn : n ≤ t) : coeff n (subst V F) =
      ∑ l ∈ range (t+1), coeff l F * coeff n (V^l) := by
    rw [coeff_subst' hV]; simp only [smul_eq_mul]
    apply finsum_eq_sum_of_support_subset
    intro l hl
    change l ∈ range (t+1)
    by_contra outside
    have hlt : n < l := by simp at outside; omega
    have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr const0) l) n hlt
    exact hl (by simp [hz])
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = ∑ q ∈ range (t+1), ∑ l ∈ range (t+1),
        coeff q S * (coeff l F * coeff (t-q) (V^l)) := by
      apply sum_congr rfl; intro q _
      rw [trunc _ (Nat.sub_le _ _),mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
      apply sum_congr rfl; intros; ring
theorem scaled_jet_diagonal {K : Type*} [Field K] (S V : K⟦X⟧) (h0 : coeff 0 V = 0) (t : ℕ) :
    coeff t (S*V^t) = coeff 0 S * (coeff 1 V)^t := by
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff V = 0 by
    simpa only [coeff_zero_eq_constantCoeff] using h0)
  rw [hU,mul_pow,show S * (X^t * U^t) = X^t*(S*U^t) by ring,coeff_X_pow_mul',
    if_pos le_rfl,Nat.sub_self,coeff_succ_X_mul,coeff_zero_eq_constantCoeff]
  simp
theorem scaled_jet_kernel {K : Type*} [Field K] (S V F : K⟦X⟧)
    (h0 : coeff 0 V = 0) (h1 : coeff 1 V ≠ 0) (hs : coeff 0 S ≠ 0) (T : ℕ) :
    (∀ n < T, coeff n (S*subst V F) = 0) ↔ (∀ n < T, coeff n F = 0) := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have step := h n hn
      rw [scaled_jet_subst _ _ _ h0, sum_range_succ, scaled_jet_diagonal S V h0] at step
      have hz : (∑ l ∈ range n, coeff n (S*V^l)*coeff l F) = 0 := by
        apply sum_eq_zero; intro l hl
        have lt := mem_range.mp hl
        rw [ih l lt (lt.trans hn),mul_zero]
      rw [hz,zero_add] at step
      exact (mul_eq_zero.mp step).resolve_left (mul_ne_zero hs (pow_ne_zero _ h1))
  · intro h n hn
    rw [scaled_jet_subst _ _ _ h0]
    apply sum_eq_zero; intro l hl
    rw [h l ((Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt hn),mul_zero]
theorem hex_sigma_taylor {S : ℂ⟦X⟧} {f : ℂ → ℂ} {z : ℂ} {R W : ℝ}
    (hW : 0 ≤ W) (analytic : DiffContOnCl ℂ f (Metric.ball z 1)) (node : ‖z‖ + 1 ≤ R)
    (bound : ∀ w : ℂ, ‖w‖ ≤ R → ‖f w‖ ≤ W)
    (taylor : ∀ n, coeff n S = iteratedDeriv n f z / (n.factorial : ℂ)) (n : ℕ) :
    ‖coeff n S‖ ≤ 16^n*W := by
  rw [taylor]
  exact (normalized_jet_at_node n analytic node bound).trans
    (le_mul_of_one_le_left hW (one_le_pow₀ (by norm_num)))
end
end GammaMeasure
end
-- GammaSquareJets
section
namespace GammaMeasure
open Finset PowerSeries
noncomputable section
def jetMass (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) := ∑ i ∈ range n, ‖coeff i F‖ / R^i
theorem jetMass_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (F : ℂ⟦X⟧) : 0 ≤ jetMass R n F :=
  sum_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hR _)
theorem jetMass_mul {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F*G) ≤ jetMass R n F * jetMass R n G := by
  let w (F : ℂ⟦X⟧) (i : ℕ) := ‖coeff i F‖ / R^i
  change (∑ i ∈ range n, w (F*G) i) ≤ _
  calc
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range (i+1), w F k * w G (i-k) := by
      apply sum_le_sum; intro i _
      unfold w
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR.le i)).trans_eq
      rw [sum_div]
      apply sum_congr rfl; intro k hk
      rw [norm_mul,← mul_div_mul_comm,← pow_add,Nat.add_sub_of_le (by simpa using hk : k ≤ i)]
    _ = ∑ i ∈ range n, ∑ k ∈ range (n-i), w F i * w G k := by
      simpa using sum_range_diag_flip n (fun k l ↦ w F k * w G l)
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range n, w F i * w G k := by
      apply sum_le_sum; intro i _
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
      intros; dsimp [w]; positivity
    _ = _ := by simp only [jetMass,w,← mul_sum,← sum_mul]
theorem jetMass_add {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧) :
    jetMass R n (F+G) ≤ jetMass R n F + jetMass R n G := by
  unfold jetMass
  rw [← sum_add_distrib]
  apply sum_le_sum; intro i _
  rw [map_add,← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR.le _)
theorem jetMass_C_mul (R : ℝ) (n : ℕ) (c : ℂ) (F : ℂ⟦X⟧) :
    jetMass R n (C c * F) = ‖c‖ * jetMass R n F := by
  simp only [jetMass, coeff_C_mul, norm_mul, mul_div_assoc, mul_sum]
theorem jetMass_C (R : ℝ) (n : ℕ) (c : ℂ) :
    jetMass R n (C c) ≤ ‖c‖ := by
  cases n with
  | zero => simp [jetMass]
  | succ n => simp [jetMass,coeff_C, sum_range_succ']
theorem jetMass_X_mul (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) (X*F) = jetMass R n F / R := by
  simp [jetMass,sum_range_succ',coeff_succ_X_mul,pow_succ, ← sum_div,
    div_mul_eq_div_div]
theorem jetMass_X_sq {R : ℝ} (hR : 0 < R) (n : ℕ) :
    jetMass R n (X^2) ≤ 1/R^2 := by
  cases n with
  | zero => simp only [jetMass, range_zero, coeff_X_pow, sum_empty, one_div, inv_nonneg]; positivity
  | succ n =>
    rw [pow_two,jetMass_X_mul]
    cases n with
    | zero => simp only [jetMass, range_zero, sum_empty, zero_div, one_div, inv_nonneg]; positivity
    | succ n =>
      rw [show (X:ℂ⟦X⟧) = X* C 1 by simp,jetMass_X_mul]
      have h := jetMass_C R n 1
      simp only [norm_one] at h
      rw [← div_mul_eq_div_div, ← pow_two]
      exact div_le_div_of_nonneg_right h (by positivity)
theorem jetMass_mul_prev {R : ℝ} (hR : 0 < R) (n : ℕ) (F G : ℂ⟦X⟧)
    (hF : constantCoeff F = 0) :
    jetMass R (n+1) (F*G) ≤ jetMass R (n+1) F * jetMass R n G := by
  obtain ⟨U,rfl⟩ := X_dvd_iff.mpr hF
  rw [mul_assoc,jetMass_X_mul,jetMass_X_mul]
  exact (div_le_div_of_nonneg_right (jetMass_mul hR n U G) hR.le).trans_eq (by ring)
theorem square_branch_mass (T : ℂ⟦X⟧) (hz : constantCoeff T = 0)
    (eqn : T * (1 - T) * (1 - 2 * T) = X ^ 2) (n : ℕ) : jetMass 4 n T ≤ 1 / 8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have rep : T = X^2 + T * (C 3*T + C (-2)*T^2) := by
      simp only [map_neg,map_ofNat]
      linear_combination eqn
    have ln := jetMass_nonneg (by norm_num : (0:ℝ) ≤ 4) n T
    have upper : jetMass 4 n (C 3*T+C (-2)*T^2) ≤ 3*(1/8)+2*(1/8)^2 := by
      apply (jetMass_add (by norm_num) _ _ _).trans
      rw [jetMass_C_mul,jetMass_C_mul,pow_two]
      norm_num
      have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n T T).trans (mul_le_mul ih ih ln (by
          norm_num))
      linarith
    have h := jetMass_add (by norm_num : (0:ℝ)<4) (n+1) (X^2) (T*(C 3*T+C (-2)*T^2))
    rw [← rep] at h
    have hp := (jetMass_mul_prev (by norm_num : (0:ℝ)<4) n T _ hz).trans
      (mul_le_mul_of_nonneg_left upper (jetMass_nonneg (by norm_num) _ _))
    linarith [jetMass_X_sq (by norm_num : (0:ℝ)<4) (n+1)]
def squareCubic : ℤ⟦X⟧ := X * (1-X) * (1-2*X)
theorem squareCubic_linear : coeff 1 squareCubic = 1 := by
  rw [squareCubic,mul_assoc,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff]; simp
def squareBranch : ℤ⟦X⟧ :=
  subst (X^2 : ℤ⟦X⟧) (squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one))
def squareHorizontal : ℤ⟦X⟧ := 1-2*squareBranch
def squareJacobian : ℤ⟦X⟧ := 1-6*squareBranch+6*squareBranch^2
def squareRate : ℤ⟦X⟧ := squareJacobian.invOfUnit 1
theorem square_branch_origin : constantCoeff squareBranch = 0 := by
  simp [squareBranch,constantCoeff_subst_X_pow (by decide : 2 ≠ 0)]
theorem square_branch_cubic : squareBranch*(1-squareBranch)*(1-2*squareBranch) = X^2 := by
  let Q := squareCubic.substInvOfIsUnit (squareCubic_linear ▸ isUnit_one)
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit ..
  have h := subst_substInvOfIsUnit_right squareCubic (by simp [squareCubic]) (squareCubic_linear
      ▸ isUnit_one)
  change subst Q squareCubic = X at h
  rw [squareCubic,← coe_substAlgHom hQ,map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,
    coe_substAlgHom,subst_X hQ] at h
  have hh := congrArg (substAlgHom (R:=ℤ) (HasSubst.X_pow (by decide : 2 ≠ 0)
    (R:=ℤ))) h
  rw [map_mul,map_mul,map_sub,map_sub,map_one,map_mul,map_ofNat,coe_substAlgHom,
      subst_X (HasSubst.X_pow (by decide : 2 ≠ 0))] at hh
  exact hh
theorem square_rate_inverse : squareJacobian * squareRate = 1 := by
  apply mul_invOfUnit
  simp [squareJacobian,square_branch_origin]
def squareVertical {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) : K⟦X⟧ :=
  PowerSeries.mk fun t ↦ match t with
    | 0 => -2*(row:K)*x
    | n+1 => -((coeff n (squareHorizontal*squareRate):ℤ) + y*(coeff n squareRate:ℤ))/(n+1)
def squareRawJet {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) (i j t : ℕ) : K :=
  coeff t ((squareHorizontal.map (Int.castRingHom K))^i*(squareVertical row x y)^j)
theorem square_primitive_ode {K : Type*} [Field K] [CharZero K] (row : ℤ) (x y : K) :
    PowerSeries.derivative _ (squareVertical row x y) =
      -((squareHorizontal.map (Int.castRingHom K) + C y)*squareRate.map (Int.castRingHom K)) := by
  ext n
  rw [coeff_derivative, map_neg,add_mul,map_add,coeff_C_mul,← map_mul,coeff_map,coeff_map]
  simp only [squareVertical,coeff_mk,Int.coe_castRingHom]
  field_simp
theorem square_horizontal_rate (n : ℕ) :
    jetMass 4 n (squareHorizontal.map (Int.castRingHom ℂ)) ≤ 5/4 ∧ jetMass 4 n (squareRate.map (Int.castRingHom ℂ)) ≤ 32/5 := by
  have z : constantCoeff (squareBranch.map (Int.castRingHom ℂ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  have ht := square_branch_mass (squareBranch.map (Int.castRingHom ℂ)) z cubic n
  have eqX : (squareHorizontal.map (Int.castRingHom ℂ)) = C 1 + C (-2)*(squareBranch.map (Int.castRingHom ℂ)) := by
    simp only [squareHorizontal,map_sub,map_mul,map_one,map_neg,map_ofNat]; ring
  have boundX := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) (C (-2)*(squareBranch.map (Int.castRingHom ℂ)))
  rw [← eqX,jetMass_C_mul] at boundX
  have c1 := jetMass_C 4 n 1
  norm_num at boundX c1
  refine ⟨by linarith, ?_⟩
  have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
  simp only [squareJacobian,map_mul,map_one,map_add,map_sub,map_ofNat,map_pow] at inv
  have rep : (squareRate.map (Int.castRingHom ℂ)) = C 1 + (C 6*(squareBranch.map (Int.castRingHom ℂ)) + C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)*(squareRate.map (Int.castRingHom ℂ)) := by
    simp only [map_one,map_ofNat,map_neg]
    linear_combination inv
  have hpos := jetMass_nonneg (by norm_num : (0:ℝ)≤4) n (squareBranch.map (Int.castRingHom ℂ))
  have hh := (jetMass_mul (by norm_num : (0:ℝ)<4) n (squareBranch.map (Int.castRingHom ℂ)) (squareBranch.map (Int.castRingHom ℂ))).trans (mul_le_mul ht ht hpos (by
      norm_num))
  have sum := jetMass_add (by norm_num : (0:ℝ)<4) n (C 6*(squareBranch.map (Int.castRingHom ℂ))) (C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)
  rw [jetMass_C_mul,jetMass_C_mul,pow_two] at sum
  norm_num at sum
  have ku : jetMass 4 n (C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2) ≤ 27/32 := by
    simp only [pow_two,map_neg,neg_mul]; linarith
  have pr := (jetMass_mul (by norm_num : (0:ℝ)<4) n (C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2) (squareRate.map (Int.castRingHom ℂ))).trans
    (mul_le_mul_of_nonneg_right ku (jetMass_nonneg (by norm_num) _ _))
  have e := jetMass_add (by norm_num : (0:ℝ)<4) n (C 1) ((C 6*(squareBranch.map (Int.castRingHom ℂ))+C (-6)*(squareBranch.map (Int.castRingHom ℂ))^2)*(squareRate.map (Int.castRingHom ℂ)))
  rw [← rep,map_one] at e
  linarith
theorem jetMass_neg (R : ℝ) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R n (-F) = jetMass R n F := by simp [jetMass]
theorem jetMass_primitive {R : ℝ} (hR : 0 < R) (n : ℕ) (F : ℂ⟦X⟧) :
    jetMass R (n+1) F ≤ ‖coeff 0 F‖ + jetMass R n (PowerSeries.derivative _ F) / R := by
  simp only [jetMass,sum_range_succ',pow_zero,div_one]
  rw [add_comm,add_le_add_iff_left,sum_div]
  apply sum_le_sum; intro k _
  rw [coeff_derivative,norm_mul,← div_mul_eq_div_div,pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_mul_of_one_le_right (norm_nonneg _)
  have ek : ‖(k:ℂ)+1‖ = k+1 := by simpa using Complex.norm_natCast (k+1)
  rw [ek]; linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem square_vertical_mass (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (n : ℕ) :
    jetMass 4 n (squareVertical row x y) ≤ (M+4)*A := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have ha := zero_le_one.trans hA
  cases n with
  | zero => simp only [jetMass, range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have bound := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y)
    rw [square_primitive_ode,jetMass_neg] at bound
    have z : ‖coeff 0 (squareVertical row x y)‖ ≤ M*A := by
      simp only [squareVertical,coeff_mk,norm_mul,norm_neg,Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr hx (norm_nonneg _) hm
    obtain ⟨hxg,hbg⟩ := square_horizontal_rate n
    have h1 := (jetMass_add (by norm_num : (0:ℝ)<4) n (squareHorizontal.map (Int.castRingHom ℂ)) (C y)).trans
      (add_le_add hxg ((jetMass_C _ n y).trans hy))
    have h2 := (jetMass_mul (by norm_num : (0:ℝ)<4) n ((squareHorizontal.map (Int.castRingHom ℂ))+C y) (squareRate.map (Int.castRingHom ℂ))).trans
      (mul_le_mul h1 hbg (jetMass_nonneg (by norm_num) _ _) (by positivity))
    linarith
theorem jetMass_pow {R U : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (n : ℕ) (F : ℂ⟦X⟧)
    (hF : jetMass R n F ≤ U) (j : ℕ) : jetMass R n (F^j) ≤ U^j := by
  induction j with
  | zero => simpa using jetMass_C R n 1
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (jetMass_mul hR _ _ _).trans
      (mul_le_mul ih hF (jetMass_nonneg hR.le _ _) (pow_nonneg (zero_le_one.trans hU) _))
theorem jetMass_coeff {R : ℝ} (hR : 0 < R) (F : ℂ⟦X⟧) (t : ℕ) :
    ‖coeff t F‖ ≤ R^t * jetMass R (t+1) F := by
  rw [mul_comm, ← div_le_iff₀ (pow_pos hR t)]
  exact single_le_sum (fun i _ ↦ div_nonneg (norm_nonneg (coeff i F)) (pow_nonneg hR.le i))
    (mem_range.mpr (Nat.lt_succ_self t))
theorem square_raw_arch (row : ℤ) (x y : ℂ) (M A : ℝ) (hA : 1 ≤ A)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) (hr : 2 * |(row : ℝ)| ≤ M) (i j t : ℕ) :
    ‖squareRawJet row x y i j t‖ ≤ 4^t * ((5/4)^i * ((M+4)*A)^j) := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (jetMass_mul (by norm_num : (0:ℝ)<4) _ _ _).trans
  exact mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
    (jetMass_pow (by norm_num) h1 _ _ (square_vertical_mass row x y M A hA hx hy hr _) j)
    (jetMass_nonneg (by norm_num) _ _) (by positivity)
theorem square_raw_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (e : K →+* L) (row : ℤ) (x y : K) (i j t : ℕ) :
    e (squareRawJet row x y i j t) = squareRawJet row (e x) (e y) i j t := by
  have vert : (squareVertical row x y).map e = squareVertical row (e x) (e y) := by
    ext n
    cases n with
    | zero => norm_num [squareVertical,map_ofNat]
    | succ n => simp [squareVertical]
  have hor : (squareHorizontal.map (Int.castRingHom K)).map e =
      squareHorizontal.map (Int.castRingHom L) := by ext n; simp
  simp only [squareRawJet,← coeff_map,map_mul,map_pow,vert,hor]
open NumberField in
theorem square_raw_finite {K : Type*} [Field K] [NumberField K] (v : FinitePlace K)
    (row : ℤ) (x y : K) (A : ℝ) (hA : 1 ≤ A) (hx : v x ≤ A) (hy : v y ≤ A)
    (i j b t : ℕ) (hj : j ≤ b) : v ((jetDen b t : K)*squareRawJet row x y i j t) ≤ A^b := by
  have ha := zero_le_one.trans hA
  have hc (l : ℕ) : v (((3 * max 1 l : ℕ) : K) * coeff l (squareVertical row x y)) ≤ A := by
    cases l with
    | zero =>
      have eq : (((3*max 1 0 : ℕ):K)*coeff 0 (squareVertical row x y)) =
          ((-6*row:ℤ):K)*x := by simp [squareVertical]; ring
      rw [eq,map_mul]
      exact (mul_le_mul (finite_integer v _) hx (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
    | succ n =>
      let u := coeff n (squareHorizontal*squareRate)
      let z := coeff n squareRate
      have eq : (((3*max 1 (n+1) : ℕ):K)*coeff (n+1) (squareVertical row x y)) =
          ((-3:ℤ):K)*((u:K)+y*(z:K)) := by
        simp [squareVertical,u,z]; field_simp; ring
      rw [eq,map_mul]
      have h2 : v (y*(z:K)) ≤ A := by
        rw [map_mul]; exact (mul_le_mul hy (finite_integer v _) (apply_nonneg v.val _)
            ha).trans_eq (mul_one _)
      have sum := (FinitePlace.add_le v (u:K) (y*(z:K))).trans (max_le ((finite_integer v
          u).trans hA) h2)
      exact (mul_le_mul (finite_integer v _) sum (apply_nonneg v.val _) zero_le_one).trans_eq
          (one_mul _)
  rw [squareRawJet,← map_pow,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply finitePlace_finset_sum_le v _ _ _ (pow_nonneg ha b)
  intro k _
  rw [coeff_map,mul_left_comm,map_mul]
  exact (mul_le_mul (finite_integer v _) (jetDen_power v _ A hA hc j b _ t hj (Nat.sub_le _ _))
    (apply_nonneg v.val _) zero_le_one).trans_eq (one_mul _)
open NumberField in
theorem square_column_height {K : Type*} [Field K] [NumberField K] (row : ℤ) (p : Fin 2 → K) (M : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (a b t : ℕ)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n) :
    absAffLogHeight (fun ij : Fin (a+1) × Fin (b+1) ↦
      squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤
        t*(Real.log 4+3*(1+Real.log b)) + a*Real.log (5/4) +
        b*(absAffLogHeight p + Real.log (3*(M+4))) := by
  let raw := fun ij : Fin (a+1) × Fin (b+1) ↦ squareRawJet row (p 0) (p 1) ij.1 ij.2 t
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hc : 1 ≤ (4:ℝ)^t*(5/4)^a*(M+4)^b := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ (by linarith))
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have bound := height_of_local_budgets raw p (jetDen b t) b _ (jetDen_pos b t) hc
  apply (bound ?_ ?_).trans
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
    linarith only [jetDen_log b t rs]
  · intro v ij
    let A := ⨆ k, v (affineLift p k)
    have hA : 1 ≤ A := one_le_iSup_affineLift v.val p
    change v (squareRawJet row (p 0) (p 1) ij.1 ij.2 t) ≤ _
    rw [← InfinitePlace.norm_embedding_eq,square_raw_map]
    apply (square_raw_arch row _ _ M A hA
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 0)
      (by rw [InfinitePlace.norm_embedding_eq]; exact apply_le_iSup_affineLift v.val p 1) hr _ _
          t).trans
    have h1 : 1 ≤ (M+4)*A := one_le_mul_of_one_le_of_one_le (by linarith) hA
    have hu := mul_le_mul (pow_le_pow_right₀ (by norm_num : 1 ≤ (5/4:ℝ)) (Nat.le_of_lt_succ
        ij.1.isLt))
      (pow_le_pow_right₀ h1 (Nat.le_of_lt_succ ij.2.isLt)) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (4:ℝ)^t)).trans_eq (by
      rw [mul_pow]; ring)
  · intro v ij
    exact square_raw_finite v row _ _ _ (one_le_iSup_affineLift v.val p)
        (apply_le_iSup_affineLift v.val p 0)
      (apply_le_iSup_affineLift v.val p 1) ij.1 ij.2 b t (Nat.le_of_lt_succ ij.2.isLt)
theorem square_vertical_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hr : 2 * |(row : ℝ)| ≤ M) (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (n : ℕ) :
    jetMass 4 n (squareVertical row x y - squareVertical row x' y') ≤ (M+4)*δ := by
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  cases n with
  | zero => simp only [jetMass, range_zero, map_sub, sum_empty, ge_iff_le]; positivity
  | succ n =>
    have deriv : PowerSeries.derivative _ (squareVertical row x y - squareVertical row x' y') = -(C (y-y')*(squareRate.map (Int.castRingHom ℂ)))
        := by
      rw [map_sub,square_primitive_ode,square_primitive_ode,map_sub]; ring
    have z : ‖coeff 0 (squareVertical row x y-squareVertical row x' y')‖ ≤ M*δ := by
      simp only [map_sub,squareVertical,coeff_mk, ← mul_sub,norm_mul,norm_neg]
      rw [Complex.norm_intCast]
      norm_num
      exact mul_le_mul hr dx (norm_nonneg _) hm
    have h := jetMass_primitive (by norm_num : (0:ℝ)<4) n (squareVertical row x y-squareVertical
        row x' y')
    rw [deriv,jetMass_neg,jetMass_C_mul] at h
    have hdv := mul_le_mul dy (square_horizontal_rate n).2 (jetMass_nonneg (by norm_num) _ _) hd
    linarith
theorem jetMass_pow_sub {R U δ : ℝ} (hR : 0 < R) (hU : 1 ≤ U) (hδ : 0 ≤ δ) (n : ℕ)
    (F G : ℂ⟦X⟧) (hf : jetMass R n F ≤ U) (hg : jetMass R n G ≤ U)
    (hd : jetMass R n (F - G) ≤ U * δ) (j : ℕ) :
    jetMass R n (F^j-G^j) ≤ j*U^j*δ := by
  induction j with
  | zero => simp [jetMass]
  | succ j ih =>
    rw [show F^(j+1)-G^(j+1) = (F^j-G^j)*F + G^j*(F-G) by ring]
    apply (jetMass_add hR _ _ _).trans
    apply (add_le_add ((jetMass_mul hR _ _ _).trans (mul_le_mul ih hf (jetMass_nonneg hR.le _ _)
        (by positivity)))
      ((jetMass_mul hR _ _ _).trans (mul_le_mul (jetMass_pow hR hU _ _ hg j) hd
        (jetMass_nonneg hR.le _ _) (by positivity)))).trans_eq
    push_cast; ring
theorem square_raw_error (row : ℤ) (x y x' y' : ℂ) (M δ : ℝ)
    (hx : ‖x‖ ≤ 4) (hy : ‖y‖ ≤ 4) (hx' : ‖x'‖ ≤ 4) (hy' : ‖y'‖ ≤ 4)
    (dx : ‖x - x'‖ ≤ δ) (dy : ‖y - y'‖ ≤ δ) (hr : 2 * |(row : ℝ)| ≤ M)
    (i j a b t : ℕ) (hi : i ≤ a) (hj : j ≤ b) :
    ‖squareRawJet row x y i j t - squareRawJet row x' y' i j t‖ ≤
      4^t * ((5/4)^a*b*(4*(M+4))^b)*δ := by
  let U := (M+4)*4
  have hm : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans hr
  have hd := (norm_nonneg _).trans dx
  have hU : 1 ≤ U := by dsimp [U]; linarith
  let n := t+1
  have m₁ := square_vertical_mass row x y M 4 (by norm_num) hx hy hr n
  have m₂ := square_vertical_mass row x' y' M 4 (by norm_num) hx' hy' hr n
  have diff := (square_vertical_error row x y x' y' M δ hr dx dy n).trans
    (mul_le_mul_of_nonneg_right (show M+4 ≤ U by dsimp [U]; linarith) hd)
  have power := jetMass_pow_sub (by norm_num : (0:ℝ)<4) hU hd n _ _ m₁ m₂ diff j
  have hb := (jetMass_mul (by norm_num : (0:ℝ)<4) n ((squareHorizontal.map (Int.castRingHom ℂ))^i) _).trans
    (mul_le_mul (jetMass_pow (by norm_num) (by norm_num) _ _ (square_horizontal_rate _).1 i)
      power (jetMass_nonneg (by norm_num) _ _) (by positivity))
  simp only [squareRawJet,← map_sub,← mul_sub]
  apply (jetMass_coeff (by norm_num : (0:ℝ)<4) _ t).trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (4:ℝ)^t)).trans
  rw [mul_comm 4 (M+4)]
  change _ ≤ 4^t*((5/4)^a*b*U^b)*δ
  calc
    _ = 4^t * ((5/4)^i*j*U^j)*δ := by ring
    _ ≤ _ := by gcongr; norm_num
theorem square_parameter_mass (H V : ℂ⟦X⟧) (hz : coeff 0 H = 0) (vz : coeff 0 V = 0)
    (eqH : PowerSeries.derivative _ H = C (4 * Complex.I) * V)
    (eqV : PowerSeries.derivative _ V = C (-Complex.I) * (C 1 + C 3 * H + C (3 / 2) * H ^ 2)) (n : ℕ) :
    jetMass 16 n H ≤ 1/8 ∧ jetMass 16 n V ≤ 1/8 := by
  induction n with
  | zero => norm_num [jetMass]
  | succ n ih =>
    have h := jetMass_primitive (by norm_num : (0:ℝ)<16) n H
    rw [hz,eqH,jetMass_C_mul] at h
    norm_num [norm_mul] at h
    have v := jetMass_primitive (by norm_num : (0:ℝ)<16) n V
    rw [vz,eqV,jetMass_C_mul] at v
    norm_num at v
    have ha := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1) (C 3*H)
    have hb := jetMass_add (by norm_num : (0:ℝ)<16) n (C 1 + C 3*H) (C (3/2)*H^2)
    rw [jetMass_C_mul] at ha hb
    have one := jetMass_C 16 n 1
    have hs := (jetMass_mul (by norm_num : (0:ℝ)<16) n H H).trans
      (mul_le_mul ih.1 ih.1 (jetMass_nonneg (by norm_num) _ _) (by norm_num))
    simp only [pow_two] at hb
    norm_num [norm_div] at one ha hb v
    simp only [pow_two] at v
    constructor <;> linarith [ih.1,ih.2]
theorem square_branch_unique {K : Type*} [Field K] [CharZero K] (T : K⟦X⟧)
    (hz : constantCoeff T = 0) (h : T * (1 - T) * (1 - 2 * T) = X ^ 2) :
    T = squareBranch.map (Int.castRingHom K) := by
  let U := squareBranch.map (Int.castRingHom K)
  have hu : constantCoeff U = 0 := by
    dsimp only [U]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        square_branch_origin, map_zero]
  have cubic := congrArg (PowerSeries.map (Int.castRingHom K)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at cubic
  change U*(1-U)*(1-2*U) = X^2 at cubic
  let d := 1-3*(T+U)+2*(T^2+T*U+U^2)
  have hd : (T-U)*d = 0 := by dsimp [d]; linear_combination h-cubic
  have nz : d ≠ 0 := by
    intro z
    have v := congrArg (constantCoeff (R:=K)) z
    simp [d,hz,hu] at v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right nz)
theorem square_distinct_rows {K : Type*} [Field K] [CharZero K] (x y : K) (hx : x ≠ 0) :
    Function.Injective (fun row : ℤ ↦ coeff 0 (squareVertical row x y)) := by
  intro row row' he
  simp only [squareVertical,coeff_mk] at he
  have h := mul_right_cancel₀ hx he
  have hi : (row:K) = row' := by linear_combination -(1/2:K) * h
  exact_mod_cast hi
end
end GammaMeasure
end
-- GammaFormalContact
section
namespace GammaMeasure.EllipticModel
open Polynomial
open scoped Differential
variable (L : PeriodPair)
abbrev Series := PowerSeries ℂ
abbrev CC := PowerSeries.C (R := ℂ)
def formalChart (x y : Series)
    (curve : y ^ 2 = x ^ 3 + CC (-L.g₂ / 4) * x + CC (-L.g₃ / 4)) : R L →ₐ[ℂ] Series :=
  AdjoinRoot.liftAlgHom (S := ℂ) (model L).polynomial (aeval x) y (by
    simp [model,WeierstrassCurve.Affine.polynomial,curve]
    ; simp [eval₂_pow,eval₂_C] )
private abbrev rateDifferential (r : Series) : Differential Series := by
  let : Algebra ℤ Series := Ring.toIntAlgebra Series
  exact ⟨Derivation.mk' (((r • PowerSeries.derivative (R := ℂ)).toAddMonoidHom).toIntLinearMap)
      (fun a b => (r • PowerSeries.derivative (R := ℂ)).leibniz a b)⟩
theorem chain_at_chart (φ : R L →ₐ[ℂ] Series) (x y r Z : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative _ x * r = 2 * y)
    (zd : PowerSeries.derivative _ Z * r = -x - CC α)
    (Q : Polynomial (Polynomial ℂ)) :
    ((leaf L Q α).map φ.toRingHom).eval Z =
      PowerSeries.derivative _ (((Q.map (coord L)).map φ.toRingHom).eval Z) * r := by
  let : Differential Series := rateDifferential r
  let p := (Q.map (coord L)).map φ.toRingHom
  have rate (s : Series) : s′ = PowerSeries.derivative _ s * r := by
    change r * PowerSeries.derivative _ s = _
    ring
  have Z' : Z′ = -x - CC α := (rate Z).trans zd
  have id (a : Polynomial ℂ) : (aeval x a)′ = (2*y) * aeval x a.derivative := by
    rw [rate,Derivation.comp_aeval_eq]
    change aeval x a.derivative * PowerSeries.derivative _ x * r = _
    rw [mul_assoc,xd,mul_comm]
  have eqn : (leaf L Q α).map φ.toRingHom = leafDeriv (-x-CC α) p := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,leaf_coeff,derivativeCoeff,map_add,map_mul,map_natCast,map_ofNat,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe,hx,hy,leafDeriv_coeff,p,id]
    simp
  rw [eqn,← rate]
  exact (Differential.deriv_aeval_eq_implicitDeriv Z (C (-x-CC α)) (by simpa using Z') p).symm
theorem contact_at_chart [hc7 : AnalyticData] (φ : R L →ₐ[ℂ] Series) (x y r : Series) (α : ℂ)
    (hx : ∀ p, φ (coord L p) = aeval x p) (hy : φ (ordinate L) = y)
    (xd : PowerSeries.derivative _ x * r = 2 * y) (u : R L) (hu : φ u = PowerSeries.X)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ i, (Q.coeff i).natDegree ≤ a)
    (Z : Fin M → Series) (e : Fin M → ℕ)
    (distinct : Function.Injective fun i => PowerSeries.constantCoeff (Z i))
    (zd : ∀ i, PowerSeries.derivative _ (Z i) * r = -x - CC α)
    (hit : ∀ i, PowerSeries.X ^ (e i) ∣ (((Q.map (coord L)).map φ.toRingHom).eval (Z i))) :
    ∑ i, e i ≤ 4*a*Q.natDegree+2*Q.natDegree+min M Q.natDegree := by
  apply elliptic_factor_contact (model L) φ u hu _ (leaf L Q α) a Q.natDegree M
    natDegree_map_le _ (fun i => by rw [coeff_map]; exact coord_pole L _ _ (ha i))
    (leaf_pole L Q α a · ha) (coordinate_resultant_ne L α Q irr hb) Z e (fun _ => r) distinct _ hit
    (fun i => chain_at_chart L φ x y r (Z i) α hx hy xd (zd i) Q)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp [leaf_coeff,derivativeCoeff,Q.coeff_eq_zero_of_natDegree_lt hn,
      Q.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < n+1 by omega)]
  · have ident : (PowerSeries.constantCoeff (R := ℂ)).comp (φ.toRingHom.comp (coord L)) =
        evalRingHom (PowerSeries.constantCoeff x) := by
      ext a
      · simp [hx]
      · simp [hx]
    rw [Polynomial.map_map,Polynomial.map_map]
    change Q.map (PowerSeries.constantCoeff.comp (φ.toRingHom.comp (coord L))) ≠ 0
    rw [ident]
    exact primitive_fibre_ne Q irr hb _
end GammaMeasure.EllipticModel
end
-- GammaChartContact
section
open PowerSeries Complex
namespace GammaMeasure.EllipticModel
private theorem chart_coord (L : PeriodPair) {x y : Series} (h) (p : Polynomial ℂ) :
    formalChart L x y h (coord L p) = Polynomial.aeval x p := by unfold formalChart coord; simp
private theorem chart_ordinate (L : PeriodPair) {x y : Series} (h) :
    formalChart L x y h (ordinate L) = y := by unfold formalChart ordinate; simp
theorem hex_factor_orders [hc7 : AnalyticData] (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂ (Polynomial.eval₂RingHom CC X)
      (CC I * hexVertical (rows j) ε β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.equianharmonic
  let B := hexKernel ℂ
  let A : Series := 1-CC 4*X^3
  let r := CC (I*ε)*A*B
  let y := CC (1/2)*r
  have H : A*B^2=1 := hex_kernel_square
  have const : CC (I*ε)^2 = -1 := by rw [← map_pow,mul_pow,I_sq,hε]; simp
  have half : (CC (1/2))^2 * 4 = 1 := by
    simpa only [map_mul,map_pow,map_ofNat,map_one] using
      congrArg CC (show (1/2:ℂ)^2*4=1 by norm_num)
  have hcurve : y^2 = X^3+CC (-L.g₂/4)*X+CC (-L.g₃/4) := by
    dsimp only [L]
    simp only [CM.hex_invariants.1,CM.hex_invariants.2,neg_zero,zero_div,map_zero,zero_mul,add_zero]
    change (CC (1/2)*(CC (I*ε)*A*B))^2 = _
    rw [mul_pow,mul_pow,mul_pow,const]
    have hc : CC (-1/4) = -(CC (1/2)^2) := by rw [← map_pow,← map_neg]; congr 1; norm_num
    rw [hc]
    dsimp only [A] at H ⊢
    simp only [map_ofNat] at H ⊢
    linear_combination -(CC (1/2))^2*(1-4*X^3)*H + X^3 * half
  let φ := formalChart L X y hcurve
  have φx := chart_coord L hcurve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC X) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * hexVertical (rows i) ε β α
  apply contact_at_chart L φ X y r α φx (chart_ordinate L hcurve) _ (coord L Polynomial.X)
    (by rw [φx,Polynomial.aeval_X]) Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply hex_distinct_rows ε β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    change PowerSeries.derivative _ (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,hex_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (CC (I*ε)*A*B) = _
    rw [map_mul]
    have K : (CC I)^2 * (CC ε)^2 = -1 := by rw [← map_pow,← map_pow,I_sq,hε]; simp
    linear_combination (X+CC α)*A*B^2*K - (X+CC α)*H
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i
  · rw [derivative_X,one_mul]
    change r = 2*(CC (1/2)*r)
    rw [← mul_assoc,show (2:Series)*CC (1/2)=1 from by
      simpa only [map_mul,map_ofNat,map_one] using congrArg CC (show (2:ℂ)*(1/2)=1 by
        norm_num),one_mul]
theorem square_factor_orders [hc7 : AnalyticData] (α β : ℂ) (hβ : β ≠ 0)
    (Q : Polynomial (Polynomial ℂ)) (irr : Irreducible Q) (hb : Q.natDegree ≠ 0)
    (a M : ℕ) (ha : ∀ j, (Q.coeff j).natDegree ≤ a) (rows : Fin M → ℤ)
    (hr : Function.Injective rows) (e : Fin M → ℕ)
    (hit : ∀ j, X ^ (e j) ∣ Q.eval₂
      (Polynomial.eval₂RingHom CC (squareHorizontal.map (Int.castRingHom ℂ)))
      (CC I * squareVertical (rows j) β α)) :
    ∑ j, e j ≤ 4*a*Q.natDegree + 2*Q.natDegree + min M Q.natDegree := by
  let L := CM.lemniscatic
  let T := squareBranch.map (Int.castRingHom ℂ)
  let x := squareHorizontal.map (Int.castRingHom ℂ)
  let y : Series := 2 * CC I * X
  let J : Series := 1-6*T+6*T^2
  let r := -CC I * J
  have hi : (CC I)^2 = -1 := by rw [← map_pow,I_sq]; simp
  have H := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_branch_cubic
  simp only [map_mul,map_one,map_sub,map_ofNat,map_pow,map_X] at H
  change T*(1-T)*(1-2*T) = X^2 at H
  have hx : x=1-2*T := by simp only [x,T,squareHorizontal,map_sub,map_one,map_mul,map_ofNat]
  have curve : y^2=x^3+CC (-L.g₂/4)*x+CC (-L.g₃/4) := by
    dsimp only [L]
    rw [CM.square_invariants.1,CM.square_invariants.2,hx]
    norm_num
    dsimp only [y]
    linear_combination 4*H+4*X^2*hi
  let φ := formalChart L x y curve
  have φx := chart_coord L curve
  have mapped : (Q.map (coord L)).map φ.toRingHom = Q.map (Polynomial.eval₂RingHom CC x) := by
    rw [Polynomial.map_map]; congr 1
    exact RingHom.ext φx
  let Z (i : Fin M) := CC I * squareVertical (rows i) β α
  let u := coord L (Polynomial.C (1/(2*I))) * ordinate L
  have param : φ u = X := by
    simp only [φ, u, map_mul, chart_coord, chart_ordinate, Polynomial.aeval_C,
        PowerSeries.algebraMap_apply, y]
    have h : CC (1/(2*I))*2*CC I=1 := by
      simpa only [map_mul,map_ofNat,map_one] using
        congrArg CC (show 1/(2*I)*2*I=1 by field_simp)
    linear_combination X*h
  have xd : PowerSeries.derivative _ x*r=2*y := by
    have H' := congrArg (PowerSeries.derivative (R:=ℂ)) H
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, zero_sub,
        neg_add_rev, mul_neg, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one,
        derivative_X, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at H'
    rw [hx]
    simp only [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, zero_sub,
        neg_add_rev, neg_mul, mul_neg, r, J, y]
    have h₂ : PowerSeries.derivative _ (2:Series) = 0 := by simpa only [map_ofNat] using (derivative_C :
        PowerSeries.derivative _ (PowerSeries.C (2:ℂ)) = 0)
    rw [h₂] at H' ⊢
    linear_combination 2*CC I * H'
  apply contact_at_chart L φ x y r α φx (chart_ordinate L curve) xd u param Q irr hb a M ha Z e
  · intro i j he
    apply hr
    apply square_distinct_rows β α hβ
    simpa [Z,coeff_zero_eq_constantCoeff] using he
  · intro i
    have inv := congrArg (PowerSeries.map (Int.castRingHom ℂ)) square_rate_inverse
    simp only [squareJacobian,map_pow,map_add,map_sub,map_mul,map_one,map_ofNat] at inv
    change J * squareRate.map (Int.castRingHom ℂ)=1 at inv
    change PowerSeries.derivative _ (CC I * _) * _ = _
    rw [Derivation.leibniz,derivative_C,square_primitive_ode]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change _ * (-CC I*J) = -x-CC α
    linear_combination (x+CC α)*J*(squareRate.map (Int.castRingHom ℂ))*hi -
      (x+CC α)*inv
  · intro i
    rw [mapped,Polynomial.eval_map]
    exact hit i
end GammaMeasure.EllipticModel
end
-- GammaFullContact
section
namespace GammaMeasure
open Polynomial
abbrev BiPoly := Polynomial (Polynomial ℂ)
theorem swap_coefficients (Q : BiPoly) (i j : ℕ) :
    ((Bivariate.swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [map_add,ha,hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add] using congrArg₂ (·+·) ha hb
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hn : n=i <;> by_cases hm : m=j <;> simp [coeff_monomial,hn,hm]
theorem horizontal_degree (Q : BiPoly) (a : ℕ) :
    (Bivariate.swap Q).natDegree ≤ a ↔ ∀ i, (Q.coeff i).natDegree ≤ a := by
  constructor
  · intro h i
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [← swap_coefficients,natDegree_le_iff_coeff_eq_zero.mp h n hn,coeff_zero]
  · intro h
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    apply Polynomial.ext
    intro i
    rw [swap_coefficients,coeff_zero,natDegree_le_iff_coeff_eq_zero.mp (h i) n hn]
theorem finite_contact {M K : ℕ} (f : Fin M → PowerSeries ℂ)
    (h : ∀ e : Fin M → ℕ, (∀ i, PowerSeries.X^(e i) ∣ f i) → ∑ i, e i ≤ K) :
    (∀ i, f i ≠ 0) ∧ ∑ i, (f i).order.toNat ≤ K := by
  constructor
  · intro i hi
    let e (j : Fin M) := if i=j then K+1 else 0
    have he (j : Fin M) : PowerSeries.X^(e j) ∣ f j := by
      by_cases hj : i=j
      · subst j
        simp [e,hi]
      · simp [e,hj]
    have bound := h e he
    simp [e] at bound
  · exact h _ fun i => PowerSeries.X_pow_order_dvd
theorem product_contact {M b : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (hp : P ≠ 0) (hy : P.natDegree ≤ b) :
    (∀ i, E i P ≠ 0) ∧ ∑ i, (E i P).order.toNat ≤
      4*b*(Bivariate.swap P).natDegree + 3*P.natDegree := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hp rfl).elim
  | unit P u =>
    refine ⟨fun i => (u.map (E i)).ne_zero,?_⟩
    simp [PowerSeries.order_zero_of_unit (u.map (E _))]
  | mul P Q hp₀ hq ih =>
    rw [Polynomial.natDegree_mul hq.ne_zero hp₀] at hy
    obtain ⟨pn,pb⟩ := ih hp₀ (by omega)
    obtain ⟨qn,qb⟩ := fac Q hq (by omega)
    refine ⟨fun i => by rw [map_mul]; exact mul_ne_zero (qn i) (pn i),?_⟩
    simp only [map_mul,PowerSeries.order_mul,Polynomial.natDegree_mul hq.ne_zero hp₀,
      Polynomial.natDegree_mul (fun h => hq.ne_zero (Bivariate.swap.injective (h.trans (map_zero
          _).symm)))
        (fun h => hp₀ (Bivariate.swap.injective (h.trans (map_zero _).symm)))]
    simp only [ENat.toNat_add (PowerSeries.order_eq_top.not.mpr (qn _))
      (PowerSeries.order_eq_top.not.mpr (pn _)),Finset.sum_add_distrib]
    nlinarith
theorem polynomial_rank_test {M a b T : ℕ} (E : Fin M → BiPoly →+* PowerSeries ℂ)
    (fac : ∀ Q : BiPoly, Irreducible Q → Q.natDegree ≤ b →
      (∀ i, E i Q ≠ 0) ∧ ∑ i, (E i Q).order.toNat ≤
        4*b*(Bivariate.swap Q).natDegree + 3*Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T) (jets : ∀ i, PowerSeries.X^T ∣ E i P) : P = 0 := by
  by_contra hn
  obtain ⟨nz,budget⟩ := product_contact E fac P hn byDeg
  have lower (i : Fin M) : T ≤ (E i P).order.toNat := by
    have ho := PowerSeries.nat_le_order _ T (PowerSeries.X_pow_dvd_iff.mp (jets i))
    rw [← ENat.natCast_toNat_eq_self.mpr (PowerSeries.order_eq_top.not.mpr (nz i))] at ho
    exact_mod_cast ho
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have hh := (horizontal_degree P a).mpr ax
  nlinarith [Nat.mul_le_mul_left (4*b) hh]
open PowerSeries in
theorem chart_kernel {M a b T ν : ℕ} (x : ℂ⟦X⟧) (z : Fin M → ℂ⟦X⟧) (u : ℂ)
    (hx : constantCoeff x = u) (hν : (x - PowerSeries.C u).order = ν)
    (horizontal : ν * M ≤ 4 * b)
    (factor : ∀ (Q : BiPoly), Irreducible Q → Q.natDegree ≠ 0 → ∀ e : Fin M → ℕ,
      (∀ i, PowerSeries.X^(e i) ∣ Q.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) →
        ∑ i, e i ≤ 4*(Bivariate.swap Q).natDegree*Q.natDegree + 2*Q.natDegree + min M Q.natDegree)
    (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a) (byDeg : P.natDegree ≤ b)
    (cutoff : 4*a*b+3*b < M*T)
    (jets : ∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (z i)) : P = 0 := by
  let E (i : Fin M) := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom PowerSeries.C x) (z i)
  apply polynomial_rank_test E _ P ax byDeg cutoff jets
  intro Q irr hQ
  by_cases ho : Q.natDegree=0
  · obtain ⟨p,hp⟩ : ∃ p : Polynomial ℂ, Q = Polynomial.C p := ⟨_,eq_C_of_natDegree_eq_zero ho⟩
    have pn : p ≠ 0 := by intro hh; exact irr.ne_zero (by simp [hp,hh])
    have ord (i : Fin M) : (E i Q).order = (p.rootMultiplicity u * ν : ℕ) := by
      rw [hp]; change (Polynomial.eval₂ (eval₂RingHom PowerSeries.C x) (z i) (Polynomial.C
          p)).order = _
      rw [Polynomial.eval₂_C]
      exact horizontal_contact x u ν hx hν p pn
    refine ⟨fun i h => ?_,?_⟩
    · have hh := ord i
      rw [h,PowerSeries.order_zero] at hh
      exact (ENat.natCast_ne_top _ hh.symm).elim
    simp_rw [ord]
    simp only [ENat.toNat_natCast,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ho,mul_zero,add_zero]
    rw [hp,Bivariate.swap_C,Polynomial.natDegree_map_eq_of_injective
        (Polynomial.C_injective (R:=ℂ))]
    have hm : p.rootMultiplicity u ≤ p.natDegree := by
      simpa using Polynomial.natDegree_le_of_dvd ((p.pow_rootMultiplicity_dvd u)) pn
    calc M*(p.rootMultiplicity u*ν) = (ν*M)*p.rootMultiplicity u := by ring
         _ ≤ _ := Nat.mul_le_mul horizontal hm
  · apply finite_contact (fun i => E i Q)
    intro e he
    have v := factor Q irr ho e he
    have deg := Nat.mul_le_mul_left (4*(Bivariate.swap Q).natDegree) hQ
    nlinarith [min_le_right M Q.natDegree]
open PowerSeries in
theorem hex_kernel_trivial [hc7 : AnalyticData] {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β ε : ℂ) (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C PowerSeries.X)
        (PowerSeries.C Complex.I * hexVertical (rows i) ε β α)) : P = 0 := by
  apply chart_kernel (ν:=1) _ _ 0 (by simp) (by simp) (by omega) _ P ax byDeg cutoff jets
  intro Q ir hb e he
  exact EllipticModel.hex_factor_orders α β ε hε hβ Q ir hb _ M
    ((horizontal_degree Q _).mp le_rfl) rows hr e he
open PowerSeries in
theorem square_kernel_trivial [hc7 : AnalyticData] {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows)
    (α β : ℂ) (hβ : β ≠ 0) (hm : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (P : BiPoly) (ax : ∀ i, (P.coeff i).natDegree ≤ a)
    (byDeg : P.natDegree ≤ b) (jets : ∀ i, PowerSeries.X ^ T ∣
      P.eval₂ (eval₂RingHom PowerSeries.C (squareHorizontal.map (Int.castRingHom ℂ)))
        (PowerSeries.C Complex.I * squareVertical (rows i) β α)) : P = 0 := by
  let F := PowerSeries.map (Int.castRingHom ℂ)
  let V := F squareBranch
  have h₀ : constantCoeff V=0 := by
    change PowerSeries.constantCoeff (PowerSeries.map _ squareBranch)=0
    rw [← coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply,
      square_branch_origin,map_zero]
  have curve := congrArg F square_branch_cubic
  simp only [map_mul,map_pow,map_one,map_sub,map_ofNat] at curve
  rw [show F PowerSeries.X = PowerSeries.X from PowerSeries.map_X _] at curve
  change V*(1-V)*(1-2*V)=PowerSeries.X^2 at curve
  have ord (s : ℂ⟦X⟧) (h : constantCoeff s≠0) : s.order=0 :=
    order_zero_of_unit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
  have hv := congrArg PowerSeries.order curve
  rw [order_mul,order_mul,ord (1-V) (by simp [h₀]),ord (1-2*V) (by simp [h₀]),
    add_zero,add_zero,order_X_pow] at hv
  have hX : F squareHorizontal = 1 - 2 * V := by
    simp only [F, V, squareHorizontal, map_sub, map_mul, map_ofNat, map_one]
  apply chart_kernel (ν:=2) (F squareHorizontal) _ 1 (by simp [hX,h₀]) _ (by omega) _ P ax byDeg
      cutoff jets
  · rw [hX,map_one,show 1-2*V-1=(-2)*V by ring,order_mul,ord (-2) (by
      simp only [map_neg,map_ofNat]; norm_num),zero_add]
    exact hv
  · intro Q ir hb e he
    exact EllipticModel.square_factor_orders α β hβ Q ir hb _ M
      ((horizontal_degree Q _).mp le_rfl) rows hr e he
end GammaMeasure
end
-- GammaRawRank
section
namespace GammaMeasure
open Polynomial PowerSeries Finset
abbrev JetBox (a b : ℕ) := Fin (a+1) × Fin (b+1)
def boxPolynomial {a b : ℕ} (c : JetBox a b → ℂ) : BiPoly :=
  ∑ k, Polynomial.monomial k.2.val (Polynomial.monomial k.1.val (c k / Complex.I^k.2.val))
private theorem box_degree {a b : ℕ} (c : JetBox a b → ℂ) :
    (∀ n, ((boxPolynomial c).coeff n).natDegree ≤ a) ∧ (boxPolynomial c).natDegree ≤ b := by
  constructor
  · intro n
    rw [boxPolynomial,finsetSum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro k _
    rw [Polynomial.coeff_monomial]
    split
    · exact (natDegree_monomial_le _).trans (by omega)
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_monomial_le _).trans (by omega)
private theorem box_inj {a b : ℕ} (c : JetBox a b → ℂ) (hp : boxPolynomial c = 0) : c=0 := by
  funext k
  have h := congrArg (fun q : BiPoly => (q.coeff k.2.val).coeff k.1.val) hp
  simp only [boxPolynomial,finsetSum_coeff,Polynomial.coeff_zero] at h
  rw [Finset.sum_eq_single k] at h
  · simpa only [Polynomial.coeff_monomial_same,div_eq_zero_iff,pow_eq_zero_iff',
      Complex.I_ne_zero,false_and,or_false,Pi.zero_apply] using h
  · intro l _ hne
    by_cases h₂ : l.2=k.2
    · have h₁ : l.1≠k.1 := fun he => hne (Prod.ext he h₂)
      simp only [Polynomial.coeff_monomial,Fin.val_inj,h₂,ite_true,h₁,ite_false]
    · simp only [Polynomial.coeff_monomial,Fin.val_inj,h₂,ite_false,Polynomial.coeff_zero]
  · simp
private theorem box_eval {a b : ℕ} (c : JetBox a b → ℂ) (x z : PowerSeries ℂ) :
    (boxPolynomial c).eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*z) =
      ∑ k, PowerSeries.C (c k)*x^k.1.val*z^k.2.val := by
  change eval₂RingHom _ _ _ = _
  rw [boxPolynomial,map_sum]
  apply sum_congr rfl
  intro k _
  change (Polynomial.monomial k.2.val _).eval₂ _ _ = _
  rw [eval₂_monomial]
  change (Polynomial.monomial k.1.val _).eval₂ PowerSeries.C x * _ = _
  rw [eval₂_monomial,mul_pow]
  have hc : PowerSeries.C (c k / Complex.I^k.2.val) * PowerSeries.C Complex.I^k.2.val =
      PowerSeries.C (c k) := by
    rw [← map_pow,← map_mul,div_mul_cancel₀ _ (pow_ne_zero _ Complex.I_ne_zero)]
  linear_combination (x^k.1.val*z^k.2.val)*hc
theorem raw_matrix_rank {a b M T : ℕ} {K : Type*} [Field K] (emb : K →+* ℂ)
    (x : PowerSeries ℂ) (Z : Fin M → PowerSeries ℂ)
    (mat : Matrix (Fin M × Fin T) (JetBox a b) K)
    (entries : ∀ j k, emb (mat j k) = PowerSeries.coeff j.2 (x ^ k.1.val * (Z j.1) ^ k.2.val))
    (kernel : ∀ P : BiPoly, (∀ i, (P.coeff i).natDegree ≤ a) → P.natDegree ≤ b →
      (∀ i, PowerSeries.X^T ∣ P.eval₂ (eval₂RingHom PowerSeries.C x) (PowerSeries.C Complex.I*Z
          i)) → P=0) :
    mat.rank = (a+1)*(b+1) := by
  classical
  have ker : LinearMap.ker mat.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    let C' (i : JetBox a b) := emb (c i)
    obtain ⟨hx,hy⟩ := box_degree C'
    have allZero := kernel (boxPolynomial C') hx hy (by
      intro i
      rw [box_eval,PowerSeries.X_pow_dvd_iff]
      intro n hn
      obtain h := congrArg emb (congrFun hc (i,⟨n,hn⟩))
      change emb (∑ j, mat (i,⟨n,hn⟩) j*c j)=emb 0 at h
      simp only [map_sum,map_mul,map_zero,entries] at h
      simp only [map_sum]
      convert h using 1
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,PowerSeries.coeff_C_mul,mul_comm])
    have hz := box_inj C' allZero
    funext i
    exact emb.injective ((congrFun hz i).trans emb.map_zero.symm)
  have h := mat.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  simpa [Matrix.rank,Module.finrank_fintype_fun_eq_card,JetBox] using h
theorem square_raw_rank [hc7 : AnalyticData] {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β : K) (hβ : β ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      squareRawJet (rows j.1) β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb (squareHorizontal.map (Int.castRingHom ℂ))
    (fun i => squareVertical (rows i) (emb β) (emb α)) _
    (fun j k => square_raw_map emb (rows j.1) β α k.1 k.2 j.2)
    (fun P => square_kernel_trivial rows hr _ _ ((map_ne_zero emb).mpr hβ) hm cutoff P)
theorem hex_raw_rank [hc7 : AnalyticData] {K : Type*} [Field K] [CharZero K] (emb : K →+* ℂ)
    {a b M T : ℕ} (rows : Fin M → ℤ) (hr : Function.Injective rows) (α β ε : K)
    (hε : ε ^ 2 = 1) (hβ : β ≠ 0) (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (Matrix.of (fun (j : Fin M × Fin T) (k : JetBox a b) =>
      hexRawJet (rows j.1) ε β α k.1 k.2 j.2)).rank = (a+1)*(b+1) :=
  raw_matrix_rank emb PowerSeries.X
    (fun i => hexVertical (rows i) (emb ε) (emb β) (emb α)) _
    (fun j k => hex_raw_map emb (rows j.1) ε β α k.1 k.2 j.2)
    (fun P => hex_kernel_trivial rows hr (emb α) (emb β) (emb ε) (by rw [← map_pow,hε,map_one])
      ((map_ne_zero emb).mpr hβ) hm cutoff P)
end GammaMeasure
end
-- GammaRowDimensions
section
namespace GammaMeasure
def initialOrder (τ H : ℝ) : ℕ := ⌈τ*H⌉₊
def horizontalDegree (R : ℝ) (M b t : ℕ) : ℕ := ⌈R*M*t/(b+1)⌉₊
def finalOrder (M a b : ℕ) : ℕ := (4*a*b+3*b)/M+1
theorem row_rank_cutoff {M : ℕ} (hM : 0 < M) (a b : ℕ) :
    4*a*b+3*b < M*finalOrder M a b := by
  have h := Nat.mod_lt (4*a*b+3*b) hM
  have id := Nat.div_add_mod (4*a*b+3*b) M
  unfold finalOrder; rw [Nat.mul_add,Nat.mul_one]; omega
theorem row_capacity (R : ℝ) (M b t : ℕ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) (ht : 0 < t) :
    let a := horizontalDegree R M b t
    R*M*t < ((a+1)*(b+1):ℕ) ∧ M*t < (a+1)*(b+1) ∧ t < finalOrder M a b := by
  intro a
  have hb : 0 < (b:ℝ)+1 := by positivity
  have ca := (div_le_iff₀ hb).mp (Nat.le_ceil (R*M*t/(b+1)))
  change R*M*t ≤ (a:ℝ)*(b+1) at ca
  have mt : (M:ℝ)*t < R*M*t := by
    nlinarith [mul_pos (sub_pos.mpr hR) (mul_pos (Nat.cast_pos.mpr hM) (Nat.cast_pos.mpr ht))]
  have cap : R*M*t < ((a+1)*(b+1):ℕ) := by push_cast; nlinarith
  refine ⟨cap,?_,?_⟩
  · exact_mod_cast (mt.trans cap : (M:ℝ)*t < ((a+1)*(b+1):ℕ))
  · have lb : 1≤b := hM.trans_le hm
    have upper : M*t ≤ a*(b+1) := by exact_mod_cast (mt.le.trans ca)
    have f := row_rank_cutoff hM a b
    have : a*(b+1) ≤ 4*a*b+3*b := by nlinarith [Nat.mul_le_mul_left a lb]
    exact (Nat.mul_lt_mul_left hM).mp (upper.trans_lt (this.trans_lt f))
theorem row_rounding (H H₀ τ R : ℝ) (M b : ℕ)
    (h₀ : 0 < H₀) (hh : H₀ ≤ H) (hτ : 0 < τ) (hR : 1 < R) (hM : 0 < M) (hm : M ≤ b) :
    let t := initialOrder τ H
    let a := horizontalDegree R M b t
    let T := finalOrder M a b
    let Tmin := τ*H₀
    let abar := R*M/(b+1)+1/Tmin
    Tmin ≤ t ∧ (t:ℝ) ≤ (τ+1/H₀)*H ∧ (a:ℝ) ≤ abar*t ∧
      (T:ℝ) ≤ ((4*abar*b+3*b/Tmin)/M+1/Tmin)*t ∧
      ((M*t:ℕ):ℝ)/(((a+1)*(b+1):ℕ)-(M*t:ℕ):ℝ) ≤ 1/(R-1) := by
  intro t a T Tmin abar
  have hp := h₀.trans_le hh
  have tpos : 0<Tmin := mul_pos hτ h₀
  have th : τ*H≤(t:ℝ) := Nat.le_ceil _
  have tl : Tmin ≤ t := (mul_le_mul_of_nonneg_left hh hτ.le).trans th
  have tu : (t:ℝ) < τ*H+1 := Nat.ceil_lt_add_one (mul_nonneg hτ.le hp.le)
  have hra : 0≤R := le_trans zero_le_one hR.le
  have av := Nat.ceil_lt_add_one (show 0≤R*M*t/(b+1) by positivity)
  change (a:ℝ)<R*M*t/(b+1)+1 at av
  have one : 1 ≤ 1/Tmin*t := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ tpos).mpr (by linarith)
  have af : (a:ℝ)≤abar*t := by
    dsimp only [abar]; rw [add_mul]; linarith only [av,one,show R*M*t/(b+1)=R*M/(b+1)*t by ring]
  have mpos : 0<(M:ℝ) := by exact_mod_cast hM
  have hti : 0<t := by exact_mod_cast tpos.trans_le tl
  obtain ⟨cap,cap',_⟩ := row_capacity R M b t hR hM hm hti
  change R*M*t < ((a+1)*(b+1):ℕ) at cap
  change M*t < (a+1)*(b+1) at cap'
  refine ⟨tl,?_,af,?_,?_⟩
  · rw [add_mul,div_mul_eq_mul_div]
    linarith only [tu,show 1≤1*H/H₀ by rw [one_mul]; exact (one_le_div h₀).mpr hh]
  · have de := Nat.div_mul_le_self (4*a*b+3*b) M
    have dreal : ((T:ℝ)-1)*M ≤ 4*(a:ℝ)*b+3*b := by
      dsimp only [T,finalOrder]; push_cast; simp only [add_sub_cancel_right]; exact_mod_cast de
    have bpos : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
    have x := mul_le_mul_of_nonneg_right af (mul_nonneg (by norm_num : (0:ℝ)≤4) bpos)
    have y := mul_le_mul_of_nonneg_right one (mul_nonneg (by norm_num : (0:ℝ)≤3) bpos)
    rw [add_mul,div_mul_eq_mul_div]
    apply (mul_le_mul_iff_left₀ mpos).mp
    rw [add_mul,div_mul_cancel₀ _ mpos.ne']
    nlinarith [mul_le_mul_of_nonneg_right one mpos.le,
      show 3*(b:ℝ)/Tmin*t=1/Tmin*t*(3*b) by ring]
  · have dc : (0:ℝ) < ((a+1)*(b+1):ℕ) - ((M*t:ℕ):ℝ) := by
      exact_mod_cast (sub_pos.mpr (show ((M*t:ℕ):ℤ) < ((a+1)*(b+1):ℕ) by exact_mod_cast cap'))
    rw [div_le_div_iff₀ dc (sub_pos.mpr hR),one_mul]
    push_cast at *; nlinarith only [cap]
end GammaMeasure
end
-- GammaPivotJets
section
namespace GammaMeasure
open Finset Submodule
def embeddedJet {K : Type*} [Field K] {L : ℕ} (φ : K →+* ℂ) :
    (Fin L → K) →ₛₗ[φ] EuclideanSpace ℂ (Fin L) where
  toFun v := WithLp.toLp 2 (fun i => φ (v i))
  map_add' a b := by ext i; exact map_add φ _ _
  map_smul' a b := by ext i; exact map_mul φ _ _
theorem ordered_embedded_minor {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (full : A.rank = L) :
    ∃ e : Fin L ↪o Fin N,
      (A.submatrix id e).det ≠ 0 ∧
      ∀ (q : ℕ) (i : Fin N), i.val < q →
        embeddedJet φ (A.col i) ∈ span ℂ
          ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}) := by
  classical
  have allCols : span K (Set.range A.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank_eq_finrank_span_cols] using full
  have pivot := ordered_jet_basis A.col allCols
  rw [show Module.finrank K (Fin L → K) = L by simp] at pivot
  obtain ⟨e,b,basis,prefixes⟩ := pivot
  refine ⟨e,?_,?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_col
    convert! b.linearIndependent using 1
    exact funext (fun j => (basis j).symm)
  · intro q i hq
    let S := span ℂ ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q})
    change A.col i ∈ S.comap (embeddedJet φ)
    have inc : span K (A.col '' {u : Fin N | u.val < q}) ≤ S.comap (embeddedJet φ) := by
      rw [← prefixes q]
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨⟨j,rfl⟩,hj⟩,rfl⟩
      exact subset_span ⟨j,hj,rfl⟩
    exact inc (subset_span ⟨i,hq,rfl⟩)
theorem pivot_prefix_sum {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (v : EuclideanSpace ℂ (Fin L))
    (hv : v ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j})) :
    ∃ c : Fin L → ℂ, ∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i)) = v := by
  apply (Submodule.mem_span_image_finset_iff_exists_fun' ..).mp
  refine (Submodule.span_le.mpr ?_ : span ℂ _ ≤ span ℂ _) hv
  rintro _ ⟨i,hi,rfl⟩
  have h := prefixes (e j).val i hi
  simpa [Set.Iio_def] using h
theorem pivot_initial_card {L N : ℕ} (e : Fin L ↪o Fin N) (cut : ℕ) :
    (univ.filter (fun j => (e j).val < cut)).card ≤ cut := by
  classical
  let S := univ.filter (fun j => (e j).val < cut)
  let f (j : S) : Fin cut := ⟨e j.val, (mem_filter.mp j.prop).2⟩
  have inj : Function.Injective f := by
    intro a b eqn
    apply Subtype.ext
    apply e.injective
    exact Fin.ext (congrArg (fun k : Fin cut => k.val) eqn)
  change S.card ≤ cut
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f inj
theorem lower_order_before {M T : ℕ} (r r' : Fin M) {l t : Fin T} (h : l < t) :
    finProdFinEquiv (l,r) < finProdFinEquiv (t,r') := by
  change r.val + M*l.val < r'.val + M*t.val
  have step := Nat.mul_le_mul_left M (show l.val+1 ≤ t.val from h)
  rw [Nat.mul_add,Nat.mul_one] at step
  omega
theorem embedded_jet_error {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (raw : ℕ → Fin N) (weight : ℕ → ℂ)
    (t : ℕ) (v : EuclideanSpace ℂ (Fin L)) {B : ℝ} (hB : 0 ≤ B)
    (entry : ∀ i, ‖v i - ∑ l ∈ range (t + 1), weight l * φ (A i (raw l))‖ ≤ B) :
    ‖v - ∑ l ∈ range (t+1), weight l • embeddedJet φ (A.col (raw l))‖ ≤ Real.sqrt L * B := by
  apply (euclidean_norm_of_component_bounds _ hB ?_).trans_eq (by simp)
  intro i
  change ‖EuclideanSpace.projₗ i (v - _)‖ ≤ B
  simp only [map_sub,map_sum,map_smul]
  exact entry i
theorem initial_jet_representation {L N : ℕ} (f : Fin N → EuclideanSpace ℂ (Fin L))
    (e : Fin L ↪o Fin N) (cut t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ)
    (prefixes : ∀ i : Fin N, i.val < cut → f i ∈ span ℂ
      ((f ∘ e) '' {j | (e j).val < cut})) (lower : ∀ l ≤ t, (idx l).val < cut)
    (v : EuclideanSpace ℂ (Fin L)) {B : ℝ}
    (err : ‖v - ∑ l ∈ range (t+1), weight l • f (idx l)‖ ≤ B) :
    ∃ w ∈ span ℂ ((f ∘ e) '' {j | (e j).val < cut}), ‖v-w‖ ≤ B := by
  refine ⟨_,Submodule.sum_mem _ ?_,err⟩
  exact fun l hl => Submodule.smul_mem _ _ (prefixes _ (lower _ (by simpa using hl)))
theorem late_jet_representation {K : Type*} [Field K] {L N : ℕ}
    (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K) (e : Fin L ↪o Fin N)
    (prefixes : ∀ (q : ℕ) (i : Fin N), i.val < q →
      embeddedJet φ (A.col i) ∈ span ℂ
        ((fun j => embeddedJet φ (A.col (e j))) '' {j | (e j).val < q}))
    (j : Fin L) (t : ℕ) (idx : ℕ → Fin N) (weight : ℕ → ℂ) (v : EuclideanSpace ℂ (Fin L))
    {B : ℝ} (pivot : idx t = e j) (lower : ∀ l < t, idx l < e j)
    (err : ‖v - ∑ l ∈ range (t + 1), weight l • embeddedJet φ (A.col (idx l))‖ ≤ B) :
    ∃ c : Fin L → ℂ, ∃ residual : EuclideanSpace ℂ (Fin L), ‖residual‖ ≤ B ∧
      v = (∑ i ∈ Iio j, c i • embeddedJet φ (A.col (e i))) +
        weight t • embeddedJet φ (A.col (e j)) + residual := by
  let w := ∑ l ∈ range t, weight l • embeddedJet φ (A.col (idx l))
  have hw : w ∈ span ℂ ((fun i => embeddedJet φ (A.col i)) '' {i | i < e j}) := by
    apply Submodule.sum_mem
    exact fun l hl => Submodule.smul_mem _ _ (subset_span ⟨_,lower _ (mem_range.mp hl),rfl⟩)
  obtain ⟨c,dec⟩ := pivot_prefix_sum φ A e prefixes j w hw
  refine ⟨c,_,err,?_⟩
  rw [dec,Finset.sum_range_succ,pivot]
  abel
def jetMatrixByOrder {K : Type*} {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  A.transpose.submatrix finProdFinEquiv.symm (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
theorem jetMatrixByOrder_rank {K : Type*} [Field K] {a b M T : ℕ}
    (A : Matrix (Fin M × Fin T) (JetBox a b) K) :
    (jetMatrixByOrder A).rank = A.rank := by
  rw [jetMatrixByOrder,Matrix.rank_submatrix,Matrix.rank_transpose]
end GammaMeasure
end
-- GammaRowMargins
section
namespace GammaMeasure
open Real
theorem normalized_log_growth {x t u v s : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hs : 0 ≤ s)
    (growth : log v ≤ log u + s * log (t / x)) (small : s ≤ log u) :
    log v / t ≤ log u / x := by
  have ht := hx.trans_le hxt
  have ratio : 1 ≤ t / x := (one_le_div hx).mpr hxt
  have tangent := log_le_sub_one_of_pos (div_pos ht hx)
  have bound : log v ≤ log u + log u * (t / x - 1) :=
    growth.trans (add_le_add_right ((mul_le_mul_of_nonneg_left tangent hs).trans
      (mul_le_mul_of_nonneg_right small (sub_nonneg.mpr ratio))) _)
  rw [div_le_div_iff₀ ht hx]
  have id : (log u + log u * (t/x-1))*x = log u*t := by field_simp; ring
  exact (mul_le_mul_of_nonneg_right bound hx.le).trans_eq id
theorem row_log_dimension {x t A a b : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 < b + 1) (rounded : a ≤ A * t)
    (small : 1 ≤ log ((A * x + 1) * (b + 1))) :
    log ((a+1)*(b+1)) / t ≤ log ((A*x+1)*(b+1)) / x := by
  have ht := hx.trans_le hxt
  have hu : 0 < (A*x+1)*(b+1) := mul_pos (by positivity) hb
  have hv : 0 < (a+1)*(b+1) := mul_pos (by positivity) hb
  apply normalized_log_growth hx hxt zero_le_one _ small
  rw [one_mul, ← log_mul hu.ne' (div_pos ht hx).ne']
  apply log_le_log hv
  rw [← mul_div_assoc, le_div_iff₀ hx]
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rounded hx.le) hb.le,
    mul_le_mul_of_nonneg_right hxt hb.le]
theorem row_log_hermite {x t N : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hN : 0 < N)
    (small : 2 ≤ log (2 * N * x ^ 2)) :
    log (2*N*t^2) / t ≤ log (2*N*x^2) / x := by
  have ht := hx.trans_le hxt
  apply normalized_log_growth hx hxt (by norm_num : (0:ℝ) ≤ 2) _ small
  rw [log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 ht.ne'),
    log_mul (by positivity : 2*N ≠ 0) (pow_ne_zero 2 hx.ne'), log_pow, log_pow,
    log_div ht.ne' hx.ne']
  push_cast
  linarith
theorem row_column_cost {x t τ H h b a A k z ell lx lc : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (htH : τ * H ≤ t)
    (hh : h ≤ H) (hb : 0 ≤ b) (hk : k ≤ t * z) (ha : a ≤ A * t)
    (hl : 0 ≤ ell) (hX : 0 ≤ lx) (hlc : 0 ≤ lc) :
    k*ell + a*lx + b*(h+lc) ≤ t*(z*ell + A*lx + b/τ + b*lc/x) := by
  have bh : b*h ≤ t*(b/τ) := by
    rw [← mul_div_assoc, le_div_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hh hτ.le).trans htH) hb]
  have last : b*lc ≤ t*(b*lc/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (mul_nonneg hb hlc)]
  nlinarith only [bh,last,mul_le_mul_of_nonneg_right hk hl,mul_le_mul_of_nonneg_right ha hX]
theorem row_determinant_cost {t d q Q Φ Φ₀ ρ h h₀ i L v : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (hq : 0 ≤ q) (hcap : q ≤ Q)
    (positive₀ : 0 ≤ h₀) (positiveI : 0 ≤ i) (positiveV : 0 ≤ v)
    (late : Φ ≤ t * h) (early : Φ₀ ≤ t * h₀) (initial : ρ ≤ t * i) (dimension : log L ≤ t * v) :
    d*(Φ+q*Φ₀) + q*ρ + (1+q)*(d+1)/2*log L ≤
      t*(d*(h+Q*h₀) + Q*i + (1+Q)*(d+1)*v/2) := by
  have e := mul_le_mul_of_nonneg_left early hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positive₀))
  have a := mul_le_mul_of_nonneg_left initial hq |>.trans
    (mul_le_mul_of_nonneg_right hcap (mul_nonneg ht positiveI))
  have b := mul_le_mul_of_nonneg_left dimension (by positivity : 0 ≤ (1+q)*(d+1)/2) |>.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hcap (by positivity :
        0 ≤ d+1)] :
      (1+q)*(d+1)/2 ≤ (1+Q)*(d+1)/2) (mul_nonneg ht positiveV))
  nlinarith only [a,b,mul_le_mul_of_nonneg_left (add_le_add late e) hd]
theorem uniform_diskG0 {ι : Type*} (I : Finset ι) (nodes : ι → ℂ)
    (r R₀ R₁ L S₁ S₂ x : ℝ) (t : ℕ)
    (hI : I.Nonempty) (hx : 0 < x) (hxt : x ≤ t) (ht : 0 < t)
    (small : 2 ≤ log (2 * (I.card : ℝ) * x ^ 2)) :
    log (diskG0 I nodes r R₀ R₁ L S₁ S₂ t) ≤
      t*(max (diskCardX I nodes r L R₀) (diskCardX I nodes r L R₁-diskGain I nodes r R₀ R₁) +
        S₁/2 + S₂/4 + log (2*(I.card:ℝ)*x^2)/x) := by
  classical
  rw [log_diskG0 _ _ _ _ _ _ _ _ _ hI ht]
  conv_rhs => rw [mul_add]
  apply add_le_add_right
  have bound := row_log_hermite hx hxt (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)) small
  have hpos : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  simpa [mul_comm] using (div_le_iff₀ hpos).mp bound
theorem separation_from_disk_margins
    {t x H c S δ P cost gain growth err₀ err₁ M G E₀ E₁ : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hc : 0 < c) (height : t ≤ c * H) (hS : 0 ≤ S)
    (distance : 0 ≤ δ)
    (det : exp (-P) ≤ exp (-gain * t) * M + δ * (G * E₀ + E₁))
    (hP : P ≤ t * cost) (outer : M ≤ exp (t * growth))
    (early : G * E₀ ≤ exp (t * err₀)) (late : E₁ ≤ exp (t * err₁))
    (margin₁ : cost + growth + log 3 / x < gain)
    (margin₂ : cost + max err₀ err₁ + log 3 / x < S / c) :
    exp (-S*H) < δ := by
  by_contra! close
  have ht := hx.trans_le hxt
  have reserve : log 3 ≤ t*(log 3/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_right hxt (log_nonneg (by norm_num : (1:ℝ) ≤ 3))]
  have scaled : t*(S/c) ≤ S*H := by
    rw [← mul_div_assoc, div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_right height hS]
  have third {v : ℝ} (hv : v < -P-log 3) : exp v < exp (-P)/3 := by
    calc exp v < exp (-P - log 3) := exp_lt_exp.mpr hv
         _ = exp (-P)/3 := by rw [exp_sub, exp_log (by norm_num : (0:ℝ)<3)]
  have out : exp (-gain*t)*M < exp (-P)/3 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left outer (exp_pos _).le)
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₁ ht]
  have errors {y e : ℝ} (up : y ≤ exp (t*e)) (lemax : e ≤ max err₀ err₁) :
      δ*y < exp (-P)/3 := by
    apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left up distance).trans
      (mul_le_mul_of_nonneg_right close (exp_pos _).le))
    rw [← exp_add]
    apply third
    nlinarith [mul_lt_mul_of_pos_left margin₂ ht, mul_le_mul_of_nonneg_left lemax ht.le]
  have a := errors early (le_max_left _ _)
  have b := errors late (le_max_right _ _)
  rw [mul_add] at det
  linarith
end GammaMeasure
end
-- GammaRawExtrapolation
section
open scoped ContDiff
namespace GammaMeasure
open Finset NumberField
def diskJetIndex (M T : ℕ) [NeZero M] [NeZero T] (i : ℤ × ℤ) (l : ℕ) : Fin (T*M) :=
  finProdFinEquiv (Fin.ofNat T l, Fin.ofNat M (i.2+(M/2:ℕ)).toNat)
theorem index_before_cut {M T t₀ : ℕ} [NeZero M] [NeZero T] (ord : t₀ ≤ T)
    (s : ℤ × ℤ) {l : ℕ} (hl : l < t₀) : (diskJetIndex M T s l).val < M*t₀ := by
  change (Fin.ofNat M _).val + M*(l%T) < M*t₀
  rw [Nat.mod_eq_of_lt (hl.trans_le ord)]
  have h := Nat.mul_le_mul_left M (show l+1 ≤ t₀ from hl)
  rw [Nat.mul_add,Nat.mul_one] at h
  omega
theorem disk_supplies_later_pivots (hex : Bool) {M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W)
    (i : Fin (T * M)) (afterCut : M * t₀ ≤ i.val) :
    ∃ s ∈ diskColumns hex M W, ∃ t < T, t₀ ≤ t ∧ diskJetIndex M T s t = i ∧
      ∀ l < t, diskJetIndex M T s l < i := by
  obtain ⟨⟨t,r⟩,rfl⟩ := finProdFinEquiv.surjective i
  let n : ℤ := (r.val:ℤ)-(M/2:ℕ)
  have hi : n ≤ (M/2:ℕ) := by dsimp [n]; omega
  have lo : -(↑(M/2):ℤ) ≤ n := by dsimp [n]; omega
  obtain ⟨s,hs⟩ := disk_has_row hex odd size width n lo hi
  have rr : Fin.ofNat M (n+(M/2:ℕ)).toNat = r := by
    apply Fin.ext
    dsimp only [n]
    simp [Fin.ofNat,Nat.mod_eq_of_lt r.isLt]
  have eqn : diskJetIndex M T (s,n) t.val = finProdFinEquiv (t,r) := by
    unfold diskJetIndex
    rw [rr]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt t.isLt)
  refine ⟨(s,n),hs,t.val,t.isLt,?_,eqn,?_⟩
  · by_contra! lt
    have h := Nat.mul_le_mul_left M (show t.val+1 ≤ t₀ from lt)
    rw [Nat.mul_add,Nat.mul_one] at h
    change M*t₀ ≤ r.val + M*t.val at afterCut
    omega
  · intro l hl
    unfold diskJetIndex
    rw [rr]
    apply lower_order_before
    exact (Nat.mod_eq_of_lt (hl.trans t.isLt)).trans_lt hl
theorem disk_determinant_from_raw_matrix {K ι : Type*} [Field K] [NumberField K] [DecidableEq ι]
    {L N cap T t₀ : ℕ} (φ : K →+* ℂ) (A : Matrix (Fin L) (Fin N) K)
    (full : A.rank = L) (hcap : cap < L) (orders : t₀ ≤ T)
    (d Φ₀ Φ ρ : ℝ) (hd : (Module.finrank ℚ K : ℝ) ≤ d) (hΦ₀ : 0 ≤ Φ₀) (hρ : 0 ≤ ρ)
    (height₀ : ∀ i : Fin N, i.val < cap → absAffLogHeight (A.col i) ≤ Φ₀)
    (height₁ : ∀ i : Fin N, cap ≤ i.val → absAffLogHeight (A.col i) ≤ Φ)
    (earlyNorm : ∀ (i : Fin N), i.val < cap → ∀ k, ‖φ (A k i)‖ ≤ Real.exp ρ)
    (I : Finset ι) (nodes : ι → ℂ) (r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁ : ℝ)
    (hN : 2 ≤ I.card) (hr : 0 ≤ r) (inner : r+1 ≤ R₀) (radii : R₀ < R₁)
    (hδ : 0 ≤ δ) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hM : 0 < M₁)
    (inside : ∀ s ∈ I, ‖nodes s‖ ≤ r)
    (sep : ∀ s ∈ I, ∀ a ∈ I.erase s, 2 ≤ ‖nodes s-nodes a‖)
    (logs : ∀ s ∈ I, Lstar ≤ ∑ a ∈ I.erase s, Real.log ‖nodes s-nodes a‖)
    (sum₁ : ∀ s ∈ I, ∑ a ∈ I.erase s, ‖nodes s-nodes a‖⁻¹ ≤ S₁/2)
    (sum₂ : ∀ s ∈ I, ∑ a ∈ I.erase s, (‖nodes s-nodes a‖⁻¹)^2 ≤ S₂/4)
    (F : ℂ → EuclideanSpace ℂ (Fin L)) (smooth : ContDiff ℂ ∞ F)
    (outer : ∀ z : ℂ, ‖z‖ = R₁ → ∀ k, ‖F z k‖ ≤ M₁)
    (idx : ι → ℕ → Fin N) (weight : ι → ℕ → ℕ → ℂ)
    (earlyIdx : ∀ s ∈ I, ∀ l < t₀, (idx s l).val < cap)
    (laterIdx : ∀ i : Fin N, cap ≤ i.val → ∃ s ∈ I, ∃ t < T, t₀ ≤ t ∧
      idx s t = i ∧ ∀ l < t, idx s l < i)
    (diag : ∀ s ∈ I, ∀ t < T, 1 ≤ ‖weight s t t‖)
    (entries : ∀ s ∈ I, ∀ t < T, ∀ k,
      ‖(((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s)) : EuclideanSpace ℂ (Fin L)) k -
        ∑ l ∈ range (t+1), weight s t l * φ (A k (idx s l))‖ ≤ δ*(if t < t₀ then E₀ else E₁)) :
    let q := (cap:ℝ)/((L:ℝ)-cap)
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁ +
        δ*(diskG0 I nodes r R₀ R₁ Lstar S₁ S₂ t₀*E₀+E₁) := by
  classical
  obtain ⟨e,nonzero,prefixes⟩ := ordered_embedded_minor φ A full
  let cut := univ.filter (fun j => (e j).val < cap)
  let P := A.submatrix id e
  have low (j : Fin L) : j ∈ cut ↔ (e j).val < cap := by simp [cut]
  have later (j : Fin L) (hj : j ∉ cut) : cap ≤ (e j).val := Nat.le_of_not_gt (mt (low j).mpr hj)
  have emb (j : Fin L) : embeddedJet φ (A.col (e j)) = WithLp.toLp 2 (fun i => φ (P i j)) := rfl
  have vjet (s : ι) (hs : s ∈ I) (t : ℕ) (ht : t < T) :=
    embedded_jet_error φ A (idx s) (weight s t) t
      ((t.factorial : ℂ)⁻¹ • iteratedDeriv t F (nodes s))
      (mul_nonneg hδ (show 0 ≤ if t < t₀ then E₀ else E₁ by
        split <;> assumption)) (entries s hs t ht)
  have ordered : ∀ j ∉ cut, ∀ i ∈ cut, i < j := by
    intro j hj i hi
    exact e.lt_iff_lt.mp ((low i).mp hi |>.trans_le (later j hj) : (e i).val < (e j).val)
  apply determinant_of_disk_jets_at_embedding φ P nonzero cut hcap (pivot_initial_card e cap)
    d Φ₀ Φ ρ hd hΦ₀ hρ (fun j hj => height₀ (e j) ((low j).mp hj))
    (fun j hj => height₁ (e j) (later j hj)) ordered I nodes r R₀ R₁ Lstar S₁ S₂ M₁ δ E₀ E₁
    t₀ hN hr inner radii hδ hE₀ hE₁ hM inside sep logs sum₁ sum₂ F smooth
    (fun z hz => by simpa using euclidean_norm_of_component_bounds (F z) hM.le (outer z hz))
  · intro j hj
    simpa only [emb,Fintype.card_fin] using euclidean_norm_of_component_bounds (embeddedJet φ
        (A.col (e j))) (Real.exp_pos _).le
      (earlyNorm (e j) ((low j).mp hj))
  · intro s hs l hl
    have est := vjet s hs l (hl.trans_le orders)
    rw [if_pos hl,← mul_assoc] at est
    have rep := initial_jet_representation (fun i => embeddedJet φ (A.col i)) e cap l (idx s)
      (weight s l) (prefixes cap) (fun i hi => earlyIdx s hs i (hi.trans_lt hl)) _ est
    simpa [cut,emb] using rep
  · intro j hj
    obtain ⟨s,hs,t,ht,h₀,eqn,lt⟩ := laterIdx (e j) (later j hj)
    have est := vjet s hs t ht
    rw [if_neg (Nat.not_lt.mpr h₀),← mul_assoc] at est
    obtain ⟨c,v,hv,rep⟩ := late_jet_representation φ A e prefixes j t (idx s) (weight s t) _
      eqn lt est
    exact ⟨s,hs,t,c,weight s t t,v,diag s hs t ht,hv,rep⟩
end GammaMeasure
end
-- GammaAnalyticTaylor
section
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries Finset
open scoped Topology
namespace GammaMeasure
def analyticJet (f : ℂ → ℂ) (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => iteratedDeriv n f z / (n.factorial : ℂ)
@[simp] theorem coeff_analyticJet (f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    coeff n (analyticJet f z) = iteratedDeriv n f z / (n.factorial : ℂ) := coeff_mk _ _
theorem analyticJet_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    analyticJet f z = analyticJet g z := by
  ext n
  rw [coeff_analyticJet,coeff_analyticJet,h.iteratedDeriv_eq n]
theorem analyticJet_deriv (f : ℂ → ℂ) (z : ℂ) :
    PowerSeries.derivative _ (analyticJet f z) = analyticJet (deriv f) z := by
  ext n
  simp only [coeff_derivative,coeff_analyticJet,Nat.factorial_succ,Nat.cast_mul,
    iteratedDeriv_succ']
  field_simp ; push_cast ; ring
theorem analyticJet_mul {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) : analyticJet (f*g) z = analyticJet f z * analyticJet g z := by
  ext n
  simp only [coeff_analyticJet,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]
theorem analyticJet_const_mul (f : ℂ → ℂ) (c z : ℂ) :
    analyticJet (fun w => c*f w) z = C c * analyticJet f z := by
  ext n
  simp only [coeff_C_mul,coeff_analyticJet,iteratedDeriv_const_mul_field]
  ring
theorem analyticJet_add {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    analyticJet (f+g) z = analyticJet f z + analyticJet g z := by
  ext n
  simp [coeff_analyticJet,iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]
@[simp] theorem analyticJet_const (c z : ℂ) : analyticJet (fun _ => c) z = C c := by
  ext n
  cases n <;> simp [coeff_analyticJet,iteratedDeriv_succ']
theorem actual_hex_displacement [hc7 : AnalyticData] (s : ℂ) (hs : s ∈ CM.equianharmonic.lattice) (t : ℕ) :
    let z := CM.hexNode+s
    let V := analyticJet CM.equianharmonic.weierstrassP z
    ∑ l ∈ range (t+1), ‖coeff l V‖ / 16^l ≤ 1/8 := by
  let L := CM.equianharmonic
  let z := CM.hexNode+s
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  apply hex_parameter_mass
  · simp [CM.equianharmonic.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      ]
    change ‖deriv L.weierstrassP (CM.hexNode+s)‖ ≤ 1
    rw [L.deriv_weierstrassP,L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]
  · rw [analyticJet_deriv,analyticJet_deriv,L.deriv_weierstrassP]
    have eqn : deriv L.derivWeierstrassP =ᶠ[𝓝 z] fun w =>
      6 * ((L.weierstrassP*L.weierstrassP) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [(hasDerivAt_derivWeierstrassP L hw).deriv,CM.hex_invariants.1]
      simp [sq]
    rw [analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_mul (L.analyticOnNhd_weierstrassP z hz) (L.analyticOnNhd_weierstrassP z hz),sq]
theorem actual_square_displacement [hc7 : AnalyticData] (s : ℂ) (hs : s ∈ CM.lemniscatic.lattice) (t : ℕ) :
    let z := CM.lemniscatic.ω₁/2+s
    let H := analyticJet (fun w => CM.lemniscatic.weierstrassP w-1) z
    let V := analyticJet (fun w => -I/4 * CM.lemniscatic.derivWeierstrassP w) z
    jetMass 16 t H ≤ 1/8 ∧ jetMass 16 t V ≤ 1/8 := by
  let L := CM.lemniscatic
  let z := L.ω₁/2+s
  let x := L.weierstrassP
  let y := L.derivWeierstrassP
  let h : ℂ → ℂ := fun w => x w-1
  let v : ℂ → ℂ := fun w => -I/4*y w
  have hz : z ∉ L.lattice := fun H => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem H hs)
  have hx : x z = 1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : y z = 0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.2
  have hh : AnalyticAt ℂ h z := (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  change jetMass 16 t (analyticJet h z) ≤ 1/8 ∧ jetMass 16 t (analyticJet v z) ≤ 1/8
  apply square_parameter_mass
  · simp [h,hx]
  · simp [v,hy]
  · rw [analyticJet_deriv,← analyticJet_const_mul]
    apply analyticJet_congr
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    rw [((hasDerivAt_weierstrassP L hw).sub_const 1).deriv]
    unfold v y
    linear_combination (L.derivWeierstrassP w)*I_sq
  · have eqn : deriv v =ᶠ[𝓝 z] fun w => -I *
        (((fun _ : ℂ => (1:ℂ)) + (fun w => 3*h w) + (fun w => (3/2:ℂ)*(h*h) w)) w) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
      rw [((hasDerivAt_derivWeierstrassP L hw).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp [h,x]
      ring
    have h₀ : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z := analyticAt_const
    have h₁ : AnalyticAt ℂ (fun w => 3*h w) z := analyticAt_const.mul hh
    have h₂ : AnalyticAt ℂ (fun w => (3/2:ℂ)*(h*h) w) z := analyticAt_const.mul (hh.mul hh)
    rw [analyticJet_deriv,analyticJet_congr eqn,analyticJet_const_mul,
      analyticJet_add (h₀.add h₁) h₂,analyticJet_add h₀ h₁,analyticJet_const,
      analyticJet_const_mul,analyticJet_const_mul,analyticJet_mul hh hh,sq]
end GammaMeasure
end
-- GammaAnalyticIdentification
section
namespace GammaMeasure
open Filter Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped Topology
theorem constantCoeff_subst_of_constantCoeff_zero {a : ℂ⟦X⟧} (ha : constantCoeff a = 0)
    (f : ℂ⟦X⟧) : constantCoeff (subst a f) = constantCoeff f := by
  have h : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero ha _ (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero ha), map_sub] at h
  have e : subst a (C (constantCoeff f)) = C (constantCoeff f) := subst_C _
  rwa [e,constantCoeff_C,sub_eq_zero] at h
theorem analyticJet_pow {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    analyticJet (f^n) z = analyticJet f z ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; change analyticJet (fun _ => (1:ℂ)) z = 1
    rw [analyticJet_const,map_one]
  | succ n ih => rw [pow_succ,pow_succ,analyticJet_mul (hf.pow n) hf,ih]
theorem analytic_vertical_derivative (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice) :
    PowerSeries.derivative _ (analyticJet (fun w => (zeta L w-θ*w)/I) z) =
      C I * (C θ + analyticJet L.weierstrassP z) := by
  rw [analyticJet_deriv]
  have h : deriv (fun w => (zeta L w-θ*w)/I) =ᶠ[𝓝 z]
      fun w => I * (((fun _ : ℂ => θ) + L.weierstrassP) w) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    have eqd : HasDerivAt (fun v => (zeta L v-θ*v)/I) ((-L.weierstrassP w-θ*1)/I) w :=
      (((hasDerivAt_zeta L hw).sub ((hasDerivAt_id' w).const_mul θ)).div_const I)
    rw [eqd.deriv]
    simp only [Pi.add_apply,mul_one]
    field_simp
    linear_combination -(θ+L.weierstrassP w)*I_sq
  rw [analyticJet_congr h,analyticJet_const_mul,
    analyticJet_add analyticAt_const (L.analyticOnNhd_weierstrassP z hz),analyticJet_const]
private theorem hex_curve_jet [hc7 : AnalyticData] {z : ℂ} (hz : z ∉ CM.equianharmonic.lattice) :
    let V := analyticJet CM.equianharmonic.weierstrassP z
    (PowerSeries.derivative _ V)^2 = 4*V^3-1 := by
  let L := CM.equianharmonic
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have h : (L.derivWeierstrassP^2) =ᶠ[𝓝 z] fun w =>
      ((fun w => (4:ℂ)*(L.weierstrassP^3) w) + (fun _ : ℂ => (-1:ℂ))) w := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    simpa [CM.hex_invariants.1,CM.hex_invariants.2,L,sub_eq_add_neg] using
        L.derivWeierstrassP_sq w hw
  change (PowerSeries.derivative _ (analyticJet L.weierstrassP z))^2 = _
  have h4 : AnalyticAt ℂ (fun w => (4:ℂ)*(L.weierstrassP^3) w) z := analyticAt_const.mul (hx.pow 3)
  rw [analyticJet_deriv,L.deriv_weierstrassP,← analyticJet_pow hy,analyticJet_congr h,
    analyticJet_add h4 (analyticAt_const (v:=(-1:ℂ))),analyticJet_const_mul,
    analyticJet_pow hx,analyticJet_const,map_ofNat,map_neg,map_one]
  ring
private theorem hex_chain_factor (V : ℂ⟦X⟧) (ε : ℂ) (hε : ε ^ 2 = 1)
    (hV : constantCoeff V = 0) (hW : constantCoeff (PowerSeries.derivative _ V) = ε * I)
    (curve : (PowerSeries.derivative _ V) ^ 2 = 4 * V ^ 3 - 1) :
    subst V (hexKernel ℂ) * PowerSeries.derivative _ V = C (ε*I) := by
  let φ := substAlgHom (R:=ℂ) (HasSubst.of_constantCoeff_zero' hV)
  have H := congrArg φ (hex_kernel_square (K:=ℂ))
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat] at H
  have x : φ X = V := by dsimp only [φ]; rw [coe_substAlgHom,subst_X
      (HasSubst.of_constantCoeff_zero' hV)]
  rw [x] at H
  simp only [φ,coe_substAlgHom] at H
  have hi : (C (ε*I) : ℂ⟦X⟧)^2 = -1 := by rw [← map_pow,mul_pow,hε,I_sq,one_mul,map_neg,map_one]
  have e : (subst V (hexKernel ℂ)*PowerSeries.derivative _ V)^2=(C (ε*I))^2 := by
    rw [mul_pow,curve,hi]; linear_combination -H
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact h
  · have c := congrArg constantCoeff h
    rw [map_mul,hW,show constantCoeff (subst V (hexKernel ℂ)) = constantCoeff (hexKernel ℂ) from
        constantCoeff_subst_of_constantCoeff_zero hV _,
      map_neg,constantCoeff_C] at c
    have : (hexKernel ℂ).constantCoeff=1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; norm_num [hexKernel,hexKernelCoeff]
    rw [this,one_mul] at c
    exfalso
    have : ε*I=0 := by linear_combination c/2
    rcases mul_eq_zero.mp this with h|h
    · simp [h] at hε
    · exact I_ne_zero h
theorem hex_actual_vertical [hc7 : AnalyticData] (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1) :
    let L := CM.equianharmonic
    let z := CM.hexNode+((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [V,z,L.weierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,CM.hex_torsion.1,L]
  have hw : constantCoeff (PowerSeries.derivative _ V)=ε*I := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,analyticJet_deriv,L.deriv_weierstrassP,z,L.derivWeierstrassP_add_coe CM.hexNode
        ⟨_,hs⟩,hsign,L]
  have h := HasSubst.of_constantCoeff_zero' hv
  apply series_eq_of_derivative
  · rw [analytic_vertical_derivative L θ z hz,derivative_subst h,hex_primitive_ode]
    change C I*(C θ+V) = subst V (C ε*(C θ+X)*hexKernel ℂ)*PowerSeries.derivative _ V
    rw [← coe_substAlgHom (R:=ℂ) h]
    have hc (u : ℂ) : (substAlgHom (R:=ℂ) h) (C u) = C u := (substAlgHom h).commutes u
    rw [map_mul,map_mul,map_add,hc,hc,show (substAlgHom (R:=ℂ) h) X = V by
      rw [coe_substAlgHom,subst_X h]]
    rw [coe_substAlgHom,mul_assoc,hex_chain_factor V ε hε hv hw (hex_curve_jet hz)]
    rw [show C (ε*I) = C ε*C I from map_mul _ _ _]
    have he := congrArg (PowerSeries.C (R:=ℂ)) hε
    rw [map_pow,map_one] at he
    linear_combination -(C I*(C θ+V))*he
  · have cs : constantCoeff (subst V (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ)) =
        constantCoeff (hexVertical n ε ((Real.pi:ℂ)/CM.omegaRho) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,hexVertical,hexLinear] using CM.hex_row_value m n
private theorem square_curve_jet [hc7 : AnalyticData] {z : ℂ} (hz : z ∉ CM.lemniscatic.lattice) :
    let L := CM.lemniscatic
    let x := analyticJet L.weierstrassP z
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    4*V^2=x-x^3 ∧ 2*PowerSeries.derivative _ V= -C I*(3*x^2-1) := by
  intro L x V
  have hx := L.analyticOnNhd_weierstrassP z hz
  have hy := L.analyticOnNhd_derivWeierstrassP z hz
  have he : (L.derivWeierstrassP^2) =ᶠ[𝓝 z]
      (fun u => (4:ℂ)*(L.weierstrassP^3) u) + (fun u => (-4:ℂ)*L.weierstrassP u) := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
    simpa [L,CM.square_invariants.1,CM.square_invariants.2,sub_eq_add_neg] using
        L.derivWeierstrassP_sq u hu
  have h4 : AnalyticAt ℂ (fun u => (4:ℂ)*(L.weierstrassP^3) u) z := analyticAt_const.mul (hx.pow 3)
  have hn : AnalyticAt ℂ (fun u => (-4:ℂ)*L.weierstrassP u) z := analyticAt_const.mul hx
  have hc : C (-I/4)^2 = (C (-1/16):ℂ⟦X⟧) := by
    rw [← map_pow]; congr 1; linear_combination I_sq / 16
  constructor
  · dsimp only [V,x]; rw [analyticJet_const_mul,mul_pow,hc,← analyticJet_pow
      hy,analyticJet_congr he,
      analyticJet_add h4 hn,analyticJet_const_mul,analyticJet_const_mul,analyticJet_pow hx]
    have h16 : (C (-1/16:ℂ) : ℂ⟦X⟧) * 16 = -1 := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 16,← map_mul]; norm_num
    simp only [map_neg,map_ofNat]
    linear_combination ((analyticJet L.weierstrassP z)^3-analyticJet L.weierstrassP z)*h16
  · have hd : deriv (fun u => -I/4 * L.derivWeierstrassP u) =ᶠ[𝓝 z]
        fun u => (-I/4)*(((fun u => (6:ℂ)*(L.weierstrassP^2) u) + fun _ : ℂ => (-2:ℂ)) u) := by
      filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with u hu
      rw [((hasDerivAt_derivWeierstrassP L hu).const_mul (-I/4)).deriv,CM.square_invariants.1]
      simp; ring
    have h6 : AnalyticAt ℂ (fun u => (6:ℂ)*(L.weierstrassP^2) u) z :=
      analyticAt_const.mul (hx.pow 2)
    dsimp only [V,x]; rw [analyticJet_deriv,analyticJet_congr hd,analyticJet_const_mul,
      analyticJet_add h6 (analyticAt_const (v:=(-2:ℂ))),analyticJet_const_mul,analyticJet_pow
          hx,analyticJet_const]
    have hI : C (-I/4) * 4 = (-C I : ℂ⟦X⟧) := by
      rw [← map_ofNat (PowerSeries.C (R:=ℂ)) 4,← map_mul,← map_neg]; congr 1; ring
    simp only [map_neg,map_ofNat]
    linear_combination (3*x^2-1)*hI
private theorem square_substitute (V x : ℂ⟦X⟧) (hV : constantCoeff V = 0)
    (hx : constantCoeff x = 1) (hc : 4 * V ^ 2 = x - x ^ 3)
    (hd : 2 * PowerSeries.derivative _ V = -C I * (3 * x ^ 2 - 1)) :
    subst V (squareHorizontal.map (Int.castRingHom ℂ))=x ∧
    subst V (squareRate.map (Int.castRingHom ℂ))*PowerSeries.derivative _ V= -C I := by
  let h := HasSubst.of_constantCoeff_zero' hV
  let φ := (substAlgHom (R:=ℂ) h).toRingHom.comp (PowerSeries.map (Int.castRingHom ℂ))
  have app (v : ℤ⟦X⟧) : φ v = subst V (v.map (Int.castRingHom ℂ)) := by
    simp only [φ,RingHom.comp_apply,AlgHom.toRingHom_eq_coe, RingHom.coe_coe,coe_substAlgHom]
  let T := φ squareBranch
  have h₀ : constantCoeff T=0 := by
    rw [show T = _ from app squareBranch,
      show constantCoeff (subst V (squareBranch.map (Int.castRingHom ℂ))) =
        constantCoeff (squareBranch.map (Int.castRingHom ℂ)) from
            constantCoeff_subst_of_constantCoeff_zero hV _,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          square_branch_origin, map_zero]
  have hX : φ X = V := by rw [app,map_X,subst_X h]
  have cubic := congrArg φ square_branch_cubic
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,hX] at cubic
  change T*(1-T)*(1-2*T)=V^2 at cubic
  let y := 1-2*T
  have key : (x-y)*(x^2+x*y+y^2-1)=0 := by dsimp only [y]; linear_combination hc + 4*cubic
  have nz : x^2+x*y+y^2-1 ≠ 0 := by
    intro he
    have contra := congrArg (constantCoeff (R:=ℂ)) he
    norm_num [y,hx,h₀] at contra
  have xy := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right nz)
  have jac := congrArg φ square_rate_inverse
  simp only [squareJacobian,map_mul,map_sub,map_add,map_one,map_ofNat,map_pow] at jac
  rw [← app,← app,xy]
  constructor
  · simp only [y,T,squareHorizontal,map_sub,map_mul,map_one,map_ofNat]
  · rw [xy] at hd
    change (1-6*T+6*T^2)*φ squareRate=1 at jac
    dsimp only [y] at hd
    apply mul_left_cancel₀ (show (2:ℂ⟦X⟧)≠0 by
      intro eq
      have bad := congrArg (constantCoeff (R:=ℂ)) eq
      simp only [map_ofNat,map_zero] at bad
      norm_num at bad)
    linear_combination (φ squareRate)*hd - 2*C I*jac
theorem square_actual_vertical [hc7 : AnalyticData] (m n : ℤ) :
    let L := CM.lemniscatic
    let z := L.ω₁/2 + ((m:ℂ)*L.ω₁+n*L.ω₂)
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4*L.derivWeierstrassP u) z
    analyticJet L.weierstrassP z = subst V (squareHorizontal.map (Int.castRingHom ℂ)) ∧
    analyticJet (fun w => (zeta L w-θ*w)/I) z =
      subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) := by
  intro L z θ V
  have hs : (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂ ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.2,L]
  have hx : constantCoeff (analyticJet L.weierstrassP z)=1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [z,L.weierstrassP_add_coe (L.ω₁/2) ⟨_,hs⟩,CM.square_torsion.1,L]
  obtain ⟨sq,der⟩ := square_curve_jet hz
  obtain ⟨hor,jac⟩ := square_substitute V _ hv hx sq der
  refine ⟨hor.symm,series_eq_of_derivative ?_ ?_⟩
  · have h := HasSubst.of_constantCoeff_zero' hv
    rw [analytic_vertical_derivative L θ z hz,derivative_subst h,square_primitive_ode,
      ← coe_substAlgHom (R:=ℂ) h,map_neg,map_mul,map_add,
      show (substAlgHom (R:=ℂ) h) (C θ)=C θ from (substAlgHom h).commutes θ]
    simp only [coe_substAlgHom,hor,neg_mul,mul_assoc,jac]
    ring
  · have cs : constantCoeff (subst V (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ)) =
        constantCoeff (squareVertical n ((Real.pi:ℂ)/LSG.LemniscateIndep.varpi) θ) :=
      constantCoeff_subst_of_constantCoeff_zero hv _
    rw [coeff_zero_eq_constantCoeff,cs,← coeff_zero_eq_constantCoeff_apply,←
        coeff_zero_eq_constantCoeff_apply]
    simpa [z,L,θ,squareVertical] using CM.square_row_value m n
theorem entire_monomial_jet (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    coeff t (analyticJet (entireMonomial L θ a b i j) z) =
      ∑ l ∈ Finset.range (t+1), coeff t (S*V^l) * coeff l (x^i*Z^j) := by
  intro S
  let f : ℂ → ℂ := fun w => (zeta L w-θ*w)/I
  have hs := (differentiable_sigma L).analyticAt z
  have hp := L.analyticOnNhd_weierstrassP z hz
  have hf : AnalyticAt ℂ f z := by
    have hζ := (differentiableOn_zeta L).analyticAt ((isOpen_compl_lattice L).mem_nhds hz)
    exact (hζ.sub (analyticAt_const.mul analyticAt_id)).div analyticAt_const I_ne_zero
  have eqn : entireMonomial L θ a b i j =ᶠ[𝓝 z] (sigma L)^(2*a+b)*L.weierstrassP^i*f^j := by
    filter_upwards [(isOpen_compl_lattice L).mem_nhds hz] with w hw
    exact entireMonomial_eq L θ hi hj hw
  have hc : constantCoeff V=0 := by rwa [← coeff_zero_eq_constantCoeff_apply]
  have h := HasSubst.of_constantCoeff_zero' hc
  rw [analyticJet_congr eqn,analyticJet_mul ((hs.pow _).mul (hp.pow _)) (hf.pow _),
    analyticJet_mul (hs.pow _) (hp.pow _),analyticJet_pow hs,analyticJet_pow hp,analyticJet_pow
        hf,hx]
  change coeff t (S*subst V x^i*analyticJet (fun w => (zeta L w-θ*w)/I) z^j) = _
  rw [hZ,mul_assoc,← scaled_jet_subst S V _ hv,← coe_substAlgHom (R:=ℂ) h,
    map_mul (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h),map_pow (substAlgHom (R:=ℂ) h)]
end GammaMeasure
end
-- GammaNodeError
section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries Finset
theorem analytic_node_error (L : PeriodPair) (θ z : ℂ) (hz : z ∉ L.lattice)
    (V x Z : ℂ⟦X⟧) (hv : coeff 0 V = 0)
    (hx : analyticJet L.weierstrassP z = subst V x)
    (hZ : analyticJet (fun w => (zeta L w - θ * w) / I) z = subst V Z)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (W R δ B : ℝ)
    (node : ‖z‖ + 1 ≤ R) (hW : 0 ≤ W) (hd : 0 ≤ δ) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖ ≤ W)
    (mass : ∀ k, jetMass 16 (k+1) V ≤ 1/8) (raw : ℕ → ℂ)
    (error : ∀ l ≤ t, ‖coeff l (x^i*Z^j)-raw l‖ ≤ 4^l*B*δ) :
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*raw l‖ ≤ (8/7)*64^t*W^(2*a+b)*B*δ := by
  intro S
  have hs := (differentiable_sigma L).analyticAt z
  have hPow : ∀ n, ‖coeff n S‖ ≤ 16^n*W^(2*a+b) := by
    apply hex_sigma_taylor (f:=(sigma L)^(2*a+b)) (by positivity) ((differentiable_sigma L).pow
        _).diffContOnCl node
    · intro w hw; simpa using pow_le_pow_left₀ (norm_nonneg _) (bound w hw) (2*a+b)
    · intro n; rw [← coeff_analyticJet,analyticJet_pow hs]
  have jets := entire_monomial_jet L θ z hz V x Z hv hx hZ hi hj t
  change coeff t _ = ∑ l ∈ range (t+1), coeff t (S*V^l)*coeff l (x^i*Z^j) at jets
  rw [jets,← sum_sub_distrib]
  simp only [← mul_sub]
  apply hex_leibniz_error t _ _ _ _ _ (by positivity) hB hd _ error
  intro l _
  exact scaled_power_coeff S V _ (by positivity) hPow mass l t
theorem hex_node_error [hc7 : AnalyticData] (m n : ℤ) (ε : ℂ)
    (hsign : CM.equianharmonic.derivWeierstrassP CM.hexNode = ε * I) (hε : ε ^ 2 = 1)
    {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.equianharmonic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := CM.hexNode+shift
    let β := (Real.pi:ℂ)/CM.omegaRho
    let θ := CM.etaRho/(CM.omegaRho:ℂ)
    let V := analyticJet L.weierstrassP z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)+1/3|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*hexRawJet n ε A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*(b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun h => CM.hex_node_regular (by simpa [z] using sub_mem h hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.weierstrassP_add_coe CM.hexNode
      ⟨shift,hs⟩,CM.hex_torsion.1,L]
  have hnorm : ‖ε‖≤1 := by
    have := congrArg norm hε
    rw [norm_pow,norm_one] at this
    nlinarith [norm_nonneg ε]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)+1/3|).trans nr
  apply analytic_node_error L θ z hz V X (hexVertical n ε β θ) hv _ (hex_actual_vertical m n ε
      hsign hε)
    hi hj t W R δ _ node hW ((norm_nonneg _).trans dx) (by positivity) bound
    (actual_hex_displacement shift hs)
  · intro l hl
    exact (hex_raw_error n ε β θ A₁ A₂ M δ hnorm hβ hθ h₁ h₂ dx dy nr i j b l hj).trans_eq (by ring)
  · rw [subst_X (HasSubst.of_constantCoeff_zero' (show constantCoeff V=0 by
      rwa [← coeff_zero_eq_constantCoeff_apply]))]
theorem square_node_error [hc7 : AnalyticData] (m n : ℤ) {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (t : ℕ) (A₁ A₂ : ℂ) (W R M δ : ℝ) :
    let L := CM.lemniscatic
    let shift := (m:ℂ)*L.ω₁+(n:ℂ)*L.ω₂
    let z := L.ω₁/2+shift
    let β := (Real.pi:ℂ)/LSG.LemniscateIndep.varpi
    let θ := (Real.pi:ℂ)/(LSG.LemniscateIndep.varpi:ℂ)^2
    let V := analyticJet (fun u => -I/4 * L.derivWeierstrassP u) z
    let S := analyticJet (sigma L) z ^ (2*a+b)
    ‖β‖≤4 → ‖θ‖≤4 → ‖A₁‖≤4 → ‖A₂‖≤4 → ‖β-A₁‖≤δ → ‖θ-A₂‖≤δ →
    2*|(n:ℝ)|≤M → ‖z‖+1≤R → 0≤W → (∀ w : ℂ, ‖w‖≤R → ‖sigma L w‖≤W) →
    ‖coeff t (analyticJet (entireMonomial L θ a b i j) z) -
      ∑ l ∈ range (t+1), coeff t (S*V^l)*squareRawJet n A₁ A₂ i j l‖ ≤
      (8/7)*64^t*W^(2*a+b)*((5/4)^a*b*(4*(M+4))^b)*δ := by
  intro L shift z β θ V S hβ hθ h₁ h₂ dx dy nr node hW bound
  have hs : shift ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hv : coeff 0 V=0 := by simp [V,z,L.derivWeierstrassP_add_coe (L.ω₁/2)
      ⟨shift,hs⟩,CM.square_torsion.2,L]
  have hm : 0≤M := (by positivity : 0≤2*|(n:ℝ)|).trans nr
  obtain ⟨hx,hZ⟩ := square_actual_vertical m n
  apply analytic_node_error L θ z hz V _ _ hv hx hZ hi hj t W R δ _ node hW
    ((norm_nonneg _).trans dx) (by positivity) bound (fun k =>
      (actual_square_displacement shift hs (k+1)).2)
  intro l hl
  exact square_raw_error n β θ A₁ A₂ M δ hβ hθ h₁ h₂ dx dy nr i j a b l hi hj
end GammaMeasure
end
-- GammaAnalyticVector
section
namespace GammaMeasure
open Complex PeriodPair LSG.Weierstrass PowerSeries
open scoped ContDiff
def analyticVector (L : PeriodPair) (θ : ℂ) (a b : ℕ) (z : ℂ) :
    EuclideanSpace ℂ (Fin ((a+1)*(b+1))) :=
  WithLp.toLp 2 (fun i =>
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    entireMonomial L θ a b k.1 k.2 z)
theorem analyticVector_smooth (L : PeriodPair) (θ : ℂ) (a b : ℕ) :
    ContDiff ℂ ∞ (analyticVector L θ a b) := by
  apply (contDiff_piLp 2).mpr
  intro i
  exact (differentiable_entireMonomial L θ a b _ _).contDiff
theorem analyticVector_jet (L : PeriodPair) (θ z : ℂ) (a b t : ℕ)
    (i : Fin ((a + 1) * (b + 1))) :
    let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
    (((t.factorial:ℂ)⁻¹ • iteratedDeriv t (analyticVector L θ a b) z) :
        EuclideanSpace ℂ (Fin ((a+1)*(b+1)))) i =
      coeff t (analyticJet (entireMonomial L θ a b k.1 k.2) z) := by
  intro k
  rw [coeff_analyticJet]
  exact (normalized_jet_map (EuclideanSpace.proj i) _ (analyticVector_smooth L θ a b) t z).symm
theorem analyticVector_outer (L : PeriodPair) (θ z : ℂ) (a b : ℕ) {R W : ℝ}
    (hz : ‖z‖ ≤ R) (hθ : ‖θ‖ ≤ 2) (hW : 0 ≤ W)
    (outer : ∀ u : ℂ, ‖u‖ ≤ R+1 → ‖sigma L u‖ ≤ W) (i : Fin ((a+1)*(b+1))) :
    ‖analyticVector L θ a b z i‖ ≤ W^(2*a+b)*3^a*(1+2*R)^b := by
  let k := (finProdFinEquiv : Fin (a+1) × Fin (b+1) ≃ _).symm i
  exact outer_monomial_bound L θ z (i := k.1) (j := k.2)
    (Nat.le_of_lt_succ k.1.isLt) (Nat.le_of_lt_succ k.2.isLt) hz hθ hW outer
theorem node_diagonal (L : PeriodPair) (z : ℂ) (V : ℂ⟦X⟧) (e t : ℕ)
    (h0 : coeff 0 V = 0) (h1 : ‖coeff 1 V‖ = 1) (sigmaLower : 1 ≤ ‖sigma L z‖) :
    1 ≤ ‖coeff t (analyticJet (sigma L) z ^ e * V ^ t)‖ := by
  rw [scaled_jet_diagonal _ _ h0, norm_mul, norm_pow,h1,one_pow,mul_one,
    coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    coeff_analyticJet]
  simpa using one_le_pow₀ sigmaLower (n := e)
theorem hex_weight_diagonal [hc7 : AnalyticData] (m n : ℤ) (e t : ℕ) :
    let L := CM.equianharmonic
    let s := m*L.ω₁+n*L.ω₂
    let z := CM.hexNode+s
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * analyticJet L.weierstrassP z^t)‖ := by
  intro L s z
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  apply node_diagonal _ _ _ _ _ _ _ (CM.hex_sigma_rows m n).le
  · simp [z,L.weierstrassP_add_coe CM.hexNode ⟨s,hs⟩,CM.hex_torsion.1,L]
  · simp only [coeff_analyticJet,Nat.factorial_one,Nat.cast_one,div_one,iteratedDeriv_one,
      L.deriv_weierstrassP]
    rw [show z=CM.hexNode+s from rfl, L.derivWeierstrassP_add_coe CM.hexNode ⟨s,hs⟩]
    rcases CM.hex_torsion.2 with h|h <;> simp [L,h]
theorem square_weight_diagonal [hc7 : AnalyticData] (m n : ℤ) (e t : ℕ) :
    let L := CM.lemniscatic
    let s := m*L.ω₁+n*L.ω₂
    let z := L.ω₁/2+s
    let V := analyticJet (fun w => -I/4*L.derivWeierstrassP w) z
    1 ≤ ‖coeff t (analyticJet (sigma L) z^e * V^t)‖ := by
  intro L s z V
  have hs : s ∈ L.lattice := mem_lattice.mpr ⟨m,n,rfl⟩
  have hz : z ∉ L.lattice := fun q => L.ω₁_div_two_notMem_lattice (by simpa [z] using sub_mem q hs)
  have hx : L.weierstrassP z=1 := (L.weierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans CM.square_torsion.1
  have hy : L.derivWeierstrassP z=0 := (L.derivWeierstrassP_add_coe (L.ω₁/2) ⟨s,hs⟩).trans
      CM.square_torsion.2
  apply node_diagonal _ _ _ _ _ _ _ (CM.square_sigma_rows m n).le
  · simp [V,hy]
  · change ‖coeff 1 (analyticJet _ z)‖=1
    simp only [coeff_analyticJet,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one]
    rw [((hasDerivAt_derivWeierstrassP L hz).const_mul (-I/4)).deriv,hx,CM.square_invariants.1]
    norm_num [norm_mul,norm_div]
end GammaMeasure
end
-- GammaChartMatrix
section
namespace GammaMeasure
open Complex NumberField Finset PowerSeries LSG.Weierstrass
def chartJet {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (row : ℤ) (p : Fin 2 → K) (i j t : ℕ) : K :=
  if hex then hexRawJet row (if sign then 1 else -1) (p 0) (p 1) i j t
  else squareRawJet row (p 0) (p 1) i j t
def chartMatrix {K : Type*} [Field K] [CharZero K] (hex sign : Bool) (a b M T : ℕ)
    (p : Fin 2 → K) : Matrix (Fin ((a+1)*(b+1))) (Fin (T*M)) K :=
  jetMatrixByOrder (a := a) (b := b) (Matrix.of (fun j k =>
    chartJet hex sign ((j.1.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.2))
theorem chart_matrix_rank [hc7 : AnalyticData] {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M T : ℕ} (p : Fin 2 → K) (hne : p 0 ≠ 0)
    (hm : M ≤ b) (cutoff : 4 * a * b + 3 * b < M * T) :
    (chartMatrix hex sign a b M T p).rank = (a+1)*(b+1) := by
  rw [chartMatrix,jetMatrixByOrder_rank]
  cases hex
  · exact square_raw_rank φ _ (matrix_rows M) _ _ hne hm cutoff
  · apply hex_raw_rank φ _ (matrix_rows M) _ _ _ _ hne hm cutoff
    cases sign <;> norm_num
theorem chart_matrix_apply {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    (a b M T : ℕ) (p : Fin 2 → K) (i : Fin ((a + 1) * (b + 1))) (t : Fin T) (r : Fin M) :
    let k := (finProdFinEquiv : JetBox a b ≃ _).symm i
    chartMatrix hex sign a b M T p i (finProdFinEquiv (t,r)) =
      chartJet hex sign ((r.val:ℤ)-(M/2:ℕ)) p k.1 k.2 t := by
  intro k
  let f : Fin T × Fin M → K := fun j => chartJet hex sign ((j.2.val:ℤ)-(M/2:ℕ)) p k.1 k.2 j.1
  change f (finProdFinEquiv.symm (finProdFinEquiv (t,r))) = f (t,r)
  rw [Equiv.symm_apply_apply]
theorem centered_row_bound (hex : Bool) {M : ℕ} (odd : M % 2 = 1) (i : Fin M) :
    2*|(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ M := by
  have hin := i.isLt
  have Msplit : (M:ℝ)=2*(↑(M/2):ℝ)+1 := by exact_mod_cast (show M=2*(M/2)+1 by omega)
  have il : 0 ≤ (i.val:ℝ) := by positivity
  have iu : (i.val:ℝ)+1 ≤ M := by exact_mod_cast hin
  suffices u : |(((i.val:ℤ)-(M/2:ℕ) : ℤ):ℝ) + (if hex then 1/3 else 0)| ≤ (M:ℝ)/2 by linarith
  apply abs_le.mpr
  simp only [Int.cast_sub,Int.cast_natCast]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,add_zero] <;> constructor <;>
      linarith
theorem affine_height_reindex {K α β : Type*} [Field K] [NumberField K]
    [Finite α] [Finite β] (e : α ≃ β) (x : β → K) :
    absAffLogHeight (x ∘ e) = absAffLogHeight x := by
  have h : affineLift (x ∘ e) = affineLift x ∘ e.optionCongr := by
    funext k; cases k <;> rfl
  unfold absAffLogHeight relAffLogHeight
  rw [h,Height.logHeight_comp_equiv]
theorem chart_matrix_height {K : Type*} [Field K] [NumberField K] (hex sign : Bool)
    (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K) (t : Fin T) (r : Fin M)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n) :
    absAffLogHeight ((chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r))) ≤
      t.val*(Real.log 4+3*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
      b*(absAffLogHeight p + Real.log (3*((M:ℝ)+4))) := by
  let row := (r.val:ℤ)-(M/2:ℕ)
  let raw (k : JetBox a b) := chartJet hex sign row p k.1 k.2 t
  have eqn : (chartMatrix hex sign a b M T p).col (finProdFinEquiv (t,r)) =
      raw ∘ finProdFinEquiv.symm := funext (fun _ => chart_matrix_apply ..)
  rw [eqn,affine_height_reindex]
  have u := centered_row_bound hex odd r
  cases hex
  · apply square_column_height row p _ _ a b _ rs
    simpa [row] using u
  · simpa [raw,chartJet] using hex_column_height row sign p _ (by simpa [row] using u) a b t rs
theorem chart_matrix_arch {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) (a b M T : ℕ) (odd : M % 2 = 1) (p : Fin 2 → K)
    (near : ∀ i, ‖φ (p i)‖ ≤ 4) (t : Fin T) (r : Fin M) (k : Fin ((a + 1) * (b + 1))) :
    ‖φ (chartMatrix hex sign a b M T p k (finProdFinEquiv (t,r)))‖ ≤
      4^t.val * ((if hex then 1 else (5/4:ℝ))^a * (4*((M:ℝ)+4))^b) := by
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  let row := (r.val:ℤ)-(M/2:ℕ)
  have rb := centered_row_bound hex odd r
  rw [chart_matrix_apply]; change ‖φ (chartJet hex sign row p u.1 u.2 t)‖ ≤ _
  have B : 1 ≤ ((M:ℝ)+4)*4 := by linarith [Nat.cast_nonneg (α := ℝ) M]
  have hy := pow_le_pow_right₀ B (Nat.le_of_lt_succ u.2.isLt)
  have hx := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5/4) (Nat.le_of_lt_succ u.1.isLt)
  cases hex
  · simp only [chartJet,Bool.false_eq_true,ite_false,square_raw_map]
    apply (square_raw_arch row _ _ _ 4 (by norm_num) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr
  · simp only [chartJet,ite_true,one_pow,one_mul,hex_raw_map]
    apply (hex_raw_arch row _ _ _ _ 4 (by norm_num) (by cases sign <;> simp) (near 0) (near 1)
      (by simpa [row] using rb) u.1 u.2 t).trans
    rw [mul_comm (4:ℝ) (M+4)]
    gcongr
theorem chart_matrix_disk_entry {K : Type*} [Field K] [CharZero K] (hex sign : Bool)
    {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1) (p : Fin 2 → K)
    {i : ℤ × ℤ} (hi : i ∈ diskColumns hex M W) {l : ℕ} (hl : l < T)
    (k : Fin ((a + 1) * (b + 1))) :
    let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
    chartMatrix hex sign a b M T p k (diskJetIndex M T i l) =
      chartJet hex sign i.2 p u.1 u.2 l := by
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hi).1).2
  have pos : 0 ≤ i.2+(M/2:ℕ) := by omega
  have lt : (i.2+(M/2:ℕ)).toNat < M := by omega
  rw [diskJetIndex,chart_matrix_apply]
  dsimp only [Fin.ofNat]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt lt,Int.toNat_of_nonneg pos]
  simp
def chartPeriods (hex : Bool) : PeriodPair := if hex then CM.equianharmonic else CM.lemniscatic
def chartOmega (hex : Bool) : ℝ := if hex then CM.omegaRho else CM.varpi
def chartTheta (hex : Bool) : ℂ :=
  if hex then CM.etaRho/(CM.omegaRho:ℂ) else (Real.pi:ℂ)/(CM.varpi:ℂ)^2
def chartBeta (hex : Bool) : ℂ := (Real.pi:ℂ)/(chartOmega hex:ℂ)
def chartWeight (hex : Bool) (a b : ℕ) (z : ℂ) (t l : ℕ) : ℂ :=
  let L := chartPeriods hex
  let V := if hex then analyticJet L.weierstrassP z
           else analyticJet (fun w => -I/4 * L.derivWeierstrassP w) z
  coeff t (analyticJet (sigma L) z ^ (2*a+b) * V^l)
theorem chart_diagonal [hc7 : AnalyticData] (hex : Bool) {a b M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (t : ℕ) :
    1 ≤ ‖chartWeight hex a b (columnNode hex (chartOmega hex) s) t t‖ := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate]
    exact square_weight_diagonal m n _ t
  · simp only [ite_true] at hm
    subst j
    simp only [chartOmega,ite_true,hex_column_translate]
    exact hex_weight_diagonal m n _ t
theorem chart_matrix_node_error [hc7 : AnalyticData] {K : Type*} [Field K] [CharZero K] (φ : K →+* ℂ)
    (hex sign : Bool) {a b M W T : ℕ} [NeZero M] [NeZero T] (odd : M % 2 = 1)
    (p : Fin 2 → K) {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {t : ℕ} (ht : t < T)
    (k : Fin ((a + 1) * (b + 1))) (B R δ : ℝ)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1 : ℂ) else -1) * I)
    (par : ∀ i, ‖φ (p i)‖ ≤ 4) (hβ : ‖chartBeta hex‖ ≤ 4) (hθ : ‖chartTheta hex‖ ≤ 4)
    (dx : ‖chartBeta hex - φ (p 0)‖ ≤ δ) (dy : ‖chartTheta hex - φ (p 1)‖ ≤ δ)
    (node : ‖columnNode hex (chartOmega hex) s‖ + 1 ≤ R) (hB : 0 ≤ B)
    (bound : ∀ w : ℂ, ‖w‖≤R → ‖sigma (chartPeriods hex) w‖≤B) :
    let z := columnNode hex (chartOmega hex) s
    let F := analyticVector (chartPeriods hex) (chartTheta hex) a b
    ‖(((t.factorial:ℂ)⁻¹ • iteratedDeriv t F z) : EuclideanSpace ℂ _) k -
      ∑ l ∈ range (t+1), chartWeight hex a b z t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))‖ ≤
      (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*(M+4:ℝ))^b)*δ := by
  dsimp only
  rw [analyticVector_jet]
  let u := (finProdFinEquiv : JetBox a b ≃ _).symm k
  have xi := Nat.le_of_lt_succ u.1.isLt
  have yi := Nat.le_of_lt_succ u.2.isLt
  have sumEq :
      (∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartMatrix hex sign a b M T p k (diskJetIndex M T s l))) =
      ∑ l ∈ range (t+1), chartWeight hex a b (columnNode hex (chartOmega hex) s) t l *
        φ (chartJet hex sign s.2 p u.1 u.2 l) := by
    apply sum_congr rfl
    intro l hl
    rw [chart_matrix_disk_entry hex sign odd p hs ((Nat.le_of_lt_succ (mem_range.mp
        hl)).trans_lt ht)]
  rw [sumEq]
  obtain ⟨m,hm⟩ := column_translate_exists hex hs
  rcases s with ⟨j,n⟩
  have limits := mem_Icc.mp (mem_product.mp (mem_filter.mp hs).1).2
  let row : Fin M := ⟨(n+(M/2:ℕ)).toNat, by dsimp at limits; omega⟩
  have er : (row.val:ℤ)-(M/2:ℕ)=n := by dsimp [row] at *; omega
  have nr := centered_row_bound hex odd row
  rw [er] at nr
  cases hex
  · simp only [Bool.false_eq_true,ite_false,sub_zero] at hm
    subst j
    simp only [chartOmega,Bool.false_eq_true,ite_false,square_column_translate,chartJet,
      square_raw_map] at node ⊢
    exact square_node_error m n xi yi t _ _ _ _ _ _ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound
  · simp only [ite_true] at hm
    subst j
    have mapped : φ (if sign then (1:K) else -1) = (if sign then (1:ℂ) else -1) := by
      cases sign <;> simp
    simp only [chartOmega,ite_true,hex_column_translate,chartJet,hex_raw_map,mapped,
      one_pow,one_mul] at node ⊢
    apply hex_node_error m n (if sign then 1 else -1) (sgn rfl)
      (by cases sign <;> norm_num) xi yi t _ _ B R (M:ℝ) δ hβ hθ (par 0) (par 1) dx dy
      (by simpa using nr) node hB bound
end GammaMeasure
end
-- GammaDiskDifferences
section
namespace GammaMeasure
open Finset
def latticeSquare (hex : Bool) (v : ℤ × ℤ) : ℤ :=
  v.1^2 + v.2^2 - (if hex then v.1*v.2 else 0)
def translateIndex (hex : Bool) (i : ℤ × ℤ) : ℤ × ℤ :=
  ((i.1+(if hex then i.2 else 0))/2,i.2)
theorem translateIndex_recovers (hex : Bool) {M W : ℕ} {i : ℤ × ℤ}
    (hi : i ∈ diskColumns hex M W) :
    i.1 = 2*(translateIndex hex i).1 - (if hex then i.2 else 0)+1 := by
  obtain ⟨m,hm⟩ := column_translate_exists hex hi
  simp only [translateIndex]
  omega
theorem translateIndex_injective (hex : Bool) {M W : ℕ} :
    Set.InjOn (translateIndex hex) (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro i hi j hj e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  change i.2 = j.2 at ey
  have a := translateIndex_recovers hex hi
  have b := translateIndex_recovers hex hj
  exact Prod.ext (by rw [a,b,ex,ey]) ey
theorem difference_injection (hex : Bool) {M W : ℕ} (s : ℤ × ℤ) :
    Set.InjOn (fun i => translateIndex hex i-translateIndex hex s)
      (diskColumns hex M W : Set (ℤ × ℤ)) := by
  intro _ hi _ hj h
  exact translateIndex_injective hex hi hj (sub_left_inj.mp h)
theorem difference_norm (hex : Bool) {M W : ℕ} {s i : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) (hi : i ∈ diskColumns hex M W) (ω : ℝ) :
    ‖columnNode hex ω i-columnNode hex ω s‖^2 =
      ω^2*(latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
  have ei := translateIndex_recovers hex hi
  have es := translateIndex_recovers hex hs
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  cases hex <;> simp only [Bool.false_eq_true,ite_false,ite_true,sub_zero] at ei es <;>
    simp only [latticeSquare,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_pow,columnNode,ordinate,nodeScale,ite_true,Bool.false_eq_true,ite_false,
      Int.cast_one,Int.cast_ofNat,sub_zero]
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2)
    ring
  · rw [ei,es]
    push_cast
    change _ = ω^2*((_ - _)^2 + ((i.2:ℝ)-s.2)^2 - (_ - _)*((i.2:ℝ)-s.2))
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
def shortLatticeVectors (hex : Bool) : Finset (ℤ × ℤ) :=
  ((Icc (-16) 16) ×ˢ (Icc (-16) 16)).filter (fun v =>
    1 ≤ latticeSquare hex v ∧ latticeSquare hex v ≤ 64)
theorem short_vector_complete (hex : Bool) (v : ℤ × ℤ) :
    v ∈ shortLatticeVectors hex ↔ v ≠ 0 ∧ latticeSquare hex v ≤ 64 := by
  have lower (ne : v ≠ 0) : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  have twice : v.1^2+v.2^2 ≤ 2*latticeSquare hex v := by
    cases hex <;> simp [latticeSquare] <;> nlinarith [sq_nonneg (v.1-v.2),sq_nonneg
        v.1,sq_nonneg v.2]
  simp only [shortLatticeVectors,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨fun e => by subst v; cases hex <;> norm_num [latticeSquare] at h, h.2⟩
  · rintro ⟨ne,le⟩
    refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,lower ne,le⟩ <;>
      nlinarith [sq_nonneg v.1,sq_nonneg v.2,sq_nonneg (v.1-8),sq_nonneg (v.1+8),
        sq_nonneg (v.2-8),sq_nonneg (v.2+8)]
def latticeSpacing (hex : Bool) : ℝ := if hex then Real.sqrt 3/2 else 1
theorem spacing_pos (hex : Bool) : 0 < latticeSpacing hex := by cases hex <;> simp [latticeSpacing]
theorem difference_count_radius (hex : Bool) (I : Finset (ℤ × ℤ)) {R : ℝ}
    (hr : 0 < R) (nonzero : (0 : ℤ × ℤ) ∉ I)
    (radius : ∀ i ∈ I, (latticeSquare hex i : ℝ) ≤ R ^ 2) :
    (I.card:ℝ)+1 ≤ Real.pi/latticeSpacing hex*(R+9/10)^2 := by
  let offset := fun j : ℤ => if hex then (j:ℝ)/2 else 0
  have small : latticeSpacing hex ≤ 1 := by
    cases hex
    · norm_num [latticeSpacing]
    · simp only [latticeSpacing,ite_true]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have count := lattice_disk_count (insert 0 I) offset hr (spacing_pos hex) small (by
    intro i hi
    have bound : (latticeSquare hex i:ℝ) ≤ R^2 := by
      rcases mem_insert.mp hi with h|h
      · subst i; cases hex <;> simpa [latticeSquare] using sq_nonneg R
      · exact radius i h
    apply le_trans _ bound
    cases hex
    · simp [latticeSquare,latticeSpacing,offset]
    · simp [latticeSquare,latticeSpacing,offset]
      nlinarith only [show Real.sqrt 3 ^2 * (i.2:ℝ)^2 = 3*(i.2:ℝ)^2 by
        rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]])
  simpa [nonzero] using count
end GammaMeasure
end
-- GammaChartScalars
section
namespace GammaMeasure
open Real
private theorem gamma_chord (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    Gamma (a * x + b * y) ≤ a * Gamma x + b * Gamma y :=
  convexOn_Gamma.2 (x := x) (y := y) hx hy ha hb hs
private theorem gamma_lower_chord {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    1 ≤ (1 + x * (1 - x)) * x * Gamma x := by
  have h := gamma_chord (x + 1) (x + 1 + 1) x (1 - x)
    (by linarith) (by linarith) hx.le (by linarith) (by ring)
  rw [show x * (x + 1) + (1 - x) * (x + 1 + 1) = 2 by ring,
    show Gamma 2 = 1 by simp,
    Gamma_add_one (by linarith : x + 1 ≠ 0), Gamma_add_one hx.ne'] at h
  linarith only [h]
private theorem gamma_upper_chord {x : ℝ} (hx : 0 < x) (hu : x ≤ 1 / 2) :
    x * Gamma x ≤ 1 - 2 * x + x * sqrt π := by
  have h := gamma_chord 1 (1 / 2 + 1) (1 - 2 * x) (2 * x)
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by ring)
  rw [show (1 - 2 * x) * 1 + 2 * x * (1 / 2 + 1) = x + 1 by ring,
    Gamma_add_one hx.ne', Gamma_one, Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Gamma_one_half_eq] at h
  linarith only [h]
theorem chart_period_bounds (hex : Bool) :
    2 ≤ chartOmega hex ∧ 6 * chartOmega hex / π < 8 := by
  have sp := Real.sq_sqrt Real.pi_pos.le
  have s2 := Real.sq_sqrt (show 0 ≤ 2 * π by positivity)
  have upper : sqrt π < 9 / 5 := by nlinarith [pi_lt_d4, sqrt_nonneg π]
  cases hex
  · change 2 ≤ Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π)) ∧ _
    change _ ∧ 6 * (Gamma (1 / 4) ^ 2 / (2 * sqrt (2 * π))) / π < 8
    have lo := gamma_lower_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 4) (by norm_num) (by norm_num)
    have g1 : (33 / 10 : ℝ) ≤ Gamma (1 / 4) := by linarith
    have g2 : Gamma (1 / 4) ≤ 4 := by linarith
    have z1 : 2 < sqrt (2 * π) := by nlinarith [sqrt_nonneg (2 * π), pi_gt_three]
    have z2 : sqrt (2 * π) < 13 / 5 := by nlinarith [pi_lt_d4]
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 2]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 2,
        mul_lt_mul_of_pos_left z1 pi_pos, pi_gt_three]
  · change 2 ≤ Gamma (1 / 3) ^ 3 / (2 * π) ∧ _
    change _ ∧ 6 * (Gamma (1 / 3) ^ 3 / (2 * π)) / π < 8
    have lo := gamma_lower_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have hi := gamma_upper_chord (x := 1 / 3) (by norm_num) (by norm_num)
    have g1 : (12 / 5 : ℝ) ≤ Gamma (1 / 3) := by linarith
    have g2 : Gamma (1 / 3) ≤ 14 / 5 := by linarith
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      nlinarith [pow_le_pow_left₀ (by norm_num) g1 3, pi_lt_d4]
    · rw [div_lt_iff₀ pi_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (Gamma_pos_of_pos (by norm_num)).le g2 3,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) pi_gt_three.le 2]
theorem spacing_bounds (hex : Bool) :
    3 / 4 ≤ latticeSpacing hex ∧ latticeSpacing hex ≤ 1 := by
  cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
  · norm_num
  · constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg 3]
end GammaMeasure
end
-- GammaUniformTiles
section
namespace GammaMeasure.UniformLaw
open Complex Finset Real
def rowOffset (hex : Bool) : ℝ := if hex then latticeSpacing hex / 3 else 0
private theorem off_bounds (hex : Bool) :
    0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
  have := spacing_pos hex
  cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith
theorem tile_components (hex : Bool) (s n : ℤ) :
    (columnNode hex 1 (s,n)).re = s/2 ∧
    (columnNode hex 1 (s,n)).im = latticeSpacing hex*n + rowOffset hex := by
  constructor <;> cases hex <;> simp [columnNode,nodeScale,ordinate,latticeSpacing,rowOffset] <;>
    ring
def inTile (hex : Bool) (i : ℤ × ℤ) (z : ℂ) : Prop :=
  |z.re - (columnNode hex 1 i).re| ≤ 1/2 ∧
    |z.im - (columnNode hex 1 i).im| ≤ latticeSpacing hex/2
def padding (hex : Bool) : ℝ := Real.sqrt (1 + latticeSpacing hex^2)/2
private theorem tile_distance {hex : Bool} {i : ℤ × ℤ} {z : ℂ} (h : inTile hex i z) :
    ‖z-columnNode hex 1 i‖ ≤ padding hex := by
  have v := spacing_pos hex
  obtain ⟨hx,hy⟩ := h
  have x2 := sq_le_sq.mpr (hx.trans_eq (abs_of_pos (by norm_num)).symm)
  have y2 := sq_le_sq.mpr (hy.trans_eq (abs_of_pos (by positivity)).symm)
  have eqn := Complex.sq_norm (z-columnNode hex 1 i)
  rw [Complex.normSq_apply] at eqn
  simp only [sub_re, sub_im] at eqn
  dsimp [padding]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2),
    sqrt_nonneg (1 + latticeSpacing hex^2)]
theorem inside_tiles (hex : Bool) (k W : ℕ) {z : ℂ}
    (disk : ‖z‖ ≤ (W : ℝ) / 2 - padding hex)
    (strip : |z.im| ≤ (k : ℝ) * latticeSpacing hex) :
    ∃ i ∈ diskColumns hex (2 * k + 1) W, inTile hex i z := by
  let v := latticeSpacing hex
  let off := rowOffset hex
  let n := round ((z.im-off)/v)
  let parity : ℤ := (1 - (if hex then n else 0)) % 2
  let j := round (z.re - (parity:ℝ)/2)
  let s := 2*j + parity
  have vp : 0 < v := spacing_pos hex
  have ⟨op,ou⟩ : 0 ≤ off ∧ off ≤ v/3 := off_bounds _
  have yn : |z.im-(v*n+off)| ≤ v/2 := by
    have rr := abs_sub_round ((z.im-off)/v)
    have ident : z.im-(v*n+off) = (((z.im-off)/v)-n)*v := by field_simp; ring
    rw [ident,abs_mul,abs_of_pos vp]
    linarith [mul_le_mul_of_nonneg_right rr vp.le]
  have xn : |z.re - (s:ℝ)/2| ≤ 1/2 := by
    have rr := abs_sub_round (z.re - (parity:ℝ)/2)
    convert! rr using 2
    dsimp [s,j]; push_cast; ring
  have tile : inTile hex (s,n) z := by
    simpa only [inTile, (tile_components hex s n).1,(tile_components hex s n).2] using
      And.intro xn yn
  have node : ‖columnNode hex 1 (s,n)‖ ≤ (W:ℝ)/2 := by
    have tr := norm_sub_le z (z-columnNode hex 1 (s,n))
    rw [sub_sub_cancel] at tr
    linarith [tile_distance tile]
  have horizontal : -(W:ℤ) ≤ s ∧ s ≤ W := by
    have side := (Complex.abs_re_le_norm (columnNode hex 1 (s,n))).trans node
    rw [(tile_components hex s n).1, abs_le] at side
    constructor
    · exact_mod_cast (by linarith : -(W:ℝ) ≤ (s:ℝ))
    · exact_mod_cast (by linarith : (s:ℝ) ≤ W)
  have vertical : -(k:ℤ) ≤ n ∧ n ≤ k := by
    obtain ⟨yl,yu⟩ := abs_le.mp yn
    obtain ⟨sl,su⟩ := abs_le.mp strip
    have lo : -(k:ℝ)-1 < n := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have hi : (n:ℝ) < (k:ℝ)+1 := by
      apply lt_of_mul_lt_mul_left (a := v)
      · dsimp [v] at *
        nlinarith
      · positivity
    have l : -(k:ℤ)-1 < n := by exact_mod_cast lo
    have u : n < (k:ℤ)+1 := by exact_mod_cast hi
    omega
  refine ⟨(s,n),?_,tile⟩
  simp only [diskColumns,mem_filter,mem_product,mem_Icc,show (2*k+1)/2 = k by omega]
  refine ⟨⟨horizontal,vertical⟩,?_,?_⟩
  · dsimp [s,parity]; omega
  · have en := column_node_norm_sq hex 1 (s,n)
    simp only [one_pow,one_mul] at en
    have upper := pow_le_pow_left₀ (norm_nonneg _) node 2
    exact_mod_cast (by nlinarith : (diskEnergy hex s n:ℝ) ≤ 9*(W:ℝ)^2)
theorem tiles_inside (hex : Bool) (k W : ℕ) {i : ℤ × ℤ}
    (mem : i ∈ diskColumns hex (2 * k + 1) W) {z : ℂ} (tile : inTile hex i z) :
    ‖z‖ ≤ (W:ℝ)/2 + padding hex ∧
      |z.im| ≤ (k : ℝ) * latticeSpacing hex + latticeSpacing hex/2 + rowOffset hex := by
  constructor
  · have node := column_node_in_disk hex zero_le_one mem
    have tr := norm_add_le (z-columnNode hex 1 i) (columnNode hex 1 i)
    rw [sub_add_cancel] at tr
    linarith [tile_distance tile]
  · obtain ⟨_,rows⟩ := mem_product.mp (mem_filter.mp mem).1
    have yr := mem_Icc.mp rows
    rw [show (2*k+1)/2=k by omega] at yr
    have rn : |(i.2:ℝ)| ≤ k := by exact_mod_cast (abs_le.mpr yr : |i.2| ≤ (k:ℤ))
    have v := spacing_pos hex
    have o := (off_bounds hex).1
    have tr := abs_add_le (z.im - (columnNode hex 1 i).im) ((columnNode hex 1 i).im)
    rw [sub_add_cancel] at tr
    have c := (tile_components hex i.1 i.2).2
    have loc := tile.2
    have b := abs_add_le (latticeSpacing hex*i.2) (rowOffset hex)
    rw [abs_mul, abs_of_pos v, abs_of_nonneg o] at b
    rw [c] at tr loc
    linarith [mul_le_mul_of_nonneg_left rn v.le]
end GammaMeasure.UniformLaw
end
-- GammaUniformArea
section
namespace GammaMeasure.UniformLaw
open Finset Real Set MeasureTheory
open scoped Interval
def clipArea (R h : ℝ) :=
  let u := arcsin (h/R)
  R^2*(2*u + sin (2*u))
private def region (R h : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun y => -chord R y) (chord R) (Set.Icc (-h) h)
private theorem region_area {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (volume.prod volume) (region R h) = ENNReal.ofReal (clipArea R h) := by
  have c : Continuous (chord R) := by unfold chord; fun_prop
  have id : ((chord R) - fun y => -chord R y) = fun y => 2*chord R y := by
    ext y; simp; ring
  rw [region, volume_regionBetween_eq_integral (μ := volume) (f := fun y => -chord R y)
    c.neg.continuousOn.integrableOn_Icc
    c.continuousOn.integrableOn_Icc measurableSet_Icc (fun y _ => by
      have := sqrt_nonneg (R^2-y^2); dsimp [chord]; linarith)]
  congr 1
  rw [id, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).1
private def rect (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Set.Icc (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Set.Icc (w.re-1/2) (w.re+1/2)
private theorem rect_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rect hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rect, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]
theorem clipped_count_lower (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : R ≤ (W : ℝ) / 2 - padding hex) (rows : h ≤ (k : ℝ) * latticeSpacing hex) :
    clipArea R h ≤ (diskColumns hex (2*k+1) W).card * latticeSpacing hex := by
  let I := diskColumns hex (2*k+1) W
  have incl : region R h ⊆ ⋃ i ∈ I, rect hex i := by
    rintro ⟨y,x⟩ ⟨⟨lo,hi⟩,xl,xh⟩
    let z : ℂ := ⟨x,y⟩
    have yc : |y| ≤ R := (abs_le.mpr ⟨lo,hi⟩).trans cap
    have sq : 0 ≤ R^2-y^2 := by
      have := sq_le_sq.mpr (yc.trans_eq (abs_of_pos rp).symm)
      linarith
    have xc : |x| ≤ chord R y := abs_le.mpr ⟨xl.le,xh.le⟩
    have xs := sq_le_sq.mpr (xc.trans_eq (abs_of_nonneg (sqrt_nonneg _)).symm)
    have norm : ‖z‖ ≤ R := by
      have eqn := Complex.sq_norm z
      change ‖z‖^2=x*x+y*y at eqn
      change x^2 ≤ (sqrt (R^2-y^2))^2 at xs
      nlinarith [Real.sq_sqrt sq]
    obtain ⟨i,mem,hz⟩ := inside_tiles hex k W (z := z) (norm.trans radius)
      ((abs_le.mpr ⟨lo,hi⟩).trans rows)
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨mem, ?_⟩⟩
    have ⟨a,b⟩ := abs_le.mp hz.1
    have ⟨c,d⟩ := abs_le.mp hz.2
    change (_ ≤ y ∧ y ≤ _) ∧ (_ ≤ x ∧ x ≤ _)
    change _ ≤ x - _ at a
    change x - _ ≤ _ at b
    change _ ≤ y - _ at c
    change y - _ ≤ _ at d
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have bound := (measure_mono (μ := volume.prod volume) incl).trans
    (measure_biUnion_finset_le I (rect hex))
  simp only [rect_area, Finset.sum_const, nsmul_eq_mul, region_area rp hp cap] at bound
  have := spacing_pos hex
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ (I.card:ℝ)*latticeSpacing hex)).1
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact bound
private def rectOpen (hex : Bool) (i : ℤ × ℤ) : Set (ℝ × ℝ) :=
  let w := columnNode hex 1 i
  Ioo (w.im-latticeSpacing hex/2) (w.im+latticeSpacing hex/2) ×ˢ
    Ioo (w.re-1/2) (w.re+1/2)
private theorem rectOpen_area (hex : Bool) (i : ℤ × ℤ) :
    (volume.prod volume) (rectOpen hex i) = ENNReal.ofReal (latticeSpacing hex) := by
  rw [rectOpen, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  norm_num [show ∀ a b : ℝ, a+b/2-(a-b/2)=b from fun _ _ => by ring]
private theorem interior_disjoint (hex : Bool) (k W : ℕ) :
    Set.PairwiseDisjoint (diskColumns hex (2*k+1) W : Set (ℤ × ℤ)) (rectOpen hex) := by
  intro i hi j hj ne
  apply Set.disjoint_left.mpr
  rintro ⟨y,x⟩ ⟨⟨yi,iy⟩,xi,ix⟩ ⟨⟨yj,jy⟩,xj,jx⟩
  have parI := (Finset.mem_filter.mp hi).2.1
  have parJ := (Finset.mem_filter.mp hj).2.1
  obtain ⟨xi',yi'⟩ := tile_components hex i.1 i.2
  obtain ⟨xj',yj'⟩ := tile_components hex j.1 j.2
  change (columnNode hex 1 i).im - _ < y at yi
  change y < (columnNode hex 1 i).im + _ at iy
  change (columnNode hex 1 j).im - _ < y at yj
  change y < (columnNode hex 1 j).im + _ at jy
  rw [yi'] at yi iy
  rw [yj'] at yj jy
  have v := spacing_pos hex
  have low : (i.2:ℝ) < (j.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have high : (j.2:ℝ) < (i.2:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left (a := latticeSpacing hex) <;> nlinarith
  have low' : i.2 < j.2+1 := by exact_mod_cast low
  have high' : j.2 < i.2+1 := by exact_mod_cast high
  have eqy : i.2=j.2 := by omega
  change (columnNode hex 1 i).re - _ < x at xi
  change x < (columnNode hex 1 i).re + _ at ix
  change (columnNode hex 1 j).re - _ < x at xj
  change x < (columnNode hex 1 j).re + _ at jx
  rw [xi'] at xi ix
  rw [xj'] at xj jx
  have lx : i.1 < j.1 + 2 := by exact_mod_cast (by linarith : (i.1:ℝ) < (j.1:ℝ)+2)
  have ux : j.1 < i.1 + 2 := by exact_mod_cast (by linarith : (j.1:ℝ) < (i.1:ℝ)+2)
  rw [eqy] at parI
  exact ne (Prod.ext (by omega) eqy)
private theorem open_tiles_subset (hex : Bool) (k W : ℕ) {R h : ℝ}
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (⋃ i ∈ diskColumns hex (2*k+1) W, rectOpen hex i) ⊆ region R h := by
  rintro ⟨y,x⟩ mem
  obtain ⟨i,mem⟩ := mem_iUnion.mp mem
  obtain ⟨ok,⟨⟨yl,yh⟩,xl,xh⟩⟩ := mem_iUnion.mp mem
  let z : ℂ := ⟨x,y⟩
  have tile : inTile hex i z := by
    change (columnNode hex 1 i).im - _ < y at yl
    change y < (columnNode hex 1 i).im + _ at yh
    change (columnNode hex 1 i).re - _ < x at xl
    change x < (columnNode hex 1 i).re + _ at xh
    change |x-_| ≤ _ ∧ |y-_| ≤ _
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨disk,strip⟩ := tiles_inside hex k W ok tile
  have norm := disk.trans_lt radius
  have sq := pow_lt_pow_left₀ norm (norm_nonneg z) (by decide : 2 ≠ 0)
  have eqn := Complex.sq_norm z
  change ‖z‖^2=x*x+y*y at eqn
  have xx : x^2 < R^2-y^2 := by linarith only [sq,eqn]
  have side : |x| < chord R y := (Real.lt_sqrt (abs_nonneg x)).2 (by simpa using xx)
  exact ⟨abs_le.mp (strip.trans rows),abs_lt.mp side⟩
theorem clipped_count_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    (diskColumns hex (2*k+1) W).card * latticeSpacing hex ≤ clipArea R h := by
  let I := diskColumns hex (2*k+1) W
  have incl := open_tiles_subset hex k W radius rows
  have comparison := measure_mono (μ := volume.prod volume) incl
  rw [measure_biUnion_finset (interior_disjoint hex k W)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo),region_area rp hp cap] at comparison
  simp only [rectOpen_area, Finset.sum_const, nsmul_eq_mul] at comparison
  have normed := ENNReal.toReal_mono ENNReal.ofReal_ne_top comparison
  have ar : 0 ≤ clipArea R h := by
    rw [clipArea, ← (chord_integrals rp hp cap).1]
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x _
    exact mul_nonneg (by norm_num) (sqrt_nonneg _)
  simpa [ENNReal.toReal_mul, (spacing_pos hex).le, ar] using normed
private def weight (p : ℝ × ℝ) := p.1^2+p.2^2
private theorem weight_box_integrable {a b c d : ℝ} :
    IntegrableOn weight (Set.Icc a b ×ˢ Set.Icc c d) (volume.prod volume) := by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold weight
  fun_prop
private theorem weighted_box (y x v : ℝ) (vp : 0 < v) :
    ∫ p in Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2),
      weight p ∂volume.prod volume = v*(y^2+x^2+(1+v^2)/12) := by
  have integ : IntegrableOn weight
      (Ioo (y-v/2) (y+v/2) ×ˢ Ioo (x-1/2) (x+1/2)) (volume.prod volume) :=
    weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [setIntegral_prod _ integ]
  have inner (w : ℝ) : (∫ u in Ioo (x-1/2) (x+1/2), weight (w,u)) = w^2 + x^2 + 1/12 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : x-1/2 ≤ x+1/2)]
    change (∫ u in x-1/2..x+1/2, w^2+u^2) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
      intervalIntegral.integral_const,integral_pow]
    simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
    ring
  simp_rw [inner]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : y-v/2 ≤ y+v/2)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    intervalIntegrable_const, intervalIntegral.integral_add
      ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..)
      intervalIntegrable_const,
    integral_pow, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
  ring
private theorem region_integrable {R h : ℝ} (rp : 0 ≤ R) :
    IntegrableOn weight (region R h) (volume.prod volume) := by
  apply (weight_box_integrable (a := -h) (b := h) (c := -R) (d := R)).mono_set
  rintro ⟨y,x⟩ ⟨hy,xl,xu⟩
  have ch : chord R y ≤ R := sqrt_le_iff.mpr ⟨rp, by linarith [sq_nonneg y]⟩
  exact ⟨hy, by dsimp at xl xu ch ⊢; exact ⟨by linarith,by linarith⟩⟩
def clipMoment (R h : ℝ) :=
  let u := arcsin (h/R)
  R^4*(u + sin (2*u)/3 - sin (4*u)/12)
private theorem region_moment {R h : ℝ} (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R) :
    (∫ p in region R h, weight p ∂volume.prod volume) = clipMoment R h := by
  classical
  have ct : Continuous (chord R) := by unfold chord; fun_prop
  have meas : MeasurableSet (region R h) :=
    measurableSet_regionBetween ct.neg.measurable ct.measurable measurableSet_Icc
  rw [← integral_indicator meas,
    integral_prod _ ((integrable_indicator_iff meas).2 (region_integrable rp.le))]
  have slice (y : ℝ) :
      (∫ x : ℝ, (region R h).indicator weight (y,x)) =
        (Set.Icc (-h) h).indicator (chordEnergy R) y := by
    by_cases hy : y ∈ Set.Icc (-h) h
    · rw [Set.indicator_of_mem hy]
      let w := chord R y
      have pos : 0 ≤ w := sqrt_nonneg _
      have eqn : (fun x : ℝ => (region R h).indicator weight (y,x)) =
          (Ioo (-w) w).indicator (fun x => y^2+x^2) := by
        funext x
        by_cases hx : x ∈ Ioo (-w) w
        · exact (Set.indicator_of_mem (show (y,x) ∈ region R h from ⟨hy,hx⟩) _).trans
            (Set.indicator_of_mem hx (fun x : ℝ => y^2+x^2)).symm
        · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (by
            exact fun m => hx m.2 : (y,x) ∉ region R h)]
      rw [eqn,integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -w ≤ w), intervalIntegral.integral_add
          intervalIntegrable_const
          ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable ..),
        intervalIntegral.integral_const,integral_pow]
      change _ = 2*w^3/3+2*y^2*w
      simp only [smul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
      ring
    · rw [Set.indicator_of_notMem hy]
      have eqn (x : ℝ) : (region R h).indicator weight (y,x) = 0 :=
        Set.indicator_of_notMem (fun (m : (y,x) ∈ region R h) => hy m.1) _
      simp_rw [eqn]
      simp
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -h ≤ h)]
  exact (chord_integrals rp hp cap).2
theorem clipped_node_energy_upper (hex : Bool) (k W : ℕ) {R h : ℝ}
    (rp : 0 < R) (hp : 0 ≤ h) (cap : h ≤ R)
    (radius : (W : ℝ) / 2 + padding hex < R)
    (rows : (k : ℝ) * latticeSpacing hex + latticeSpacing hex / 2 + rowOffset hex ≤ h) :
    let I := diskColumns hex (2*k+1) W
    latticeSpacing hex * ((∑ i ∈ I, ‖columnNode hex 1 i‖^2) +
      I.card*((1+latticeSpacing hex^2)/12)) ≤ clipMoment R h := by
  intro I
  have incl := open_tiles_subset hex k W radius rows
  have reg := region_integrable (h := h) rp.le
  have cmp := setIntegral_mono_set reg (Filter.Eventually.of_forall
    (fun p => (by dsimp [weight]; positivity : 0 ≤ weight p))) (Filter.Eventually.of_forall (fun _ => @incl _))
  change (∫ z in ⋃ i ∈ I, rectOpen hex i, weight z ∂volume.prod volume) ≤ _ at cmp
  rw [region_moment rp hp cap, integral_biUnion_finset I (s := rectOpen hex)
    (fun i _ => measurableSet_Ioo.prod measurableSet_Ioo) (interior_disjoint hex k W)
    (fun i _ => weight_box_integrable.mono_set (Set.prod_mono Ioo_subset_Icc_self
      Ioo_subset_Icc_self))] at cmp
  change (∑ i ∈ I, ∫ p in rectOpen hex i, weight p ∂volume.prod volume) ≤ _ at cmp
  have each (i : ℤ × ℤ) : (∫ p in rectOpen hex i, weight p ∂volume.prod volume) =
      latticeSpacing hex * (‖columnNode hex 1 i‖^2 + (1+latticeSpacing hex^2)/12) := by
    rw [rectOpen,weighted_box _ _ _ (spacing_pos hex),Complex.sq_norm]
    simp only [Complex.normSq_apply]
    ring
  simpa only [each, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] using cmp
end GammaMeasure.UniformLaw
end
-- GammaDiskOrder
section
namespace GammaMeasure
open Finset Real
def lengthOrder (hex : Bool) (I : Finset (ℤ × ℤ)) : Fin I.card ≃ I :=
  let e : Fin I.card ≃ I := (I.equivFin).symm
  (Tuple.sort (fun j => latticeSquare hex (e j))).trans e
theorem lengthOrder_mono (hex : Bool) (I : Finset (ℤ × ℤ)) :
    Monotone (fun j => latticeSquare hex (lengthOrder hex I j)) := by
  exact Tuple.monotone_sort (fun j : Fin I.card => latticeSquare hex ((I.equivFin.symm j):ℤ × ℤ))
theorem lengthOrder_count (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) (a : ℤ) :
    j.val < (I.filter (fun i => latticeSquare hex i ≤ a)).card ↔
      latticeSquare hex (lengthOrder hex I j) ≤ a := by
  let e := lengthOrder hex I
  have count : (univ.filter (fun k : Fin I.card => latticeSquare hex (e k) ≤ a)).card =
      (I.filter (fun i => latticeSquare hex i ≤ a)).card := by
    apply Finset.card_bij (fun x _ => (e x).val)
    · intro x hx; exact mem_filter.mpr ⟨(e x).property,(mem_filter.mp hx).2⟩
    · intro i _ j _ he; exact e.injective (Subtype.ext he)
    · intro y hy
      obtain ⟨mem,le⟩ := mem_filter.mp hy
      refine ⟨e.symm ⟨y,mem⟩,?_,?_⟩ <;> simp [le]
  rw [←count]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (lengthOrder_mono hex I)
def orderedRadius (hex : Bool) (I : Finset (ℤ × ℤ)) (j : Fin I.card) : ℝ :=
  sqrt (latticeSquare hex (lengthOrder hex I j):ℝ)
theorem ordered_radius_lower (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    sqrt (((j.val:ℝ)+2)/(π/latticeSpacing hex)) - 9/10 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have nz : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have pos : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact nz (Prod.ext h.1 h.2)
  have rp : 0 < orderedRadius hex I j := Real.sqrt_pos.mpr (by exact_mod_cast (by omega :
      0<latticeSquare hex v))
  let A := I.filter (fun u => latticeSquare hex u ≤ latticeSquare hex v)
  have idx : j.val < A.card := (lengthOrder_count hex I j _).mpr le_rfl
  have sq := Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ latticeSquare hex v) :
      (0:ℝ)≤latticeSquare hex v)
  have count := difference_count_radius hex A rp (fun h => hI (mem_filter.mp h).1) (by
    intro i hi
    change _ ≤ sqrt (latticeSquare hex v:ℝ)^2
    rw [sq]
    exact_mod_cast (mem_filter.mp hi).2)
  have bound : (j.val:ℝ)+2 ≤ π/latticeSpacing hex*(orderedRadius hex I j+9/10)^2 := by
    have d : (j.val:ℝ)+1 ≤ A.card := by exact_mod_cast idx
    linarith
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (div_pos Real.pi_pos (spacing_pos hex))]
  linarith
theorem ordered_short_prefix (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) :
    let S := shortLatticeVectors hex
    if h : j.val < S.card then
      orderedRadius hex S ⟨j.val,h⟩ ≤ orderedRadius hex I j
    else 8 < orderedRadius hex I j := by
  intro S
  let b := latticeSquare hex (lengthOrder hex I j)
  have idx : j.val < (I.filter (fun u => latticeSquare hex u ≤ b)).card :=
    (lengthOrder_count hex I j b).mpr le_rfl
  have cnt (le : b≤64) : j.val < (S.filter (fun u => latticeSquare hex u ≤ b)).card := by
    apply idx.trans_le
    apply Finset.card_le_card
    intro u hu
    obtain ⟨mem,ub⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(short_vector_complete hex u).mpr ⟨fun eq => hI (eq ▸ mem),
      ub.trans le⟩,ub⟩
  split
  · rename_i h
    apply Real.sqrt_le_sqrt
    apply Int.cast_le.mpr
    by_cases le : b≤64
    · exact (lengthOrder_count hex S ⟨j.val,h⟩ b).mp (cnt le)
    · exact ((short_vector_complete hex _).mp (lengthOrder hex S ⟨j.val,h⟩).property).2.trans
        (by omega)
  · rename_i h
    have neg : ¬ b≤64 := fun le => h ((cnt le).trans_le (Finset.card_filter_le ..))
    have high : (64:ℝ)<(b:ℝ) := by exact_mod_cast (by omega : 64<b)
    change 8 < sqrt (b:ℝ)
    exact Real.lt_sqrt_of_sq_lt (by linarith)
def tailRadius (hex : Bool) (x : ℝ) : ℝ :=
  max 8 (sqrt ((x+1)/(π/latticeSpacing hex))-9/10)
theorem tailRadius_monotone (hex : Bool) : Monotone (tailRadius hex) := by
  intro x y h
  unfold tailRadius
  gcongr
  exact div_pos Real.pi_pos (spacing_pos hex) |>.le
theorem ordered_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) (beyond : (shortLatticeVectors hex).card ≤ j.val) :
    tailRadius hex ((j.val:ℝ)+1) ≤ orderedRadius hex I j := by
  have short := ordered_short_prefix hex I hI j
  simp only [Nat.not_lt.mpr beyond,↓reduceDIte] at short
  apply max_le short.le
  simpa only [add_assoc,one_add_one_eq_two] using ordered_radius_lower hex I hI j
theorem forward_lattice_tail (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (cut n : ℕ) (start : (shortLatticeVectors hex).card ≤ cut) (stop : cut + n ≤ I.card)
    (F : ℝ → ℝ) (mono : MonotoneOn F (Set.Ici 8)) :
    (∫ x : ℝ in (cut:ℝ)..((cut:ℝ)+n), F (tailRadius hex x)) ≤
      ∑ i : Fin n, F (orderedRadius hex I ⟨cut+i.val,by omega⟩) := by
  have h : Monotone (fun x => F (tailRadius hex x)) := by
    intro x y le
    have low (t : ℝ) : 8 ≤ tailRadius hex t := le_max_left _ _
    exact mono (low x) (low y) (tailRadius_monotone hex le)
  have b := MonotoneOn.integral_le_sum (a := n) (x₀ := (cut:ℝ))
    (h.monotoneOn (s := Set.Icc (cut:ℝ) ((cut:ℝ)+n)))
  apply b.trans
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  let j : Fin I.card := ⟨cut+i.val,by omega⟩
  have order := ordered_tail hex I hI j (by dsimp [j]; omega)
  have arg : (cut:ℝ) + ((i.val+1:ℕ):ℝ) = j.val+1 := by simp [j]; ring
  change F (tailRadius hex _) ≤ F (orderedRadius hex I j)
  rw [arg]
  have low : 8 ≤ tailRadius hex ((j.val:ℝ)+1) := le_max_left _ _
  exact mono low (low.trans order) order
end GammaMeasure
end
-- GammaTailIntegral
section
namespace GammaMeasure
open Real Set
open scoped Interval
inductive TailMoment | logarithm | reciprocal | reciprocalSquare
def TailMoment.weight (mode : TailMoment) (u : ℝ) : ℝ := match mode with
  | .logarithm => log u
  | .reciprocal => 1/u
  | .reciprocalSquare => 1/u^2
def TailMoment.primitive (mode : TailMoment) (c u : ℝ) : ℝ := match mode with
  | .logarithm => u^2*(log u/2-1/4)+c*u*(log u-1)
  | .reciprocal => u+c*log u
  | .reciprocalSquare => log u-c/u
theorem weighted_primitive (mode : TailMoment) {u : ℝ} (hu : 0 < u) (c : ℝ) :
    HasDerivAt (mode.primitive c) ((u+c)*mode.weight u) u := by
  have x := hasDerivAt_id u
  have logx := Real.hasDerivAt_log hu.ne'
  have con (z : ℝ) := hasDerivAt_const u z
  cases mode
  · convert! ((x.pow 2).mul ((logx.div_const 2).sub (con (1/4)))).add
      (((con c).mul x).mul (logx.sub (con 1))) using 1
    change (u+c)*log u = _
    dsimp
    field_simp
    ring
  · convert! x.add ((con c).mul logx) using 1
    change (u+c)*(1/u) = _
    field_simp
    ring
  · convert! logx.sub ((con c).div x hu.ne') using 1
    change (u+c)*(1/u^2) = _
    dsimp
    field_simp
    ring
def inverseRadius (A c x : ℝ) : ℝ := sqrt ((x+1)/A) - c
theorem inverse_radius_deriv {A x : ℝ} (hA : 0 < A) (hx : 0 < x + 1) (c : ℝ) :
    HasDerivAt (inverseRadius A c) ((2*A*(inverseRadius A c x+c))⁻¹) x := by
  have pos := div_pos hx hA
  convert! ((((hasDerivAt_id x).add_const 1).div_const A).sqrt pos.ne').sub_const c using 1
  simp only [mul_comm, inverseRadius, div_eq_mul_inv, sub_add_cancel, mul_inv_rev, mul_one,
      id_eq]
  exact mul_assoc ..
theorem radial_integral (mode : TailMoment) {A c a b : ℝ} (hA : 0 < A) (hc : 0 ≤ c)
    (hab : a ≤ b) (ha : 0 < inverseRadius A c a) :
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (u x)) = 2*A*(mode.primitive c (u b)-mode.primitive c (u a)) := by
  intro u
  have mono : Monotone u := by
    intro x y h
    dsimp [u,inverseRadius]; gcongr
  have positive (x : ℝ) (hx : x ∈ uIcc a b) : 0<u x := ha.trans_le (mono ((uIcc_of_le hab ▸ hx).1))
  have der (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun y => 2*A*mode.primitive c (u y)) (mode.weight (u x)) x := by
    have hux := positive x hx
    have pos : 0<x+1 := by
      have hs : 0 < sqrt ((x+1)/A) := by change 0 < sqrt ((x+1)/A)-c at hux; linarith
      exact (div_pos_iff_of_pos_right hA).mp (Real.sqrt_pos.mp hs)
    have nonzero : u x+c ≠ 0 := by linarith
    convert! (((weighted_primitive mode hux c).comp x (inverse_radius_deriv hA pos c)).const_mul
        (2*A)) using 1
    change _ = 2*A*((u x+c)*mode.weight (u x)*(2*A*(u x+c))⁻¹)
    field_simp
  have continuity : ContinuousOn (fun x => mode.weight (u x)) (uIcc a b) := by
    have cu : Continuous u := by change Continuous (fun x : ℝ => sqrt ((x+1)/A)-c); fun_prop
    cases mode
    · exact cu.continuousOn.log (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div cu.continuousOn (fun x hx => (positive x hx).ne')
    · exact continuousOn_const.div (cu.pow 2).continuousOn (fun x hx =>
      pow_ne_zero _ (positive x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der continuity.intervalIntegrable]
  ring
theorem clipped_tail_integral (mode : TailMoment) (hex : Bool) {a b : ℝ} (hab : a ≤ b) :
    let A := π/latticeSpacing hex
    let c : ℝ := 9/10
    let mid := min (max (A*(8+c)^2-1) a) b
    let u := inverseRadius A c
    (∫ x in a..b, mode.weight (tailRadius hex x)) =
      (mid-a)*mode.weight 8 +
        if mid=b then 0 else 2*A*(mode.primitive c (u b)-mode.primitive c (u mid)) := by
  intro A c mid u
  have ha : 0<A := div_pos Real.pi_pos (spacing_pos hex)
  have hc : 0≤c := by norm_num [c]
  let cross := A*(8+c)^2-1
  have lo : a ≤ mid := le_min (le_max_right _ _) hab
  have hi : mid≤b := min_le_right _ _
  have base (x : ℝ) (hx : x≤cross) : tailRadius hex x = 8 := by
    apply max_eq_left
    apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ ha).mpr ?_⟩
    change x≤A*(8+c)^2-1 at hx
    change x+1≤(8+c)^2*A
    linarith
  have high (x : ℝ) (hx : cross≤x) : 8≤u x := by
    apply le_sub_iff_add_le.mpr
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ ha).mpr
    change A*(8+c)^2-1≤x at hx
    linarith
  have continuousW : ContinuousOn (fun x => mode.weight (tailRadius hex x)) Set.univ := by
    have h : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
    have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
        (le_max_left _ _)
    cases mode
    · exact h.continuousOn.log (fun x _ => (pos x).ne')
    · exact continuousOn_const.div h.continuousOn (fun x _ => (pos x).ne')
    · exact continuousOn_const.div (h.pow 2).continuousOn (fun x _ => pow_ne_zero _ (pos x).ne')
  have continuousF := continuousOn_univ.mp continuousW
  rw [← intervalIntegral.integral_add_adjacent_intervals (continuousF.intervalIntegrable a mid)
    (continuousF.intervalIntegrable mid b)]
  congr 1
  · by_cases e : a=mid
    · rw [←e]; simp
    · have xle : mid ≤ cross := by
        apply (min_le_left ..).trans
        apply max_le le_rfl
        by_contra! hx
        exact e (by change a=min (max cross a) b; rw [max_eq_right hx.le,min_eq_left hab])
      rw [intervalIntegral.integral_congr (g := fun _ => mode.weight 8)
        (fun x hx => by rw [base x (((Set.uIcc_of_le lo ▸ hx).2).trans xle)])]
      simp
  · split
    · next e => rw [e]; simp
    · next e =>
        have eqn : mid = max cross a := min_eq_left (by
          by_contra! gt
          exact e (min_eq_right gt.le))
        have hmid : cross ≤ mid := eqn ▸ le_max_left _ _
        rw [intervalIntegral.integral_congr (g := fun x => mode.weight (u x)) (fun x hx => by
          change mode.weight (max 8 (u x)) = _
          rw [max_eq_right (high x (hmid.trans ((Set.uIcc_of_le hi ▸ hx).1)))])]
        exact radial_integral mode ha hc hi (lt_of_lt_of_le (by norm_num) (high mid hmid))
end GammaMeasure
end
-- GammaNeighborSums
section
namespace GammaMeasure
open Finset Real Set
open scoped Interval
def TailMoment.sign (mode : TailMoment) : ℝ := match mode with
  | .logarithm => 1
  | _ => -1
theorem signed_weight_mono (mode : TailMoment) :
    MonotoneOn (fun x => mode.sign*mode.weight x) (Ici 1) := by
  intro x hx y _ h
  have pos : 0<x := lt_of_lt_of_le zero_lt_one hx
  cases mode
  · simpa [TailMoment.sign,TailMoment.weight] using Real.log_le_log pos h
  · simpa [TailMoment.sign,TailMoment.weight] using neg_le_neg (one_div_le_one_div_of_le pos h)
  · simpa [TailMoment.sign,TailMoment.weight] using
      neg_le_neg (one_div_le_one_div_of_le (sq_pos_of_pos pos) (pow_le_pow_left₀ pos.le h 2))
theorem ordered_radius_one (hex : Bool) (I : Finset (ℤ × ℤ)) (hI : (0 : ℤ × ℤ) ∉ I)
    (j : Fin I.card) : 1 ≤ orderedRadius hex I j := by
  let v := lengthOrder hex I j
  have ne : (v:ℤ × ℤ) ≠ 0 := fun eq => hI (eq ▸ v.property)
  have lo : 1 ≤ latticeSquare hex v := by
    apply lattice_step
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  apply Real.le_sqrt_of_sq_le
  norm_num
  exact_mod_cast lo
theorem neighbor_sum_estimate (hex : Bool) (I : Finset (ℤ × ℤ))
    (hI : (0 : ℤ × ℤ) ∉ I) (mode : TailMoment) :
    let S := shortLatticeVectors hex
    let cut := min I.card S.card
    (∑ j : Fin cut, mode.sign*mode.weight
      (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
      mode.sign*(∫ x in (cut:ℝ)..(I.card:ℝ), mode.weight (tailRadius hex x)) ≤
      ∑ j : Fin I.card, mode.sign*mode.weight (orderedRadius hex I j) := by
  intro S cut
  let n := I.card-cut
  have hc : cut ≤ I.card := min_le_left ..
  have hS : cut ≤ S.card := min_le_right ..
  have len : cut+n=I.card := by dsimp [n]; omega
  let F := fun x => mode.sign*mode.weight x
  let g (j : Fin (cut+n)) := F (orderedRadius hex I (j.cast len))
  have splitSum : (∑ j : Fin I.card, F (orderedRadius hex I j)) = ∑ j, g j := by
    apply Fintype.sum_equiv (finCongr len.symm)
    intro j; rfl
  change _ ≤ ∑ j : Fin I.card, F (orderedRadius hex I j)
  rw [splitSum,Fin.sum_univ_add]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    let i : Fin I.card := ⟨j,j.isLt.trans_le hc⟩
    have bounds := ordered_short_prefix hex I hI i
    have small : i.val < (shortLatticeVectors hex).card := j.isLt.trans_le hS
    simp only [small,↓reduceDIte] at bounds
    have nonzero : (0:ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex 0).mp h).1 rfl
    exact signed_weight_mono mode (ordered_radius_one hex S nonzero _) (ordered_radius_one hex I
        hI _) bounds
  · by_cases e : n=0
    · have stop : cut=I.card := by omega
      haveI : IsEmpty (Fin n) := by rw [e]; infer_instance
      simp [stop, Fintype.sum_empty]
    · have large : S.card ≤ cut := by dsimp [n,cut] at *; omega
      have z := forward_lattice_tail hex I hI cut n large len.le F
        ((signed_weight_mono mode).mono (Ici_subset_Ici.mpr (by norm_num)))
      rw [show (cut:ℝ)+n = (I.card:ℝ) by exact_mod_cast len] at z
      change (∫ x in (cut:ℝ)..(I.card:ℝ), mode.sign * mode.weight (tailRadius hex x)) ≤ _ at z
      rw [intervalIntegral.integral_const_mul] at z
      apply z.trans_eq
      apply sum_congr rfl
      intro j _
      apply congrArg F
      apply congrArg (orderedRadius hex I)
      apply Fin.ext
      simp [Fin.natAdd]
def nodeDifferences (hex : Bool) (M W : ℕ) (s : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((diskColumns hex M W).erase s).image (fun i => translateIndex hex i-translateIndex hex s)
theorem node_differences_card (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) :
    (nodeDifferences hex M W s).card = (diskColumns hex M W).card-1 := by
  rw [nodeDifferences,card_image_of_injOn,card_erase_of_mem hs]
  exact (difference_injection hex s).mono (Finset.erase_subset ..)
theorem node_differences_nonzero (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) : (0:ℤ × ℤ) ∉ nodeDifferences hex M W s := by
  intro h
  obtain ⟨i,hi,e⟩ := mem_image.mp h
  obtain ⟨ne,mem⟩ := mem_erase.mp hi
  exact ne (translateIndex_injective hex mem hs (sub_eq_zero.mp e))
theorem ordered_node_sum (hex : Bool) {M W : ℕ} {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W)
    (ω : ℝ) (hω : 0 < ω) (F : ℝ → ℝ) :
    let I := nodeDifferences hex M W s
    (∑ i ∈ (diskColumns hex M W).erase s, F (‖columnNode hex ω s-columnNode hex ω i‖/ω)) =
      ∑ j : Fin I.card, F (orderedRadius hex I j) := by
  intro I
  let e := lengthOrder hex I
  have sorting : (∑ j : Fin I.card, F (orderedRadius hex I j)) =
      ∑ v : I, F (sqrt (latticeSquare hex v:ℝ)) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [sorting]
  rw [I.sum_coe_sort (fun v : ℤ × ℤ => F (sqrt (latticeSquare hex v:ℝ)))]
  apply Finset.sum_bij (fun i _ => translateIndex hex i-translateIndex hex s)
  · intro i hi; exact mem_image_of_mem _ hi
  · intro i hi j hj eqn
    exact difference_injection hex s (mem_erase.mp hi).2 (mem_erase.mp hj).2 eqn
  · intro j hj
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hj
    exact ⟨a,ha,e⟩
  · intro i hi
    congr 1
    have eqn := difference_norm hex hs (mem_erase.mp hi).2 ω
    rw [norm_sub_rev]
    apply (div_eq_iff hω.ne').mpr
    have nz : 0 ≤ (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ) := by
      by_contra! neg
      linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hω) neg,sq_nonneg (‖columnNode hex ω
          i-columnNode hex ω s‖)]
    nlinarith [Real.sq_sqrt nz, mul_nonneg (Real.sqrt_nonneg
      (latticeSquare hex (translateIndex hex i-translateIndex hex s):ℝ)) hω.le,
      norm_nonneg (columnNode hex ω i-columnNode hex ω s),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).le (sq_nonneg ω),
      mul_le_mul_of_nonneg_right (Real.sq_sqrt nz).ge (sq_nonneg ω)]
def certificateNeighborSum (mode : TailMoment) (hex : Bool) (n : ℕ) : ℝ :=
  let S := shortLatticeVectors hex
  let cut := min n S.card
  let A := π/latticeSpacing hex
  let c : ℝ := 9/10
  let mid := min (max (A*(8+c)^2-1) (cut:ℝ)) (n:ℝ)
  let u := inverseRadius A c
  (∑ j : Fin cut, mode.weight (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) +
    ((mid-cut)*mode.weight 8 + if mid=(n:ℝ) then 0
      else 2*A*(mode.primitive c (u n)-mode.primitive c (u mid)))
theorem disk_neighbor_certificate (mode : TailMoment) (hex : Bool) {M W : ℕ}
    {s : ℤ × ℤ} (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 0 < ω) :
    mode.sign*certificateNeighborSum mode hex ((diskColumns hex M W).card-1) ≤
      ∑ i ∈ (diskColumns hex M W).erase s,
        mode.sign*mode.weight (‖columnNode hex ω s-columnNode hex ω i‖/ω) := by
  let I := nodeDifferences hex M W s
  rw [ordered_node_sum hex hs ω hω (fun r => mode.sign*mode.weight r)]
  rw [← node_differences_card hex hs]
  have bound := neighbor_sum_estimate hex I (node_differences_nonzero hex hs) mode
  let cut := min I.card (shortLatticeVectors hex).card
  have le : (cut:ℝ) ≤ (I.card:ℝ) := by exact_mod_cast (min_le_left I.card (shortLatticeVectors
      hex).card)
  dsimp only at bound
  rw [clipped_tail_integral mode hex le,← mul_sum,← mul_add] at bound
  exact bound
theorem physical_neighbor_bounds (hex : Bool) {M W : ℕ} {s : ℤ × ℤ}
    (hs : s ∈ diskColumns hex M W) {ω : ℝ} (hω : 2 ≤ ω) :
    let I := diskColumns hex M W
    let n := I.card-1
    let d := fun i => ‖columnNode hex ω s-columnNode hex ω i‖
    (n:ℝ)*log ω+certificateNeighborSum .logarithm hex n ≤ ∑ i ∈ I.erase s, log (d i) ∧
    (∑ i ∈ I.erase s, (d i)⁻¹) ≤ certificateNeighborSum .reciprocal hex n/2 ∧
    (∑ i ∈ I.erase s, ((d i)⁻¹)^2) ≤ certificateNeighborSum .reciprocalSquare hex n/4 := by
  intro I n d
  have pos : 0<ω := by linarith
  have distpos (i : ℤ × ℤ) (hi : i∈I.erase s) : 0<d i :=
    pos.trans_le (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  have L := disk_neighbor_certificate .logarithm hex hs pos
  have S := disk_neighbor_certificate .reciprocal hex hs pos
  have T := disk_neighbor_certificate .reciprocalSquare hex hs pos
  change _*certificateNeighborSum _ hex n ≤ ∑ i ∈ I.erase s, _*TailMoment.weight _ (d i/ω) at L S T
  simp only [TailMoment.sign, TailMoment.weight, one_mul, neg_one_mul, sum_neg_distrib,
      neg_le_neg_iff] at L S T
  have rewriteL : (∑ i ∈ I.erase s, log (d i/ω)) = (∑ i ∈ I.erase s, log (d i))-(n:ℝ)*log ω := by
    calc
      _ = ∑ i ∈ I.erase s, (log (d i)-log ω) := sum_congr rfl (fun i hi =>
        Real.log_div (distpos i hi).ne' pos.ne')
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hs]
  have R : (∑ i ∈ I.erase s, 1/(d i/ω)) = ω*∑ i ∈ I.erase s, (d i)⁻¹ := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm]
  have R2 : (∑ i ∈ I.erase s, 1/(d i/ω)^2) = ω^2*∑ i ∈ I.erase s, ((d i)⁻¹)^2 := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; simp [div_eq_mul_inv,mul_comm,mul_pow]
  rw [rewriteL] at L
  rw [R] at S
  rw [R2] at T
  refine ⟨by linarith,?_,?_⟩
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, (d i)⁻¹ :=
      sum_nonneg (fun i hi => inv_nonneg.mpr (distpos i hi).le)
    nlinarith [mul_le_mul_of_nonneg_right hω nonneg]
  · have nonneg : 0 ≤ ∑ i ∈ I.erase s, ((d i)⁻¹)^2 := sum_nonneg (fun i _ => sq_nonneg _)
    have scale : 4≤ω^2 := by nlinarith [sq_nonneg (ω-2)]
    nlinarith [mul_le_mul_of_nonneg_right scale nonneg]
end GammaMeasure
end
-- GammaUniformTails
section
namespace GammaMeasure.UniformLaw
open Real Finset MeasureTheory Set
open scoped Interval
private theorem density_bounds (hex : Bool) : 3 < π/latticeSpacing hex ∧
    π/latticeSpacing hex < 4 := by
  have hp := spacing_pos hex
  have lo : (4/5:ℝ) ≤ latticeSpacing hex := by
    cases hex <;> simp only [latticeSpacing, Bool.false_eq_true, ↓reduceIte]
    · norm_num
    · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  constructor
  · rw [lt_div_iff₀ hp]; linarith [(spacing_bounds hex).2, Real.pi_gt_three]
  · rw [div_lt_iff₀ hp]; linarith [Real.pi_lt_d4]
private theorem shell_small (hex : Bool) : (shortLatticeVectors hex).card ≤ 400 := by
  let S := shortLatticeVectors hex
  have nz : (0 : ℤ × ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pack := difference_count_radius hex S (R := 8) (by norm_num) nz (by
    intro i hi
    exact_mod_cast (by simpa using ((short_vector_complete hex _).1 hi).2 :
      latticeSquare hex i ≤ (8:ℤ)^2))
  have : (S.card:ℝ) ≤ 400 := by linarith [(density_bounds hex).2]
  exact_mod_cast this
private def cut (hex : Bool) (n : ℕ) := min n (shortLatticeVectors hex).card
private theorem sum_integral (mode : TailMoment) (hex : Bool) (n : ℕ) :
    certificateNeighborSum mode hex n =
    (∑ j : Fin (cut hex n), mode.weight (orderedRadius hex (shortLatticeVectors hex)
      ⟨j.val, j.isLt.trans_le (min_le_right ..)⟩)) +
    ∫ x in ((cut hex n : ℕ):ℝ)..(n:ℝ), mode.weight (tailRadius hex x) := by
  rw [clipped_tail_integral mode hex (by exact_mod_cast (min_le_left n _ :
    cut hex n ≤ n))]
  rfl
private theorem integral_cap {f : ℝ → ℝ} {a b B : ℝ} (h : a ≤ b) (cont : Continuous f)
    (bound : ∀ x, f x ≤ B) : (∫ x in a..b, f x) ≤ (b-a)*B := by
  simpa using intervalIntegral.integral_mono_on (μ := volume) h (cont.intervalIntegrable a b)
    (intervalIntegrable_const (c := B)) (fun x _ => bound x)
theorem reciprocal_sums (hex : Bool) (n : ℕ) :
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
    certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  let S := shortLatticeVectors hex
  let k := cut hex n
  have kn : (k:ℝ) ≤ n := by exact_mod_cast (min_le_left .. : k ≤ n)
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pos (x : ℝ) : 0 < tailRadius hex x := lt_of_lt_of_le (by norm_num : (0:ℝ)<8)
    (le_max_left ..)
  have eight (x : ℝ) : 8 ≤ tailRadius hex x := le_max_left ..
  have ct : Continuous (tailRadius hex) := by unfold tailRadius; fun_prop
  have prefix_bound (f : ℝ → ℝ) (bound : ∀ r ≥ 1, f r ≤ 1) :
      (∑ j : Fin k, f (orderedRadius hex S ⟨j.val,j.isLt.trans_le (min_le_right ..)⟩)) ≤ k := by
    exact (sum_le_sum (fun j _ => bound _ (ordered_radius_one hex S nz _))).trans_eq (by simp)
  constructor
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r) (fun r h => (div_le_one (by linarith)).2 h)
    have b := integral_cap kn (continuous_const.div ct (fun x => (pos x).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8) (eight x))
    change _ + _ ≤ _
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [sum_integral]
    have a := prefix_bound (fun r => 1/r^2)
      (fun r h => (div_le_one (by positivity)).2 (by nlinarith))
    have b := integral_cap kn
      (continuous_const.div (ct.pow 2) (fun x => (sq_pos_of_pos (pos x)).ne'))
      (fun x => one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8^2)
        (pow_le_pow_left₀ (by norm_num) (eight x) 2))
    apply (add_le_add a b).trans
    linarith [Nat.cast_nonneg (α := ℝ) k]
theorem logarithmic_sum (hex : Bool) (n : ℕ) (hn : 400 ≤ n) :
    let c := π / latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n := by
  intro c
  obtain ⟨cl,cu⟩ : 3 < c ∧ c < 4 := density_bounds hex
  have cp : 0 < c := by linarith
  let S := shortLatticeVectors hex
  let k := cut hex n
  have ks : (k:ℝ) ≤ 400 := by
    exact_mod_cast ((min_le_right .. : k ≤ S.card).trans (shell_small hex))
  have nd : (400:ℝ) ≤ n := by exact_mod_cast hn
  have nz : (0:ℤ×ℤ) ∉ S := fun h => ((short_vector_complete hex _).1 h).1 rfl
  have pref : 0 ≤ ∑ j : Fin k, log (orderedRadius hex S ⟨j.val,
      j.isLt.trans_le (min_le_right ..)⟩) :=
    sum_nonneg (fun _ _ => log_nonneg (ordered_radius_one hex S nz _))
  let f (x : ℝ) := log (tailRadius hex x)
  let b (x : ℝ) := log (x/c)/2 + log (9/10)
  let B (x : ℝ) := x*(b x-1/2)
  have ct : Continuous f := by
    apply Continuous.log (by unfold tailRadius; fun_prop)
    exact fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) (le_max_left ..)).ne'
  have fpos (x : ℝ) : 0 ≤ f x := log_nonneg
    (le_trans (by norm_num : (1:ℝ) ≤ 8) (le_max_left ..))
  have span : 0 ≤ ∫ x in (k:ℝ)..400, f x :=
    intervalIntegral.integral_nonneg ks (fun x _ => fpos x)
  have dom (x : ℝ) (hx : 400 ≤ x) : b x ≤ f x := by
    have xpos : 0 < x/c := div_pos (by linarith) cp
    have nine : 9 ≤ sqrt (x/c) := le_sqrt_of_sq_le ((le_div_iff₀ cp).2 (by linarith))
    have inc : sqrt (x/c) ≤ sqrt ((x+1)/c) := by gcongr; linarith
    have radius : (9/10)*sqrt (x/c) ≤ tailRadius hex x :=
      (by linarith : (9/10)*sqrt (x/c) ≤ sqrt ((x+1)/c) - 9/10).trans (le_max_right ..)
    have cmp := log_le_log (mul_pos (by norm_num) (sqrt_pos.mpr xpos)) radius
    rw [log_mul (by norm_num) (sqrt_pos.mpr xpos).ne',log_sqrt xpos.le] at cmp
    dsimp [b,f]; linarith
  have bcont : ContinuousOn b (uIcc 400 (n:ℝ)) := by
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.div_const
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    have := (uIcc_of_le nd ▸ hx).1
    exact (div_pos (by linarith) cp).ne'
  have deriv (x : ℝ) (hx : x ∈ uIcc 400 (n:ℝ)) : HasDerivAt B (b x) x := by
    have := (uIcc_of_le nd ▸ hx).1
    have xp : 0 < x := by linarith
    have der := (((((hasDerivAt_id x).div_const c).log (div_pos xp cp).ne').div_const 2
      ).add_const (log (9/10))).sub_const (1/2)
    convert! (hasDerivAt_id x).mul der using 1
    change b x = 1*(b x-1/2) + x*((1/c/(x/c))/2)
    field_simp
    ring
  have integral := intervalIntegral.integral_mono_on (μ := volume) nd bcont.intervalIntegrable
    (ct.intervalIntegrable _ _) (fun x hx => dom x hx.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv bcont.intervalIntegrable] at integral
  have upper : log (400/c) ≤ 8 * log 2 := by
    rw [show (8:ℝ) * log 2 = log (2^8) by rw [log_pow]; norm_num]
    apply log_le_log (div_pos (by norm_num) cp)
    apply (div_le_iff₀ cp).2
    linarith
  have fixed : B 400 ≤ 900 := by
    dsimp [B,b]
    linarith [Real.log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/10)]
  rw [sum_integral]
  change _ ≤ _ + ∫ x in (k:ℝ)..n, f x
  rw [← intervalIntegral.integral_add_adjacent_intervals (ct.intervalIntegrable (k:ℝ) 400)
    (ct.intervalIntegrable 400 n)]
  change _ ≤ (∑ j : Fin k, log (orderedRadius hex S _)) + _
  dsimp only [B,b] at integral
  dsimp only [B,b] at fixed
  linarith
end GammaMeasure.UniformLaw
end
-- GammaUniformGeometry
section
namespace GammaMeasure.UniformLaw
open Real Finset
def innerClip (hex : Bool) := 20 + (1/2 - padding hex)/48
def outerClip (hex : Bool) := 20 + (51/100 + padding hex)/48
def innerHeight (hex : Bool) := 18*latticeSpacing hex
def outerHeight (hex : Bool) :=
  innerHeight hex + (latticeSpacing hex/2 + rowOffset hex)/48
private theorem area_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipArea (t*R) (t*h) = t^2 * clipArea R h := by
  unfold clipArea
  rw [mul_div_mul_left _ _ ht.ne']
  ring
private theorem moment_scale (R h : ℝ) {t : ℝ} (ht : 0 < t) :
    clipMoment (t*R) (t*h) = t^4 * clipMoment R h := by
  unfold clipMoment
  rw [mul_div_mul_left _ _ ht.ne']
  ring
private theorem clip_bounds (hex : Bool) :
    1/2 ≤ padding hex ∧ padding hex ≤ 1 ∧
    0 < innerClip hex ∧ 0 < outerClip hex ∧
    0 ≤ innerHeight hex ∧ innerHeight hex ≤ innerClip hex ∧
    0 ≤ outerHeight hex ∧ outerHeight hex ≤ outerClip hex := by
  have v := spacing_pos hex
  have vu := (spacing_bounds hex).2
  have off : 0 ≤ rowOffset hex ∧ rowOffset hex ≤ latticeSpacing hex/3 := by
    cases hex <;> simp only [rowOffset, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + latticeSpacing hex^2)
  have pos := sqrt_nonneg (1+latticeSpacing hex^2)
  have bound := pow_le_pow_left₀ v.le vu 2
  unfold padding innerClip outerClip outerHeight innerHeight
  unfold padding
  constructor
  · nlinarith [sq_nonneg (latticeSpacing hex)]
  constructor
  · nlinarith
  repeat' apply And.intro
  all_goals nlinarith [off.1,off.2,sq_nonneg (latticeSpacing hex)]
theorem scaled_geometry (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    let v := latticeSpacing hex
    let A₀ := clipArea (innerClip hex) (innerHeight hex)
    let A₁ := clipArea (outerClip hex) (outerHeight hex)
    let I₁ := clipMoment (outerClip hex) (outerHeight hex)
    (t:ℝ)^2*A₀ ≤ I.card*v ∧ I.card*v ≤ (t:ℝ)^2*A₁ ∧
      v * (∑ i ∈ I, ‖columnNode hex 1 i‖^2) ≤ (t:ℝ)^4*I₁ := by
  intro I v A₀ A₁ I₁
  obtain ⟨pb,pu,rp,sp,hp,hr,op,os⟩ := clip_bounds hex
  have tp : (48:ℝ) ≤ t := by exact_mod_cast floor
  have pos : (0:ℝ) < t := by linarith
  have vp := spacing_pos hex
  have off : 0 ≤ rowOffset hex := by
    unfold rowOffset
    split <;> positivity
  have radiusL : (t:ℝ)*innerClip hex ≤ ((40*t+1:ℕ):ℝ)/2-padding hex := by
    unfold innerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (sub_nonneg.mpr pb)]
  have radiusU : ((40*t+1:ℕ):ℝ)/2+padding hex < (t:ℝ)*outerClip hex := by
    unfold outerClip
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp) (by linarith : 0 ≤ 51/100+padding hex)]
  have rowL : (t:ℝ)*innerHeight hex ≤ ((18*t:ℕ):ℝ)*latticeSpacing hex := by
    unfold innerHeight; push_cast; linarith only
  have rowU : ((18*t:ℕ):ℝ)*latticeSpacing hex+latticeSpacing hex/2+rowOffset hex ≤
      (t:ℝ)*outerHeight hex := by
    unfold outerHeight innerHeight
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr tp)
      (by linarith : 0 ≤ latticeSpacing hex/2+rowOffset hex)]
  have low := clipped_count_lower hex (18*t) (40*t+1) (mul_pos pos rp)
    (mul_nonneg pos.le hp) (mul_le_mul_of_nonneg_left hr pos.le) radiusL rowL
  have high := clipped_count_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  have energy := clipped_node_energy_upper hex (18*t) (40*t+1) (mul_pos pos sp)
    (mul_nonneg pos.le op) (mul_le_mul_of_nonneg_left os pos.le) radiusU rowU
  rw [area_scale _ _ pos] at low high
  rw [moment_scale _ _ pos] at energy
  have indices : 2*(18*t)+1 = 36*t+1 := by omega
  rw [indices] at low high energy
  refine ⟨low,high,?_⟩
  apply le_trans _ energy
  apply mul_le_mul_of_nonneg_left _ vp.le
  apply le_add_of_nonneg_right
  positivity
theorem inner_area_positive (hex : Bool) : 0 < clipArea (innerClip hex) (innerHeight hex) := by
  obtain ⟨_,_,r,_,_,_,_,_⟩ := clip_bounds hex
  have h : 0 < innerHeight hex := mul_pos (by norm_num) (spacing_pos hex)
  have u := arcsin_pos.mpr (div_pos h r)
  have upper := arcsin_le_pi_div_two (innerHeight hex / innerClip hex)
  have s := sin_nonneg_of_mem_Icc (show 2*arcsin (innerHeight hex / innerClip hex) ∈
    Set.Icc 0 π from ⟨by linarith,by linarith⟩)
  exact mul_pos (sq_pos_of_pos r) (by linarith)
theorem scaled_mean_square (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu2 I (columnNode hex 1) ≤ (t:ℝ)^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  have area := inner_area_positive hex
  obtain ⟨lo,_,energy⟩ := scaled_geometry hex t floor
  have tp : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  have vp := spacing_pos hex
  have nc : (0:ℝ) < I.card := by
    change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
    have := (mul_pos (sq_pos_of_pos tp) area).trans_le lo
    exact (mul_pos_iff_of_pos_right vp).1 this
  have eqn (i : ℤ × ℤ) : ‖columnNode hex 1 i‖^2 ≥ 0 := sq_nonneg _
  have nn := Finset.sum_nonneg (s := I) (fun i _ => eqn i)
  unfold diskMu2
  apply (div_le_iff₀ nc).2
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ area]
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at lo
  have scale := mul_le_mul_of_nonneg_left lo nn
  have outside := mul_le_mul_of_nonneg_right energy (Nat.cast_nonneg (α := ℝ) I.card)
  apply le_of_mul_le_mul_left (a := (t:ℝ)^2) _ (sq_pos_of_pos tp)
  nlinarith only [scale,outside]
theorem physical_moments (hex : Bool) (t : ℕ) (floor : 48 ≤ t) {ω : ℝ} (hp : 0 ≤ ω) :
    let I := diskColumns hex (36*t+1) (40*t+1)
    diskMu1 I (columnNode hex ω) ≤ (if hex then ω * sqrt 3 / 3 else 0) ∧
    diskMu2 I (columnNode hex ω) ≤ (ω*(t:ℝ))^2 *
      (clipMoment (outerClip hex) (outerHeight hex) /
        clipArea (innerClip hex) (innerHeight hex)) := by
  intro I
  refine ⟨disk_centroid_uniform hex hp _ _, ?_⟩
  have scaled := mul_le_mul_of_nonneg_left (scaled_mean_square hex t floor) (sq_nonneg ω)
  rw [column_second_moment] at scaled ⊢
  simpa only [one_pow, one_mul, mul_div_assoc, mul_pow, mul_assoc] using scaled
theorem physical_neighbours (hex : Bool) (t : ℕ) (floor : 48 ≤ t) :
    let n := (diskColumns hex (36*t+1) (40*t+1)).card - 1
    let c := π/latticeSpacing hex
    (n:ℝ)/2 * log (n/c) + n*(log (9/10) - 1/2) - 900 ≤
      certificateNeighborSum .logarithm hex n ∧
    certificateNeighborSum .reciprocal hex n ≤ n/8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n/64 + 400 := by
  intro n c
  have fits : (2*0+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by nlinarith
  have count := strip_disk_lower hex (18*t) 0 (40*t+1) fits
  simp only [Nat.mul_zero, zero_add, Nat.mul_one, ← Nat.mul_assoc] at count
  norm_num at count
  have enough : 400 ≤ n := by dsimp [n]; omega
  exact ⟨logarithmic_sum hex n enough, reciprocal_sums hex n⟩
end GammaMeasure.UniformLaw
end
-- GammaUniformSlacks
section
namespace GammaMeasure.UniformLaw
open Scalar Real
def angle (hex outer : Bool) (ratio : Value) :=
  match hex, outer with
  | false, false => arcsine ratio 1.120215250 1.120215262
  | false, true => arcsine ratio 1.118350542 1.118350555
  | true, false => arcsine ratio 0.893953347 0.893953360
  | true, true => arcsine ratio 0.893426356 0.893426369
def areaMoment (hex outer : Bool) (radius height : Value) : Value × Value :=
  let u := angle hex outer (height/radius)
  let s := sine (2*u)
  (radius^(2:ℕ) * (2*u+s), radius^(4:ℕ) * (u+s/3-sine (4*u)/12))
def spacing (hex : Bool) : Value := if hex then root 3 / 2 else 1
def epsilon : Value := 1 / 48
def tMax (hex : Bool) : Value := if hex then 212133 else 264576
def geometry (hex : Bool) : Value × Value × Value :=
  let v := spacing hex
  let offset := if hex then v/3 else 0
  let pad := root (1+v^(2:ℕ))/2
  let ri := 20+(1/2-pad)*epsilon
  let ro := 20+(51/100+pad)*epsilon
  let ai := (areaMoment hex false ri (18*v)).1
  let outer := areaMoment hex true ro (18*v+(v/2+offset)*epsilon)
  (ai/v, outer.1/v, root (outer.2/ai))
theorem geometry_spec (hex : Bool) :
    (geometry hex).1.val = clipArea (innerClip hex) (innerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.1.val = clipArea (outerClip hex) (outerHeight hex)/latticeSpacing hex ∧
    (geometry hex).2.2.val = sqrt (clipMoment (outerClip hex) (outerHeight hex) /
      clipArea (innerClip hex) (innerHeight hex)) := by
  have ang (outer : Bool) (x : Value) : (angle hex outer x).val = arcsin x.val := by
    cases hex <;> cases outer <;> rfl
  have sn (x : Value) : (sine x).val = sin x.val := by rfl
  have sq (x : Value) : (root x).val = sqrt x.val := by rfl
  cases hex <;>
    norm_num [geometry, areaMoment, spacing, epsilon, clipArea, clipMoment, innerClip,
      outerClip, innerHeight, outerHeight, padding, rowOffset, latticeSpacing, ang, sn, sq,
      div_eq_mul_inv]
theorem lower_of_check (a : Value) (r : ℚ) (h : a.ok && decide (r < a.lo)) : (r:ℝ) < a.val := by
  obtain ⟨ok,lower⟩ := Bool.and_eq_true_iff.mp h
  exact (by exact_mod_cast of_decide_eq_true lower : (r:ℝ) < a.lo).trans_le (a.sound ok).1
end GammaMeasure.UniformLaw
end
-- GammaPhysicalDeterminant
section
namespace GammaMeasure
open Finset NumberField LSG.Weierstrass
def entryHeight (hex : Bool) (a b M t : ℕ) (H : ℝ) : ℝ :=
  t*(Real.log 4+3*(1+Real.log b)) + a*(if hex then 0 else Real.log (5/4)) +
    b*(H+Real.log (3*((M:ℝ)+4)))
def entryNorm (hex : Bool) (a b M t : ℕ) : ℝ :=
  4^t*((if hex then 1 else (5/4:ℝ))^a*(4*((M:ℝ)+4))^b)
def entryError (hex : Bool) (a b M t : ℕ) (B : ℝ) : ℝ :=
  (8/7)*64^t*B^(2*a+b)*((if hex then 1 else (5/4:ℝ))^a*b*(4*((M:ℝ)+4))^b)
theorem chart_disk_determinant [hc7 : AnalyticData] {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (hex sign : Bool) (p : Fin 2 → K) (hne : p 0 ≠ 0)
    {a b M W T t₀ : ℕ} [NeZero M] [NeZero T]
    (odd : M % 2 = 1) (size : 3 ≤ M) (width : M ≤ W) (vb : M ≤ b)
    (cutoff : 4 * a * b + 3 * b < M * T) (cap : M * t₀ < (a + 1) * (b + 1)) (ord : t₀ ≤ T)
    (H d Φ₀ Φ ρ R₀ R₁ B₀ B₁ Δ E₀ E₁ M₁ : ℝ)
    (height : absAffLogHeight p ≤ H) (degree : (Module.finrank ℚ K : ℝ) ≤ d)
    (posΦ : 0 ≤ Φ₀) (posρ : 0 ≤ ρ) (posE₀ : 0 ≤ E₀) (posE₁ : 0 ≤ E₁) (posM : 0 < M₁)
    (rs : ∀ n : ℕ, Real.log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n)
    (hω : 2 ≤ chartOmega hex) (nNodes : 2≤(diskColumns hex M W).card)
    (inner : chartOmega hex*W/2+1 ≤ R₀) (outer : R₀<R₁)
    (sgn : hex = true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (p k)‖ ≤ 4) (beta : ‖chartBeta hex‖ ≤ 4) (theta : ‖chartTheta hex‖ ≤ 2)
    (dx : ‖chartBeta hex-φ (p 0)‖≤Δ) (dy : ‖chartTheta hex-φ (p 1)‖≤Δ)
    (pB₀ : 0≤B₀) (pB₁ : 0≤B₁)
    (sigma₀ : ∀ z : ℂ, ‖z‖≤R₀ → ‖sigma (chartPeriods hex) z‖≤B₀)
    (sigma₁ : ∀ z : ℂ, ‖z‖≤R₁+1 → ‖sigma (chartPeriods hex) z‖≤B₁)
    (earlyH : ∀ t<t₀, entryHeight hex a b M t H ≤ Φ₀)
    (lateH : ∀ t<T, entryHeight hex a b M t H ≤ Φ)
    (earlyN : ∀ t<t₀, entryNorm hex a b M t ≤ Real.exp ρ)
    (errors : ∀ t<T, entryError hex a b M t B₀ ≤ if t<t₀ then E₀ else E₁)
    (global : B₁^(2*a+b)*3^a*(1+2*R₁)^b ≤ M₁) :
    let I := diskColumns hex M W
    let ω := chartOmega hex
    let nodes := columnNode hex ω
    let r := ω*W/2
    let n := I.card-1
    let L := (a+1)*(b+1)
    let q := ((M*t₀:ℕ):ℝ)/((L:ℝ)-(M*t₀:ℕ))
    let logs := (n:ℝ)*Real.log ω+certificateNeighborSum .logarithm hex n
    Real.exp (-(d*(Φ+q*Φ₀)+q*ρ+(1+q)*(d+1)/2*Real.log L)) ≤
      Real.exp (-diskGain I nodes r R₀ R₁*t₀)*M₁+
        Δ*(diskG0 I nodes r R₀ R₁ logs (certificateNeighborSum .reciprocal hex n)
             (certificateNeighborSum .reciprocalSquare hex n) t₀*E₀+E₁) := by
  intro I ω nodes r n L q logs
  let A := chartMatrix hex sign a b M T p
  have rank := chart_matrix_rank φ hex sign p hne vb cutoff
  have bound (t : Fin T) (j : Fin M) : absAffLogHeight (A.col (finProdFinEquiv (t,j))) ≤
      entryHeight hex a b M t.val H := by
    apply (chart_matrix_height hex sign _ _ _ _ odd p t j rs).trans
    unfold entryHeight
    gcongr
  have idxEarly (t : Fin T) (j : Fin M) (le : (finProdFinEquiv (t,j)).val < M*t₀) : t.val<t₀ := by
    change j.val+M*t.val < M*t₀ at le
    by_contra! h
    linarith [Nat.mul_le_mul_left M h]
  have inside (s : ℤ × ℤ) (hs : s ∈ I) : ‖nodes s‖≤r :=
    column_node_in_disk (ω := ω) hex (by dsimp [ω]; linarith) hs
  have dpos := (norm_nonneg _).trans dx
  apply disk_determinant_from_raw_matrix φ A rank cap ord d Φ₀ Φ ρ degree posΦ posρ _ _ _
    I nodes r R₀ R₁ logs _ _ M₁ Δ E₀ E₁ nNodes (by dsimp [r,ω]; positivity)
    inner outer dpos posE₀ posE₁ posM inside _ _ _ _
    (analyticVector (chartPeriods hex) (chartTheta hex) a b) (analyticVector_smooth ..) _
    (diskJetIndex M T) (fun s => chartWeight hex a b (nodes s)) _ _ _ _
  · rintro i early
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (earlyH t (idxEarly t j early))
  · rintro i _
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (bound t j).trans (lateH t t.isLt)
  · rintro i early k
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (chart_matrix_arch φ hex sign _ _ _ _ odd p near t j k).trans (earlyN t (idxEarly t j
        early))
  · intro s hs i hi
    exact hω.trans (column_separation hex hs (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.1
  · intro s hs; exact (physical_neighbor_bounds hex hs hω).2.2
  · intro z hz k; exact (analyticVector_outer _ _ _ _ _ hz.le theta pB₁ sigma₁ k).trans global
  · intro s _ l hl; exact index_before_cut ord s hl
  · exact fun i h => disk_supplies_later_pivots hex odd size width i h
  · intro s hs t _; exact chart_diagonal hex hs t
  · intro s hs t ht k
    apply (chart_matrix_node_error φ hex sign odd p hs ht k B₀ R₀ Δ sgn near beta
      (by linarith) dx dy ((add_le_add_left (inside s hs) 1).trans inner) pB₀ sigma₀).trans
    exact (mul_le_mul_of_nonneg_right (errors t ht) dpos).trans_eq (mul_comm ..)
end GammaMeasure
end
-- GammaEntryBudgets
section
namespace GammaMeasure
open Real
def xFactor (hex : Bool) : ℝ := if hex then 1 else 5/4
theorem xFactor_one (hex : Bool) : 1 ≤ xFactor hex := by cases hex <;> norm_num [xFactor]
def heightRate (hex : Bool) (M b : ℕ) (τ A x z : ℝ) :=
  z*(log 4+3*(1+log b))+A*log (xFactor hex)+b/τ+b*log (3*((M:ℝ)+4))/x
theorem normalized_entry_height (hex : Bool) {M b a k : ℕ} {τ A H x t z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hτ : 0 < τ) (hH : τ * H ≤ t) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) (ha : (a : ℝ) ≤ A * t) :
    entryHeight hex a b M k H ≤ t*heightRate hex M b τ A x z := by
  have mx : 1≤3*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have lx : (if hex then 0 else log (5/4)) = log (xFactor hex) := by cases hex <;> simp [xFactor]
  unfold entryHeight heightRate
  rw [lx]
  apply row_column_cost hx hxt hτ hH le_rfl (by positivity) hk ha _ (log_nonneg (xFactor_one
      hex)) (log_nonneg mx)
  have : 0≤log (b:ℝ) := log_nonneg (by exact_mod_cast hb)
  linarith [log_nonneg (by norm_num : (1:ℝ)≤4)]
theorem fixed_cost_le {t x C : ℝ} (hx : 0 < x) (hxt : x ≤ t) (hc : 0 ≤ C) : C ≤ t*(C/x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith [mul_le_mul_of_nonneg_right hxt hc]
def initialRate (hex : Bool) (M b : ℕ) (A x : ℝ) :=
  log 4+A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/x
theorem normalized_entry_norm (hex : Bool) {M b a k : ℕ} {A x t : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (hk : (k : ℝ) ≤ t) (ha : (a : ℝ) ≤ A * t) :
    entryNorm hex a b M k ≤ exp (t*initialRate hex M b A x) := by
  have xf := (zero_lt_one.trans_le (xFactor_one hex))
  have K : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Kpos := zero_lt_one.trans_le K
  change 4^k*(xFactor hex^a*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  unfold initialRate
  have j := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg K))
  nlinarith only [j,mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤4))]
def sigmaRate (b : ℕ) (A x V : ℝ) := (2*A+b/x)*V
theorem normalized_sigma_cost {a b : ℕ} {A x t V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) : ((2 * a + b : ℕ) : ℝ) * V ≤ t * sigmaRate b A x V := by
  have h := fixed_cost_le hx hxt (Nat.cast_nonneg b)
  unfold sigmaRate
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right ha hV,mul_le_mul_of_nonneg_right h hV]
def outerRate (b : ℕ) (A x R V : ℝ) := sigmaRate b A x V+A*log 3+b*log (1+2*R)/x
theorem normalized_outer_bound {a b : ℕ} {A x t R V : ℝ} (hx : 0 < x) (hxt : x ≤ t)
    (ha : (a : ℝ) ≤ A * t) (hR : 0 ≤ R) (hV : 0 ≤ V) :
    (exp V)^(2*a+b)*3^a*(1+2*R)^b ≤ exp (t*outerRate b A x R V) := by
  have Rpos : 0<1+2*R := by linarith
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp]
  unfold outerRate
  have c := fixed_cost_le hx hxt (mul_nonneg (Nat.cast_nonneg b) (log_nonneg (by linarith :
      1≤1+2*R)))
  nlinarith only [c,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (by norm_num : (1:ℝ)≤3))]
def commonErrorRate (hex : Bool) (M b : ℕ) (A x V : ℝ) :=
  sigmaRate b A x V + A*log (xFactor hex) +
    (log (8/7)+log b+b*log (4*((M:ℝ)+4)))/x
theorem normalized_entry_error (hex : Bool) {M b a k : ℕ} {A x t V z : ℝ}
    (hx : 0 < x) (hxt : x ≤ t) (ha : (a : ℝ) ≤ A * t) (hV : 0 ≤ V) (hb : 1 ≤ b)
    (hk : (k : ℝ) ≤ t * z) :
    entryError hex a b M k (exp V) ≤ exp (t*(z*log 64+commonErrorRate hex M b A x V)) := by
  have B : 1 ≤ 4*((M:ℝ)+4) := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  have Bpos := zero_lt_one.trans_le B
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have xf := zero_lt_one.trans_le (xFactor_one hex)
  change 8/7*64^k*exp V^(2*a+b)*(xFactor hex^a*(b:ℝ)*(4*((M:ℝ)+4))^b) ≤ _
  rw [← log_le_iff_le_exp (by positivity)]
  repeat rw [log_mul (by positivity) (by positivity)]
  simp only [log_pow,log_exp]
  unfold commonErrorRate
  have f := fixed_cost_le hx hxt (add_nonneg (add_nonneg
    (log_nonneg (by norm_num : (1:ℝ)≤8/7)) (log_nonneg (by exact_mod_cast hb : (1:ℝ)≤ b)))
    (mul_nonneg (Nat.cast_nonneg b) (log_nonneg B)))
  nlinarith only [f,normalized_sigma_cost (b:=b) hx hxt ha hV,
    mul_le_mul_of_nonneg_right ha (log_nonneg (xFactor_one hex)),
    mul_le_mul_of_nonneg_right hk (log_nonneg (by norm_num : (1:ℝ)≤64))]
end GammaMeasure
end
-- GammaConversionEndpoint
section
open Real Polynomial
namespace GammaMeasure
def quarterXi : ℝ := sqrt (2*π) / Real.Gamma (1/4)
def thirdXi : ℝ := sqrt 3 * π / Real.Gamma (1/3)^2
theorem quarter_chart :
    quarterXi^3 * Real.Gamma (1/4) = π/CM.varpi ∧
    2*quarterXi^4 = π/CM.varpi^2 := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/4)).ne'
  have hs := sq_sqrt (by positivity : 0 ≤ 2*π)
  unfold quarterXi CM.varpi LSG.LemniscateIndep.varpi
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind
theorem third_chart :
    2*thirdXi^2*Real.Gamma (1/3)/3 = π/CM.omegaRho ∧
    8*thirdXi^3/9 = 2*π/(sqrt 3*CM.omegaRho^2) := by
  have hg := (Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)).ne'
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤3)
  unfold thirdXi CM.omegaRho
  constructor <;> field_simp [hg,Real.pi_ne_zero] <;> grind
end GammaMeasure
end
-- GammaChartHeight
section
namespace GammaMeasure
open NumberField Polynomial Real
def chartPair {K : Type*} [Field K] (square : Bool) (z v : K) : Fin 2 → K :=
  if square then ![z^3*v,2*z^4] else ![2*z^2*v/3,8*z^3/9]
def chartDegree (square : Bool) : ℕ := if square then 4 else 3
def PeriodPairSeparation (D : ℕ) (square : Bool) (x y K : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ D → 1000000 ≤ H → absAffLogHeight α ≤ H →
    exp (-(K*d*H)) ≤ max ‖((α 0: F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ) - chartPair square (x:ℂ) (y:ℂ) 1‖
end GammaMeasure
end
-- GammaDiskShape
section
namespace GammaMeasure
structure DiskCell where
  lowerDegree : ℕ
  upperDegree : ℕ
  rows : ℕ
  width : ℕ
  verticalDegree : ℕ
  rankTenths : ℕ
  outerTenths : ℕ
  jetScale : ℕ
  slope : ℕ
  nodes : ℕ
  sumEnergy : ℕ
  sumOrdinate : ℕ
def DiskCell.degreeTriple (c : DiskCell) : ℕ × ℕ × ℕ :=
  (c.lowerDegree, c.upperDegree, c.slope)
def DiskCell.valid (c : DiskCell) : Bool :=
  c.lowerDegree > 0 && c.lowerDegree ≤ c.upperDegree && c.rows % 2 == 1 &&
    c.width % 2 == 1 && 3 ≤ c.rows && c.rows ≤ c.width && c.width ≤ 200000000 &&
    c.rows ≤ c.verticalDegree && 10 < c.rankTenths && 10 < c.outerTenths &&
    0 < c.jetScale && 0 < c.slope && 1 < c.nodes && 0 < c.sumEnergy
def DiskRowSeparation (row : ℕ × ℕ × ℕ) (square : Bool) (x y : ℝ) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (α : Fin 2 → F) (H : ℝ),
    Module.finrank ℚ F ≤ row.2.1 → 1000000 ≤ H → absAffLogHeight α ≤ H →
    Real.exp (-(row.2.2:ℝ)*H) ≤ max ‖((α 0:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 0‖
      ‖((α 1:F):ℂ)-chartPair square (x:ℂ) (y:ℂ) 1‖
end GammaMeasure
end
-- GammaCellSeparation
section
namespace GammaMeasure
open Real Finset NumberField LSG.Weierstrass
namespace DiskCell
def I (c : DiskCell) (hex : Bool) := diskColumns hex c.rows c.width
def node (hex : Bool) := columnNode hex (chartOmega hex)
def radius (c : DiskCell) (hex : Bool) := chartOmega hex*c.width/2
def inner (c : DiskCell) (hex : Bool) := c.radius hex+chartOmega hex
def outer (c : DiskCell) (hex : Bool) := c.inner hex*c.outerTenths/10
def rankRatio (c : DiskCell) : ℝ := (c.rankTenths:ℝ)/10
def x (c : DiskCell) : ℝ := c.jetScale*1000000
def A (c : DiskCell) := c.rankRatio*c.rows/(c.verticalDegree+1)+1/c.x
def V (c : DiskCell) := (4*c.A*c.verticalDegree+3*c.verticalDegree/c.x)/c.rows+1/c.x
def Q (c : DiskCell) := 1/(c.rankRatio-1)
def logPrefix (c : DiskCell) (hex : Bool) :=
  let n := (c.I hex).card-1
  (n:ℝ)*log (chartOmega hex)+certificateNeighborSum .logarithm hex n
def gain (c : DiskCell) (hex : Bool) := diskGain (c.I hex) (node hex) (c.radius hex) (c.inner
    hex) (c.outer hex)
def dimRate (c : DiskCell) := log ((c.A*c.x+1)*(c.verticalDegree+1))/c.x
def height (c : DiskCell) (hex : Bool) (z : ℝ) :=
  heightRate hex c.rows c.verticalDegree c.jetScale c.A c.x z
def initial (c : DiskCell) (hex : Bool) := initialRate hex c.rows c.verticalDegree c.A c.x
def cost (c : DiskCell) (hex : Bool) :=
  c.upperDegree*(c.height hex c.V+c.Q*c.height hex 1)+c.Q*c.initial hex+
    (1+c.Q)*(c.upperDegree+1)*c.dimRate/2
def logSigma (hex : Bool) (R : ℝ) := log 8+π*(R+1)^2/(2*latticeSpacing hex*(chartOmega hex)^2)
def growth (c : DiskCell) (hex : Bool) :=
  outerRate c.verticalDegree c.A c.x (c.outer hex) (logSigma hex (c.outer hex))
def common (c : DiskCell) (hex : Bool) :=
  commonErrorRate hex c.rows c.verticalDegree c.A c.x (logSigma hex (c.inner hex))
def hermite (c : DiskCell) (hex : Bool) :=
  let I := c.I hex
  let n := I.card-1
  let X := diskCardX I (node hex) (c.radius hex) (c.logPrefix hex)
  max (X (c.inner hex)) (X (c.outer hex)-c.gain hex) +
    certificateNeighborSum .reciprocal hex n/2 + certificateNeighborSum .reciprocalSquare hex n/4 +
    log (2*(I.card:ℝ)*c.x^2)/c.x
structure Margins (c : DiskCell) (hex : Bool) : Prop where
  count : 2 ≤ (c.I hex).card
  smallDimension : 1 ≤ log ((c.A*c.x+1)*(c.verticalDegree+1))
  smallHermite : 2 ≤ log (2*((c.I hex).card:ℝ)*c.x^2)
  contraction : c.cost hex+c.growth hex+log 3/c.x < c.gain hex
  separation : c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
    c.slope/(c.jetScale+1/1000000:ℝ)
theorem logSigma_nonneg (hex : Bool) (R : ℝ) : 0≤logSigma hex R := by
  unfold logSigma
  have h := spacing_pos hex
  positivity
theorem size_bounds_of_valid (c : DiskCell) (valid : c.valid = true) :
    8 < (c.A * c.x + 1) * (c.verticalDegree + 1) ∧ 10 < c.x := by
  have hs : 0 < c.jetScale ∧ 0 < c.rankTenths ∧ 0 < c.rows ∧ 3 ≤ c.verticalDegree := by
    simp [DiskCell.valid] at valid
    omega
  obtain ⟨hs, hr, hm, hb⟩ := hs
  have scale : (1 : ℝ) ≤ c.jetScale := by exact_mod_cast hs
  have order : 10 < c.x := by unfold x; linarith
  have hx : c.x ≠ 0 := by linarith
  have hb' : (3 : ℝ) ≤ c.verticalDegree := by exact_mod_cast hb
  have denom : (c.verticalDegree : ℝ) + 1 ≠ 0 := by positivity
  have pos : 0 < c.rankRatio * c.rows * c.x := by
    unfold rankRatio
    exact mul_pos (mul_pos (div_pos (Nat.cast_pos.mpr hr) (by norm_num))
      (Nat.cast_pos.mpr hm)) (by linarith)
  have identity : (c.A * c.x + 1) * (c.verticalDegree + 1) =
      c.rankRatio * c.rows * c.x + 2 * (c.verticalDegree + 1) := by
    unfold A
    field_simp
    ring
  exact ⟨identity ▸ (by linarith), order⟩
end DiskCell
theorem chart_separation_at_height [hc7 : AnalyticData] (c : DiskCell) (hex sign : Bool) (ok : c.valid = true)
    (margins : c.Margins hex) {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (params : Fin 2 → K) (nonzero : params 0 ≠ 0) (H Δ : ℝ)
    (Hmin : 1000000 ≤ H) (height : absAffLogHeight params ≤ H)
    (degree : (Module.finrank ℚ K : ℝ) ≤ c.upperDegree)
    (rs : ∀ n : ℕ, log ((Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n)
    (period : 2≤chartOmega hex)
    (sgn : hex=true → CM.equianharmonic.derivWeierstrassP CM.hexNode =
      (if sign then (1:ℂ) else -1)*Complex.I)
    (near : ∀ k, ‖φ (params k)‖ ≤ 4) (beta : ‖chartBeta hex‖≤4) (theta : ‖chartTheta hex‖≤2)
    (dx : ‖chartBeta hex-φ (params 0)‖≤Δ) (dy : ‖chartTheta hex-φ (params 1)‖≤Δ)
    (sigmaBound : ∀ (R : ℝ), 0≤R → ∀ z : ℂ, ‖z‖≤R+1 →
      ‖sigma (chartPeriods hex) z‖ ≤ exp (DiskCell.logSigma hex R)) :
    exp (-(c.slope:ℝ)*H)<Δ := by
  obtain ⟨loD,hiD,odd,oddW,size,width,widthMax,vb,rankScale,outerScale,tau,slope,nn,_⟩ :
    0<c.lowerDegree ∧ c.lowerDegree≤c.upperDegree ∧ c.rows%2=1 ∧ c.width%2=1 ∧
    3≤c.rows ∧ c.rows≤c.width ∧ c.width≤200000000 ∧ c.rows≤c.verticalDegree ∧
    10<c.rankTenths ∧ 10<c.outerTenths ∧ 0<c.jetScale ∧ 0<c.slope ∧ 1<c.nodes ∧ 0<c.sumEnergy := by
      simpa [DiskCell.valid,and_assoc] using ok
  let M := c.rows
  let b := c.verticalDegree
  let t := initialOrder c.jetScale H
  let a := horizontalDegree c.rankRatio M b t
  let T := finalOrder M a b
  have τpos : 0<(c.jetScale:ℝ) := by exact_mod_cast tau
  have hrank : 1<c.rankRatio := by
    unfold DiskCell.rankRatio
    exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast rankScale)
  have mpos : 0<M := by dsimp [M]; omega
  have bpos : 1≤b := by dsimp [b]; omega
  have xp : 0<c.x := by unfold DiskCell.x; positivity
  have aPos : 0≤c.A := by have := hrank.le; unfold DiskCell.A; positivity
  have vPos : 0≤c.V := by unfold DiskCell.V; positivity
  have qPos : 0≤c.Q := by apply one_div_nonneg.mpr; linarith
  obtain ⟨low,tall,hA,hV,hQ⟩ := row_rounding H 1000000 c.jetScale c.rankRatio M b
    (by norm_num) Hmin τpos hrank mpos vb
  change c.x ≤ (t:ℝ) at low
  change (t:ℝ) ≤ _ at tall
  change (a:ℝ) ≤ c.A*t at hA
  change (T:ℝ) ≤ c.V*t at hV
  have tpos : 0<t := Nat.cast_pos.mp (xp.trans_le low)
  obtain ⟨_,cap,orders⟩ := row_capacity c.rankRatio M b t hrank mpos vb tpos
  let _ : NeZero M := ⟨mpos.ne'⟩
  let _ : NeZero T := ⟨(tpos.trans orders).ne'⟩
  have rowRank := row_rank_cutoff mpos a b
  have dpos := (norm_nonneg _).trans dx
  have hH : (c.jetScale:ℝ)*H ≤ t := Nat.le_ceil _
  have Rpos : 0 ≤ c.radius hex := by dsimp [DiskCell.radius]; positivity
  have innerpos : 0<c.inner hex := by unfold DiskCell.inner; linarith
  have radii : c.inner hex < c.outer hex := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast outerScale) innerpos
  let e₀ := log 64+c.common hex
  let e₁ := c.V*log 64+c.common hex
  let G := diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
      (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) t
  have hheight (z : ℝ) (hz : 0≤z) : 0≤c.height hex z := by
    have lb := log_nonneg (by exact_mod_cast bpos : (1:ℝ)≤b)
    have lx := log_nonneg (xFactor_one hex)
    have l4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤3*((M:ℝ)+4))
    change 0 ≤ z*(log 4+3*(1+log b))+c.A*log (xFactor hex)+b/c.jetScale+b*log
        (3*((M:ℝ)+4))/c.x
    positivity
  have hi : 0≤c.initial hex := by
    have lx := log_nonneg (xFactor_one hex)
    have lc := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M] : 1≤4*((M:ℝ)+4))
    change 0≤log 4+c.A*log (xFactor hex)+b*log (4*((M:ℝ)+4))/c.x
    positivity
  have h₀ := hheight 1 zero_le_one
  have tnon : 0≤(t:ℝ) := by positivity
  have det := chart_disk_determinant φ hex sign params nonzero odd size width vb rowRank cap
      orders.le
    H c.upperDegree (t*c.height hex 1) (t*c.height hex c.V) (t*c.initial hex)
    (c.inner hex) (c.outer hex) (exp (DiskCell.logSigma hex (c.inner hex)))
    (exp (DiskCell.logSigma hex (c.outer hex))) Δ (exp (t*e₀)) (exp (t*e₁)) (exp (t*c.growth hex))
    height degree (mul_nonneg tnon h₀) (mul_nonneg tnon hi) (exp_pos _).le (exp_pos _).le
        (exp_pos _) rs period margins.count
    (by unfold DiskCell.inner DiskCell.radius; linarith) radii sgn near beta theta dx dy
    (exp_pos _).le (exp_pos _).le
    (fun z hz => sigmaBound _ innerpos.le z (by linarith)) (sigmaBound _ (innerpos.trans radii).le)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by simpa using
        (Nat.cast_le.mpr hk.le : (k:ℝ)≤t)) hA)
    (fun k hk => normalized_entry_height hex xp low τpos hH bpos (by
      simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV) hA)
    (fun k hk => normalized_entry_norm hex xp low (by exact_mod_cast hk.le) hA)
    (fun k hk => by
      split
      · rename_i h
        simpa only [e₀,DiskCell.common,one_mul] using normalized_entry_error hex xp low hA
            (DiskCell.logSigma_nonneg ..)
          bpos (z:=1) (by simpa using (Nat.cast_le.mpr h.le : (k:ℝ)≤t))
      · exact normalized_entry_error hex xp low hA (DiskCell.logSigma_nonneg ..)
          bpos (by simpa [mul_comm] using (Nat.cast_le.mpr hk.le).trans hV))
    (normalized_outer_bound xp low hA (innerpos.trans radii).le (DiskCell.logSigma_nonneg ..))
  let L := (a+1)*(b+1)
  let q := ((M*t:ℕ):ℝ)/((L:ℝ)-(M*t:ℕ))
  have qnon : 0≤q := by apply div_nonneg (by positivity); exact sub_nonneg.mpr (Nat.cast_le.mpr
      cap.le)
  have dim : log (L:ℝ) ≤ t*c.dimRate := by
    have v := row_log_dimension xp low aPos (Nat.cast_nonneg a) (by positivity : 0<(b:ℝ)+1) hA
        margins.smallDimension
    have up := (div_le_iff₀ (xp.trans_le low)).mp v
    simpa [DiskCell.dimRate,L,mul_comm] using up
  have dp : 0≤c.dimRate := div_nonneg (by linarith [margins.smallDimension]) xp.le
  have cost := row_determinant_cost tnon (Nat.cast_nonneg c.upperDegree) qnon hQ h₀ hi dp
    (le_refl (t*c.height hex c.V)) (le_refl (t*c.height hex 1)) (le_refl (t*c.initial hex)) dim
  have gn := Finset.card_pos.mp (Nat.zero_lt_of_lt margins.count)
  have g := uniform_diskG0 (c.I hex) (DiskCell.node hex) (c.radius hex) (c.inner hex) (c.outer hex)
    (c.logPrefix hex) (certificateNeighborSum .reciprocal hex ((c.I hex).card-1))
    (certificateNeighborSum .reciprocalSquare hex ((c.I hex).card-1)) c.x t gn xp low tpos
        margins.smallHermite
  change log G ≤ t*c.hermite hex at g
  have GG : 0<G := by unfold G diskG0; positivity
  have early : G*exp (t*e₀) ≤ exp (t*(c.hermite hex+e₀)) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul GG.ne' (exp_pos _).ne',log_exp]; linarith
  apply separation_from_disk_margins xp low (by positivity) tall (Nat.cast_nonneg c.slope) dpos det
    cost le_rfl early le_rfl margins.contraction
  change c.cost hex + max (c.hermite hex+e₀) e₁ + log 3/c.x < _
  dsimp only [e₀,e₁]
  rw [← add_assoc, max_add_add_right]
  exact margins.separation
end GammaMeasure
end
-- GammaSigmaOrbit
section
open Complex LSG.Weierstrass Filter
open scoped Topology
namespace GammaMeasure
def sigmaGaussian (hex : Bool) : ℝ :=
  Real.pi / (2 * latticeSpacing hex * chartOmega hex ^ 2)
theorem chart_sigma_global [hc7 : AnalyticData] (hex : Bool) (z : ℂ) :
    ‖sigma (chartPeriods hex) z‖ ≤ chartOmega hex * Real.exp (sigmaGaussian hex * ‖z‖^2) := by
  cases hex
  · exact (hc7.elliptic false CM.lemniscatic rfl rfl).2.2.2 z
  · exact (hc7.elliptic true CM.equianharmonic rfl rfl).2.2.2 z
end GammaMeasure
namespace GammaMeasure
theorem chart_sigma_on_disk [hc7 : AnalyticData] (hex : Bool) (R : ℝ) (_hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R + 1) :
    ‖sigma (chartPeriods hex) z‖ ≤ Real.exp (DiskCell.logSigma hex R) := by
  have hw := (chart_period_bounds hex).2
  rw [div_lt_iff₀ Real.pi_pos] at hw
  have small : chartOmega hex ≤ 8 := by linarith [Real.pi_lt_four]
  have pos : 0 ≤ sigmaGaussian hex := by
    unfold sigmaGaussian
    have := spacing_pos hex
    positivity
  apply (chart_sigma_global hex z).trans
  rw [DiskCell.logSigma, Real.exp_add, Real.exp_log (by norm_num : 0 < (8:ℝ))]
  apply mul_le_mul small _ (Real.exp_pos _).le (by norm_num)
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) pos).trans_eq
  unfold sigmaGaussian
  ring
end GammaMeasure
end
-- GammaChartSeparation
section
namespace GammaMeasure
open Real Complex Filter NumberField LSG.Weierstrass
open scoped Topology
theorem chart_theta_norm (hex : Bool) :
    ‖chartTheta hex‖ = Real.pi/(latticeSpacing hex*(chartOmega hex)^2) := by
  cases hex
  · simp [chartTheta,latticeSpacing,chartOmega,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos CM.varpi_pos,abs_of_pos Real.pi_pos]
  · have h := CM.omegaRho_pos
    have h3 : 0<Real.sqrt 3 := by positivity
    simp [chartTheta,CM.etaRho,CM.r3,chartOmega,latticeSpacing,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,abs_of_pos h3,abs_of_pos Real.pi_pos]
    ring
theorem chart_theta_le_two (hex : Bool) :
    ‖chartTheta hex‖ ≤ 2 := by
  have hp := (chart_period_bounds hex).1
  rw [chart_theta_norm, div_le_iff₀ (mul_pos (spacing_pos hex) (sq_pos_of_pos (by linarith)))]
  have h := mul_le_mul (spacing_bounds hex).1
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hp 2) (by norm_num) (spacing_pos hex).le
  nlinarith [Real.pi_lt_four]
theorem physical_chart_pair (hex : Bool) :
    let square := !hex
    let x := if hex then thirdXi else quarterXi
    let y := if hex then Real.Gamma (1/3) else Real.Gamma (1/4)
    chartPair square (x:ℂ) (y:ℂ) = ![chartBeta hex,chartTheta hex] := by
  cases hex
  · have eq₁ := congrArg Complex.ofReal quarter_chart.1
    have eq₂ := congrArg Complex.ofReal quarter_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simpa [chartPair,chartTheta] using eq₂
  · have eq₁ := congrArg Complex.ofReal third_chart.1
    have eq₂ := congrArg Complex.ofReal third_chart.2
    funext j; fin_cases j
    · simpa [chartPair,chartBeta,chartOmega] using eq₁
    · simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
        at eq₂
      change 8*(thirdXi:ℂ)^3/9 = CM.etaRho/(CM.omegaRho:ℂ)
      rw [eq₂]; unfold CM.etaRho CM.r3
      ring_nf
theorem separation_of_cell_margins_direct [hc7 : AnalyticData] (hex : Bool) (c : DiskCell) (ok : c.valid = true)
    (margins : c.Margins hex)
    (rs : ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n) :
    DiskRowSeparation c.degreeTriple (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
          := by
  intro F nf p H degree Hmin height
  rw [physical_chart_pair hex]
  let φ : F →+* ℂ := F.subtype
  let Δ := max ‖chartBeta hex-φ (p 0)‖ ‖chartTheta hex-φ (p 1)‖
  change Real.exp (-(c.slope:ℝ)*H) ≤ max ‖φ (p 0)-chartBeta hex‖ ‖φ (p 1)-chartTheta hex‖
  rw [norm_sub_rev (φ (p 0)),norm_sub_rev (φ (p 1))]
  change _ ≤ Δ
  have hpos : 0<chartOmega hex := by linarith [(chart_period_bounds hex).1]
  have βnorm : ‖chartBeta hex‖ = Real.pi/chartOmega hex := by
    simp [chartBeta,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hpos]
  have half : 1/2 ≤ ‖chartBeta hex‖ := by
    rw [βnorm,le_div_iff₀ hpos]
    have h := (div_lt_iff₀ Real.pi_pos).mp (chart_period_bounds hex).2
    linarith
  have beta : ‖chartBeta hex‖≤3 := by
    rw [βnorm,div_le_iff₀ hpos]; linarith [Real.pi_lt_four,(chart_period_bounds hex).1]
  by_cases close : Δ < 1/2
  · have dx : ‖chartBeta hex-φ (p 0)‖≤Δ := le_max_left ..
    have dy : ‖chartTheta hex-φ (p 1)‖≤Δ := le_max_right ..
    have nz : p 0 ≠ 0 := by
      intro e
      rw [e,map_zero,sub_zero] at dx
      linarith
    have triangle (v u : ℂ) : ‖v‖ ≤ ‖u‖+‖u-v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
    have near : ∀ j, ‖φ (p j)‖≤4 := by
      intro j; fin_cases j
      · change ‖φ (p 0)‖≤4
        exact (triangle (φ (p 0)) (chartBeta hex)).trans (by linarith [dx])
      · change ‖φ (p 1)‖≤4
        exact (triangle (φ (p 1)) (chartTheta hex)).trans
          (by linarith [dy, chart_theta_le_two hex])
    obtain ⟨sign,sgn⟩ : ∃ sign : Bool, CM.equianharmonic.derivWeierstrassP CM.hexNode =
        (if sign then (1:ℂ) else -1)*Complex.I := by
      rcases CM.hex_torsion.2 with h|h
      · exact ⟨true,by simpa using h⟩
      · exact ⟨false,by simpa using h⟩
    apply (chart_separation_at_height c hex sign ok margins φ p nz H Δ Hmin height
      (by exact_mod_cast degree) rs (chart_period_bounds hex).1 (fun _ => sgn) near
      (by linarith) (chart_theta_le_two hex) dx dy
      (chart_sigma_on_disk hex)).le
  · have cs : 0<c.slope := by
      simp [DiskCell.valid] at ok
      grind
    have scale : 1≤(c.slope:ℝ)*H := one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast cs) (by linarith)
    have up := Real.add_one_le_exp ((c.slope:ℝ)*H)
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    apply le_trans _ (le_of_not_gt close)
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
abbrev PrimeEstimate := ∀ n : ℕ, Real.log ((Finset.Icc 1 n).lcm id : ℕ) ≤ (3:ℝ)*n
end GammaMeasure
end
-- GammaUniformLaw
section
open Real Finset
namespace GammaMeasure.UniformLaw
def scale (d : ℕ) : ℕ := max 48 ((d - 1).sqrt + 1)
def degreeCap (hex : Bool) : ℕ := if hex then 1000000000000 else 1000000000000
def slopeFactor (hex : Bool) : ℕ := if hex then 65000 else 65000
theorem scale_bounds (d D : ℕ) (h : 1 ≤ d) (cap : d ≤ D) :
    48 ≤ scale d ∧ scale d ≤ scale D ∧ d ≤ (scale d)^2 ∧
      (scale d)^3 ≤ max (48^3) (scale D + 7) * d := by
  let m := (d - 1).sqrt
  have lo : m^2 < d := by
    have bound : m^2 ≤ d - 1 := Nat.sqrt_le' _
    omega
  have hi : d ≤ (m+1)^2 := by
    have bound : d - 1 < (m+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have mono : scale d ≤ scale D :=
    max_le_max_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1)
  have small := le_max_left 48 (m + 1)
  have large := le_max_right 48 (m + 1)
  refine ⟨small, mono, hi.trans (Nat.pow_le_pow_left large _), ?_⟩
  by_cases hm : m + 1 ≤ 48
  · rw [show scale d = 48 from max_eq_left hm]
    exact (Nat.le_mul_of_pos_right _ h).trans
      (Nat.mul_le_mul_right d (le_max_left _ _))
  · have eqn : scale d = m+1 := max_eq_right (by omega)
    have md : m ≤ d := by nlinarith only [lo, Nat.le_mul_self m]
    have hmD : m ≤ scale D := by omega
    have cube : (m+1)^3 ≤ (m+7)*d := by
      nlinarith only [lo, md, h, Nat.mul_le_mul_left m lo.le]
    rw [eqn]
    have bound : m+7 ≤ max (48^3) (scale D+7) :=
      (by omega : m+7 ≤ scale D+7).trans (le_max_right _ _)
    exact cube.trans (Nat.mul_le_mul_right d bound)
def cell (hex : Bool) (d : ℕ) : DiskCell :=
  let t := scale d
  let M := 36*t+1
  let W := 40*t+1
  let I := diskColumns hex M W
  ⟨d, d, M, W, 64*M, 18, 40, 24*t, slopeFactor hex*t^3, I.card,
    (∑ i ∈ I, diskEnergy hex i.1 i.2).toNat, (∑ i ∈ I, ordinate hex i.2).natAbs⟩
private theorem cardinal (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    2 ≤ (diskColumns hex (36*t+1) (40*t+1)).card := by
  have fits : (2*(8*t)+1)^2 + (2*(18*t)+1)^2 ≤ (40*t+1)^2 := by
    nlinarith [Nat.le_mul_self t]
  have inc := strip_disk_lower hex (18*t) (8*t) (40*t+1) fits
  simp only [← Nat.mul_assoc] at inc
  norm_num at inc
  nlinarith [inc]
private theorem energy_pos (hex : Bool) (t : ℕ) (ht : 48 ≤ t) :
    0 < ∑ i ∈ diskColumns hex (36*t+1) (40*t+1), diskEnergy hex i.1 i.2 := by
  let I := diskColumns hex (36*t+1) (40*t+1)
  have w : (3 : ℤ) ≤ ((40*t+1 : ℕ) : ℤ) := by omega
  have mem : ((1,0) : ℤ × ℤ) ∈ I := by
    simp only [I, diskColumns, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by simp; omega, by simp; omega⟩⟩, ?_, ?_⟩
    · cases hex <;> decide
    · have w2 : (3:ℤ)^2 ≤ ((40*t+1 : ℕ) : ℤ)^2 := by nlinarith
      have low : diskEnergy hex 1 0 ≤ 12 := by cases hex <;> decide
      exact low.trans (by nlinarith)
  have nonneg (i : ℤ × ℤ) : 0 ≤ diskEnergy hex i.1 i.2 := by
    unfold diskEnergy
    cases hex <;> positivity
  have le := Finset.single_le_sum (f := fun i : ℤ × ℤ => diskEnergy hex i.1 i.2)
    (fun i _ => nonneg i) mem
  exact lt_of_lt_of_le (by cases hex <;> decide : 0 < diskEnergy hex 1 0) le
theorem valid (hex : Bool) (d : ℕ) (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (cell hex d).valid = true := by
  obtain ⟨ht, bound, _, _⟩ := scale_bounds d (degreeCap hex) hd cap
  have top : scale (degreeCap hex) ≤ 1000000 := by
    cases hex <;> simp only [degreeCap, Bool.false_eq_true, ↓reduceIte, scale, max_le_iff]
    all_goals
      constructor
      · norm_num
      · apply Nat.succ_le_of_lt
        rw [Nat.sqrt_lt']
        decide
  have hc := cardinal hex (scale d) ht
  have he := energy_pos hex (scale d) ht
  have hs : 0 < slopeFactor hex*(scale d)^3 := by
    have : 0 < slopeFactor hex := by cases hex <;> decide
    positivity
  simp only [DiskCell.valid, cell, Bool.and_eq_true, beq_iff_eq]
  repeat' apply And.intro
  all_goals try apply decide_eq_true
  all_goals first | exact hs | omega
structure Budgets (hex : Bool) : Prop where
  contraction : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + c.growth hex + log 3 / c.x < c.gain hex
  separation : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
    let c := cell hex d
    c.cost hex + (max (c.hermite hex + log 64) (c.V*log 64) + c.common hex) +
      log 3 / c.x < c.slope / (c.jetScale + 1/1000000 : ℝ)
theorem margins {hex : Bool} (bud : Budgets hex) {d : ℕ} (lo : 1 ≤ d)
    (hi : d ≤ degreeCap hex) : (cell hex d).Margins hex := by
  let c := cell hex d
  have ok := valid hex d lo hi
  have ⟨dim,ord⟩ := DiskCell.size_bounds_of_valid c ok
  have nc : 2 ≤ (c.I hex).card := cardinal hex _ (le_max_left ..)
  refine ⟨nc, ?_, ?_, bud.contraction d lo hi, bud.separation d lo hi⟩
  · exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  · have n : (2:ℝ) ≤ (c.I hex).card := by exact_mod_cast nc
    rw [Real.le_log_iff_exp_le (by positivity), show (2:ℝ)=1+1 by norm_num, Real.exp_add]
    have bound : Real.exp 1 * Real.exp 1 ≤ 9 := by
      nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
    nlinarith [sq_nonneg (c.x-10), mul_le_mul_of_nonneg_right n (sq_nonneg c.x)]
def slopeCap (hex : Bool) : ℕ := slopeFactor hex * max (48^3) (scale (degreeCap hex)+7)
theorem pair [hc7 : AnalyticData] {hex : Bool} (primes : PrimeEstimate)
    (bud : Budgets hex) : PeriodPairSeparation (degreeCap hex) (!hex)
      (if hex then thirdXi else quarterXi) (if hex then Real.Gamma (1/3) else Real.Gamma (1/4))
      (slopeCap hex) := by
  intro F nf α d H dim cap high height
  have lo := Module.finrank_pos.trans_le dim
  have sep := separation_of_cell_margins_direct hex (cell hex d) (valid hex d lo cap)
    (margins bud lo cap) primes F α H dim high height
  apply le_trans _ sep
  apply Real.exp_le_exp.mpr
  have rate : slopeFactor hex*(scale d)^3 ≤ slopeCap hex*d := by
    rw [slopeCap, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (scale_bounds d _ lo cap).2.2.2
  have rate' : ((cell hex d).slope : ℝ) ≤ (slopeCap hex : ℝ)*d := by exact_mod_cast rate
  change -((slopeCap hex : ℝ)*d*H) ≤ -((cell hex d).slope:ℝ)*H
  nlinarith [mul_le_mul_of_nonneg_right rate' (by linarith : 0 ≤ H)]
end GammaMeasure.UniformLaw
end
-- GammaUniformBudget
section
namespace GammaMeasure.UniformLaw
open Real Finset Scalar
def rangeValue (v : ℝ) (l u : ℚ) : Value :=
  ⟨max l (min u v),l,u,decide (l ≤ u),by
    intro h
    exact ⟨le_max_left ..,max_le (by exact_mod_cast of_decide_eq_true h) (min_le_left ..)⟩⟩
theorem rangeValue_val {v : ℝ} {l u : ℚ} (h : (l : ℝ) ≤ v ∧ v ≤ u) :
    (rangeValue v l u).val = v := by
  change max _ (min _ _) = _
  rw [min_eq_right h.2,max_eq_right h.1]
structure NormalizedInput where
  scale : ℝ
  dimension : ℝ
  count : ℝ
  centroid : ℝ
  moment : ℝ
  period : ℝ
  deriving Inhabited
def countLo (hex : Bool) : ℚ := if hex then 1276.40 else 1209.26
def countHi (hex : Bool) : ℚ := if hex then 1279.58 else 1212.30
def rmsHi (hex : Bool) : ℚ := if hex then 13.505 else 13.941
def centroidHi (hex : Bool) : ℚ := if hex then 0.01203 else 0
def maxScale (hex : Bool) : ℚ := if hex then 1000000 else 1000000
structure NormalizedInput.Valid (hex : Bool) (i : NormalizedInput) : Prop where
  t : 48 ≤ i.scale ∧ i.scale ≤ maxScale hex
  d : 0 ≤ i.dimension ∧ i.dimension ≤ 1
  n : (countLo hex:ℝ) ≤ i.count ∧ i.count ≤ countHi hex
  m₁ : 0 ≤ i.centroid ∧ i.centroid ≤ centroidHi hex
  m₂ : 0 ≤ i.moment ∧ i.moment ≤ ((rmsHi hex)^2:ℚ)
  ω : 2 ≤ i.period ∧ i.period ≤ 6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem geometry_ranges (hex : Bool) :
    (countLo hex:ℝ) ≤ (geometry hex).1.val ∧
    (geometry hex).2.1.val ≤ countHi hex ∧ (geometry hex).2.2.val ≤ rmsHi hex := by
  have check : (geometry hex).1.ok && (geometry hex).2.1.ok && (geometry hex).2.2.ok &&
      decide (countLo hex ≤ (geometry hex).1.lo ∧ (geometry hex).2.1.hi ≤ countHi hex ∧
        (geometry hex).2.2.hi ≤ rmsHi hex) := by
    cases hex <;> decide +kernel
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at check
  obtain ⟨⟨⟨v,w⟩,z⟩,lo,hi,rms⟩ := check
  exact ⟨(by exact_mod_cast lo : (countLo hex:ℝ) ≤ (geometry hex).1.lo).trans
      (((geometry hex).1.sound v).1),
    (((geometry hex).2.1.sound w).2).trans (by exact_mod_cast hi),
    (((geometry hex).2.2.sound z).2).trans (by exact_mod_cast rms)⟩
def physicalInput (hex : Bool) (d : ℕ) : NormalizedInput :=
  let t : ℝ := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  ⟨t,d/t^2,I.card/t^2, diskMu1 I (DiskCell.node hex)/(ω*t),
    diskMu2 I (DiskCell.node hex)/(ω*t)^2,ω⟩
theorem physical_valid {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    (physicalInput hex d).Valid hex := by
  let t := scale d
  let I := (cell hex d).I hex
  let ω := chartOmega hex
  obtain ⟨floor,upper,dim,_⟩ := scale_bounds d (degreeCap hex) hd cap
  have floor' : (48:ℝ) ≤ t := by exact_mod_cast floor
  have tp : 0 < (t:ℝ) := by linarith
  have tp2 := sq_pos_of_pos tp
  have tmax : (scale (degreeCap hex):ℝ) ≤ maxScale hex := by
    have hs : scale (degreeCap hex) ≤ (if hex then 1000000 else 1000000) := by
      cases hex <;> decide +kernel
    cases hex <;> norm_num [maxScale] at hs ⊢ <;> exact_mod_cast hs
  have vp := spacing_pos hex
  have ⟨op,ou⟩ := chart_period_bounds hex
  have op' : 0 < ω := by dsimp [ω]; linarith
  have top : ω ≤ 6 := by
    have := (div_lt_iff₀ pi_pos).mp ou
    dsimp [ω]
    linarith [pi_lt_four]
  have ⟨nl,nu,_⟩ := scaled_geometry hex t floor
  have ⟨ml,mu⟩ := physical_moments hex t floor op'.le
  have ⟨gl,gu,gr⟩ := geometry_ranges hex
  obtain ⟨cl,cu,cr⟩ := geometry_spec hex
  rw [cl] at gl
  rw [cu] at gu
  rw [cr] at gr
  have countL := (le_div_iff₀ vp).mp gl
  have countU := (div_le_iff₀ vp).mp gu
  have lb := mul_le_mul_of_nonneg_left countL tp2.le
  have ub := mul_le_mul_of_nonneg_left countU tp2.le
  change (t:ℝ)^2*_ ≤ (I.card:ℝ)*_ at nl
  change (I.card:ℝ)*_ ≤ (t:ℝ)^2*_ at nu
  have den := mul_pos op' tp
  have rmsB := (sqrt_le_iff).mp gr
  constructor
  · exact ⟨floor',(by exact_mod_cast upper : (t:ℝ) ≤ scale (degreeCap hex)).trans tmax⟩
  · exact ⟨div_nonneg (Nat.cast_nonneg _) tp2.le,(div_le_one tp2).mpr (by exact_mod_cast dim)⟩
  · change (countLo hex:ℝ) ≤ (I.card:ℝ)/(t:ℝ)^2 ∧ (I.card:ℝ)/(t:ℝ)^2 ≤ (countHi hex:ℝ)
    rw [le_div_iff₀ tp2,div_le_iff₀ tp2]
    constructor
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [lb,nl]
    · apply le_of_mul_le_mul_right (a := latticeSpacing hex) _ vp
      nlinarith only [ub,nu]
  · change 0 ≤ diskMu1 I _ / _ ∧ _ ≤ _
    constructor
    · exact div_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) den.le
    · apply (div_le_iff₀ den).mpr
      apply ml.trans
      cases hex
      · norm_num [centroidHi]
      · have sq := sq_sqrt (by positivity : 0 ≤ (3:ℝ))
        have lim : sqrt 3 ≤ 1.7321 := by nlinarith [sqrt_nonneg 3]
        norm_num [centroidHi]
        nlinarith only [op',mul_le_mul_of_nonneg_left lim op'.le,
          mul_le_mul_of_nonneg_left floor' op'.le]
  · constructor
    · exact div_nonneg (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
        (sq_nonneg _)
    · change diskMu2 I _ / (ω*(t:ℝ))^2 ≤ _
      push_cast
      change diskMu2 I (DiskCell.node hex) ≤ (ω*(t:ℝ))^2 * _ at mu
      rw [mul_comm ((ω*(t:ℝ))^2)] at mu
      exact ((div_le_iff₀ (sq_pos_of_pos den)).mpr mu).trans rmsB.2
  · exact ⟨op,top⟩
def SameBox (a b : Value) : Prop := a.lo=b.lo ∧ a.hi=b.hi ∧ a.ok=b.ok
structure BoxFamily where
  atInput : NormalizedInput → Value
  independent : ∀ i j, SameBox (atInput i) (atInput j)
namespace BoxFamily
def constant (v : Value) : BoxFamily := ⟨fun _ => v, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
def coord (f : NormalizedInput → ℝ) (l u : ℚ) : BoxFamily :=
  ⟨fun i => rangeValue (f i) l u,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
def unary (f : Value → Value)
    (hf : ∀ a b, SameBox a b → SameBox (f a) (f b)) (a : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i), fun i j => hf _ _ (a.independent i j)⟩
def binary (f : Value → Value → Value)
    (hf : ∀ a b c d, SameBox a c → SameBox b d → SameBox (f a b) (f c d))
    (a b : BoxFamily) : BoxFamily :=
  ⟨fun i => f (a.atInput i) (b.atInput i),
    fun i j => hf _ _ _ _ (a.independent i j) (b.independent i j)⟩
def add := binary plus (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
  change al=cl ∧ au=cu ∧ ak=ck at ha
  change bl=dl ∧ bu=du ∧ bk=dk at hb
  obtain ⟨rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl⟩ := hb
  exact ⟨rfl,rfl,rfl⟩)
def sub := binary minus (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
  change al=cl ∧ au=cu ∧ ak=ck at ha
  change bl=dl ∧ bu=du ∧ bk=dk at hb
  obtain ⟨rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl⟩ := hb
  exact ⟨rfl,rfl,rfl⟩)
def mul := binary times (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
  change al=cl ∧ au=cu ∧ ak=ck at ha
  change bl=dl ∧ bu=du ∧ bk=dk at hb
  obtain ⟨rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl⟩ := hb
  exact ⟨rfl,rfl,rfl⟩)
def div := binary divide (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
  change al=cl ∧ au=cu ∧ ak=ck at ha
  change bl=dl ∧ bu=du ∧ bk=dk at hb
  obtain ⟨rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl⟩ := hb
  exact ⟨rfl,rfl,rfl⟩)
def max := binary maximum (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
  change al=cl ∧ au=cu ∧ ak=ck at ha
  change bl=dl ∧ bu=du ∧ bk=dk at hb
  obtain ⟨rfl,rfl,rfl⟩ := ha
  obtain ⟨rfl,rfl,rfl⟩ := hb
  exact ⟨rfl,rfl,rfl⟩)
def sqrt := unary root (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ha
  change al=bl ∧ au=bu ∧ ak=bk at ha
  obtain ⟨rfl,rfl,rfl⟩ := ha
  exact ⟨rfl,rfl,rfl⟩)
def log := unary logarithm (by
  rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ha
  change al=bl ∧ au=bu ∧ ak=bk at ha
  obtain ⟨rfl,rfl,rfl⟩ := ha
  exact ⟨rfl,rfl,rfl⟩)
instance : Add BoxFamily := ⟨add⟩
instance : Sub BoxFamily := ⟨sub⟩
instance : Mul BoxFamily := ⟨mul⟩
instance : Div BoxFamily := ⟨div⟩
instance (n : ℕ) : OfNat BoxFamily n := ⟨constant (rat n)⟩
def pow (a : BoxFamily) (n : ℕ) : BoxFamily := unary (fun v => v^n) (by
  intro u v h
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have f : ∀ a b c d, SameBox a c → SameBox b d → SameBox (times a b) (times c d) := by
      rintro ⟨av,al,au,ak,sa⟩ ⟨bv,bl,bu,bk,sb⟩ ⟨cv,cl,cu,ck,sc⟩ ⟨dv,dl,du,dk,sd⟩ ha hb
      change al=cl ∧ au=cu ∧ ak=ck at ha
      change bl=dl ∧ bu=du ∧ bk=dk at hb
      obtain ⟨rfl,rfl,rfl⟩ := ha
      obtain ⟨rfl,rfl,rfl⟩ := hb
      exact ⟨rfl,rfl,rfl⟩
    exact f _ _ _ _ ih h) a
instance : HPow BoxFamily ℕ BoxFamily := ⟨pow⟩
@[simp] theorem at_plus (a b : BoxFamily) (i) : (a+b).atInput i = a.atInput i + b.atInput i := rfl
@[simp] theorem at_minus (a b : BoxFamily) (i) : (a-b).atInput i = a.atInput i - b.atInput i := rfl
@[simp] theorem at_times (a b : BoxFamily) (i) : (a*b).atInput i = a.atInput i * b.atInput i := rfl
@[simp] theorem at_divide (a b : BoxFamily) (i) : (a/b).atInput i = a.atInput i / b.atInput i := rfl
@[simp] theorem at_num (n : ℕ) (i) : (ofNat(n) : BoxFamily).atInput i = ofNat(n) := rfl
@[simp] theorem at_pow (a : BoxFamily) (n : ℕ) (i) :
    (a^n).atInput i = (a.atInput i)^n := rfl
@[simp] theorem at_sqrt (a : BoxFamily) (i) : a.sqrt.atInput i = root (a.atInput i) := rfl
@[simp] theorem at_log (a : BoxFamily) (i) : a.log.atInput i = logarithm (a.atInput i) := rfl
@[simp] theorem at_max (a b : BoxFamily) (i) :
    (max a b).atInput i = maximum (a.atInput i) (b.atInput i) := rfl
@[simp] theorem at_constant (a : Value) (i) : (constant a).atInput i = a := rfl
@[simp] theorem at_coord (f : NormalizedInput → ℝ) (l u : ℚ) (i) :
    (coord f l u).atInput i = rangeValue (f i) l u := rfl
end BoxFamily
def budgetProgram (hex : Bool) : BoxFamily × BoxFamily :=
  let t := BoxFamily.coord NormalizedInput.scale 48 (maxScale hex)
  let d := BoxFamily.coord NormalizedInput.dimension 0 1
  let N := BoxFamily.coord NormalizedInput.count (countLo hex) (countHi hex)
  let m₁ := BoxFamily.coord NormalizedInput.centroid 0 (centroidHi hex)
  let m₂ := BoxFamily.coord NormalizedInput.moment 0 ((rmsHi hex)^2)
  let ω := BoxFamily.coord NormalizedInput.period 2 6
  let e := 1/t
  let e2 := e^(2:ℕ)
  let x := 24000000*t
  let bs := 64*(36+e)
  let b := bs*t
  let K := (36+e)*t+4
  let A := (9/5)/(64+1/((36+e)*t))+1/x
  let Z := 4*A*64+3*64/x+1/x
  let lx := if hex then 0 else BoxFamily.log (5/4)
  let ρ := BoxFamily.log 4+A*lx+bs*BoxFamily.log (4*K)/24000000
  let col := A*lx+bs/24+bs*BoxFamily.log (3*K)/24000000
  let ell := BoxFamily.log 4+BoxFamily.constant (rat (3))*(1+BoxFamily.log b)
  let q : BoxFamily := 5/4
  let cost := d*((1+q)*col+(Z+q)*ell)+q*ρ*e2+
    (1+q)*(d+e2)*BoxFamily.log ((A*x+1)*(b+1))/(2*x) + BoxFamily.log 3*e2/x
  let rad := 20+e/2
  let r := 20+3*e/2
  let out := 4*r
  let v := BoxFamily.constant (spacing hex)
  let σ (w : BoxFamily) := BoxFamily.log 8*e2+(BoxFamily.constant piBox)*(w+e/ω)^(2:ℕ)/(2*v)
  let cf := 2*A+bs/24000000
  let growth := cf*σ out+A*BoxFamily.log 3*e2+bs/24000000*BoxFamily.log (1+2*ω*t*out)*e2
  let common := cf*σ r+A*lx*e2+(BoxFamily.log (8/7)+BoxFamily.log b)*e2/x+
    bs*BoxFamily.log (4*K)/24000000*e2
  let V (w : BoxFamily) := w^(2:ℕ)+m₂+2*w*m₁
  let vs := 1/(16*r)
  let gain := N*(BoxFamily.log (out/BoxFamily.sqrt (V r))-vs*m₁-vs^(2:ℕ)*m₂/(2*(1-vs*rad)))
  let n := N-e2
  let c := (BoxFamily.constant piBox)/v
  let X (w : BoxFamily) := n*(BoxFamily.log ((1+e2/n)*c*V w/n)/2+1/2-BoxFamily.log (9/10))+
    e2*(900+BoxFamily.log (ω*(w+rad)*t))
  let hermite := BoxFamily.max (X r) (X out-gain)+(n/8+400*e2)/2+(n/64+400*e2)/4+
    BoxFamily.log (2*N*t^(2:ℕ)*x*x)*e2/x
  let err := BoxFamily.max (hermite+BoxFamily.log 64*e2) (Z*BoxFamily.log 64*e2)+common
  (gain-cost-growth, (if hex then 65000 else 65000)-(24+e/1000000)*(cost+err))
def normalizedMargins (hex : Bool) (i : NormalizedInput) : Value × Value :=
  ((budgetProgram hex).1.atInput i,(budgetProgram hex).2.atInput i)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem normalized_positive (hex : Bool) (i : NormalizedInput) :
    0 < (normalizedMargins hex i).1.val ∧ 0 < (normalizedMargins hex i).2.val := by
  have lower (a : BoxFamily) (h : (a.atInput default).ok && decide (0 < (a.atInput default).lo)) :
      0 < (a.atInput i).val := by
    apply lt_of_le_of_lt (by norm_num : (0:ℝ) ≤ ((0:ℚ):ℝ))
    apply lower_of_check
    obtain ⟨l,_,k⟩ := a.independent i default
    rwa [l,k]
  have check (h : Bool) : 0 < ((budgetProgram h).1.atInput i).val ∧
      0 < ((budgetProgram h).2.atInput i).val := by
    cases h
    · exact ⟨lower (budgetProgram false).1 (by decide +kernel),
        lower (budgetProgram false).2 (by decide +kernel)⟩
    · exact ⟨lower (budgetProgram true).1 (by decide +kernel),
        lower (budgetProgram true).2 (by decide +kernel)⟩
  exact check hex
end GammaMeasure.UniformLaw
end
-- GammaUniformTransport
section
namespace GammaMeasure.UniformLaw
open Real Finset
theorem cardinal_scale {n t ω V R c L : ℝ} (hn : 0 < n) (ht : 0 < t) (ho : 0 < ω)
    (hv : 0 < V) (hc : 0 < c)
    (low : n / 2 * log (n / c) + n * (log (9 / 10) - 1 / 2) - 900 ≤ L) :
    n/2*log ((n+1)*(ω*t)^2*V/n)+log (ω*t*R)-(n*log ω+L) ≤
      t^2*((n/t^2)*(log ((1+(1/t)^2/(n/t^2))*c*V/(n/t^2))/2+
        1/2-log (9/10))+(1/t)^2*(900+log (ω*R*t))) := by
  have h1 : 1+(1/t)^2/(n/t^2) = (n+1)/n := by field_simp
  have h2 : (n+1)*(ω*t)^2*V/n = ω^2*((n+1)/n*c*V/(n/t^2))*(n/c) := by
    field_simp
  have pos : 0 < (n+1)/n*c*V/(n/t^2) := by positivity
  rw [h1,h2,log_mul (by positivity) (by positivity), log_mul (by positivity) pos.ne',
    log_pow, show ω*t*R=ω*R*t by ring]
  have ident (a b : ℝ) : t^2*(n/t^2*a+(1/t)^2*b)=n*a+b := by field_simp
  rw [ident]
  linarith
namespace NormalizedInput
def e (i : NormalizedInput) := 1/i.scale
def x (i : NormalizedInput) := 24000000*i.scale
def bs (i : NormalizedInput) := 64*(36+i.e)
def b (i : NormalizedInput) := i.bs*i.scale
def K (i : NormalizedInput) := (36+i.e)*i.scale+4
def A (i : NormalizedInput) := (9/5)/(64+1/((36+i.e)*i.scale))+1/i.x
def Z (i : NormalizedInput) := 4*i.A*64+3*64/i.x+1/i.x
def lx (hex : Bool) : ℝ := if hex then 0 else log (5/4)
def ρ (i : NormalizedInput) (hex : Bool) :=
  log 4+i.A*lx hex+i.bs*log (4*i.K)/24000000
def col (i : NormalizedInput) (hex : Bool) :=
  i.A*lx hex+i.bs/24+i.bs*log (3*i.K)/24000000
def ell (i : NormalizedInput) := log 4+(3)*(1+log i.b)
def cost (i : NormalizedInput) (hex : Bool) :=
  let q : ℝ := 5/4
  i.dimension*((1+q)*i.col hex+(i.Z+q)*i.ell)+q*i.ρ hex*i.e^2+
    (1+q)*(i.dimension+i.e^2)*log ((i.A*i.x+1)*(i.b+1))/(2*i.x) + log 3*i.e^2/i.x
def rad (i : NormalizedInput) := 20+i.e/2
def r (i : NormalizedInput) := 20+3*i.e/2
def σ (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  log 8*i.e^2+π*(w+i.e/i.period)^2/(2*latticeSpacing hex)
def cf (i : NormalizedInput) := 2*i.A+i.bs/24000000
def growth (i : NormalizedInput) (hex : Bool) :=
  let w := 4*i.r
  i.cf*i.σ hex w+i.A*log 3*i.e^2+i.bs/24000000*log (1+2*i.period*i.scale*w)*i.e^2
def common (i : NormalizedInput) (hex : Bool) :=
  i.cf*i.σ hex i.r+i.A*lx hex*i.e^2+(log (8/7)+log i.b)*i.e^2/i.x+
    i.bs*log (4*i.K)/24000000*i.e^2
def V (i : NormalizedInput) (w : ℝ) := w^2+i.moment+2*w*i.centroid
def vs (i : NormalizedInput) := 1/(16*i.r)
def gain (i : NormalizedInput) :=
  i.count*(log (4*i.r/sqrt (i.V i.r))-i.vs*i.centroid-i.vs^2*i.moment/(2*(1-i.vs*i.rad)))
def n (i : NormalizedInput) := i.count-i.e^2
def X (i : NormalizedInput) (hex : Bool) (w : ℝ) :=
  let c := π/latticeSpacing hex
  i.n*(log ((1+i.e^2/i.n)*c*i.V w/i.n)/2+1/2-log (9/10))+
    i.e^2*(900+log (i.period*(w+i.rad)*i.scale))
def hermite (i : NormalizedInput) (hex : Bool) :=
  max (i.X hex i.r) (i.X hex (4*i.r)-i.gain)+(i.n/8+400*i.e^2)/2+
    (i.n/64+400*i.e^2)/4+log (2*i.count*i.scale^2*i.x*i.x)*i.e^2/i.x
def error (i : NormalizedInput) (hex : Bool) :=
  max (i.hermite hex+log 64*i.e^2) (i.Z*log 64*i.e^2)+i.common hex
end NormalizedInput
open Scalar
theorem normalized_slacks {hex : Bool} {i : NormalizedInput} (v : i.Valid hex) :
    0 < i.gain-i.cost hex-i.growth hex ∧
    0 < (slopeFactor hex:ℝ)-(24+i.e/1000000)*(i.cost hex+i.error hex) := by
  have h := normalized_positive hex i
  have rt (x : Value) : (root x).val = sqrt x.val := rfl
  have lg (x : Value) : (logarithm x).val = log x.val := rfl
  have mx (x y : Value) : (maximum x y).val = max x.val y.val := rfl
  have u : (rangeValue i.scale 48 (maxScale hex)).val = i.scale :=
    rangeValue_val (by simpa using v.t)
  have d : (rangeValue i.dimension 0 1).val = i.dimension :=
    rangeValue_val (by simpa using v.d)
  have m₁ := rangeValue_val (v := i.centroid) (l := 0) (u := centroidHi hex) (by simpa using v.m₁)
  have m₂ := rangeValue_val (v := i.moment) (l := 0) (u := (rmsHi hex)^2) (by simpa using v.m₂)
  have ω := rangeValue_val (v := i.period) (l := 2) (u := 6) (by simpa using v.ω)
  have cnt := rangeValue_val v.n
  cases hex <;>
    simpa only [normalizedMargins, budgetProgram, BoxFamily.at_plus, BoxFamily.at_minus,
      BoxFamily.at_times, BoxFamily.at_divide, BoxFamily.at_sqrt, BoxFamily.at_pow,
      BoxFamily.at_log, BoxFamily.at_max, BoxFamily.at_coord, BoxFamily.at_num,
      BoxFamily.at_constant, slopeFactor, NormalizedInput.e, NormalizedInput.x,
      NormalizedInput.bs, NormalizedInput.b, NormalizedInput.K, NormalizedInput.A,
      NormalizedInput.Z, NormalizedInput.lx, NormalizedInput.ρ, NormalizedInput.col,
      NormalizedInput.ell, NormalizedInput.cost, NormalizedInput.rad, NormalizedInput.r,
      NormalizedInput.σ, NormalizedInput.cf, NormalizedInput.growth, NormalizedInput.common,
      NormalizedInput.V, NormalizedInput.vs, NormalizedInput.gain, NormalizedInput.n,
      NormalizedInput.X, NormalizedInput.hermite, NormalizedInput.error, spacing, latticeSpacing,
      ↓reduceIte, Bool.false_eq_true, val_add, val_mul, val_sub, val_div, val_pow, val_num,
      rat_val, rt, lg, mx, u,d,m₁,m₂,ω,cnt, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Rat.cast_div, Rat.cast_ofNat,
      show piBox.val = π from rfl] using h
structure Realization (hex : Bool) (c : DiskCell) (i : NormalizedInput) : Prop where
  tp : 0 < i.scale
  wp : 0 < i.period
  period : chartOmega hex = i.period
  dim : (c.upperDegree:ℝ) = i.dimension*i.scale^2
  card : ((c.I hex).card:ℝ) = i.count*i.scale^2
  count : 2 ≤ (c.I hex).card
  m₁ : diskMu1 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)*i.centroid
  m₂ : diskMu2 (c.I hex) (DiskCell.node hex) = (i.period*i.scale)^2*i.moment
  x : c.x = i.x
  A : c.A = i.A
  Z : c.V = i.Z
  Q : c.Q = 5/4
  rows : (c.rows:ℝ)+4 = i.K
  b : (c.verticalDegree:ℝ) = i.b
  jet : (c.jetScale:ℝ) = 24*i.scale
  rad : c.radius hex = i.period*i.scale*i.rad
  inner : c.inner hex = i.period*i.scale*i.r
  outer : c.outer hex = i.period*i.scale*(4*i.r)
  slope : (c.slope:ℝ) = (slopeFactor hex:ℝ)*i.scale^3
theorem realize {hex : Bool} {d : ℕ} (hd : 1 ≤ d) (cap : d ≤ degreeCap hex) :
    Realization hex (cell hex d) (physicalInput hex d) := by
  let t : ℝ := scale d
  let ω := chartOmega hex
  let c := cell hex d
  have h : 0 < t := by
    have h : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    linarith
  have o : 0 < ω := by
    have := (chart_period_bounds hex).1
    dsimp [ω]; linarith
  have hrow : 0 < (36*t+1) := by positivity
  have eqb : (36+1/t)*t=36*t+1 := by field_simp
  have eqA : (9/5:ℝ)*(36*t+1)/(64*(36*t+1)+1) =
      (9/5)/(64+1/((36+1/t)*t)) := by
    rw [eqb]
    have den : 64+1/(36*t+1) ≠ 0 := by positivity
    have den' : 64*(36*t+1)+1 ≠ 0 := by positivity
    field_simp
  have card : 2 ≤ (c.I hex).card := by
    let v := physical_valid hd cap
    have hn := v.n.1
    have l : (2:ℝ) ≤ countLo hex := by cases hex <;> norm_num [countLo]
    change (countLo hex:ℝ) ≤ ((c.I hex).card:ℝ)/t^2 at hn
    have b := (le_div_iff₀ (sq_pos_of_pos h)).mp (l.trans hn)
    have ht : (48:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (scale_bounds d _ hd cap).1
    exact_mod_cast (by nlinarith [sq_nonneg (t-1)] : (2:ℝ) ≤ (c.I hex).card)
  have hx : (cell hex d).x = (physicalInput hex d).x := by
    change (((24*scale d:ℕ):ℝ)*1000000) = 24000000*t
    push_cast; dsimp [t]; ring
  have ha : (cell hex d).A = (physicalInput hex d).A := by
    unfold DiskCell.A NormalizedInput.A
    rw [hx]
    congr 1
    change (18:ℝ)/10*((36*scale d+1:ℕ):ℝ)/(((64*(36*scale d+1):ℕ):ℝ)+1) = _
    push_cast
    rw [show (18:ℝ)/10 = 9/5 by norm_num]
    exact eqA
  constructor
  · exact h
  · exact o
  · rfl
  · change (d:ℝ) = d/t^2*t^2; field_simp
  · change ((c.I hex).card:ℝ) = ((c.I hex).card:ℝ)/t^2*t^2; field_simp
  · exact card
  · change _ = (ω*t)*(_/(ω*t)); field_simp
  · change _ = (ω*t)^2*(_/(ω*t)^2); field_simp
  · exact hx
  · exact ha
  · unfold DiskCell.V NormalizedInput.Z
    rw [hx,ha]
    change (4*_ * ((64*(36*scale d+1):ℕ):ℝ) +
      3*((64*(36*scale d+1):ℕ):ℝ)/(24000000*t)) /
        ((36*scale d+1:ℕ):ℝ) + 1/(24000000*t) = _
    push_cast
    change (4*_ * (64*(36*t+1))+3*(64*(36*t+1))/(24000000*t))/(36*t+1)+1/(24000000*t) =
      4*(physicalInput hex d).A*64+3*64/(24000000*t)+1/(24000000*t)
    field_simp
  · norm_num [DiskCell.Q,DiskCell.rankRatio,cell]
  · change ((36*scale d+1:ℕ):ℝ)+4=((36+1/t)*t)+4
    rw [eqb]; push_cast; rfl
  · change ((64*(36*scale d+1):ℕ):ℝ)=64*(36+1/t)*t
    rw [mul_assoc,eqb]; push_cast; rfl
  · change ((24*scale d:ℕ):ℝ)=24*t
    push_cast; rfl
  · change ω*((40*scale d+1:ℕ):ℝ)/2=ω*t*(20+(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ω*((40*scale d+1:ℕ):ℝ)/2+ω=ω*t*(20+3*(1/t)/2)
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change (ω*((40*scale d+1:ℕ):ℝ)/2+ω)*40/10=ω*t*(4*(20+3*(1/t)/2))
    push_cast; simp only [show ((scale d:ℕ):ℝ) = t from rfl]; field_simp; ring
  · change ((slopeFactor hex*(scale d)^3:ℕ):ℝ) = _*t^3
    push_cast; rfl
end GammaMeasure.UniformLaw
end
-- GammaUniformDeduction
section
namespace GammaMeasure.UniformLaw
open Real Finset
namespace Realization
variable {hex : Bool} {c : DiskCell} {i : NormalizedInput}
theorem arithmetic (h : Realization hex c i) :
    c.cost hex+log 3/c.x = i.scale^2*i.cost hex ∧
    c.growth hex = i.scale^2*i.growth hex ∧ c.common hex = i.scale^2*i.common hex := by
  have tp := h.tp
  have wp := h.wp
  have xp : 0 < i.x := by unfold NormalizedInput.x; positivity
  have v := spacing_pos hex
  have lx : log (xFactor hex) = NormalizedInput.lx hex := by
    cases hex <;> simp [xFactor,NormalizedInput.lx]
  have ba : i.b/i.x = i.bs/24000000 := by
    unfold NormalizedInput.b NormalizedInput.x
    field_simp
  have bj : i.b/(24*i.scale)=i.bs/24 := by unfold NormalizedInput.b; field_simp
  have hat (z : ℝ) : c.height hex z = z*i.ell+i.col hex := by
    unfold DiskCell.height heightRate NormalizedInput.col NormalizedInput.ell
    rw [h.A,h.b,h.jet,h.x,h.rows,lx,bj]
    rw [show i.b*log (3*i.K)/i.x=(i.b/i.x)*log (3*i.K) by ring,ba]
    ring
  have ini : c.initial hex = i.ρ hex := by
    unfold DiskCell.initial initialRate NormalizedInput.ρ
    rw [h.A,h.b,h.x,h.rows,lx,show i.b*log (4*i.K)/i.x=(i.b/i.x)*log (4*i.K) by ring,ba]
    ring
  have sig (w : ℝ) : DiskCell.logSigma hex (i.period*i.scale*w) = i.scale^2*i.σ hex w := by
    unfold DiskCell.logSigma NormalizedInput.σ NormalizedInput.e
    rw [h.period]
    field_simp
  have coeff : 2*c.A+(c.verticalDegree:ℝ)/c.x = i.cf := by
    rw [h.A,h.b,h.x,ba]; rfl
  constructor
  · unfold DiskCell.cost DiskCell.dimRate
    rw [hat,hat,ini,h.dim,h.Q,h.A,h.Z,h.b,h.x]
    unfold NormalizedInput.cost NormalizedInput.e
    field_simp
    ring
  constructor
  · unfold DiskCell.growth outerRate sigmaRate
    rw [coeff,h.outer,sig,h.A,h.b,h.x]
    unfold NormalizedInput.growth NormalizedInput.e
    have bt : i.b=i.bs*i.scale := rfl
    rw [bt]
    unfold NormalizedInput.x
    ring_nf
    field_simp
    ring
  · unfold DiskCell.common commonErrorRate sigmaRate
    rw [coeff,h.inner,sig,h.A,h.b,h.rows,h.x,lx]
    unfold NormalizedInput.common NormalizedInput.e
    have term : i.b*log (4*i.K)/i.x=i.bs*log (4*i.K)/24000000 := by
      rw [show i.b*_/i.x=i.b/i.x*log (4*i.K) by ring,ba]
      ring
    rw [add_div,term]
    field_simp
    ring
theorem diskV_eq (h : Realization hex c i) (w : ℝ) :
    diskV (c.I hex) (DiskCell.node hex) (i.period*i.scale*w) =
      (i.period*i.scale)^2*i.V w := by
  unfold diskV NormalizedInput.V
  rw [h.m₁,h.m₂]
  ring
theorem gain_eq (h : Realization hex c i) :
    c.gain hex = i.scale^2*i.gain := by
  have ht := h.tp
  have hp := h.wp
  have hr : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  let w := i.period*i.scale
  have wp : 0 < w := mul_pos hp ht
  have lhs : (w*i.r)/(w*(4*i.r))^2 = i.vs/w := by
    unfold NormalizedInput.vs
    field_simp
    norm_num
  have lratio : w*(4*i.r)/sqrt (w^2*i.V i.r) = 4*i.r/sqrt (i.V i.r) := by
    rw [sqrt_mul (sq_nonneg w),sqrt_sq wp.le,mul_div_mul_left _ _ wp.ne']
  unfold DiskCell.gain diskGain NormalizedInput.gain
  rw [h.inner,h.outer,h.rad,h.m₁,h.m₂,h.card,h.diskV_eq]
  simp only [show i.period*i.scale=w from rfl]
  rw [lhs,lratio]
  rw [show i.vs/w*(w*i.rad)=i.vs*i.rad by field_simp]
  rw [show i.vs/w*(w*i.centroid)=i.vs*i.centroid by field_simp]
  rw [show (i.vs/w)^2*(w^2*i.moment)=i.vs^2*i.moment by field_simp]
  ring
theorem hermite_le (h : Realization hex c i) (bound : i.Valid hex)
    (neighbours :
      let n := (c.I hex).card - 1
      (n : ℝ) / 2 * log (n / (π / latticeSpacing hex)) + n * (log (9 / 10) - 1 / 2) - 900 ≤
          certificateNeighborSum .logarithm hex n ∧
      certificateNeighborSum .reciprocal hex n ≤ n / 8 + 400 ∧
      certificateNeighborSum .reciprocalSquare hex n ≤ n / 64 + 400) :
    c.hermite hex ≤ i.scale^2*i.hermite hex := by
  let n := (c.I hex).card-1
  let w := i.period*i.scale
  have ht := h.tp
  have ho := h.wp
  have npos : 0 < (n:ℝ) := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : 0 < n)
  have nc : ((c.I hex).card:ℝ)=(n:ℝ)+1 := by
    have := h.count
    exact_mod_cast (by dsimp [n]; omega : (c.I hex).card=n+1)
  have sn : (n:ℝ)/i.scale^2=i.n := by
    have cn : ((c.I hex).card:ℝ)/i.scale^2=i.count :=
      (div_eq_iff (pow_ne_zero 2 ht.ne')).mpr h.card
    rw [NormalizedInput.n,NormalizedInput.e,← cn]
    field_simp
    linarith only [nc]
  have n_id : (n:ℝ) = i.n*i.scale^2 := (div_eq_iff (pow_ne_zero 2 ht.ne')).mp sn
  obtain ⟨low,s1,s2⟩ := neighbours
  let X := diskCardX (c.I hex) (DiskCell.node hex) (c.radius hex) (c.logPrefix hex)
  have xb (a : ℝ) (ap : 0 < a) : X (w*a) ≤ i.scale^2*i.X hex a := by
    have vp : 0 < i.V a := by
      unfold NormalizedInput.V
      nlinarith only [sq_pos_of_pos ap,bound.m₂.1,mul_nonneg ap.le bound.m₁.1]
    have C := cardinal_scale (t:=i.scale) (ω:=i.period) (R:=a+i.rad) npos ht ho vp
      (div_pos pi_pos (spacing_pos hex)) low
    unfold X diskCardX DiskCell.logPrefix
    change _ ≤ _
    rw [h.rad,h.diskV_eq,nc,h.period]
    rw [show (n:ℝ)+1-1=n by ring,show w*a+i.period*i.scale*i.rad=w*(a+i.rad) by dsimp [w]; ring]
    unfold NormalizedInput.X NormalizedInput.e
    rw [← sn]
    simpa only [w,mul_assoc] using C
  have rp : 0 < i.r := by unfold NormalizedInput.r NormalizedInput.e; positivity
  have hi := xb _ rp
  have ou := xb _ (mul_pos (by norm_num : (0:ℝ)<4) rp)
  have mx := max_le_max hi (sub_le_sub_right ou (i.scale^2*i.gain))
  rw [show i.scale^2*i.X hex (4*i.r)-i.scale^2*i.gain =
        i.scale^2*(i.X hex (4*i.r)-i.gain) by ring,
      ← mul_max_of_nonneg _ _ (sq_nonneg i.scale)] at mx
  have tail : 2*((c.I hex).card:ℝ)*c.x^2 = 2*i.count*i.scale^2*i.x*i.x := by
    rw [h.card,h.x]; ring
  unfold DiskCell.hermite
  dsimp only
  rw [h.inner,h.outer,h.gain_eq,tail,h.x]
  change max (X (w*i.r)) (X (w*(4*i.r))-_)+_+_+_ ≤ _
  unfold NormalizedInput.hermite NormalizedInput.e
  have e : i.scale^2*(1/i.scale)^2=1 := by field_simp
  have hs1 : certificateNeighborSum .reciprocal hex n ≤ i.n*i.scale^2/8+400 := by
    simpa only [← n_id] using s1
  have hs2 : certificateNeighborSum .reciprocalSquare hex n ≤ i.n*i.scale^2/64+400 := by
    simpa only [← n_id] using s2
  have cancel (a : ℝ) : i.scale^2*((1/i.scale)^2*a)=a := by rw [← mul_assoc,e,one_mul]
  rw [show log (2*i.count*i.scale^2*i.x*i.x)*(1/i.scale)^2/i.x =
    (1/i.scale)^2*(log (2*i.count*i.scale^2*i.x*i.x)/i.x) by ring]
  simp only [mul_add,cancel,mul_div_assoc']
  nlinarith only [mx,hs1,hs2,e]
end Realization
theorem uniform_budgets (hex : Bool) : Budgets hex := by
  suffices both : ∀ d, 1 ≤ d → d ≤ degreeCap hex →
      let c := cell hex d
      c.cost hex+c.growth hex+log 3/c.x < c.gain hex ∧
      c.cost hex+(max (c.hermite hex+log 64) (c.V*log 64)+c.common hex)+log 3/c.x <
        c.slope/(c.jetScale+1/1000000:ℝ) from
    ⟨fun d lo hi => (both d lo hi).1,fun d lo hi => (both d lo hi).2⟩
  intro d hd cap
  let c := cell hex d
  let i := physicalInput hex d
  have v : i.Valid hex := physical_valid hd cap
  have h : Realization hex c i := realize hd cap
  have pos := normalized_slacks v
  have tp := h.tp
  have ts := sq_pos_of_pos tp
  have ⟨co,gr,cm⟩ := h.arithmetic
  have he := h.hermite_le v (physical_neighbours hex _ (scale_bounds d _ hd cap).1)
  have e : i.scale^2*i.e^2 = 1 := by unfold NormalizedInput.e; field_simp
  have z {a : ℝ} : i.scale^2*(a*i.e^2)=a := by
    calc
      _ = a*(i.scale^2*i.e^2) := by ring
      _ = a := by rw [e,mul_one]
  have hh : c.hermite hex + log 64 ≤ i.scale^2*(i.hermite hex+log 64*i.e^2) := by
    rw [mul_add,z]; linarith only [he]
  have hz : c.V*log 64=i.scale^2*(i.Z*log 64*i.e^2) := by rw [z,h.Z]
  have hm := max_le_max hh hz.le
  rw [← mul_max_of_nonneg _ _ ts.le] at hm
  change c.cost hex+_+_ < _ ∧ c.cost hex+_+_ < _
  constructor
  · have p := mul_pos ts pos.1
    rw [h.gain_eq,gr]
    linarith only [p,co]
  · have den : 0 < 24+i.e/1000000 := by unfold NormalizedInput.e; positivity
    have p := (lt_div_iff₀ den).mpr (by linarith only [pos.2] :
      (i.cost hex+i.error hex)*(24+i.e/1000000) < (slopeFactor hex:ℝ))
    have p' := mul_lt_mul_of_pos_left p ts
    have eqn : (c.slope:ℝ)/(c.jetScale+1/1000000:ℝ) =
        i.scale^2*((slopeFactor hex:ℝ)/(24+i.e/1000000)) := by
      rw [h.slope,h.jet]
      unfold NormalizedInput.e
      have u : 0 < 24*i.scale+1/1000000 := by positivity
      have w : 0 < 24+(1/i.scale)/1000000 := by positivity
      field_simp
    rw [eqn,cm]
    unfold NormalizedInput.error at p'
    linarith only [co,hm,p']
end GammaMeasure.UniformLaw
end
open Real GammaMeasure GammaMeasure.UniformLaw
theorem lcm_bound : PrimeEstimate := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.lcmUpto, ← Chebyshev.psi_eq_log_lcmUpto]
    have h : (1:ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    refine (Chebyshev.psi_le h).trans ?_
    generalize (↑(n+1 : ℕ) : ℝ) = x at h ⊢
    have xp : 0 < x := by linarith
    have xs : 0 < √x := by positivity
    have e : 0 < exp 1 := exp_pos _
    have a := log_le_sub_one_of_pos (div_pos xs e)
    rw [log_div xs.ne' e.ne', log_exp, log_sqrt xp.le] at a
    have b : log x / 2 ≤ √x / exp 1 := by linarith
    have c : log x / 2 ≤ (2/5)*√x := by
      refine b.trans ((div_le_iff₀ e).mpr ?_)
      nlinarith only [mul_le_mul_of_nonneg_left exp_one_gt_d9.le xs.le, xs.le]
    have d : log 4 ≤ 7/5 := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      push_cast
      linarith [log_two_lt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left c xs.le, mul_le_mul_of_nonneg_right d xp.le,
      sq_sqrt xp.le]
open Complex in
theorem separation : (∀ (b : Bool) (L : PeriodPair),
    let w : ℝ := if b then Real.Gamma (1/3)^3/(2*π) else Real.Gamma (1/4)^2/(2*√(2*π))
    let v : ℂ := √(3:ℝ)
    L.ω₁ = w → L.ω₂ = (if b then (-1+I*v)/2 else I)*w →
    let u := if b then (2*L.ω₁+L.ω₂)/3 else L.ω₁/2
    let θ := if b then 2*π/(v*w)/(w:ℂ) else (π:ℂ)/(w:ℂ)^2
    let S := fun z : ℂ => z * ∏' l : L.lattice,
      (1-z/l)*Complex.exp (z/l+(z/l)^2/2)
    let Z := fun z : ℂ => ∑' l : L.lattice, (1/(z-l)+1/(l:ℂ)+z/(l:ℂ)^2)
    (L.g₂ = (if b then 0 else 4) ∧ L.g₃ = (if b then 1 else 0)) ∧
    (L.weierstrassP u = (if b then 0 else 1) ∧
      (if b then L.derivWeierstrassP u = I ∨ L.derivWeierstrassP u = -I
       else L.derivWeierstrassP u = 0)) ∧
    (∀ m n : ℤ, let z := u+(m*L.ω₁+n*L.ω₂);
                (Z z-θ*z)/I = -2*(if b then (n:ℂ)+1/3 else n)*((π:ℂ)/w) ∧ 1 < ‖S z‖) ∧
    ∀ z : ℂ, ‖S z‖ ≤ w * Real.exp (π/(2*(if b then √3/2 else 1)*w^2)*‖z‖^2)) → (∀ (L : PeriodPair) (α : ℂ) (A B : ℂ → ℂ),
    AnalyticOnNhd ℂ A (L.lattice : Set ℂ)ᶜ → AnalyticOnNhd ℂ B (L.lattice : Set ℂ)ᶜ →
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, A (z + ω) = A z) →
    (∀ ω ∈ L.lattice, ∀ z ∉ L.lattice, B (z + ω) = B z) →
    ∀ z₀ : ℂ, ∀ R : ℝ, 0 < R →
    (∀ z ∈ Metric.ball z₀ R, z ∉ L.lattice ∧ B z ≠ 0) →
    ¬ ∀ z ∈ Metric.ball z₀ R, HasDerivAt (fun w ↦ A w / B w) (-L.weierstrassP z - α) z) → (let y := Real.Gamma (1 / 4)
  let x : ℂ := ↑(Real.sqrt (2*Real.pi) / y)
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (a : Fin 2 → F) (d : ℕ) (H : ℝ),
    Module.finrank ℚ F ≤ d → d ≤ 1000000000000 → 1000000 ≤ H →
    Height.logHeight (Option.elim' (1 : F) a) / (Module.finrank ℚ F : ℝ) ≤ H →
    Real.exp (-(65000455000*d*H)) ≤ max ‖(a 0 : ℂ) - x^3*y‖ ‖(a 1 : ℂ) - 2*x^4‖) := by
  intro ell obs
  letI : AnalyticData := ⟨ell, obs⟩
  have h := UniformLaw.pair lcm_bound (uniform_budgets false)
  have cap : slopeCap false = 65000455000 := by decide +kernel
  rw [cap] at h
  exact h

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R2.H3 := separation
