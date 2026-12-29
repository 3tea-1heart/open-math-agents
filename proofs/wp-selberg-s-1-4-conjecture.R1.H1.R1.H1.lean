import OMAReductions.R_wp_selberg_s_1_4_conjecture_R1_H1_R1
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-
Elementary proof of Roelcke's theorem for SL(2, Z): no positive Laplace eigenvalue
lies in (0, 1/4). Works for every eigenvalue in (0, 1/4), establishing both
wp-selberg-s-1-4-conjecture.R1.H1.R1.H1 and R1.H2.R1.H1.
-/

namespace SelbergProof

open MeasureTheory Filter Topology
open scoped ContDiff MatrixGroups UpperHalfPlane NNReal ENNReal

/- Section 1: Coordinates, partial derivatives, and PDE on R x (0, infty) -/

private noncomputable def uFn (f : ℂ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (f (Complex.equivRealProdCLM.symm p)).re

private noncomputable def ux (f : ℂ → ℂ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => uFn f (t, y)) x

private noncomputable def uy (f : ℂ → ℂ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => uFn f (x, t)) y

private noncomputable def uxx (f : ℂ → ℂ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => ux f t y) x

private noncomputable def uyy (f : ℂ → ℂ) (x y : ℝ) : ℝ :=
  deriv (fun t : ℝ => uy f x t) y

private lemma equivRealProdCLM_symm_eq (x y : ℝ) :
    (Complex.equivRealProdCLM.symm (x, y) : ℂ) = ⟨x, y⟩ := rfl

private lemma uFn_contDiffAt {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (uFn f) p := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hf_at : ContDiffAt ℝ ∞ f (Complex.equivRealProdCLM.symm p) :=
    hf.contDiffAt (hopen.mem_nhds hp)
  exact Complex.reCLM.contDiff.contDiffAt.comp p
    (hf_at.comp p Complex.equivRealProdCLM.symm.contDiff.contDiffAt)

private lemma hasDerivAt_uFn_x {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => uFn f (t, y)) (fderiv ℝ (uFn f) (x, y) (1, 0)) x := by
  have hd : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) (x, y)) (x, y) :=
    (uFn_contDiffAt hf hy).differentiableAt (by simp) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact hd.comp_hasDerivAt x h1

private lemma hasDerivAt_uFn_y {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => uFn f (x, t)) (fderiv ℝ (uFn f) (x, y) (0, 1)) y := by
  have hd : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) (x, y)) (x, y) :=
    (uFn_contDiffAt hf hy).differentiableAt (by simp) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact hd.comp_hasDerivAt y h1

private lemma ux_eq_fderiv {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    ux f x y = fderiv ℝ (uFn f) (x, y) (1, 0) :=
  (hasDerivAt_uFn_x hf hy).deriv

private lemma uy_eq_fderiv {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    uy f x y = fderiv ℝ (uFn f) (x, y) (0, 1) :=
  (hasDerivAt_uFn_y hf hy).deriv

private lemma ux_contDiffAt {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ux f q.1 q.2) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have heq : (fun q : ℝ × ℝ => ux f q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (fderiv ℝ (uFn f) q)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact ux_eq_fderiv hf hq
  have hcd : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (fderiv ℝ (uFn f) q)) p := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (uFn f)) p :=
      (uFn_contDiffAt hf hp).fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p hfd
  exact hcd.congr_of_eventuallyEq heq

private lemma uy_contDiffAt {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => uy f q.1 q.2) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have heq : (fun q : ℝ × ℝ => uy f q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (fderiv ℝ (uFn f) q)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact uy_eq_fderiv hf hq
  have hcd : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (fderiv ℝ (uFn f) q)) p := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (uFn f)) p :=
      (uFn_contDiffAt hf hp).fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p hfd
  exact hcd.congr_of_eventuallyEq heq

private lemma uxx_contDiffAt {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => uxx f q.1 q.2) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have heq : (fun q : ℝ × ℝ => uxx f q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
        (fderiv ℝ (fun r : ℝ × ℝ => ux f r.1 r.2) q)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    have hd := (ux_contDiffAt hf hq).differentiableAt (by simp) |>.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hd.comp_hasDerivAt q.1 h1).deriv
  have hcd : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
        (fderiv ℝ (fun r : ℝ × ℝ => ux f r.1 r.2) q)) p := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun r : ℝ × ℝ => ux f r.1 r.2)) p :=
      (ux_contDiffAt hf hp).fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p hfd
  exact hcd.congr_of_eventuallyEq heq

private lemma uyy_contDiffAt {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => uyy f q.1 q.2) p := by
  have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have heq : (fun q : ℝ × ℝ => uyy f q.1 q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
        (fderiv ℝ (fun r : ℝ × ℝ => uy f r.1 r.2) q)) := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    have hd := (uy_contDiffAt hf hq).differentiableAt (by simp) |>.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hd.comp_hasDerivAt q.2 h1).deriv
  have hcd : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ => ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
        (fderiv ℝ (fun r : ℝ × ℝ => uy f r.1 r.2) q)) p := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (fun r : ℝ × ℝ => uy f r.1 r.2)) p :=
      (uy_contDiffAt hf hp).fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p hfd
  exact hcd.congr_of_eventuallyEq heq

private lemma hasDerivAt_ux_x {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => ux f t y) (uxx f x y) x := by
  have hd := (ux_contDiffAt hf (p := (x, y)) hy).differentiableAt (by simp) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := hd.comp_hasDerivAt x h1
  exact h.congr_deriv h.deriv.symm

private lemma hasDerivAt_uy_y {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => uy f x t) (uyy f x y) y := by
  have hd := (uy_contDiffAt hf (p := (x, y)) hy).differentiableAt (by simp) |>.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hd.comp_hasDerivAt y h1
  exact h.congr_deriv h.deriv.symm

private lemma hasDerivAt_uFn_x' {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => uFn f (t, y)) (ux f x y) x :=
  (hasDerivAt_uFn_x hf hy).congr_deriv (ux_eq_fderiv hf hy).symm

private lemma hasDerivAt_uFn_y' {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => uFn f (x, t)) (uy f x y) y :=
  (hasDerivAt_uFn_y hf hy).congr_deriv (uy_eq_fderiv hf hy).symm

private lemma iteratedFDeriv_two_real_dir {g : ℂ → ℝ} {z v : ℂ} (hg : ContDiffAt ℝ 2 g z) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => g (z + s • v)) t) 0 =
      iteratedFDeriv ℝ 2 g z ![v, v] := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v t := by
    intro t
    have hsm : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    exact (hsm.const_add z).congr_deriv (one_smul ℝ v)
  have h1 : (fun t : ℝ => deriv (fun s : ℝ => g (z + s • v)) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ g (z + t • v))) := by
    have hcont : ContinuousAt (fun t : ℝ => z + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hmem : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 g w := hg.eventually (by simp)
    have hpull : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g (z + t • v) := by
      have : z + (0 : ℝ) • v = z := by simp
      rw [← this] at hmem
      exact hcont.eventually hmem
    filter_upwards [hpull] with t ht
    have hfd : HasFDerivAt g (fderiv ℝ g (z + t • v)) (z + t • v) :=
      (ht.differentiableAt (by simp)).hasFDerivAt
    exact (hfd.comp_hasDerivAt t (hlin t)).deriv
  rw [h1.deriv_eq]
  have hfd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) (z + (0 : ℝ) • v) := by
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
    rw [zero_smul, add_zero]
    exact (hfd_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ g (z + t • v)) (fderiv ℝ (fderiv ℝ g) z v) 0 :=
    hfd2.comp_hasDerivAt (0 : ℝ) (hlin 0)
  have happ : HasDerivAt
      (fun t : ℝ => ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ g (z + t • v)))
      ((fderiv ℝ (fderiv ℝ g) z v) v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  rw [happ.deriv, iteratedFDeriv_two_apply]
  rfl

private lemma laplacian_re_eq_uxx_add_uyy {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {x y : ℝ} (hy : 0 < y) :
    (Laplacian.laplacian f ⟨x, y⟩).re = uxx f x y + uyy f x y := by
  set z : ℂ := ⟨x, y⟩
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hf_at : ContDiffAt ℝ 2 f z :=
    (hf.contDiffAt (hopen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg_at : ContDiffAt ℝ 2 (Complex.reCLM ∘ f) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hf_at
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane f) z
  change (Laplacian.laplacian f z).re = uxx f x y + uyy f x y
  rw [hlap, Complex.add_re]
  have hre1 : (iteratedFDeriv ℝ 2 f z ![1, 1]).re =
      iteratedFDeriv ℝ 2 (Complex.reCLM ∘ f) z ![1, 1] := by
    rw [Complex.reCLM.iteratedFDeriv_comp_left hf_at le_rfl]
    rfl
  have hre2 : (iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I]).re =
      iteratedFDeriv ℝ 2 (Complex.reCLM ∘ f) z ![Complex.I, Complex.I] := by
    rw [Complex.reCLM.iteratedFDeriv_comp_left hf_at le_rfl]
    rfl
  rw [hre1, hre2, ← iteratedFDeriv_two_real_dir hg_at, ← iteratedFDeriv_two_real_dir hg_at]
  have hx_eq : deriv (fun t : ℝ => deriv (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • (1 : ℂ))) t) 0 =
      uxx f x y := by
    have hinner : ∀ t : ℝ, deriv (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • (1 : ℂ))) t =
        ux f (t + x) y := by
      intro t
      have hfun : (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • (1 : ℂ))) =
          (fun s : ℝ => uFn f (s + x, y)) := by
        ext s
        simp only [Function.comp_apply, Complex.reCLM_apply, uFn, equivRealProdCLM_symm_eq]
        congr 2
        apply Complex.ext <;> simp [z, add_comm]
      rw [hfun]
      exact deriv_comp_add_const (fun r : ℝ => uFn f (r, y)) x t
    simp_rw [hinner]
    have h0 := deriv_comp_add_const (fun r : ℝ => ux f r y) x 0
    simpa [uxx] using h0
  have hy_eq : deriv (fun t : ℝ => deriv (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • Complex.I)) t) 0 =
      uyy f x y := by
    have hinner : ∀ t : ℝ, deriv (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • Complex.I)) t =
        uy f x (t + y) := by
      intro t
      have hfun : (fun s : ℝ => (Complex.reCLM ∘ f) (z + s • Complex.I)) =
          (fun s : ℝ => uFn f (x, s + y)) := by
        ext s
        simp only [Function.comp_apply, Complex.reCLM_apply, uFn, equivRealProdCLM_symm_eq]
        congr 2
        apply Complex.ext <;> simp [z, add_comm]
      rw [hfun]
      exact deriv_comp_add_const (fun r : ℝ => uFn f (x, r)) y t
    simp_rw [hinner]
    have h0 := deriv_comp_add_const (fun r : ℝ => uy f x r) y 0
    simpa [uyy] using h0
  rw [hx_eq, hy_eq]

private lemma pde_uFn {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    {x y : ℝ} (hy : 0 < y) :
    uxx f x y + uyy f x y = -(eigenvalue / y ^ 2) * uFn f (x, y) := by
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have h1 := congrArg Complex.re (hlap z)
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at h1
  have hzim : z.im = y := rfl
  have hzcoe : (z : ℂ) = ⟨x, y⟩ := rfl
  rw [hzim, hzcoe, laplacian_re_eq_uxx_add_uyy hf hy] at h1
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  have h2 : -(y ^ 2) * (uxx f x y + uyy f x y) = eigenvalue * uFn f (x, y) := h1
  field_simp [hy2]
  linarith

private lemma uFn_periodic {f : ℂ → ℂ}
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {x y : ℝ} (hy : 0 < y) :
    uFn f (x + 1, y) = uFn f (x, y) := by
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have h := congrArg Complex.re (hinv ModularGroup.T z)
  have hT : ((ModularGroup.T • z : ℍ) : ℂ) = ⟨x + 1, y⟩ := by
    apply Complex.ext
    · simpa [z] using ModularGroup.re_T_smul z
    · simpa [z] using ModularGroup.im_T_smul z
  rw [hT] at h
  exact h

private lemma ux_periodic {f : ℂ → ℂ}
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {x y : ℝ} (hy : 0 < y) :
    ux f (x + 1) y = ux f x y := by
  have hfun : (fun t : ℝ => uFn f (t + 1, y)) = (fun t : ℝ => uFn f (t, y)) := by
    ext t; exact uFn_periodic hinv hy
  have h1 := deriv_comp_add_const (fun t : ℝ => uFn f (t, y)) (1 : ℝ) x
  rw [hfun] at h1
  exact h1.symm

private lemma uy_periodic {f : ℂ → ℂ}
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {x y : ℝ} (hy : 0 < y) :
    uy f (x + 1) y = uy f x y := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have heq : (fun t : ℝ => uFn f (x + 1, t)) =ᶠ[𝓝 y] (fun t : ℝ => uFn f (x, t)) := by
    filter_upwards [hopen.mem_nhds hy] with t ht
    exact uFn_periodic hinv ht
  exact heq.deriv_eq

private lemma uFn_S_inv {f : ℂ → ℂ}
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {x y : ℝ} (hy : 0 < y) :
    uFn f (-x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)) = uFn f (x, y) := by
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have h := congrArg Complex.re (hinv ModularGroup.S z)
  have hS : ((ModularGroup.S • z : ℍ) : ℂ) = ⟨-x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)⟩ := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(⟨x, y⟩ : ℂ))⁻¹ = _
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_apply]; ring
    · simp [Complex.inv_im, Complex.normSq_apply]; ring
  rw [hS] at h
  exact h

private lemma uFn_TmS_inv {f : ℂ → ℂ}
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (m : ℤ) {x y : ℝ} (hy : 0 < y) :
    uFn f ((m : ℝ) - x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)) = uFn f (x, y) := by
  let z : ℍ := ⟨⟨x, y⟩, hy⟩
  have h := congrArg Complex.re (hinv (ModularGroup.T ^ m * ModularGroup.S) z)
  have hSm : ((ModularGroup.S • z : ℍ) : ℂ) = ⟨-x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)⟩ := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(⟨x, y⟩ : ℂ))⁻¹ = _
    apply Complex.ext
    · simp [Complex.inv_re, Complex.normSq_apply]; ring
    · simp [Complex.inv_im, Complex.normSq_apply]; ring
  have hTS : (((ModularGroup.T ^ m * ModularGroup.S) • z : ℍ) : ℂ) =
      ⟨(m : ℝ) - x / (x ^ 2 + y ^ 2), y / (x ^ 2 + y ^ 2)⟩ := by
    rw [mul_smul, ModularGroup.coe_T_zpow_smul_eq, hSm]
    apply Complex.ext
    · simp; ring
    · simp
  rw [hTS] at h
  exact h

/- Section 2: Bridge between H-volume integrals and R x R integrals -/

private def toProd (z : ℍ) : ℝ × ℝ := (z.re, z.im)

private lemma toProd_eq : toProd = Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe := rfl

private lemma measurableEmbedding_toProd : MeasurableEmbedding toProd :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

private lemma map_comap_toProd :
    Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2} := by
  have h1 : Measure.map UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe) =
      volume.restrict (Set.range UpperHalfPlane.coe) :=
    UpperHalfPlane.measurableEmbedding_coe.map_comap volume
  rw [toProd_eq, ← Measure.map_map Complex.measurableEquivRealProd.measurable
    UpperHalfPlane.measurable_coe, h1]
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | 0 < p.2} =
      Set.range UpperHalfPlane.coe := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Complex.measurableEquivRealProd_apply,
      Set.mem_range]
    constructor
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨w, rfl⟩; exact w.im_pos
  rw [← hpre]
  exact (hmp.restrict_preimage (measurableSet_lt measurable_const measurable_snd)).map_eq

private lemma integrableOn_uhp_iff {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_pos : S ⊆ {p : ℝ × ℝ | 0 < p.2}) {g : ℝ × ℝ → ℝ} :
    IntegrableOn (fun z : ℍ => g (toProd z)) (toProd ⁻¹' S) volume ↔
      IntegrableOn (fun p : ℝ × ℝ => g p / p.2 ^ 2) S volume := by
  have hdens_nn : Measurable (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0)) := by
    have : (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) =
        (fun z : ℍ => (1 / Real.toNNReal z.im) ^ 2) := by
      ext z; simp [Real.toNNReal_of_nonneg z.im_pos.le]
    rw [this]
    exact (measurable_const.div (UpperHalfPlane.continuous_im.measurable.real_toNNReal)).pow_const 2
  rw [IntegrableOn, UpperHalfPlane.volume_def,
    restrict_withDensity (measurableEmbedding_toProd.measurable hS)]
  rw [integrable_withDensity_iff_integrable_smul₀ hdens_nn.aemeasurable]
  have hsmul : (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • g (toProd z)) =
      (fun z : ℍ => (fun p : ℝ × ℝ => g p / p.2 ^ 2) (toProd z)) := by
    ext z
    simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_mk, smul_eq_mul, toProd]
    ring
  rw [hsmul]
  have hmap := measurableEmbedding_toProd.integrableOn_map_iff (μ := volume.comap UpperHalfPlane.coe)
    (f := fun p : ℝ × ℝ => g p / p.2 ^ 2) (s := S)
  rw [map_comap_toProd] at hmap
  rw [IntegrableOn, Measure.restrict_restrict hS, Set.inter_eq_left.mpr hS_pos] at hmap
  exact hmap.symm

private lemma setIntegral_uhp_eq {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hS_pos : S ⊆ {p : ℝ × ℝ | 0 < p.2}) (g : ℝ × ℝ → ℝ) :
    ∫ z in toProd ⁻¹' S, g (toProd z) ∂volume =
      ∫ p in S, g p / p.2 ^ 2 ∂volume := by
  have hdens_meas : Measurable (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0)) := by
    have : (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) =
        (fun z : ℍ => (1 / Real.toNNReal z.im) ^ 2) := by
      ext z; simp [Real.toNNReal_of_nonneg z.im_pos.le]
    rw [this]
    exact (measurable_const.div (UpperHalfPlane.continuous_im.measurable.real_toNNReal)).pow_const 2
  rw [UpperHalfPlane.volume_def]
  have hwd := setIntegral_withDensity_eq_setIntegral_smul hdens_meas
    (μ := volume.comap UpperHalfPlane.coe) (s := toProd ⁻¹' S)
    (fun z : ℍ => g (toProd z)) (measurableEmbedding_toProd.measurable hS)
  change ∫ z in toProd ⁻¹' S, g (toProd z) ∂((volume.comap UpperHalfPlane.coe).withDensity
    fun z => (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞)) = _
  rw [hwd]
  have hsmul : (fun z : ℍ => ((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2) • g (toProd z)) =
      (fun z : ℍ => (fun p : ℝ × ℝ => g p / p.2 ^ 2) (toProd z)) := by
    ext z
    simp only [NNReal.smul_def, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk,
      smul_eq_mul, toProd]
    ring
  rw [hsmul]
  have hmap := measurableEmbedding_toProd.setIntegral_map (μ := volume.comap UpperHalfPlane.coe)
    (g := fun p : ℝ × ℝ => g p / p.2 ^ 2) (s := S)
  rw [map_comap_toProd, Measure.restrict_restrict hS, Set.inter_eq_left.mpr hS_pos] at hmap
  exact hmap.symm

private def FD : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| ≤ 1 / 2}

private lemma measurableSet_FD : MeasurableSet FD := by
  refine (measurableSet_lt measurable_const measurable_snd).inter ?_
  refine (measurableSet_le measurable_const
    ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inter ?_
  exact measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const

private lemma FD_subset_pos : FD ⊆ {p : ℝ × ℝ | 0 < p.2} := fun _ hp => hp.1

private lemma preimage_FD_eq_fd : toProd ⁻¹' FD = ModularGroup.fd := by
  ext z
  have hmem : z ∈ ModularGroup.fd ↔ (z : ℂ) ∈ UpperHalfPlane.coe '' ModularGroup.fd :=
    ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, heq⟩ => UpperHalfPlane.ext heq ▸ hw⟩
  rw [hmem, ModularGroup.coe_fd]
  simp only [Set.mem_preimage, FD, toProd, Set.mem_ofPred_eq]
  have hnorm : (1 : ℝ) ≤ ‖(z : ℂ)‖ ↔ 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.norm_def, Real.one_le_sqrt, Complex.normSq_apply]
    simp [sq]
  rw [hnorm]
  exact ⟨fun ⟨_, h2, h3⟩ => ⟨z.im_pos, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private lemma FD_im_ge {p : ℝ × ℝ} (hp : p ∈ FD) : Real.sqrt 3 / 2 ≤ p.2 := by
  have hx : p.1 ^ 2 ≤ 1 / 4 := by
    have := abs_le.mp hp.2.2
    nlinarith
  have hy2 : 3 / 4 ≤ p.2 ^ 2 := by linarith [hp.2.1]
  have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ p.2 ^ 2 := by
    have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  nlinarith [hp.1, Real.sqrt_nonneg 3]

private lemma integrableOn_inv_y_sq_FD :
    IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) / p.2 ^ 2) FD volume := by
  have hsub : FD ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2) := by
    intro p hp
    have hab := abs_le.mp hp.2.2
    exact ⟨⟨by linarith [hab.1], by linarith [hab.2]⟩, FD_im_ge hp⟩
  refine IntegrableOn.mono_set ?_ hsub
  have hy_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hy_int : IntegrableOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.Ici (Real.sqrt 3 / 2)) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := Real.sqrt 3 / 2) (by norm_num) hy_pos
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at h
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ici
    have hy0 : 0 < y := lt_of_lt_of_le hy_pos hy
    dsimp only
    rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hx_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    integrableOn_const (by simp)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa [one_mul] using hx_int.mul_prod hy_int

private lemma integrableOn_uFn_sq_FD {f : ℂ → ℂ}
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd) :
    IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume := by
  rw [← integrableOn_uhp_iff measurableSet_FD FD_subset_pos, preimage_FD_eq_fd]
  refine hint.congr_fun (fun z _ => ?_)
    (by rw [← preimage_FD_eq_fd]; exact measurableEmbedding_toProd.measurable measurableSet_FD)
  have him : (f (z : ℂ)).im = 0 := hf_real (z : ℂ) z.im_pos
  have hnorm : ‖f (z : ℂ)‖ ^ 2 = (f (z : ℂ)).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
  exact hnorm

private lemma integrableOn_uFn_FD {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd) :
    IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume := by
  have hsq := integrableOn_uFn_sq_FD hf_real hint
  have h1 := integrableOn_inv_y_sq_FD
  have hdom := h1.add hsq
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) (volume.restrict FD) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD := by
      intro p hp
      have hc : ContinuousWithinAt (uFn f) FD p := (uFn_contDiffAt hf hp.1).continuousAt.continuousWithinAt
      exact hc.div (continuousAt_snd.continuousWithinAt.pow 2) (pow_ne_zero 2 hp.1.ne')
    exact hcont.aestronglyMeasurable measurableSet_FD
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_FD] with p hp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp.1 2)]
  have hab : |uFn f p| ≤ 1 + (uFn f p) ^ 2 := by
    rcases le_or_gt |uFn f p| 1 with hle | hgt
    · linarith [sq_nonneg (uFn f p)]
    · have : |uFn f p| ≤ |uFn f p| ^ 2 := by nlinarith
      rw [sq_abs] at this; linarith
  have hy2 : (0 : ℝ) < p.2 ^ 2 := pow_pos hp.1 2
  have hle := div_le_div_of_nonneg_right hab hy2.le
  simpa [add_div] using hle

/- Section 3: Step 1 -- Zeroth Fourier mode a0(y) = c2 * y^(1 - s) -/

private lemma hasDerivAt_intervalIntegral_param {G G' : ℝ → ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hG_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (fun q : ℝ × ℝ => G q.1 q.2) p)
    (hG'_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (fun q : ℝ × ℝ => G' q.1 q.2) p)
    (hderiv : ∀ x t : ℝ, 0 < t → HasDerivAt (fun r : ℝ => G x r) (G' x t) t) :
    HasDerivAt (fun t : ℝ => ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G x t)
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G' x y) y := by
  have hs : Set.Icc (y / 2) (3 * y / 2) ∈ 𝓝 y := Icc_mem_nhds (by linarith) (by linarith)
  have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (y / 2) (3 * y / 2)) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont_G' : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (y / 2) (3 * y / 2)) := by
    intro p hp
    exact (hG'_cont p (by linarith [hp.2.1])).continuousWithinAt
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont_G'
  have hF_meas : ∀ᶠ t in 𝓝 y, AEStronglyMeasurable (fun x : ℝ => G x t)
      (volume.restrict (Set.uIoc (-1 / 2 : ℝ) (1 / 2))) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have hc : ContinuousOn (fun x : ℝ => G x t) (Set.uIcc (-1 / 2) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, t)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => G q.1 q.2) (f := fun r : ℝ => (r, t))
        (hG_cont (x, t) ht) h1).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
  have hF_int : IntervalIntegrable (fun x : ℝ => G x y) volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => G x y) (Set.uIcc (-1 / 2) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => G q.1 q.2) (f := fun r : ℝ => (r, y))
        (hG_cont (x, y) hy) h1).continuousWithinAt
    exact hc.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ => G' x y)
      (volume.restrict (Set.uIoc (-1 / 2 : ℝ) (1 / 2))) := by
    have hc : ContinuousOn (fun x : ℝ => G' x y) (Set.uIcc (-1 / 2) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := fun q : ℝ × ℝ => G' q.1 q.2) (f := fun r : ℝ => (r, y))
        (hG'_cont (x, y) hy) h1).continuousWithinAt
    exact (hc.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
      ∀ t ∈ Set.Icc (y / 2) (3 * y / 2), ‖G' x t‖ ≤ M := by
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    have hx' : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [Set.uIoc_of_le (by norm_num)] at hx
      exact ⟨hx.1.le, hx.2⟩
    exact hM (x, t) ⟨hx', ht⟩
  have hder : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
      ∀ t ∈ Set.Icc (y / 2) (3 * y / 2), HasDerivAt (fun r : ℝ => G x r) (G' x t) t := by
    refine Filter.Eventually.of_forall fun x _ t ht => hderiv x t (by linarith [ht.1])
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -1 / 2) (b := 1 / 2)
    (F := fun t x => G x t) (F' := fun t x => G' x t)
    (bound := fun _ => M) (x₀ := y) (s := Set.Icc (y / 2) (3 * y / 2))
    hs hF_meas hF_int hF'_meas hbound intervalIntegrable_const hder).2

private noncomputable def a0 (f : ℂ → ℂ) (y : ℝ) : ℝ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uFn f (x, y)

private noncomputable def a0' (f : ℂ → ℂ) (y : ℝ) : ℝ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uy f x y

private lemma hasDerivAt_a0 {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (a0 f) (a0' f y) y :=
  hasDerivAt_intervalIntegral_param hy
    (fun _ hp => (uFn_contDiffAt hf hp).continuousAt)
    (fun _ hp => (uy_contDiffAt hf hp).continuousAt)
    (fun _ _ ht => hasDerivAt_uFn_y' hf ht)

private lemma hasDerivAt_a0' {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (a0' f) (-(eigenvalue / y ^ 2) * a0 f y) y := by
  have h1 : HasDerivAt (a0' f) (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uyy f x y) y :=
    hasDerivAt_intervalIntegral_param hy
      (fun _ hp => (uy_contDiffAt hf hp).continuousAt)
      (fun _ hp => (uyy_contDiffAt hf hp).continuousAt)
      (fun _ _ ht => hasDerivAt_uy_y hf ht)
  have h_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uyy f x y) =
      -(eigenvalue / y ^ 2) * a0 f y := by
    have huxx_int : IntervalIntegrable (fun x : ℝ => uxx f x y) volume (-1 / 2) (1 / 2) := by
      have hc : ContinuousOn (fun x : ℝ => uxx f x y) (Set.uIcc (-1 / 2) (1 / 2)) := by
        intro x _
        have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact ((uxx_contDiffAt hf hy).continuousAt.comp h1).continuousWithinAt
      exact hc.intervalIntegrable
    have huxx_zero : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uxx f x y) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ux f x y)
        (fun x _ => hasDerivAt_ux_x hf hy) huxx_int]
      have hper : ux f (1 / 2) y = ux f (-1 / 2) y := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using ux_periodic hinv (x := -1 / 2) hy
      linarith
    have hu_int : IntervalIntegrable (fun x : ℝ => uFn f (x, y)) volume (-1 / 2) (1 / 2) := by
      have hc : ContinuousOn (fun x : ℝ => uFn f (x, y)) (Set.uIcc (-1 / 2) (1 / 2)) := by
        intro x _
        have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact ((uFn_contDiffAt hf hy).continuousAt.comp h1).continuousWithinAt
      exact hc.intervalIntegrable
    have hpde : (fun x : ℝ => uyy f x y) =
        (fun x : ℝ => -(eigenvalue / y ^ 2) * uFn f (x, y) - uxx f x y) := by
      ext x
      have := pde_uFn hf hlap (x := x) hy
      linarith
    rw [hpde, intervalIntegral.integral_sub (hu_int.const_mul _) huxx_int, huxx_zero, sub_zero,
      intervalIntegral.integral_const_mul]
    rfl
  exact h1.congr_deriv h_eq

private lemma const_on_Ioi_of_hasDerivAt_zero {q : ℝ → ℝ}
    (hq : ∀ y : ℝ, 0 < y → HasDerivAt q 0 y) {y : ℝ} (hy : 0 < y) :
    q y = q 1 := by
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := y)
    (f := q) (f' := fun _ => (0 : ℝ))
    (fun t ht => by
      have ht_pos : 0 < t := by
        rcases le_total (1 : ℝ) y with hle | hle
        · rw [Set.uIcc_of_le hle] at ht; linarith [ht.1]
        · rw [Set.uIcc_of_ge hle] at ht; linarith [ht.1]
      exact hq t ht_pos)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hsub
  linarith

private lemma a0_euler_form {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_lt : eigenvalue < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    let s := 1 / 2 + Real.sqrt (1 / 4 - eigenvalue)
    ∃ c₁ c₂ : ℝ, ∀ y : ℝ, 0 < y → a0 f y = c₁ * y ^ s + c₂ * y ^ (1 - s) := by
  intro s
  have hdisc : 0 < 1 / 4 - eigenvalue := by linarith
  have hs_mul : s * (1 - s) = eigenvalue := by
    have hsq : Real.sqrt (1 / 4 - eigenvalue) ^ 2 = 1 / 4 - eigenvalue := Real.sq_sqrt hdisc.le
    dsimp only [s]
    nlinarith
  have h2s : 0 < 2 * s - 1 := by
    have : 0 < Real.sqrt (1 / 4 - eigenvalue) := Real.sqrt_pos.mpr hdisc
    dsimp only [s]
    linarith
  let p : ℝ → ℝ := fun y => y * a0' f y - s * a0 f y
  let q : ℝ → ℝ := fun y => y ^ (s - 1) * p y
  have hq_deriv : ∀ y : ℝ, 0 < y → HasDerivAt q 0 y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => t ^ (s - 1)) ((s - 1) * y ^ (s - 1 - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have ha : HasDerivAt (a0 f) (a0' f y) y := hasDerivAt_a0 hf hy
    have ha' : HasDerivAt (a0' f) (-(eigenvalue / y ^ 2) * a0 f y) y :=
      hasDerivAt_a0' hf hinv hlap hy
    have h2 : HasDerivAt p (a0' f y + y * (-(eigenvalue / y ^ 2) * a0 f y) - s * a0' f y) y := by
      have hmul : HasDerivAt (fun t : ℝ => t * a0' f t)
          (1 * a0' f y + y * (-(eigenvalue / y ^ 2) * a0 f y)) y :=
        (hasDerivAt_id y).mul ha'
      exact (hmul.sub (ha.const_mul s)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hrpow : y ^ (s - 1) = y ^ (s - 1 - 1) * y := by
      rw [← Real.rpow_add_one hy.ne']
      ring_nf
    rw [hrpow]
    have hy0 : y ≠ 0 := hy.ne'
    dsimp only [p]
    field_simp [hy0]
    rw [← hs_mul]
    ring
  have hq_const : ∀ y : ℝ, 0 < y → q y = q 1 :=
    fun _ hy => const_on_Ioi_of_hasDerivAt_zero hq_deriv hy
  set A := q 1
  set c₂ := -A / (2 * s - 1)
  let r : ℝ → ℝ := fun y => y ^ (-s) * (a0 f y - c₂ * y ^ (1 - s))
  have hr_deriv : ∀ y : ℝ, 0 < y → HasDerivAt r 0 y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-s)) ((-s) * y ^ (-s - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy.ne')
    have h2 : HasDerivAt (fun t : ℝ => a0 f t - c₂ * t ^ (1 - s))
        (a0' f y - c₂ * ((1 - s) * y ^ (1 - s - 1))) y := by
      have ha := hasDerivAt_a0 hf hy
      have hrp : HasDerivAt (fun t : ℝ => t ^ (1 - s)) ((1 - s) * y ^ (1 - s - 1)) y :=
        Real.hasDerivAt_rpow_const (Or.inl hy.ne')
      exact ha.sub (hrp.const_mul c₂)
    refine (h1.mul h2).congr_deriv ?_
    have hp_eq : y * a0' f y - s * a0 f y = A * y ^ (1 - s) := by
      have hqy := hq_const y hy
      dsimp only [q, p] at hqy
      have hmul := congrArg (fun t => t * y ^ (1 - s)) hqy
      have hpow : y ^ (s - 1) * y ^ (1 - s) = 1 := by
        rw [← Real.rpow_add hy, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
      have : (y * a0' f y - s * a0 f y) * (y ^ (s - 1) * y ^ (1 - s)) = A * y ^ (1 - s) := by
        linarith
      rw [hpow, mul_one] at this
      exact this
    have h_pow1 : y ^ (-s) = y ^ (-s - 1) * y := by
      rw [← Real.rpow_add_one hy.ne']; ring_nf
    have h_pow2 : y ^ (1 - s) = y ^ (1 - s - 1) * y := by
      rw [← Real.rpow_add_one hy.ne']; ring_nf
    have hA : A = -c₂ * (2 * s - 1) := by
      dsimp only [c₂]
      field_simp [h2s.ne']
    rw [h_pow1]
    have hcalc : (-s) * y ^ (-s - 1) * (a0 f y - c₂ * y ^ (1 - s)) +
        y ^ (-s - 1) * y * (a0' f y - c₂ * ((1 - s) * y ^ (1 - s - 1))) =
        y ^ (-s - 1) * ((y * a0' f y - s * a0 f y) +
          c₂ * (s * y ^ (1 - s) - (1 - s) * (y ^ (1 - s - 1) * y))) := by ring
    rw [hcalc, hp_eq, ← h_pow2, hA]
    ring
  have hr_const : ∀ y : ℝ, 0 < y → r y = r 1 :=
    fun _ hy => const_on_Ioi_of_hasDerivAt_zero hr_deriv hy
  refine ⟨r 1, c₂, fun y hy => ?_⟩
  have hry := hr_const y hy
  dsimp only [r] at hry
  have hmul := congrArg (fun t => t * y ^ s) hry
  have hpow : y ^ (-s) * y ^ s = 1 := by
    rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
  have : (a0 f y - c₂ * y ^ (1 - s)) * (y ^ (-s) * y ^ s) = r 1 * y ^ s := by linarith
  rw [hpow, mul_one] at this
  linarith

private lemma intervalIntegral_sq_ge_sq_integral {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc (-1 / 2 : ℝ) (1 / 2))) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x) ^ 2 ≤
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x) ^ 2 := by
  set m := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x
  have hnonneg : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have h1 : (fun x : ℝ => (g x - m) ^ 2) =
      (fun x : ℝ => (g x) ^ 2 - (2 * m) * g x + m ^ 2) := by ext x; ring
  have hg_int : IntervalIntegrable g volume (-1 / 2) (1 / 2) := hg.intervalIntegrable
  have hg2_int : IntervalIntegrable (fun x => (g x) ^ 2) volume (-1 / 2) (1 / 2) :=
    (hg.pow 2).intervalIntegrable
  rw [h1, intervalIntegral.integral_add (hg2_int.sub (hg_int.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg2_int (hg_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [smul_eq_mul] at hnonneg
  have hlen : (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 := by norm_num
  have hm : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x = m := rfl
  rw [hlen, one_mul, hm] at hnonneg
  nlinarith

private lemma a0_eq_c2_rpow {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_lt : eigenvalue < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    let s := 1 / 2 + Real.sqrt (1 / 4 - eigenvalue)
    ∃ c₂ : ℝ, ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - s) := by
  intro s
  obtain ⟨c₁, c₂, ha0⟩ := a0_euler_form hlam_lt hf hinv hlap
  have hdisc : 0 < 1 / 4 - eigenvalue := by linarith
  have h2s : 0 < 2 * s - 1 := by
    have : 0 < Real.sqrt (1 / 4 - eigenvalue) := Real.sqrt_pos.mpr hdisc
    dsimp only [s]; linarith
  have hsq_FD := integrableOn_uFn_sq_FD hf_real hint
  have hrect_sub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (1 : ℝ) ⊆ FD := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨by linarith [Set.mem_Ici.mp hy], ?_, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hy1 : 1 ≤ y := hy
    nlinarith [sq_nonneg x]
  have hsq_rect : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (1 : ℝ)) volume :=
    hsq_FD.mono_set hrect_sub
  set B := ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (1 : ℝ), (uFn f p) ^ 2 / p.2 ^ 2
  have hc1 : c₁ = 0 := by
    by_contra hc1_ne
    have hc1_pos : 0 < |c₁| := abs_pos.mpr hc1_ne
    set Y0 : ℝ := max 1 ((2 * |c₂| / |c₁| + 1) ^ (1 / (2 * s - 1)))
    have hY0_ge1 : 1 ≤ Y0 := le_max_left _ _
    have hY0_pos : 0 < Y0 := by linarith
    have hlow : ∀ y : ℝ, Y0 ≤ y → (c₁ ^ 2 / 4) * y ^ (2 * s - 2) ≤ (a0 f y) ^ 2 / y ^ 2 := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le hY0_pos hy
      have hy_pow : 2 * |c₂| / |c₁| + 1 ≤ y ^ (2 * s - 1) := by
        have hbase : 0 ≤ 2 * |c₂| / |c₁| + 1 := by positivity
        have hle1 : (2 * |c₂| / |c₁| + 1) ^ (1 / (2 * s - 1)) ≤ y :=
          le_trans (le_max_right _ _) hy
        have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hle1 h2s.le
        rw [← Real.rpow_mul hbase, one_div_mul_cancel h2s.ne', Real.rpow_one] at hmono
        exact hmono
      have hterm : |c₂| * y ^ (1 - s) ≤ (|c₁| / 2) * y ^ s := by
        have h1 : 2 * |c₂| ≤ |c₁| * y ^ (2 * s - 1) := by
          have hdiv : 2 * |c₂| / |c₁| ≤ y ^ (2 * s - 1) := by linarith
          have hmul := (div_le_iff₀ hc1_pos).mp hdiv
          linarith
        have hpow : y ^ (2 * s - 1) * y ^ (1 - s) = y ^ s := by
          rw [← Real.rpow_add hy_pos]; congr 1; ring
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy_pos.le (1 - s))
        have h3 : |c₁| * y ^ (2 * s - 1) * y ^ (1 - s) = |c₁| * y ^ s := by
          rw [mul_assoc, hpow]
        linarith
      have habs : (|c₁| / 2) * y ^ s ≤ |a0 f y| := by
        rw [ha0 y hy_pos]
        have htri := abs_sub_abs_le_abs_add (c₁ * y ^ s) (c₂ * y ^ (1 - s))
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos s),
          abs_of_pos (Real.rpow_pos_of_pos hy_pos (1 - s))] at htri
        linarith
      have hsq_a0 : (c₁ ^ 2 / 4) * y ^ (2 * s) ≤ (a0 f y) ^ 2 := by
        have h2 : ((|c₁| / 2) * y ^ s) ^ 2 ≤ (a0 f y) ^ 2 := by
          have hnonneg : 0 ≤ (|c₁| / 2) * y ^ s := by positivity
          have := mul_self_le_mul_self hnonneg habs
          simpa [sq, sq_abs] using this
        rw [mul_pow, div_pow, sq_abs, ← Real.rpow_natCast (y ^ s) 2,
          ← Real.rpow_mul hy_pos.le] at h2
        have : s * ((2 : ℕ) : ℝ) = 2 * s := by push_cast; ring
        rw [this] at h2
        linarith
      have hdiv := div_le_div_of_nonneg_right hsq_a0 (pow_pos hy_pos 2).le
      have hrp : y ^ (2 * s) / y ^ 2 = y ^ (2 * s - 2) := by
        rw [show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]
      rw [mul_div_assoc, hrp] at hdiv
      exact hdiv
    set K : ℝ := (4 * (|B| + 1) * (2 * s - 1)) / c₁ ^ 2 + Y0 ^ (2 * s - 1)
    have hK_pos : 0 < K := by positivity
    set M : ℝ := max (Y0 + 1) (K ^ (1 / (2 * s - 1)))
    have hM_gt : Y0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hM_pow : K ≤ M ^ (2 * s - 1) := by
      have hle : K ^ (1 / (2 * s - 1)) ≤ M := le_max_right _ _
      have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hK_pos.le _) hle h2s.le
      rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel h2s.ne', Real.rpow_one] at hmono
      exact hmono
    have hlow_int : (c₁ ^ 2 / 4) * ((M ^ (2 * s - 1) - Y0 ^ (2 * s - 1)) / (2 * s - 1)) ≤
        ∫ y in Y0..M, (a0 f y) ^ 2 / y ^ 2 := by
      have hpow_int : ∫ y in Y0..M, (c₁ ^ 2 / 4) * y ^ (2 * s - 2) =
          (c₁ ^ 2 / 4) * ((M ^ (2 * s - 1) - Y0 ^ (2 * s - 1)) / (2 * s - 1)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hne : (2 * s - 2 : ℝ) ≠ -1 := by linarith
        have h0 : (0 : ℝ) ∉ Set.uIcc Y0 M := by
          rw [Set.uIcc_of_le hM_gt.le]
          intro h; linarith [h.1]
        rw [integral_rpow (Or.inr ⟨hne, h0⟩)]
        ring_nf
      rw [← hpow_int]
      have hcont_l : ContinuousOn (fun y : ℝ => (c₁ ^ 2 / 4) * y ^ (2 * s - 2)) (Set.uIcc Y0 M) := by
        intro y hy
        rw [Set.uIcc_of_le hM_gt.le] at hy
        have hy_ne : y ≠ 0 := by linarith [hy.1]
        exact (continuousAt_const.mul (ContinuousAt.rpow_const continuousAt_id (Or.inl hy_ne))).continuousWithinAt
      have hcont_r : ContinuousOn (fun y : ℝ => (a0 f y) ^ 2 / y ^ 2) (Set.uIcc Y0 M) := by
        intro y hy
        rw [Set.uIcc_of_le hM_gt.le] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have ha_cont : ContinuousAt (a0 f) y := (hasDerivAt_a0 hf hy_pos).continuousAt
        exact ((ha_cont.pow 2).div (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).continuousWithinAt
      exact intervalIntegral.integral_mono_on hM_gt.le hcont_l.intervalIntegrable
        hcont_r.intervalIntegrable fun y hy => hlow y hy.1
    have hup_int : ∫ y in Y0..M, (a0 f y) ^ 2 / y ^ 2 ≤ B := by
      have hsub_M : Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc Y0 M ⊆
          Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ici (1 : ℝ) := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hy1 : Y0 < y := hy.1
        exact ⟨hx, by change 1 ≤ y; linarith⟩
      have hsub_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2)
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc Y0 M) volume :=
        hsq_rect.mono_set hsub_M
      have hle_B : ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc Y0 M, (uFn f p) ^ 2 / p.2 ^ 2 ≤ B :=
        setIntegral_mono_set hsq_rect
          (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
          hsub_M.eventuallyLE
      have hsub_prod : Integrable (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2)
          ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioc Y0 M))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsub_int
      have hfub : ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc Y0 M, (uFn f p) ^ 2 / p.2 ^ 2 =
          ∫ y in Set.Ioc Y0 M, ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact MeasureTheory.integral_prod_symm _ hsub_prod
      have hstep : ∫ y in Y0..M, (a0 f y) ^ 2 / y ^ 2 ≤
          ∫ y in Set.Ioc Y0 M, ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 := by
        rw [intervalIntegral.integral_of_le hM_gt.le]
        have hcont_l : ContinuousOn (fun y : ℝ => (a0 f y) ^ 2 / y ^ 2) (Set.Icc Y0 M) := by
          intro y hy
          have hy_pos : 0 < y := by linarith [hy.1]
          exact (((hasDerivAt_a0 hf hy_pos).continuousAt.pow 2).div
            (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).continuousWithinAt
        have hint_l : IntegrableOn (fun y : ℝ => (a0 f y) ^ 2 / y ^ 2) (Set.Ioc Y0 M) volume :=
          (hcont_l.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        have hint_r : IntegrableOn (fun y : ℝ => ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2),
            (uFn f (x, y)) ^ 2 / y ^ 2) (Set.Ioc Y0 M) volume :=
          hsub_prod.integral_prod_right
        refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun y hy => ?_
        have hy_pos : 0 < y := by linarith [hy.1]
        have hc : ContinuousOn (fun x : ℝ => uFn f (x, y)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
          intro x _
          have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
            (continuous_id.prodMk continuous_const).continuousAt
          exact ((uFn_contDiffAt hf hy_pos).continuousAt.comp h1).continuousWithinAt
        have hcs := intervalIntegral_sq_ge_sq_integral hc
        have hdiv := div_le_div_of_nonneg_right hcs (pow_pos hy_pos 2).le
        have hIcc : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 =
            (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2) / y ^ 2 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_div]
        rw [hIcc]
        exact hdiv
      linarith
    have hgt_B : |B| + 1 ≤ (c₁ ^ 2 / 4) * ((M ^ (2 * s - 1) - Y0 ^ (2 * s - 1)) / (2 * s - 1)) := by
      have h1 : (4 * (|B| + 1) * (2 * s - 1)) / c₁ ^ 2 ≤ M ^ (2 * s - 1) - Y0 ^ (2 * s - 1) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right h1 h2s.le) (by positivity : 0 ≤ c₁ ^ 2 / 4)
      have h3 : (c₁ ^ 2 / 4) * (((4 * (|B| + 1) * (2 * s - 1)) / c₁ ^ 2) / (2 * s - 1)) = |B| + 1 := by
        have hc2 : c₁ ^ 2 ≠ 0 := pow_ne_zero 2 hc1_ne
        field_simp [hc2, h2s.ne']
      linarith
    have hB_le : B ≤ |B| := le_abs_self B
    linarith
  refine ⟨c₂, fun y hy => ?_⟩
  rw [ha0 y hy, hc1, zero_mul, zero_add]

/- Section 4: Steps 2 and 3 -- 1D-FTC Green identities and Y -> infty bounds -/

private def FD_Y (Y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ Real.sqrt (1 - p.1 ^ 2) ≤ p.2 ∧ p.2 ≤ Y}

private lemma measurableSet_FD_Y (Y : ℝ) : MeasurableSet (FD_Y Y) := by
  refine (measurableSet_Icc.preimage measurable_fst).inter ?_
  refine (measurableSet_le
    ((measurable_const.sub (measurable_fst.pow_const 2)).sqrt) measurable_snd).inter ?_
  exact measurableSet_le measurable_snd measurable_const

private lemma FD_Y_eq_FD_inter (Y : ℝ) : FD_Y Y = FD ∩ {p : ℝ × ℝ | p.2 ≤ Y} := by
  ext ⟨x, y⟩
  simp only [FD_Y, FD, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hlo, hhi⟩
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith
    have h1mx : 0 < 1 - x ^ 2 := by linarith
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
    have hy_pos : 0 < y := lt_of_lt_of_le hsq_pos hlo
    have hsq_le : 1 - x ^ 2 ≤ y ^ 2 := by
      have := mul_self_le_mul_self hsq_pos.le hlo
      rw [Real.mul_self_sqrt h1mx.le] at this
      nlinarith
    exact ⟨⟨hy_pos, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩, hhi⟩
  · rintro ⟨⟨hy_pos, hnorm, hab⟩, hhi⟩
    have hxy := abs_le.mp hab
    have hx : -1 / 2 ≤ x ∧ x ≤ 1 / 2 := ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
    have h1mx : 1 - x ^ 2 ≤ y ^ 2 := by linarith
    have hlo : Real.sqrt (1 - x ^ 2) ≤ y := by
      rw [Real.sqrt_le_left hy_pos.le]
      exact h1mx
    exact ⟨hx, hlo, hhi⟩

private lemma FD_Y_subset_rect (Y : ℝ) :
    FD_Y Y ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y := by
  intro p hp
  rw [FD_Y_eq_FD_inter] at hp
  have hab := abs_le.mp hp.1.2.2
  exact ⟨⟨by linarith [hab.1], by linarith [hab.2]⟩, ⟨FD_im_ge hp.1, hp.2⟩⟩

private lemma FD_Y_subset_FD (Y : ℝ) : FD_Y Y ⊆ FD := by
  rw [FD_Y_eq_FD_inter]; exact Set.inter_subset_left

private lemma integrableOn_FD_Y_of_cont {g : ℝ × ℝ → ℝ} {Y : ℝ}
    (hg : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt g p) :
    IntegrableOn g (FD_Y Y) volume := by
  have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y) := by
    intro p hp
    have hy : 0 < p.2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1
    exact (hg p hy).continuousWithinAt
  exact (hcont.integrableOn_compact hcomp).mono_set (FD_Y_subset_rect Y)

private lemma setIntegral_FD_Y_eq_iter_xy {g : ℝ × ℝ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hg : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt g p) :
    ∫ p in FD_Y Y, g p =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (Real.sqrt (1 - x ^ 2))..Y, g (x, y) := by
  set R : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y
  have hR_sub : FD_Y Y ⊆ R := FD_Y_subset_rect Y
  have hg_R : IntegrableOn g R volume := by
    have hcomp : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn g R := fun p hp =>
      (hg p (lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1)).continuousWithinAt
    exact hcont.integrableOn_compact hcomp
  have hind_int : Integrable (Set.indicator (FD_Y Y) g)
      ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
        (volume.restrict (Set.Icc (Real.sqrt 3 / 2) Y))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg_R.indicator (measurableSet_FD_Y Y))
  have h1 : ∫ p in FD_Y Y, g p = ∫ p in R, Set.indicator (FD_Y Y) g p := by
    rw [setIntegral_indicator (measurableSet_FD_Y Y), Set.inter_eq_right.mpr hR_sub]
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod _ hind_int]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
  have hsq_ge : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
    have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ 1 - x ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (Real.le_sqrt (by positivity) (by linarith)).mpr h3
  have hsq_le : Real.sqrt (1 - x ^ 2) ≤ Y := by
    have : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg x]
    linarith
  have hslice : Set.Icc (Real.sqrt 3 / 2) Y ∩ {y : ℝ | (x, y) ∈ FD_Y Y} =
      Set.Icc (Real.sqrt (1 - x ^ 2)) Y := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, FD_Y]
    constructor
    · rintro ⟨⟨_, hy2⟩, ⟨_, hlo, _⟩⟩; exact ⟨hlo, hy2⟩
    · rintro ⟨hlo, hy2⟩; exact ⟨⟨le_trans hsq_ge hlo, hy2⟩, ⟨hx, hlo, hy2⟩⟩
  have hind_eq : (fun y : ℝ => Set.indicator (FD_Y Y) g (x, y)) =
      Set.indicator {y : ℝ | (x, y) ∈ FD_Y Y} (fun y => g (x, y)) := by
    ext y; by_cases h : (x, y) ∈ FD_Y Y <;> simp [Set.indicator, h]
  rw [hind_eq, setIntegral_indicator (by
    have hmeas : Measurable (fun y : ℝ => (x, y)) := measurable_const.prodMk measurable_id
    exact hmeas (measurableSet_FD_Y Y)), hslice,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsq_le]

private lemma setIntegral_FD_Y_Qy {Q Qy : ℝ × ℝ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hQ_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Q p)
    (hQy_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Qy p)
    (hderiv : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => Q (x, t)) (Qy (x, y)) y) :
    ∫ p in FD_Y Y, Qy p =
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q (x, Y)) -
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Q (x, Real.sqrt (1 - x ^ 2)) := by
  rw [setIntegral_FD_Y_eq_iter_xy hY hQy_cont]
  have hinner : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      (∫ y in (Real.sqrt (1 - x ^ 2))..Y, Qy (x, y)) = Q (x, Y) - Q (x, Real.sqrt (1 - x ^ 2)) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hsq_le : Real.sqrt (1 - x ^ 2) ≤ Y := by
      have : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg x]
      linarith
    have hcont : ContinuousOn (fun y : ℝ => Qy (x, y)) (Set.uIcc (Real.sqrt (1 - x ^ 2)) Y) := by
      intro y hy
      rw [Set.uIcc_of_le hsq_le] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le hsq_pos hy.1
      have h1 : ContinuousAt (fun r : ℝ => (x, r)) y :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact (ContinuousAt.comp (g := Qy) (f := fun r : ℝ => (x, r)) (hQy_cont (x, y) hy_pos) h1).continuousWithinAt
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Q (x, y))
      (fun y hy => ?_) hcont.intervalIntegrable
    rw [Set.uIcc_of_le hsq_le] at hy
    exact hderiv x y (lt_of_lt_of_le hsq_pos hy.1)
  rw [intervalIntegral.integral_congr hinner]
  have hQ_Y : IntervalIntegrable (fun x : ℝ => Q (x, Y)) volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => Q (x, Y)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, Y)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := Q) (f := fun r : ℝ => (r, Y))
        (hQ_cont (x, Y) (by linarith)) h1).continuousWithinAt
    exact hc.intervalIntegrable
  have hQ_arc : IntervalIntegrable (fun x : ℝ => Q (x, Real.sqrt (1 - x ^ 2))) volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => Q (x, Real.sqrt (1 - x ^ 2))) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
        (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
      exact (ContinuousAt.comp (g := Q) (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2)))
        (hQ_cont (x, Real.sqrt (1 - x ^ 2)) hsq_pos) h1).continuousWithinAt
    exact hc.intervalIntegrable
  exact intervalIntegral.integral_sub hQ_Y hQ_arc

private lemma setIntegral_FD_Y_Px {P Px : ℝ × ℝ → ℝ} {Y : ℝ} (hY : 1 ≤ Y)
    (hP_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt P p)
    (hPx_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Px p)
    (hP_per : ∀ x y : ℝ, 0 < y → P (x + 1, y) = P (x, y))
    (hderiv : ∀ x y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => P (t, y)) (Px (x, y)) x) :
    ∫ p in FD_Y Y, Px p =
      -∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (x / Real.sqrt (1 - x ^ 2)) * P (x, Real.sqrt (1 - x ^ 2)) := by
  set Top : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 : ℝ) Y
  have hsplit : FD_Y Y = FD_Y 1 ∪ Top := by
    ext ⟨x, y⟩
    simp only [FD_Y, Top, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hlo, hhi⟩
      rcases le_or_gt y 1 with hy1 | hy1
      · exact Or.inl ⟨hx, hlo, hy1⟩
      · exact Or.inr ⟨hx, hy1, hhi⟩
    · rintro (⟨hx, hlo, hy1⟩ | ⟨hx, hy1, hhi⟩)
      · exact ⟨hx, hlo, le_trans hy1 hY⟩
      · have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 := by
          rw [Real.sqrt_le_one]; linarith [sq_nonneg x]
        exact ⟨hx, le_trans hsq_le hy1.le, hhi⟩
  have hdisj : Disjoint (FD_Y 1) Top := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    have : y ≤ 1 := h1.2.2
    have : 1 < y := h2.2.1
    linarith
  have hInt_all : IntegrableOn Px (FD_Y Y) volume := integrableOn_FD_Y_of_cont hPx_cont
  have hInt_bot : IntegrableOn Px (FD_Y 1) volume :=
    hInt_all.mono_set (by rw [hsplit]; exact Set.subset_union_left)
  have hInt_top : IntegrableOn Px Top volume :=
    hInt_all.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  rw [hsplit, setIntegral_union hdisj (measurableSet_Icc.prod measurableSet_Ioc) hInt_bot hInt_top]
  have hTop_zero : ∫ p in Top, Px p = 0 := by
    have hprod : Integrable Px
        ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioc (1 : ℝ) Y))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hInt_top
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hprod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy_pos : 0 < y := by linarith [hy.1]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcont : ContinuousOn (fun x : ℝ => Px (x, y)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := Px) (f := fun r : ℝ => (r, y))
        (hPx_cont (x, y) hy_pos) h1).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (x, y))
      (fun x _ => hderiv x y hy_pos) hcont.intervalIntegrable]
    have hper : P (1 / 2, y) = P (-1 / 2, y) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hP_per (-1 / 2) y hy_pos
    linarith
  rw [hTop_zero, add_zero]
  set R1 : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1
  have hPx_R1 : IntegrableOn Px R1 volume := by
    have hcomp : IsCompact R1 := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn Px R1 := fun p hp =>
      (hPx_cont p (lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1)).continuousWithinAt
    exact hcont.integrableOn_compact hcomp
  have hind_prod : Integrable (Set.indicator (FD_Y 1) Px)
      ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
        (volume.restrict (Set.Icc (Real.sqrt 3 / 2) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hPx_R1.indicator (measurableSet_FD_Y 1)
  have hbot_eq : ∫ p in FD_Y 1, Px p =
      ∫ y in (Real.sqrt 3 / 2)..(1 : ℝ),
        (P (-Real.sqrt (1 - y ^ 2), y) - P (Real.sqrt (1 - y ^ 2), y)) := by
    have h1 : ∫ p in FD_Y 1, Px p = ∫ p in R1, Set.indicator (FD_Y 1) Px p := by
      rw [setIntegral_indicator (measurableSet_FD_Y 1),
        Set.inter_eq_right.mpr (FD_Y_subset_rect 1)]
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod_symm _ hind_prod,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by
        have hsq : Real.sqrt 3 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith)]
    refine intervalIntegral.integral_congr fun y hy => ?_
    have h32 : Real.sqrt 3 / 2 ≤ 1 := by
      have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    rw [Set.uIcc_of_le h32] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hy.1
    have hy2_ge : 3 / 4 ≤ y ^ 2 := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hy.1, Real.sqrt_nonneg 3]
    have h1my : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.2]
    set a := Real.sqrt (1 - y ^ 2)
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have ha_le : a ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have ha_sq : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1my
    set L : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (-a)
    set R' : Set ℝ := Set.Ioc a (1 / 2 : ℝ)
    set S_slice : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2) ∩ {x : ℝ | (x, y) ∈ FD_Y 1}
    have hdisj_LR : Disjoint L R' := by
      rw [Set.disjoint_left]
      intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have hslice_ae : S_slice =ᵐ[volume] (L ∪ R' : Set ℝ) := by
      have hdiff_sub : symmDiff S_slice (L ∪ R') ⊆ ({(-1 / 2 : ℝ), a} : Set ℝ) := by
        intro x hx
        have hmem_iff : x ∈ S_slice ↔ (-1 / 2 ≤ x ∧ x ≤ -a) ∨ (a ≤ x ∧ x ≤ 1 / 2) := by
          simp only [S_slice, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, FD_Y]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, ⟨_, hlo, _⟩⟩
            have h1 : 1 - x ^ 2 ≤ y ^ 2 := (Real.sqrt_le_left hy_pos.le).mp hlo
            have hx2_ge : a ^ 2 ≤ x ^ 2 := by linarith
            rcases le_or_gt x 0 with hx0 | hx0
            · exact Or.inl ⟨hx1, by nlinarith⟩
            · exact Or.inr ⟨by nlinarith, hx2⟩
          · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
            · have hx_le : x ≤ 1 / 2 := by linarith
              have hx2_ge : a ^ 2 ≤ x ^ 2 := by nlinarith
              have hlo : Real.sqrt (1 - x ^ 2) ≤ y := by
                rw [Real.sqrt_le_left hy_pos.le]; linarith
              exact ⟨⟨hx1, hx_le⟩, ⟨⟨hx1, hx_le⟩, hlo, hy.2⟩⟩
            · have hx_ge : -1 / 2 ≤ x := by linarith
              have hx2_ge : a ^ 2 ≤ x ^ 2 := by nlinarith
              have hlo : Real.sqrt (1 - x ^ 2) ≤ y := by
                rw [Real.sqrt_le_left hy_pos.le]; linarith
              exact ⟨⟨hx_ge, hx2⟩, ⟨⟨hx_ge, hx2⟩, hlo, hy.2⟩⟩
        simp only [Set.mem_symmDiff, hmem_iff, Set.mem_union, L, R', Set.mem_Ioc,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with ⟨hA, hnotB⟩ | ⟨hB, hnotA⟩
        · push Not at hnotB
          rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases heq : x = -1 / 2
            · exact Or.inl heq
            · exact absurd h2 (not_le.mpr (hnotB.1 (lt_of_le_of_ne h1 (Ne.symm heq))))
          · by_cases heq : x = a
            · exact Or.inr heq
            · exact absurd h2 (not_le.mpr (hnotB.2 (lt_of_le_of_ne h1 (Ne.symm heq))))
        · rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (Or.inl ⟨h1.le, h2⟩) hnotA
          · exact absurd (Or.inr ⟨h1.le, h2⟩) hnotA
      have hnull : volume (({(-1 / 2 : ℝ), a} : Set ℝ)) = 0 := by
        rw [show ({(-1 / 2 : ℝ), a} : Set ℝ) = {-1 / 2} ∪ {a} from rfl]
        exact measure_union_null (measure_singleton _) (measure_singleton _)
      have hboth : volume ((S_slice \ (L ∪ R')) ∪ ((L ∪ R') \ S_slice)) = 0 :=
        measure_mono_null hdiff_sub hnull
      rw [measure_union_null_iff] at hboth
      exact MeasureTheory.ae_eq_set.mpr hboth
    have hind_eq : (fun x : ℝ => Set.indicator (FD_Y 1) Px (x, y)) =
        Set.indicator {x : ℝ | (x, y) ∈ FD_Y 1} (fun x => Px (x, y)) := by
      ext x; by_cases h : (x, y) ∈ FD_Y 1 <;> simp [Set.indicator, h]
    rw [hind_eq, setIntegral_indicator (by
      have hmeas : Measurable (fun x : ℝ => (x, y)) := measurable_id.prodMk measurable_const
      exact hmeas (measurableSet_FD_Y 1))]
    change ∫ x in S_slice, Px (x, y) = _
    rw [setIntegral_congr_set hslice_ae]
    have hcont_x : ContinuousOn (fun x : ℝ => Px (x, y)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x _
      have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact (ContinuousAt.comp (g := Px) (f := fun r : ℝ => (r, y))
        (hPx_cont (x, y) hy_pos) h1).continuousWithinAt
    have hint_L : IntegrableOn (fun x : ℝ => Px (x, y)) L volume :=
      (hcont_x.integrableOn_Icc).mono_set (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
    have hint_R : IntegrableOn (fun x : ℝ => Px (x, y)) R' volume :=
      (hcont_x.integrableOn_Icc).mono_set (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    rw [setIntegral_union hdisj_LR measurableSet_Ioc hint_L hint_R]
    rw [← intervalIntegral.integral_of_le (by linarith : (-1 / 2 : ℝ) ≤ -a),
      ← intervalIntegral.integral_of_le ha_le]
    have hL_ftc : ∫ x in (-1 / 2 : ℝ)..(-a), Px (x, y) = P (-a, y) - P (-1 / 2, y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (x, y))
        (fun x _ => hderiv x y hy_pos)
        ((hcont_x.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable)
    have hR_ftc : ∫ x in a..(1 / 2 : ℝ), Px (x, y) = P (1 / 2, y) - P (a, y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (x, y))
        (fun x _ => hderiv x y hy_pos)
        ((hcont_x.mono (by
          rw [Set.uIcc_of_le ha_le]
          intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable)
    have hper : P (1 / 2, y) = P (-1 / 2, y) := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hP_per (-1 / 2) y hy_pos
    rw [hL_ftc, hR_ftc, hper]
    ring
  rw [hbot_eq]
  have hg_deriv : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    intro x hx
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - (2 : ℝ) * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    have hinner' : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
      hinner.congr_deriv (by ring)
    refine (hinner'.sqrt h1mx.ne').congr_deriv ?_
    ring
  have hg_cont_deriv : ContinuousOn (fun x : ℝ => -x / Real.sqrt (1 - x ^ 2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro x hx
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact (continuousAt_id.neg.div
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt)
      (Real.sqrt_pos.mpr h1mx).ne').continuousWithinAt
  have hP_pos_cont : ContinuousOn (fun y : ℝ => P (Real.sqrt (1 - y ^ 2), y))
      (Set.Icc (Real.sqrt 3 / 2) 1) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hy.1
    have h1 : ContinuousAt (fun r : ℝ => (Real.sqrt (1 - r ^ 2), r)) y :=
      (((continuous_const.sub (continuous_id.pow 2)).sqrt).prodMk continuous_id).continuousAt
    exact (ContinuousAt.comp (g := P) (f := fun r : ℝ => (Real.sqrt (1 - r ^ 2), r))
      (hP_cont _ hy_pos) h1).continuousWithinAt
  have hP_neg_cont : ContinuousOn (fun y : ℝ => P (-Real.sqrt (1 - y ^ 2), y))
      (Set.Icc (Real.sqrt 3 / 2) 1) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hy.1
    have h1 : ContinuousAt (fun r : ℝ => (-Real.sqrt (1 - r ^ 2), r)) y :=
      (((continuous_const.sub (continuous_id.pow 2)).sqrt.neg).prodMk continuous_id).continuousAt
    exact (ContinuousAt.comp (g := P) (f := fun r : ℝ => (-Real.sqrt (1 - r ^ 2), r))
      (hP_cont _ hy_pos) h1).continuousWithinAt
  have h32 : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsub_left : ∫ x in (-1 / 2 : ℝ)..(0 : ℝ),
      P (x, Real.sqrt (1 - x ^ 2)) * (-x / Real.sqrt (1 - x ^ 2)) =
      ∫ y in (Real.sqrt 3 / 2)..(1 : ℝ), P (-Real.sqrt (1 - y ^ 2), y) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := -1 / 2) (b := 0)
      (f := fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (f' := fun x : ℝ => -x / Real.sqrt (1 - x ^ 2))
      (g := fun y : ℝ => P (-Real.sqrt (1 - y ^ 2), y))
      (fun x hx => by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact hg_deriv x ⟨hx.1, by linarith [hx.2]⟩)
      (hg_cont_deriv.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩))
      (hP_neg_cont.mono (by
        rintro _ ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
        refine ⟨?_, by rw [Real.sqrt_le_one]; linarith [sq_nonneg x]⟩
        have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ 1 - x ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (Real.le_sqrt (by positivity) (by linarith)).mpr h3))
    have hval1 : Real.sqrt (1 - (-1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      have : (1 - (-1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
      rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hval0 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hval1, hval0] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hsq : Real.sqrt (1 - Real.sqrt (1 - x ^ 2) ^ 2) = -x := by
      rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2]), sub_sub_cancel, Real.sqrt_sq_eq_abs,
        abs_of_nonpos hx.2]
    dsimp only [Function.comp_apply]
    rw [hsq, neg_neg]
  have hsub_right : ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
      P (x, Real.sqrt (1 - x ^ 2)) * (-x / Real.sqrt (1 - x ^ 2)) =
      -∫ y in (Real.sqrt 3 / 2)..(1 : ℝ), P (Real.sqrt (1 - y ^ 2), y) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1 / 2)
      (f := fun x : ℝ => Real.sqrt (1 - x ^ 2))
      (f' := fun x : ℝ => -x / Real.sqrt (1 - x ^ 2))
      (g := fun y : ℝ => P (Real.sqrt (1 - y ^ 2), y))
      (fun x hx => by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact hg_deriv x ⟨by linarith [hx.1], hx.2⟩)
      (hg_cont_deriv.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩))
      (hP_pos_cont.mono (by
        rintro _ ⟨x, hx, rfl⟩
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
        refine ⟨?_, by rw [Real.sqrt_le_one]; linarith [sq_nonneg x]⟩
        have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ 1 - x ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (Real.le_sqrt (by positivity) (by linarith)).mpr h3))
    have hval1 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      have : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
      rw [this, Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hval0 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hval0, hval1] at hcomp
    rw [← intervalIntegral.integral_symm (a := Real.sqrt 3 / 2) (b := 1), ← hcomp]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hsq : Real.sqrt (1 - Real.sqrt (1 - x ^ 2) ^ 2) = x := by
      rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2]), sub_sub_cancel, Real.sqrt_sq hx.1]
    dsimp only [Function.comp_apply]
    rw [hsq]
  have hsub_y : ∫ y in (Real.sqrt 3 / 2)..(1 : ℝ),
      (P (-Real.sqrt (1 - y ^ 2), y) - P (Real.sqrt (1 - y ^ 2), y)) =
      (∫ y in (Real.sqrt 3 / 2)..(1 : ℝ), P (-Real.sqrt (1 - y ^ 2), y)) -
        ∫ y in (Real.sqrt 3 / 2)..(1 : ℝ), P (Real.sqrt (1 - y ^ 2), y) :=
    intervalIntegral.integral_sub
      ((hP_neg_cont.mono (by rw [Set.uIcc_of_le h32])).intervalIntegrable)
      ((hP_pos_cont.mono (by rw [Set.uIcc_of_le h32])).intervalIntegrable)
  rw [hsub_y]
  have hcont_arc : ContinuousOn
      (fun x : ℝ => P (x, Real.sqrt (1 - x ^ 2)) * (-x / Real.sqrt (1 - x ^ 2)))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro x hx
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
      (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
    have hP_c : ContinuousWithinAt (fun r : ℝ => P (r, Real.sqrt (1 - r ^ 2)))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2)) x :=
      (ContinuousAt.comp (g := P) (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2)))
        (hP_cont _ (Real.sqrt_pos.mpr h1mx)) h1).continuousWithinAt
    exact hP_c.mul (hg_cont_deriv x hx)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -1 / 2) (b := 0) (c := 1 / 2)
    ((hcont_arc.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable)
    ((hcont_arc.mono (by rw [Set.uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable)
  have hneg_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      P (x, Real.sqrt (1 - x ^ 2)) * (-x / Real.sqrt (1 - x ^ 2))) =
      -∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (x / Real.sqrt (1 - x ^ 2)) * P (x, Real.sqrt (1 - x ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  linarith

private lemma unit_arc_odd_radial_deriv {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    let y := Real.sqrt (1 - x ^ 2)
    uFn f (-x, y) = uFn f (x, y) ∧
    (-x) * ux f (-x) y + y * uy f (-x) y = -(x * ux f x y + y * uy f x y) := by
  intro y
  have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hy : 0 < y := Real.sqrt_pos.mpr h1mx
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [y]; rw [Real.sq_sqrt h1mx.le]; ring
  have heven : uFn f (-x, y) = uFn f (x, y) := by
    have hS := uFn_S_inv hinv (x := x) hy
    rw [hunit, div_one, div_one] at hS
    exact hS
  refine ⟨heven, ?_⟩
  have hfun_eq : (fun r : ℝ => uFn f (r * x, r * y)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => uFn f (-x / r, y / r)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with r hr
    have hS := uFn_S_inv hinv (x := r * x) (y := r * y) (mul_pos hr hy)
    have hden : (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 := by
      have : (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) := by ring
      rw [this, hunit, mul_one]
    have hr0 : r ≠ 0 := hr.ne'
    have hx_s : -(r * x) / ((r * x) ^ 2 + (r * y) ^ 2) = -x / r := by
      rw [hden]; field_simp [hr0]
    have hy_s : r * y / ((r * x) ^ 2 + (r * y) ^ 2) = y / r := by
      rw [hden]; field_simp [hr0]
    rw [hx_s, hy_s] at hS
    exact hS.symm
  have hd_lhs : HasDerivAt (fun r : ℝ => uFn f (r * x, r * y))
      (x * ux f x y + y * uy f x y) 1 := by
    have hf1 : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) (x, y)) ((1 : ℝ) * x, (1 : ℝ) * y) := by
      rw [one_mul, one_mul]
      exact ((uFn_contDiffAt hf hy).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun r : ℝ => (r * x, r * y)) (x, y) 1 := by
      have hx1 : HasDerivAt (fun r : ℝ => r * x) x 1 := by
        exact ((hasDerivAt_id (1 : ℝ)).mul_const x).congr_deriv (one_mul x)
      have hy1 : HasDerivAt (fun r : ℝ => r * y) y 1 := by
        exact ((hasDerivAt_id (1 : ℝ)).mul_const y).congr_deriv (one_mul y)
      exact hx1.prodMk hy1
    refine (hf1.comp_hasDerivAt 1 hpath).congr_deriv ?_
    have hdec : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => arg 2; rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← ux_eq_fderiv hf hy, ← uy_eq_fderiv hf hy]
  have hd_rhs : HasDerivAt (fun r : ℝ => uFn f (-x / r, y / r))
      (x * ux f (-x) y - y * uy f (-x) y) 1 := by
    have hf1 : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) (-x, y)) (-x / (1 : ℝ), y / (1 : ℝ)) := by
      rw [div_one, div_one]
      exact ((uFn_contDiffAt hf hy).differentiableAt (by simp)).hasFDerivAt
    have hpath : HasDerivAt (fun r : ℝ => (-x / r, y / r)) (x, -y) 1 := by
      have hinv1 : HasDerivAt (fun r : ℝ => r⁻¹) (-1) (1 : ℝ) := by
        exact (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).congr_deriv (by norm_num)
      have hx1 : HasDerivAt (fun r : ℝ => -x / r) x 1 := by
        have : (fun r : ℝ => -x / r) = (fun r : ℝ => (-x) * r⁻¹) := by ext r; ring
        rw [this]
        exact (hinv1.const_mul (-x)).congr_deriv (by ring)
      have hy1 : HasDerivAt (fun r : ℝ => y / r) (-y) 1 := by
        have : (fun r : ℝ => y / r) = (fun r : ℝ => y * r⁻¹) := by ext r; ring
        rw [this]
        exact (hinv1.const_mul y).congr_deriv (by ring)
      exact hx1.prodMk hy1
    refine (hf1.comp_hasDerivAt 1 hpath).congr_deriv ?_
    have hdec : (x, -y) = x • ((1 : ℝ), (0 : ℝ)) + (-y) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => arg 2; rw [hdec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← ux_eq_fderiv hf hy, ← uy_eq_fderiv hf hy]
    ring
  have heq := (hd_lhs.congr_of_eventuallyEq hfun_eq.symm).unique hd_rhs
  linarith

private lemma intervalIntegral_odd_zero {h : ℝ → ℝ}
    (hodd : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), h (-x) = -h x) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h x = 0 := by
  have h1 : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h (-x) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -1 / 2) (b := 1 / 2) h
    have h_a : -(1 / 2 : ℝ) = -1 / 2 := by ring
    have h_b : -(-1 / 2 : ℝ) = 1 / 2 := by ring
    rw [h_a, h_b] at hcomp
    exact hcomp
  have h2 : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h (-x) =
      -∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact hodd x hx
  linarith

private lemma green_id1 {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    {Y : ℝ} (hY : 1 ≤ Y) :
    -eigenvalue * ∫ p in FD_Y Y, uFn f p / p.2 ^ 2 = a0' f Y := by
  have hPx := setIntegral_FD_Y_Px hY
    (P := fun p => ux f p.1 p.2) (Px := fun p => uxx f p.1 p.2)
    (fun p hp => (ux_contDiffAt hf hp).continuousAt)
    (fun p hp => (uxx_contDiffAt hf hp).continuousAt)
    (fun _ _ hy => ux_periodic hinv hy)
    (fun _ _ hy => hasDerivAt_ux_x hf hy)
  have hQy := setIntegral_FD_Y_Qy hY
    (Q := fun p => uy f p.1 p.2) (Qy := fun p => uyy f p.1 p.2)
    (fun p hp => (uy_contDiffAt hf hp).continuousAt)
    (fun p hp => (uyy_contDiffAt hf hp).continuousAt)
    (fun _ _ hy => hasDerivAt_uy_y hf hy)
  have hsum : ∫ p in FD_Y Y, (uxx f p.1 p.2 + uyy f p.1 p.2) =
      (∫ p in FD_Y Y, uxx f p.1 p.2) + ∫ p in FD_Y Y, uyy f p.1 p.2 :=
    integral_add
      (integrableOn_FD_Y_of_cont fun p hp => (uxx_contDiffAt hf hp).continuousAt)
      (integrableOn_FD_Y_of_cont fun p hp => (uyy_contDiffAt hf hp).continuousAt)
  have harc_zero : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((x / Real.sqrt (1 - x ^ 2)) * ux f x (Real.sqrt (1 - x ^ 2)) +
        uy f x (Real.sqrt (1 - x ^ 2))) = 0 := by
    refine intervalIntegral_odd_zero fun x hx => ?_
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
    have hodd := (unit_arc_odd_radial_deriv hf hinv hx).2
    have hsq_neg : Real.sqrt (1 - (-x) ^ 2) = Real.sqrt (1 - x ^ 2) := by ring_nf
    rw [hsq_neg]
    field_simp [hsq_pos.ne']
    linarith
  have hcont1 : IntervalIntegrable (fun x : ℝ => (x / Real.sqrt (1 - x ^ 2)) * ux f x (Real.sqrt (1 - x ^ 2)))
      volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => (x / Real.sqrt (1 - x ^ 2)) * ux f x (Real.sqrt (1 - x ^ 2)))
        (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
      have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
        (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
      have h2 := (ContinuousAt.comp (g := fun p : ℝ × ℝ => ux f p.1 p.2)
        (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) (ux_contDiffAt hf hsq_pos).continuousAt h1)
      exact ((continuousAt_id.div ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt)
        hsq_pos.ne').mul h2).continuousWithinAt
    exact hc.intervalIntegrable
  have hcont2 : IntervalIntegrable (fun x : ℝ => uy f x (Real.sqrt (1 - x ^ 2)))
      volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => uy f x (Real.sqrt (1 - x ^ 2)))
        (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
        (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
      exact (ContinuousAt.comp (g := fun p : ℝ × ℝ => uy f p.1 p.2)
        (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2)))
        (uy_contDiffAt hf hsq_pos).continuousAt h1).continuousWithinAt
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_add hcont1 hcont2] at harc_zero
  have hpde_int : ∫ p in FD_Y Y, (uxx f p.1 p.2 + uyy f p.1 p.2) =
      -eigenvalue * ∫ p in FD_Y Y, uFn f p / p.2 ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_FD_Y Y) fun p hp => ?_
    have hp_pos : 0 < p.2 := (FD_Y_subset_FD Y hp).1
    have := pde_uFn hf hlap (x := p.1) hp_pos
    rw [this]; ring
  have ha0'_def : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uy f x Y = a0' f Y := rfl
  linarith

private lemma integral_uFn_FD_eq_zero {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_pos : 0 < eigenvalue) (hlam_lt : eigenvalue < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    ∫ p in FD, uFn f p / p.2 ^ 2 = 0 := by
  set s := 1 / 2 + Real.sqrt (1 / 4 - eigenvalue)
  have hs_pos : 0 < s := by
    have : 0 ≤ Real.sqrt (1 / 4 - eigenvalue) := Real.sqrt_nonneg _
    dsimp only [s]; linarith
  obtain ⟨c₂, hc₂⟩ := a0_eq_c2_rpow hlam_lt hf hf_real hinv hint hlap
  have ha0'_eq : ∀ y : ℝ, 0 < y → a0' f y = c₂ * (1 - s) * y ^ (-s) := by
    intro y hy
    have h1 := hasDerivAt_a0 hf hy
    have h2 : HasDerivAt (fun t : ℝ => c₂ * t ^ (1 - s)) (c₂ * ((1 - s) * y ^ (1 - s - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul c₂
    have heq : a0 f =ᶠ[𝓝 y] (fun t : ℝ => c₂ * t ^ (1 - s)) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      exact hc₂ t ht
    have hu := (h1.congr_of_eventuallyEq heq.symm).unique h2
    have hexp : 1 - s - 1 = -s := by ring
    rw [hexp] at hu
    linarith
  have hu_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume :=
    integrableOn_uFn_FD hf hf_real hint
  have htend_int : Tendsto (fun n : ℕ => ∫ p in FD_Y ((n : ℝ) + 1), uFn f p / p.2 ^ 2)
      atTop (𝓝 (∫ p in FD, uFn f p / p.2 ^ 2)) := by
    have hrew : ∀ n : ℕ, ∫ p in FD_Y ((n : ℝ) + 1), uFn f p / p.2 ^ 2 =
        ∫ p in FD, Set.indicator (FD_Y ((n : ℝ) + 1)) (fun q => uFn f q / q.2 ^ 2) p := by
      intro n
      rw [setIntegral_indicator (measurableSet_FD_Y _), Set.inter_eq_right.mpr (FD_Y_subset_FD _)]
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun p : ℝ × ℝ => ‖uFn f p / p.2 ^ 2‖) ?_ hu_int.norm ?_ ?_
    · intro n
      exact hu_int.aestronglyMeasurable.indicator (measurableSet_FD_Y _)
    · intro n
      refine Filter.Eventually.of_forall fun p => ?_
      exact norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_FD] with p hp
      have hmem : ∀ᶠ n : ℕ in atTop, p ∈ FD_Y ((n : ℝ) + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt p.2
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        rw [FD_Y_eq_FD_inter]
        refine ⟨hp, ?_⟩
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        change p.2 ≤ (n : ℝ) + 1
        linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hmem] with n hn
      exact (Set.indicator_of_mem hn (fun q : ℝ × ℝ => uFn f q / q.2 ^ 2)).symm
  have htend_rhs : Tendsto (fun n : ℕ => a0' f ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => a0' f ((n : ℝ) + 1)) =
        (fun n : ℕ => c₂ * (1 - s) * ((n : ℝ) + 1) ^ (-s)) := by
      ext n
      exact ha0'_eq ((n : ℝ) + 1) (by positivity)
    rw [heq]
    have hbase : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hrpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs_pos).comp hbase
    simpa [mul_zero] using hrpow.const_mul (c₂ * (1 - s))
  have htend_lhs : Tendsto (fun n : ℕ => -eigenvalue * ∫ p in FD_Y ((n : ℝ) + 1), uFn f p / p.2 ^ 2)
      atTop (𝓝 (-eigenvalue * ∫ p in FD, uFn f p / p.2 ^ 2)) :=
    htend_int.const_mul (-eigenvalue)
  have heq_seq : (fun n : ℕ => -eigenvalue * ∫ p in FD_Y ((n : ℝ) + 1), uFn f p / p.2 ^ 2) =
      (fun n : ℕ => a0' f ((n : ℝ) + 1)) := by
    ext n
    exact green_id1 hf hinv hlap (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [heq_seq] at htend_lhs
  have hzero := tendsto_nhds_unique htend_lhs htend_rhs
  have hne : -eigenvalue ≠ 0 := neg_ne_zero.mpr hlam_pos.ne'
  exact (mul_eq_zero.mp hzero).resolve_left hne

private noncomputable def energySlice (f : ℂ → ℂ) (y : ℝ) : ℝ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2

private lemma hasDerivAt_energySlice {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (energySlice f)
      (2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uFn f (x, y) * uy f x y) y := by
  have h1 : HasDerivAt (energySlice f)
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), 2 * (uFn f (x, y) * uy f x y)) y :=
    hasDerivAt_intervalIntegral_param
      (G := fun x t => (uFn f (x, t)) ^ 2) (G' := fun x t => 2 * (uFn f (x, t) * uy f x t)) hy
      (fun _ hp => (uFn_contDiffAt hf hp).continuousAt.pow 2)
      (fun _ hp => continuousAt_const.mul
        ((uFn_contDiffAt hf hp).continuousAt.mul (uy_contDiffAt hf hp).continuousAt))
      (fun x t ht => by
        have h := (hasDerivAt_uFn_y' hf (x := x) ht).pow 2
        exact h.congr_deriv (by ring))
  exact h1.congr_deriv (intervalIntegral.integral_const_mul _ _)

private lemma green_id2 {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    {Y : ℝ} (hY : 1 ≤ Y) :
    (∫ p in FD_Y Y, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2)) -
      eigenvalue * ∫ p in FD_Y Y, (uFn f p) ^ 2 / p.2 ^ 2 =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uFn f (x, Y) * uy f x Y := by
  let P : ℝ × ℝ → ℝ := fun p => uFn f p * ux f p.1 p.2
  let Q : ℝ × ℝ → ℝ := fun p => uFn f p * uy f p.1 p.2
  let Px : ℝ × ℝ → ℝ := fun p => ux f p.1 p.2 ^ 2 + uFn f p * uxx f p.1 p.2
  let Qy : ℝ × ℝ → ℝ := fun p => uy f p.1 p.2 ^ 2 + uFn f p * uyy f p.1 p.2
  have hP_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt P p := fun p hp =>
    (uFn_contDiffAt hf hp).continuousAt.mul (ux_contDiffAt hf hp).continuousAt
  have hQ_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Q p := fun p hp =>
    (uFn_contDiffAt hf hp).continuousAt.mul (uy_contDiffAt hf hp).continuousAt
  have hPx_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Px p := fun p hp =>
    ((ux_contDiffAt hf hp).continuousAt.pow 2).add
      ((uFn_contDiffAt hf hp).continuousAt.mul (uxx_contDiffAt hf hp).continuousAt)
  have hQy_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt Qy p := fun p hp =>
    ((uy_contDiffAt hf hp).continuousAt.pow 2).add
      ((uFn_contDiffAt hf hp).continuousAt.mul (uyy_contDiffAt hf hp).continuousAt)
  have hPx_int := setIntegral_FD_Y_Px hY hP_cont hPx_cont
    (fun x y hy => by dsimp only [P]; rw [uFn_periodic hinv hy, ux_periodic hinv hy])
    (fun x y hy => by
      have h := (hasDerivAt_uFn_x' hf (x := x) hy).mul (hasDerivAt_ux_x hf (x := x) hy)
      exact h.congr_deriv (by dsimp only [Px]; ring))
  have hQy_int := setIntegral_FD_Y_Qy hY hQ_cont hQy_cont
    (fun x y hy => by
      have h := (hasDerivAt_uFn_y' hf (x := x) hy).mul (hasDerivAt_uy_y hf (x := x) hy)
      exact h.congr_deriv (by dsimp only [Qy]; ring))
  have hsum : ∫ p in FD_Y Y, (Px p + Qy p) = (∫ p in FD_Y Y, Px p) + ∫ p in FD_Y Y, Qy p :=
    integral_add (integrableOn_FD_Y_of_cont hPx_cont) (integrableOn_FD_Y_of_cont hQy_cont)
  have harc_zero : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((x / Real.sqrt (1 - x ^ 2)) * P (x, Real.sqrt (1 - x ^ 2)) +
        Q (x, Real.sqrt (1 - x ^ 2))) = 0 := by
    refine intervalIntegral_odd_zero fun x hx => ?_
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1mx
    obtain ⟨heven, hodd⟩ := unit_arc_odd_radial_deriv hf hinv hx
    have hsq_neg : Real.sqrt (1 - (-x) ^ 2) = Real.sqrt (1 - x ^ 2) := by ring_nf
    dsimp only [P, Q]
    rw [hsq_neg, heven]
    field_simp [hsq_pos.ne']
    have hfac : -(x * ux f (-x) (Real.sqrt (1 - x ^ 2))) +
        Real.sqrt (1 - x ^ 2) * uy f (-x) (Real.sqrt (1 - x ^ 2)) =
        -(x * ux f x (Real.sqrt (1 - x ^ 2)) +
          Real.sqrt (1 - x ^ 2) * uy f x (Real.sqrt (1 - x ^ 2))) := by linarith
    have hmul := congrArg (fun t => uFn f (x, Real.sqrt (1 - x ^ 2)) * t) hfac
    linarith
  have hcont1 : IntervalIntegrable (fun x : ℝ => (x / Real.sqrt (1 - x ^ 2)) * P (x, Real.sqrt (1 - x ^ 2)))
      volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => (x / Real.sqrt (1 - x ^ 2)) * P (x, Real.sqrt (1 - x ^ 2)))
        (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
        (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
      have h2 := ContinuousAt.comp (g := P) (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2)))
        (hP_cont _ hsq_pos) h1
      exact ((continuousAt_id.div ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousAt)
        hsq_pos.ne').mul h2).continuousWithinAt
    exact hc.intervalIntegrable
  have hcont2 : IntervalIntegrable (fun x : ℝ => Q (x, Real.sqrt (1 - x ^ 2)))
      volume (-1 / 2) (1 / 2) := by
    have hc : ContinuousOn (fun x : ℝ => Q (x, Real.sqrt (1 - x ^ 2)))
        (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have h1 : ContinuousAt (fun r : ℝ => (r, Real.sqrt (1 - r ^ 2))) x :=
        (continuous_id.prodMk ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousAt
      exact (ContinuousAt.comp (g := Q) (f := fun r : ℝ => (r, Real.sqrt (1 - r ^ 2)))
        (hQ_cont _ hsq_pos) h1).continuousWithinAt
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_add hcont1 hcont2] at harc_zero
  have hpde_int : ∫ p in FD_Y Y, (Px p + Qy p) =
      (∫ p in FD_Y Y, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2)) -
        eigenvalue * ∫ p in FD_Y Y, (uFn f p) ^ 2 / p.2 ^ 2 := by
    have hgrad_int : IntegrableOn (fun p : ℝ × ℝ => ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2)
        (FD_Y Y) volume :=
      integrableOn_FD_Y_of_cont fun p hp =>
        ((ux_contDiffAt hf hp).continuousAt.pow 2).add ((uy_contDiffAt hf hp).continuousAt.pow 2)
    have hu2_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) (FD_Y Y) volume :=
      integrableOn_FD_Y_of_cont fun p hp =>
        ((uFn_contDiffAt hf hp).continuousAt.pow 2).div (continuousAt_snd.pow 2) (pow_ne_zero 2 hp.ne')
    rw [← integral_const_mul, ← integral_sub hgrad_int (hu2_int.const_mul eigenvalue)]
    refine setIntegral_congr_fun (measurableSet_FD_Y Y) fun p hp => ?_
    have hp_pos : 0 < p.2 := (FD_Y_subset_FD Y hp).1
    have hpde := pde_uFn hf hlap (x := p.1) hp_pos
    dsimp only [Px, Qy]
    have hcalc : ux f p.1 p.2 ^ 2 + uFn f p * uxx f p.1 p.2 +
        (uy f p.1 p.2 ^ 2 + uFn f p * uyy f p.1 p.2) =
        ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2 + uFn f p * (uxx f p.1 p.2 + uyy f p.1 p.2) := by ring
    rw [hcalc, hpde]
    ring
  linarith

private lemma dirichlet_energy_le_eigenvalue_mul_L2 {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_pos : 0 < eigenvalue)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    {T : ℝ} (hT : 1 ≤ T) :
    ∫ p in FD_Y T, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2) ≤
      eigenvalue * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 := by
  by_contra hgt
  push Not at hgt
  set δ := (∫ p in FD_Y T, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2)) -
    eigenvalue * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hsq_FD : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume :=
    integrableOn_uFn_sq_FD hf_real hint
  have hderiv_ge : ∀ Y : ℝ, T ≤ Y →
      2 * δ ≤ 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uFn f (x, Y) * uy f x Y := by
    intro Y hTY
    have hY1 : 1 ≤ Y := le_trans hT hTY
    have hsub_TY : FD_Y T ⊆ FD_Y Y := by
      intro p hp; exact ⟨hp.1, hp.2.1, le_trans hp.2.2 hTY⟩
    have hgrad_mono : ∫ p in FD_Y T, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2) ≤
        ∫ p in FD_Y Y, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2) :=
      setIntegral_mono_set
        (integrableOn_FD_Y_of_cont fun p hp =>
          ((ux_contDiffAt hf hp).continuousAt.pow 2).add ((uy_contDiffAt hf hp).continuousAt.pow 2))
        (Filter.Eventually.of_forall fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
        hsub_TY.eventuallyLE
    have hu2_mono : ∫ p in FD_Y Y, (uFn f p) ^ 2 / p.2 ^ 2 ≤
        ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 :=
      setIntegral_mono_set hsq_FD
        (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
        (FD_Y_subset_FD Y).eventuallyLE
    have h_id2 := green_id2 hf hinv hlap hY1
    have hmul := mul_le_mul_of_nonneg_left hu2_mono hlam_pos.le
    linarith
  have hI_nonneg : ∀ y : ℝ, 0 ≤ energySlice f y := fun y =>
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hI_ge : ∀ Y : ℝ, T < Y → 2 * δ * (Y - T) ≤ energySlice f Y := by
    intro Y hTY
    have hcont : ContinuousOn (energySlice f) (Set.Icc T Y) := fun y hy =>
      (hasDerivAt_energySlice hf (by linarith [hy.1])).continuousAt.continuousWithinAt
    have hder : ∀ y ∈ Set.Ioo T Y,
        HasDerivAt (energySlice f) (2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), uFn f (x, y) * uy f x y) y :=
      fun y hy => hasDerivAt_energySlice hf (by linarith [hy.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (energySlice f) _ hTY hcont hder
    have hge := hderiv_ge c hc.1.le
    rw [hslope, le_div_iff₀ (sub_pos.mpr hTY)] at hge
    linarith [hI_nonneg T]
  set B := ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2
  set M : ℝ := 2 * T * Real.exp ((|B| + 1) / δ)
  have h2T_pos : 0 < 2 * T := by linarith
  have hM_gt : 2 * T < M := by
    have hexp : 1 < Real.exp ((|B| + 1) / δ) := Real.one_lt_exp_iff.mpr (by positivity)
    dsimp only [M]
    nlinarith
  have hlow_int : |B| + 1 ≤ ∫ y in (2 * T)..M, energySlice f y / y ^ 2 := by
    have hlog : ∫ y in (2 * T)..M, δ / y = |B| + 1 := by
      have hdiv : (fun y : ℝ => δ / y) = (fun y : ℝ => δ * y⁻¹) := by ext y; ring
      rw [hdiv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos h2T_pos (lt_trans h2T_pos hM_gt)]
      have hM_div : M / (2 * T) = Real.exp ((|B| + 1) / δ) := by
        dsimp only [M]; field_simp [h2T_pos.ne']
      rw [hM_div, Real.log_exp]
      field_simp [hδ.ne']
    rw [← hlog]
    have hcont_l : ContinuousOn (fun y : ℝ => δ / y) (Set.uIcc (2 * T) M) := by
      intro y hy
      rw [Set.uIcc_of_le hM_gt.le] at hy
      have hy_ne : y ≠ 0 := by linarith [hy.1]
      exact (continuousAt_const.div continuousAt_id hy_ne).continuousWithinAt
    have hcont_r : ContinuousOn (fun y : ℝ => energySlice f y / y ^ 2) (Set.uIcc (2 * T) M) := by
      intro y hy
      rw [Set.uIcc_of_le hM_gt.le] at hy
      have hy_pos : 0 < y := by linarith [hy.1]
      exact ((hasDerivAt_energySlice hf hy_pos).continuousAt.div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hy_pos.ne')).continuousWithinAt
    refine intervalIntegral.integral_mono_on hM_gt.le hcont_l.intervalIntegrable
      hcont_r.intervalIntegrable fun y hy => ?_
    have hy_pos : 0 < y := by linarith [hy.1]
    have hT_lt : T < y := by linarith [hy.1]
    have hge1 := hI_ge y hT_lt
    have hge2 : δ * y ≤ energySlice f y := by nlinarith [hy.1]
    have hdiv := div_le_div_of_nonneg_right hge2 (pow_pos hy_pos 2).le
    have hlhs : δ * y / y ^ 2 = δ / y := by field_simp [hy_pos.ne']
    linarith
  have hup_int : ∫ y in (2 * T)..M, energySlice f y / y ^ 2 ≤ B := by
    set R : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (2 * T) M
    have hR_sub : R ⊆ FD := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hy1 : 1 ≤ y := by linarith [hy.1]
      exact ⟨by linarith, by nlinarith [sq_nonneg x], abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hR_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) R volume :=
      hsq_FD.mono_set hR_sub
    have hle_B : ∫ p in R, (uFn f p) ^ 2 / p.2 ^ 2 ≤ B :=
      setIntegral_mono_set hsq_FD
        (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
        hR_sub.eventuallyLE
    have hR_prod : Integrable (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2)
        ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioc (2 * T) M))) := by
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hR_int
    have hfub : ∫ p in R, (uFn f p) ^ 2 / p.2 ^ 2 =
        ∫ y in Set.Ioc (2 * T) M, ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact MeasureTheory.integral_prod_symm _ hR_prod
    have heq : ∫ y in (2 * T)..M, energySlice f y / y ^ 2 =
        ∫ y in Set.Ioc (2 * T) M, ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 := by
      rw [intervalIntegral.integral_of_le hM_gt.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_div]
      rfl
    linarith
  have hB_le : B ≤ |B| := le_abs_self B
  linarith

/- Section 6: Step 5 -- Elementary 1D Periodic Poincare Inequality -/

private lemma periodic_integral_shift {h : ℝ → ℝ}
    (hper : ∀ x : ℝ, h (x + 1) = h x) (a : ℝ) :
    ∫ t in a..(a + 1), h t = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h t := by
  have hper' : Function.Periodic h 1 := hper
  have h1 := hper'.intervalIntegral_add_eq a (-1 / 2 : ℝ)
  have h2 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h2] at h1
  exact h1

private lemma periodic_poincare_1d {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g')
    (hg_per : ∀ x : ℝ, g (x + 1) = g x)
    (hg_mean : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x = 0) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x) ^ 2 ≤
      (2 / 9 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g' x) ^ 2 := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt
  have hg'_per : ∀ x : ℝ, g' (x + 1) = g' x := by
    intro x
    have h1 := (hg_deriv (x + 1)).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    have hfun : (g ∘ fun t : ℝ => id t + 1) = g := funext hg_per
    rw [hfun] at h1
    exact ((h1.congr_deriv (mul_one _)).unique (hg_deriv x))
  set E := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g' x) ^ 2
  have hE_nonneg : 0 ≤ E :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hdiff_bound : ∀ x : ℝ, ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      |g x - g (x + t)| ≤ Real.sqrt |t| * Real.sqrt E := by
    intro x t ht
    have hcs : ∀ a b : ℝ, a ≤ b →
        (∫ r in a..b, g' r) ^ 2 ≤ (b - a) * ∫ r in a..b, (g' r) ^ 2 := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · set M := (∫ r in a..b, g' r) / (b - a)
        have hnn : 0 ≤ ∫ r in a..b, (g' r - M) ^ 2 :=
          intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
        have h1 : (fun r : ℝ => (g' r - M) ^ 2) =
            (fun r : ℝ => (g' r) ^ 2 - (2 * M) * g' r + M ^ 2) := by ext r; ring
        have hi1 : IntervalIntegrable g' volume a b := hg'_cont.intervalIntegrable a b
        have hi2 : IntervalIntegrable (fun r => (g' r) ^ 2) volume a b :=
          (hg'_cont.pow 2).intervalIntegrable a b
        rw [h1, intervalIntegral.integral_add (hi2.sub (hi1.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi2 (hi1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
        have hba : 0 < b - a := sub_pos.mpr hlt
        have hM_mul : M * (b - a) = ∫ r in a..b, g' r := div_mul_cancel₀ _ hba.ne'
        have hmul := mul_nonneg hnn hba.le
        have halg : (((∫ r in a..b, g' r ^ 2) - 2 * M * ∫ r in a..b, g' r) + (b - a) * M ^ 2) * (b - a) =
            (b - a) * (∫ r in a..b, g' r ^ 2) - 2 * (M * (b - a)) * (∫ r in a..b, g' r) + (M * (b - a)) ^ 2 := by
          ring
        rw [halg, hM_mul] at hmul
        nlinarith
    have hint_le_E : ∀ a b : ℝ, a ≤ b → b ≤ a + 1 → ∫ r in a..b, (g' r) ^ 2 ≤ E := by
      intro a b hab hba1
      have hshift : ∫ t in a..(a + 1), (g' t) ^ 2 = E :=
        periodic_integral_shift (h := fun r => (g' r) ^ 2) (fun r => by rw [hg'_per r]) a
      have hsplit : (∫ r in a..b, (g' r) ^ 2) + ∫ r in b..(a + 1), (g' r) ^ 2 =
          ∫ r in a..(a + 1), (g' r) ^ 2 :=
        intervalIntegral.integral_add_adjacent_intervals
          ((hg'_cont.pow 2).intervalIntegrable a b)
          ((hg'_cont.pow 2).intervalIntegrable b (a + 1))
      have hrest : 0 ≤ ∫ r in b..(a + 1), (g' r) ^ 2 :=
        intervalIntegral.integral_nonneg hba1 fun _ _ => sq_nonneg _
      linarith
    have hsq : (g x - g (x + t)) ^ 2 ≤ |t| * E := by
      rcases le_or_gt 0 t with ht0 | ht0
      · have hftc : g (x + t) - g x = ∫ r in x..(x + t), g' r :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg_deriv r)
            (hg'_cont.intervalIntegrable x (x + t))).symm
        have h1 : (g x - g (x + t)) ^ 2 = (∫ r in x..(x + t), g' r) ^ 2 := by
          rw [← hftc]; ring
        rw [h1, abs_of_nonneg ht0]
        have hcs1 := hcs x (x + t) (by linarith)
        have hle1 := hint_le_E x (x + t) (by linarith) (by linarith [ht.2])
        have hdiff : x + t - x = t := by ring
        rw [hdiff] at hcs1
        nlinarith
      · have hftc : g x - g (x + t) = ∫ r in (x + t)..x, g' r :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg_deriv r)
            (hg'_cont.intervalIntegrable (x + t) x)).symm
        rw [hftc, abs_of_neg ht0]
        have hcs1 := hcs (x + t) x (by linarith)
        have hle1 := hint_le_E (x + t) x (by linarith) (by linarith [ht.1])
        have hdiff : x - (x + t) = -t := by ring
        rw [hdiff] at hcs1
        nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (abs_nonneg t)] at hsqrt
    exact hsqrt
  have hsqrt_int : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sqrt |t| = Real.sqrt 2 / 3 := by
    have hcont_sq : Continuous (fun t : ℝ => Real.sqrt |t|) := continuous_abs.sqrt
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-1 / 2) 0 (μ := volume))
      (hcont_sq.intervalIntegrable 0 (1 / 2) (μ := volume))).symm
    rw [hsplit]
    have hleft : ∫ t in (-1 / 2 : ℝ)..(0 : ℝ), Real.sqrt |t| =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.sqrt |t| := by
      have h := intervalIntegral.integral_comp_neg (a := -1 / 2) (b := 0) (fun t : ℝ => Real.sqrt |t|)
      simp only [abs_neg, neg_zero] at h
      have h1 : -(-1 / 2 : ℝ) = 1 / 2 := by norm_num
      rw [h1] at h
      exact h
    rw [hleft]
    have hpos_eq : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), Real.sqrt |t| =
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ (1 / 2 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [abs_of_nonneg ht.1, Real.sqrt_eq_rpow]
    rw [hpos_eq, integral_rpow (Or.inl (by norm_num))]
    rw [Real.zero_rpow (by norm_num), sub_zero]
    have hpow : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = Real.sqrt 2 / 4 := by
      have h1 : (1 / 2 : ℝ) + 1 = (1 : ℝ) + (1 / 2 : ℝ) := by ring
      rw [h1, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
        Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq2_ne]
      linarith
    rw [hpow]
    ring
  have hpt : ∀ x : ℝ, |g x| ≤ (Real.sqrt 2 / 3) * Real.sqrt E := by
    intro x
    have hshift0 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (x + t) = 0 := by
      have h1 := intervalIntegral.integral_comp_add_left g x (a := -1 / 2) (b := 1 / 2)
      have hlen : x + (1 / 2 : ℝ) = (x + (-1 / 2 : ℝ)) + 1 := by ring
      rw [h1, hlen, periodic_integral_shift hg_per (x + (-1 / 2)), hg_mean]
    have hgx : g x = ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x - g (x + t)) := by
      have hsub_i : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x - g (x + t)) =
          (∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g x) - ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (x + t) :=
        intervalIntegral.integral_sub intervalIntegrable_const
          ((hg_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      rw [hsub_i, hshift0, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hgx]
    calc |∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x - g (x + t))|
        ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |g x - g (x + t)| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      _ ≤ ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.sqrt |t| * Real.sqrt E := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((continuous_const.sub (hg_cont.comp (continuous_const.add continuous_id))).abs.intervalIntegrable _ _)
            ((continuous_abs.sqrt.mul continuous_const).intervalIntegrable _ _)
            fun t ht => hdiff_bound x t ht
      _ = (Real.sqrt 2 / 3) * Real.sqrt E := by
          rw [intervalIntegral.integral_mul_const, hsqrt_int]
  have hsq_pt : ∀ x : ℝ, (g x) ^ 2 ≤ (2 / 9 : ℝ) * E := by
    intro x
    have h1 := mul_self_le_mul_self (abs_nonneg (g x)) (hpt x)
    rw [← sq, sq_abs] at h1
    have h2 : (Real.sqrt 2 / 3 * Real.sqrt E) * (Real.sqrt 2 / 3 * Real.sqrt E) =
        (2 / 9 : ℝ) * E := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsqE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE_nonneg
      calc (Real.sqrt 2 / 3 * Real.sqrt E) * (Real.sqrt 2 / 3 * Real.sqrt E)
          = (Real.sqrt 2 * Real.sqrt 2) / 9 * (Real.sqrt E * Real.sqrt E) := by ring
        _ = (2 / 9 : ℝ) * E := by rw [hsq2, hsqE]
    linarith
  calc ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (g x) ^ 2
      ≤ ∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((2 / 9 : ℝ) * E) :=
        intervalIntegral.integral_mono_on (by norm_num)
          ((hg_cont.pow 2).intervalIntegrable _ _) intervalIntegrable_const
          fun x _ => hsq_pt x
    _ = (2 / 9 : ℝ) * E := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/- Section 7: Step 6 -- Conformal invariance, bottom-cap covering, and contradiction from c2 = 0 -/

private def prodFinTwoEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private noncomputable def conformalMap (m : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((m : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2), p.2 / (p.1 ^ 2 + p.2 ^ 2))

private noncomputable def conformalLinear (a b : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (a * v.1 + b * v.2, -b * v.1 + a * v.2)
      map_add' := fun u v => by ext <;> simp <;> ring
      map_smul' := fun r v => by ext <;> simp <;> ring }

private lemma conformalLinear_apply (a b : ℝ) (v : ℝ × ℝ) :
    conformalLinear a b v = (a * v.1 + b * v.2, -b * v.1 + a * v.2) := rfl

private lemma prodFinTwoEquiv_apply (p : ℝ × ℝ) (i : Fin 2) :
    prodFinTwoEquiv p i = ![p.1, p.2] i := rfl

private lemma det_conformalLinear (a b : ℝ) :
    (conformalLinear a b).det = a ^ 2 + b ^ 2 := by
  let b2 : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := Module.Basis.ofEquivFun prodFinTwoEquiv
  have hb0 : b2 0 = ((1 : ℝ), (0 : ℝ)) := by
    apply prodFinTwoEquiv.injective
    ext i
    change (b2.repr (b2 0)) i = prodFinTwoEquiv (1, 0) i
    rw [b2.repr_self, prodFinTwoEquiv_apply]
    fin_cases i <;> simp
  have hb1 : b2 1 = ((0 : ℝ), (1 : ℝ)) := by
    apply prodFinTwoEquiv.injective
    ext i
    change (b2.repr (b2 1)) i = prodFinTwoEquiv (0, 1) i
    rw [b2.repr_self, prodFinTwoEquiv_apply]
    fin_cases i <;> simp
  change LinearMap.det (conformalLinear a b).toLinearMap = a ^ 2 + b ^ 2
  rw [← LinearMap.det_toMatrix b2]
  have hmat : LinearMap.toMatrix b2 b2 (conformalLinear a b).toLinearMap = !![a, b; -b, a] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change prodFinTwoEquiv (conformalLinear a b (b2 j)) i = !![a, b; -b, a] i j
    fin_cases j
    · change prodFinTwoEquiv (conformalLinear a b (b2 0)) i = !![a, b; -b, a] i 0
      rw [hb0, conformalLinear_apply, prodFinTwoEquiv_apply]
      fin_cases i <;> simp
    · change prodFinTwoEquiv (conformalLinear a b (b2 1)) i = !![a, b; -b, a] i 1
      rw [hb1, conformalLinear_apply, prodFinTwoEquiv_apply]
      fin_cases i <;> simp
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma hasFDerivAt_conformalMap (m : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    let r2 := p.1 ^ 2 + p.2 ^ 2
    HasFDerivAt (conformalMap m)
      (conformalLinear ((p.1 ^ 2 - p.2 ^ 2) / r2 ^ 2) (2 * p.1 * p.2 / r2 ^ 2)) p := by
  intro r2
  have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hr_deriv : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 := hf1.pow 2
    have h2 := hf2.pow 2
    refine (h1.add h2).congr_fderiv ?_
    ext <;> simp
  have hinv_r : HasFDerivAt (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2)⁻¹)
      ((-(r2 ^ 2)⁻¹) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have h1 : HasFDerivAt (fun t : ℝ => t⁻¹)
        ((-(r2 ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℝ) r2 := by
      have hd := (hasDerivAt_inv hr2_ne).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext; simp
    have hcomp := h1.comp p hr_deriv
    refine hcomp.congr_fderiv ?_
    ext <;> simp <;> ring
  have hcoord1 : HasFDerivAt (fun q : ℝ × ℝ => (m : ℝ) - q.1 / (q.1 ^ 2 + q.2 ^ 2))
      (((p.1 ^ 2 - p.2 ^ 2) / r2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.1 * p.2 / r2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ => q.1 / (q.1 ^ 2 + q.2 ^ 2))
        (p.1 • ((-(r2 ^ 2)⁻¹) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          r2⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hf1.mul hinv_r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => div_eq_mul_inv q.1 (q.1 ^ 2 + q.2 ^ 2))
    have hsub := (hasFDerivAt_const (m : ℝ) p).sub hdiv
    refine hsub.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [sub_apply, zero_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp only [r2]; field_simp [hr2_ne]; ring
  have hcoord2 : HasFDerivAt (fun q : ℝ × ℝ => q.2 / (q.1 ^ 2 + q.2 ^ 2))
      ((-(2 * p.1 * p.2 / r2 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p.1 ^ 2 - p.2 ^ 2) / r2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hdiv : HasFDerivAt (fun q : ℝ × ℝ => q.2 / (q.1 ^ 2 + q.2 ^ 2))
        (p.2 • ((-(r2 ^ 2)⁻¹) • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          r2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (hf2.mul hinv_r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => div_eq_mul_inv q.2 (q.1 ^ 2 + q.2 ^ 2))
    refine hdiv.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    dsimp only [r2]; field_simp [hr2_ne]; ring
  refine (hcoord1.prodMk hcoord2).congr_fderiv ?_
  ext <;> simp [conformalLinear_apply]

private lemma conformalMap_injOn (m : ℤ) :
    Set.InjOn (conformalMap m) {p : ℝ × ℝ | 0 < p.2} := by
  rintro ⟨x1, y1⟩ hy1 ⟨x2, y2⟩ hy2 heq
  have hy1' : 0 < y1 := hy1
  have hy2' : 0 < y2 := hy2
  have hr1 : 0 < x1 ^ 2 + y1 ^ 2 := by positivity
  have hr2 : 0 < x2 ^ 2 + y2 ^ 2 := by positivity
  have h1 : -x1 / (x1 ^ 2 + y1 ^ 2) = -x2 / (x2 ^ 2 + y2 ^ 2) := by
    have hfst : (m : ℝ) - x1 / (x1 ^ 2 + y1 ^ 2) = (m : ℝ) - x2 / (x2 ^ 2 + y2 ^ 2) :=
      (Prod.ext_iff.mp heq).1
    rw [neg_div, neg_div]
    linarith
  have h2 : y1 / (x1 ^ 2 + y1 ^ 2) = y2 / (x2 ^ 2 + y2 ^ 2) := (Prod.ext_iff.mp heq).2
  have hnorm : (-x1 / (x1 ^ 2 + y1 ^ 2)) ^ 2 + (y1 / (x1 ^ 2 + y1 ^ 2)) ^ 2 =
      (-x2 / (x2 ^ 2 + y2 ^ 2)) ^ 2 + (y2 / (x2 ^ 2 + y2 ^ 2)) ^ 2 := by rw [h1, h2]
  have hn1 : (-x1 / (x1 ^ 2 + y1 ^ 2)) ^ 2 + (y1 / (x1 ^ 2 + y1 ^ 2)) ^ 2 =
      1 / (x1 ^ 2 + y1 ^ 2) := by field_simp [hr1.ne']
  have hn2 : (-x2 / (x2 ^ 2 + y2 ^ 2)) ^ 2 + (y2 / (x2 ^ 2 + y2 ^ 2)) ^ 2 =
      1 / (x2 ^ 2 + y2 ^ 2) := by field_simp [hr2.ne']
  rw [hn1, hn2] at hnorm
  have hreq : x1 ^ 2 + y1 ^ 2 = x2 ^ 2 + y2 ^ 2 :=
    inv_injective (by simpa [one_div] using hnorm)
  rw [hreq] at h1 h2
  have hx : x1 = x2 := by
    have := (div_left_inj' hr2.ne').mp h1; linarith
  have hy : y1 = y2 := (div_left_inj' hr2.ne').mp h2
  exact Prod.ext hx hy

private lemma grad_sq_conformal_pointwise {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (m : ℤ) {p : ℝ × ℝ} (hp : 0 < p.2) :
    let r2 := p.1 ^ 2 + p.2 ^ 2
    ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2 =
      |(conformalLinear ((p.1 ^ 2 - p.2 ^ 2) / r2 ^ 2) (2 * p.1 * p.2 / r2 ^ 2)).det| *
        (ux f (conformalMap m p).1 (conformalMap m p).2 ^ 2 +
          uy f (conformalMap m p).1 (conformalMap m p).2 ^ 2) := by
  intro r2
  have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
  have hq2 : 0 < (conformalMap m p).2 := div_pos hp hr2_pos
  have heq : (fun q : ℝ × ℝ => uFn f (conformalMap m q)) =ᶠ[𝓝 p] uFn f := by
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact uFn_TmS_inv hinv m hq
  set a := (p.1 ^ 2 - p.2 ^ 2) / r2 ^ 2
  set b := 2 * p.1 * p.2 / r2 ^ 2
  have hfd_u : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) p) p :=
    ((uFn_contDiffAt hf hp).differentiableAt (by simp)).hasFDerivAt
  have hfd_uq : HasFDerivAt (uFn f) (fderiv ℝ (uFn f) (conformalMap m p)) (conformalMap m p) :=
    ((uFn_contDiffAt hf hq2).differentiableAt (by simp)).hasFDerivAt
  have hcomp := (hfd_uq.comp p (hasFDerivAt_conformalMap m hp)).congr_of_eventuallyEq heq.symm
  have huniq := hfd_u.unique hcomp
  have hux : ux f p.1 p.2 = a * ux f (conformalMap m p).1 (conformalMap m p).2 -
      b * uy f (conformalMap m p).1 (conformalMap m p).2 := by
    rw [ux_eq_fderiv hf hp, huniq, ContinuousLinearMap.comp_apply, conformalLinear_apply]
    have harg : ((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 1 +
        2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 0,
        -(2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2) * 1 +
        (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 0) =
        a • ((1 : ℝ), (0 : ℝ)) + (-b) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [a, b, r2]
    rw [harg, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← ux_eq_fderiv hf hq2, ← uy_eq_fderiv hf hq2]
    ring
  have huy : uy f p.1 p.2 = b * ux f (conformalMap m p).1 (conformalMap m p).2 +
      a * uy f (conformalMap m p).1 (conformalMap m p).2 := by
    rw [uy_eq_fderiv hf hp, huniq, ContinuousLinearMap.comp_apply, conformalLinear_apply]
    have harg : ((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 0 +
        2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 1,
        -(2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2) * 0 +
        (p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2 * 1) =
        b • ((1 : ℝ), (0 : ℝ)) + a • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [a, b, r2]
    rw [harg, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← ux_eq_fderiv hf hq2, ← uy_eq_fderiv hf hq2]
  rw [det_conformalLinear, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), hux, huy]
  ring

private lemma volume_prod_isAddHaarMeasure :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [← Complex.volume_preserving_equiv_real_prod.map_eq]
  exact Complex.equivRealProdCLM.toAddEquiv.isAddHaarMeasure_map volume
    Complex.equivRealProdCLM.continuous Complex.equivRealProdCLM.symm.continuous

private lemma grad_sq_cap_le {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) :
    let Cap : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      Real.sqrt 3 / 2 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
    ∫ p in Cap, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2) ≤
      3 * ∫ p in FD_Y 2, (ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_isAddHaarMeasure
  intro Cap
  set g : ℝ × ℝ → ℝ := fun p => ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2
  have hg_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt g p := fun p hp =>
    ((ux_contDiffAt hf hp).continuousAt.pow 2).add ((uy_contDiffAt hf hp).continuousAt.pow 2)
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCap_meas : MeasurableSet Cap := by
    refine (measurableSet_Icc.preimage measurable_fst).inter ?_
    refine (measurableSet_le measurable_const measurable_snd).inter ?_
    exact measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const
  have hCap_sub_R1 : Cap ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hlt⟩
    refine ⟨hx, hy, ?_⟩
    have : y ^ 2 < 1 := by nlinarith [sq_nonneg x]
    nlinarith
  have hg_Cap : IntegrableOn g Cap volume := by
    have hcomp : IsCompact (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn g (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1) :=
      fun p hp => (hg_cont p (lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1)).continuousWithinAt
    exact (hcont.integrableOn_compact hcomp).mono_set hCap_sub_R1
  let C0 : Set (ℝ × ℝ) := {p ∈ Cap | |-p.1 / (p.1 ^ 2 + p.2 ^ 2)| ≤ 1 / 2}
  let Cp : Set (ℝ × ℝ) := {p ∈ Cap | 1 / 2 < -p.1 / (p.1 ^ 2 + p.2 ^ 2)}
  let Cm : Set (ℝ × ℝ) := {p ∈ Cap | -p.1 / (p.1 ^ 2 + p.2 ^ 2) < -1 / 2}
  have hmeas_x' : Measurable (fun p : ℝ × ℝ => -p.1 / (p.1 ^ 2 + p.2 ^ 2)) :=
    measurable_fst.neg.div ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hC0_m : MeasurableSet C0 :=
    hCap_meas.inter (measurableSet_le (continuous_abs.measurable.comp hmeas_x') measurable_const)
  have hCp_m : MeasurableSet Cp :=
    hCap_meas.inter (measurableSet_lt measurable_const hmeas_x')
  have hCm_m : MeasurableSet Cm :=
    hCap_meas.inter (measurableSet_lt hmeas_x' measurable_const)
  have hCap_eq : Cap = C0 ∪ (Cp ∪ Cm) := by
    ext p
    simp only [C0, Cp, Cm, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      rcases le_or_gt |-p.1 / (p.1 ^ 2 + p.2 ^ 2)| (1 / 2) with h0 | hgt
      · exact Or.inl ⟨hp, h0⟩
      · rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inr (Or.inl ⟨hp, hpos⟩)
        · exact Or.inr (Or.inr ⟨hp, by linarith⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hpiece : ∀ (m : ℤ) (S : Set (ℝ × ℝ)), MeasurableSet S → S ⊆ Cap →
      conformalMap m '' S ⊆ FD_Y 2 →
      ∫ p in S, g p ≤ ∫ p in FD_Y 2, g p := by
    intro m S hS hSCap himg
    have hS_pos : S ⊆ {p : ℝ × ℝ | 0 < p.2} := fun p hp =>
      lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) (hSCap hp).2.1
    have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (f := conformalMap m)
      (f' := fun p => conformalLinear ((p.1 ^ 2 - p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) ^ 2)
        (2 * p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2))
      (fun p hp => (hasFDerivAt_conformalMap m (hS_pos hp)).hasFDerivWithinAt)
      ((conformalMap_injOn m).mono hS_pos) g
    have heq : ∫ p in S, g p = ∫ p in conformalMap m '' S, g p := by
      rw [hjac]
      refine setIntegral_congr_fun hS fun p hp => ?_
      rw [smul_eq_mul]
      exact grad_sq_conformal_pointwise hf hinv m (hS_pos hp)
    rw [heq]
    exact setIntegral_mono_set (integrableOn_FD_Y_of_cont hg_cont)
      (Filter.Eventually.of_forall hg_nn) himg.eventuallyLE
  have hcap_r2 : ∀ p ∈ Cap, 3 / 4 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ p.2 ≤ 1 := by
    intro p hp
    have hy2 : 3 / 4 ≤ p.2 ^ 2 := by
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hp.2.1, Real.sqrt_nonneg 3]
    have hlt := hp.2.2
    refine ⟨by nlinarith [sq_nonneg p.1], hlt, by nlinarith [sq_nonneg p.1]⟩
  have himg0 : conformalMap 0 '' C0 ⊆ FD_Y 2 := by
    rintro _ ⟨p, ⟨hp, hx0⟩, rfl⟩
    obtain ⟨hr_lo, hr_hi, hy_le⟩ := hcap_r2 p hp
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by linarith
    have hy_pos : 0 < p.2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1
    rw [FD_Y_eq_FD_inter]
    dsimp only [conformalMap]
    have h0 : ((0 : ℤ) : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2) = -p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
      simp [neg_div]
    rw [h0]
    refine ⟨⟨div_pos hy_pos hr_pos, ?_, hx0⟩, ?_⟩
    · have hnorm : (-p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 + (p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 =
          1 / (p.1 ^ 2 + p.2 ^ 2) := by field_simp [hr_pos.ne']
      rw [hnorm, one_le_div hr_pos]
      exact hr_hi.le
    · change p.2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 2
      rw [div_le_iff₀ hr_pos]; linarith
  have himgp : conformalMap (-1) '' Cp ⊆ FD_Y 2 := by
    rintro _ ⟨p, ⟨hp, hxp⟩, rfl⟩
    obtain ⟨hr_lo, hr_hi, hy_le⟩ := hcap_r2 p hp
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by linarith
    have hy_pos : 0 < p.2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1
    rw [FD_Y_eq_FD_inter]
    dsimp only [conformalMap]
    have hbound_x' : -p.1 / (p.1 ^ 2 + p.2 ^ 2) ≤ 2 / 3 := by
      rw [div_le_iff₀ hr_pos]
      linarith [hp.1.1]
    have hx_abs : |((-1 : ℤ) : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2)| ≤ 1 / 2 := by
      push_cast
      have h1 : -1 - p.1 / (p.1 ^ 2 + p.2 ^ 2) = -p.1 / (p.1 ^ 2 + p.2 ^ 2) - 1 := by ring
      rw [h1, abs_le]
      constructor <;> linarith
    refine ⟨⟨div_pos hy_pos hr_pos, ?_, hx_abs⟩, ?_⟩
    · have hnorm : (((-1 : ℤ) : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
          (p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 =
          ((p.1 + 1) ^ 2 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) := by
        push_cast; field_simp [hr_pos.ne']; ring
      rw [hnorm, one_le_div hr_pos]
      have hx1 : (1 / 2 : ℝ) ≤ p.1 + 1 := by linarith [hp.1.1]
      have hy2 : 3 / 4 ≤ p.2 ^ 2 := by
        have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [hp.2.1, Real.sqrt_nonneg 3]
      nlinarith
    · change p.2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 2
      rw [div_le_iff₀ hr_pos]; linarith
  have himgm : conformalMap 1 '' Cm ⊆ FD_Y 2 := by
    rintro _ ⟨p, ⟨hp, hxm⟩, rfl⟩
    obtain ⟨hr_lo, hr_hi, hy_le⟩ := hcap_r2 p hp
    have hr_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by linarith
    have hy_pos : 0 < p.2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1
    rw [FD_Y_eq_FD_inter]
    dsimp only [conformalMap]
    have hbound_x' : -2 / 3 ≤ -p.1 / (p.1 ^ 2 + p.2 ^ 2) := by
      rw [le_div_iff₀ hr_pos]
      linarith [hp.1.2]
    have hx_abs : |((1 : ℤ) : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2)| ≤ 1 / 2 := by
      push_cast
      have h1 : 1 - p.1 / (p.1 ^ 2 + p.2 ^ 2) = -p.1 / (p.1 ^ 2 + p.2 ^ 2) + 1 := by ring
      rw [h1, abs_le]
      constructor <;> linarith
    refine ⟨⟨div_pos hy_pos hr_pos, ?_, hx_abs⟩, ?_⟩
    · have hnorm : (((1 : ℤ) : ℝ) - p.1 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
          (p.2 / (p.1 ^ 2 + p.2 ^ 2)) ^ 2 =
          ((p.1 - 1) ^ 2 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2) := by
        push_cast; field_simp [hr_pos.ne']; ring
      rw [hnorm, one_le_div hr_pos]
      have hx1 : p.1 - 1 ≤ -1 / 2 := by linarith [hp.1.2]
      have hy2 : 3 / 4 ≤ p.2 ^ 2 := by
        have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [hp.2.1, Real.sqrt_nonneg 3]
      nlinarith
    · change p.2 / (p.1 ^ 2 + p.2 ^ 2) ≤ 2
      rw [div_le_iff₀ hr_pos]; linarith
  have hdisj1 : Disjoint C0 (Cp ∪ Cm) := by
    rw [Set.disjoint_left]
    rintro p ⟨_, h0⟩ (⟨_, hp⟩ | ⟨_, hm⟩)
    · linarith [(abs_le.mp h0).2]
    · linarith [(abs_le.mp h0).1]
  have hdisj2 : Disjoint Cp Cm := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hp⟩ ⟨_, hm⟩; linarith
  have hC0_int : IntegrableOn g C0 volume := hg_Cap.mono_set (fun _ h => h.1)
  have hCp_int : IntegrableOn g Cp volume := hg_Cap.mono_set (fun _ h => h.1)
  have hCm_int : IntegrableOn g Cm volume := hg_Cap.mono_set (fun _ h => h.1)
  rw [hCap_eq, setIntegral_union hdisj1 (hCp_m.union hCm_m) hC0_int (hCp_int.union hCm_int),
    setIntegral_union hdisj2 hCm_m hCp_int hCm_int]
  have hb0 := hpiece 0 C0 hC0_m (fun _ h => h.1) himg0
  have hbp := hpiece (-1) Cp hCp_m (fun _ h => h.1) himgp
  have hbm := hpiece 1 Cm hCm_m (fun _ h => h.1) himgm
  linarith

private lemma L2_FD_pos {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hne0 : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd) :
    0 < ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 := by
  obtain ⟨z0, hz0⟩ := hne0
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z0
  set w := g • z0
  have hw_fd : toProd w ∈ FD := by rwa [← Set.mem_preimage, preimage_FD_eq_fd]
  have hw_ne : uFn f (toProd w) ≠ 0 := by
    intro heq
    apply hz0
    rw [← hinv g z0]
    apply Complex.ext
    · exact heq
    · exact hf_real (w : ℂ) w.im_pos
  have hval_pos : 0 < (uFn f (toProd w)) ^ 2 / (toProd w).2 ^ 2 :=
    div_pos (sq_pos_of_ne_zero hw_ne) (pow_pos hw_fd.1 2)
  have hcont_at : ContinuousAt (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) (toProd w) :=
    ((uFn_contDiffAt hf hw_fd.1).continuousAt.pow 2).div
      (continuousAt_snd.pow 2) (pow_ne_zero 2 hw_fd.1.ne')
  set c := ((uFn f (toProd w)) ^ 2 / (toProd w).2 ^ 2) / 2
  have hc_pos : 0 < c := half_pos hval_pos
  have hnhds : ∀ᶠ p in 𝓝 (toProd w), c < (uFn f p) ^ 2 / p.2 ^ 2 :=
    hcont_at.eventually (Ioi_mem_nhds (by change c < (uFn f (toProd w)) ^ 2 / (toProd w).2 ^ 2; dsimp only [c]; linarith))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  set ε : ℝ := min (δ / 8) (1 / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt : 2 * ε < δ / 2 := by
    have : ε ≤ δ / 8 := min_le_left _ _
    linarith
  set x0 := (toProd w).1
  set y0 := (toProd w).2
  set ax := if x0 ≤ 0 then x0 else x0 - ε
  set bx := if x0 ≤ 0 then x0 + ε else x0
  set Box : Set (ℝ × ℝ) := Set.Icc ax bx ×ˢ Set.Icc (y0 + ε) (y0 + 2 * ε)
  have hBox_sub_FD : Box ⊆ FD := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy_gt : y0 < y := by linarith [hy.1]
    have hab_w := abs_le.mp hw_fd.2.2
    have hx_bounds : ax ≤ x ∧ x ≤ bx := hx
    have hab_x : |x| ≤ 1 / 2 := by
      rw [abs_le]
      dsimp only [ax, bx] at hx_bounds
      split_ifs at hx_bounds with hle
      · constructor <;> linarith [hx_bounds.1, hx_bounds.2, hab_w.1, hab_w.2]
      · constructor <;> linarith [hx_bounds.1, hx_bounds.2, hab_w.1, hab_w.2]
    have hnorm : 1 ≤ x ^ 2 + y ^ 2 := by
      have hx_close : |x - x0| ≤ ε := by
        rw [abs_le]
        dsimp only [ax, bx] at hx_bounds
        split_ifs at hx_bounds with hle
        · constructor <;> linarith [hx_bounds.1, hx_bounds.2]
        · constructor <;> linarith [hx_bounds.1, hx_bounds.2]
      have hx_diff : x0 ^ 2 - x ^ 2 ≤ ε := by
        have h1 : x0 ^ 2 - x ^ 2 = (x0 - x) * (x0 + x) := by ring
        have h2 : |x0 - x| ≤ ε := by rwa [abs_sub_comm]
        have h3 : |x0 + x| ≤ 1 := by
          calc |x0 + x| ≤ |x0| + |x| := abs_add_le x0 x
            _ ≤ 1 / 2 + 1 / 2 := add_le_add hw_fd.2.2 hab_x
            _ = 1 := by norm_num
        have h4 : |(x0 - x) * (x0 + x)| ≤ ε * 1 := by
          rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hε_pos.le
        linarith [le_abs_self ((x0 - x) * (x0 + x))]
      have hy_ge32 : Real.sqrt 3 / 2 ≤ y0 := FD_im_ge hw_fd
      have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hy_diff : ε ≤ y ^ 2 - y0 ^ 2 := by
        have h1 : y - y0 ≥ ε := by linarith [hy.1]
        have h2 : y + y0 ≥ 2 * y0 := by linarith [hy.1]
        have h3 : 2 * y0 ≥ Real.sqrt 3 := by linarith
        nlinarith
      linarith [hw_fd.2.1]
    exact ⟨lt_trans hw_fd.1 hy_gt, hnorm, hab_x⟩
  have hBox_ball : ∀ p ∈ Box, c < (uFn f p) ^ 2 / p.2 ^ 2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply hball
    rw [Prod.dist_eq, max_lt_iff]
    have hx_bounds : ax ≤ x ∧ x ≤ bx := hx
    constructor
    · rw [Real.dist_eq]
      have hx_close : |x - x0| ≤ ε := by
        rw [abs_le]
        dsimp only [ax, bx] at hx_bounds
        split_ifs at hx_bounds with hle
        · constructor <;> linarith [hx_bounds.1, hx_bounds.2]
        · constructor <;> linarith [hx_bounds.1, hx_bounds.2]
      linarith
    · rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]
      linarith [hy.2]
  have hsq_FD : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume :=
    integrableOn_uFn_sq_FD hf_real hint
  have hBox_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) Box volume :=
    hsq_FD.mono_set hBox_sub_FD
  have hle1 : ∫ p in Box, (uFn f p) ^ 2 / p.2 ^ 2 ≤ ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 :=
    setIntegral_mono_set hsq_FD
      (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
      hBox_sub_FD.eventuallyLE
  have hle2 : ∫ _ in Box, c ≤ ∫ p in Box, (uFn f p) ^ 2 / p.2 ^ 2 :=
    setIntegral_mono_on (integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top (measure_Icc_lt_top (μ := (volume : Measure ℝ)))
        (measure_Icc_lt_top (μ := (volume : Measure ℝ)))).ne))
      hBox_int (measurableSet_Icc.prod measurableSet_Icc) fun p hp => (hBox_ball p hp).le
  have hBox_vol : ∫ _ in Box, c = c * ε ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    have hbx : bx - ax = ε := by dsimp only [ax, bx]; split_ifs <;> ring
    have hby : (y0 + 2 * ε) - (y0 + ε) = ε := by ring
    rw [hbx, hby, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le]
    ring
  have hpos : 0 < c * ε ^ 2 := by positivity
  linarith

private lemma contradiction_of_c2_zero {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_pos : 0 < eigenvalue) (hlam_lt : eigenvalue < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hne0 : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ))
    (ha0_zero : ∀ y : ℝ, 0 < y → a0 f y = 0) :
    False := by
  have hsq_FD : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume :=
    integrableOn_uFn_sq_FD hf_real hint
  set g : ℝ × ℝ → ℝ := fun p => ux f p.1 p.2 ^ 2 + uy f p.1 p.2 ^ 2
  have hg_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt g p := fun p hp =>
    ((ux_contDiffAt hf hp).continuousAt.pow 2).add ((uy_contDiffAt hf hp).continuousAt.pow 2)
  have hstep : ∀ Y : ℝ, 2 ≤ Y →
      (27 / 8 : ℝ) * ∫ p in FD_Y Y, (uFn f p) ^ 2 / p.2 ^ 2 ≤
        4 * eigenvalue * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 := by
    intro Y hY2
    have hY1 : 1 ≤ Y := by linarith
    set R_Y : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y
    have hR_comp : IsCompact R_Y := isCompact_Icc.prod isCompact_Icc
    have hg_R : IntegrableOn g R_Y volume := by
      have hc : ContinuousOn g R_Y := fun p hp =>
        (hg_cont p (lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1)).continuousWithinAt
      exact hc.integrableOn_compact hR_comp
    have hu2_R : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) R_Y volume := by
      have hc : ContinuousOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) R_Y := fun p hp => by
        have hy : 0 < p.2 := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hp.2.1
        exact (((uFn_contDiffAt hf hy).continuousAt.pow 2).div
          (continuousAt_snd.pow 2) (pow_ne_zero 2 hy.ne')).continuousWithinAt
      exact hc.integrableOn_compact hR_comp
    have hpoinc_1 : ∫ p in FD_Y Y, (uFn f p) ^ 2 / p.2 ^ 2 ≤
        ∫ p in R_Y, (uFn f p) ^ 2 / p.2 ^ 2 :=
      setIntegral_mono_set hu2_R
        (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
        (FD_Y_subset_rect Y).eventuallyLE
    have hpoinc_2 : (27 / 8 : ℝ) * ∫ p in R_Y, (uFn f p) ^ 2 / p.2 ^ 2 ≤ ∫ p in R_Y, g p := by
      have hu2_prod : Integrable (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2)
          ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
            (volume.restrict (Set.Icc (Real.sqrt 3 / 2) Y))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hu2_R
      have hg_prod : Integrable g
          ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
            (volume.restrict (Set.Icc (Real.sqrt 3 / 2) Y))) := by
        rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_R
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        MeasureTheory.integral_prod_symm _ hu2_prod,
        MeasureTheory.integral_prod_symm _ hg_prod,
        ← integral_const_mul]
      refine setIntegral_mono_on (hu2_prod.integral_prod_right.const_mul _)
        hg_prod.integral_prod_right measurableSet_Icc fun y hy => ?_
      have hy_pos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hy.1
      have hy2_ge : 3 / 4 ≤ y ^ 2 := by
        have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [hy.1, Real.sqrt_nonneg 3]
      have hpoinc_y := periodic_poincare_1d (g := fun x => uFn f (x, y)) (g' := fun x => ux f x y)
        (fun x => hasDerivAt_uFn_x' hf (x := x) hy_pos)
        (continuous_iff_continuousAt.mpr fun x => by
          have h1 : ContinuousAt (fun r : ℝ => (r, y)) x :=
            (continuous_id.prodMk continuous_const).continuousAt
          exact ContinuousAt.comp (g := fun p : ℝ × ℝ => ux f p.1 p.2) (f := fun r : ℝ => (r, y))
            (ux_contDiffAt hf hy_pos).continuousAt h1)
        (fun x => uFn_periodic hinv (x := x) hy_pos)
        (ha0_zero y hy_pos)
      have hL : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (uFn f (x, y)) ^ 2 / y ^ 2 =
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2) / y ^ 2 := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_div]
      have hR : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ux f x y ^ 2 ≤
          ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), g (x, y) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun x _ => by
          dsimp only [g]; linarith [sq_nonneg (uy f x y)]
        · have hc : Continuous (fun x : ℝ => ux f x y ^ 2) :=
            continuous_iff_continuousAt.mpr fun x =>
              (ContinuousAt.comp (g := fun p : ℝ × ℝ => ux f p.1 p.2) (f := fun r : ℝ => (r, y))
                (ux_contDiffAt hf hy_pos).continuousAt
                (continuous_id.prodMk continuous_const).continuousAt).pow 2
          exact hc.intervalIntegrable _ _
        · have hc : Continuous (fun x : ℝ => g (x, y)) :=
            continuous_iff_continuousAt.mpr fun x =>
              ContinuousAt.comp (g := g) (f := fun r : ℝ => (r, y)) (hg_cont (x, y) hy_pos)
                (continuous_id.prodMk continuous_const).continuousAt
          exact hc.intervalIntegrable _ _
      rw [hL]
      have hdiv_le : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2) / y ^ 2 ≤
          (4 / 3 : ℝ) * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2 := by
        have hnn : 0 ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (uFn f (x, y)) ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        rw [div_le_iff₀ (pow_pos hy_pos 2)]
        nlinarith
      linarith
    set Cap : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      Real.sqrt 3 / 2 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}
    have hR_split : R_Y = FD_Y Y ∪ Cap := by
      ext ⟨x, y⟩
      simp only [R_Y, FD_Y, Cap, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, hy1, hy2⟩
        rcases le_or_gt 1 (x ^ 2 + y ^ 2) with hge | hlt
        · left
          have hy_pos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < Real.sqrt 3 / 2) hy1
          exact ⟨hx, (Real.sqrt_le_left hy_pos.le).mpr (by linarith), hy2⟩
        · right
          exact ⟨hx, hy1, hlt⟩
      · rintro (⟨hx, hlo, hy2⟩ | ⟨hx, hy1, hlt⟩)
        · have hxsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
          have hsq3 : Real.sqrt 3 / 2 ≤ Real.sqrt (1 - x ^ 2) := by
            have h3 : (Real.sqrt 3 / 2) ^ 2 ≤ 1 - x ^ 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
            exact (Real.le_sqrt (by positivity) (by linarith)).mpr h3
          exact ⟨hx, le_trans hsq3 hlo, hy2⟩
        · have : y ≤ 1 := by nlinarith [sq_nonneg x]
          exact ⟨hx, hy1, by linarith⟩
    have hdisj : Disjoint (FD_Y Y) Cap := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rw [FD_Y_eq_FD_inter] at h1
      linarith [h1.1.2.1, h2.2.2]
    have hCap_meas : MeasurableSet Cap :=
      (measurableSet_Icc.preimage measurable_fst).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const))
    have hR_int_eq : ∫ p in R_Y, g p = (∫ p in FD_Y Y, g p) + ∫ p in Cap, g p := by
      rw [hR_split]
      exact setIntegral_union hdisj hCap_meas
        (hg_R.mono_set (by rw [hR_split]; exact Set.subset_union_left))
        (hg_R.mono_set (by rw [hR_split]; exact Set.subset_union_right))
    have hcap_le : ∫ p in Cap, g p ≤ 3 * ∫ p in FD_Y 2, g p := grad_sq_cap_le hf hinv
    have hsub_2Y : FD_Y 2 ⊆ FD_Y Y := fun p hp => ⟨hp.1, hp.2.1, le_trans hp.2.2 hY2⟩
    have hFD2_le : ∫ p in FD_Y 2, g p ≤ ∫ p in FD_Y Y, g p :=
      setIntegral_mono_set (integrableOn_FD_Y_of_cont hg_cont)
        (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        hsub_2Y.eventuallyLE
    have hdir : ∫ p in FD_Y Y, g p ≤ eigenvalue * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 :=
      dirichlet_energy_le_eigenvalue_mul_L2 hlam_pos hf hf_real hinv hint hlap hY1
    linarith
  have htend : Tendsto (fun n : ℕ => ∫ p in FD_Y ((n : ℝ) + 2), (uFn f p) ^ 2 / p.2 ^ 2)
      atTop (𝓝 (∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2)) := by
    have hrew : ∀ n : ℕ, ∫ p in FD_Y ((n : ℝ) + 2), (uFn f p) ^ 2 / p.2 ^ 2 =
        ∫ p in FD, Set.indicator (FD_Y ((n : ℝ) + 2)) (fun q => (uFn f q) ^ 2 / q.2 ^ 2) p := by
      intro n
      rw [setIntegral_indicator (measurableSet_FD_Y _), Set.inter_eq_right.mpr (FD_Y_subset_FD _)]
    simp_rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun p : ℝ × ℝ => ‖(uFn f p) ^ 2 / p.2 ^ 2‖) ?_ hsq_FD.norm ?_ ?_
    · intro n; exact hsq_FD.aestronglyMeasurable.indicator (measurableSet_FD_Y _)
    · intro n; exact Filter.Eventually.of_forall fun p => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_mem measurableSet_FD] with p hp
      obtain ⟨N, hN⟩ := exists_nat_gt p.2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hmem : p ∈ FD_Y ((n : ℝ) + 2) := by
        rw [FD_Y_eq_FD_inter]
        have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        refine ⟨hp, ?_⟩
        change p.2 ≤ (n : ℝ) + 2
        linarith
      exact (Set.indicator_of_mem hmem (fun q : ℝ × ℝ => (uFn f q) ^ 2 / q.2 ^ 2)).symm
  have hlim_le : (27 / 8 : ℝ) * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 ≤
      4 * eigenvalue * ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2 := by
    exact le_of_tendsto (htend.const_mul (27 / 8 : ℝ))
      (Filter.Eventually.of_forall fun n => hstep ((n : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hL2_pos := L2_FD_pos hf hf_real hne0 hinv hint
  have h27 : (27 / 8 : ℝ) ≤ 4 * eigenvalue :=
    le_of_mul_le_mul_right hlim_le hL2_pos
  linarith


/- ==================== SECTION 5: c2_eq_zero ==================== -/

/- Part 5.1: Lattice point counter Mhalf and semicircle approximation -/

private noncomputable def cMax (y y₀ : ℝ) : ℕ :=
  ⌊1 / Real.sqrt (y * y₀)⌋₊

private noncomputable def rRad (y y₀ : ℝ) (c : ℤ) : ℝ :=
  Real.sqrt (y / y₀ - (c : ℝ) ^ 2 * y ^ 2)

private noncomputable def dSet (x y y₀ : ℝ) (c : ℤ) : Finset ℤ :=
  Finset.Icc ⌈-(c : ℝ) * x - rRad y y₀ c⌉ ⌊-(c : ℝ) * x + rRad y y₀ c⌋

private noncomputable def Mhalf (x y y₀ : ℝ) : ℕ :=
  ∑ c ∈ Finset.Icc 1 (cMax y y₀), (dSet x y y₀ (c : ℤ)).card

private lemma Mhalf_eq_zero_of_gt {x y y₀ : ℝ} (hy₀ : 0 < y₀) (hgt : 1 / y₀ < y) :
    Mhalf x y y₀ = 0 := by
  have hprod : 1 < y * y₀ := by
    have := (div_lt_iff₀ hy₀).mp hgt
    linarith
  have hsqrt : 1 < Real.sqrt (y * y₀) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hprod
  have hlt1 : 1 / Real.sqrt (y * y₀) < 1 := by
    rw [div_lt_one (by linarith)]
    exact hsqrt
  have hc0 : cMax y y₀ = 0 := Nat.floor_eq_zero.mpr hlt1
  simp [Mhalf, hc0]

private lemma abs_card_Icc_ceil_floor_sub_le_one {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have hca_le : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hca_lt : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hfb_le : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hfb_gt : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  by_cases hle : ⌈a⌉ ≤ ⌊b⌋
  · have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = (⌊b⌋ : ℝ) - (⌈a⌉ : ℝ) + 1 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉ := by omega
      have hcast : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg hnn]
      rw [← Int.cast_natCast, hcast]
      push_cast
      ring
    rw [hcard, abs_le]
    constructor <;> linarith
  · have hlt : ⌊b⌋ < ⌈a⌉ := not_le.mp hle
    have hemp : Finset.Icc ⌈a⌉ ⌊b⌋ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
    have hstep : (⌊b⌋ : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by exact_mod_cast (show ⌊b⌋ + 1 ≤ ⌈a⌉ by omega)
    linarith

private lemma integral_cos_sq_zero_pi_div_two :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 2 = Real.pi / 4 := by
  have hident : ∀ θ : ℝ, (Real.cos θ) ^ 2 = (1 + Real.cos (2 * θ)) / 2 := fun θ => by
    have h := Real.cos_two_mul θ
    linarith
  simp_rw [hident]
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t : ℝ => t / 2 + Real.sin (2 * t) / 4) ((1 + Real.cos (2 * θ)) / 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) * 2 / 4) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ h2).div_const 4
    have hsum := h1.add h3
    have hval : 1 / 2 + Real.cos (2 * θ) * 2 / 4 = (1 + Real.cos (2 * θ)) / 2 := by ring
    rwa [hval] at hsum
  have hint : IntervalIntegrable (fun θ : ℝ => (1 + Real.cos (2 * θ)) / 2) volume 0 (Real.pi / 2) :=
    ((continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const
      2).intervalIntegrable 0 (Real.pi / 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [h2pi, Real.sin_pi]
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  ring

private lemma integral_semicircle {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    2 * ∫ t in (0 : ℝ)..(1 / Real.sqrt (y * y₀)), Real.sqrt (y / y₀ - t ^ 2 * y ^ 2) =
      (Real.pi / 2) / y₀ := by
  set R : ℝ := 1 / Real.sqrt (y * y₀)
  have hR_pos : 0 < R := by positivity
  have hR_sq : R ^ 2 * y ^ 2 = y / y₀ := by
    dsimp only [R]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    field_simp [hy.ne', hy₀.ne']
  have hR_mul : R * Real.sqrt (y / y₀) = 1 / y₀ := by
    have hsq : (R * Real.sqrt (y / y₀)) ^ 2 = (1 / y₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [R]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      field_simp [hy.ne', hy₀.ne']
    nlinarith [mul_pos hR_pos (Real.sqrt_pos.mpr (div_pos hy hy₀)), div_pos zero_lt_one hy₀]
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := (0 : ℝ)) (b := Real.pi / 2)
    (f := fun θ => R * Real.sin θ) (f' := fun θ => R * Real.cos θ)
    (g := fun t => Real.sqrt (y / y₀ - t ^ 2 * y ^ 2))
    (fun θ _ => (Real.hasDerivAt_sin θ).const_mul R)
    ((Real.continuous_cos.const_mul R).continuousOn)
    ((continuous_const.sub ((continuous_id.pow 2).mul continuous_const)).sqrt.continuousOn)
  simp only [Real.sin_zero, mul_zero, Real.sin_pi_div_two, mul_one] at hsub
  rw [← hsub]
  have heq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sqrt (y / y₀ - (R * Real.sin θ) ^ 2 * y ^ 2) * (R * Real.cos θ) =
      (1 / y₀) * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hrad : y / y₀ - (R * Real.sin θ) ^ 2 * y ^ 2 = (y / y₀) * (Real.cos θ) ^ 2 := by
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have h1 : (R * Real.sin θ) ^ 2 * y ^ 2 = (R ^ 2 * y ^ 2) * (Real.sin θ) ^ 2 := by ring
      rw [h1, hR_sq, show y / y₀ - y / y₀ * Real.sin θ ^ 2 = (y / y₀) * (1 - Real.sin θ ^ 2) by ring, hsc]
    rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq hcos_nn]
    calc Real.sqrt (y / y₀) * Real.cos θ * (R * Real.cos θ)
        = (R * Real.sqrt (y / y₀)) * (Real.cos θ) ^ 2 := by ring
      _ = 1 / y₀ * (Real.cos θ) ^ 2 := by rw [hR_mul]
  dsimp only [Function.comp_apply]
  rw [heq, integral_cos_sq_zero_pi_div_two]
  ring

private lemma antitone_riemann_sum_bound {φ : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hcont : ContinuousOn φ (Set.Icc 0 R))
    (hanti : AntitoneOn φ (Set.Icc 0 R))
    (hnn : ∀ t ∈ Set.Icc 0 R, 0 ≤ φ t) :
    0 ≤ (∫ t in (0 : ℝ)..R, φ t) - ∑ c ∈ Finset.Icc 1 ⌊R⌋₊, φ (c : ℝ) ∧
    (∫ t in (0 : ℝ)..R, φ t) - ∑ c ∈ Finset.Icc 1 ⌊R⌋₊, φ (c : ℝ) ≤ φ 0 := by
  set N : ℕ := ⌊R⌋₊
  have hN_le : (N : ℝ) ≤ R := Nat.floor_le hR
  have hR_lt : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R →
      IntervalIntegrable φ volume a b := fun a b ha hab hb =>
    (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  have hsplit_N : ∀ m : ℕ, m ≤ N →
      ∫ t in (0 : ℝ)..(m : ℝ), φ t =
        ∑ c ∈ Finset.Icc 1 m, ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hm
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ← ih hk_le, Nat.add_sub_cancel]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (k : ℝ) le_rfl (Nat.cast_nonneg k) (le_trans (Nat.cast_le.mpr hk_le) hN_le))
        (hint_sub (k : ℝ) ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg k) (by push_cast; linarith)
          (le_trans (Nat.cast_le.mpr hm) hN_le))
      linarith
  have htotal : ∫ t in (0 : ℝ)..R, φ t =
      (∑ c ∈ Finset.Icc 1 N, ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t) +
      ∫ t in (N : ℝ)..R, φ t := by
    rw [← hsplit_N N le_rfl]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 (N : ℝ) le_rfl (Nat.cast_nonneg N) hN_le)
      (hint_sub (N : ℝ) R (Nat.cast_nonneg N) hN_le le_rfl)).symm
  have hstep_lo : ∀ c ∈ Finset.Icc 1 N,
      φ (c : ℝ) ≤ ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    have hdiff : (c : ℝ) - ((c - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hc.1, Nat.cast_one]; ring
    have hle_ab : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by linarith
    have hc_le_R : (c : ℝ) ≤ R := le_trans (Nat.cast_le.mpr hc.2) hN_le
    have hmono := intervalIntegral.integral_mono_on hle_ab
      intervalIntegrable_const
      (hint_sub _ _ (Nat.cast_nonneg _) hle_ab hc_le_R)
      (fun t ht => hanti ⟨le_trans (Nat.cast_nonneg _) ht.1, le_trans ht.2 hc_le_R⟩
        ⟨Nat.cast_nonneg c, hc_le_R⟩ ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_mul] at hmono
    exact hmono
  have hstep_hi : ∀ c ∈ Finset.Icc 1 N,
      ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t ≤ φ (((c - 1 : ℕ) : ℝ)) := by
    intro c hc
    rw [Finset.mem_Icc] at hc
    have hdiff : (c : ℝ) - ((c - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hc.1, Nat.cast_one]; ring
    have hle_ab : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := by linarith
    have hc_le_R : (c : ℝ) ≤ R := le_trans (Nat.cast_le.mpr hc.2) hN_le
    have hmono := intervalIntegral.integral_mono_on hle_ab
      (hint_sub _ _ (Nat.cast_nonneg _) hle_ab hc_le_R)
      intervalIntegrable_const
      (fun t ht => hanti ⟨Nat.cast_nonneg _, le_trans hle_ab hc_le_R⟩
        ⟨le_trans (Nat.cast_nonneg _) ht.1, le_trans ht.2 hc_le_R⟩ ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, one_mul] at hmono
    exact hmono
  have hrem_nn : 0 ≤ ∫ t in (N : ℝ)..R, φ t :=
    intervalIntegral.integral_nonneg hN_le fun t ht =>
      hnn t ⟨le_trans (Nat.cast_nonneg N) ht.1, ht.2⟩
  have hrem_hi : ∫ t in (N : ℝ)..R, φ t ≤ φ (N : ℝ) := by
    have hmono := intervalIntegral.integral_mono_on hN_le
      (hint_sub (N : ℝ) R (Nat.cast_nonneg N) hN_le le_rfl)
      intervalIntegrable_const
      (fun t ht => hanti ⟨Nat.cast_nonneg N, hN_le⟩
        ⟨le_trans (Nat.cast_nonneg N) ht.1, ht.2⟩ ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hφN_nn : 0 ≤ φ (N : ℝ) := hnn (N : ℝ) ⟨Nat.cast_nonneg N, hN_le⟩
    nlinarith
  have htele : (∑ c ∈ Finset.Icc 1 N, φ (((c - 1 : ℕ) : ℝ))) + φ (N : ℝ) =
      φ 0 + ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) := by
    clear hcont hanti hnn hN_le hR_lt hint_sub hsplit_N htotal hstep_lo hstep_hi hrem_nn hrem_hi
    induction N with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, Nat.add_sub_cancel]
      linarith
  constructor
  · have hsum_lo : ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) ≤
        ∑ c ∈ Finset.Icc 1 N, ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t :=
      Finset.sum_le_sum hstep_lo
    linarith
  · have hsum_hi : ∑ c ∈ Finset.Icc 1 N, ∫ t in (((c - 1 : ℕ) : ℝ))..(c : ℝ), φ t ≤
        ∑ c ∈ Finset.Icc 1 N, φ (((c - 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum hstep_hi
    linarith

private lemma Mhalf_approx {x y y₀ : ℝ} (hy : 1 / 2 ≤ y) (hy₀ : 0 < y₀) :
    |(Mhalf x y y₀ : ℝ) - (Real.pi / 2) / y₀| ≤ 4 * Real.sqrt (y / y₀) := by
  have hy_pos : 0 < y := by linarith
  set R : ℝ := 1 / Real.sqrt (y * y₀)
  have hR_nn : 0 ≤ R := by positivity
  set N : ℕ := cMax y y₀
  have hN_eq : N = ⌊R⌋₊ := rfl
  have hN_le : (N : ℝ) ≤ R := Nat.floor_le hR_nn
  set φ : ℝ → ℝ := fun t => Real.sqrt (y / y₀ - t ^ 2 * y ^ 2)
  have h1 : |(Mhalf x y y₀ : ℝ) - 2 * ∑ c ∈ Finset.Icc 1 N, rRad y y₀ (c : ℤ)| ≤ (N : ℝ) := by
    have hM : (Mhalf x y y₀ : ℝ) = ∑ c ∈ Finset.Icc 1 N, ((dSet x y y₀ (c : ℤ)).card : ℝ) := by
      simp [Mhalf, N]
    rw [hM, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ c ∈ Finset.Icc 1 N, (((dSet x y y₀ (c : ℤ)).card : ℝ) - 2 * rRad y y₀ (c : ℤ))|
        ≤ ∑ c ∈ Finset.Icc 1 N, |((dSet x y y₀ (c : ℤ)).card : ℝ) - 2 * rRad y y₀ (c : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hrad_nn : 0 ≤ rRad y y₀ (c : ℤ) := Real.sqrt_nonneg _
          have hba : (-(c : ℝ) * x + rRad y y₀ (c : ℤ)) - (-(c : ℝ) * x - rRad y y₀ (c : ℤ)) =
              2 * rRad y y₀ (c : ℤ) := by ring
          have := abs_card_Icc_ceil_floor_sub_le_one
            (a := -(c : ℝ) * x - rRad y y₀ (c : ℤ))
            (b := -(c : ℝ) * x + rRad y y₀ (c : ℤ)) (by linarith)
          rwa [hba] at this
      _ = (N : ℝ) := by simp
  have hsum_eq : ∑ c ∈ Finset.Icc 1 N, rRad y y₀ (c : ℤ) = ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [rRad, φ]
  have hriem := antitone_riemann_sum_bound (φ := φ) (R := R) hR_nn
    ((continuous_const.sub ((continuous_id.pow 2).mul continuous_const)).sqrt.continuousOn)
    (fun s hs t ht hst => by
      apply Real.sqrt_le_sqrt
      have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [hs.1, ht.1]
      nlinarith [sq_nonneg y])
    (fun _ _ => Real.sqrt_nonneg _)
  rw [← hN_eq] at hriem
  have hφ0 : φ 0 = Real.sqrt (y / y₀) := by simp [φ]
  have hsemi := integral_semicircle hy_pos hy₀
  have h2 : |2 * ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) - (Real.pi / 2) / y₀| ≤ 2 * Real.sqrt (y / y₀) := by
    rw [← hsemi, abs_le]
    have hlo : 0 ≤ (∫ t in (0 : ℝ)..R, φ t) - ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) := hriem.1
    have hhi : (∫ t in (0 : ℝ)..R, φ t) - ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) ≤ Real.sqrt (y / y₀) := by
      simpa only [hφ0] using hriem.2
    constructor <;> linarith
  have hR_le : R ≤ 2 * Real.sqrt (y / y₀) := by
    have hprod : R = (1 / y) * Real.sqrt (y / y₀) := by
      have hsq : R ^ 2 = ((1 / y) * Real.sqrt (y / y₀)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp only [R]
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        field_simp [hy_pos.ne', hy₀.ne']
      nlinarith [mul_pos (div_pos zero_lt_one hy_pos) (Real.sqrt_pos.mpr (div_pos hy_pos hy₀))]
    rw [hprod]
    have hinv : 1 / y ≤ 2 := by
      rw [div_le_iff₀ hy_pos]
      linarith
    nlinarith [Real.sqrt_nonneg (y / y₀)]
  rw [hsum_eq] at h1
  have htri : |(Mhalf x y y₀ : ℝ) - (Real.pi / 2) / y₀| ≤
      |(Mhalf x y y₀ : ℝ) - 2 * ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ)| +
      |2 * ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) - (Real.pi / 2) / y₀| := by
    have := abs_add_le ((Mhalf x y y₀ : ℝ) - 2 * ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ))
      (2 * ∑ c ∈ Finset.Icc 1 N, φ (c : ℝ) - (Real.pi / 2) / y₀)
    simpa [sub_add_sub_cancel] using this
  linarith

private lemma Mhalf_le_const {x y y₀ : ℝ} (hy : 1 / 2 ≤ y) (hy₀ : 0 < y₀) :
    (Mhalf x y y₀ : ℝ) ≤ (Real.pi / 2 + 4) / y₀ := by
  by_cases hle : y ≤ 1 / y₀
  · have happrox := Mhalf_approx (x := x) hy hy₀
    have hrt : Real.sqrt (y / y₀) ≤ 1 / y₀ := by
      have hsq : y / y₀ ≤ (1 / y₀) ^ 2 := by
        rw [div_pow, one_pow, sq, ← div_div]
        exact div_le_div_of_nonneg_right hle hy₀.le
      calc Real.sqrt (y / y₀) ≤ Real.sqrt ((1 / y₀) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 / y₀ := Real.sqrt_sq (by positivity)
    have h1 := (abs_le.mp happrox).2
    have h4 : (Real.pi / 2) / y₀ + 4 * (1 / y₀) = (Real.pi / 2 + 4) / y₀ := by ring
    linarith
  · have hgt : 1 / y₀ < y := not_le.mp hle
    rw [Mhalf_eq_zero_of_gt hy₀ hgt, Nat.cast_zero]
    positivity

/- Part 5.2: SL(2, Z) unfolding -/

private abbrev PrimRow := {p : ℕ × ℤ // 0 < p.1 ∧ Int.gcd (p.1 : ℤ) p.2 = 1}

private def sl2OfPrim (q : PrimRow) : SL(2, ℤ) :=
  ⟨!![Int.gcdB (q.1.1 : ℤ) q.1.2, -Int.gcdA (q.1.1 : ℤ) q.1.2; (q.1.1 : ℤ), q.1.2], by
    rw [Matrix.det_fin_two_of]
    have h := Int.gcd_eq_gcd_ab (q.1.1 : ℤ) q.1.2
    rw [q.2.2] at h
    push_cast at h
    linarith⟩

private def gammaPrim (q : PrimRow) (n : ℤ) : SL(2, ℤ) :=
  ModularGroup.T ^ n * sl2OfPrim q

private lemma gammaPrim_10 (q : PrimRow) (n : ℤ) :
    (gammaPrim q n) 1 0 = (q.1.1 : ℤ) := by
  rw [gammaPrim, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  simp [sl2OfPrim, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gammaPrim_11 (q : PrimRow) (n : ℤ) :
    (gammaPrim q n) 1 1 = q.1.2 := by
  rw [gammaPrim, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
  simp [sl2OfPrim, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gammaPrim_im (q : PrimRow) (n : ℤ) (z : ℍ) :
    (gammaPrim q n • z).im =
      z.im / (((q.1.1 : ℝ) * z.re + (q.1.2 : ℝ)) ^ 2 + ((q.1.1 : ℝ) * z.im) ^ 2) := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, gammaPrim_10, gammaPrim_11]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, Complex.add_im, Complex.mul_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, Int.cast_natCast]
  ring

private lemma gammaPrim_re (q : PrimRow) (n : ℤ) (z : ℍ) :
    (gammaPrim q n • z).re = (sl2OfPrim q • z).re + (n : ℝ) := by
  rw [gammaPrim, mul_smul, ModularGroup.re_T_zpow_smul]

private lemma gammaPrim_eq_or_neg_iff {q₁ q₂ : PrimRow} {n₁ n₂ : ℤ} :
    (gammaPrim q₁ n₁ = gammaPrim q₂ n₂ ∨ gammaPrim q₁ n₁ = -(gammaPrim q₂ n₂)) ↔
      q₁ = q₂ ∧ n₁ = n₂ := by
  constructor
  · rintro (heq | hneg)
    · have h10 : (q₁.1.1 : ℤ) = (q₂.1.1 : ℤ) := by
        simpa [gammaPrim_10] using congrArg (fun g : SL(2, ℤ) => g 1 0) heq
      have h11 : q₁.1.2 = q₂.1.2 := by
        simpa [gammaPrim_11] using congrArg (fun g : SL(2, ℤ) => g 1 1) heq
      have hq : q₁ = q₂ := Subtype.ext (Prod.ext (by omega) h11)
      subst hq
      have hT : ModularGroup.T ^ n₁ = ModularGroup.T ^ n₂ :=
        mul_right_cancel heq
      have h01 := congrArg (fun g : SL(2, ℤ) => g 0 1) hT
      simp only [ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
      exact ⟨rfl, h01⟩
    · have h10 := congrArg (fun g : SL(2, ℤ) => g 1 0) hneg
      have hneg10 : (-(gammaPrim q₂ n₂)) 1 0 = -(gammaPrim q₂ n₂ 1 0) := rfl
      rw [hneg10, gammaPrim_10, gammaPrim_10] at h10
      have := q₁.2.1
      have := q₂.2.1
      omega
  · rintro ⟨rfl, rfl⟩
    exact Or.inl rfl

private lemma exists_gammaPrim_smul {g : SL(2, ℤ)} (hc : g 1 0 ≠ 0) :
    ∃ (q : PrimRow) (n : ℤ), ∀ z : ℍ, g • z = gammaPrim q n • z := by
  set g' : SL(2, ℤ) := if 0 < g 1 0 then g else -g
  have hg'_smul : ∀ z : ℍ, g • z = g' • z := by
    intro z
    dsimp only [g']
    split_ifs
    · rfl
    · exact (ModularGroup.SL_neg_smul g z).symm
  have hg'_pos : 0 < g' 1 0 := by
    dsimp only [g']
    split_ifs with h
    · exact h
    · change 0 < -(g 1 0); omega
  set c₀ : ℕ := (g' 1 0).toNat
  have hc₀_pos : 0 < c₀ := by omega
  have hc₀_eq : (c₀ : ℤ) = g' 1 0 := Int.toNat_of_nonneg (by omega)
  set d₀ : ℤ := g' 1 1
  have hgcd : Int.gcd (c₀ : ℤ) d₀ = 1 := by
    have hdet : g' 0 0 * d₀ - g' 0 1 * (c₀ : ℤ) = 1 := by
      have h := g'.det_coe
      rw [Matrix.det_fin_two] at h
      simpa [hc₀_eq, d₀] using h
    have h1 : (Int.gcd (c₀ : ℤ) d₀ : ℤ) ∣ (c₀ : ℤ) := Int.gcd_dvd_left _ _
    have h2 : (Int.gcd (c₀ : ℤ) d₀ : ℤ) ∣ d₀ := Int.gcd_dvd_right _ _
    have hdvd1 : (Int.gcd (c₀ : ℤ) d₀ : ℤ) ∣ 1 := by
      rw [← hdet]
      exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    have hle : Int.gcd (c₀ : ℤ) d₀ ≤ 1 := by
      have := Int.le_of_dvd zero_lt_one hdvd1
      omega
    have hne : Int.gcd (c₀ : ℤ) d₀ ≠ 0 := by
      intro h0
      have := (Int.gcd_eq_zero_iff.mp h0).1
      omega
    omega
  let q : PrimRow := ⟨(c₀, d₀), hc₀_pos, hgcd⟩
  let qInv : SL(2, ℤ) :=
    ⟨!![d₀, Int.gcdA (c₀ : ℤ) d₀; -(c₀ : ℤ), Int.gcdB (c₀ : ℤ) d₀], by
      rw [Matrix.det_fin_two_of]
      have hab := Int.gcd_eq_gcd_ab (c₀ : ℤ) d₀
      rw [hgcd] at hab
      push_cast at hab
      linarith⟩
  have hqInv : sl2OfPrim q * qInv = 1 := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    have hab := Int.gcd_eq_gcd_ab (c₀ : ℤ) d₀
    rw [hgcd] at hab
    push_cast at hab
    fin_cases i <;> fin_cases j <;>
      simp [sl2OfPrim, q, qInv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  let h : SL(2, ℤ) := g' * qInv
  have hh10 : h 1 0 = 0 := by
    change ((g' : Matrix (Fin 2) (Fin 2) ℤ) * (qInv : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 0
    simp [qInv, Matrix.mul_apply, Fin.sum_univ_two, hc₀_eq, d₀]
    ring
  have hh11 : h 1 1 = 1 := by
    change ((g' : Matrix (Fin 2) (Fin 2) ℤ) * (qInv : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = 1
    simp only [qInv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hab := Int.gcd_eq_gcd_ab (c₀ : ℤ) d₀
    rw [hgcd] at hab
    push_cast at hab
    rw [← hc₀_eq]
    dsimp only [d₀]
    linarith
  have hh00 : h 0 0 = 1 := by
    have hd := h.det_coe
    rw [Matrix.det_fin_two, hh10, hh11] at hd
    linarith
  have hh_eq : h = ModularGroup.T ^ (h 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hh00, hh10, hh11, ModularGroup.coe_T_zpow]
  refine ⟨q, h 0 1, fun z => ?_⟩
  rw [hg'_smul z]
  have hqInv_eq : qInv = (sl2OfPrim q)⁻¹ := (inv_eq_of_mul_eq_one_right hqInv).symm
  have hg'_eq : g' = gammaPrim q (h 0 1) := by
    rw [gammaPrim, ← hh_eq]
    dsimp only [h]
    rw [hqInv_eq, inv_mul_cancel_right]
  rw [hg'_eq]

private lemma measurePreserving_sl2_smul (g : SL(2, ℤ)) :
    MeasurePreserving (fun z : ℍ => g • z) volume volume := by
  have h : (fun z : ℍ => g • z) =
      (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) • z) := by
    funext z; exact MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ) g z
  rw [h]
  exact measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ g) volume

private lemma measurableEmbedding_sl2_smul (g : SL(2, ℤ)) :
    MeasurableEmbedding (fun z : ℍ => g • z) := by
  have hcont : ∀ k : SL(2, ℤ), Continuous (fun z : ℍ => k • z) := fun k => by
    have : (fun z : ℍ => k • z) =
        (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ k : GL (Fin 2) ℝ) • z) := by
      funext z; exact MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ) k z
    rw [this]
    exact continuous_const_smul _
  let e : ℍ ≃ₜ ℍ :=
    { toFun := fun z => g • z
      invFun := fun z => g⁻¹ • z
      left_inv := fun z => inv_smul_smul g z
      right_inv := fun z => smul_inv_smul g z
      continuous_toFun := hcont g
      continuous_invFun := hcont g⁻¹ }
  exact e.toMeasurableEquiv.measurableEmbedding

private lemma volume_preimage_toProd_eq_zero
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2})
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hvol : volume S = 0) :
    volume (toProd ⁻¹' S) = 0 := by
  rw [UpperHalfPlane.volume_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  have h1 : (volume.comap UpperHalfPlane.coe) (toProd ⁻¹' S) =
      (Measure.map toProd (volume.comap UpperHalfPlane.coe)) S :=
    (Measure.map_apply measurableEmbedding_toProd.measurable hS).symm
  rw [h1, hmap_toProd, Measure.restrict_apply hS]
  exact measure_mono_null Set.inter_subset_left hvol

private lemma volume_vert_line (c : ℝ) :
    volume ({p : ℝ × ℝ | p.1 = c}) = 0 := by
  have heq : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨x, y⟩; simp
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_graph_zero (φ : ℝ → ℝ) (hφ : Measurable φ) :
    volume ({p : ℝ × ℝ | p.2 = φ p.1}) = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 = φ p.1} :=
    measurableSet_eq_fun measurable_snd (hφ.comp measurable_fst)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  simp

private lemma volume_fd_diff_fdo
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2}) :
    volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  set S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = -1 / 2}
  set S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 1 / 2}
  set S₃ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = Real.sqrt (1 - p.1 ^ 2)}
  have hsub : ModularGroup.fd \ ModularGroup.fdo ⊆ toProd ⁻¹' (S₁ ∪ S₂ ∪ S₃) := by
    intro z ⟨hfd, hfdo⟩
    simp only [Set.mem_preimage, Set.mem_union, S₁, S₂, S₃, toProd]
    have hnorm : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
      have := hfd.1
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at this
      nlinarith
    have hre : -(1 / 2 : ℝ) ≤ z.re ∧ z.re ≤ 1 / 2 := abs_le.mp hfd.2
    by_cases h1 : z.re = -1 / 2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : z.re = 1 / 2
      · exact Or.inl (Or.inr h2)
      · right
        have h1' : -(1 / 2 : ℝ) < z.re := by
          have : z.re ≠ -(1 / 2 : ℝ) := by intro heq; apply h1; linarith
          exact lt_of_le_of_ne hre.1 (Ne.symm this)
        have h2' : z.re < 1 / 2 := lt_of_le_of_ne hre.2 h2
        have habs : |z.re| < 1 / 2 := abs_lt.mpr ⟨h1', h2'⟩
        have hnotgt : ¬ (1 < Complex.normSq (z : ℂ)) := fun h => hfdo ⟨h, habs⟩
        have heq1 : z.re ^ 2 + z.im ^ 2 = 1 := by
          rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnotgt
          nlinarith
        have hy_eq : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
        change z.im = Real.sqrt (1 - z.re ^ 2)
        rw [← hy_eq, Real.sqrt_sq z.im_pos.le]
  have hS1_m : MeasurableSet S₁ := measurableSet_eq_fun measurable_fst measurable_const
  have hS2_m : MeasurableSet S₂ := measurableSet_eq_fun measurable_fst measurable_const
  have hS3_m : MeasurableSet S₃ :=
    measurableSet_eq_fun measurable_snd
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.measurable.comp measurable_fst)
  have hvol : volume (S₁ ∪ S₂ ∪ S₃) = 0 := by
    refine measure_union_null (measure_union_null (volume_vert_line (-1 / 2)) (volume_vert_line (1 / 2))) ?_
    exact volume_graph_zero (fun x => Real.sqrt (1 - x ^ 2))
      (continuous_const.sub (continuous_id.pow 2)).sqrt.measurable
  exact measure_mono_null hsub
    (volume_preimage_toProd_eq_zero hmap_toProd ((hS1_m.union hS2_m).union hS3_m) hvol)

private def S_sub (h : ℝ) : Set ℍ :=
  {w : ℍ | w.re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ Complex.normSq (w : ℂ) < 1 ∧ h ≤ w.im}

private def S_sub_R (h : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ p.1 ^ 2 + p.2 ^ 2 < 1 ∧ h ≤ p.2}

private lemma preimage_S_sub_R (h : ℝ) : toProd ⁻¹' (S_sub_R h) = S_sub h := by
  ext z
  simp only [Set.mem_preimage, S_sub_R, S_sub, toProd, Complex.normSq_apply,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by nlinarith, h3⟩

private lemma measurableSet_S_sub_R (h : ℝ) : MeasurableSet (S_sub_R h) := by
  refine (measurableSet_Ico.preimage measurable_fst).inter ?_
  refine (measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
    measurable_const).inter ?_
  exact measurableSet_le measurable_const measurable_snd

private def A_tile (h : ℝ) (q : PrimRow) (n : ℤ) : Set ℍ :=
  {z ∈ ModularGroup.fdo |
    (gammaPrim q n • z).re ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) ∧ h ≤ (gammaPrim q n • z).im}

private def B_tile (h : ℝ) (q : PrimRow) (n : ℤ) : Set ℍ :=
  (fun z : ℍ => gammaPrim q n • z) '' A_tile h q n

private lemma measurableSet_fdo : MeasurableSet ModularGroup.fdo := by
  have h1 : IsOpen {z : ℍ | 1 < Complex.normSq (z : ℂ)} :=
    isOpen_lt continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
  have h2 : IsOpen {z : ℍ | |z.re| < (1 : ℝ) / 2} :=
    isOpen_lt (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const
  exact (h1.inter h2).measurableSet

private lemma measurableSet_A_tile (h : ℝ) (q : PrimRow) (n : ℤ) :
    MeasurableSet (A_tile h q n) := by
  have hcont : Continuous (fun z : ℍ => gammaPrim q n • z) := by
    have : (fun z : ℍ => gammaPrim q n • z) =
        (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ (gammaPrim q n) : GL (Fin 2) ℝ) • z) := by
      funext z; exact MulAction.compHom_smul_def (Matrix.SpecialLinearGroup.mapGL ℝ) (gammaPrim q n) z
    rw [this]
    exact continuous_const_smul _
  refine measurableSet_fdo.inter ?_
  refine (measurableSet_Ico.preimage (UpperHalfPlane.continuous_re.comp hcont).measurable).inter ?_
  exact measurableSet_le measurable_const (UpperHalfPlane.continuous_im.comp hcont).measurable

private lemma measurableSet_B_tile (h : ℝ) (q : PrimRow) (n : ℤ) :
    MeasurableSet (B_tile h q n) :=
  (measurableEmbedding_sl2_smul (gammaPrim q n)).measurableSet_image.mpr
    (measurableSet_A_tile h q n)

private lemma B_tile_subset_S_sub (h : ℝ) (q : PrimRow) (n : ℤ) :
    B_tile h q n ⊆ S_sub h := by
  rintro _ ⟨z, ⟨hz_fdo, hre, him⟩, rfl⟩
  refine ⟨hre, ?_, him⟩
  by_contra hnotlt
  have hge : 1 ≤ Complex.normSq ((gammaPrim q n • z : ℍ) : ℂ) := not_lt.mp hnotlt
  have hmem_fd : gammaPrim q n • z ∈ ModularGroup.fd := by
    refine ⟨hge, abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩⟩
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hz_fdo hmem_fd with h1 | h1
  · have h10 := congrArg (fun g : SL(2, ℤ) => g 1 0) h1
    rw [gammaPrim_10] at h10
    have h0 : (1 : SL(2, ℤ)) 1 0 = 0 := by simp
    rw [h0] at h10
    have := q.2.1; omega
  · have h10 := congrArg (fun g : SL(2, ℤ) => g 1 0) h1
    rw [gammaPrim_10] at h10
    have h0 : (-1 : SL(2, ℤ)) 1 0 = 0 := by simp
    rw [h0] at h10
    have := q.2.1; omega

private lemma B_tile_pairwise_disjoint (h : ℝ) :
    Pairwise (Function.onFun Disjoint fun p : PrimRow × ℤ => B_tile h p.1 p.2) := by
  rintro ⟨q₁, n₁⟩ ⟨q₂, n₂⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  rintro w ⟨z₁, ⟨hz₁, -, -⟩, rfl⟩ ⟨z₂, ⟨hz₂, -, -⟩, heq⟩
  have hsmul : ((gammaPrim q₂ n₂)⁻¹ * gammaPrim q₁ n₁) • z₁ = z₂ := by
    dsimp only at heq
    rw [mul_smul, ← heq, inv_smul_smul]
  have hfd : ((gammaPrim q₂ n₂)⁻¹ * gammaPrim q₁ n₁) • z₁ ∈ ModularGroup.fd :=
    hsmul ▸ ModularGroup.fdo_subset_fd hz₂
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hz₁ hfd with h1 | h1
  · have heqg : gammaPrim q₁ n₁ = gammaPrim q₂ n₂ := by
      have := congrArg (gammaPrim q₂ n₂ * ·) h1
      simpa using this
    have ⟨hq, hn⟩ := gammaPrim_eq_or_neg_iff.mp (Or.inl heqg)
    exact hne (Prod.ext hq hn)
  · have heqg : gammaPrim q₁ n₁ = -(gammaPrim q₂ n₂) := by
      have := congrArg (gammaPrim q₂ n₂ * ·) h1
      simpa using this
    have ⟨hq, hn⟩ := gammaPrim_eq_or_neg_iff.mp (Or.inr heqg)
    exact hne (Prod.ext hq hn)

private lemma S_sub_ae_eq_iUnion_B_tile
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2})
    (h : ℝ) :
    S_sub h =ᵐ[volume] ⋃ p : PrimRow × ℤ, B_tile h p.1 p.2 := by
  have hsub1 : (⋃ p : PrimRow × ℤ, B_tile h p.1 p.2) ⊆ S_sub h :=
    Set.iUnion_subset fun p => B_tile_subset_S_sub h p.1 p.2
  have hdiff_sub : S_sub h \ (⋃ p : PrimRow × ℤ, B_tile h p.1 p.2) ⊆
      ⋃ g : SL(2, ℤ), (fun z : ℍ => g • z) '' (ModularGroup.fd \ ModularGroup.fdo) := by
    intro w ⟨hw_S, hw_not⟩
    obtain ⟨g₁, hg₁⟩ := ModularGroup.exists_smul_mem_fd w
    set z : ℍ := g₁ • w
    set g : SL(2, ℤ) := g₁⁻¹
    have hgw : g • z = w := inv_smul_smul g₁ w
    have hz_not_fdo : z ∉ ModularGroup.fdo := by
      intro hz_fdo
      by_cases hc : g 1 0 = 0
      · obtain ⟨m, hm⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
        have hnorm_gt : 1 < Complex.normSq ((ModularGroup.T ^ m • z : ℍ) : ℂ) :=
          ModularGroup.one_lt_normSq_T_zpow_smul hz_fdo m
        rw [← hm z, hgw] at hnorm_gt
        linarith [hw_S.2.1]
      · obtain ⟨q, n, hqn⟩ := exists_gammaPrim_smul hc
        have hmem_A : z ∈ A_tile h q n := by
          refine ⟨hz_fdo, ?_, ?_⟩
          · rw [← hqn z, hgw]; exact hw_S.1
          · rw [← hqn z, hgw]; exact hw_S.2.2
        have hmem_B : w ∈ B_tile h q n := ⟨z, hmem_A, by dsimp only; rw [← hqn z, hgw]⟩
        exact hw_not (Set.mem_iUnion.mpr ⟨(q, n), hmem_B⟩)
    exact Set.mem_iUnion.mpr ⟨g, z, ⟨hg₁, hz_not_fdo⟩, hgw⟩
  have hnull : volume (S_sub h \ (⋃ p : PrimRow × ℤ, B_tile h p.1 p.2)) = 0 := by
    have : Countable SL(2, ℤ) :=
      Function.Injective.countable
        (f := fun g : SL(2, ℤ) => ((g 0 0, g 0 1), (g 1 0, g 1 1)))
        (fun a b h => by
          ext i j
          fin_cases i <;> fin_cases j <;> simp_all)
    refine measure_mono_null hdiff_sub (measure_iUnion_null fun g => ?_)
    have hmp := measurePreserving_sl2_smul g
    have hemb := measurableEmbedding_sl2_smul g
    have hfd_m : MeasurableSet ModularGroup.fd := by
      have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
        isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
      have h2 : IsClosed {z : ℍ | |z.re| ≤ (1 : ℝ) / 2} :=
        isClosed_le (continuous_abs.comp UpperHalfPlane.continuous_re) continuous_const
      exact (h1.inter h2).measurableSet
    have hvol_eq : volume ((fun z : ℍ => g • z) '' (ModularGroup.fd \ ModularGroup.fdo)) =
        volume (ModularGroup.fd \ ModularGroup.fdo) := by
      conv_lhs => rw [← hmp.map_eq]
      rw [Measure.map_apply hemb.measurable
        (hemb.measurableSet_image.mpr (hfd_m.diff measurableSet_fdo)),
        Set.preimage_image_eq _ hemb.injective]
    rw [hvol_eq]
    exact volume_fd_diff_fdo hmap_toProd
  exact ae_eq_set.mpr ⟨hnull, measure_mono_null (Set.sdiff_eq_empty.mpr hsub1).subset measure_empty⟩

/- Exact primitive counter Nprim -/

private noncomputable def primFinset (z : ℍ) (h : ℝ) : Finset (ℕ × ℤ) :=
  ((Finset.Icc 1 (cMax z.im h)).sigma (fun c => dSet z.re z.im h (c : ℤ))).filter
    (fun p => Int.gcd (p.1 : ℤ) p.2 = 1) |>.image (fun p => (p.1, p.2))

private noncomputable def Nprim (z : ℍ) (h : ℝ) : ℕ :=
  (primFinset z h).card

private lemma mem_dSet_iff {x y h : ℝ} (hy : 0 < y) (hh : 0 < h) {c : ℕ} (hc_pos : 0 < c)
    (d : ℤ) :
    (c ∈ Finset.Icc 1 (cMax y h) ∧ d ∈ dSet x y h (c : ℤ)) ↔
      h ≤ y / (((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2) := by
  have hden_pos : 0 < ((c : ℝ) * x + (d : ℝ)) ^ 2 + ((c : ℝ) * y) ^ 2 := by
    have hc_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
    positivity
  rw [le_div_iff₀ hden_pos, mul_comm, ← le_div_iff₀ hh]
  constructor
  · rintro ⟨hc_mem, hd_mem⟩
    rw [Finset.mem_Icc] at hc_mem
    have hc_le : (c : ℝ) ≤ 1 / Real.sqrt (y * h) :=
      le_trans (Nat.cast_le.mpr hc_mem.2) (Nat.floor_le (by positivity))
    have hcy_le : (c : ℝ) ^ 2 * y ^ 2 ≤ y / h := by
      have hsq : (c : ℝ) ^ 2 ≤ (1 / Real.sqrt (y * h)) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) c]) hc_le
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
      have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg y)
      have hsimp : 1 / (y * h) * y ^ 2 = y / h := by field_simp [hy.ne', hh.ne']
      linarith
    rw [dSet, Finset.mem_Icc] at hd_mem
    have hd1 : -(c : ℝ) * x - rRad y h (c : ℤ) ≤ (d : ℝ) := by
      have := le_trans (Int.le_ceil _) (Int.cast_le (R := ℝ).mpr hd_mem.1)
      simpa [Int.cast_natCast] using this
    have hd2 : (d : ℝ) ≤ -(c : ℝ) * x + rRad y h (c : ℤ) := by
      have := le_trans (Int.cast_le (R := ℝ).mpr hd_mem.2) (Int.floor_le _)
      simpa [Int.cast_natCast] using this
    have habs : |(c : ℝ) * x + (d : ℝ)| ≤ rRad y h (c : ℤ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ((c : ℝ) * x + (d : ℝ)) ^ 2 ≤ (rRad y h (c : ℤ)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((c : ℝ) * x + (d : ℝ))]) habs
    rw [rRad, Int.cast_natCast, Real.sq_sqrt (by linarith)] at hsq
    linarith
  · intro hle
    have hcy_le : (c : ℝ) ^ 2 * y ^ 2 ≤ y / h := by nlinarith [sq_nonneg ((c : ℝ) * x + (d : ℝ))]
    have hc_le : (c : ℝ) ≤ 1 / Real.sqrt (y * h) := by
      have hsq : (c : ℝ) ^ 2 ≤ (1 / Real.sqrt (y * h)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have : (c : ℝ) ^ 2 * y ^ 2 ≤ (1 / (y * h)) * y ^ 2 := by
          have hsimp : 1 / (y * h) * y ^ 2 = y / h := by field_simp [hy.ne', hh.ne']
          linarith
        exact le_of_mul_le_mul_right this (sq_pos_of_pos hy)
      have hpos1 : 0 ≤ 1 / Real.sqrt (y * h) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    refine ⟨Finset.mem_Icc.mpr ⟨hc_pos, Nat.le_floor hc_le⟩, ?_⟩
    rw [dSet, Finset.mem_Icc]
    have hsq : ((c : ℝ) * x + (d : ℝ)) ^ 2 ≤ (rRad y h (c : ℤ)) ^ 2 := by
      rw [rRad, Int.cast_natCast, Real.sq_sqrt (by linarith)]
      linarith
    have habs : |(c : ℝ) * x + (d : ℝ)| ≤ rRad y h (c : ℤ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _))
    have hbounds := abs_le.mp habs
    refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · rw [Int.cast_natCast]; linarith
    · rw [Int.cast_natCast]; linarith

private lemma exists_finset_A_tile {h : ℝ} (hh : 0 < h) {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∃ S : Finset (PrimRow × ℤ),
      (∀ p : PrimRow × ℤ, z ∈ A_tile h p.1 p.2 ↔ p ∈ S) ∧ S.card = Nprim z h := by
  let S : Finset (PrimRow × ℤ) :=
    (primFinset z h).attach.image fun (x : {p : ℕ × ℤ // p ∈ primFinset z h}) =>
      let hx : 0 < x.1.1 ∧ Int.gcd (x.1.1 : ℤ) x.1.2 = 1 := by
        have hm := x.2
        simp only [primFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_sigma,
          Finset.mem_Icc] at hm
        rcases hm with ⟨⟨c, d⟩, ⟨⟨⟨hc1, _⟩, _⟩, hgcd⟩, heq⟩
        have h1 : c = x.1.1 := congrArg Prod.fst heq
        have h2 : d = x.1.2 := congrArg Prod.snd heq
        subst h1; subst h2
        exact ⟨hc1, hgcd⟩
      let q : PrimRow := ⟨x.1, hx⟩
      (q, -⌊(sl2OfPrim q • z).re + 1 / 2⌋)
  refine ⟨S, ?_, ?_⟩
  · intro ⟨q, n⟩
    constructor
    · intro ⟨_, hre, him⟩
      rw [gammaPrim_im] at him
      have hcd := (mem_dSet_iff z.im_pos hh q.2.1 q.1.2).mpr him
      have hpf : q.1 ∈ primFinset z h := by
        simp only [primFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_sigma]
        exact ⟨⟨q.1.1, q.1.2⟩, ⟨⟨hcd.1, hcd.2⟩, q.2.2⟩, rfl⟩
      rw [gammaPrim_re] at hre
      have hn : n = -⌊(sl2OfPrim q • z).re + 1 / 2⌋ := by
        have h1 : -1 / 2 ≤ (sl2OfPrim q • z).re + (n : ℝ) := hre.1
        have h2 : (sl2OfPrim q • z).re + (n : ℝ) < 1 / 2 := hre.2
        have hfl : ⌊(sl2OfPrim q • z).re + 1 / 2⌋ = -n := by
          rw [Int.floor_eq_iff]
          push_cast
          constructor <;> linarith
        omega
      subst hn
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨q.1, hpf, by ext <;> rfl⟩
    · intro hp
      simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
      rcases hp with ⟨x, hx, heq⟩
      have hq_val : q.1 = x := by
        have := congrArg (fun p : PrimRow × ℤ => p.1.1) heq
        exact this.symm
      have hn_eq : n = -⌊(sl2OfPrim q • z).re + 1 / 2⌋ := by
        have h1 : q = ⟨x, _⟩ := (Prod.ext_iff.mp heq).1.symm
        have h2 := (Prod.ext_iff.mp heq).2.symm
        subst h1
        exact h2
      have hcd : q.1.1 ∈ Finset.Icc 1 (cMax z.im h) ∧ q.1.2 ∈ dSet z.re z.im h (q.1.1 : ℤ) := by
        rw [← hq_val] at hx
        simp only [primFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_sigma] at hx
        rcases hx with ⟨⟨c, d⟩, ⟨⟨hc, hd⟩, _⟩, heqx⟩
        have h1 : c = q.1.1 := congrArg Prod.fst heqx
        have h2 : d = q.1.2 := congrArg Prod.snd heqx
        subst h1; subst h2
        exact ⟨hc, hd⟩
      refine ⟨hz, ?_, ?_⟩
      · rw [gammaPrim_re, hn_eq]
        push_cast
        have hle := Int.floor_le ((sl2OfPrim q • z).re + 1 / 2)
        have hlt := Int.lt_floor_add_one ((sl2OfPrim q • z).re + 1 / 2)
        exact ⟨by linarith, by linarith⟩
      · rw [gammaPrim_im]
        exact (mem_dSet_iff z.im_pos hh q.2.1 q.1.2).mp hcd
  · dsimp only [S, Nprim]
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro a b hab
      have h1 := congrArg (fun p : PrimRow × ℤ => p.1.1) hab
      exact Subtype.ext h1

private lemma tsum_indicator_A_tile {h : ℝ} (hh : 0 < h) {z : ℍ} (hz : z ∈ ModularGroup.fdo)
    (v : ℝ) :
    ∑' (p : PrimRow × ℤ), Set.indicator (A_tile h p.1 p.2) (fun _ => v) z =
      (Nprim z h : ℝ) * v := by
  obtain ⟨S, hmem_S, hcard⟩ := exists_finset_A_tile hh hz
  rw [tsum_eq_sum (s := S) (fun p hp => Set.indicator_of_notMem (mt (hmem_S p).mp hp) _)]
  calc ∑ p ∈ S, Set.indicator (A_tile h p.1 p.2) (fun _ => v) z
      = ∑ _p ∈ S, v := Finset.sum_congr rfl fun p hp => Set.indicator_of_mem ((hmem_S p).mpr hp) _
    _ = (S.card : ℝ) * v := by simp
    _ = (Nprim z h : ℝ) * v := by rw [hcard]

private lemma tsum_indicator_A_tile_ennreal {h : ℝ} (hh : 0 < h) {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    (∑' (p : PrimRow × ℤ), Set.indicator (A_tile h p.1 p.2) (fun _ => (1 : ℝ≥0∞)) z).toReal =
      (Nprim z h : ℝ) := by
  obtain ⟨S, hmem_S, hcard⟩ := exists_finset_A_tile hh hz
  rw [tsum_eq_sum (s := S) (fun p hp => Set.indicator_of_notMem (mt (hmem_S p).mp hp) _)]
  have hsum : ∑ p ∈ S, Set.indicator (A_tile h p.1 p.2) (fun _ => (1 : ℝ≥0∞)) z = (S.card : ℝ≥0∞) := by
    calc ∑ p ∈ S, Set.indicator (A_tile h p.1 p.2) (fun _ => (1 : ℝ≥0∞)) z
        = ∑ _p ∈ S, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun p hp => Set.indicator_of_mem ((hmem_S p).mpr hp) _
      _ = (S.card : ℝ≥0∞) := by simp
  rw [hsum, ENNReal.toReal_natCast, hcard]

private lemma Mhalf_eq_sum_Nprim {y₀ : ℝ} (hy₀ : 0 < y₀) {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    Mhalf z.re z.im y₀ = ∑ k ∈ Finset.Icc 1 ⌊1 / Real.sqrt y₀⌋₊, Nprim z ((k : ℝ) ^ 2 * y₀) := by
  set K : ℕ := ⌊1 / Real.sqrt y₀⌋₊
  set LHS : Finset (ℕ × ℤ) :=
    ((Finset.Icc 1 (cMax z.im y₀)).sigma (fun c => dSet z.re z.im y₀ (c : ℤ))).image
      (fun p => (p.1, p.2))
  set RHS : Finset (Σ _k : ℕ, ℕ × ℤ) :=
    (Finset.Icc 1 K).sigma (fun k => primFinset z ((k : ℝ) ^ 2 * y₀))
  have hcard_LHS : LHS.card = Mhalf z.re z.im y₀ := by
    dsimp only [LHS, Mhalf]
    rw [Finset.card_image_of_injective _ (fun a b h => by
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl)]
    exact Finset.card_sigma _ _
  have hcard_RHS : RHS.card = ∑ k ∈ Finset.Icc 1 K, Nprim z ((k : ℝ) ^ 2 * y₀) := by
    dsimp only [RHS, Nprim]
    exact Finset.card_sigma _ _
  rw [← hcard_LHS, ← hcard_RHS]
  refine (Finset.card_bij (fun (p : Σ _k : ℕ, ℕ × ℤ) _ => (p.1 * p.2.1, (p.1 : ℤ) * p.2.2))
    ?_ ?_ ?_).symm
  · rintro ⟨k, ⟨c₀, d₀⟩⟩ hp
    simp only [RHS, Finset.mem_sigma, Finset.mem_Icc, primFinset, Finset.mem_image,
      Finset.mem_filter] at hp
    rcases hp with ⟨⟨hk1, _⟩, ⟨c', d'⟩, ⟨⟨⟨hc1, hc2⟩, hd⟩, _hgcd⟩, heq⟩
    dsimp only at hc1 hc2 hd heq
    have h1 : c' = c₀ := congrArg Prod.fst heq
    have h2 : d' = d₀ := congrArg Prod.snd heq
    subst c'; subst d'
    have hhk_pos : 0 < (k : ℝ) ^ 2 * y₀ := by positivity
    have hineq := (mem_dSet_iff z.im_pos hhk_pos hc1 d₀).mp ⟨Finset.mem_Icc.mpr ⟨hc1, hc2⟩, hd⟩
    have hk_pos : 0 < k := hk1
    have hkc_pos : 0 < k * c₀ := Nat.mul_pos hk_pos hc1
    have hscaled : y₀ ≤ z.im / ((((k * c₀ : ℕ) : ℝ) * z.re + (((k : ℤ) * d₀ : ℤ) : ℝ)) ^ 2 +
        (((k * c₀ : ℕ) : ℝ) * z.im) ^ 2) := by
      have hden_eq : ((((k * c₀ : ℕ) : ℝ) * z.re + (((k : ℤ) * d₀ : ℤ) : ℝ)) ^ 2 +
          (((k * c₀ : ℕ) : ℝ) * z.im) ^ 2) =
          (k : ℝ) ^ 2 * (((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2) := by
        push_cast; ring
      have hpos_d : 0 < ((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2 := by
        have : (0 : ℝ) < c₀ := Nat.cast_pos.mpr hc1
        positivity
      rw [hden_eq, le_div_iff₀ (by positivity)]
      have h1 := (le_div_iff₀ hpos_d).mp hineq
      linarith
    have hmem := (mem_dSet_iff z.im_pos hy₀ hkc_pos ((k : ℤ) * d₀)).mpr hscaled
    simp only [LHS, Finset.mem_image, Finset.mem_sigma]
    exact ⟨⟨k * c₀, (k : ℤ) * d₀⟩, hmem, rfl⟩
  · rintro ⟨k₁, ⟨c₁, d₁⟩⟩ hp₁ ⟨k₂, ⟨c₂, d₂⟩⟩ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    simp only [RHS, Finset.mem_sigma, Finset.mem_Icc, primFinset, Finset.mem_image,
      Finset.mem_filter] at hp₁ hp₂
    rcases hp₁ with ⟨⟨hk₁, _⟩, ⟨c₁', d₁'⟩, ⟨⟨⟨hc₁, _⟩, _⟩, hgcd₁⟩, heq₁⟩
    rcases hp₂ with ⟨⟨hk₂, _⟩, ⟨c₂', d₂'⟩, ⟨⟨⟨hc₂, _⟩, _⟩, hgcd₂⟩, heq₂⟩
    dsimp only at hc₁ hc₂ hgcd₁ hgcd₂ heq₁ heq₂
    have := congrArg Prod.fst heq₁; subst this
    have := congrArg Prod.snd heq₁; subst this
    have := congrArg Prod.fst heq₂; subst this
    have := congrArg Prod.snd heq₂; subst this
    have hg1 : Int.gcd ((k₁ * c₁' : ℕ) : ℤ) ((k₁ : ℤ) * d₁') = k₁ := by
      rw [Nat.cast_mul, Int.gcd_mul_left, hgcd₁, Int.natAbs_natCast, mul_one]
    have hg2 : Int.gcd ((k₂ * c₂' : ℕ) : ℤ) ((k₂ : ℤ) * d₂') = k₂ := by
      rw [Nat.cast_mul, Int.gcd_mul_left, hgcd₂, Int.natAbs_natCast, mul_one]
    have hk_eq : k₁ = k₂ := by
      rw [← hg1, ← hg2, heq.1, heq.2]
    subst hk_eq
    have hc_eq : c₁' = c₂' := Nat.eq_of_mul_eq_mul_left hk₁ heq.1
    have hd_eq : d₁' = d₂' := mul_left_cancel₀ (by omega : (k₁ : ℤ) ≠ 0) heq.2
    subst hc_eq; subst hd_eq; rfl
  · rintro ⟨c, d⟩ hcd
    simp only [LHS, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc] at hcd
    rcases hcd with ⟨⟨c', d'⟩, ⟨⟨hc1, hc2⟩, hd⟩, heq⟩
    dsimp only at hc1 hc2 hd heq
    have := congrArg Prod.fst heq; subst this
    have := congrArg Prod.snd heq; subst this
    set k : ℕ := Int.gcd (c' : ℤ) d'
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have := (Int.gcd_eq_zero_iff.mp hk0).1
      omega
    have hk_dvd_c : k ∣ c' := Int.ofNat_dvd.mp (Int.gcd_dvd_left _ _)
    have hk_dvd_d : (k : ℤ) ∣ d' := Int.gcd_dvd_right _ _
    set c₀ : ℕ := c' / k
    set d₀ : ℤ := d' / (k : ℤ)
    have hkc : k * c₀ = c' := Nat.mul_div_cancel' hk_dvd_c
    have hkd : (k : ℤ) * d₀ = d' := Int.mul_ediv_cancel' hk_dvd_d
    have hc₀_pos : 0 < c₀ := by
      by_contra h0
      have hc0 : c₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hc0, mul_zero] at hkc
      omega
    have hgcd0 : Int.gcd (c₀ : ℤ) d₀ = 1 := by
      have hg : Int.gcd ((k * c₀ : ℕ) : ℤ) ((k : ℤ) * d₀) = k := by
        rw [hkc, hkd]
      rw [Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast] at hg
      exact Nat.eq_of_mul_eq_mul_left hk_pos (by linarith)
    have hineq_cd := (mem_dSet_iff z.im_pos hy₀ hc1 d').mp ⟨Finset.mem_Icc.mpr ⟨hc1, hc2⟩, hd⟩
    have hscaled : (k : ℝ) ^ 2 * y₀ ≤
        z.im / (((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2) := by
      have hden_eq : (((c' : ℝ) * z.re + (d' : ℝ)) ^ 2 + ((c' : ℝ) * z.im) ^ 2) =
          (k : ℝ) ^ 2 * (((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2) := by
        rw [← hkc, ← hkd]; push_cast; ring
      have hpos_d : 0 < ((c₀ : ℝ) * z.re + (d₀ : ℝ)) ^ 2 + ((c₀ : ℝ) * z.im) ^ 2 := by
        have : (0 : ℝ) < c₀ := Nat.cast_pos.mpr hc₀_pos
        positivity
      rw [hden_eq, le_div_iff₀ (by positivity)] at hineq_cd
      rw [le_div_iff₀ hpos_d]
      linarith
    have hk_le_K : k ≤ K := by
      let q : PrimRow := ⟨(c₀, d₀), hc₀_pos, hgcd0⟩
      let n : ℤ := -⌊(sl2OfPrim q • z).re + 1 / 2⌋
      have hmem_A : z ∈ A_tile ((k : ℝ) ^ 2 * y₀) q n := by
        refine ⟨hz, ?_, ?_⟩
        · rw [gammaPrim_re]
          dsimp only [n]; push_cast
          have hle := Int.floor_le ((sl2OfPrim q • z).re + 1 / 2)
          have hlt := Int.lt_floor_add_one ((sl2OfPrim q • z).re + 1 / 2)
          exact ⟨by linarith, by linarith⟩
        · rw [gammaPrim_im]
          exact hscaled
      have hmem_S := B_tile_subset_S_sub ((k : ℝ) ^ 2 * y₀) q n ⟨z, hmem_A, rfl⟩
      have him_lt_1 : (gammaPrim q n • z).im < 1 := by
        have hnsq := hmem_S.2.1
        rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hnsq
        nlinarith [UpperHalfPlane.im_pos (gammaPrim q n • z)]
      have hky_lt : (k : ℝ) ^ 2 * y₀ < 1 := lt_of_le_of_lt hmem_S.2.2 him_lt_1
      have hk_lt : (k : ℝ) < 1 / Real.sqrt y₀ := by
        have hsq : (k : ℝ) ^ 2 < (1 / Real.sqrt y₀) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hy₀.le, lt_div_iff₀ hy₀]
          exact hky_lt
        nlinarith [Nat.cast_nonneg (α := ℝ) k, div_pos zero_lt_one (Real.sqrt_pos.mpr hy₀)]
      exact Nat.le_floor hk_lt.le
    refine ⟨⟨k, (c₀, d₀)⟩, ?_, by simp [hkc, hkd]⟩
    simp only [RHS, Finset.mem_sigma, Finset.mem_Icc, primFinset, Finset.mem_image,
      Finset.mem_filter]
    have hmem0 := (mem_dSet_iff z.im_pos (by positivity) hc₀_pos d₀).mpr hscaled
    exact ⟨⟨hk_pos, hk_le_K⟩, ⟨c₀, d₀⟩, ⟨⟨Finset.mem_Icc.mp hmem0.1, hmem0.2⟩, hgcd0⟩, rfl⟩

/- Part 5.2 (cont.): Unfolding integral identity -/

private lemma unfolding_Nprim {f : ℂ → ℂ} {h : ℝ} (hh : 0 < h)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2})
    (hu_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (uFn f) p)
    (hint_uhp : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → S ⊆ {p : ℝ × ℝ | 0 < p.2} →
      ∀ {g : ℝ × ℝ → ℝ},
      IntegrableOn (fun z : ℍ => g (toProd z)) (toProd ⁻¹' S) volume ↔
        IntegrableOn (fun p : ℝ × ℝ => g p / p.2 ^ 2) S volume) :
    ∫ z in ModularGroup.fdo, (Nprim z h : ℝ) * uFn f (toProd z) =
      ∫ w in S_sub h, uFn f (toProd w) := by
  have hS_int : IntegrableOn (fun w : ℍ => uFn f (toProd w)) (S_sub h) volume := by
    rw [← preimage_S_sub_R h, hint_uhp (measurableSet_S_sub_R h) (fun _ hp => lt_of_lt_of_le hh hp.2.2)]
    set Rect : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc h 1
    have hsub_R : S_sub_R h ⊆ Rect := by
      rintro ⟨x, y⟩ ⟨hx, hsq, hy⟩
      refine ⟨⟨hx.1, hx.2.le⟩, ⟨hy, ?_⟩⟩
      nlinarith [sq_nonneg x, lt_of_lt_of_le hh hy]
    have hcont_R : ContinuousOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) Rect := fun p hp =>
      ((hu_cont p (lt_of_lt_of_le hh hp.2.1)).div (continuous_snd.continuousAt.pow 2)
        (pow_ne_zero 2 (lt_of_lt_of_le hh hp.2.1).ne')).continuousWithinAt
    exact (hcont_R.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_R
  have hinv_u : ∀ (g : SL(2, ℤ)) (z : ℍ), uFn f (toProd (g • z)) = uFn f (toProd z) := by
    intro g z
    have hcoe : (Complex.equivRealProdCLM.symm (toProd (g • z)) : ℂ) = ((g • z : ℍ) : ℂ) := by
      apply Complex.ext <;> rfl
    have hcoe2 : (Complex.equivRealProdCLM.symm (toProd z) : ℂ) = (z : ℂ) := by
      apply Complex.ext <;> rfl
    simp only [uFn, hcoe, hcoe2, hinv g z]
  have hB_eq : ∀ p : PrimRow × ℤ,
      ∫ w in B_tile h p.1 p.2, uFn f (toProd w) =
        ∫ z in A_tile h p.1 p.2, uFn f (toProd z) := by
    rintro ⟨q, n⟩
    have hmp := measurePreserving_sl2_smul (gammaPrim q n)
    have hemb := measurableEmbedding_sl2_smul (gammaPrim q n)
    rw [B_tile, hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun (measurableSet_A_tile h q n) fun z _ => hinv_u (gammaPrim q n) z
  have hB_lint : ∀ p : PrimRow × ℤ,
      ∫⁻ z in ModularGroup.fdo, ‖Set.indicator (A_tile h p.1 p.2) (fun z => uFn f (toProd z)) z‖ₑ =
        ∫⁻ w in B_tile h p.1 p.2, ‖uFn f (toProd w)‖ₑ := by
    rintro ⟨q, n⟩
    have hsubA : A_tile h q n ⊆ ModularGroup.fdo := fun _ hz => hz.1
    have hind : ∀ z : ℍ,
        ‖Set.indicator (A_tile h q n) (fun z => uFn f (toProd z)) z‖ₑ =
          Set.indicator (A_tile h q n) (fun z => ‖uFn f (toProd z)‖ₑ) z := fun z => by
      by_cases hz : z ∈ A_tile h q n <;> simp [hz]
    simp_rw [hind]
    rw [lintegral_indicator (measurableSet_A_tile h q n),
      Measure.restrict_restrict (measurableSet_A_tile h q n), Set.inter_eq_left.mpr hsubA]
    have hmp := measurePreserving_sl2_smul (gammaPrim q n)
    have hemb := measurableEmbedding_sl2_smul (gammaPrim q n)
    have hcongr : ∫⁻ z in A_tile h q n, ‖uFn f (toProd z)‖ₑ =
        ∫⁻ z in A_tile h q n, ‖uFn f (toProd (gammaPrim q n • z))‖ₑ :=
      setLIntegral_congr_fun (measurableSet_A_tile h q n) fun z _ => by rw [hinv_u (gammaPrim q n) z]
    rw [hcongr, B_tile]
    exact hmp.setLIntegral_comp_emb hemb (fun w : ℍ => ‖uFn f (toProd w)‖ₑ) (A_tile h q n)
  have htsum_fin : (∑' p : PrimRow × ℤ,
      ∫⁻ z in ModularGroup.fdo, ‖Set.indicator (A_tile h p.1 p.2) (fun z => uFn f (toProd z)) z‖ₑ) ≠
      (⊤ : ℝ≥0∞) := by
    simp_rw [hB_lint]
    have hli : ∫⁻ w in ⋃ p : PrimRow × ℤ, B_tile h p.1 p.2, ‖uFn f (toProd w)‖ₑ =
        ∑' p : PrimRow × ℤ, ∫⁻ w in B_tile h p.1 p.2, ‖uFn f (toProd w)‖ₑ :=
      lintegral_iUnion (s := fun p : PrimRow × ℤ => B_tile h p.1 p.2)
        (fun p => measurableSet_B_tile h p.1 p.2) (B_tile_pairwise_disjoint h)
        (fun w : ℍ => ‖uFn f (toProd w)‖ₑ)
    rw [← hli]
    have hle : ∫⁻ w in ⋃ p : PrimRow × ℤ, B_tile h p.1 p.2, ‖uFn f (toProd w)‖ₑ ≤
        ∫⁻ w in S_sub h, ‖uFn f (toProd w)‖ₑ :=
      lintegral_mono_set (Set.iUnion_subset fun p => B_tile_subset_S_sub h p.1 p.2)
    exact ne_top_of_le_ne_top hS_int.2.ne hle
  have hmeas_u : Measurable (fun z : ℍ => uFn f (toProd z)) := by
    refine Continuous.measurable ?_
    rw [continuous_iff_continuousAt]
    intro z
    exact (hu_cont (toProd z) z.im_pos).comp
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).continuousAt
  have htsum_eq := MeasureTheory.integral_tsum
    (μ := volume.restrict ModularGroup.fdo)
    (f := fun (p : PrimRow × ℤ) (z : ℍ) => Set.indicator (A_tile h p.1 p.2) (fun z => uFn f (toProd z)) z)
    (fun p => (hmeas_u.indicator (measurableSet_A_tile h p.1 p.2)).aestronglyMeasurable)
    htsum_fin
  have hlhs : ∫ z in ModularGroup.fdo, (Nprim z h : ℝ) * uFn f (toProd z) =
      ∫ z in ModularGroup.fdo, ∑' p : PrimRow × ℤ,
        Set.indicator (A_tile h p.1 p.2) (fun z => uFn f (toProd z)) z := by
    refine setIntegral_congr_fun measurableSet_fdo fun z hz => ?_
    have h1 := (tsum_indicator_A_tile hh hz (uFn f (toProd z))).symm
    refine h1.trans (tsum_congr fun p => ?_)
    by_cases hp : z ∈ A_tile h p.1 p.2 <;> simp [hp]
  rw [hlhs, htsum_eq]
  have hrhs1 : ∑' p : PrimRow × ℤ,
      ∫ z in ModularGroup.fdo, Set.indicator (A_tile h p.1 p.2) (fun z => uFn f (toProd z)) z =
      ∑' p : PrimRow × ℤ, ∫ w in B_tile h p.1 p.2, uFn f (toProd w) := by
    refine tsum_congr fun p => ?_
    rw [setIntegral_indicator (measurableSet_A_tile h p.1 p.2),
      Set.inter_eq_right.mpr (fun _ hz => hz.1), hB_eq p]
  rw [hrhs1]
  have hU_int : IntegrableOn (fun w : ℍ => uFn f (toProd w)) (⋃ p : PrimRow × ℤ, B_tile h p.1 p.2) volume :=
    hS_int.mono_set (Set.iUnion_subset fun p => B_tile_subset_S_sub h p.1 p.2)
  have hii : ∫ w in ⋃ p : PrimRow × ℤ, B_tile h p.1 p.2, uFn f (toProd w) =
      ∑' p : PrimRow × ℤ, ∫ w in B_tile h p.1 p.2, uFn f (toProd w) :=
    integral_iUnion (s := fun p : PrimRow × ℤ => B_tile h p.1 p.2)
      (fun p => measurableSet_B_tile h p.1 p.2) (B_tile_pairwise_disjoint h) hU_int
  rw [← hii]
  exact (setIntegral_congr_set (S_sub_ae_eq_iUnion_B_tile hmap_toProd h)).symm

private lemma unfolding_Mhalf {f : ℂ → ℂ} {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2})
    (hu_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (uFn f) p)
    (hint_uhp : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → S ⊆ {p : ℝ × ℝ | 0 < p.2} →
      ∀ {g : ℝ × ℝ → ℝ},
      IntegrableOn (fun z : ℍ => g (toProd z)) (toProd ⁻¹' S) volume ↔
        IntegrableOn (fun p : ℝ × ℝ => g p / p.2 ^ 2) S volume)
    (hset_uhp : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → S ⊆ {p : ℝ × ℝ | 0 < p.2} →
      ∀ (g : ℝ × ℝ → ℝ),
      ∫ z in toProd ⁻¹' S, g (toProd z) ∂volume = ∫ p in S, g p / p.2 ^ 2 ∂volume)
    (hpre_FD : toProd ⁻¹' FD = ModularGroup.fd)
    (hmeas_FD : MeasurableSet FD)
    (hu_FD_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume) :
    ∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 =
      ∑ k ∈ Finset.Icc 1 ⌊1 / Real.sqrt y₀⌋₊,
        ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2 := by
  set K : ℕ := ⌊1 / Real.sqrt y₀⌋₊
  have hu_fd_uhp : IntegrableOn (fun z : ℍ => uFn f (toProd z)) ModularGroup.fd volume := by
    rw [← hpre_FD]
    exact (hint_uhp hmeas_FD (fun _ hp => hp.1)).mpr hu_FD_int
  have hu_fdo_uhp : IntegrableOn (fun z : ℍ => uFn f (toProd z)) ModularGroup.fdo volume :=
    hu_fd_uhp.mono_set ModularGroup.fdo_subset_fd
  have hmeas_u : Measurable (fun z : ℍ => uFn f (toProd z)) := by
    refine Continuous.measurable ?_
    rw [continuous_iff_continuousAt]
    intro z
    exact (hu_cont (toProd z) z.im_pos).comp
      (UpperHalfPlane.continuous_re.prodMk UpperHalfPlane.continuous_im).continuousAt
  have hfdo_ae_fd : ModularGroup.fdo =ᵐ[volume] ModularGroup.fd := by
    refine ae_eq_set.mpr ⟨?_, volume_fd_diff_fdo hmap_toProd⟩
    rw [Set.sdiff_eq_empty.mpr ModularGroup.fdo_subset_fd]
    exact measure_empty
  have hmeas_Nprim : ∀ h : ℝ, 0 < h →
      AEStronglyMeasurable (fun z : ℍ => (Nprim z h : ℝ)) (volume.restrict ModularGroup.fdo) := by
    intro h hh
    have hmeas_en : Measurable (fun z : ℍ =>
        (∑' p : PrimRow × ℤ, Set.indicator (A_tile h p.1 p.2) (fun _ => (1 : ℝ≥0∞)) z).toReal) :=
      ENNReal.measurable_toReal.comp
        (Measurable.tsum fun p => measurable_const.indicator (measurableSet_A_tile h p.1 p.2))
    refine hmeas_en.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    exact tsum_indicator_A_tile_ennreal hh hz
  have hint_k : ∀ k ∈ Finset.Icc 1 K,
      IntegrableOn (fun z : ℍ => (Nprim z ((k : ℝ) ^ 2 * y₀) : ℝ) * uFn f (toProd z))
        ModularGroup.fdo volume := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hhk_pos : 0 < (k : ℝ) ^ 2 * y₀ := by positivity
    refine (hu_fdo_uhp.norm.const_mul ((Real.pi / 2 + 4) / y₀)).mono'
      ((hmeas_Nprim _ hhk_pos).mul hmeas_u.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_fdo] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle_M : Nprim z ((k : ℝ) ^ 2 * y₀) ≤ Mhalf z.re z.im y₀ := by
      rw [Mhalf_eq_sum_Nprim hy₀ hz]
      exact Finset.single_le_sum (f := fun j : ℕ => Nprim z ((j : ℝ) ^ 2 * y₀))
        (fun _ _ => Nat.zero_le _) hk
    have hzim : 1 / 2 ≤ z.im := by
      have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      nlinarith [z.im_pos]
    have hM_le := Mhalf_le_const (x := z.re) hzim hy₀
    have hN_le : (Nprim z ((k : ℝ) ^ 2 * y₀) : ℝ) ≤ (Real.pi / 2 + 4) / y₀ :=
      le_trans (Nat.cast_le.mpr hle_M) hM_le
    exact mul_le_mul_of_nonneg_right hN_le (abs_nonneg _)
  have h1 : ∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 =
      ∫ z in ModularGroup.fd, (Mhalf z.re z.im y₀ : ℝ) * uFn f (toProd z) := by
    rw [← hpre_FD]
    exact (hset_uhp hmeas_FD (fun _ hp => hp.1) (fun p => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p)).symm
  rw [h1, ← setIntegral_congr_set hfdo_ae_fd]
  have hcongr : ∫ z in ModularGroup.fdo, (Mhalf z.re z.im y₀ : ℝ) * uFn f (toProd z) =
      ∫ z in ModularGroup.fdo, ∑ k ∈ Finset.Icc 1 K,
        (Nprim z ((k : ℝ) ^ 2 * y₀) : ℝ) * uFn f (toProd z) := by
    refine setIntegral_congr_fun measurableSet_fdo fun z hz => ?_
    rw [Mhalf_eq_sum_Nprim hy₀ hz, Nat.cast_sum, Finset.sum_mul]
  rw [hcongr, integral_finsetSum _ hint_k]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
  have hhk_pos : 0 < (k : ℝ) ^ 2 * y₀ := by positivity
  rw [unfolding_Nprim hhk_pos hinv hmap_toProd hu_cont hint_uhp, ← preimage_S_sub_R]
  exact hset_uhp (measurableSet_S_sub_R _) (fun _ hp => lt_of_lt_of_le hhk_pos hp.2.2) (uFn f)

/- Part 5.3: Exact integral on S_sub_R h and lower bound -/

private lemma integral_rect_Ioi {f : ℂ → ℂ} {s c₂ c : ℝ}
    (hs : 0 < s) (hc : 1 ≤ c)
    (hu_FD_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume)
    (ha0 : ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - s)) :
    ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi c, uFn f p / p.2 ^ 2 =
      (c₂ / s) * c ^ (-s) := by
  have hc_pos : 0 < c := by linarith
  have hsub : Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi c ⊆ FD := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy1 : 1 < y := lt_of_le_of_lt hc hy
    refine ⟨by linarith, by nlinarith [sq_nonneg x], abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  have hint_rect : Integrable (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2)
      ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Set.Ioi c))) := by
    have h1 := hu_FD_int.mono_set hsub
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    exact h1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_rect]
  have hinner : ∀ y ∈ Set.Ioi c,
      ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), uFn f (x, y) / y ^ 2 = c₂ * y ^ (-1 - s) := by
    intro y hy
    have hy_pos : 0 < y := lt_trans hc_pos hy
    rw [integral_div, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    change a0 f y / y ^ 2 = c₂ * y ^ (-1 - s)
    rw [ha0 y hy_pos, mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy_pos]
    congr 2; norm_num; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -1 - s < -1) hc_pos]
  have h1 : (-1 - s) + 1 = -s := by ring
  rw [h1]
  field_simp [hs.ne']

private lemma integral_rect_Icc {f : ℂ → ℂ} {s c₂ h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hu_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (uFn f) p)
    (ha0 : ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - s)) :
    ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc h 1, uFn f p / p.2 ^ 2 =
      (c₂ / s) * (h ^ (-s) - 1) := by
  have hcont_rect : ContinuousOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc h 1) := fun p hp =>
    ((hu_cont p (lt_of_lt_of_le hh hp.2.1)).div (continuous_snd.continuousAt.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le hh hp.2.1).ne')).continuousWithinAt
  have hint_rect : Integrable (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2)
      ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod (volume.restrict (Set.Icc h 1))) := by
    have h1 := hcont_rect.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    exact h1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint_rect]
  have hinner : ∀ y ∈ Set.Icc h 1,
      ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), uFn f (x, y) / y ^ 2 = c₂ * y ^ (-1 - s) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hh hy.1
    rw [integral_div, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    change a0 f y / y ^ 2 = c₂ * y ^ (-1 - s)
    rw [ha0 y hy_pos, mul_div_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_sub hy_pos]
    congr 2; norm_num; ring
  rw [setIntegral_congr_fun measurableSet_Icc hinner, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hh1, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le hh1]; intro h0; linarith [h0.1]⟩)]
  have h1 : (-1 - s) + 1 = -s := by ring
  rw [h1, Real.one_rpow]
  field_simp [hs.ne']
  ring

private lemma setIntegral_S_sub_R_eq {f : ℂ → ℂ} {s c₂ h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh_le : h ≤ Real.sqrt 3 / 2)
    (hu_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (uFn f) p)
    (hu_FD_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume)
    (hFD_zero : ∫ p in FD, uFn f p / p.2 ^ 2 = 0)
    (hmeas_FD_Y1 : MeasurableSet (FD_Y 1))
    (ha0 : ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - s)) :
    ∫ p in S_sub_R h, uFn f p / p.2 ^ 2 = (c₂ / s) * h ^ (-s) := by
  have hsqrt3_le : Real.sqrt 3 / 2 ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hh1 : h ≤ 1 := le_trans hh_le hsqrt3_le
  set Rect : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc h 1
  have hsub_S : S_sub_R h ⊆ Rect := by
    rintro ⟨x, y⟩ ⟨hx, hsq, hy⟩
    refine ⟨⟨hx.1, hx.2.le⟩, ⟨hy, ?_⟩⟩
    nlinarith [sq_nonneg x, lt_of_lt_of_le hh hy]
  have hsub_F : FD_Y 1 ⊆ Rect := by
    intro p hp
    rw [FD_Y_eq_FD_inter] at hp
    have hx_b := abs_le.mp hp.1.2.2
    exact ⟨⟨by linarith, hx_b.2⟩, ⟨le_trans hh_le (FD_im_ge hp.1), hp.2⟩⟩
  have hdisj : Disjoint (S_sub_R h) (FD_Y 1) := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [FD_Y_eq_FD_inter] at hp2
    linarith [hp1.2.1, hp2.1.2.1]
  have hae : (S_sub_R h ∪ FD_Y 1 : Set (ℝ × ℝ)) =ᵐ[volume] Rect := by
    have hdiff_sub : Rect \ (S_sub_R h ∪ FD_Y 1) ⊆ {p : ℝ × ℝ | p.1 = 1 / 2} := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      by_contra hne
      have hx_lt : x < 1 / 2 := lt_of_le_of_ne hx.2 hne
      by_cases hsq : x ^ 2 + y ^ 2 < 1
      · exact hnot (Or.inl ⟨⟨hx.1, hx_lt⟩, hsq, hy.1⟩)
      · refine hnot (Or.inr ?_)
        rw [FD_Y_eq_FD_inter]
        exact ⟨⟨lt_of_lt_of_le hh hy.1, not_lt.mp hsq,
          abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩, hy.2⟩
    refine ae_eq_set.mpr ⟨?_, measure_mono_null hdiff_sub (volume_vert_line (1 / 2))⟩
    rw [Set.sdiff_eq_empty.mpr (Set.union_subset hsub_S hsub_F)]
    exact measure_empty
  have hcont_R : ContinuousOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) Rect := fun p hp =>
    ((hu_cont p (lt_of_lt_of_le hh hp.2.1)).div (continuous_snd.continuousAt.pow 2)
      (pow_ne_zero 2 (lt_of_lt_of_le hh hp.2.1).ne')).continuousWithinAt
  have hint_R : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) Rect volume :=
    hcont_R.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hunion := setIntegral_union hdisj hmeas_FD_Y1 (hint_R.mono_set hsub_S) (hint_R.mono_set hsub_F)
  rw [setIntegral_congr_set hae, integral_rect_Icc hs hh hh1 hu_cont ha0] at hunion
  have hFD_split : FD = FD_Y 1 ∪ (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 : ℝ)) := by
    ext ⟨x, y⟩
    rw [FD_Y_eq_FD_inter]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi,
      Set.mem_ofPred_eq]
    constructor
    · intro hfd
      by_cases hy1 : y ≤ 1
      · exact Or.inl ⟨hfd, hy1⟩
      · have hx_b := abs_le.mp hfd.2.2
        exact Or.inr ⟨⟨by linarith, hx_b.2⟩, not_le.mp hy1⟩
    · rintro (⟨hfd, _⟩ | ⟨hx, hy⟩)
      · exact hfd
      · exact ⟨by linarith, by nlinarith [sq_nonneg x], abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
  have hdisj_FD : Disjoint (FD_Y 1) (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left, FD_Y_eq_FD_inter]
    rintro ⟨x, y⟩ ⟨_, hy1⟩ ⟨_, hy2⟩
    have hy1' : y ≤ 1 := hy1
    linarith [Set.mem_Ioi.mp hy2]
  have hFD_add : ∫ p in FD, uFn f p / p.2 ^ 2 =
      (∫ p in FD_Y 1, uFn f p / p.2 ^ 2) +
      ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 : ℝ), uFn f p / p.2 ^ 2 := by
    rw [hFD_split]
    exact setIntegral_union hdisj_FD (measurableSet_Icc.prod measurableSet_Ioi)
      (hu_FD_int.mono_set (by rw [hFD_split]; exact Set.subset_union_left))
      (hu_FD_int.mono_set (by rw [hFD_split]; exact Set.subset_union_right))
  rw [hFD_zero, integral_rect_Ioi hs le_rfl hu_FD_int ha0, Real.one_rpow, mul_one] at hFD_add
  linarith

/- Part 5.4: Upper bound helper and limit y₀ → 0⁺ proving c₂ = 0 -/

private lemma Mhalf_upper_bound {f : ℂ → ℂ} {s c₂ y₀ : ℝ}
    (hs_pos : 0 < s) (hy₀ : 0 < y₀) (hy₀_le : y₀ ≤ 1 / 4)
    (hmeas_FD : MeasurableSet FD)
    (hmeas_FD_Y : ∀ Y : ℝ, MeasurableSet (FD_Y Y))
    (hu_FD_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume)
    (hu_sq_FD_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume)
    (hFD_zero : ∫ p in FD, uFn f p / p.2 ^ 2 = 0)
    (ha0 : ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - s)) :
    |∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2| ≤
      (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) +
        4 * y₀ ^ (-1 / 2 : ℝ) *
          Real.sqrt (((∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2) + 1) * Real.log (2 / y₀)) := by
  set L2 : ℝ := ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2
  have hL2_nn : 0 ≤ L2 := setIntegral_nonneg hmeas_FD fun p _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsqrt3_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hFD_im : ∀ p ∈ FD, Real.sqrt 3 / 2 ≤ p.2 := by
    rintro ⟨x, y⟩ ⟨hy, hsq, hx⟩
    have hx_b := abs_le.mp hx
    have h34 : 3 / 4 ≤ y ^ 2 := by nlinarith [hx_b.1, hx_b.2]
    have hrt := Real.sqrt_le_sqrt h34
    rw [Real.sqrt_sq hy.le, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at hrt
    exact hrt
  have hM_int : IntegrableOn (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2)
      FD volume := by
    have hM_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2)
        (volume.restrict FD) := by
      set Cmax0 : ℕ := ⌊1 / Real.sqrt ((1 / 2) * y₀)⌋₊
      have hcMax_meas : Measurable (fun p : ℝ × ℝ => cMax p.2 y₀) :=
        Nat.measurable_floor.comp (measurable_const.div ((measurable_snd.mul measurable_const).sqrt))
      have hdCard_meas : ∀ c : ℕ, Measurable (fun p : ℝ × ℝ => ((dSet p.1 p.2 y₀ (c : ℤ)).card : ℝ)) := by
        intro c
        have hr_meas : Measurable (fun p : ℝ × ℝ => rRad p.2 y₀ (c : ℤ)) :=
          ((measurable_snd.div measurable_const).sub
            (measurable_const.mul (measurable_snd.pow_const 2))).sqrt
        have ha_meas : Measurable (fun p : ℝ × ℝ => ⌈-((c : ℤ) : ℝ) * p.1 - rRad p.2 y₀ (c : ℤ)⌉) :=
          Int.measurable_ceil.comp ((measurable_const.mul measurable_fst).sub hr_meas)
        have hb_meas : Measurable (fun p : ℝ × ℝ => ⌊-((c : ℤ) : ℝ) * p.1 + rRad p.2 y₀ (c : ℤ)⌋) :=
          Int.measurable_floor.comp ((measurable_const.mul measurable_fst).add hr_meas)
        have heq : (fun p : ℝ × ℝ => ((dSet p.1 p.2 y₀ (c : ℤ)).card : ℝ)) =
            (fun n : ℤ => (n.toNat : ℝ)) ∘
              (fun p : ℝ × ℝ => ⌊-((c : ℤ) : ℝ) * p.1 + rRad p.2 y₀ (c : ℤ)⌋ + 1 -
                ⌈-((c : ℤ) : ℝ) * p.1 - rRad p.2 y₀ (c : ℤ)⌉) := by
          funext p; simp [dSet, Int.card_Icc]
        rw [heq]
        exact measurable_from_top.comp ((hb_meas.add measurable_const).sub ha_meas)
      have hsum_meas : Measurable (fun p : ℝ × ℝ =>
          ∑ c ∈ Finset.Icc 1 Cmax0, if c ≤ cMax p.2 y₀ then ((dSet p.1 p.2 y₀ (c : ℤ)).card : ℝ) else 0) :=
        Finset.measurable_sum _ fun c _ =>
          Measurable.ite (measurableSet_le measurable_const hcMax_meas) (hdCard_meas c) measurable_const
      have hM_ae : AEStronglyMeasurable (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ)) (volume.restrict FD) := by
        refine hsum_meas.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem hmeas_FD] with p hp
        have hy_ge : (1 / 2 : ℝ) ≤ p.2 := le_trans hsqrt3_ge_half (hFD_im p hp)
        have hcMax_le : cMax p.2 y₀ ≤ Cmax0 := by
          refine Nat.floor_mono ?_
          exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by nlinarith))
        have hfilt : (Finset.Icc 1 Cmax0).filter (fun c => c ≤ cMax p.2 y₀) = Finset.Icc 1 (cMax p.2 y₀) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.sum_filter, hfilt, Mhalf, Nat.cast_sum]
      have hmul_eq : (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2) =
          (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * (uFn f p / p.2 ^ 2)) := by
        funext p; ring
      rw [hmul_eq]
      exact hM_ae.mul hu_FD_int.aestronglyMeasurable
    refine (hu_FD_int.norm.const_mul ((Real.pi / 2 + 4) / y₀)).mono' hM_meas ?_
    filter_upwards [ae_restrict_mem hmeas_FD] with p hp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hM_le := Mhalf_le_const (x := p.1) (le_trans hsqrt3_ge_half (hFD_im p hp)) hy₀
    exact mul_le_mul_of_nonneg_right hM_le (abs_nonneg _)
  have hI_sub : ∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 =
      ∫ p in FD, ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2 := by
    have hsub_eq : (fun p : ℝ × ℝ => ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2) =
        (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 -
          ((Real.pi / 2) / y₀) * (uFn f p / p.2 ^ 2)) := by funext p; ring
    rw [hsub_eq, integral_sub hM_int (hu_FD_int.const_mul _), integral_const_mul, hFD_zero,
      mul_zero, sub_zero]
  have h1y0_ge : (1 : ℝ) ≤ 1 / y₀ := by rw [le_div_iff₀ hy₀]; linarith
  have hFD_split : FD = FD_Y (1 / y₀) ∪ (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀)) := by
    ext ⟨x, y⟩
    rw [FD_Y_eq_FD_inter]
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi,
      Set.mem_ofPred_eq]
    constructor
    · intro hfd
      by_cases hle : y ≤ 1 / y₀
      · exact Or.inl ⟨hfd, hle⟩
      · have hx_b := abs_le.mp hfd.2.2
        exact Or.inr ⟨⟨by linarith, hx_b.2⟩, not_le.mp hle⟩
    · rintro (⟨hfd, _⟩ | ⟨hx, hy⟩)
      · exact hfd
      · have hy1 : 1 < y := lt_of_le_of_lt h1y0_ge hy
        exact ⟨by linarith, by nlinarith [sq_nonneg x], abs_le.mpr ⟨by linarith [hx.1], hx.2⟩⟩
  have hdisj_y0 : Disjoint (FD_Y (1 / y₀)) (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀)) := by
    rw [Set.disjoint_left, FD_Y_eq_FD_inter]
    rintro ⟨x, y⟩ ⟨_, hle⟩ ⟨_, hgt⟩
    have hle' : y ≤ 1 / y₀ := hle
    linarith [Set.mem_Ioi.mp hgt]
  have hdiff_int : IntegrableOn
      (fun p : ℝ × ℝ => ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2)
      FD volume := by
    have : (fun p : ℝ × ℝ => ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2) =
        (fun p : ℝ × ℝ => (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 -
          ((Real.pi / 2) / y₀) * (uFn f p / p.2 ^ 2)) := by funext p; ring
    rw [this]
    exact hM_int.sub (hu_FD_int.const_mul _)
  have hI_split : ∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2 =
      (∫ p in FD_Y (1 / y₀), ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2) +
      ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀),
        ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2 := by
    rw [hI_sub, hFD_split]
    exact setIntegral_union hdisj_y0 (measurableSet_Icc.prod measurableSet_Ioi)
      (hdiff_int.mono_set (by rw [hFD_split]; exact Set.subset_union_left))
      (hdiff_int.mono_set (by rw [hFD_split]; exact Set.subset_union_right))
  have htail : |∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀),
      ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2| =
      (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) := by
    have hcongr : ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀),
        ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2 =
        -((Real.pi / 2) / y₀) * ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀),
          uFn f p / p.2 ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioi) fun p hp => ?_
      rw [Mhalf_eq_zero_of_gt hy₀ hp.2, Nat.cast_zero, zero_sub]
      ring
    rw [hcongr, integral_rect_Ioi hs_pos h1y0_ge hu_FD_int ha0]
    have hrpow : (1 / y₀) ^ (-s) = y₀ ^ s := by
      rw [one_div, Real.inv_rpow hy₀.le, ← Real.rpow_neg hy₀.le, neg_neg]
    rw [hrpow, abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul, abs_div,
      abs_of_pos hs_pos, abs_of_pos (Real.rpow_pos_of_pos hy₀ s)]
    have hpow_sub : y₀ ^ s / y₀ = y₀ ^ (s - 1) := by
      rw [Real.rpow_sub hy₀ s 1, Real.rpow_one]
    calc (Real.pi / 2) / y₀ * (|c₂| / s * y₀ ^ s)
        = (Real.pi * |c₂| / (2 * s)) * (y₀ ^ s / y₀) := by ring
      _ = (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) := by rw [hpow_sub]
  have hlog_pos : 0 < Real.log (2 / y₀) := Real.log_pos (by rw [lt_div_iff₀ hy₀]; linarith)
  set t : ℝ := Real.sqrt (Real.log (2 / y₀) / (L2 + 1))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hlog_pos (by linarith))
  have hinv_y_int : IntegrableOn (fun p : ℝ × ℝ => (1 : ℝ) / p.2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (1 / y₀)) volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    exact (continuousAt_const.div continuous_snd.continuousAt (by linarith [hp.2.1])).continuousWithinAt
  have hFD_Y_sub : FD_Y (1 / y₀) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (1 / y₀) := by
    intro p hp
    rw [FD_Y_eq_FD_inter] at hp
    have hx_b := abs_le.mp hp.1.2.2
    exact ⟨⟨by linarith, hx_b.2⟩, ⟨le_trans hsqrt3_ge_half (FD_im_ge hp.1), hp.2⟩⟩
  have hinv_y_val : ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) (1 / y₀),
      (1 : ℝ) / p.2 = Real.log (2 / y₀) := by
    have hint' : Integrable (fun p : ℝ × ℝ => (1 : ℝ) / p.2)
        ((volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))).prod
          (volume.restrict (Set.Icc (1 / 2 : ℝ) (1 / y₀)))) := by
      have h1 := hinv_y_int
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
      exact h1
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint']
    have hinner : ∀ y ∈ Set.Icc (1 / 2 : ℝ) (1 / y₀),
        ∫ _x in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) / y = y⁻¹ := by
      intro y _
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.toReal_ofReal zero_le_one, one_mul, one_div]
    rw [setIntegral_congr_fun measurableSet_Icc hinner, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : (1 / 2 : ℝ) ≤ 1 / y₀),
      integral_inv_of_pos (by norm_num) (by positivity)]
    congr 1; field_simp [hy₀.ne']
  have hmain_part : |∫ p in FD_Y (1 / y₀),
      ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2| ≤
      4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := by
    have hFD_Y_sub_FD : FD_Y (1 / y₀) ⊆ FD := FD_Y_subset_FD (1 / y₀)
    have hdom_int : IntegrableOn
        (fun p : ℝ × ℝ => (4 * y₀ ^ (-1 / 2 : ℝ)) *
          ((t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2)))
        (FD_Y (1 / y₀)) volume :=
      (((hu_sq_FD_int.mono_set hFD_Y_sub_FD).const_mul (t / 2)).add
        ((hinv_y_int.mono_set hFD_Y_sub).const_mul (1 / (2 * t)))).const_mul _
    have hpt : ∀ p ∈ FD_Y (1 / y₀),
        |((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2| ≤
          (4 * y₀ ^ (-1 / 2 : ℝ)) *
            ((t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2)) := by
      intro p hp
      have hpFD : p ∈ FD := hFD_Y_sub_FD hp
      have hy_ge : 1 / 2 ≤ p.2 := le_trans hsqrt3_ge_half (FD_im_ge hpFD)
      have hy_pos : 0 < p.2 := hpFD.1
      have happrox := Mhalf_approx (x := p.1) hy_ge hy₀
      have hrt_eq : Real.sqrt (p.2 / y₀) = y₀ ^ (-1 / 2 : ℝ) * Real.sqrt p.2 := by
        rw [Real.sqrt_div hy_pos.le, Real.sqrt_eq_rpow y₀, div_eq_mul_inv,
          ← Real.rpow_neg hy₀.le, mul_comm]
        congr 2; norm_num
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg p.2)]
      have hamgm : |uFn f p| * Real.sqrt p.2 / p.2 ^ 2 ≤
          (t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2) := by
        have hsq_nn : 0 ≤ (t * (|uFn f p| / p.2) - 1 / Real.sqrt p.2) ^ 2 := sq_nonneg _
        have hdiv_t : 0 ≤ (t * (|uFn f p| / p.2) - 1 / Real.sqrt p.2) ^ 2 / (2 * t) :=
          div_nonneg hsq_nn (by positivity)
        have hsq_u : |uFn f p| ^ 2 = (uFn f p) ^ 2 := sq_abs _
        have hsq_y : (Real.sqrt p.2) ^ 2 = p.2 := Real.sq_sqrt hy_pos.le
        have hrt_ne : Real.sqrt p.2 ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
        have hexp : (t * (|uFn f p| / p.2) - 1 / Real.sqrt p.2) ^ 2 / (2 * t) =
            (t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2) -
              |uFn f p| * Real.sqrt p.2 / p.2 ^ 2 := by
          field_simp [ht_pos.ne', hy_pos.ne', hrt_ne]
          rw [sub_sq, mul_pow, mul_pow, hsq_u, hsq_y]
          ring
        linarith
      calc |(Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀| * |uFn f p| / p.2 ^ 2
          ≤ (4 * Real.sqrt (p.2 / y₀)) * |uFn f p| / p.2 ^ 2 := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right happrox (abs_nonneg _)) (sq_nonneg _)
        _ = (4 * y₀ ^ (-1 / 2 : ℝ)) * (|uFn f p| * Real.sqrt p.2 / p.2 ^ 2) := by
            rw [hrt_eq]; ring
        _ ≤ (4 * y₀ ^ (-1 / 2 : ℝ)) *
              ((t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2)) :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
    have hint_le : ∫ p in FD_Y (1 / y₀),
          |((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2| ≤
        (4 * y₀ ^ (-1 / 2 : ℝ)) * ((t / 2) * L2 + (1 / (2 * t)) * Real.log (2 / y₀)) := by
      calc ∫ p in FD_Y (1 / y₀),
            |((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2|
          ≤ ∫ p in FD_Y (1 / y₀), (4 * y₀ ^ (-1 / 2 : ℝ)) *
              ((t / 2) * ((uFn f p) ^ 2 / p.2 ^ 2) + (1 / (2 * t)) * ((1 : ℝ) / p.2)) :=
            setIntegral_mono_on (hdiff_int.mono_set hFD_Y_sub_FD).abs hdom_int (hmeas_FD_Y _) hpt
        _ = (4 * y₀ ^ (-1 / 2 : ℝ)) *
              ((t / 2) * (∫ p in FD_Y (1 / y₀), (uFn f p) ^ 2 / p.2 ^ 2) +
                (1 / (2 * t)) * (∫ p in FD_Y (1 / y₀), (1 : ℝ) / p.2)) := by
            rw [integral_const_mul, integral_add
              ((hu_sq_FD_int.mono_set hFD_Y_sub_FD).const_mul _)
              ((hinv_y_int.mono_set hFD_Y_sub).const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ (4 * y₀ ^ (-1 / 2 : ℝ)) * ((t / 2) * L2 + (1 / (2 * t)) * Real.log (2 / y₀)) := by
            have hle_L2 : ∫ p in FD_Y (1 / y₀), (uFn f p) ^ 2 / p.2 ^ 2 ≤ L2 :=
              setIntegral_mono_set hu_sq_FD_int
                (Filter.Eventually.of_forall fun p => div_nonneg (sq_nonneg _) (sq_nonneg _))
                hFD_Y_sub_FD.eventuallyLE
            have hle_log : ∫ p in FD_Y (1 / y₀), (1 : ℝ) / p.2 ≤ Real.log (2 / y₀) := by
              rw [← hinv_y_val]
              refine setIntegral_mono_set hinv_y_int ?_ hFD_Y_sub.eventuallyLE
              filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
              exact div_nonneg zero_le_one (by linarith [hp.2.1])
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hle_L2 (by positivity))
                (mul_le_mul_of_nonneg_left hle_log (by positivity))) (by positivity)
    have ht_opt : (t / 2) * L2 + (1 / (2 * t)) * Real.log (2 / y₀) ≤
        Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := by
      have hL1_pos : 0 < L2 + 1 := by linarith
      have h1 : (t / 2) * L2 ≤ (t / 2) * (L2 + 1) := by nlinarith
      have h2 : (t / 2) * (L2 + 1) + (1 / (2 * t)) * Real.log (2 / y₀) =
          Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := by
        have ht_sq : t ^ 2 = Real.log (2 / y₀) / (L2 + 1) :=
          Real.sq_sqrt (div_nonneg hlog_pos.le hL1_pos.le)
        have htmul : t * (L2 + 1) = Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := by
          have hsq : (t * (L2 + 1)) ^ 2 = (Real.sqrt ((L2 + 1) * Real.log (2 / y₀))) ^ 2 := by
            rw [mul_pow, ht_sq, Real.sq_sqrt (by positivity)]
            field_simp [hL1_pos.ne']
          nlinarith [mul_pos ht_pos hL1_pos, Real.sqrt_nonneg ((L2 + 1) * Real.log (2 / y₀))]
        have hdiv : Real.log (2 / y₀) / t = t * (L2 + 1) := by
          rw [div_eq_iff ht_pos.ne']
          have : t * (L2 + 1) * t = t ^ 2 * (L2 + 1) := by ring
          rw [this, ht_sq]; field_simp [hL1_pos.ne']
        calc (t / 2) * (L2 + 1) + (1 / (2 * t)) * Real.log (2 / y₀)
            = (t * (L2 + 1) + Real.log (2 / y₀) / t) / 2 := by ring
          _ = (t * (L2 + 1) + t * (L2 + 1)) / 2 := by rw [hdiv]
          _ = t * (L2 + 1) := by ring
          _ = Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := htmul
      linarith
    exact le_trans abs_integral_le_integral_abs
      (le_trans hint_le (mul_le_mul_of_nonneg_left ht_opt (by positivity)))
  rw [hI_split]
  have htri := abs_add_le
    (∫ p in FD_Y (1 / y₀), ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2)
    (∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi (1 / y₀),
      ((Mhalf p.1 p.2 y₀ : ℝ) - (Real.pi / 2) / y₀) * uFn f p / p.2 ^ 2)
  linarith

private lemma c2_eq_zero {f : ℂ → ℂ} {eigenvalue c₂ : ℝ}
    (hlam_lt : eigenvalue < 1 / 4)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hmap_toProd : Measure.map toProd (volume.comap UpperHalfPlane.coe) =
      volume.restrict {p : ℝ × ℝ | 0 < p.2})
    (hu_cont : ∀ p : ℝ × ℝ, 0 < p.2 → ContinuousAt (uFn f) p)
    (hint_uhp : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → S ⊆ {p : ℝ × ℝ | 0 < p.2} →
      ∀ {g : ℝ × ℝ → ℝ},
      IntegrableOn (fun z : ℍ => g (toProd z)) (toProd ⁻¹' S) volume ↔
        IntegrableOn (fun p : ℝ × ℝ => g p / p.2 ^ 2) S volume)
    (hset_uhp : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S → S ⊆ {p : ℝ × ℝ | 0 < p.2} →
      ∀ (g : ℝ × ℝ → ℝ),
      ∫ z in toProd ⁻¹' S, g (toProd z) ∂volume = ∫ p in S, g p / p.2 ^ 2 ∂volume)
    (hpre_FD : toProd ⁻¹' FD = ModularGroup.fd)
    (hmeas_FD : MeasurableSet FD)
    (hmeas_FD_Y : ∀ Y : ℝ, MeasurableSet (FD_Y Y))
    (hu_FD_int : IntegrableOn (fun p : ℝ × ℝ => uFn f p / p.2 ^ 2) FD volume)
    (hu_sq_FD_int : IntegrableOn (fun p : ℝ × ℝ => (uFn f p) ^ 2 / p.2 ^ 2) FD volume)
    (hFD_zero : ∫ p in FD, uFn f p / p.2 ^ 2 = 0)
    (ha0 : ∀ y : ℝ, 0 < y → a0 f y = c₂ * y ^ (1 - (1 / 2 + Real.sqrt (1 / 4 - eigenvalue)))) :
    c₂ = 0 := by
  set s : ℝ := 1 / 2 + Real.sqrt (1 / 4 - eigenvalue)
  have hdisc : 0 < 1 / 4 - eigenvalue := by linarith
  have hα_pos : 0 < s - 1 / 2 := by
    have : 0 < Real.sqrt (1 / 4 - eigenvalue) := Real.sqrt_pos.mpr hdisc
    dsimp only [s]; linarith
  set α : ℝ := s - 1 / 2
  have hs_pos : 0 < s := by dsimp only [α] at hα_pos; linarith
  have hsqrt3_half_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hsqrt3_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  set C₀ : ℝ := ∫ p in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1,
    |uFn f p| / p.2 ^ 2
  have hC₀_int : IntegrableOn (fun p : ℝ × ℝ => |uFn f p| / p.2 ^ 2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1) volume := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) fun p hp => ?_
    have hy : 0 < p.2 := lt_of_lt_of_le hsqrt3_half_pos hp.2.1
    exact ((continuous_abs.continuousAt.comp (hu_cont p hy)).div
      (continuous_snd.continuousAt.pow 2) (pow_ne_zero 2 hy.ne')).continuousWithinAt
  have hC₀_nn : 0 ≤ C₀ := setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc)
    fun p _ => div_nonneg (abs_nonneg _) (sq_nonneg _)
  set L2 : ℝ := ∫ p in FD, (uFn f p) ^ 2 / p.2 ^ 2
  have hL2_nn : 0 ≤ L2 := setIntegral_nonneg hmeas_FD fun p _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmain : ∀ y₀ : ℝ, 0 < y₀ → y₀ ≤ 1 / 4 →
      |c₂| / s ≤ C₀ * y₀ ^ α + (Real.pi * |c₂| / (2 * s)) * y₀ ^ (2 * α) +
        4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (α / 2) := by
    intro y₀ hy₀ hy₀_le
    set K : ℕ := ⌊1 / Real.sqrt y₀⌋₊
    set I : ℝ := ∫ p in FD, (Mhalf p.1 p.2 y₀ : ℝ) * uFn f p / p.2 ^ 2
    have hK_le : (K : ℝ) ≤ y₀ ^ (-1 / 2 : ℝ) := by
      have h1 : (K : ℝ) ≤ 1 / Real.sqrt y₀ := Nat.floor_le (by positivity)
      have h2 : 1 / Real.sqrt y₀ = y₀ ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hy₀.le]
        congr 1; norm_num
      linarith
    have hlower : (|c₂| / s) * y₀ ^ (-s) - C₀ * y₀ ^ (-1 / 2 : ℝ) ≤ |I| := by
      have hunf : I = ∑ k ∈ Finset.Icc 1 K, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2 :=
        unfolding_Mhalf hy₀ hinv hmap_toProd hu_cont hint_uhp hset_uhp hpre_FD hmeas_FD hu_FD_int
      rw [hunf]
      set G : Finset ℕ := (Finset.Icc 1 K).filter (fun k => (k : ℝ) ^ 2 * y₀ ≤ Real.sqrt 3 / 2)
      set B : Finset ℕ := (Finset.Icc 1 K).filter (fun k => ¬ ((k : ℝ) ^ 2 * y₀ ≤ Real.sqrt 3 / 2))
      have hsplit : ∑ k ∈ Finset.Icc 1 K, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2 =
          (∑ k ∈ G, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2) +
          (∑ k ∈ B, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have h1_mem_K : 1 ∈ Finset.Icc 1 K := by
        rw [Finset.mem_Icc]
        refine ⟨le_rfl, Nat.le_floor ?_⟩
        rw [Nat.cast_one, le_div_iff₀ (Real.sqrt_pos.mpr hy₀), one_mul]
        calc Real.sqrt y₀ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hy₀_le
          _ ≤ 1 := by
            have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            linarith
      have h1_mem_G : 1 ∈ G := by
        rw [Finset.mem_filter]
        refine ⟨h1_mem_K, ?_⟩
        push_cast; linarith [hsqrt3_ge_half]
      have hG_val : |∑ k ∈ G, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2| ≥
          (|c₂| / s) * y₀ ^ (-s) := by
        have hG_eq : ∑ k ∈ G, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2 =
            (c₂ / s) * ∑ k ∈ G, ((k : ℝ) ^ 2 * y₀) ^ (-s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hk
          have hk_pos : 0 < k := hk.1.1
          exact setIntegral_S_sub_R_eq hs_pos (by positivity) hk.2 hu_cont hu_FD_int hFD_zero
            (hmeas_FD_Y 1) ha0
        rw [hG_eq, abs_mul, abs_div, abs_of_pos hs_pos]
        have hsum_ge : y₀ ^ (-s) ≤ ∑ k ∈ G, ((k : ℝ) ^ 2 * y₀) ^ (-s) := by
          have := Finset.single_le_sum
            (f := fun k : ℕ => ((k : ℝ) ^ 2 * y₀) ^ (-s))
            (fun k _ => Real.rpow_nonneg (by positivity) (-s)) h1_mem_G
          simpa using this
        rw [abs_of_nonneg (le_trans (Real.rpow_nonneg hy₀.le _) hsum_ge)]
        exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hB_bound : |∑ k ∈ B, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2| ≤
          C₀ * y₀ ^ (-1 / 2 : ℝ) := by
        calc |∑ k ∈ B, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2|
            ≤ ∑ k ∈ B, |∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ B, C₀ := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_filter] at hk
              have hgt : Real.sqrt 3 / 2 < (k : ℝ) ^ 2 * y₀ := not_le.mp hk.2
              have hsub_C : S_sub_R ((k : ℝ) ^ 2 * y₀) ⊆
                  Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) 1 := by
                rintro ⟨x, y⟩ ⟨hx, hsq, hy⟩
                refine ⟨⟨hx.1, hx.2.le⟩, ⟨le_trans hgt.le hy, ?_⟩⟩
                nlinarith [sq_nonneg x, lt_of_lt_of_le hsqrt3_half_pos (le_trans hgt.le hy)]
              calc |∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2|
                  ≤ ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), |uFn f p / p.2 ^ 2| :=
                    abs_integral_le_integral_abs
                _ = ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), |uFn f p| / p.2 ^ 2 := by
                    refine setIntegral_congr_fun (measurableSet_S_sub_R _) fun p _ => ?_
                    rw [abs_div, abs_of_nonneg (sq_nonneg p.2)]
                _ ≤ C₀ := setIntegral_mono_set hC₀_int
                    (Filter.Eventually.of_forall fun p => div_nonneg (abs_nonneg _) (sq_nonneg _))
                    hsub_C.eventuallyLE
          _ = (B.card : ℝ) * C₀ := by simp
          _ ≤ (K : ℝ) * C₀ := by
              have hBc : B.card ≤ K := by
                calc B.card ≤ (Finset.Icc 1 K).card := Finset.card_filter_le _ _
                  _ = K := by simp
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBc) hC₀_nn
          _ ≤ C₀ * y₀ ^ (-1 / 2 : ℝ) := by nlinarith
      have hrev := abs_sub_abs_le_abs_add
        (∑ k ∈ G, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2)
        (∑ k ∈ B, ∫ p in S_sub_R ((k : ℝ) ^ 2 * y₀), uFn f p / p.2 ^ 2)
      linarith
    have hupper : |I| ≤ (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) +
        4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) :=
      Mhalf_upper_bound hs_pos hy₀ hy₀_le hmeas_FD hmeas_FD_Y hu_FD_int hu_sq_FD_int hFD_zero ha0
    have hcomb : (|c₂| / s) * y₀ ^ (-s) ≤ C₀ * y₀ ^ (-1 / 2 : ℝ) +
        (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) +
        4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) := by linarith
    have hlog_bd : Real.log (2 / y₀) ≤ (2 ^ α / α) * y₀ ^ (-α) := by
      have h1 : Real.log ((2 / y₀) ^ α) ≤ (2 / y₀) ^ α - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) α)
      rw [Real.log_rpow (by positivity), Real.div_rpow (by norm_num) hy₀.le,
        div_eq_mul_inv (2 ^ α) (y₀ ^ α), ← Real.rpow_neg hy₀.le] at h1
      have h2 : α * Real.log (2 / y₀) ≤ 2 ^ α * y₀ ^ (-α) := by linarith
      rw [← le_div_iff₀' hα_pos] at h2
      linarith [show 2 ^ α * y₀ ^ (-α) / α = (2 ^ α / α) * y₀ ^ (-α) by ring]
    have hrt_log : Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) ≤
        Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (-α / 2) := by
      have h1 : (L2 + 1) * Real.log (2 / y₀) ≤ (L2 + 1) * ((2 ^ α / α) * y₀ ^ (-α)) :=
        mul_le_mul_of_nonneg_left hlog_bd (by linarith)
      calc Real.sqrt ((L2 + 1) * Real.log (2 / y₀))
          ≤ Real.sqrt ((L2 + 1) * ((2 ^ α / α) * y₀ ^ (-α))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * Real.sqrt (y₀ ^ (-α)) := by
            rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by positivity), mul_assoc]
        _ = Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (-α / 2) := by
            rw [Real.sqrt_eq_rpow (y₀ ^ (-α)), ← Real.rpow_mul hy₀.le]
            congr 2; ring
    have hmul_ys := mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hy₀.le s)
    have hlhs_eq : (|c₂| / s) * y₀ ^ (-s) * y₀ ^ s = |c₂| / s := by
      rw [mul_assoc, ← Real.rpow_add hy₀, neg_add_cancel, Real.rpow_zero, mul_one]
    have ht1_eq : C₀ * y₀ ^ (-1 / 2 : ℝ) * y₀ ^ s = C₀ * y₀ ^ α := by
      rw [mul_assoc, ← Real.rpow_add hy₀]; congr 2; dsimp only [α]; ring
    have ht2_eq : (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) * y₀ ^ s =
        (Real.pi * |c₂| / (2 * s)) * y₀ ^ (2 * α) := by
      rw [mul_assoc, ← Real.rpow_add hy₀]; congr 2; dsimp only [α]; ring
    have ht3_le : 4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) * y₀ ^ s ≤
        4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (α / 2) := by
      have hstep1 : 4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) * y₀ ^ s ≤
          4 * y₀ ^ (-1 / 2 : ℝ) * (Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (-α / 2)) * y₀ ^ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrt_log (by positivity)) (Real.rpow_nonneg hy₀.le s)
      have hpow_comb : y₀ ^ (-1 / 2 : ℝ) * y₀ ^ (-α / 2) * y₀ ^ s = y₀ ^ (α / 2) := by
        rw [← Real.rpow_add hy₀, ← Real.rpow_add hy₀]; congr 1; dsimp only [α]; ring
      calc 4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) * y₀ ^ s
          ≤ 4 * y₀ ^ (-1 / 2 : ℝ) * (Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (-α / 2)) * y₀ ^ s :=
            hstep1
        _ = 4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * (y₀ ^ (-1 / 2 : ℝ) * y₀ ^ (-α / 2) * y₀ ^ s) := by
            ring
        _ = 4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * y₀ ^ (α / 2) := by rw [hpow_comb]
    have hexp : (C₀ * y₀ ^ (-1 / 2 : ℝ) + (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) +
        4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀))) * y₀ ^ s =
        C₀ * y₀ ^ (-1 / 2 : ℝ) * y₀ ^ s + (Real.pi * |c₂| / (2 * s)) * y₀ ^ (s - 1) * y₀ ^ s +
        4 * y₀ ^ (-1 / 2 : ℝ) * Real.sqrt ((L2 + 1) * Real.log (2 / y₀)) * y₀ ^ s := by ring
    linarith
  have htend_y0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_pow : ∀ β : ℝ, 0 < β →
      Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 4)) ^ β) atTop (𝓝 0) := by
    intro β hβ
    have h0 := (Real.continuous_rpow_const hβ.le).continuousAt.tendsto.comp htend_y0
    simpa [Function.comp_def, Real.zero_rpow hβ.ne'] using h0
  have htend_rhs : Tendsto (fun n : ℕ =>
      C₀ * ((1 : ℝ) / ((n : ℝ) + 4)) ^ α +
      (Real.pi * |c₂| / (2 * s)) * ((1 : ℝ) / ((n : ℝ) + 4)) ^ (2 * α) +
      4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α) * ((1 : ℝ) / ((n : ℝ) + 4)) ^ (α / 2))
      atTop (𝓝 0) := by
    have h1 := (htend_pow α hα_pos).const_mul C₀
    have h2 := (htend_pow (2 * α) (by linarith)).const_mul (Real.pi * |c₂| / (2 * s))
    have h3 := (htend_pow (α / 2) (by linarith)).const_mul
      (4 * Real.sqrt (L2 + 1) * Real.sqrt (2 ^ α / α))
    simpa using (h1.add h2).add h3
  have hle_zero : |c₂| / s ≤ 0 := by
    refine ge_of_tendsto htend_rhs (Filter.Eventually.of_forall fun n => ?_)
    have hy_pos : 0 < (1 : ℝ) / ((n : ℝ) + 4) := by positivity
    have hy_le : (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hmain _ hy_pos hy_le
  have habs_le : |c₂| ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hle_zero hs_pos.le
    rw [div_mul_cancel₀ _ hs_pos.ne', zero_mul] at this
    exact this
  exact abs_nonpos_iff.mp habs_le


private lemma roelcke_no_exceptional_eigenvalue {f : ℂ → ℂ} {eigenvalue : ℝ}
    (hlam_pos : 0 < eigenvalue) (hlam_lt : eigenvalue < 1 / 4)
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hne0 : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hinv : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hint : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd)
    (hlap : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) :
    False := by
  obtain ⟨c₂, hc₂⟩ := a0_eq_c2_rpow hlam_lt hf hf_real hinv hint hlap
  have hc₂_zero : c₂ = 0 :=
    c2_eq_zero hlam_lt hinv map_comap_toProd (fun p hp => (uFn_contDiffAt hf hp).continuousAt)
      (@integrableOn_uhp_iff) (@setIntegral_uhp_eq) preimage_FD_eq_fd measurableSet_FD
      measurableSet_FD_Y (integrableOn_uFn_FD hf hf_real hint) (integrableOn_uFn_sq_FD hf_real hint)
      (integral_uFn_FD_eq_zero hlam_pos hlam_lt hf hf_real hinv hint hlap) hc₂
  have ha0_zero : ∀ y : ℝ, 0 < y → a0 f y = 0 := fun y hy => by
    rw [hc₂ y hy, hc₂_zero, zero_mul]
  exact contradiction_of_c2_zero hlam_pos hlam_lt hf hf_real hne0 hinv hint hlap ha0_zero

end SelbergProof

section Solution
open MeasureTheory
open scoped MatrixGroups UpperHalfPlane

theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R1_H1_R1.H1 := by
  intro Γ hΓ _hcong f eigenvalue hlam_pos hlam_lt hf hf_real hne0 _hnonconst hinv hint hlap
  have hinv_all : ∀ (g : SL(2, ℤ)) (z : ℍ), f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ) := by
    intro g z
    exact hinv ⟨g, hΓ.symm ▸ Subgroup.mem_top g⟩ z
  have hint1 : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd := by
    simpa only [one_smul] using hint 1
  exact SelbergProof.roelcke_no_exceptional_eigenvalue hlam_pos (by linarith) hf hf_real hne0
    hinv_all hint1 hlap

end Solution
