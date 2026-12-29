import OMAStatements.S_march_young_kinetic_energy_upper_bound_three_dimensions
import Mathlib
open OMA.S_march_young_kinetic_energy_upper_bound_three_dimensions
open MeasureTheory Set Metric Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace MY

/-!
证明的核心是构造单位向量场，乘上密度的平方根后给出轨道。
先把质量集中到一族互不重叠的光滑函数的平台区。在每块内安排一个虚部方向，
通过选择旋转角消去实部与虚部的积分交叉项。实部只需承担少量剩余质量，
可让它的 Gram 矩阵 A 满足 A ≤ I/2。在各块上，虚部质量 wₖ ≤ 1/2，
而总质量为 tr(I − A)。因此能选取单位向量 vₖ，使 ∑ wₖ vₖ vₖᵀ = I − A。
由于不同块的虚部不会同时非零，选取这些方向时保持逐点模长以及导数平方和。

所有截断尺度都由当前剩余质量决定。每次截断的能量代价由所移走的
Thomas–Fermi 积分控制，逐步相加后得到与轨道数无关的常数。
-/

def D (f : E3 → ℝ) (a : Fin 3) (x : E3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single a 1)
def TF (ρ : E3 → ℝ) (x : E3) : ℝ := ρ x ^ (5 / 3 : ℝ)
def mass (ρ : E3 → ℝ) : ℝ := ∫ x, ρ x
def wt (ρ f : E3 → ℝ) : ℝ := ∫ x, ρ x * f x
def en {ι : Type} [Fintype ι] (ρ : E3 → ℝ) (f : ι → E3 → ℝ) (a : Fin 3) : ℝ :=
  ∫ x, ρ x * ∑ i, (D (f i) a x)^2
def Reg (f : E3 → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ C : ℝ, ∀ a x, |D f a x| ≤ C
def Good (ρ : E3 → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ Integrable (TF ρ)

def Cuts : Prop := ∀ (b ε : ℝ), 0 < b → 0 < ε →
    ∃ d C : ℝ, 0 < d ∧ d ≤ b ∧ 0 < C ∧ ∀ (ρ : E3 → ℝ), Good ρ → b ≤ mass ρ →
      ∃ u : E3 → ℝ, Reg u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        d ≤ (∫ x in {x | u x = 1}, ρ x) ∧
        (∫ x in {x | u x ≠ 0}, ρ x) ≤ b ∧
        (∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) ≤ ε * d ∧
        ∀ a, (∫ x, ρ x * (D u a x)^2) ≤ C * ∫ x in {x | u x = 1}, TF ρ x

def Sparse {ι : Type} (f : ι → E3 → ℝ) : Prop :=
  ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j
def quad {ι : Type} [Fintype ι] (ρ : E3 → ℝ) (f : ι → E3 → ℝ) (u : ι → ℝ) : ℝ :=
  wt ρ (fun x => (∑ i, u i * f i x)^2)

def Pockets : Prop := ∀ (b ε : ℝ), 0 < b → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : E3 → ℝ), Good ρ → 1 ≤ mass ρ →
      ∃ (m : ℕ) (f : Fin m → E3 → ℝ),
        (∀ i, Reg (f i)) ∧ (∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) ∧ Sparse f ∧
        (∀ i, (∫ x in {x | f i x ≠ 0}, ρ x) ≤ b) ∧
        mass ρ - (∑ i, ∫ x in {x | f i x = 1}, ρ x) ≤ ε * mass ρ ∧
        ∀ a, en ρ f a ≤ C * mass (TF ρ)

def Back : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : E3 → ℝ), Good ρ → ∀ (n : ℕ), 1 ≤ n →
      mass ρ ≤ (n : ℝ) / 64 →
      ∃ h : Fin n → E3 → ℝ, (∀ i, Reg (h i)) ∧
        (∀ x, ∑ i, (h i x)^2 = 1) ∧
        (∀ u, quad ρ h u ≤ (1/4:ℝ) * ∑ i, (u i)^2) ∧
        ∀ a, en ρ h a ≤ C * mass (TF ρ)

def Grouping : Prop :=
  ∀ {m n : ℕ}, 1 ≤ n → ∀ (w : Fin m → ℝ),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1/64) → (∑ i, w i) ≤ (n:ℝ)/64 →
      ∃ g : Fin m → Fin n, ∀ u : Fin n → ℝ,
        (∑ i, w i * (u (g i))^2) ≤ (1/32:ℝ) * ∑ j, (u j)^2

def Rotate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (ρ f : E3 → ℝ), Good ρ → Reg f →
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    ∃ t p s : E3 → ℝ, Reg t ∧ Reg p ∧ Reg s ∧
      (∀ x, f x = 0 → t x = 1 ∧ p x = 0 ∧ s x = 0) ∧
      (∀ x, f x = 1 → t x = 0) ∧
      (∀ x, (t x)^2 + (p x)^2 + (s x)^2 = 1) ∧
      (∀ x, t x * s x = 0) ∧ wt ρ (fun x => p x * s x) = 0 ∧
      wt ρ (fun x => (p x)^2) ≤ 4 * ((∫ x in {x | f x ≠ 0}, ρ x) -
        (∫ x in {x | f x = 1}, ρ x)) ∧
      ∀ a x, (D t a x)^2 + (D p a x)^2 + (D s a x)^2 ≤ C * (D f a x)^2

def Prepared {m n : ℕ} (ρ : E3 → ℝ) (r : Fin n → E3 → ℝ) (s : Fin m → E3 → ℝ) : Prop :=
  (∀ i, Reg (r i)) ∧ (∀ k, Reg (s k)) ∧ Sparse s ∧
  (∀ x, (∑ i, (r i x)^2) + (∑ k, (s k x)^2) = 1) ∧
  (∀ i k, wt ρ (fun x => r i x * s k x) = 0) ∧
  (∀ k, wt ρ (fun x => (s k x)^2) ≤ 1/2) ∧
  (∀ u, quad ρ r u ≤ (1/2:ℝ) * ∑ i, (u i)^2)

def Tpart {m : ℕ} (t : Fin m → E3 → ℝ) (x : E3) := 1 + ∑ k, (t k x - 1)
def Assembled {m : ℕ} (ρ : E3 → ℝ) (t p s : Fin m → E3 → ℝ) : Prop :=
  (∀ i, Reg (t i)) ∧ (∀ i, Reg (p i)) ∧ (∀ i, Reg (s i)) ∧
  (∀ x i j, (t i x ≠ 1 ∨ p i x ≠ 0 ∨ s i x ≠ 0) →
            (t j x ≠ 1 ∨ p j x ≠ 0 ∨ s j x ≠ 0) → i = j) ∧
  (∀ i x, (t i x)^2 + (p i x)^2 + (s i x)^2 = 1) ∧
  (∀ i x, t i x * s i x = 0) ∧ (∀ i, wt ρ (fun x => p i x * s i x) = 0) ∧
  (∀ i, wt ρ (fun x => (s i x)^2) ≤ 1/2)
def SparseD : Prop := ∀ {m : ℕ} (s : Fin m → E3 → ℝ), (∀ i, Reg (s i)) → Sparse s →
  ∀ a, Sparse (fun i => D (s i) a)
def Combine : Prop := ∀ {m n l : ℕ} (ρ : E3 → ℝ) (t p s : Fin m → E3 → ℝ)
    (h : Fin n → E3 → ℝ) (g : Fin m → Fin l), Good ρ → Assembled ρ t p s →
    (∀ j, Reg (h j)) → (∀ x, ∑ j, (h j x)^2 = 1) →
    (∀ u, quad (fun x => ρ x * (Tpart t x)^2) h u ≤ (1/4:ℝ) * ∑ j, (u j)^2) →
    (∀ u : Fin l → ℝ, (∑ i, wt ρ (fun x => (p i x)^2) * (u (g i))^2) ≤ (1/32:ℝ) * ∑ j, (u j)^2) →
    ∃ r : Fin (n+l) → E3 → ℝ, Prepared ρ r s ∧
      ∀ a, en ρ r a ≤ 2 * (en ρ t a + en ρ p a + en (fun x => ρ x * (Tpart t x)^2) h a)

/- 用非负方差证明归一化卷积的 L² 收缩性。 -/
section
open scoped Convolution
open ContinuousLinearMap

namespace Young

set_option maxHeartbeats 800000 in
lemma square_le (φ : ContDiffBump (0 : E3)) {f : E3 → ℝ}
    (hf : MemLp f 2) (x : E3) :
    ((φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f) x)^2 ≤
      (φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] (fun y => f y ^ 2)) x := by
  let ψ := φ.normed volume
  let c := (ψ ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f) x
  have h₀ : Integrable ψ := φ.integrable_normed
  have h₁ : Integrable (fun y => ψ y * f (x - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hf.locallyIntegrable (by norm_num)) x
  have h₂ : Integrable (fun y => ψ y * f (x - y)^2) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed hf.integrable_sq.locallyIntegrable x
  have heq : (fun y => ψ y * (f (x-y) - c)^2) =
      (fun y => ψ y * f (x-y)^2 - (ψ y * f (x-y)) * (2*c) + ψ y * c^2) := by
    funext y
    ring
  have hn : 0 ≤ ∫ y, ψ y * (f (x-y) - c)^2 :=
    integral_nonneg fun y => mul_nonneg (φ.nonneg_normed y) (sq_nonneg _)
  have hsub : Integrable (fun y => ψ y * f (x-y)^2 - (ψ y * f (x-y)) * (2*c)) :=
    h₂.sub (h₁.mul_const (2*c))
  rw [heq, integral_add hsub (h₀.mul_const (c^2)),
    integral_sub h₂ (h₁.mul_const (2*c)), integral_mul_const, integral_mul_const] at hn
  have hm : ∫ y, ψ y = 1 := φ.integral_normed
  have hc : ∫ y, ψ y * f (x-y) = c := rfl
  rw [hm, hc] at hn
  change c^2 ≤ ∫ y, ψ y * f (x-y)^2
  nlinarith

end Young

set_option maxHeartbeats 800000 in
theorem youngBump (φ : ContDiffBump (0 : E3)) {f : E3 → ℝ} (hf : MemLp f 2) :
    eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f) 2 volume ≤ eLpNorm f 2 volume := by
  let g := φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f
  let q := φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] (fun y => f y^2)
  have hg : Continuous g := φ.hasCompactSupport_normed.continuous_convolution_left
    (lsmul ℝ ℝ) φ.continuous_normed (hf.locallyIntegrable (by norm_num))
  have hq : Integrable q := φ.integrable_normed.integrable_convolution
    (lsmul ℝ ℝ) hf.integrable_sq
  have hbound : ∀ x, g x ^ 2 ≤ q x := Young.square_le φ hf
  have hgsq : Integrable (fun x => g x ^ 2) := hq.mono'
    (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x))] using hbound x)
  have hgm : MemLp g 2 := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgsq
  have hi : (∫ x, g x^2) ≤ ∫ x, f x^2 := by
    calc
      (∫ x, g x^2) ≤ ∫ x, q x := integral_mono hgsq hq hbound
      _ = ∫ x, f x^2 := by
        rw [show q = _ from rfl, integral_convolution (lsmul ℝ ℝ)
          φ.integrable_normed hf.integrable_sq, φ.integral_normed]
        simp
  change eLpNorm g 2 volume ≤ eLpNorm f 2 volume
  rw [hgm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg _) hi (by positivity)

end

/- 将弱导数转到光滑卷积上，再截断，利用 Sobolev 不等式及 Fatou 引理。 -/
section
namespace Sob

theorem sqrt_memLp_two {ρ : E3 → ℝ}
    (hf : H1 (fun x => (Real.sqrt (ρ x) : ℂ))) :
    MemLp (fun x => Real.sqrt (ρ x)) 2 := by
  simpa using hf.1.re

theorem density_integrable {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : H1 (fun x => (Real.sqrt (ρ x) : ℂ))) : Integrable ρ := by
  have h := (sqrt_memLp_two hf).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hp _)] using h

def IsRealWeakGrad (f : E3 → ℝ) (g : Fin 3 → E3 → ℝ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a : Fin 3,
    ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single a 1) =
      -∫ x, g a x * φ x

theorem real_weak_gradient {f : E3 → ℝ}
    (hf : H1 (fun x => (f x : ℂ))) :
    ∃ g : Fin 3 → E3 → ℝ, (∀ a, MemLp (g a) 2) ∧ IsRealWeakGrad f g := by
  obtain ⟨g, hg, hw⟩ := hf.2
  refine ⟨fun a x => (g a x).re, fun a => (hg a).re, ?_⟩
  intro φ hφ hc a
  have hi : Integrable (fun x => g a x * (φ x : ℂ)) := by
    have h := ((hg a).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hc
    simpa only [Complex.real_smul, mul_comm] using h
  have hre : (∫ x, g a x * (φ x : ℂ)).re = ∫ x, (g a x).re * φ x := by
    have hr := integral_re hi
    change (∫ x, (g a x * (φ x : ℂ)).re) = (∫ x, g a x * (φ x : ℂ)).re at hr
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hr.symm
  have h := congrArg Complex.re (hw φ hφ hc a)
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re,
    Complex.neg_re, hre, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using h

theorem weak_gradient_shift {f : E3 → ℝ} {g : Fin 3 → E3 → ℝ}
    (hw : IsRealWeakGrad f g) {ψ : E3 → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) (x : E3) (a : Fin 3) :
    (∫ y, f y * fderiv ℝ ψ (x - y) (EuclideanSpace.single a 1)) =
      ∫ y, g a y * ψ (x - y) := by
  have ht : ContDiff ℝ 1 (fun y : E3 => ψ (x - y)) :=
    hψ.comp (contDiff_const.sub contDiff_id)
  have htc : HasCompactSupport (fun y : E3 => ψ (x - y)) :=
    hc.comp_homeomorph (Homeomorph.subLeft x)
  have hd (y : E3) : fderiv ℝ (fun z : E3 => ψ (x - z)) y
      (EuclideanSpace.single a 1) =
      -fderiv ℝ ψ (x - y) (EuclideanSpace.single a 1) := by
    have hd' := ((hψ.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have he := hd'.fderiv
    change fderiv ℝ (fun z : E3 => ψ (x - z)) y = _ at he
    rw [he]
    simp
  have h := hw _ ht htc a
  simp_rw [hd, mul_neg, integral_neg] at h
  exact neg_injective h

theorem tfInt_of_memLp_six {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : H1 (fun x => (Real.sqrt (ρ x) : ℂ)))
    (h6 : MemLp (fun x => Real.sqrt (ρ x)) 6) :
    Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) := by
  have hρ := density_integrable hp hf
  have h3 : Integrable (fun x => ρ x ^ (3 : ℕ)) := by
    have h := h6.integrable_norm_pow (by norm_num : (6 : ℕ) ≠ 0)
    convert h using 1
    ext x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ρ x ^ (3 : ℕ) = (Real.sqrt (ρ x) ^ 2) ^ 3 := by rw [Real.sq_sqrt (hp x)]
      _ = Real.sqrt (ρ x) ^ 6 := by ring
  refine (hρ.add h3).mono' (hρ.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hp x) _)]
  by_cases hx : ρ x ≤ 1
  · have h : ρ x ^ (5 / 3 : ℝ) ≤ ρ x := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (hp x) hx
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 5 / 3)
    exact h.trans (le_add_of_nonneg_right (pow_nonneg (hp x) _))
  · have h : ρ x ^ (5 / 3 : ℝ) ≤ ρ x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
        (by norm_num : (5 / 3 : ℝ) ≤ 3)
    exact h.trans (le_add_of_nonneg_left (hp x))

theorem smooth_six_bound {u : E3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    eLpNorm u 6 volume ≤
      eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2 *
        eLpNorm (fderiv ℝ u) 2 volume := by
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure E3) hu hc
    (p := 2) (p' := 6) (by norm_num)
    (by simp [E3]) (by norm_num [E3])
  simpa using h

theorem memLp_six_of_smooth_approximation {f : E3 → ℝ}
    (hf : AEStronglyMeasurable f) {u : ℕ → E3 → ℝ}
    (hu : ∀ n, ContDiff ℝ 1 (u n)) (hc : ∀ n, HasCompactSupport (u n))
    {B : ℝ≥0∞} (hB : B < ∞)
    (hb : ∀ n, eLpNorm (fderiv ℝ (u n)) 2 volume ≤ B)
    (hl : ∀ᵐ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    MemLp f 6 := by
  refine ⟨hf, lt_of_le_of_lt (b :=
    (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2 : ℝ≥0∞) * B) ?_ ?_⟩
  · apply MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto
      (C := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E3) 2 * B)
      (Filter.Eventually.of_forall (fun n => (smooth_six_bound (hu n) (hc n)).trans
        (by gcongr; exact hb n)))
      (fun n => (hu n).continuous.aestronglyMeasurable) hl
  · exact ENNReal.mul_lt_top ENNReal.coe_lt_top hB

end Sob
namespace Approx
open scoped Convolution
open ContinuousLinearMap

def YoungOK : Prop := ∀ (φ : ContDiffBump (0 : E3)) {f : E3 → ℝ}, MemLp f 2 →
    eLpNorm (φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f) 2 volume ≤ eLpNorm f 2 volume

def moll (φ : ContDiffBump (0 : E3)) (f : E3 → ℝ) : E3 → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, (volume : Measure E3)] f

variable {f : E3 → ℝ} {g : Fin 3 → E3 → ℝ}
theorem smooth (φ : ContDiffBump (0 : E3)) (hf : MemLp f 2) :
    ContDiff ℝ 1 (moll φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed (hf.locallyIntegrable (by norm_num))

lemma smoothDeriv (φ : ContDiffBump (0 : E3)) (hf : MemLp f 2) (hw : Sob.IsRealWeakGrad f g)
    (a : Fin 3) (x : E3) :
    (fderiv ℝ (moll φ f) x) (EuclideanSpace.single a 1) = moll φ (g a) x := by
  let L := lsmul ℝ ℝ (E := ℝ)
  let ψ := φ.normed (volume : Measure E3)
  have hψ : ContDiff ℝ 1 ψ := φ.contDiff_normed
  have hc : HasCompactSupport ψ := φ.hasCompactSupport_normed
  have hl := hf.locallyIntegrable (by norm_num)
  have h := hc.hasFDerivAt_convolution_right L hl hψ x
  have hi := (hc.fderiv ℝ).convolutionExists_right (L.precompR E3) hl
    (hψ.continuous_fderiv one_ne_zero) x
  have eq (u : E3 → ℝ) : moll φ u = (u ⋆[L, (volume : Measure E3)] ψ) := by
    ext y
    rw [moll, convolution_lsmul_swap, convolution_def]
    simp [L, ψ, mul_comm]
  rw [eq f, eq (g a), h.fderiv, convolution_def, ContinuousLinearMap.integral_apply hi]
  exact Sob.weak_gradient_shift hw hψ hc x a

lemma boundOp (T : E3 →L[ℝ] ℝ) : ‖T‖ ≤ ∑ a, ‖T (EuclideanSpace.single a 1)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun x => ?_)
  have hx : ∑ a, x a • (EuclideanSpace.single a (1:ℝ) : E3) = x :=
    by simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  calc
    ‖T x‖ = ‖∑ a, x a • T (EuclideanSpace.single a 1)‖ := by
      simpa only [map_sum, map_smul] using congrArg (fun y => ‖T y‖) hx.symm
    _ ≤ ∑ a, ‖x a • T (EuclideanSpace.single a 1)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)

lemma mollDerivBound (young : YoungOK) (φ : ContDiffBump (0 : E3)) (hf : MemLp f 2)
    (hg : ∀ a, MemLp (g a) 2) (hw : Sob.IsRealWeakGrad f g) :
    eLpNorm (fderiv ℝ (moll φ f)) 2 volume ≤ ∑ a, eLpNorm (g a) 2 volume := by
  let F := fun a x => ‖moll φ (g a) x‖
  have hF (a) : AEStronglyMeasurable (F a) :=
    (smooth φ (hg a)).continuous.norm.aestronglyMeasurable
  refine (eLpNorm_mono (g := ∑ a, F a) ?_).trans
    ((eLpNorm_sum_le (fun a _ => hF a) (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans ?_)
  · intro x
    have h := boundOp (fderiv ℝ (moll φ f) x)
    simp_rw [smoothDeriv φ hf hw] at h
    rw [Finset.sum_apply, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact h

  · refine Finset.sum_le_sum fun a _ => ?_
    dsimp only [F]
    rw [eLpNorm_norm]
    exact young φ (hg a)

def k (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
lemma kpos (n) : 0 < k n := by unfold k; positivity
lemma kt : Tendsto k atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def kernel (n : ℕ) : ContDiffBump (0 : E3) where
  rIn := k n / 2
  rOut := k n
  rIn_pos := half_pos (kpos n)
  rIn_lt_rOut := half_lt_self (kpos n)

def mask (n : ℕ) (x : E3) := kernel 0 (k n • x)
lemma maskDiff (n) : ContDiff ℝ 1 (mask n) :=
  (kernel 0).contDiff.comp (contDiff_id.const_smul (k n))
lemma maskBound (n) (x) : ‖mask n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ mask n x from (kernel 0).nonneg)]
  exact (kernel 0).le_one
lemma maskSupport (n) : HasCompactSupport (mask n) :=
  (kernel 0).hasCompactSupport.comp_smul (kpos n).ne'
lemma maskLimit (x : E3) : Tendsto (fun n => mask n x) atTop (𝓝 1) := by
  have h : Tendsto (fun n => k n • x) atTop (𝓝 (0:E3)) := by
    simpa using kt.smul (tendsto_const_nhds (x := x))
  have e : (kernel 0) 0 = 1 := (kernel 0).one_of_mem_closedBall (mem_closedBall_self (kernel 0).rIn_pos.le)
  rw [← e]
  exact ((kernel 0).continuous.tendsto _).comp h

lemma maskDeriv :
    ∃ C : ℝ, ∀ n x, ‖fderiv ℝ (mask n) x‖ ≤ ‖C‖ := by
  have hc : ContDiff ℝ 1 (kernel 0) := (kernel 0).contDiff
  obtain ⟨C,hC⟩ := ((kernel 0).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  refine ⟨C, fun n x => ?_⟩
  have hk : ‖k n‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (kpos n)]
    exact div_le_self (by norm_num) (by simp)
  have hd := ((hc.differentiable one_ne_zero) (k n • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (k n))
  have he := hd.fderiv
  change fderiv ℝ (mask n) x = _ at he
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hl : ‖k n • ContinuousLinearMap.id ℝ E3‖ ≤ 1 := by simpa [norm_smul] using hk
  exact (mul_le_of_le_one_right (norm_nonneg _) hl).trans
    ((hC _).trans (by simpa only [Real.norm_eq_abs] using le_abs_self C))

lemma productDeriv {u v : E3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    {C : ℝ} (hb : ∀ x, ‖u x‖ ≤ 1) (hd : ∀ x, ‖fderiv ℝ u x‖ ≤ ‖C‖) :
    eLpNorm (fderiv ℝ (fun x => u x * v x)) 2 volume ≤
      eLpNorm (fderiv ℝ v) 2 volume + ‖C‖ₑ * eLpNorm v 2 volume := by
  have h1 : AEStronglyMeasurable (fun x => ‖fderiv ℝ v x‖) (volume : Measure E3) :=
    (hv.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
  have h2' : AEStronglyMeasurable (‖C‖ • fun x => ‖v x‖) (volume : Measure E3) :=
    hv.continuous.norm.aestronglyMeasurable.const_smul _
  apply le_trans _ ((eLpNorm_add_le h1 h2' (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans ?_)
  · apply eLpNorm_mono
    intro x
    rw [fderiv_fun_mul (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs (‖fderiv ℝ v x‖ + ‖C‖ * ‖v x‖)]
    refine le_trans ?_ (le_abs_self _)
    refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb x)) ?_
    rw [mul_comm (‖v x‖)]
    exact mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)
  · simp only [eLpNorm_const_smul, eLpNorm_norm, enorm_norm, le_refl]

lemma smoothSix (young : YoungOK) (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2)
    (hw : Sob.IsRealWeakGrad f g) : MemLp f 6 := by
  obtain ⟨C,hC⟩ := maskDeriv
  let u := fun n x => mask n x * moll (kernel n) f x
  have hu (n) : ContDiff ℝ 1 (u n) := (maskDiff n).mul (smooth _ hf)
  have hc (n) : HasCompactSupport (u n) := (maskSupport n).mul_right
  let B := (∑ a, eLpNorm (g a) 2 volume) + ‖C‖ₑ * eLpNorm f 2 volume
  have hb : B < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.sum_lt_top.mpr (fun a _ => (hg a).2), ENNReal.mul_lt_top (by finiteness) hf.2⟩
  refine Sob.memLp_six_of_smooth_approximation hf.1 hu hc hb (fun n => ?_) ?_
  · refine (productDeriv (maskDiff n) (smooth (kernel n) hf) (maskBound n) (hC n)).trans ?_
    exact add_le_add (mollDerivBound young _ hf hg hw)
      (mul_le_mul_right (young (kernel n) hf) _)
  · have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := kernel) (K := 2) kt (Eventually.of_forall fun n => by
        change k n ≤ 2 * (k n / 2)
        linarith) (hf.locallyIntegrable (by norm_num))
    filter_upwards [h] with x hx
    simpa only [one_mul, u, moll] using (maskLimit x).mul hx

theorem tfInt (young : YoungOK) {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : H1 (fun x => (Real.sqrt (ρ x) : ℂ))) :
    Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) := by
  obtain ⟨g,hg,hw⟩ := Sob.real_weak_gradient hf
  exact Sob.tfInt_of_memLp_six hp hf (smoothSix young (Sob.sqrt_memLp_two hf) hg hw)

end Approx

end

/- 选择质量达到阈值且半径接近下确界的球，在同心环带中选取质量小的过渡区，利用三维体积缩放估计代价。 -/
section
namespace Cut

lemma integral_mono_region {ρ : E3 → ℝ} (hρ : Good ρ) {s t : Set E3}
    (hst : s ⊆ t) : (∫ x in s, ρ x) ≤ ∫ x in t, ρ x :=
  setIntegral_mono_set hρ.2.1.integrableOn (Filter.Eventually.of_forall hρ.1)
    (Filter.Eventually.of_forall hst)

lemma tf_nonneg {ρ : E3 → ℝ} (hρ : Good ρ) (x : E3) : 0 ≤ TF ρ x :=
  Real.rpow_nonneg (hρ.1 x) _

lemma bump_reg {z : E3} (f : ContDiffBump z) : Reg f := by
  have hc : ContDiff ℝ 1 (f : E3 → ℝ) := f.contDiff
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv (by norm_num))
  refine ⟨hc, C, fun a x => ?_⟩
  calc
    |D f a x| = ‖fderiv ℝ f x (EuclideanSpace.single a 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C := by simpa using hC x

lemma unit_cover : ∃ s : Finset E3, s.Nonempty ∧
    closedBall (0 : E3) 1 ⊆ ⋃ z ∈ s, ball z (1 / 4 : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : E3) 1).elim_finite_subcover
    (fun z : E3 => ball z (1 / 4 : ℝ)) (fun _ => isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩)
  refine ⟨s, ?_, hs⟩
  have h := hs (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))
  obtain ⟨z, hz⟩ := mem_iUnion.mp h
  obtain ⟨hzs, _⟩ := mem_iUnion.mp hz
  exact ⟨z, hzs⟩

lemma near_minimal_radius (m : E3 → ℝ → ℝ) (d : ℝ)
    (hex : ∃ z r, 0 < r ∧ d ≤ m z r)
    (hsmall : ∃ δ : ℝ, 0 < δ ∧ ∀ z r, 0 < r → r < δ → m z r < d) :
    ∃ z r, 0 < r ∧ d ≤ m z r ∧ ∀ w, m w (r / 2) < d := by
  let S : Set ℝ := {r | 0 < r ∧ ∃ z, d ≤ m z r}
  obtain ⟨δ, hδ, hsmall⟩ := hsmall
  have hne : S.Nonempty := by
    obtain ⟨z, r, hr, hm⟩ := hex
    exact ⟨r, hr, z, hm⟩
  have hlower : ∀ r ∈ S, δ ≤ r := by
    rintro r ⟨hr, z, hz⟩
    by_contra h
    exact (not_lt_of_ge hz) (hsmall z r hr (lt_of_not_ge h))
  have hbd : BddBelow S := ⟨δ, hlower⟩
  have hi : 0 < sInf S := hδ.trans_le (le_csInf hne hlower)
  obtain ⟨r, hr, hri⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2 * sInf S by linarith)
  obtain ⟨hrpos, z, hz⟩ := hr
  refine ⟨z, r, hrpos, hz, fun w => ?_⟩
  by_contra h
  have hm : r / 2 ∈ S := ⟨by positivity, w, le_of_not_gt h⟩
  have := csInf_le hbd hm
  linarith

lemma small_set_mass {ρ : E3 → ℝ} (hρ : Good ρ) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Set E3, MeasurableSet s →
      volume s ≤ ENNReal.ofReal δ → (∫ x in s, ρ x) < d := by
  have hu := uniformIntegrable_const (ι := Unit) (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (memLp_one_iff_integrable.mpr hρ.2.1)
  obtain ⟨δ, hδ, hbound⟩ := hu.unifIntegrable (show 0 < d / 2 by positivity)
  refine ⟨δ, hδ, fun s hs hvol => ?_⟩
  have he := hbound () s hs hvol
  have hn : ‖∫ x in s, ρ x‖ ≤ d / 2 := by
    rw [← integral_indicator hs]
    apply le_trans (norm_integral_le_integral_norm _)
    rw [integral_norm_eq_lintegral_enorm (hρ.2.1.indicator hs).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm]
    simpa only [ENNReal.toReal_ofReal (le_of_lt (half_pos hd))] using
      ENNReal.toReal_mono (by finiteness) he
  exact (le_abs_self _).trans_lt ((Real.norm_eq_abs _ ▸ hn).trans_lt (by linarith))

lemma small_ball_mass {ρ : E3 → ℝ} (hρ : Good ρ) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z r, 0 < r → r < δ → (∫ x in ball z r, ρ x) < d := by
  obtain ⟨δ, hδ, hs⟩ := small_set_mass hρ hd
  let k : ℝ := Real.pi * 4 / 3
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨min 1 (δ / k), lt_min zero_lt_one (div_pos hδ hk), fun z r hr hrδ => ?_⟩
  apply hs _ measurableSet_ball
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
  apply ENNReal.ofReal_le_ofReal
  have hr1 : r < 1 := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hrd : r * k ≤ δ := (le_div_iff₀ hk).mp
    (hrδ.le.trans (min_le_right _ _))
  have hr3 : r ^ 3 ≤ r := by
    have h2 : r ^ 2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left h2 hr.le
    nlinarith
  exact (mul_le_mul_of_nonneg_right hr3 hk.le).trans hrd

lemma exists_ball_mass {ρ : E3 → ℝ} (hρ : Good ρ) {d : ℝ}
    (hd : 0 < d) (hm : d < mass ρ) :
    ∃ z r, 0 < r ∧ d ≤ ∫ x in ball z r, ρ x := by
  have ht := tendsto_setIntegral_of_monotone
    (fun n : ℕ => measurableSet_ball (x := (0 : E3)) (ε := (n : ℝ)))
    (fun i j hij => ball_subset_ball (show (i : ℝ) ≤ j by exact_mod_cast hij))
    hρ.2.1.integrableOn
  rw [Metric.iUnion_ball_nat, setIntegral_univ] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds hm)).exists
  refine ⟨0, n, ?_, hn.le⟩
  by_contra h
  have he : ball (0 : E3) (n : ℝ) = ∅ := ball_eq_empty.mpr (le_of_not_gt h)
  rw [he, setIntegral_empty] at hn
  linarith

lemma concentration_radius {ρ : E3 → ℝ} (hρ : Good ρ) {d : ℝ}
    (hd : 0 < d) (hm : d < mass ρ) :
    ∃ z r, 0 < r ∧ d ≤ (∫ x in ball z r, ρ x) ∧
      ∀ w, (∫ x in ball w (r / 2), ρ x) < d :=
  near_minimal_radius (fun z r => ∫ x in ball z r, ρ x) d
    (exists_ball_mass hρ hd hm) (small_ball_mass hρ hd)

lemma scaled_cover {s : Finset E3}
    (hs : closedBall (0 : E3) 1 ⊆ ⋃ w ∈ s, ball w (1 / 4 : ℝ))
    (z : E3) {r : ℝ} (hr : 0 < r) :
    ball z (2 * r) ⊆ ⋃ w ∈ s, ball (z + (2 * r) • w) (r / 2) := by
  intro x hx
  let y : E3 := (2 * r)⁻¹ • (x - z)
  have hnorm : ‖x - z‖ < 2 * r := mem_ball_iff_norm.mp hx
  have hy : y ∈ closedBall (0 : E3) 1 := by
    rw [mem_closedBall_zero_iff]
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * r)]
    rw [← div_eq_inv_mul]
    exact ((div_lt_one (by positivity)).mpr hnorm).le
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hs hy)
  obtain ⟨hws, hw⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨w, mem_iUnion.mpr ⟨hws, ?_⟩⟩
  have hxy : x - (z + (2 * r) • w) = (2 * r) • (y - w) := by
    dsimp [y]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ (by positivity : 2 * r ≠ 0), one_smul]
    abel
  rw [mem_ball_iff_norm, hxy, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * r)]
  have := mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hw) (by positivity : 0 < 2 * r)
  linarith

lemma covered_mass_le_sum {ρ : E3 → ℝ} (hρ : Good ρ)
    {ι : Type*} (s : Finset ι) (A : ι → Set E3) (hA : ∀ i ∈ s, MeasurableSet (A i))
    {t : Set E3} (ht : MeasurableSet t) (hcover : t ⊆ ⋃ i ∈ s, A i) :
    (∫ x in t, ρ x) ≤ ∑ i ∈ s, ∫ x in A i, ρ x := by
  classical
  have heq : (∑ i ∈ s, ∫ x, (A i).indicator ρ x) =
      ∑ i ∈ s, ∫ x in A i, ρ x :=
    Finset.sum_congr rfl (fun i hi => integral_indicator (hA i hi))
  rw [← heq, ← integral_finsetSum s (fun i hi => hρ.2.1.indicator (hA i hi)),
    ← integral_indicator ht]
  apply integral_mono (hρ.2.1.indicator ht)
    (integrable_finsetSum _ (fun i hi => hρ.2.1.indicator (hA i hi)))
  intro x
  by_cases hx : x ∈ t
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
    rw [indicator_of_mem hx]
    calc
      ρ x = (A i).indicator ρ x := (indicator_of_mem hxi _).symm
      _ ≤ ∑ j ∈ s, (A j).indicator ρ x :=
        Finset.single_le_sum (fun j _ => indicator_nonneg (fun y _ => hρ.1 y) _) his
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun i _ => indicator_nonneg (fun y _ => hρ.1 y) _)

lemma doubled_ball_mass {ρ : E3 → ℝ} (hρ : Good ρ) {s : Finset E3}
    (hs : closedBall (0 : E3) 1 ⊆ ⋃ w ∈ s, ball w (1 / 4 : ℝ))
    {r d : ℝ} (hr : 0 < r) (hm : ∀ w, (∫ x in ball w (r / 2), ρ x) < d)
    (z : E3) : (∫ x in ball z (2 * r), ρ x) ≤ s.card * d := by
  calc
    (∫ x in ball z (2 * r), ρ x) ≤
        ∑ w ∈ s, ∫ x in ball (z + (2 * r) • w) (r / 2), ρ x :=
      covered_mass_le_sum hρ s _ (fun _ _ => measurableSet_ball) measurableSet_ball
        (scaled_cover hs z hr)
    _ ≤ ∑ _w ∈ s, d := Finset.sum_le_sum (fun w _ => (hm _).le)
    _ = s.card * d := by simp

lemma bounded_concentration (b : ℝ) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ ∀ ρ : E3 → ℝ, Good ρ → b ≤ mass ρ →
      ∃ z r, 0 < r ∧ d ≤ (∫ x in ball z r, ρ x) ∧
        (∫ x in ball z (2 * r), ρ x) ≤ b := by
  obtain ⟨s, hsne, hs⟩ := unit_cover
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hsne.card_pos
  have hn1 : 1 ≤ (s.card : ℝ) := by exact_mod_cast hsne.card_pos
  let d : ℝ := b / (2 * s.card)
  have hd : 0 < d := div_pos hb (by positivity)
  have hdb : d ≤ b / 2 := by
    dsimp [d]
    apply div_le_div_of_nonneg_left hb.le (by norm_num)
    linarith
  refine ⟨d, hd, hdb.trans (by linarith), fun ρ hρ hm => ?_⟩
  have hdm : d < mass ρ := lt_of_lt_of_le (by linarith) hm
  obtain ⟨z, r, hr, hcore, hsmall⟩ := concentration_radius hρ hd hdm
  refine ⟨z, r, hr, hcore, (doubled_ball_mass hρ hs hr hsmall z).trans ?_⟩
  have heq : (s.card : ℝ) * d = b / 2 := by dsimp [d]; field_simp
  rw [heq]
  linarith

lemma select_disjoint_region {ρ : E3 → ℝ} (hρ : Good ρ)
    {n : ℕ} (hn : 0 < n) (A : Fin n → Set E3)
    (hA : ∀ i, MeasurableSet (A i)) (hdis : Pairwise (fun i j => Disjoint (A i) (A j)))
    {t : Set E3} (hsub : ∀ i, A i ⊆ t) {b q : ℝ}
    (hm : (∫ x in t, ρ x) ≤ b) (hb : b ≤ n * q) :
    ∃ i, (∫ x in A i, ρ x) ≤ q := by
  classical
  have hsum : (∑ i, ∫ x in A i, ρ x) ≤ b := by
    rw [← integral_biUnion_finset Finset.univ (fun i _ => hA i)
      (fun i _ j _ hij => hdis hij) (fun i _ => hρ.2.1.integrableOn)]
    exact (integral_mono_region hρ (by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨_, hi⟩ := mem_iUnion.mp hi
      exact hsub i hi)).trans hm
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hne
    (show (∑ i : Fin n, ∫ x in A i, ρ x) ≤ ∑ _i : Fin n, q by
      simpa using hsum.trans hb)
  exact ⟨i, hi⟩

def shell (z : E3) (r : ℝ) (n : ℕ) (i : Fin n) : Set E3 :=
  {x | r + (i : ℝ) * r / n < dist x z ∧ dist x z < r + ((i : ℝ) + 1) * r / n}

lemma shell_measurable (z : E3) (r : ℝ) (n : ℕ) (i : Fin n) :
    MeasurableSet (shell z r n i) := by
  exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet.inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet

lemma shell_disjoint (z : E3) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    Pairwise (fun i j => Disjoint (shell z r n i) (shell z r n j)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  suffices h : ∀ i j : Fin n, i < j → Disjoint (shell z r n i) (shell z r n j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact h i j hij
    · exact (h j i hij).symm
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hijR : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hijR hr.le) hnR.le
  have hx' := hx.2
  have hy' := hy.1
  linarith

lemma shell_subset (z : E3) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n)
    (i : Fin n) : shell z r n i ⊆ ball z (2 * r) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  intro x hx
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h : ((i : ℝ) + 1) * r / n ≤ r := by
    rw [div_le_iff₀ hnR]
    nlinarith
  exact mem_ball.mpr (by have := hx.2; linarith)

lemma small_shell {ρ : E3 → ℝ} (hρ : Good ρ) (z : E3)
    {r b ε d : ℝ} (hr : 0 < r) (he : 0 < ε) (hd : 0 < d)
    {n : ℕ} (hn : 0 < n) (hnlarge : b ≤ n * (ε * d))
    (hm : (∫ x in ball z (2 * r), ρ x) ≤ b) :
    ∃ i : Fin n, (∫ x in shell z r n i, ρ x) ≤ ε * d :=
  select_disjoint_region hρ hn (shell z r n) (shell_measurable z r n)
    (shell_disjoint z hr hn) (shell_subset z hr hn) hm hnlarge

def scale (u : E3 → ℝ) (z : E3) (r : ℝ) (x : E3) : ℝ :=
  u (r⁻¹ • (x - z))

lemma D_scale {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (z : E3) (r : ℝ)
    (a : Fin 3) (x : E3) :
    D (scale u z r) a x = r⁻¹ * D u a (r⁻¹ • (x - z)) := by
  have hg : HasFDerivAt (fun y : E3 => r⁻¹ • (y - z))
      (r⁻¹ • ContinuousLinearMap.id ℝ E3) x :=
    ((hasFDerivAt_id x).sub_const z).const_smul r⁻¹
  have hc : HasFDerivAt (fun y : E3 => u (r⁻¹ • (y - z)))
      ((fderiv ℝ u (r⁻¹ • (x - z))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
    ((hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp x hg
  unfold D scale
  rw [hc.fderiv]
  simp

lemma scale_reg {u : E3 → ℝ} (hu : Reg u) (z : E3) (r : ℝ) : Reg (scale u z r) := by
  obtain ⟨hc, C, hC⟩ := hu
  refine ⟨hc.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    |r⁻¹| * C, fun a x => ?_⟩
  rw [D_scale hc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC a _) (abs_nonneg _)

lemma scale_norm (z x : E3) {r : ℝ} (hr : 0 < r) :
    ‖r⁻¹ • (x - z)‖ = dist x z / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm,
    div_eq_inv_mul]

def template (n : ℕ) (hn : 0 < n) (i : Fin n) : ContDiffBump (0 : E3) where
  rIn := 1 + (i : ℝ) / n
  rOut := 1 + ((i : ℝ) + 1) / n
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have h : (i : ℝ) / n < ((i : ℝ) + 1) / n :=
      (div_lt_div_iff_of_pos_right hnR).mpr (by linarith)
    linarith

lemma template_bounds (n : ℕ) (hn : 0 < n) :
    ∃ K : ℝ, 0 < K ∧ ∀ i : Fin n, ∀ a x, |D (template n hn i) a x| ≤ K := by
  classical
  have hreg : ∀ i : Fin n, ∃ C : ℝ, ∀ a x, |D (template n hn i) a x| ≤ C :=
    fun i => (bump_reg (template n hn i)).2
  choose C hC using hreg
  refine ⟨1 + ∑ i, |C i|, by positivity, fun i a x => ?_⟩
  have hsum : |C i| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact (hC i a x).trans ((le_abs_self _).trans (by linarith))

lemma template_cut (n : ℕ) (hn : 0 < n) (i : Fin n) (z : E3)
    {r : ℝ} (hr : 0 < r) :
    let u := scale (template n hn i) z r
    Reg u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      ball z r ⊆ {x | u x = 1} ∧
      {x | u x ≠ 0} ⊆ ball z (2 * r) ∧
      {x | 0 < u x ∧ u x < 1} ⊆ shell z r n i := by
  dsimp only
  let f := template n hn i
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hnorm (x : E3) : ‖r⁻¹ • (x - z)‖ = dist x z / r := scale_norm z x hr
  refine ⟨scale_reg (bump_reg f) z r, fun x => ⟨f.nonneg, f.le_one⟩, ?_, ?_, ?_⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, hnorm]
    have h : dist x z / r < 1 := (div_lt_one hr).mpr (mem_ball.mp hx)
    change dist x z / r ≤ 1 + (i : ℝ) / n
    have : 0 ≤ (i : ℝ) / n := by positivity
    linarith
  · intro x hx
    have hy : r⁻¹ • (x - z) ∈ Function.support f := hx
    rw [f.support_eq, mem_ball_zero_iff, hnorm] at hy
    change dist x z / r < 1 + ((i : ℝ) + 1) / n at hy
    have hi' : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hnR).mpr hi
    exact mem_ball.mpr (by have := (div_lt_iff₀ hr).mp (show dist x z / r < 2 by linarith); linarith)
  · intro x hx
    have hy : r⁻¹ • (x - z) ∈ Function.support f := ne_of_gt hx.1
    rw [f.support_eq, mem_ball_zero_iff, hnorm] at hy
    have hlo : f.rIn < dist x z / r := by
      by_contra h
      have heq := f.one_of_mem_closedBall (show r⁻¹ • (x - z) ∈ closedBall 0 f.rIn by
        rw [mem_closedBall_zero_iff, hnorm]; exact le_of_not_gt h)
      exact (ne_of_lt hx.2) heq
    change 1 + (i : ℝ) / n < dist x z / r at hlo
    change dist x z / r < 1 + ((i : ℝ) + 1) / n at hy
    have hl := (lt_div_iff₀ hr).mp hlo
    have hu := (div_lt_iff₀ hr).mp hy
    have hleft : (1 + (i : ℝ) / n) * r = r + (i : ℝ) * r / n := by ring
    have hright : (1 + ((i : ℝ) + 1) / n) * r = r + ((i : ℝ) + 1) * r / n := by ring
    rw [hleft] at hl
    rw [hright] at hu
    exact ⟨hl, hu⟩

lemma D_zero_at_zero {u : E3 → ℝ} (hu : ∀ x, 0 ≤ u x) {x : E3} (hx : u x = 0)
    (a : Fin 3) : D u a x = 0 := by
  have hm : IsLocalMin u x := Filter.Eventually.of_forall (fun y => by rw [hx]; exact hu y)
  simp [D, hm.fderiv_eq_zero]

lemma gradient_integral_bound {ρ u : E3 → ℝ} (hρ : Good ρ) (hu : Reg u)
    (hun : ∀ x, 0 ≤ u x) {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ a x, |D u a x| ≤ L) (a : Fin 3) :
    (∫ x, ρ x * (D u a x)^2) ≤ L^2 * (∫ x in {x | u x ≠ 0}, ρ x) := by
  let s : Set E3 := {x | u x ≠ 0}
  have hs : MeasurableSet s := (isOpen_ne.preimage hu.1.continuous).measurableSet
  have hm : (∫ x, ρ x * (D u a x)^2) ≤ ∫ x, s.indicator ρ x * L^2 := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => mul_nonneg (hρ.1 x) (sq_nonneg _)))
      ((hρ.2.1.indicator hs).mul_const _) (Filter.Eventually.of_forall ?_)
    intro x
    change ρ x * (D u a x)^2 ≤ s.indicator ρ x * L^2
    by_cases hx : u x = 0
    · rw [D_zero_at_zero hun hx, pow_two, mul_zero, mul_zero,
        indicator_of_notMem (show x ∉ s by simpa [s] using hx)]
      simp
    · rw [indicator_of_mem (show x ∈ s from hx)]
      apply mul_le_mul_of_nonneg_left _ (hρ.1 x)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hL).mpr (hD a x)
  rw [integral_mul_const, integral_indicator hs] at hm
  simpa only [mul_comm] using hm

lemma core_holder {ρ : E3 → ℝ} (hρ : Good ρ) (z : E3) {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hm : d ≤ ∫ x in ball z r, ρ x) :
    d ^ (5 / 3 : ℝ) ≤ (∫ x in ball z r, TF ρ x) *
      (Real.pi * 4 / 3) ^ (2 / 3 : ℝ) * r^2 := by
  have hp : MemLp ρ (ENNReal.ofReal (5 / 3 : ℝ)) := by
    apply (integrable_norm_rpow_iff hρ.2.1.aestronglyMeasurable (by norm_num) (by finiteness)).mp
    convert hρ.2.2 using 1
    ext x
    rw [ENNReal.toReal_ofReal (by norm_num)]
    simp [TF, Real.norm_eq_abs, abs_of_nonneg (hρ.1 x)]
  letI : IsFiniteMeasure (volume.restrict (ball z r)) :=
    ⟨by simp only [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball z r))
    (show (5 / 3 : ℝ).HolderConjugate (5 / 2) by rw [Real.holderConjugate_iff]; norm_num)
    (Filter.Eventually.of_forall hρ.1)
    (Filter.Eventually.of_forall (fun _ : E3 => (zero_le_one : (0 : ℝ) ≤ 1)))
    (hp.restrict _) (memLp_const (1 : ℝ))
  have hv : volume.real (ball z r) = r^3 * (Real.pi * 4 / 3) := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal (by positivity)]
  have hI : 0 ≤ ∫ x in ball z r, TF ρ x := integral_nonneg (tf_nonneg hρ)
  have hhold : d ≤ (∫ x in ball z r, TF ρ x) ^ (3 / 5 : ℝ) *
      (r^3 * (Real.pi * 4 / 3)) ^ (2 / 5 : ℝ) := by
    apply hm.trans
    simpa [TF, integral_const, hv] using hh
  have hpow := Real.rpow_le_rpow hd.le hhold (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.mul_rpow (Real.rpow_nonneg hI _) (by positivity),
    ← Real.rpow_mul hI, ← Real.rpow_mul (by positivity : 0 ≤ r^3 * (Real.pi * 4 / 3))] at hpow
  norm_num at hpow
  rw [Real.mul_rpow (by positivity : 0 ≤ r^3) (by positivity),
    ← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le] at hpow
  norm_num at hpow
  nlinarith [hpow]

lemma compare_energy {b K d r I : ℝ} (hb : 0 < b) (hK : 0 < K) (hd : 0 < d)
    (hr : 0 < r)
    (hholder : d ^ (5 / 3 : ℝ) ≤ I * (Real.pi * 4 / 3) ^ (2 / 3 : ℝ) * r^2) :
    (K / r)^2 * b ≤ (b * K^2 * (Real.pi * 4 / 3) ^ (2 / 3 : ℝ) /
      d ^ (5 / 3 : ℝ)) * I := by
  have hp : 0 < d ^ (5 / 3 : ℝ) := Real.rpow_pos_of_pos hd _
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hr)).mp
  have heq : ((K / r)^2 * b) * r^2 = b * K^2 := by field_simp
  rw [heq]
  calc
    b * K^2 = (b * K^2 / d ^ (5 / 3 : ℝ)) * d ^ (5 / 3 : ℝ) :=
      (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ (b * K^2 / d ^ (5 / 3 : ℝ)) *
        (I * (Real.pi * 4 / 3) ^ (2 / 3 : ℝ) * r^2) :=
      mul_le_mul_of_nonneg_left hholder (by positivity)
    _ = _ := by ring

end Cut

theorem cutLemma (b ε : ℝ) (hb : 0 < b) (he : 0 < ε) :
    ∃ d C : ℝ, 0 < d ∧ d ≤ b ∧ 0 < C ∧ ∀ (ρ : E3 → ℝ), Good ρ → b ≤ mass ρ →
      ∃ u : E3 → ℝ, Reg u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        d ≤ (∫ x in {x | u x = 1}, ρ x) ∧
        (∫ x in {x | u x ≠ 0}, ρ x) ≤ b ∧
        (∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) ≤ ε * d ∧
        ∀ a, (∫ x, ρ x * (D u a x)^2) ≤ C * ∫ x in {x | u x = 1}, TF ρ x := by
  obtain ⟨d, hd, hdb, hballs⟩ := Cut.bounded_concentration b hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b / (ε * d))
  have hnpos : 0 < n := by
    have : 0 < (n : ℝ) := (div_pos hb (mul_pos he hd)).trans hn
    exact_mod_cast this
  have hnlarge : b ≤ n * (ε * d) := (div_le_iff₀ (mul_pos he hd)).mp hn.le
  obtain ⟨K, hK, hKD⟩ := Cut.template_bounds n hnpos
  let C : ℝ := b * K^2 * (Real.pi * 4 / 3) ^ (2 / 3 : ℝ) / d ^ (5 / 3 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨d, C, hd, hdb, hC, fun ρ hρ hm => ?_⟩
  obtain ⟨z, r, hr, hcore, houter⟩ := hballs ρ hρ hm
  obtain ⟨i, hshell⟩ := Cut.small_shell hρ z hr he hd hnpos hnlarge houter
  let u : E3 → ℝ := Cut.scale (Cut.template n hnpos i) z r
  obtain ⟨hu, hurange, hucore, husupp, hutrans⟩ := Cut.template_cut n hnpos i z hr
  have hsupp : (∫ x in {x | u x ≠ 0}, ρ x) ≤ b :=
    (Cut.integral_mono_region hρ husupp).trans houter
  refine ⟨u, hu, hurange, hcore.trans (Cut.integral_mono_region hρ hucore), hsupp,
    (Cut.integral_mono_region hρ hutrans).trans hshell, fun a => ?_⟩
  have hDu : ∀ a x, |D u a x| ≤ K / r := by
    intro a x
    rw [Cut.D_scale (Cut.template n hnpos i).contDiff, abs_mul, abs_inv, abs_of_pos hr]
    simpa only [div_eq_inv_mul] using
      mul_le_mul_of_nonneg_left (hKD i a (r⁻¹ • (x - z))) (inv_nonneg.mpr hr.le)
  have hTF : (∫ x in ball z r, TF ρ x) ≤ ∫ x in {x | u x = 1}, TF ρ x :=
    setIntegral_mono_set hρ.2.2.integrableOn
      (Filter.Eventually.of_forall (Cut.tf_nonneg hρ)) (Filter.Eventually.of_forall hucore)
  calc
    (∫ x, ρ x * (D u a x)^2) ≤ (K / r)^2 * (∫ x in {x | u x ≠ 0}, ρ x) :=
      Cut.gradient_integral_bound hρ hu (fun x => (hurange x).1) (by positivity) hDu a
    _ ≤ (K / r)^2 * b := mul_le_mul_of_nonneg_left hsupp (sq_nonneg _)
    _ ≤ C * (∫ x in ball z r, TF ρ x) :=
      Cut.compare_energy hb hK hd hr (Cut.core_holder hρ z hr hd hcore)
    _ ≤ C * ∫ x in {x | u x = 1}, TF ρ x := mul_le_mul_of_nonneg_left hTF hC.le

end

/- 递归切割密度。用分离的光滑截断保持各块互不重叠，并对剩余密度的 Thomas–Fermi 项作差求和。 -/
section
namespace Pocket

lemma D_cont {f : E3 → ℝ} (hf : Reg f) (a : Fin 3) : Continuous (D f a) := by
  exact (hf.1.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma D_mul {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g) (a : Fin 3) (x : E3) :
    D (fun y => f y * g y) a x = f x * D g a x + g x * D f a x := by
  simp [D, fderiv_fun_mul (hf.1.differentiable (by norm_num) x)
    (hg.1.differentiable (by norm_num) x)]

lemma int_energy {ρ f : E3 → ℝ} (hρ : Good ρ) (hf : Reg f) (a : Fin 3) :
    Integrable (fun x => ρ x * (D f a x)^2) := by
  obtain ⟨C, hC⟩ := hf.2
  apply hρ.2.1.mul_bdd (g := fun x => (D f a x)^2) (c := C^2)
    ((D_cont hf a).pow 2).aestronglyMeasurable
  filter_upwards [] with x
  simp only [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC a x) 2

lemma reg_mul {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ x, |g x| ≤ 1) :
    Reg (fun x => f x * g x) := by
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  refine ⟨hf.1.mul hg.1, Cf + Cg, fun a x => ?_⟩
  rw [D_mul hf hg]
  calc
    |f x * D g a x + g x * D f a x| ≤ |f x| * |D g a x| + |g x| * |D f a x| := by
      simpa [abs_mul] using abs_add_le (f x * D g a x) (g x * D f a x)
    _ ≤ 1 * Cg + 1 * Cf := add_le_add
      (mul_le_mul (hfb x) (hCg a x) (abs_nonneg _) (by norm_num))
      (mul_le_mul (hgb x) (hCf a x) (abs_nonneg _) (by norm_num))
    _ = Cf + Cg := by ring

lemma transition_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ,
    |deriv Real.smoothTransition x| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image hc.abs.continuousOn
  refine ⟨max L 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hL (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hz : deriv Real.smoothTransition x = 0 := by
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro h; subst x; simp at hx) with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [he.deriv_eq]; simp
    · have h1 : 1 < x := lt_of_not_ge (fun hx1 => hx ⟨h.le, hx1⟩)
      have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [he.deriv_eq]; simp
  rw [hz, abs_zero]
  exact le_max_right _ _

lemma square_mix {m p q r k : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (hk : 0 ≤ k)
    (hr : r^2 ≤ k * (1-m)) :
    (m*p+r*q)^2 ≤ m*p^2+k*q^2 := by
  by_cases h : m = 1
  · subst m
    have : r = 0 := by nlinarith [sq_nonneg r]
    subst r
    nlinarith [sq_nonneg q]
  have hlt : m < 1 := lt_of_le_of_ne hm1 h
  have hm' : 0 < 1-m := by linarith
  have h1 := mul_nonneg hm (sq_nonneg ((1-m)*p-r*q))
  have h2 := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg q)
  have hz : 0 ≤ (1-m) * (m*p^2+k*q^2-(m*p+r*q)^2) := by
    nlinarith [h1, h2]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz hm')

lemma D_comp {u : E3 → ℝ} {v : ℝ → ℝ} (hu : Reg u)
    (hv : ContDiff ℝ 1 v) (a : Fin 3) (x : E3) :
    D (fun y => v (u y)) a x = deriv v (u x) * D u a x := by
  have hh := ((hv.differentiable (by norm_num) (u x)).hasDerivAt.comp_hasFDerivAt x
    (hu.1.differentiable (by norm_num) x).hasFDerivAt).fderiv
  simpa [D, Function.comp_def, smul_apply] using
    congrArg (fun F : E3 →L[ℝ] ℝ => F (EuclideanSpace.single a 1)) hh

lemma reg_comp {u : E3 → ℝ} {v : ℝ → ℝ} (hu : Reg u)
    (hv : ContDiff ℝ 1 v) {L : ℝ} (hL : ∀ t, |deriv v t| ≤ L) :
    Reg (fun y => v (u y)) := by
  obtain ⟨C, hC⟩ := hu.2
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  refine ⟨hv.comp hu.1, L*C, fun a x => ?_⟩
  rw [D_comp hu hv, abs_mul]
  exact mul_le_mul (hL _) (hC _ _) (abs_nonneg _) hL0

def ramp (c t x : ℝ) : ℝ := Real.smoothTransition (c*x+t)

lemma ramp_diff (c t : ℝ) : ContDiff ℝ 1 (ramp c t) := by
  unfold ramp
  fun_prop

lemma ramp_deriv (c t x : ℝ) : deriv (ramp c t) x =
    deriv Real.smoothTransition (c*x+t) * c := by
  unfold ramp
  simpa [Function.comp_def] using (((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp x
    (((hasDerivAt_id x).const_mul c).add_const t)).deriv

structure Gates (u : E3 → ℝ) (K : ℝ) where
  M : E3 → ℝ
  B : E3 → ℝ
  regM : Reg M
  regB : Reg B
  rangeM : ∀ x, 0 ≤ M x ∧ M x ≤ 1
  rangeB : ∀ x, 0 ≤ B x ∧ B x ≤ 1
  M_zero : ∀ x, 1/3 ≤ u x → M x = 0
  M_one : ∀ x, u x = 0 → M x = 1
  B_zero : ∀ x, u x ≤ 1/2 → B x = 0
  B_one : ∀ x, u x = 1 → B x = 1
  derivM : ∀ a x, (D M a x)^2 ≤ K * (1-M x) * (D u a x)^2
  derivB : ∀ a x, (D B a x)^2 ≤ K * (D u a x)^2

lemma gates_exist : ∃ K : ℝ, 0 < K ∧ ∀ u : E3 → ℝ, Reg u → Nonempty (Gates u K) := by
  obtain ⟨L, hL0, hL⟩ := transition_bound
  let K : ℝ := 40*L^2+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun u hu => ?_⟩
  let p : E3 → ℝ := fun x => ramp 3 0 (u x)
  let B : E3 → ℝ := fun x => ramp 2 (-1) (u x)
  let M : E3 → ℝ := fun x => 1-(p x)^2
  have hp : Reg p := reg_comp hu (ramp_diff 3 0) (L := 3*L) (by
    intro t; rw [ramp_deriv, abs_mul]; norm_num; nlinarith [hL (3*t)])
  have hb : Reg B := reg_comp hu (ramp_diff 2 (-1)) (L := 2*L) (by
    intro t; rw [ramp_deriv, abs_mul]; norm_num; nlinarith [hL (2*t+-1)])
  have hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hm01 : ∀ x, 0 ≤ M x ∧ M x ≤ 1 := by
    intro x; dsimp [M]; obtain ⟨h0,h1⟩ := hp01 x; constructor <;> nlinarith [sq_nonneg (p x)]
  have hdm : ∀ a x, D M a x = -2*p x*D p a x := by
    intro a x
    change (fderiv ℝ (fun y => 1-p y^2) x) (EuclideanSpace.single a 1) = _
    rw [fderiv_const_sub, fderiv_fun_pow 2 (hp.1.differentiable (by norm_num) x)]
    simp [D]
  have hm : Reg M := by
    obtain ⟨C, hC⟩ := hp.2
    refine ⟨contDiff_const.sub (hp.1.pow 2), 2*C, fun a x => ?_⟩
    rw [hdm, abs_mul, abs_mul]
    have hx := hp01 x
    rw [abs_of_nonneg hx.1]
    norm_num
    nlinarith [mul_le_mul hx.2 (hC a x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  refine ⟨⟨M, B, hm, hb, hm01,
    (fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩),
    ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    have hp1 : p x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [M, hp1]
  · intro x hx
    simp [M, p, ramp, hx]
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x hx
    dsimp [B, ramp]; rw [hx]; norm_num
  · intro a x
    rw [hdm, D_comp hu (ramp_diff 3 0), ramp_deriv]
    have hs : (deriv Real.smoothTransition (3*u x+0))^2 ≤ L^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (deriv Real.smoothTransition _)) hL0).2 (hL _)
    have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (p x * D u a x))
    dsimp [K, M]
    nlinarith [sq_nonneg (p x * D u a x)]
  · intro a x
    rw [D_comp hu (ramp_diff 2 (-1)), ramp_deriv]
    have hs : (deriv Real.smoothTransition (2*u x+-1))^2 ≤ L^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (deriv Real.smoothTransition _)) hL0).2 (hL _)
    have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (D u a x))
    dsimp [K]
    nlinarith [sq_nonneg (D u a x), sq_nonneg (L*D u a x)]

lemma good_indicator {ρ : E3 → ℝ} (hρ : Good ρ) {s : Set E3}
    (hs : MeasurableSet s) : Good (s.indicator ρ) := by
  refine ⟨fun x => ?_, hρ.2.1.indicator hs, ?_⟩
  · by_cases hx : x ∈ s <;> simp [hx, hρ.1]
  · have he : TF (s.indicator ρ) = s.indicator (TF ρ) := by
      funext x
      by_cases hx : x ∈ s <;> simp [TF, hx]
    rw [he]
    exact hρ.2.2.indicator hs

lemma tf_nonneg {ρ : E3 → ℝ} (hρ : Good ρ) (x : E3) : 0 ≤ TF ρ x :=
  Real.rpow_nonneg (hρ.1 x) _

lemma mass_nonneg {ρ : E3 → ℝ} (hρ : Good ρ) : 0 ≤ mass ρ :=
  integral_nonneg hρ.1

lemma sparse_sum_le {m : ℕ} {f : Fin m → E3 → ℝ} (hs : Sparse f)
    (x : E3) (g : Fin m → ℝ) (hg0 : ∀ i, f i x = 0 → g i = 0)
    (hg1 : ∀ i, g i ≤ 1) : ∑ i, g i ≤ 1 := by
  classical
  by_cases h : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    calc
      ∑ j, g j = g i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          apply hg0 j
          by_contra hj
          exact hji (hs x j i hj hi)
        · simp
      _ ≤ 1 := hg1 i
  · have hz : ∀ i, g i = 0 := fun i => hg0 i (not_ne_iff.mp (fun hi => h ⟨i,hi⟩))
    simp [hz]

lemma sparse_sq {m : ℕ} {f : Fin m → E3 → ℝ} (hs : Sparse f)
    (hf : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1) (x : E3) : ∑ i, (f i x)^2 ≤ 1 := by
  apply sparse_sum_le hs x (fun i => (f i x)^2)
  · intro i hi; simp [hi]
  · intro i; obtain ⟨h0,h1⟩ := hf i x; nlinarith

def score {m : ℕ} (ρ : E3 → ℝ) (f : Fin m → E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ({y | f i y = 1}.indicator ρ) x

lemma score_integrable {m : ℕ} {ρ : E3 → ℝ} (hρ : Good ρ)
    {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i)) : Integrable (score ρ f) := by
  apply integrable_finsetSum
  intro i _
  exact hρ.2.1.indicator ((hf i).1.continuous.measurable (measurableSet_singleton 1))

lemma score_integral {m : ℕ} {ρ : E3 → ℝ} (hρ : Good ρ)
    {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i)) :
    (∫ x, score ρ f x) = ∑ i, ∫ x in {x | f i x = 1}, ρ x := by
  unfold score
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_indicator ((hf i).1.continuous.measurable (measurableSet_singleton 1))
  · intro i _
    exact hρ.2.1.indicator ((hf i).1.continuous.measurable (measurableSet_singleton 1))

lemma score_bounds {m : ℕ} {ρ : E3 → ℝ} (hρ : Good ρ)
    {f : Fin m → E3 → ℝ} (hs : Sparse f) (x : E3) :
    0 ≤ score ρ f x ∧ score ρ f x ≤ ρ x := by
  classical
  have he : score ρ f x = ρ x * ∑ i, (if f i x = 1 then 1 else 0 : ℝ) := by
    simp only [score, Finset.mul_sum, Set.indicator_apply, mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  rw [he]
  constructor
  · exact mul_nonneg (hρ.1 x) (Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num))
  · apply mul_le_of_le_one_right (hρ.1 x)
    apply sparse_sum_le hs x
    · intro i hi; simp [hi]
    · intro i; split_ifs <;> norm_num

structure Pack (ρ : E3 → ℝ) (b loss C : ℝ) where
  m : ℕ
  f : Fin m → E3 → ℝ
  reg : ∀ i, Reg (f i)
  bounds : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1
  sparse : Sparse f
  small : ∀ i, (∫ x in {x | f i x ≠ 0}, ρ x) ≤ b
  cover : mass ρ - (∑ i, ∫ x in {x | f i x = 1}, ρ x) ≤ loss
  energy : ∀ a, en ρ f a ≤ C * mass (TF ρ)

lemma empty_pack {ρ : E3 → ℝ} (hρ : Good ρ) {b loss C : ℝ}
    (hl : mass ρ ≤ loss) (hC : 0 ≤ C) : Nonempty (Pack ρ b loss C) := by
  refine ⟨⟨0, Fin.elim0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    (fun _ i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_, ?_⟩⟩
  · simpa using hl
  · intro a
    simp only [en, Fin.sum_univ_zero, mul_zero, integral_zero]
    exact mul_nonneg hC (integral_nonneg (tf_nonneg hρ))

lemma en_integrable {m : ℕ} {ρ : E3 → ℝ} (hρ : Good ρ)
    {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i)) (a : Fin 3) :
    Integrable (fun x => ρ x * ∑ i, (D (f i) a x)^2) := by
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ (fun i _ => int_energy hρ (hf i) a)

lemma restrict_split {v u : E3 → ℝ} (hv : Integrable v) (hv0 : ∀ x, 0 ≤ v x)
    (hu : Reg u) :
    (∫ x, ({y | u y < 1/3}.indicator v) x) + (∫ x in {x | u x = 1}, v x) ≤ ∫ x, v x := by
  have hs : MeasurableSet {x | u x < 1/3} := isOpen_lt hu.1.continuous continuous_const |>.measurableSet
  have ht : MeasurableSet {x | u x = 1} := hu.1.continuous.measurable (measurableSet_singleton 1)
  rw [← integral_indicator ht, ← integral_add (hv.indicator hs) (hv.indicator ht)]
  apply integral_mono ((hv.indicator hs).add (hv.indicator ht)) hv
  intro x
  simp only [Pi.add_apply, Set.indicator_apply, mem_ofPred_eq]
  by_cases hx : u x < 1/3
  · have hy : u x ≠ 1 := by linarith
    simp only [if_pos hx, if_neg hy, add_zero, le_refl]
  · by_cases hy : u x = 1
    · simp only [if_neg hx, if_pos hy, zero_add, le_refl]
    · simp only [if_neg hx, if_neg hy, zero_add]
      exact hv0 x

lemma add_step {ρ u : E3 → ℝ} (hρ : Good ρ) (hu : Reg u)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    {b b₀ l Cc K : ℝ} (hb : b₀ ≤ b) (hCc : 0 < Cc) (hK : 0 < K)
    (G : Gates u K)
    (hsmall : (∫ x in {x | u x ≠ 0}, ρ x) ≤ b₀)
    (henergy : ∀ a, (∫ x, ρ x * (D u a x)^2) ≤ Cc * ∫ x in {x | u x = 1}, TF ρ x)
    (P : Pack ({x | u x < 1/3}.indicator ρ) b l (2*K*Cc)) :
    Nonempty (Pack ρ b (l + ∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) (2*K*Cc)) := by
  classical
  let s : Set E3 := {x | u x < 1/3}
  let ρ' : E3 → ℝ := s.indicator ρ
  have hs : MeasurableSet s := isOpen_lt hu.1.continuous continuous_const |>.measurableSet
  have hρ' : Good ρ' := good_indicator hρ hs
  let g : Fin (P.m+1) → E3 → ℝ := Fin.cons G.B (fun i x => G.M x * P.f i x)
  have hg : ∀ i, Reg (g i) := by
    intro i; refine Fin.cases G.regB (fun j => ?_) i
    exact reg_mul G.regM (P.reg j)
      (fun x => by rw [abs_of_nonneg (G.rangeM x).1]; exact (G.rangeM x).2)
      (fun x => by rw [abs_of_nonneg (P.bounds j x).1]; exact (P.bounds j x).2)
  have hgb : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1 := by
    intro i; refine Fin.cases G.rangeB (fun j x => ?_) i
    exact ⟨mul_nonneg (G.rangeM x).1 (P.bounds j x).1,
      mul_le_one₀ (G.rangeM x).2 (P.bounds j x).1 (P.bounds j x).2⟩
  have hMs : ∀ x, G.M x ≠ 0 → x ∈ s := by
    intro x hx
    exact lt_of_not_ge (fun he => hx (G.M_zero x he))
  have hgs : Sparse g := by
    intro x i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intros; rfl
    · intro hi hj
      have hmx : G.M x ≠ 0 := (mul_ne_zero_iff.mp hj).1
      have hux := hMs x hmx
      have hb0 : G.B x = 0 := G.B_zero x (by dsimp [s] at hux; linarith)
      exact False.elim (hi hb0)
    · intro hi hj
      have hmx : G.M x ≠ 0 := (mul_ne_zero_iff.mp hi).1
      have hux := hMs x hmx
      have hb0 : G.B x = 0 := G.B_zero x (by dsimp [s] at hux; linarith)
      exact False.elim (hj hb0)
    · intro hi hj
      exact congrArg Fin.succ (P.sparse x i j (mul_ne_zero_iff.mp hi).2 (mul_ne_zero_iff.mp hj).2)
  have hsmallg : ∀ i, (∫ x in {x | g i x ≠ 0}, ρ x) ≤ b := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · apply le_trans (b := ∫ x in {x | u x ≠ 0}, ρ x) _ (hsmall.trans hb)
      apply setIntegral_mono_set hρ.2.1.integrableOn (ae_of_all _ hρ.1)
      filter_upwards [] with x hx
      intro hz
      exact hx (G.B_zero x (by rw [hz]; norm_num))
    · change (∫ x in {x | G.M x * P.f j x ≠ 0}, ρ x) ≤ b
      have hset : MeasurableSet {x | G.M x * P.f j x ≠ 0} :=
        (hg j.succ).1.continuous.measurable (measurableSet_singleton 0).compl
      have he : (∫ x in {x | G.M x * P.f j x ≠ 0}, ρ x) =
          ∫ x in {x | G.M x * P.f j x ≠ 0}, ρ' x := by
        apply setIntegral_congr_fun hset
        intro x hx
        symm
        exact Set.indicator_of_mem (hMs x (mul_ne_zero_iff.mp hx).1) ρ
      rw [he]
      apply le_trans (b := ∫ x in {x | P.f j x ≠ 0}, ρ' x) _ (P.small j)
      apply setIntegral_mono_set hρ'.2.1.integrableOn (ae_of_all _ hρ'.1)
      filter_upwards [] with x hx
      exact (mul_ne_zero_iff.mp hx).2
  have ht : MeasurableSet {x | 0 < u x ∧ u x < 1} :=
    (isOpen_lt continuous_const hu.1.continuous).measurableSet.inter
      (isOpen_lt hu.1.continuous continuous_const).measurableSet
  have hcover : mass ρ - (∑ i, ∫ x in {x | g i x = 1}, ρ x) ≤
      l + ∫ x in {x | 0 < u x ∧ u x < 1}, ρ x := by
    have hpt : ∀ x, ρ x - score ρ g x ≤
        ρ' x - score ρ' P.f x + ({y | 0 < u y ∧ u y < 1}.indicator ρ) x := by
      intro x
      by_cases hx0 : u x = 0
      · have hm := G.M_one x hx0
        have hb := G.B_zero x (by rw [hx0]; norm_num)
        have hr : ρ' x = ρ x := Set.indicator_of_mem (by dsimp [s]; rw [hx0]; norm_num) ρ
        simp [score, g, Fin.sum_univ_succ, Set.indicator_apply, hm, hb, hr, hx0]
      · by_cases hx1 : u x = 1
        · have hm := G.M_zero x (by rw [hx1]; norm_num)
          have hb := G.B_one x hx1
          have hr : ρ' x = 0 := Set.indicator_of_notMem (by dsimp [s]; rw [hx1]; norm_num) ρ
          simp [score, g, Fin.sum_univ_succ, Set.indicator_apply, hm, hb, hr, hx1]
        · have htrans : 0 < u x ∧ u x < 1 :=
            ⟨lt_of_le_of_ne (hu01 x).1 (Ne.symm hx0), lt_of_le_of_ne (hu01 x).2 hx1⟩
          have he : ({y | 0 < u y ∧ u y < 1}.indicator ρ) x = ρ x :=
            by simp only [Set.indicator_apply, mem_ofPred_eq, if_pos htrans]
          rw [he]
          have hn := (score_bounds hρ hgs x).1
          have ho := (score_bounds hρ' P.sparse x).2
          linarith
    have hi := integral_mono (hρ.2.1.sub (score_integrable hρ hg))
      ((hρ'.2.1.sub (score_integrable hρ' P.reg)).add (hρ.2.1.indicator ht)) hpt
    simp only [Pi.add_apply, Pi.sub_apply] at hi
    rw [integral_sub hρ.2.1 (score_integrable hρ hg),
      integral_add (f := fun x => ρ' x - score ρ' P.f x)
        (hρ'.2.1.sub (score_integrable hρ' P.reg)) (hρ.2.1.indicator ht),
      integral_sub hρ'.2.1 (score_integrable hρ' P.reg), integral_indicator ht,
      score_integral hρ hg, score_integral hρ' P.reg] at hi
    exact hi.trans (add_le_add P.cover (le_refl _))
  refine ⟨⟨P.m+1, g, hg, hgb, hgs, hsmallg, hcover, fun a => ?_⟩⟩
  have hpt : ∀ x, ρ x * ∑ i, (D (g i) a x)^2 ≤
      ρ' x * ∑ i, (D (P.f i) a x)^2 + (2*K) * (ρ x * (D u a x)^2) := by
    intro x
    have hterms : ∀ i, (D (fun y => G.M y * P.f i y) a x)^2 ≤
        G.M x * (D (P.f i) a x)^2 + (K*(D u a x)^2) * (P.f i x)^2 := by
      intro i
      rw [D_mul G.regM (P.reg i)]
      have hh := square_mix (G.rangeM x).1 (G.rangeM x).2
        (mul_nonneg hK.le (sq_nonneg (D u a x))) (by
          simpa [mul_assoc, mul_comm, mul_left_comm] using G.derivM a x)
        (p := D (P.f i) a x) (q := P.f i x)
      simpa [mul_comm] using hh
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterms i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsquares := sparse_sq P.sparse P.bounds x
    have hsum' : (∑ i, (D (fun y => G.M y * P.f i y) a x)^2) ≤
        G.M x * (∑ i, (D (P.f i) a x)^2) + K*(D u a x)^2 := by
      exact hsum.trans (add_le_add (le_refl _) (mul_le_of_le_one_right
        (mul_nonneg hK.le (sq_nonneg _)) hsquares))
    have hmρ : ρ x * G.M x ≤ ρ' x := by
      by_cases hx : x ∈ s
      · rw [show ρ' x = ρ x from Set.indicator_of_mem hx ρ]
        exact mul_le_of_le_one_right (hρ.1 x) (G.rangeM x).2
      · rw [show ρ' x = 0 from Set.indicator_of_notMem hx ρ,
          G.M_zero x (le_of_not_gt hx), mul_zero]
    have hn : 0 ≤ ∑ i, (D (P.f i) a x)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hfirst := G.derivB a x
    have hboth := mul_le_mul_of_nonneg_left (add_le_add hfirst hsum') (hρ.1 x)
    have hlast := mul_le_mul_of_nonneg_right hmρ hn
    simp only [g, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    nlinarith [hboth, hlast]
  have hi := integral_mono (en_integrable hρ hg a)
    ((en_integrable hρ' P.reg a).add ((int_energy hρ hu a).const_mul (2*K))) hpt
  simp only [Pi.add_apply] at hi
  rw [integral_add (en_integrable hρ' P.reg a) ((int_energy hρ hu a).const_mul (2*K)),
    integral_const_mul] at hi
  have hsplit : mass (TF ρ') + (∫ x in {x | u x = 1}, TF ρ x) ≤ mass (TF ρ) := by
    have he : TF ρ' = s.indicator (TF ρ) := by
      funext x; by_cases hx : x ∈ s <;> simp [TF, ρ', hx]
    rw [he]
    exact restrict_split hρ.2.2 (tf_nonneg hρ) hu
  have hcharge := mul_le_mul_of_nonneg_left (henergy a) (by positivity : 0 ≤ 2*K)
  have htotal := mul_le_mul_of_nonneg_left hsplit (by positivity : 0 ≤ 2*K*Cc)
  have hold := P.energy a
  change en ρ g a ≤ _
  change en ρ g a ≤ en ρ' P.f a + 2*K*(∫ x, ρ x*(D u a x)^2) at hi
  nlinarith [hi, hold, hcharge, htotal]

lemma build (b b₀ η d Cc K : ℝ) (hb₀ : 0 < b₀) (hb : b₀ ≤ b)
    (hη : 0 < η) (hd : 0 < d) (hCc : 0 < Cc) (hK : 0 < K)
    (gates : ∀ u : E3 → ℝ, Reg u → Nonempty (Gates u K))
    (cuts : ∀ (ρ : E3 → ℝ), Good ρ → b₀ ≤ mass ρ →
      ∃ u : E3 → ℝ, Reg u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        d ≤ (∫ x in {x | u x = 1}, ρ x) ∧
        (∫ x in {x | u x ≠ 0}, ρ x) ≤ b₀ ∧
        (∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) ≤ η * d ∧
        ∀ a, (∫ x, ρ x * (D u a x)^2) ≤ Cc * ∫ x in {x | u x = 1}, TF ρ x) :
    ∀ k : ℕ, ∀ ρ : E3 → ℝ, Good ρ → mass ρ ≤ (k : ℝ)*d →
      Nonempty (Pack ρ b (b₀ + η * mass ρ) (2*K*Cc)) := by
  intro k
  induction k with
  | zero =>
      intro ρ hρ hm
      apply empty_pack hρ _ (by positivity)
      have hn := mass_nonneg hρ
      simp only [Nat.cast_zero, zero_mul] at hm
      nlinarith
  | succ k ih =>
      intro ρ hρ hm
      by_cases hsmall : mass ρ < b₀
      · apply empty_pack hρ _ (by positivity)
        have hn := mass_nonneg hρ
        nlinarith
      obtain ⟨u, hu, hu01, hcore, hsup, htrans, henergy⟩ := cuts ρ hρ (le_of_not_gt hsmall)
      let s : Set E3 := {x | u x < 1/3}
      let ρ' : E3 → ℝ := s.indicator ρ
      have hs : MeasurableSet s := isOpen_lt hu.1.continuous continuous_const |>.measurableSet
      have hρ' : Good ρ' := good_indicator hρ hs
      have hdrop : mass ρ' + d ≤ mass ρ := by
        have hh := restrict_split hρ.2.1 hρ.1 hu
        change mass ρ' + _ ≤ mass ρ at hh
        linarith
      have hm' : mass ρ' ≤ (k : ℝ)*d := by
        rw [Nat.cast_succ] at hm
        nlinarith
      obtain ⟨P⟩ := ih ρ' hρ' hm'
      obtain ⟨G⟩ := gates u hu
      obtain ⟨Q⟩ := add_step hρ hu hu01 hb hCc hK G hsup henergy P
      refine ⟨{ Q with cover := ?_ }⟩
      have hh := Q.cover
      have hηdrop := mul_le_mul_of_nonneg_left hdrop hη.le
      linarith

end Pocket

theorem pockets (cut : Cuts) : Pockets := by
  intro b ε hb hε
  let b₀ : ℝ := min b (ε/2)
  let η : ℝ := ε/2
  have hb₀ : 0 < b₀ := lt_min hb (by positivity)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨d, Cc, hd, hdb, hCc, hc⟩ := cut b₀ η hb₀ hη
  obtain ⟨K, hK, hg⟩ := Pocket.gates_exist
  refine ⟨2*K*Cc, by positivity, fun ρ hρ hm => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (mass ρ / d)
  have hmass : mass ρ ≤ (k : ℝ)*d := (div_lt_iff₀ hd).mp hk |>.le
  obtain ⟨P⟩ := Pocket.build b b₀ η d Cc K hb₀ (min_le_left _ _) hη hd hCc hK hg hc k ρ hρ hmass
  refine ⟨P.m, P.f, P.reg, P.bounds, P.sparse, P.small, ?_, P.energy⟩
  have hlim : b₀ ≤ ε/2 := min_le_right _ _
  have hprod := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ ε/2)
  have hh := P.cover
  dsimp [η] at hh
  nlinarith

end

/- 在每一块内旋转，利用介值定理消去该块上的实虚交叉积分。 -/
section
namespace RotateAux
open Real

def A (u : ℝ) := (Real.pi / 2) * smoothTransition (2*u)
def B (α u : ℝ) := α * smoothTransition (2*u-1)
def T (u : ℝ) := Real.cos (A u)
def P (α u : ℝ) := Real.sin (A u) * Real.cos (B α u)
def S (α u : ℝ) := Real.sin (B α u)

lemma cdA : ContDiff ℝ 1 A :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
lemma cdB (α : ℝ) : ContDiff ℝ 1 (B α) :=
  contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
lemma cdT : ContDiff ℝ 1 T := cdA.cos
lemma cdP (α : ℝ) : ContDiff ℝ 1 (P α) := cdA.sin.mul (cdB α).cos
lemma cdS (α : ℝ) : ContDiff ℝ 1 (S α) := (cdB α).sin

lemma split (α u : ℝ) : A u = Real.pi/2 ∨ B α u = 0 := by
  by_cases h : 1 ≤ 2*u
  · left; simp [A, smoothTransition.one_of_one_le h]
  · right; simp [B, smoothTransition.zero_of_nonpos (by linarith : 2*u-1 ≤ 0)]

lemma zero (α : ℝ) : T 0 = 1 ∧ P α 0 = 0 ∧ S α 0 = 0 := by
  simp [T, P, S, A, B, smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]
lemma one (α : ℝ) : T 1 = 0 ∧ P α 1 = Real.cos α ∧ S α 1 = Real.sin α := by
  norm_num [T, P, S, A, B, smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]
lemma sphere (α u : ℝ) : (T u)^2 + (P α u)^2 + (S α u)^2 = 1 := by
  rcases split α u with h | h
  · simp only [T, P, S, h, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_pow (by decide : 2 ≠ 0), one_mul, zero_add]
    nlinarith [Real.sin_sq_add_cos_sq (B α u)]
  · simp only [T, P, S, h, Real.cos_zero, Real.sin_zero, mul_one, zero_pow (by decide : 2 ≠ 0), add_zero]
    nlinarith [Real.sin_sq_add_cos_sq (A u)]
lemma orth (α u : ℝ) : T u * S α u = 0 := by
  rcases split α u with h | h <;> simp [T, S, h]
lemma absP (α u : ℝ) : |P α u| ≤ 1 := by
  simpa [P, abs_mul] using mul_le_one₀ (Real.abs_sin_le_one _)
    (abs_nonneg (Real.cos (B α u))) (Real.abs_cos_le_one _)
lemma absS (α u : ℝ) : |S α u| ≤ 1 := Real.abs_sin_le_one _
lemma absPS (α u : ℝ) : |P α u * S α u| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (absP α u) (abs_nonneg _) (absS α u)
lemma sqP (α u : ℝ) : (P α u)^2 ≤ 1 := by
  have := absP α u
  nlinarith [sq_abs (P α u), mul_nonneg (sub_nonneg.mpr this) (show 0 ≤ 1 + |P α u| by positivity)]
lemma ps_zero (u : ℝ) : P 0 u * S 0 u = 0 := by simp [S, B]
lemma ps_left (u : ℝ) (_hu : 0 ≤ u) : 0 ≤ P (Real.pi/2) u * S (Real.pi/2) u := by
  have hA : 0 ≤ A u ∧ A u ≤ Real.pi/2 := by
    constructor
    · exact mul_nonneg (by positivity) (smoothTransition.nonneg _)
    · simpa [A] using mul_le_mul_of_nonneg_left (smoothTransition.le_one (2*u)) (by positivity : 0 ≤ Real.pi/2)
  have hB : 0 ≤ B (Real.pi/2) u ∧ B (Real.pi/2) u ≤ Real.pi/2 := by
    constructor
    · exact mul_nonneg (by positivity) (smoothTransition.nonneg _)
    · simpa [B] using mul_le_mul_of_nonneg_left (smoothTransition.le_one (2*u-1)) (by positivity : 0 ≤ Real.pi/2)
  exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hA.1 (by linarith [Real.pi_pos]))
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hB.2⟩))
    (Real.sin_nonneg_of_nonneg_of_le_pi hB.1 (by linarith [Real.pi_pos]))

lemma D_comp {g : ℝ → ℝ} {f : E3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 1 f) (a : Fin 3) (x : E3) :
    D (fun x => g (f x)) a x = deriv g (f x) * D f a x := by
  have h := ((hg.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp_hasFDerivAt x
    ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt)
  simpa [D, Function.comp_def] using congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) h.fderiv

lemma comp_reg {g : ℝ → ℝ} {f : E3 → ℝ} {K : ℝ} (hg : ContDiff ℝ 1 g)
    (hf : Reg f) (hK : 0 ≤ K) (hb : ∀ x, |deriv g (f x)| ≤ K) :
    Reg (fun x => g (f x)) := by
  refine ⟨hg.comp hf.1, ?_⟩
  obtain ⟨L, hL⟩ := hf.2
  refine ⟨K*L, fun a x => ?_⟩
  rw [D_comp hg hf.1, abs_mul]
  exact mul_le_mul (hb x) (hL a x) (abs_nonneg _) hK

def Q (u : ℝ) := smoothTransition (2*u-1)
lemma cdQ : ContDiff ℝ 1 Q :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
lemma dT (u : ℝ) : deriv T u = -Real.sin (A u) * deriv A u := by
  exact ((cdA.differentiable (by norm_num)).differentiableAt.hasDerivAt.cos).deriv
lemma dB (α u : ℝ) : deriv (B α) u = α * deriv Q u := by
  exact ((cdQ.differentiable (by norm_num)).differentiableAt.hasDerivAt.const_mul α).deriv
lemma dP (α u : ℝ) : deriv (P α) u =
    (Real.cos (A u) * deriv A u) * Real.cos (B α u) +
    Real.sin (A u) * (-Real.sin (B α u) * (α * deriv Q u)) := by
  have h := (((cdA.differentiable (by norm_num) u).hasDerivAt.sin).mul
    ((cdB α).differentiable (by norm_num) u).hasDerivAt.cos).deriv
  unfold P
  rw [← dB α u]
  exact h
lemma dS (α u : ℝ) : deriv (S α) u = Real.cos (B α u) * (α * deriv Q u) := by
  unfold S
  rw [← dB α u]
  exact (((cdB α).differentiable (by norm_num) u).hasDerivAt.sin).deriv

lemma derivative_bound : ∃ K : ℝ, 0 < K ∧ ∀ α u : ℝ, 0 ≤ α → α ≤ Real.pi →
    u ∈ Icc (0:ℝ) 1 →
    |deriv T u| ≤ K ∧ |deriv (P α) u| ≤ K ∧ |deriv (S α) u| ≤ K := by
  have hc : Continuous (fun u => |deriv A u| + Real.pi * |deriv Q u|) :=
    cdA.continuous_deriv_one.abs.add (continuous_const.mul cdQ.continuous_deriv_one.abs)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|+1, by positivity, ?_⟩
  intro α u hα hαπ hu
  have hM' : |deriv A u| + Real.pi * |deriv Q u| ≤ |M|+1 := by
    have := hM u hu
    have hnon : 0 ≤ |deriv A u| + Real.pi * |deriv Q u| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnon] at this
    linarith [le_abs_self M]
  have ha : |α * deriv Q u| ≤ Real.pi * |deriv Q u| := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_right hαπ (abs_nonneg _)
  have htrig (v z : ℝ) : |Real.sin v * z| ≤ |z| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one v)
  have htrigc (v z : ℝ) : |Real.cos v * z| ≤ |z| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one v)
  have hp : |deriv (P α) u| ≤ |deriv A u| + Real.pi * |deriv Q u| := by
    rw [dP]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · calc
        |(Real.cos (A u) * deriv A u) * Real.cos (B α u)| ≤
            |Real.cos (A u) * deriv A u| := by
          rw [mul_comm]; exact htrigc _ _
        _ ≤ |deriv A u| := htrigc _ _
    · exact (htrig _ _).trans (by simpa only [neg_mul, abs_neg] using (htrig (B α u) (α * deriv Q u)).trans ha)
  refine ⟨?_, hp.trans hM', ?_⟩
  · rw [dT, neg_mul, abs_neg]
    exact (htrig _ _).trans (le_trans (le_add_of_nonneg_right (by positivity)) hM')
  · rw [dS]
    exact (htrigc _ _).trans (ha.trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hM'))

lemma endpoint : P (3*Real.pi/4) 1 * S (3*Real.pi/4) 1 = -(1/2:ℝ) := by
  rw [(one _).2.1, (one _).2.2]
  rw [show 3*Real.pi/4 = Real.pi - Real.pi/4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma core_bound {α : ℝ} (hα : Real.pi/2 ≤ α) (hα' : α ≤ 3*Real.pi/4) :
    (P α 1)^2 + 2*(P α 1*S α 1) ≤ 0 := by
  rw [(one _).2.1, (one _).2.2]
  have hc : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hα (by linarith [Real.pi_pos])
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hh : 0 ≤ Real.sin (α + Real.pi/4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four] at hh
  have hsum : 0 ≤ Real.sin α + Real.cos α := by
    have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  have := mul_nonpos_of_nonpos_of_nonneg hc hsum
  have := mul_nonpos_of_nonpos_of_nonneg hc hs
  nlinarith

lemma integral_mul {ρ g : E3 → ℝ} (hρ : Integrable ρ) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ 1) : Integrable (fun x => ρ x*g x) :=
  hρ.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hb))

lemma choose_angle (ρ f : E3 → ℝ) (hρ : Good ρ) (hf : Reg f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ α : ℝ, (0 ≤ α ∧ α ≤ Real.pi) ∧
      wt ρ (fun x => P α (f x)*S α (f x)) = 0 ∧
      wt ρ (fun x => (P α (f x))^2) ≤ 4 *
        ((∫ x in {x | f x ≠ 0}, ρ x) - (∫ x in {x | f x = 1}, ρ x)) := by
  classical
  let U := {x | f x ≠ 0}
  let V := {x | f x = 1}
  let e : E3 → ℝ := fun x => U.indicator ρ x - V.indicator ρ x
  have hU : MeasurableSet U := (hf.1.continuous.measurable (measurableSet_singleton 0)).compl
  have hV : MeasurableSet V := hf.1.continuous.measurable (measurableSet_singleton 1)
  have hei : Integrable e := (hρ.2.1.indicator hU).sub (hρ.2.1.indicator hV)
  have he0 (x : E3) : 0 ≤ e x := by
    by_cases h0 : f x = 0
    · simp [e, U, V, h0]
    · by_cases h1 : f x = 1
      · simp [e, U, V, h0, h1]
      · simpa [e, U, V, h0, h1] using hρ.1 x
  have heq : (∫ x, e x) = (∫ x in U, ρ x) - ∫ x in V, ρ x := by
    rw [integral_sub (hρ.2.1.indicator hU) (hρ.2.1.indicator hV), integral_indicator hU, integral_indicator hV]
  have hepos : 0 ≤ ∫ x, e x := integral_nonneg he0
  have hpc (α : ℝ) : Continuous (fun x => P α (f x)) := (cdP α).continuous.comp hf.1.continuous
  have hsc (α : ℝ) : Continuous (fun x => S α (f x)) := (cdS α).continuous.comp hf.1.continuous
  have hpsi (α : ℝ) : Integrable (fun x => ρ x * (P α (f x)*S α (f x))) :=
    integral_mul hρ.2.1 ((hpc α).mul (hsc α)) (fun x => absPS α (f x))
  have hppi (α : ℝ) : Integrable (fun x => ρ x * (P α (f x))^2) :=
    integral_mul hρ.2.1 ((hpc α).pow 2) (fun x => by simpa only [abs_of_nonneg (sq_nonneg (P α (f x)))] using sqP α (f x))
  let H : ℝ → ℝ := fun α => ∫ x, ρ x*(P α (f x)*S α (f x))
  have hH : Continuous H := by
    apply continuous_of_dominated (bound := ρ)
    · exact fun α => (hpsi α).aestronglyMeasurable
    · intro α
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.1 x)]
        exact mul_le_of_le_one_right (hρ.1 x) (absPS α (f x)))
    · exact hρ.2.1
    · apply Filter.Eventually.of_forall
      intro x
      dsimp [P, S, B]
      fun_prop
  have hleft : 0 ≤ H (Real.pi/2) := integral_nonneg (fun x => mul_nonneg (hρ.1 x) (ps_left (f x) (hf01 x).1))
  by_cases hr : 0 ≤ H (3*Real.pi/4)
  · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_, ?_⟩
    · simp [wt, ps_zero]
    · have hb (x : E3) : ρ x*(P 0 (f x))^2 ≤ 3*e x - 2*(ρ x*(P (3*Real.pi/4) (f x)*S (3*Real.pi/4) (f x))) := by
        by_cases h0 : f x = 0
        · simp [e, U, V, h0, (zero _).2.1]
        · by_cases h1 : f x = 1
          · simp [e, U, V, h0, h1, endpoint, (one 0).2.1]; ring_nf; simp
          · simp only [e, U, V, Set.indicator_apply, Set.mem_ofPred_eq, if_pos h0, if_neg h1, sub_zero]
            have h := sqP 0 (f x)
            have h' := (le_abs_self (P (3*Real.pi/4) (f x)*S (3*Real.pi/4) (f x))).trans (absPS _ _)
            nlinarith [mul_nonneg (hρ.1 x) (sub_nonneg.mpr h), mul_nonneg (hρ.1 x) (sub_nonneg.mpr h')]
      have hi := integral_mono (hppi 0) ((hei.const_mul 3).sub ((hpsi _).const_mul 2)) hb
      simp only [Pi.sub_apply] at hi
      rw [integral_sub (hei.const_mul 3) ((hpsi (3*Real.pi/4)).const_mul 2), integral_const_mul, integral_const_mul] at hi
      change wt ρ (fun x => (P 0 (f x))^2) ≤ _ at hi
      change wt ρ (fun x => (P 0 (f x))^2) ≤ 4*((∫ x in U, ρ x)-(∫ x in V, ρ x))
      change 0 ≤ ∫ x, ρ x*(P (3*Real.pi/4) (f x)*S (3*Real.pi/4) (f x)) at hr
      linarith [heq]
  · obtain ⟨α, hα, hroot⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos] : Real.pi/2 ≤ 3*Real.pi/4)
      hH.continuousOn ⟨le_of_not_ge hr, hleft⟩
    refine ⟨α, ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩, hroot, ?_⟩
    have hb (x : E3) : ρ x*(P α (f x))^2 + 2*(ρ x*(P α (f x)*S α (f x))) ≤ 3*e x := by
      by_cases h0 : f x = 0
      · simp [e, U, V, h0, (zero _).2.1]
      · by_cases h1 : f x = 1
        · simp [e, U, V, h1]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (hρ.1 x) (core_bound hα.1 hα.2)]
        · simp only [e, U, V, Set.indicator_apply, Set.mem_ofPred_eq, if_pos h0, if_neg h1, sub_zero]
          have h := sqP α (f x)
          have h' := (le_abs_self (P α (f x)*S α (f x))).trans (absPS _ _)
          nlinarith [mul_nonneg (hρ.1 x) (sub_nonneg.mpr h), mul_nonneg (hρ.1 x) (sub_nonneg.mpr h')]
    have hi := integral_mono ((hppi α).add ((hpsi α).const_mul 2)) (hei.const_mul 3) hb
    simp only [Pi.add_apply] at hi
    rw [integral_add (hppi α) ((hpsi α).const_mul 2), integral_const_mul, integral_const_mul] at hi
    change (∫ x, ρ x*(P α (f x))^2) + 2*H α ≤ 3*(∫ x, e x) at hi
    rw [hroot] at hi
    change (∫ x, ρ x*(P α (f x))^2) ≤ 4*((∫ x in U, ρ x)-(∫ x in V, ρ x))
    linarith [heq]

end RotateAux

set_option maxHeartbeats 800000 in
theorem rotate : Rotate := by
  obtain ⟨K, hK, hb⟩ := RotateAux.derivative_bound
  refine ⟨3*K^2, by positivity, ?_⟩
  intro ρ f hρ hf hf01
  obtain ⟨α, hα, hz, hm⟩ := RotateAux.choose_angle ρ f hρ hf hf01
  have hb' (x : E3) := hb α (f x) hα.1 hα.2 (hf01 x)
  refine ⟨(fun x => RotateAux.T (f x)), (fun x => RotateAux.P α (f x)),
    (fun x => RotateAux.S α (f x)),
    RotateAux.comp_reg RotateAux.cdT hf hK.le (fun x => (hb' x).1),
    RotateAux.comp_reg (RotateAux.cdP α) hf hK.le (fun x => (hb' x).2.1),
    RotateAux.comp_reg (RotateAux.cdS α) hf hK.le (fun x => (hb' x).2.2),
    ?_, ?_, (fun x => RotateAux.sphere α (f x)), (fun x => RotateAux.orth α (f x)), hz, hm, ?_⟩
  · intro x hx; simpa only [hx] using RotateAux.zero α
  · intro x hx; simpa only [hx] using (RotateAux.one α).1
  · intro a x
    rw [RotateAux.D_comp RotateAux.cdT hf.1, RotateAux.D_comp (RotateAux.cdP α) hf.1,
      RotateAux.D_comp (RotateAux.cdS α) hf.1]
    have hs (z : ℝ) (hz : |z| ≤ K) : (z*D f a x)^2 ≤ K^2*(D f a x)^2 := by
      have hz2 : z^2 ≤ K^2 := by nlinarith [sq_abs z, mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ K + |z| by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hz2 (sq_nonneg (D f a x))]
    nlinarith [hs _ (hb' x).1, hs _ (hb' x).2.1, hs _ (hb' x).2.2]

end

/- 用正弦和余弦递归分配剩余质量。分组后在开平方前加小的正常数，保持光滑性。 -/
section
namespace BackAux

lemma int_mul {ρ f : E3 → ℝ} (hρ : Integrable ρ) (hf : Continuous f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable (fun x => ρ x * f x) :=
  hρ.mul_bdd hf.aestronglyMeasurable (Filter.Eventually.of_forall (by simpa using hb))

lemma D_const (c : ℝ) (a : Fin 3) (x : E3) : D (fun _ => c) a x = 0 := by
  simp [D]

lemma D_mul {f g : E3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (a : Fin 3) (x : E3) : D (fun y => f y * g y) a x = f x * D g a x + D f a x * g x := by
  simp only [D, fderiv_fun_mul (hf.differentiable (by norm_num) x)
    (hg.differentiable (by norm_num) x), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma D_scale {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (a : Fin 3) (x : E3) :
    D (fun y => c * f y) a x = c * D f a x := by
  simpa [D_const] using D_mul contDiff_const hf a x

lemma D_sin {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : Fin 3) (x : E3) :
    D (fun y => Real.sin (f y)) a x = Real.cos (f x) * D f a x := by
  simp [D, fderiv_sin (hf.differentiable (by norm_num) x)]

lemma D_cos {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : Fin 3) (x : E3) :
    D (fun y => Real.cos (f y)) a x = -Real.sin (f x) * D f a x := by
  simp [D, fderiv_cos (hf.differentiable (by norm_num) x)]

lemma D_cont {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : Fin 3) : Continuous (D f a) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma reg_const (c : ℝ) : Reg (fun _ : E3 => c) := by
  exact ⟨contDiff_const, 0, by simp [D_const]⟩

lemma reg_scale {f : E3 → ℝ} (hf : Reg f) (c : ℝ) : Reg (fun x => c * f x) := by
  obtain ⟨K, hK⟩ := hf.2
  refine ⟨contDiff_const.mul hf.1, |c| * K, ?_⟩
  intro a x
  rw [D_scale hf.1, abs_mul]
  exact mul_le_mul_of_nonneg_left (hK a x) (abs_nonneg c)

lemma reg_sin {f : E3 → ℝ} (hf : Reg f) : Reg (fun x => Real.sin (f x)) := by
  obtain ⟨K, hK⟩ := hf.2
  refine ⟨hf.1.sin, K, ?_⟩
  intro a x
  rw [D_sin hf.1, abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hK a x)

lemma reg_cos {f : E3 → ℝ} (hf : Reg f) : Reg (fun x => Real.cos (f x)) := by
  obtain ⟨K, hK⟩ := hf.2
  refine ⟨hf.1.cos, K, ?_⟩
  intro a x
  rw [D_cos hf.1, abs_mul, abs_neg]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hK a x)

lemma reg_mul {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g)
    {A B : ℝ} (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |g x| ≤ B) : Reg (fun x => f x * g x) := by
  obtain ⟨K, hK⟩ := hf.2
  obtain ⟨L, hL⟩ := hg.2
  have hA : 0 ≤ A := (abs_nonneg (f 0)).trans (ha 0)
  have hK0 : 0 ≤ K := (abs_nonneg (D f 0 0)).trans (hK 0 0)
  refine ⟨hf.1.mul hg.1, A * L + K * B, ?_⟩
  intro a x
  rw [D_mul hf.1 hg.1]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul (ha x) (hL a x) (abs_nonneg _) hA)
    (mul_le_mul (hK a x) (hb x) (abs_nonneg _) hK0)

lemma good_mul {ρ c : E3 → ℝ} (hρ : Good ρ) (hc : Continuous c)
    (hb : ∀ x, 0 ≤ c x ∧ c x ≤ 1) : Good (fun x => ρ x * c x) := by
  have hle : ∀ x, ρ x * c x ≤ ρ x := fun x => mul_le_of_le_one_right (hρ.1 x) (hb x).2
  have hn : ∀ x, 0 ≤ ρ x * c x := fun x => mul_nonneg (hρ.1 x) (hb x).1
  refine ⟨hn, int_mul hρ.2.1 hc (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2), ?_⟩
  apply hρ.2.2.mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact ((hρ.2.1.aestronglyMeasurable.mul hc.aestronglyMeasurable).aemeasurable.pow_const _).aestronglyMeasurable
  · intro x
    change |(ρ x * c x) ^ (5/3:ℝ)| ≤ (ρ x) ^ (5/3:ℝ)
    rw [abs_of_nonneg (Real.rpow_nonneg (hn x) _)]
    exact Real.rpow_le_rpow (hn x) (hle x) (by norm_num)

lemma energy_integrable {m : ℕ} {ρ : E3 → ℝ} {f : Fin m → E3 → ℝ}
    (hρ : Integrable ρ) (hf : ∀ i, Reg (f i)) (a : Fin 3) :
    Integrable (fun x => ρ x * ∑ i, (D (f i) a x)^2) := by
  choose K hK using fun i => (hf i).2
  apply int_mul hρ (continuous_finset_sum _ (fun i _ => (D_cont (hf i).1 a).pow 2))
    (B := ∑ i, (K i)^2)
  intro x
  rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  apply Finset.sum_le_sum
  intro i _
  exact sq_le_sq' (by have := hK i a x; exact (abs_le.mp this).1) (by exact (abs_le.mp (hK i a x)).2)

lemma quad_integrable {m : ℕ} {ρ : E3 → ℝ} {f : Fin m → E3 → ℝ}
    (hρ : Integrable ρ) (hf : ∀ i, Continuous (f i)) (hb : ∀ i x, |f i x| ≤ 1)
    (u : Fin m → ℝ) : Integrable (fun x => ρ x * (∑ i, u i * f i x)^2) := by
  apply int_mul hρ ((continuous_finset_sum _ (fun i _ => continuous_const.mul (hf i))).pow 2)
    (B := (∑ i, |u i|)^2)
  intro x
  rw [abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq'
  all_goals
    have hh : |∑ i, u i * f i x| ≤ ∑ i, |u i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)).trans_eq (mul_one _)))
    first | exact (abs_le.mp hh).1 | exact (abs_le.mp hh).2

lemma split_square {s c z y : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : s^2 + c^2 = 1) :
    (s*z + c*y)^2 ≤ 2*z^2 + c*y^2 := by
  have hn : 0 ≤ (s*y - (1+c)*z)^2 := sq_nonneg _
  have heq : (1+c) * (2*z^2 + c*y^2 - (s*z+c*y)^2) =
      (1-c)*(1+c)*z^2 + c*(s*y-(1+c)*z)^2 := by
    linear_combination -((1+c)*z^2+c*y^2)*hs
  have h0 : 0 ≤ (1-c)*(1+c)*z^2 := by exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hc1) (by linarith)) (sq_nonneg _)
  have h1 : 0 ≤ c*(s*y-(1+c)*z)^2 := mul_nonneg hc hn
  have hp : 0 < 1+c := by linarith
  nlinarith

lemma D_sum {m : ℕ} {f : Fin m → E3 → ℝ} (hf : ∀ i, ContDiff ℝ 1 (f i))
    (a : Fin 3) (x : E3) : D (fun y => ∑ i, f i y) a x = ∑ i, D (f i) a x := by
  simp only [D, fderiv_fun_sum (fun i _ => (hf i).differentiable (by norm_num) x),
    sum_apply]

lemma D_sq {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (a : Fin 3) (x : E3) :
    D (fun y => (f y)^2) a x = 2*f x*D f a x := by
  simpa only [pow_two] using (D_mul hf hf a x).trans (by ring)

lemma sphere_orth {m : ℕ} {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i))
    (hs : ∀ x, ∑ i, (f i x)^2 = 1) (a : Fin 3) (x : E3) :
    ∑ i, f i x * D (f i) a x = 0 := by
  have he : (fun y => ∑ i, (f i y)^2) = (fun _ : E3 => (1:ℝ)) := funext hs
  have hh := congrArg (fun g => D g a x) he
  rw [D_sum (fun i => (hf i).1.pow 2), D_const] at hh
  simp_rw [D_sq (hf _).1, mul_assoc] at hh
  rw [← Finset.mul_sum] at hh
  linarith

lemma rotate_energy {m : ℕ} {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i))
    (hs : ∀ x, ∑ i, (f i x)^2 = 1) {t : E3 → ℝ} (ht : Reg t)
    (a : Fin 3) (x : E3) :
    (D (fun y => Real.sin (t y)) a x)^2 +
      (∑ i, (D (fun y => Real.cos (t y) * f i y) a x)^2) =
      (D t a x)^2 + (Real.cos (t x))^2 * ∑ i, (D (f i) a x)^2 := by
  simp_rw [D_mul ht.1.cos (hf _).1, D_cos ht.1, D_sin ht.1]
  have he : ∀ i, (Real.cos (t x) * D (f i) a x + -Real.sin (t x) * D t a x * f i x)^2 =
      (Real.cos (t x))^2 * (D (f i) a x)^2 +
      (Real.sin (t x))^2 * (D t a x)^2 * (f i x)^2 -
      (2 * Real.cos (t x) * Real.sin (t x) * D t a x) * (f i x * D (f i) a x) := by
    intro i; ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs x, sphere_orth hf hs a x]
  nlinarith [congrArg (fun z : ℝ => (D t a x)^2 * z) (Real.sin_sq_add_cos_sq (t x))]

def angle (u : E3 → ℝ) (x : E3) : ℝ := Real.pi / 2 * u x

def co (u : E3 → ℝ) (x : E3) : ℝ := Real.cos (angle u x)

def si (u : E3 → ℝ) (x : E3) : ℝ := Real.sin (angle u x)

lemma angle_reg {u : E3 → ℝ} (hu : Reg u) : Reg (angle u) := reg_scale hu _
lemma co_reg {u : E3 → ℝ} (hu : Reg u) : Reg (co u) := reg_cos (angle_reg hu)
lemma si_reg {u : E3 → ℝ} (hu : Reg u) : Reg (si u) := reg_sin (angle_reg hu)

lemma co_bounds {u : E3 → ℝ} (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : E3) :
    0 ≤ co u x ∧ co u x ≤ 1 := by
  have hp := Real.pi_pos
  have hh := hu x
  exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by dsimp [angle]; nlinarith,
    by dsimp [angle]; nlinarith⟩, Real.cos_le_one _⟩

lemma si_bounds {u : E3 → ℝ} (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (x : E3) :
    0 ≤ si u x ∧ si u x ≤ 1 := by
  have hp := Real.pi_pos
  have hh := hu x
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [angle]; exact mul_nonneg (by positivity) hh.1)
    (by dsimp [angle]; nlinarith), Real.sin_le_one _⟩

lemma co_at_one {u : E3 → ℝ} {x : E3} (h : u x = 1) : co u x = 0 := by
  simp [co, angle, h, Real.cos_pi_div_two]
lemma co_at_zero {u : E3 → ℝ} {x : E3} (h : u x = 0) : co u x = 1 := by
  simp [co, angle, h]
lemma si_at_zero {u : E3 → ℝ} {x : E3} (h : u x = 0) : si u x = 0 := by
  simp [si, angle, h]

lemma cut_mass {ρ u : E3 → ℝ} (hρ : Good ρ) (hu : Reg u)
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {d : ℝ}
    (hd : d ≤ ∫ x in {x | u x = 1}, ρ x)
    (ht : (∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) ≤ (1/4:ℝ)*d) :
    d ≤ mass ρ - mass (fun x => ρ x * co u x) ∧
    (∫ x in {x | u x ≠ 0}, ρ x) ≤ (5/4:ℝ) * (mass ρ - mass (fun x => ρ x * co u x)) := by
  have hc := co_bounds hb
  have hi := (good_mul hρ (co_reg hu).1.continuous hc).2.1
  have hm1 : MeasurableSet {x | u x = 1} := isClosed_eq hu.1.continuous continuous_const |>.measurableSet
  have hm0 : MeasurableSet {x | u x ≠ 0} := (isClosed_eq hu.1.continuous continuous_const).isOpen_compl.measurableSet
  have hmt : MeasurableSet {x | 0 < u x ∧ u x < 1} :=
    (isOpen_lt continuous_const hu.1.continuous).measurableSet.inter
      (isOpen_lt hu.1.continuous continuous_const).measurableSet
  have hl : (∫ x in {x | u x = 1}, ρ x) ≤ mass ρ - mass (fun x => ρ x * co u x) := by
    rw [mass, mass, ← integral_sub hρ.2.1 hi, ← integral_indicator hm1]
    apply integral_mono (hρ.2.1.indicator hm1) (hρ.2.1.sub hi)
    intro x
    by_cases hx : u x = 1
    · simp [Set.indicator_of_mem, hx, co_at_one hx]
    · simp only [Set.indicator, Set.mem_setOf_eq, hx, ↓reduceIte, Pi.sub_apply]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (hρ.1 x) (hc x).2)
  refine ⟨hd.trans hl, ?_⟩
  have hh : (∫ x in {x | u x ≠ 0}, ρ x) ≤
      mass ρ - mass (fun x => ρ x * co u x) + ∫ x in {x | 0 < u x ∧ u x < 1}, ρ x := by
    rw [mass, mass, ← integral_sub hρ.2.1 hi,
      ← integral_indicator hmt, ← integral_add (f := fun x => ρ x - ρ x * co u x) (g := {x | 0 < u x ∧ u x < 1}.indicator ρ) (hρ.2.1.sub hi) (hρ.2.1.indicator hmt),
      ← integral_indicator hm0]
    apply integral_mono (hρ.2.1.indicator hm0) ((hρ.2.1.sub hi).add (hρ.2.1.indicator hmt))
    intro x
    by_cases h0 : u x = 0
    · simp [h0, co_at_zero h0]
    by_cases h1 : u x = 1
    · simp [h1, co_at_one h1]
    have hx : 0 < u x ∧ u x < 1 := ⟨lt_of_le_of_ne (hb x).1 (Ne.symm h0), lt_of_le_of_ne (hb x).2 h1⟩
    simp only [Set.indicator, Set.mem_setOf_eq, ne_eq, h0, hx, not_false_eq_true, true_and, ↓reduceIte, Pi.add_apply, Pi.sub_apply]
    nlinarith [mul_le_of_le_one_right (hρ.1 x) (hc x).2]
  linarith

lemma cut_tf {ρ u : E3 → ℝ} (hρ : Good ρ) (hu : Reg u)
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1) :
    (∫ x in {x | u x = 1}, TF ρ x) ≤ mass (TF ρ) - mass (TF (fun x => ρ x * co u x)) := by
  have hc := co_bounds hb
  have hi := (good_mul hρ (co_reg hu).1.continuous hc).2.2
  have hm1 : MeasurableSet {x | u x = 1} := isClosed_eq hu.1.continuous continuous_const |>.measurableSet
  rw [mass, mass, ← integral_sub hρ.2.2 hi, ← integral_indicator hm1]
  apply integral_mono (hρ.2.2.indicator hm1) (hρ.2.2.sub hi)
  intro x
  by_cases hx : u x = 1
  · simp [Set.indicator_of_mem, hx, co_at_one hx, TF, Real.zero_rpow (by norm_num : (5/3:ℝ) ≠ 0)]
  · simp only [Set.indicator, Set.mem_setOf_eq, hx, ↓reduceIte, Pi.sub_apply]
    apply sub_nonneg.mpr
    exact Real.rpow_le_rpow (mul_nonneg (hρ.1 x) (hc x).1)
      (mul_le_of_le_one_right (hρ.1 x) (hc x).2) (by norm_num)

structure Packet (ρ : E3 → ℝ) (C : ℝ) where
  m : ℕ
  f : Fin m → E3 → ℝ
  reg : ∀ i, Reg (f i)
  bounds : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1
  sphere : ∀ x, ∑ i, (f i x)^2 = 1
  w : Fin m → ℝ
  w_bounds : ∀ i, 0 ≤ w i ∧ w i ≤ 1/64
  w_sum : (∑ i, w i) ≤ (5/4:ℝ) * mass ρ
  quadratic : ∀ u, quad ρ f u ≤ 2 * ∑ i, w i * (u i)^2
  energy : ∀ a, en ρ f a ≤ C * mass (TF ρ)

lemma packet_base {ρ : E3 → ℝ} (hρ : Good ρ) {C : ℝ} (hC : 0 ≤ C)
    (hm : mass ρ < 1/64) : Nonempty (Packet ρ C) := by
  have hm0 : 0 ≤ mass ρ := integral_nonneg hρ.1
  have ht0 : 0 ≤ mass (TF ρ) := integral_nonneg (fun x => Real.rpow_nonneg (hρ.1 x) _)
  refine ⟨{
    m := 1
    f := fun _ _ => 1
    reg := fun _ => reg_const 1
    bounds := fun _ _ => ⟨by norm_num, le_rfl⟩,
    sphere := ?_, w := fun _ => mass ρ, w_bounds := fun _ => ⟨hm0, hm.le⟩,
    w_sum := ?_, quadratic := ?_, energy := ?_ }⟩
  · intro x; simp
  · simpa using (show mass ρ ≤ (5/4:ℝ)*mass ρ by linarith)
  · intro u
    simp only [quad, wt, Fin.sum_univ_one, mul_one, integral_mul_const]
    change mass ρ * (u 0)^2 ≤ 2 * (mass ρ * (u 0)^2)
    nlinarith [mul_nonneg hm0 (sq_nonneg (u 0))]
  · intro a
    simp only [en, D_const, sq, mul_zero, Finset.sum_const_zero, integral_zero]
    exact mul_nonneg hC ht0

lemma packet_step {ρ u : E3 → ℝ} (hρ : Good ρ) (hu : Reg u)
    (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {d K : ℝ} (hK : 0 ≤ K)
    (hd : d ≤ ∫ x in {x | u x = 1}, ρ x)
    (hw : (∫ x in {x | u x ≠ 0}, ρ x) ≤ 1/64)
    (ht : (∫ x in {x | 0 < u x ∧ u x < 1}, ρ x) ≤ (1/4:ℝ)*d)
    (he : ∀ a, (∫ x, ρ x * (D u a x)^2) ≤ K * ∫ x in {x | u x = 1}, TF ρ x)
    (p : Packet (fun x => ρ x * co u x) ((Real.pi/2)^2*K)) :
    Nonempty (Packet ρ ((Real.pi/2)^2*K)) := by
  classical
  let f : Fin (p.m+1) → E3 → ℝ := Fin.cons (si u) (fun i x => co u x * p.f i x)
  let w : Fin (p.m+1) → ℝ := Fin.cons (∫ x in {x | u x ≠ 0}, ρ x) p.w
  have hc := co_bounds hb
  have hs := si_bounds hb
  have hρ' := good_mul hρ (co_reg hu).1.continuous hc
  have hf : ∀ i, Reg (f i) := by
    intro i
    refine Fin.cases (si_reg hu) (fun j => ?_) i
    exact reg_mul (co_reg hu) (p.reg j)
      (fun x => by rw [abs_of_nonneg (hc x).1]; exact (hc x).2)
      (fun x => by rw [abs_of_nonneg (p.bounds j x).1]; exact (p.bounds j x).2)
  have hfb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1 := by
    intro i
    refine Fin.cases hs (fun j x => ?_) i
    exact ⟨mul_nonneg (hc x).1 (p.bounds j x).1,
      (mul_le_mul (hc x).2 (p.bounds j x).2 (p.bounds j x).1 (by norm_num)).trans_eq (one_mul 1)⟩
  refine ⟨{
    m := p.m+1
    f := f
    reg := hf
    bounds := hfb
    sphere := ?_, w := w, w_bounds := ?_, w_sum := ?_, quadratic := ?_, energy := ?_ }⟩
  · intro x
    simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.mul_sum]
    rw [p.sphere, mul_one]
    exact Real.sin_sq_add_cos_sq _
  · intro i
    refine Fin.cases ⟨integral_nonneg (fun x => hρ.1 x), hw⟩ p.w_bounds i
  · simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hm := (cut_mass hρ hu hb hd ht).2
    linarith [p.w_sum]
  · intro v
    let y : E3 → ℝ := fun x => ∑ i, v i.succ * p.f i x
    have hm0 : MeasurableSet {x | u x ≠ 0} :=
      (isClosed_eq hu.1.continuous continuous_const).isOpen_compl.measurableSet
    have hleft := quad_integrable hρ.2.1 (fun i => (hf i).1.continuous)
      (fun i x => by rw [abs_of_nonneg (hfb i x).1]; exact (hfb i x).2) v
    have htail := quad_integrable hρ'.2.1 (fun i => (p.reg i).1.continuous)
      (fun i x => by rw [abs_of_nonneg (p.bounds i x).1]; exact (p.bounds i x).2) (fun i => v i.succ)
    have hmajor := ((hρ.2.1.indicator hm0).mul_const (2*(v 0)^2)).add htail
    have hi : quad ρ f v ≤
        2*(v 0)^2 * (∫ x in {x | u x ≠ 0}, ρ x) +
          quad (fun x => ρ x * co u x) p.f (fun i => v i.succ) := by
      have hpw : ∀ x, ρ x * (∑ i, v i * f i x)^2 ≤
          {x | u x ≠ 0}.indicator ρ x * (2*(v 0)^2) + (ρ x * co u x) * (y x)^2 := by
        intro x
        have hsum : (∑ i, v i * f i x) = si u x * v 0 + co u x * y x := by
          simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, y]
          rw [Finset.mul_sum]
          congr 1
          · ring
          · apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum]
        by_cases hx : u x = 0
        · simp [hx, co_at_zero hx, si_at_zero hx]
        · simp only [Set.indicator, Set.mem_setOf_eq, ne_eq, hx, ↓reduceIte]
          have hh := split_square (z := v 0) (y := y x) (hc x).1 (hc x).2
            (Real.sin_sq_add_cos_sq (angle u x))
          have := mul_le_mul_of_nonneg_left hh (hρ.1 x)
          dsimp [si, co] at *
          nlinarith
      have hh := integral_mono hleft hmajor hpw
      simp only [Pi.add_apply] at hh
      rw [integral_add ((hρ.2.1.indicator hm0).mul_const _) htail,
        integral_mul_const, integral_indicator hm0] at hh
      change quad ρ f v ≤ _ at hh
      dsimp [quad, wt, y] at *
      nlinarith
    simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linarith [p.quadratic (fun i => v i.succ)]
  · intro a
    have hit : Integrable (fun x => ρ x * (D (angle u) a x)^2) := by
      obtain ⟨L, hL⟩ := (angle_reg hu).2
      exact int_mul hρ.2.1 ((D_cont (angle_reg hu).1 a).pow 2)
        (fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (abs_le.mp (hL a x)).1 (abs_le.mp (hL a x)).2)
    have htail := energy_integrable hρ'.2.1 p.reg a
    have hi : en ρ f a ≤ (∫ x, ρ x * (D (angle u) a x)^2) + en (fun x => ρ x * co u x) p.f a := by
      rw [en, en, ← integral_add hit htail]
      apply integral_mono (energy_integrable hρ.2.1 hf a) (hit.add htail)
      intro x
      have hh : (D (si u) a x)^2 +
          (∑ i, (D (fun y => co u y * p.f i y) a x)^2) =
          (D (angle u) a x)^2 + (co u x)^2 * ∑ i, (D (p.f i) a x)^2 :=
        rotate_energy p.reg p.sphere (angle_reg hu) a x
      have hc2 : (co u x)^2 ≤ co u x := by nlinarith [(hc x).1, (hc x).2]
      have hz : 0 ≤ ∑ i, (D (p.f i) a x)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc2 hz) (hρ.1 x)
      simp only [f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      change ρ x * ((D (si u) a x)^2 + ∑ i, (D (fun y => co u y * p.f i y) a x)^2) ≤ _
      rw [hh]
      simp only [Pi.add_apply]
      nlinarith
    have hieq : (∫ x, ρ x * (D (angle u) a x)^2) =
        (Real.pi/2)^2 * ∫ x, ρ x * (D u a x)^2 := by
      change (∫ x, ρ x * (D (fun y => Real.pi/2*u y) a x)^2) = _
      simp_rw [D_scale hu.1, mul_pow]
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    have htf := cut_tf hρ hu hb
    have he1 := mul_le_mul_of_nonneg_left (he a) (sq_nonneg (Real.pi/2))
    have he2 := mul_le_mul_of_nonneg_left htf (mul_nonneg (sq_nonneg (Real.pi/2)) hK)
    rw [hieq] at hi
    nlinarith [p.energy a]

lemma packets (cut : Cuts) : ∃ C : ℝ, 0 < C ∧ ∀ ρ, Good ρ → Nonempty (Packet ρ C) := by
  obtain ⟨d, K, hd, hdb, hK, hcut⟩ := cut (1/64) (1/4) (by norm_num) (by norm_num)
  let C : ℝ := (Real.pi/2)^2*K
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hh : ∀ k : ℕ, ∀ ρ, Good ρ → mass ρ < (k:ℝ)*d → Nonempty (Packet ρ C) := by
    intro k
    induction k with
    | zero =>
      intro ρ hρ hm
      have : 0 ≤ mass ρ := integral_nonneg hρ.1
      simp only [Nat.cast_zero, zero_mul] at hm
      exact False.elim (not_lt_of_ge this hm)
    | succ k ih =>
      intro ρ hρ hm
      by_cases hb : mass ρ < 1/64
      · exact packet_base hρ hC.le hb
      obtain ⟨u, hu, hub, hud, huw, hut, hue⟩ := hcut ρ hρ (le_of_not_gt hb)
      have hρ' := good_mul hρ (co_reg hu).1.continuous (co_bounds hub)
      have hmass := (cut_mass hρ hu hub hud hut).1
      have hm' : mass (fun x => ρ x * co u x) < (k:ℝ)*d := by
        push_cast at hm
        nlinarith
      obtain ⟨p⟩ := ih _ hρ' hm'
      exact packet_step hρ hu hub hK.le hud huw hut hue p
  intro ρ hρ
  obtain ⟨k, hk⟩ := exists_nat_gt (mass ρ / d)
  exact hh k ρ hρ ((div_lt_iff₀ hd).mp hk)

lemma D_finset_sum {m : ℕ} (S : Finset (Fin m)) {f : Fin m → E3 → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (a : Fin 3) (x : E3) :
    D (fun y => ∑ i ∈ S, f i y) a x = ∑ i ∈ S, D (f i) a x := by
  simp only [D, fderiv_fun_sum (fun i _ => (hf i).differentiable (by norm_num) x),
    sum_apply]

lemma D_add_const {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (a : Fin 3) (x : E3) :
    D (fun y => f y + c) a x = D f a x := by
  simp [D, fderiv_fun_add (hf.differentiable (by norm_num) x) (differentiableAt_const c)]

lemma root_energy {m : ℕ} {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i))
    (S : Finset (Fin m)) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (fun x => Real.sqrt ((∑ i ∈ S, (f i x)^2)+δ)) ∧
    ∀ a x, (D (fun y => Real.sqrt ((∑ i ∈ S, (f i y)^2)+δ)) a x)^2 ≤
      ∑ i ∈ S, (D (f i) a x)^2 := by
  let r : E3 → ℝ := fun x => Real.sqrt ((∑ i ∈ S, (f i x)^2)+δ)
  have hpos : ∀ x, 0 < (∑ i ∈ S, (f i x)^2)+δ := by
    intro x
    have := Finset.sum_nonneg (s := S) (fun i _ => sq_nonneg (f i x))
    linarith
  have hsum : ContDiff ℝ 1 (fun x => (∑ i ∈ S, (f i x)^2)+δ) :=
    (ContDiff.sum (fun i _ => (hf i).1.pow 2)).add contDiff_const
  have hr : ContDiff ℝ 1 r := hsum.sqrt (fun x => (hpos x).ne')
  refine ⟨hr, ?_⟩
  intro a x
  have he : (fun y => (r y)^2) = (fun y => (∑ i ∈ S, (f i y)^2)+δ) :=
    funext (fun y => Real.sq_sqrt (hpos y).le)
  have hd := congrArg (fun g => D g a x) he
  rw [D_sq hr, D_add_const (ContDiff.sum (fun i _ => (hf i).1.pow 2)),
    D_finset_sum S (fun i => (hf i).1.pow 2)] at hd
  simp_rw [D_sq (hf _).1, mul_assoc, ← Finset.mul_sum] at hd
  have hd' : r x * D r a x = ∑ i ∈ S, f i x * D (f i) a x := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => f i x) (fun i => D (f i) a x)
  rw [← hd', mul_pow] at hcs
  have hr2 : (r x)^2 = (∑ i ∈ S, (f i x)^2)+δ := Real.sq_sqrt (hpos x).le
  have hz : 0 ≤ ∑ i ∈ S, (D (f i) a x)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hh : 0 ≤ δ * ∑ i ∈ S, (D (f i) a x)^2 := mul_nonneg hδ.le hz
  have hrpos : 0 < (r x)^2 := by rw [hr2]; exact hpos x
  apply (mul_le_mul_iff_right₀ hrpos).mp
  exact hcs.trans (mul_le_mul_of_nonneg_right (by linarith [hr2]) hz)

lemma root_reg {m : ℕ} {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i))
    (S : Finset (Fin m)) {δ : ℝ} (hδ : 0 < δ) :
    Reg (fun x => Real.sqrt ((∑ i ∈ S, (f i x)^2)+δ)) := by
  obtain ⟨hr, he⟩ := root_energy hf S hδ
  choose K hK using fun i => (hf i).2
  refine ⟨hr, Real.sqrt (∑ i ∈ S, (K i)^2), ?_⟩
  intro a x
  apply Real.abs_le_sqrt
  apply (he a x).trans
  exact Finset.sum_le_sum (fun i _ => sq_le_sq' (abs_le.mp (hK i a x)).1 (abs_le.mp (hK i a x)).2)

lemma root_upper {m : ℕ} (S : Finset (Fin m)) (z : Fin m → ℝ)
    (hz : ∀ i, 0 ≤ z i) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt ((∑ i ∈ S, (z i)^2)+δ) ≤ (∑ i ∈ S, z i) + Real.sqrt δ := by
  have hsum := Finset.sum_nonneg (s := S) (fun i _ => hz i)
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := S) (fun i _ => hz i)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have := Real.sq_sqrt hδ
  have := mul_nonneg hsum (Real.sqrt_nonneg δ)
  nlinarith

lemma smooth_family {m n : ℕ} {f : Fin m → E3 → ℝ}
    (hf : ∀ i, Reg (f i)) (hb : ∀ i x, 0 ≤ f i x)
    (hs : ∀ x, ∑ i, (f i x)^2 = 1) (g : Fin m → Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : Fin n → E3 → ℝ, (∀ j, Reg (h j)) ∧
      (∀ x, ∑ j, (h j x)^2 = 1) ∧ (∀ j x, 0 ≤ h j x) ∧
      (∀ j x, h j x ≤ (∑ i ∈ Finset.univ.filter (fun i => g i = j), f i x) + Real.sqrt δ) ∧
      ∀ a x, (∑ j, (D (h j) a x)^2) ≤ ∑ i, (D (f i) a x)^2 := by
  classical
  let S : Fin n → Finset (Fin m) := fun j => Finset.univ.filter (fun i => g i = j)
  let r : Fin n → E3 → ℝ := fun j x => Real.sqrt ((∑ i ∈ S j, (f i x)^2)+δ)
  let k : ℝ := Real.sqrt (1+(n:ℝ)*δ)
  let h : Fin n → E3 → ℝ := fun j x => k⁻¹*r j x
  have hN : 1 ≤ 1+(n:ℝ)*δ := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le
    linarith
  have hk : 1 ≤ k := by simpa [k] using Real.sqrt_le_sqrt hN
  have hk0 : 0 < k := by linarith
  have hk2 : k^2 = 1+(n:ℝ)*δ := Real.sq_sqrt (by linarith)
  have hki : 0 ≤ k⁻¹ := inv_nonneg.mpr hk0.le
  have hki1 : k⁻¹ ≤ 1 := (inv_le_one₀ hk0).mpr hk
  have hki2 : (k⁻¹)^2 ≤ 1 := by nlinarith
  have hr : ∀ j, Reg (r j) := fun j => root_reg hf (S j) hδ
  have hr2 : ∀ j x, (r j x)^2 = (∑ i ∈ S j, (f i x)^2)+δ := by
    intro j x
    exact Real.sq_sqrt (add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hδ.le)
  refine ⟨h, fun j => reg_scale (hr j) k⁻¹, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [h, mul_pow, ← Finset.mul_sum, hr2, Finset.sum_add_distrib]
    have he : (∑ j, ∑ i ∈ S j, (f i x)^2) = 1 := by
      change (∑ j, ∑ i ∈ Finset.univ.filter (fun i => g i = j), (f i x)^2) = 1
      rw [Finset.sum_fiberwise, hs]
    rw [he]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hk2, ← mul_pow, inv_mul_cancel₀ hk0.ne']
    norm_num
  · intro j x; exact mul_nonneg hki (Real.sqrt_nonneg _)
  · intro j x
    have hh := mul_le_of_le_one_left (Real.sqrt_nonneg ((∑ i ∈ S j, (f i x)^2)+δ)) hki1
    exact hh.trans (root_upper (S j) (fun i => f i x) (fun i => hb i x) hδ.le)
  · intro a x
    have hh : ∀ j, (D (h j) a x)^2 ≤ ∑ i ∈ S j, (D (f i) a x)^2 := by
      intro j
      change (D (fun y => k⁻¹*r j y) a x)^2 ≤ _
      rw [D_scale (hr j).1, mul_pow]
      exact (mul_le_mul_of_nonneg_left ((root_energy hf (S j) hδ).2 a x) (sq_nonneg _)).trans
        (mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hki2)
    exact (Finset.sum_le_sum (fun j _ => hh j)).trans_eq (Finset.sum_fiberwise _ _ _)

lemma sphere_bound {n : ℕ} {h : Fin n → E3 → ℝ}
    (hs : ∀ x, ∑ i, (h i x)^2 = 1) (hn : ∀ i x, 0 ≤ h i x) :
    ∀ i x, |h i x| ≤ 1 := by
  intro i x
  have hh : (h i x)^2 ≤ 1 := by
    rw [← hs x]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (h j x)) (Finset.mem_univ i)
  rw [abs_of_nonneg (hn i x)]
  nlinarith

lemma quadratic_dominate {m n : ℕ} {ρ : E3 → ℝ} (hρ : Good ρ)
    {f : Fin m → E3 → ℝ} (hf : ∀ i, Reg (f i))
    (hfb : ∀ i x, 0 ≤ f i x ∧ f i x ≤ 1)
    {h : Fin n → E3 → ℝ} (hh : ∀ j, Reg (h j))
    (hhs : ∀ x, ∑ j, (h j x)^2 = 1) (hhn : ∀ j x, 0 ≤ h j x)
    (g : Fin m → Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdom : ∀ j x, h j x ≤ (∑ i ∈ Finset.univ.filter (fun i => g i = j), f i x) + Real.sqrt δ)
    (hq : ∀ v : Fin n → ℝ, quad ρ f (fun i => |v (g i)|) ≤ (5/64:ℝ) * ∑ j, (v j)^2)
    (hd : δ*(n:ℝ)*mass ρ ≤ 1/64) :
    ∀ v : Fin n → ℝ, quad ρ h v ≤ (1/4:ℝ)*∑ j, (v j)^2 := by
  classical
  intro v
  let A : E3 → ℝ := fun x => ∑ i, |v (g i)| * f i x
  let V : ℝ := ∑ j, (v j)^2
  have hV : 0 ≤ V := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hA : ∀ x, 0 ≤ A x := fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (hfb i x).1)
  have hcs : (∑ j, |v j|)^2 ≤ (n:ℝ)*V := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => (1:ℝ)) (fun j => |v j|)
    simpa [V] using hc
  have hab : ∀ x, |∑ j, v j * h j x| ≤ A x + Real.sqrt δ * ∑ j, |v j| := by
    intro x
    have he : (∑ j, |v j| * ∑ i ∈ Finset.univ.filter (fun i => g i = j), f i x) = A x := by
      simp_rw [Finset.mul_sum]
      calc
        _ = ∑ j, ∑ i ∈ Finset.univ.filter (fun i => g i = j), |v (g i)| * f i x := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
        _ = A x := Finset.sum_fiberwise _ _ _
    calc
      |∑ j, v j * h j x| ≤ ∑ j, |v j * h j x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |v j| * h j x := by simp_rw [abs_mul, abs_of_nonneg (hhn _ x)]
      _ ≤ ∑ j, |v j| * ((∑ i ∈ Finset.univ.filter (fun i => g i = j), f i x) + Real.sqrt δ) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdom j x) (abs_nonneg _))
      _ = A x + Real.sqrt δ * ∑ j, |v j| := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [he, ← Finset.sum_mul]
        ring
  have hpw : ∀ x, (∑ j, v j * h j x)^2 ≤ 2*(A x)^2 + 2*δ*(n:ℝ)*V := by
    intro x
    have hB : 0 ≤ Real.sqrt δ * ∑ j, |v j| := by positivity
    have hab2 : (∑ j, v j * h j x)^2 ≤ (A x + Real.sqrt δ * ∑ j, |v j|)^2 :=
      sq_le_sq' (abs_le.mp (hab x)).1 (abs_le.mp (hab x)).2
    have hb2 : (Real.sqrt δ * ∑ j, |v j|)^2 ≤ δ*(n:ℝ)*V := by
      rw [mul_pow, Real.sq_sqrt hδ]
      nlinarith [mul_le_mul_of_nonneg_left hcs hδ]
    nlinarith [sq_nonneg (A x - Real.sqrt δ * ∑ j, |v j|)]
  have hiA := quad_integrable hρ.2.1 (fun i => (hf i).1.continuous)
    (fun i x => by rw [abs_of_nonneg (hfb i x).1]; exact (hfb i x).2) (fun i => |v (g i)|)
  have hih := quad_integrable hρ.2.1 (fun j => (hh j).1.continuous) (sphere_bound hhs hhn) v
  have hi : quad ρ h v ≤ 2*quad ρ f (fun i => |v (g i)|) + mass ρ * (2*δ*(n:ℝ)*V) := by
    have hmajor := (hiA.const_mul 2).add (hρ.2.1.mul_const (2*δ*(n:ℝ)*V))
    have hpoint : ∀ x, ρ x * (∑ j, v j * h j x)^2 ≤
        2*(ρ x*(A x)^2) + ρ x*(2*δ*(n:ℝ)*V) := by
      intro x
      nlinarith [mul_le_mul_of_nonneg_left (hpw x) (hρ.1 x)]
    have hi := integral_mono hih hmajor hpoint
    simp only [Pi.add_apply] at hi
    rw [integral_add (hiA.const_mul 2) (hρ.2.1.mul_const _), integral_const_mul, integral_mul_const] at hi
    exact hi
  have hq' := hq v
  have hd' := mul_le_mul_of_nonneg_right hd hV
  change quad ρ f (fun i => |v (g i)|) ≤ (5/64:ℝ)*V at hq'
  change quad ρ h v ≤ (1/4:ℝ)*V
  nlinarith

lemma packet_finish (grouping : Grouping) {ρ : E3 → ℝ} (hρ : Good ρ)
    {C : ℝ} (p : Packet ρ C) (n : ℕ) (hn : 1 ≤ n) (hm : mass ρ ≤ (n:ℝ)/64) :
    ∃ h : Fin n → E3 → ℝ, (∀ i, Reg (h i)) ∧
      (∀ x, ∑ i, (h i x)^2 = 1) ∧
      (∀ v, quad ρ h v ≤ (1/4:ℝ)*∑ i, (v i)^2) ∧
      ∀ a, en ρ h a ≤ C*mass (TF ρ) := by
  classical
  let w : Fin p.m → ℝ := fun i => (4/5:ℝ)*p.w i
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1/64 := by
    intro i
    dsimp [w]
    constructor
    · exact mul_nonneg (by norm_num) (p.w_bounds i).1
    · nlinarith [(p.w_bounds i).1, (p.w_bounds i).2]
  have hws : (∑ i, w i) ≤ (n:ℝ)/64 := by
    dsimp [w]
    rw [← Finset.mul_sum]
    nlinarith [p.w_sum]
  obtain ⟨g, hg⟩ := grouping hn w hw hws
  let δ : ℝ := 1 / ((n:ℝ)+1)^2
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hden : 0 < ((n:ℝ)+1)^2 := by positivity
  have hδ : 0 < δ := div_pos (by norm_num) hden
  have hδeq : δ * ((n:ℝ)+1)^2 = 1 := by dsimp [δ]; field_simp
  have hδn : δ*(n:ℝ)^2 ≤ 1 := by
    have hle : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle hδ.le]
  have hδmass : δ*(n:ℝ)*mass ρ ≤ 1/64 := by
    have hh := mul_le_mul_of_nonneg_left hm (mul_nonneg hδ.le hn0)
    nlinarith
  obtain ⟨h, hreg, hs, hnonneg, hdom, henergy⟩ :=
    smooth_family p.reg (fun i x => (p.bounds i x).1) p.sphere g hδ
  refine ⟨h, hreg, hs, ?_, ?_⟩
  · apply quadratic_dominate hρ p.reg p.bounds hreg hs hnonneg g hδ.le hdom ?_ hδmass
    intro v
    have hq := p.quadratic (fun i => |v (g i)|)
    have hh := hg v
    simp only [sq_abs] at hq
    dsimp [w] at hh
    simp_rw [mul_assoc, ← Finset.mul_sum] at hh
    nlinarith
  · intro a
    apply le_trans _ (p.energy a)
    apply integral_mono (energy_integrable hρ.2.1 hreg a) (energy_integrable hρ.2.1 p.reg a)
    intro x
    exact mul_le_mul_of_nonneg_left (henergy a x) (hρ.1 x)

end BackAux

theorem background (cut : Cuts) (grouping : Grouping) : Back := by
  obtain ⟨C, hC, hp⟩ := BackAux.packets cut
  refine ⟨C, hC, ?_⟩
  intro ρ hρ n hn hm
  obtain ⟨p⟩ := hp ρ hρ
  exact BackAux.packet_finish grouping hρ p n hn hm

end

/- 把背景和各块的实部分置于两个正交坐标子空间。 -/
section
namespace JoinAux

abbrev BC (f : E3 → ℝ) := Continuous f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

lemma bc_const (c : ℝ) : BC (fun _ : E3 => c) :=
  ⟨continuous_const, |c|, fun _ => le_rfl⟩

lemma bc_add {f g : E3 → ℝ} (hf : BC f) (hg : BC g) : BC (fun x => f x + g x) := by
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  exact ⟨hf.1.add hg.1, Cf + Cg, fun x => (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩

lemma bc_mul {f g : E3 → ℝ} (hf : BC f) (hg : BC g) : BC (fun x => f x * g x) := by
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  refine ⟨hf.1.mul hg.1, Cf * Cg, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) ((abs_nonneg _).trans (hCf x))

lemma bc_sq {f : E3 → ℝ} (hf : BC f) : BC (fun x => (f x)^2) := by
  simpa only [pow_two] using bc_mul hf hf

lemma bc_sum {ι : Type} [Fintype ι] (f : ι → E3 → ℝ) (hf : ∀ i, BC (f i)) :
    BC (fun x => ∑ i, f i x) := by
  classical
  choose C hC using fun i => (hf i).2
  refine ⟨continuous_finsetSum _ (fun i _ => (hf i).1), ∑ i, C i, fun x => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i x)

lemma weighted {ρ f : E3 → ℝ} (hρ : Integrable ρ) (hf : BC f) :
    Integrable (fun x => ρ x * f x) := by
  obtain ⟨C, hC⟩ := hf.2
  exact hρ.mul_bdd hf.1.aestronglyMeasurable (Filter.Eventually.of_forall (by simpa only [Real.norm_eq_abs] using hC))

lemma reg_diff {f : E3 → ℝ} (hf : Reg f) : Differentiable ℝ f :=
  hf.1.differentiable (by norm_num)

lemma d_sum {ι : Type} [Fintype ι] (f : ι → E3 → ℝ) (hf : ∀ i, Reg (f i)) (a : Fin 3) (x : E3) :
    D (fun y => ∑ i, f i y) a x = ∑ i, D (f i) a x := by
  classical
  simp only [D, fderiv_fun_sum (fun i _ => reg_diff (hf i) x), sum_apply]

lemma reg_sum {ι : Type} [Fintype ι] (f : ι → E3 → ℝ) (hf : ∀ i, Reg (f i)) :
    Reg (fun x => ∑ i, f i x) := by
  classical
  choose C hC using fun i => (hf i).2
  refine ⟨ContDiff.sum (fun i _ => (hf i).1), ∑ i, C i, fun a x => ?_⟩
  rw [d_sum f hf]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i a x)

lemma d_mul {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g) (a : Fin 3) (x : E3) :
    D (fun y => f y * g y) a x = f x * D g a x + g x * D f a x := by
  simp [D, fderiv_fun_mul (reg_diff hf x) (reg_diff hg x)]

lemma reg_mul {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g) (bf : BC f) (bg : BC g) :
    Reg (fun x => f x * g x) := by
  obtain ⟨Cf, hCf⟩ := hf.2
  obtain ⟨Cg, hCg⟩ := hg.2
  obtain ⟨Bf, hBf⟩ := bf.2
  obtain ⟨Bg, hBg⟩ := bg.2
  refine ⟨hf.1.mul hg.1, Bf * Cg + Bg * Cf, fun a x => ?_⟩
  rw [d_mul hf hg]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  exact add_le_add
    (mul_le_mul (hBf x) (hCg a x) (abs_nonneg _) ((abs_nonneg _).trans (hBf x)))
    (mul_le_mul (hBg x) (hCf a x) (abs_nonneg _) ((abs_nonneg _).trans (hBg x)))

lemma bc_d {f : E3 → ℝ} (hf : Reg f) (a : Fin 3) : BC (D f a) := by
  refine ⟨?_, ?_⟩
  · exact (hf.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  · obtain ⟨C,hC⟩ := hf.2
    exact ⟨C, hC a⟩

lemma sparse_sq {ι : Type} [Fintype ι] (v : ι → ℝ)
    (hv : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) : (∑ i, v i)^2 = ∑ i, (v i)^2 := by
  classical
  rw [pow_two, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    by_cases hi : v i = 0
    · simp [hi]
    · have hj : v j = 0 := by
        by_contra hj
        exact hji (hv j i hj hi)
      simp [hj]
  · simp

lemma sparse_weighted {ι : Type} [Fintype ι] (v u : ι → ℝ)
    (hv : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) :
    (∑ i, u i * v i)^2 = ∑ i, (u i)^2 * (v i)^2 := by
  rw [sparse_sq (fun i => u i * v i) (fun i j hi hj => hv i j (fun h => hi (by simp [h])) (fun h => hj (by simp [h])))]
  simp only [mul_pow]

lemma reg_sub_one {f : E3 → ℝ} (hf : Reg f) : Reg (fun x => f x - 1) := by
  refine ⟨hf.1.sub contDiff_const, ?_⟩
  simpa only [D, fderiv_sub_const] using hf.2

lemma reg_T {m : ℕ} {t : Fin m → E3 → ℝ} (ht : ∀ i, Reg (t i)) : Reg (Tpart t) := by
  have hs := reg_sum (fun i x => t i x - 1) (fun i => reg_sub_one (ht i))
  refine ⟨contDiff_const.add hs.1, ?_⟩
  change ∃ C : ℝ, ∀ a x, |D (fun y => 1 + ∑ i, (t i y - 1)) a x| ≤ C
  simpa only [D, fderiv_const_add] using hs.2

lemma d_T {m : ℕ} {t : Fin m → E3 → ℝ} (ht : ∀ i, Reg (t i)) (a : Fin 3) (x : E3) :
    D (Tpart t) a x = ∑ i, D (t i) a x := by
  change D (fun y => 1 + ∑ i, (t i y - 1)) a x = _
  simp only [D, fderiv_const_add]
  change D (fun y => ∑ i, (t i y - 1)) a x = _
  rw [d_sum _ (fun i => reg_sub_one (ht i))]
  simp only [D, fderiv_sub_const]

variable {m n l : ℕ} {ρ : E3 → ℝ} {t p s : Fin m → E3 → ℝ}

lemma inactive (ha : Assembled ρ t p s) (x : E3) (k : Fin m)
    (hk : t k x ≠ 1 ∨ p k x ≠ 0 ∨ s k x ≠ 0) :
    ∀ i, i ≠ k → t i x = 1 ∧ p i x = 0 ∧ s i x = 0 := by
  intro i hi
  have h : ¬ (t i x ≠ 1 ∨ p i x ≠ 0 ∨ s i x ≠ 0) := fun h => hi (ha.2.2.2.1 x i k h hk)
  simpa only [not_or, not_not] using h

lemma T_at (ha : Assembled ρ t p s) (x : E3) (k : Fin m)
    (hk : t k x ≠ 1 ∨ p k x ≠ 0 ∨ s k x ≠ 0) : Tpart t x = t k x := by
  classical
  unfold Tpart
  rw [Finset.sum_eq_single k]
  · ring
  · intro i _ hi
    simp [(inactive ha x k hk i hi).1]
  · simp

lemma norm_identity (ha : Assembled ρ t p s) (x : E3) :
    (Tpart t x)^2 + (∑ i, (p i x)^2) + (∑ i, (s i x)^2) = 1 := by
  classical
  by_cases h : ∃ k, t k x ≠ 1 ∨ p k x ≠ 0 ∨ s k x ≠ 0
  · obtain ⟨k,hk⟩ := h
    rw [T_at ha x k hk, Finset.sum_eq_single k, Finset.sum_eq_single k]
    · exact ha.2.2.2.2.1 k x
    · intro i _ hi
      simp [(inactive ha x k hk i hi).2.2]
    · simp
    · intro i _ hi
      simp [(inactive ha x k hk i hi).2.1]
    · simp
  · have hz : ∀ i, t i x = 1 ∧ p i x = 0 ∧ s i x = 0 := by
      intro i
      have := not_exists.mp h i
      simpa only [not_or, not_not] using this
    simp [Tpart, fun i => (hz i).1, fun i => (hz i).2.1, fun i => (hz i).2.2]

lemma T_s (ha : Assembled ρ t p s) (k : Fin m) (x : E3) : Tpart t x * s k x = 0 := by
  by_cases hk : s k x = 0
  · simp [hk]
  · rw [T_at ha x k (Or.inr (Or.inr hk))]
    exact ha.2.2.2.2.2.1 k x

lemma sparse_p (ha : Assembled ρ t p s) : Sparse p :=
  fun x i j hi hj => ha.2.2.2.1 x i j (Or.inr (Or.inl hi)) (Or.inr (Or.inl hj))

lemma sparse_s (ha : Assembled ρ t p s) : Sparse s :=
  fun x i j hi hj => ha.2.2.2.1 x i j (Or.inr (Or.inr hi)) (Or.inr (Or.inr hj))

lemma bc_p (ha : Assembled ρ t p s) (i : Fin m) : BC (p i) := by
  refine ⟨(ha.2.1 i).1.continuous, 1, fun x => ?_⟩
  have he := ha.2.2.2.2.1 i x
  exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (t i x), sq_nonneg (s i x)])

lemma bc_T (ha : Assembled ρ t p s) : BC (Tpart t) := by
  refine ⟨(reg_T ha.1).1.continuous, 1, fun x => ?_⟩
  have he := norm_identity ha x
  exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i x)), Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (s i x))])

lemma bc_h {h : Fin n → E3 → ℝ} (hr : ∀ j, Reg (h j))
    (hh : ∀ x, ∑ j, (h j x)^2 = 1) (i : Fin n) : BC (h i) := by
  refine ⟨(hr i).1.continuous, 1, fun x => ?_⟩
  apply (sq_le_one_iff_abs_le_one _).mp
  rw [← hh x]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (h j x)) (Finset.mem_univ i)

noncomputable def group (g : Fin m → Fin l) (p : Fin m → E3 → ℝ) (j : Fin l) (x : E3) : ℝ :=
  ∑ i, if g i = j then p i x else 0

lemma reg_group (g : Fin m → Fin l) (hp : ∀ i, Reg (p i)) (j : Fin l) : Reg (group g p j) := by
  apply reg_sum
  intro i
  by_cases hi : g i = j
  · simpa only [hi, ite_true] using hp i
  · simp only [hi, ite_false]
    exact ⟨contDiff_const, 0, by simp [D]⟩

lemma bc_group (g : Fin m → Fin l) (hp : ∀ i, BC (p i)) (j : Fin l) : BC (group g p j) := by
  apply bc_sum
  intro i
  by_cases hi : g i = j
  · simpa only [hi, ite_true] using hp i
  · simpa only [hi, ite_false] using bc_const 0

lemma d_group (g : Fin m → Fin l) (hp : ∀ i, Reg (p i)) (a : Fin 3) (x : E3) (j : Fin l) :
    D (group g p j) a x = ∑ i, if g i = j then D (p i) a x else 0 := by
  unfold group
  rw [d_sum]
  · apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [D]
  · intro i
    split_ifs
    · exact hp i
    · exact ⟨contDiff_const, 0, by simp [D]⟩

lemma grouped_sq (g : Fin m → Fin l) (v : Fin m → ℝ)
    (hv : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) :
    (∑ j, (∑ i, if g i = j then v i else 0)^2) = ∑ i, (v i)^2 := by
  classical
  have hsq (j : Fin l) : (∑ i, if g i = j then v i else 0)^2 = ∑ i, if g i = j then (v i)^2 else 0 := by
    rw [sparse_sq]
    · apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    · intro i k hi hk
      apply hv i k
      · by_contra hz
        simp [hz] at hi
      · by_contra hz
        simp [hz] at hk
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp

lemma group_linear (g : Fin m → Fin l) (u : Fin l → ℝ) (x : E3) :
    (∑ j, u j * group g p j x) = ∑ i, u (g i) * p i x := by
  classical
  simp only [group, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_ite]

lemma group_s (ha : Assembled ρ t p s) (g : Fin m → Fin l) (j : Fin l) (k : Fin m) (x : E3) :
    group g p j x * s k x = if g k = j then p k x * s k x else 0 := by
  classical
  by_cases hk : s k x = 0
  · simp [hk]
  unfold group
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · split_ifs <;> simp
  · intro i _ hi
    simp [(inactive ha x k (Or.inr (Or.inr hk)) i hi).2.1]
  · simp

lemma dT_sq (sd : SparseD) (ha : Assembled ρ t p s) (a : Fin 3) (x : E3) :
    (D (Tpart t) a x)^2 = ∑ i, (D (t i) a x)^2 := by
  have hs : Sparse (fun i x => t i x - 1) := by
    intro y i j hi hj
    exact ha.2.2.2.1 y i j (Or.inl (sub_ne_zero.mp hi)) (Or.inl (sub_ne_zero.mp hj))
  have hd := sd _ (fun i => reg_sub_one (ha.1 i)) hs a x
  simp only [D, fderiv_sub_const] at hd
  rw [d_T ha.1]
  exact sparse_sq _ hd

lemma dgroup_sq (sd : SparseD) (ha : Assembled ρ t p s) (g : Fin m → Fin l) (a : Fin 3) (x : E3) :
    (∑ j, (D (group g p j) a x)^2) = ∑ i, (D (p i) a x)^2 := by
  simp_rw [d_group g ha.2.1]
  exact grouped_sq g _ (sd p ha.2.1 (sparse_p ha) a x)

noncomputable def appendFamily {α : Type} (f : Fin n → α) (g : Fin l → α) (i : Fin (n+l)) : α :=
  Sum.elim f g (finSumFinEquiv.symm i)

lemma sum_split (v : Fin (n+l) → ℝ) :
    (∑ i, v i) = (∑ j, v (finSumFinEquiv (Sum.inl j))) + ∑ k, v (finSumFinEquiv (Sum.inr k)) := by
  rw [← Equiv.sum_comp finSumFinEquiv v, Fintype.sum_sum_type]

lemma sum_join {α : Type} (f : Fin n → α) (g : Fin l → α) (F : α → ℝ) :
    (∑ i, F (appendFamily f g i)) = (∑ j, F (f j)) + ∑ k, F (g k) := by
  rw [sum_split]
  simp [appendFamily]

lemma reg_join (f : Fin n → E3 → ℝ) (g : Fin l → E3 → ℝ)
    (hf : ∀ i, Reg (f i)) (hg : ∀ j, Reg (g j)) : ∀ i, Reg (appendFamily f g i) := by
  intro i
  cases he : finSumFinEquiv.symm i with
  | inl j => simpa [appendFamily, he] using hf j
  | inr k => simpa [appendFamily, he] using hg k

lemma bc_join (f : Fin n → E3 → ℝ) (g : Fin l → E3 → ℝ)
    (hf : ∀ i, BC (f i)) (hg : ∀ j, BC (g j)) : ∀ i, BC (appendFamily f g i) := by
  intro i
  cases he : finSumFinEquiv.symm i with
  | inl j => simpa [appendFamily, he] using hf j
  | inr k => simpa [appendFamily, he] using hg k

lemma bc_linear {ι : Type} [Fintype ι] {f : ι → E3 → ℝ} (hf : ∀ i, BC (f i)) (u : ι → ℝ) :
    BC (fun x => ∑ i, u i * f i x) :=
  bc_sum _ (fun i => bc_mul (bc_const _) (hf i))

lemma wt_add {f q : E3 → ℝ} (hρ : Integrable ρ) (hf : BC f) (hq : BC q) :
    wt ρ (fun x => f x + q x) = wt ρ f + wt ρ q := by
  simp only [wt, mul_add]
  exact integral_add (weighted hρ hf) (weighted hρ hq)

lemma wt_scale (c : ℝ) (f : E3 → ℝ) : wt ρ (fun x => c * f x) = c * wt ρ f := by
  unfold wt
  simp_rw [← mul_assoc, mul_comm (ρ _) c, mul_assoc]
  exact integral_const_mul c _

lemma wt_le {f q : E3 → ℝ} (hρ : Good ρ) (hf : BC f) (hq : BC q) (hle : ∀ x, f x ≤ q x) :
    wt ρ f ≤ wt ρ q :=
  integral_mono (weighted hρ.2.1 hf) (weighted hρ.2.1 hq) (fun x => mul_le_mul_of_nonneg_left (hle x) (hρ.1 x))

lemma quad_add_bound {f q : E3 → ℝ} (hρ : Good ρ) (hf : BC f) (hq : BC q) :
    wt ρ (fun x => (f x + q x)^2) ≤ 2 * wt ρ (fun x => (f x)^2) + 2 * wt ρ (fun x => (q x)^2) := by
  have hm := wt_le hρ (bc_sq (bc_add hf hq))
    (bc_add (bc_mul (bc_const 2) (bc_sq hf)) (bc_mul (bc_const 2) (bc_sq hq)))
    (fun x => show (f x + q x)^2 ≤ 2 * (f x)^2 + 2 * (q x)^2 by nlinarith [sq_nonneg (f x - q x)])
  rwa [wt_add hρ.2.1 (bc_mul (bc_const 2) (bc_sq hf)) (bc_mul (bc_const 2) (bc_sq hq)), wt_scale, wt_scale] at hm

lemma quad_sparse (hρ : Good ρ) (hp : ∀ i, BC (p i)) (hs : Sparse p) (u : Fin m → ℝ) :
    quad ρ p u = ∑ i, wt ρ (fun x => (p i x)^2) * (u i)^2 := by
  classical
  unfold quad wt
  simp_rw [sparse_weighted _ u (hs _)]
  calc
    (∫ x, ρ x * ∑ i, (u i)^2 * (p i x)^2) =
        ∫ x, ∑ i, (ρ x * (p i x)^2) * (u i)^2 := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∫ x, (ρ x * (p i x)^2) * (u i)^2 :=
      integral_finsetSum _ (fun i _ => (weighted hρ.2.1 (bc_sq (hp i))).mul_const _)
    _ = ∑ i, (∫ x, ρ x * (p i x)^2) * (u i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_mul_const _ _

lemma energy_point (sd : SparseD) (ha : Assembled ρ t p s)
    {h : Fin n → E3 → ℝ} (hr : ∀ j, Reg (h j)) (hh : ∀ x, ∑ j, (h j x)^2 = 1)
    (g : Fin m → Fin l) (a : Fin 3) (x : E3) :
    (∑ i, (D (appendFamily (fun j y => Tpart t y * h j y) (group g p) i) a x)^2) ≤
      2 * ((∑ i, (D (t i) a x)^2) + (∑ i, (D (p i) a x)^2) +
        (Tpart t x)^2 * ∑ j, (D (h j) a x)^2) := by
  classical
  rw [sum_join (fun j y => Tpart t y * h j y) (group g p) (fun f => (D f a x)^2), dgroup_sq sd ha g]
  have hle : (∑ j, (D (fun y => Tpart t y * h j y) a x)^2) ≤
      2 * ((Tpart t x)^2 * ∑ j, (D (h j) a x)^2) + 2 * (D (Tpart t) a x)^2 := by
    calc
      _ ≤ ∑ j, (2 * ((Tpart t x)^2 * (D (h j) a x)^2) + 2 * ((h j x)^2 * (D (Tpart t) a x)^2)) := by
        apply Finset.sum_le_sum
        intro j _
        rw [d_mul (reg_T ha.1) (hr j)]
        nlinarith [sq_nonneg (Tpart t x * D (h j) a x - h j x * D (Tpart t) a x)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hh, one_mul]
  rw [dT_sq sd ha] at hle
  have hn : 0 ≤ ∑ i, (D (p i) a x)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

end JoinAux

open JoinAux in
set_option maxHeartbeats 800000 in
theorem combine (sd : SparseD) : Combine := by
  classical
  intro m n l ρ t p s h g hρ ha hr hh hquad hgroup
  let r : Fin (n+l) → E3 → ℝ := appendFamily (fun j x => Tpart t x * h j x) (group g p)
  have hT := reg_T ha.1
  have bT := bc_T ha
  have bh : ∀ j, BC (h j) := bc_h hr hh
  have bp : ∀ i, BC (p i) := bc_p ha
  have rr : ∀ i, Reg (r i) := reg_join _ _
    (fun j => reg_mul hT (hr j) bT (bh j)) (reg_group g ha.2.1)
  have br : ∀ i, BC (r i) := bc_join _ _
    (fun j => bc_mul bT (bh j)) (bc_group g bp)
  refine ⟨r, ⟨rr, ha.2.2.1, sparse_s ha, ?_, ?_, ha.2.2.2.2.2.2.2, ?_⟩, ?_⟩
  · intro x
    change (∑ i, (appendFamily (fun j y => Tpart t y * h j y) (group g p) i x)^2) + (∑ k, (s k x)^2) = 1
    rw [sum_join (fun j y => Tpart t y * h j y) (group g p) (fun f => (f x)^2)]
    simp only [mul_pow, ← Finset.mul_sum, hh, mul_one]
    simp only [group]
    rw [grouped_sq g _ (sparse_p ha x)]
    exact norm_identity ha x
  · intro i k
    cases he : finSumFinEquiv.symm i with
    | inl j =>
      change wt ρ (fun x => appendFamily (fun j y => Tpart t y * h j y) (group g p) i x * s k x) = 0
      simp only [appendFamily, he, Sum.elim_inl]
      have hz : (fun x => Tpart t x * h j x * s k x) = fun _ => 0 := by
        funext x
        calc
          _ = (Tpart t x * s k x) * h j x := by ring
          _ = 0 := by rw [T_s ha]; ring
      rw [hz]
      simp [wt]
    | inr j =>
      change wt ρ (fun x => appendFamily (fun j y => Tpart t y * h j y) (group g p) i x * s k x) = 0
      simp only [appendFamily, he, Sum.elim_inr]
      have heq : (fun x => group g p j x * s k x) =
          (fun x => if g k = j then p k x * s k x else 0) := funext (group_s ha g j k)
      rw [heq]
      by_cases hg : g k = j
      · simp only [hg, ite_true]
        exact ha.2.2.2.2.2.2.1 k
      · simp [hg, wt]
  · intro u
    let ua : Fin n → ℝ := fun j => u (finSumFinEquiv (Sum.inl j))
    let ub : Fin l → ℝ := fun j => u (finSumFinEquiv (Sum.inr j))
    have hu : (∑ i, (u i)^2) = (∑ j, (ua j)^2) + ∑ j, (ub j)^2 := sum_split _
    have hlin (x : E3) : (∑ i, u i * r i x) =
        Tpart t x * (∑ j, ua j * h j x) + ∑ i, ub (g i) * p i x := by
      rw [sum_split]
      simp only [r, appendFamily, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
      change (∑ j, ua j * (Tpart t x * h j x)) + (∑ j, ub j * group g p j x) = _
      rw [group_linear]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hleft : wt ρ (fun x => (Tpart t x * ∑ j, ua j * h j x)^2) =
        quad (fun x => ρ x * (Tpart t x)^2) h ua := by
      unfold wt quad
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    calc
      quad ρ r u = wt ρ (fun x => (Tpart t x * (∑ j, ua j * h j x) + ∑ i, ub (g i) * p i x)^2) := by
        unfold quad
        congr 1
        funext x
        rw [hlin]
      _ ≤ 2 * wt ρ (fun x => (Tpart t x * ∑ j, ua j * h j x)^2) +
          2 * wt ρ (fun x => (∑ i, ub (g i) * p i x)^2) :=
        quad_add_bound hρ (bc_mul bT (bc_linear bh ua)) (bc_linear bp (fun i => ub (g i)))
      _ = 2 * quad (fun x => ρ x * (Tpart t x)^2) h ua +
          2 * (∑ i, wt ρ (fun x => (p i x)^2) * (ub (g i))^2) := by
        rw [hleft]
        congr 1
        exact congrArg (fun z : ℝ => 2 * z) (quad_sparse hρ bp (sparse_p ha) (fun i => ub (g i)))
      _ ≤ 2 * ((1/4:ℝ) * ∑ j, (ua j)^2) + 2 * ((1/32:ℝ) * ∑ j, (ub j)^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hquad ua) (by norm_num))
          (mul_le_mul_of_nonneg_left (hgroup ub) (by norm_num))
      _ ≤ (1/2:ℝ) * ∑ i, (u i)^2 := by
        rw [hu]
        have hb : 0 ≤ ∑ j, (ub j)^2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
        nlinarith
  · intro a
    have bt := bc_sum (fun i x => (D (t i) a x)^2) (fun i => bc_sq (bc_d (ha.1 i) a))
    have bpp := bc_sum (fun i x => (D (p i) a x)^2) (fun i => bc_sq (bc_d (ha.2.1 i) a))
    have bhh := bc_mul (bc_sq bT)
      (bc_sum (fun j x => (D (h j) a x)^2) (fun j => bc_sq (bc_d (hr j) a)))
    have hm := wt_le hρ
      (bc_sum (fun i x => (D (r i) a x)^2) (fun i => bc_sq (bc_d (rr i) a)))
      (bc_mul (bc_const 2) (bc_add (bc_add bt bpp) bhh))
      (energy_point sd ha hr hh g a)
    rw [wt_scale, wt_add hρ.2.1 (bc_add bt bpp) bhh, wt_add hρ.2.1 bt bpp] at hm
    simpa only [en, wt, mul_assoc] using hm

end

/- 通过二维旋转进行带给定权重的秩一矩阵分解，然后用实谱定理换回原来的坐标。 -/
section
namespace Frame

lemma split_pair (a b w : ℝ) (ha : 0 ≤ a) (haw : a < w) (hwb : w ≤ b) :
    ∃ y₁ y₂ u₁ u₂ : ℝ,
      y₁^2 + y₂^2 = w ∧ u₁^2 + u₂^2 = 1 ∧
      y₁*y₁ + (a+b-w)*u₁*u₁ = a ∧
      y₂*y₂ + (a+b-w)*u₂*u₂ = b ∧
      y₁*y₂ + (a+b-w)*u₁*u₂ = 0 := by
  have hab : 0 < b-a := by linarith
  have hb : 0 ≤ b := by linarith
  let t := Real.sqrt ((b-w)/(b-a))
  let s := Real.sqrt ((w-a)/(b-a))
  have ht : t^2 = (b-w)/(b-a) := Real.sq_sqrt (div_nonneg (by linarith) hab.le)
  have hs : s^2 = (w-a)/(b-a) := Real.sq_sqrt (div_nonneg (by linarith) hab.le)
  have hts : t^2+s^2=1 := by rw [ht, hs]; field_simp; ring
  have hwt : a*t^2+b*s^2=w := by rw [ht, hs]; field_simp; ring
  let y₁ := Real.sqrt a*t
  let y₂ := Real.sqrt b*s
  let z₁ := Real.sqrt a*s
  let z₂ := -(Real.sqrt b*t)
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hy : y₁^2+y₂^2=w := by dsimp [y₁,y₂]; nlinarith [hwt]
  have hz : z₁^2+z₂^2=a+b-w := by dsimp [z₁,z₂]; nlinarith [hts, hwt]
  have h₁ : y₁*y₁+z₁*z₁=a := by dsimp [y₁,z₁]; nlinarith [hts]
  have h₂ : y₂*y₂+z₂*z₂=b := by dsimp [y₂,z₂]; nlinarith [hts]
  have h₃ : y₁*y₂+z₁*z₂=0 := by dsimp [y₁,y₂,z₁,z₂]; ring
  have hd : 0 ≤ a+b-w := by nlinarith [sq_nonneg z₁, sq_nonneg z₂]
  by_cases he : a+b-w=0
  · have hz₁ : z₁=0 := by nlinarith [sq_nonneg z₂]
    have hz₂ : z₂=0 := by nlinarith [sq_nonneg z₁]
    refine ⟨y₁,y₂,1,0,hy,by norm_num,?_,?_,?_⟩ <;> simp_all
  · have hsd := Real.sq_sqrt hd
    have hne : Real.sqrt (a+b-w) ≠ 0 := by intro h; rw [h] at hsd; simp_all
    have hc (v t : ℝ) : (a+b-w)*(v/Real.sqrt (a+b-w))*(t/Real.sqrt (a+b-w)) = v*t := by
      calc
        _ = ((a+b-w)/(Real.sqrt (a+b-w))^2)*(v*t) := by ring
        _ = v*t := by rw [hsd, div_self he, one_mul]
    refine ⟨y₁,y₂,z₁/Real.sqrt (a+b-w),z₂/Real.sqrt (a+b-w),hy,?_,?_,?_,?_⟩
    · rw [div_pow, div_pow, ← add_div, hz, hsd, div_self he]
    · rw [hc]; exact h₁
    · rw [hc]; exact h₂
    · rw [hc]; exact h₃

lemma sum_replace_two {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (p q : α) (hpq : p ≠ q) (a b : ℝ) :
    (∑ i, if i=p then a else if i=q then b else f i) =
      (∑ i, f i) - f p - f q + a + b := by
  have hh (i : α) : (if i=p then a else if i=q then b else f i) =
      f i + (if i=p then a-f p else 0) + (if i=q then b-f q else 0) := by
    by_cases hip : i=p <;> by_cases hiq : i=q <;> simp_all <;> ring
  simp_rw [hh, Finset.sum_add_distrib]
  simp
  ring

lemma diagonal_frame {α β : Type} [Fintype α] [DecidableEq α]
    (s : Finset β) (w : β → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ k ∈ s, 0 ≤ w k ∧ w k ≤ c)
    (l : α → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hg : ∃ p, ∀ i, i ≠ p → l i = 0 ∨ c ≤ l i)
    (ht : (∑ i, l i) = ∑ k ∈ s, w k) :
    ∃ x : β → α → ℝ,
      (∀ k ∈ s, (∑ i, (x k i)^2) = w k) ∧
      ∀ i j, (∑ k ∈ s, x k i * x k j) = if i=j then l i else 0 := by
  classical
  induction s using Finset.induction_on generalizing l with
  | empty =>
    have hz : ∀ i, l i = 0 := by
      have hsum : (∑ i, l i) = 0 := by simpa using ht
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hl i)).mp hsum i (Finset.mem_univ i)
    exact ⟨fun _ _ => 0, by simp, by simp [hz]⟩
  | @insert k s hks ih =>
    obtain ⟨p, hp⟩ := hg
    have hwk := hw k (Finset.mem_insert_self k s)
    have hws : ∀ j ∈ s, 0 ≤ w j ∧ w j ≤ c := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have htrace : (∑ i, l i) = w k + ∑ j ∈ s, w j := by simpa [hks] using ht
    have hsw : 0 ≤ ∑ j ∈ s, w j := Finset.sum_nonneg fun j hj => (hws j hj).1
    by_cases hwp : w k ≤ l p
    · let l' : α → ℝ := fun i => if i=p then l p-w k else l i
      have hl' : ∀ i, 0 ≤ l' i := by intro i; dsimp [l']; split_ifs <;> first | linarith | exact hl i
      have hg' : ∃ p, ∀ i, i ≠ p → l' i = 0 ∨ c ≤ l' i := by
        refine ⟨p, fun i hi => ?_⟩
        simpa [l', hi] using hp i hi
      have ht' : (∑ i, l' i) = ∑ j ∈ s, w j := by
        have he : l' = fun i => l i - if i=p then w k else 0 := by
          funext i; by_cases hi : i=p <;> simp [l', hi]
        rw [he, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        linarith
      obtain ⟨x, hx, hxx⟩ := ih hws l' hl' hg' ht'
      let y : α → ℝ := fun i => if i=p then Real.sqrt (w k) else 0
      let z : β → α → ℝ := fun j => if j=k then y else x j
      have hz (j : β) (hj : j ∈ s) : z j = x j := by
        have hjk : j ≠ k := fun h => hks (h ▸ hj)
        simp [z, hjk]
      refine ⟨z, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [z, y, Real.sq_sqrt hwk.1]
        · rw [hz j hj]; exact hx j hj
      · intro i j
        rw [Finset.sum_insert hks]
        have he : (∑ a ∈ s, z a i*z a j) = ∑ a ∈ s, x a i*x a j :=
          Finset.sum_congr rfl fun a ha => by rw [hz a ha]
        rw [he, hxx]
        by_cases hip : i=p
        · subst i
          by_cases hjp : j=p
          · subst j; simp [z, y, l', ← sq, Real.sq_sqrt hwk.1]
          · simp [z, y, l', hjp, Ne.symm hjp]
        · by_cases hjp : j=p
          · subst j; simp [z, y, l', hip, Ne.symm hip]
          · simp [z, y, l', hip, hjp]

    · have hpw : l p < w k := lt_of_not_ge hwp
      have heq : ∃ q, q ≠ p ∧ 0 < l q := by
        by_contra! hn
        have hh : ∀ i, i ≠ p → l i = 0 := by
          intro i hi; exact le_antisymm (hn i hi) (hl i)
        have hs : (∑ i, l i) = l p := Finset.sum_eq_single p (fun i _ hi => hh i hi) (by simp)
        linarith
      obtain ⟨q, hqp, hqpos⟩ := heq
      have hpq := Ne.symm hqp
      have hql : c ≤ l q := (hp q hqp).resolve_left (ne_of_gt hqpos)
      obtain ⟨a,b,u,v,hab,huv,ha,hb,hab0⟩ := split_pair (l p) (l q) (w k) (hl p) hpw (hwk.2.trans hql)
      let d := l p+l q-w k
      have hd : 0 ≤ d := by dsimp [d]; linarith [hl p]
      let l' : α → ℝ := fun i => if i=p then 0 else if i=q then d else l i
      have hl' : ∀ i, 0 ≤ l' i := by intro i; dsimp [l']; split_ifs <;> first | exact le_rfl | exact hd | exact hl i
      have hg' : ∃ r, ∀ i, i ≠ r → l' i = 0 ∨ c ≤ l' i := by
        refine ⟨q, fun i hi => ?_⟩
        by_cases hip : i=p
        · simp [l', hip]
        · simpa [l', hip, hi] using hp i hip
      have ht' : (∑ i, l' i) = ∑ j ∈ s, w j := by
        rw [show (∑ i, l' i) = (∑ i, l i)-l p-l q+0+d from sum_replace_two l p q hpq 0 d]
        dsimp [d]; linarith
      obtain ⟨x, hx, hxx⟩ := ih hws l' hl' hg' ht'
      have hxp : ∀ j ∈ s, x j p = 0 := by
        have hh : (∑ j ∈ s, (x j p)^2) = 0 := by simpa [l', sq] using hxx p p
        intro j hj
        have hjz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j p))).mp hh j hj
        exact sq_eq_zero_iff.mp hjz
      let t : β → α → ℝ := fun j i => if i=p then u*x j q else if i=q then v*x j q else x j i
      let y : α → ℝ := fun i => if i=p then a else if i=q then b else 0
      let z : β → α → ℝ := fun j => if j=k then y else t j
      have hz (j : β) (hj : j ∈ s) : z j = t j := by
        have hjk : j ≠ k := fun h => hks (h ▸ hj)
        simp [z, hjk]
      refine ⟨z, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp only [z, if_pos rfl, y, ite_pow]
          rw [sum_replace_two (fun _ : α => (0:ℝ)^2) p q hpq (a^2) (b^2)]
          simpa using hab
        · rw [hz j hj]
          simp only [t, ite_pow]
          rw [sum_replace_two (fun i => (x j i)^2) p q hpq ((u*x j q)^2) ((v*x j q)^2), hx j hj, hxp j hj]
          nlinarith only [congrArg (fun r : ℝ => r*(x j q)^2) huv]
      · intro i j
        rw [Finset.sum_insert hks]
        have he : (∑ a ∈ s, z a i*z a j) = ∑ a ∈ s, t a i*t a j :=
          Finset.sum_congr rfl fun a ha => by rw [hz a ha]
        rw [he]
        let r : α → α := fun i => if i=p then q else i
        let f : α → ℝ := fun i => if i=p then u else if i=q then v else 1
        have htf (a : β) (i : α) : t a i = f i*x a (r i) := by
          dsimp [t, f, r]; split_ifs <;> simp_all only [mul_one, one_mul]
        have htt : (∑ a ∈ s, t a i*t a j) = f i*f j*(if r i=r j then l' (r i) else 0) := by
          calc
            _ = f i*f j*(∑ a ∈ s, x a (r i)*x a (r j)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _; rw [htf, htf]; ring
            _ = _ := by rw [hxx]
        rw [htt]
        by_cases hip : i=p
        · subst i
          by_cases hjp : j=p
          · subst j
            simp [z, y, r, f, l', hpq, hqp, d]
            nlinarith only [ha, hb, hab0]
          · by_cases hjq : j=q
            · subst j
              simp [z, y, r, f, l', hpq, hqp, d, hjp, Ne.symm hjp]
              nlinarith only [ha, hb, hab0]
            ·
              simp [z, y, r, f, l', hpq, hqp, d, hjp, Ne.symm hjp, hjq, Ne.symm hjq]
        · by_cases hiq : i=q
          · subst i
            by_cases hjp : j=p
            · subst j
              simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip]
              nlinarith only [ha, hb, hab0]
            · by_cases hjq : j=q
              · subst j
                simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip, hjp, Ne.symm hjp]
                nlinarith only [ha, hb, hab0]
              ·
                simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip, hjp, Ne.symm hjp, hjq, Ne.symm hjq]
          ·
            by_cases hjp : j=p
            · subst j
              simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip, hiq, Ne.symm hiq]
            · by_cases hjq : j=q
              · subst j
                simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip, hiq, Ne.symm hiq, hjp, Ne.symm hjp]
              ·
                simp [z, y, r, f, l', hpq, hqp, d, hip, Ne.symm hip, hiq, Ne.symm hiq, hjp, Ne.symm hjp, hjq, Ne.symm hjq]

lemma unitary_norm {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℝ) (hU : U.transpose * U = 1) (x : α → ℝ) :
    (∑ i, (U.mulVec x i)^2) = ∑ i, (x i)^2 := by
  have hh := Matrix.dotProduct_transpose_mulVec U x (U.mulVec x)
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] at hh
  simpa [dotProduct, sq] using hh.symm

lemma matrix_frame {n : ℕ} {ι : Type} [Fintype ι]
    (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ) (w : ι → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hA : ∀ u : Fin n → ℝ, (∑ i, ∑ j, u i*u j*A i j) ≤ (1/2:ℝ)*∑ i, (u i)^2)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1/2)
    (ht : (∑ i, A i i)+(∑ k, w k)=n) :
    ∃ z : ι → Fin n → ℝ, (∀ k, (∑ i, (z k i)^2)=w k) ∧
      ∀ i j, (∑ k, z k i*z k j) = (if i=j then 1 else 0)-A i j := by
  classical
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => (if i=j then 1 else 0)-A i j
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [B, Matrix.one_apply, hs j i, eq_comm]
  let l := hB.eigenvalues
  have hl : ∀ a, (1/2:ℝ) ≤ l a := by
    intro a
    let u := hB.eigenvectorBasis a
    have hu : (∑ i, (u i)^2)=1 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      simp [u, hB.eigenvectorBasis.orthonormal.1 a]
    have he : (∑ i, ∑ j, u i*u j*B i j) = l a := by
      rw [show l a = RCLike.re (dotProduct (star ⇑u) (B.mulVec ⇑u)) from hB.eigenvalues_eq a]
      simp only [dotProduct, Matrix.mulVec, star_trivial, RCLike.re_to_real, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _; ring
    have hab : (∑ i, ∑ j, u i*u j*A i j)+(∑ i, ∑ j, u i*u j*B i j) = ∑ i, (u i)^2 := by
      simp_rw [← Finset.sum_add_distrib, ← mul_add]
      simp [B, Matrix.one_apply, sq]
    have hh := hA ⇑u
    rw [hu] at hh hab
    linarith
  have htr : (∑ a, l a) = ∑ k, w k := by
    have hh := hB.trace_eq_sum_eigenvalues
    have hbtr : B.trace = (n:ℝ)-(∑ i, A i i) := by
      simp [Matrix.trace, Matrix.diag, B, Finset.sum_sub_distrib]
    change B.trace = ∑ a, l a at hh
    linarith
  obtain ⟨x, hx, hxx⟩ := diagonal_frame (Finset.univ : Finset ι) w (1/2) (by norm_num)
    (fun k _ => hw k) l (fun i => (by norm_num : (0:ℝ) ≤ 1/2).trans (hl i))
    ⟨⟨0, by omega⟩, fun i _ => Or.inr (hl i)⟩ htr
  let U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  have hU : U.transpose * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hspec : B = U * Matrix.diagonal l * U.transpose := by
    simpa [U, l, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hB.spectral_theorem
  let X : Matrix ι (Fin n) ℝ := Matrix.of x
  let Z : Matrix ι (Fin n) ℝ := X*U.transpose
  have hZrow (k : ι) : Z k = U.mulVec (x k) := by
    funext i
    change (X * U.transpose) k i = ∑ a, U i a * x k a
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    change x k a * U i a = U i a * x k a
    ring
  have hX : X.transpose * X = Matrix.diagonal l := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    exact hxx i j
  have hZ : Z.transpose * Z = B := by
    calc
      _ = U*(X.transpose*X)*U.transpose := by
        simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = B := by rw [hX, ← hspec]
  refine ⟨Z, ?_, ?_⟩
  · intro k
    rw [hZrow, unitary_norm U hU]
    exact hx k (Finset.mem_univ k)
  · intro i j
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hZ
    simpa [Matrix.mul_apply, B, Matrix.one_apply] using hh

end Frame

theorem fillFrame {n : ℕ} {ι : Type} [Fintype ι]
    (hn : 1 ≤ n) (A : Fin n → Fin n → ℝ) (w : ι → ℝ)
    (hs : ∀ i j, A i j = A j i)
    (hA : ∀ u : Fin n → ℝ, (∑ i, ∑ j, u i * u j * A i j) ≤ (1/2:ℝ) * ∑ i, (u i)^2)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1/2)
    (ht : (∑ i, A i i) + (∑ k, w k) = n) :
    ∃ v : ι → Fin n → ℝ, (∀ k, (∑ i, (v k i)^2) = 1) ∧
      ∀ i j, A i j + (∑ k, w k * v k i * v k j) = if i=j then 1 else 0 := by
  classical
  obtain ⟨z, hz, hzz⟩ := Frame.matrix_frame hn A w hs hA hw ht
  let p : Fin n := ⟨0, by omega⟩
  let v : ι → Fin n → ℝ := fun k i =>
    if w k=0 then (if i=p then 1 else 0) else z k i / Real.sqrt (w k)
  have hv (k : ι) : (∑ i, (v k i)^2)=1 := by
    by_cases hk : w k=0
    · simp [v, hk]
    · simp only [v, hk, if_false, div_pow, ← Finset.sum_div, hz k,
        Real.sq_sqrt (hw k).1, div_self hk]
  have he (k : ι) (i j : Fin n) : w k*v k i*v k j=z k i*z k j := by
    by_cases hk : w k=0
    · have hh : ∀ i, z k i=0 := by
        intro i
        have h0 : (∑ i, (z k i)^2)=0 := by rw [hz, hk]
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z k i))).mp h0 i (Finset.mem_univ i))
      simp [hk, hh]
    · simp only [v, hk, if_false]
      calc
        _ = (w k/(Real.sqrt (w k))^2)*(z k i*z k j) := by ring
        _ = z k i*z k j := by rw [Real.sq_sqrt (hw k).1, div_self hk, one_mul]
  refine ⟨v, hv, fun i j => ?_⟩
  simp_rw [he]
  rw [hzz]
  ring

end

/- 将光滑有界乘子的导数代入弱梯度定义，对任意弱梯度估计轨道动能，再取下确界。 -/
section
namespace Finish

lemma contD {r : E3 → ℝ} (hr : ContDiff ℝ 1 r) (a : Fin 3) : Continuous (D r a) :=
  (hr.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma lp_cast {r : E3 → ℝ} (hr : Continuous r) (hc : HasCompactSupport r) :
    MemLp (fun x => (r x : ℂ)) 2 := by
  apply (Complex.continuous_ofReal.comp hr).memLp_of_hasCompactSupport
  exact hc.comp_left Complex.ofReal_zero

lemma lp_mul {f : E3 → ℂ} (hf : MemLp f 2) {r : E3 → ℝ}
    (hr : Continuous r) {C : ℝ} (hb : ∀ x, |r x| ≤ C) :
    MemLp (fun x => f x * (r x : ℂ)) 2 := by
  have ht : MemLp (fun x => (r x : ℂ)) ∞ :=
    memLp_top_of_bound (Complex.continuous_ofReal.comp hr).aestronglyMeasurable C
      (Filter.Eventually.of_forall (by simpa using hb))
  simpa [mul_comm] using hf.mul' ht

lemma int_mul {f h : E3 → ℂ} (hf : MemLp f 2) (hh : MemLp h 2) :
    Integrable (fun x => f x * h x) := hf.integrable_mul hh

lemma weak_mul {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hw : IsWeakGrad f g)
    {r : E3 → ℝ} (hr : Reg r) {C : ℝ} (hb : ∀ x, |r x| ≤ C) :
    IsWeakGrad (fun x => f x * (r x : ℂ))
      (fun a x => g a x * (r x : ℂ) + f x * (D r a x : ℂ)) := by
  intro φ hφ hc a
  have hp := lp_cast hφ.continuous hc
  have hd := lp_cast (contD hφ a) (hc.fderiv_apply ℝ _)
  have hfr := lp_mul hf hr.1.continuous hb
  obtain ⟨K, hK⟩ := hr.2
  have hfd := lp_mul hf (contD hr.1 a) (hK a)
  have hgr := lp_mul (hg a) hr.1.continuous hb
  have h := hw (fun x => r x * φ x) (hr.1.mul hφ) hc.mul_left a
  have de : ∀ x, D (fun y => r y * φ y) a x =
      r x * D φ a x + D r a x * φ x := by
    intro x
    simp only [D]
    rw [show (fun y => r y * φ y) = r * φ from rfl]
    simp only [fderiv_mul (hr.1.differentiable (by norm_num) x)
      (hφ.differentiable (by norm_num) x), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  change (∫ x, f x * (D (fun y => r y * φ y) a x : ℂ)) = _ at h
  simp_rw [de, Complex.ofReal_add, Complex.ofReal_mul] at h
  have he : (fun x => f x * ((r x : ℂ) * (D φ a x : ℂ) +
      (D r a x : ℂ) * (φ x : ℂ))) =
      (fun x => (f x * (r x : ℂ)) * (D φ a x : ℂ) +
        (f x * (D r a x : ℂ)) * (φ x : ℂ)) := by funext x; ring
  rw [he, integral_add (int_mul hfr hd) (int_mul hfd hp)] at h
  have he' : (fun x => g a x * ((r x * φ x : ℝ) : ℂ)) =
      (fun x => (g a x * (r x : ℂ)) * (φ x : ℂ)) := by
    funext x; push_cast; ring
  simp only [Complex.ofReal_mul] at he'
  rw [he'] at h
  change (∫ x, (f x * (r x : ℂ)) * (D φ a x : ℂ)) = _
  simp_rw [add_mul]
  rw [integral_add (int_mul hgr hp) (int_mul hfd hp)]
  linear_combination h

lemma weak_add {f h : E3 → ℂ} {g k : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hh : MemLp h 2) (hg : ∀ a, MemLp (g a) 2)
    (hk : ∀ a, MemLp (k a) 2) (hw : IsWeakGrad f g) (hv : IsWeakGrad h k) :
    IsWeakGrad (fun x => f x + h x) (fun a x => g a x + k a x) := by
  intro φ hφ hc a
  have hp := lp_cast hφ.continuous hc
  have hd := lp_cast (contD hφ a) (hc.fderiv_apply ℝ _)
  change (∫ x, (f x + h x) * (D φ a x : ℂ)) = -∫ x, (g a x + k a x) * (φ x : ℂ)
  simp_rw [add_mul]
  rw [integral_add (int_mul hf hd) (int_mul hh hd),
    integral_add (int_mul (hg a) hp) (int_mul (hk a) hp)]
  simp only [D, hw φ hφ hc a, hv φ hφ hc a, neg_add]

lemma weak_const {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hw : IsWeakGrad f g) (c : ℂ) :
    IsWeakGrad (fun x => c * f x) (fun a x => c * g a x) := by
  intro φ hφ hc a
  simp_rw [mul_assoc, integral_const_mul, hw φ hφ hc a, mul_neg]

def orb (ρ : E3 → ℝ) (r s : E3 → ℝ) (x : E3) : ℂ :=
  (Real.sqrt (ρ x) : ℂ) * (r x : ℂ) + Complex.I * ((Real.sqrt (ρ x) : ℂ) * (s x : ℂ))
def grad (ρ : E3 → ℝ) (g : Fin 3 → E3 → ℂ) (r s : E3 → ℝ)
    (a : Fin 3) (x : E3) : ℂ :=
  (g a x * (r x : ℂ) + (Real.sqrt (ρ x) : ℂ) * (D r a x : ℂ)) +
  Complex.I * (g a x * (s x : ℂ) + (Real.sqrt (ρ x) : ℂ) * (D s a x : ℂ))

lemma orb_lp {ρ : E3 → ℝ} (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2)
    {r s : E3 → ℝ} (hr : Reg r) (hs : Reg s)
    (br : ∀ x, |r x| ≤ 1) (bs : ∀ x, |s x| ≤ 1) : MemLp (orb ρ r s) 2 :=
  (lp_mul hf hr.1.continuous br).add ((lp_mul hf hs.1.continuous bs).const_mul Complex.I)

lemma grad_lp {ρ : E3 → ℝ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2) (hg : ∀ a, MemLp (g a) 2)
    {r s : E3 → ℝ} (hr : Reg r) (hs : Reg s)
    (br : ∀ x, |r x| ≤ 1) (bs : ∀ x, |s x| ≤ 1) (a : Fin 3) :
    MemLp (grad ρ g r s a) 2 := by
  obtain ⟨C, hC⟩ := hr.2
  obtain ⟨K, hK⟩ := hs.2
  exact ((lp_mul (hg a) hr.1.continuous br).add (lp_mul hf (contD hr.1 a) (hC a))).add
    (((lp_mul (hg a) hs.1.continuous bs).add (lp_mul hf (contD hs.1 a) (hK a))).const_mul Complex.I)

lemma orb_weak {ρ : E3 → ℝ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2) (hg : ∀ a, MemLp (g a) 2)
    (hw : IsWeakGrad (fun x => (Real.sqrt (ρ x) : ℂ)) g)
    {r s : E3 → ℝ} (hr : Reg r) (hs : Reg s)
    (br : ∀ x, |r x| ≤ 1) (bs : ∀ x, |s x| ≤ 1) :
    IsWeakGrad (orb ρ r s) (grad ρ g r s) := by
  obtain ⟨C, hC⟩ := hr.2
  obtain ⟨K, hK⟩ := hs.2
  exact weak_add (lp_mul hf hr.1.continuous br)
    ((lp_mul hf hs.1.continuous bs).const_mul Complex.I)
    (fun a => (lp_mul (hg a) hr.1.continuous br).add (lp_mul hf (contD hr.1 a) (hC a)))
    (fun a => ((lp_mul (hg a) hs.1.continuous bs).add
      (lp_mul hf (contD hs.1 a) (hK a))).const_mul Complex.I)
    (weak_mul hf hg hw hr br) (weak_const (weak_mul hf hg hw hs bs) Complex.I)

lemma orb_norm {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x) (r s : E3 → ℝ) (x : E3) :
    ‖orb ρ r s x‖ ^ 2 = ρ x * ((r x)^2 + (s x)^2) := by
  rw [Complex.sq_norm]
  conv_rhs => rw [← Real.sq_sqrt (hp x)]
  simp [orb, Complex.normSq_apply, pow_two]
  <;> ring

lemma grad_bound {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x) (g : Fin 3 → E3 → ℂ)
    (r s : E3 → ℝ) (a : Fin 3) (x : E3) :
    ‖grad ρ g r s a x‖ ^ 2 ≤
      2 * ‖g a x‖ ^ 2 * ((r x)^2 + (s x)^2) +
      2 * ρ x * ((D r a x)^2 + (D s a x)^2) := by
  have hn (z w : ℂ) : ‖z + w‖^2 ≤ 2 * ‖z‖^2 + 2 * ‖w‖^2 := by
    have h := norm_add_le z w
    nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (z+w), sq_nonneg (‖z‖-‖w‖)]
  have he : grad ρ g r s a x =
      g a x * ((r x : ℂ) + Complex.I * (s x : ℂ)) +
      (Real.sqrt (ρ x) : ℂ) * ((D r a x : ℂ) + Complex.I * (D s a x : ℂ)) := by
    dsimp [grad]; ring
  rw [he]
  convert hn (g a x * ((r x : ℂ) + Complex.I * (s x : ℂ)))
    ((Real.sqrt (ρ x) : ℂ) * ((D r a x : ℂ) + Complex.I * (D s a x : ℂ))) using 1
  simp only [norm_mul, mul_pow]
  have hn' (u v : ℝ) : ‖(u : ℂ) + Complex.I * (v : ℂ)‖^2 = u^2 + v^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, pow_two]
  rw [hn', hn']
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp x)]
  ring

lemma dir_nonneg (f : E3 → ℂ) : 0 ≤ dirichlet f := by
  apply Real.sInf_nonneg
  rintro e ⟨g, hg, hw, rfl⟩
  exact Finset.sum_nonneg (fun a _ => integral_nonneg (fun x => sq_nonneg _))

lemma dir_le {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hg : ∀ a, MemLp (g a) 2) (hw : IsWeakGrad f g) :
    dirichlet f ≤ ∑ a, ∫ x, ‖g a x‖ ^ 2 := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨k, hk, hv, rfl⟩
    exact Finset.sum_nonneg (fun a _ => integral_nonneg (fun x => sq_nonneg _))
  · exact ⟨g, hg, hw, rfl⟩

lemma unit_bounds {n : ℕ} {r s : Fin n → E3 → ℝ}
    (hu : ∀ x, ∑ i, ((r i x)^2 + (s i x)^2) = 1) :
    (∀ i x, |r i x| ≤ 1) ∧ (∀ i x, |s i x| ≤ 1) := by
  have h (i : Fin n) (x : E3) : (r i x)^2 + (s i x)^2 ≤ 1 := by
    rw [← hu x]
    exact Finset.single_le_sum (f := fun j : Fin n => (r j x)^2 + (s j x)^2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
  constructor <;> intro i x
  · rw [abs_le]; constructor <;> nlinarith [h i x, sq_nonneg (s i x)]
  · rw [abs_le]; constructor <;> nlinarith [h i x, sq_nonneg (r i x)]

lemma wt_product_int {ρ r s : E3 → ℝ} (hρ : Integrable ρ)
    (hr : Continuous r) (hs : Continuous s)
    (br : ∀ x, |r x| ≤ 1) (bs : ∀ x, |s x| ≤ 1) :
    Integrable (fun x => ρ x * (r x * s x)) := by
  apply hρ.mul_bdd (hr.mul hs).aestronglyMeasurable
  filter_upwards [] with x
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul (br x) (bs x) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

lemma orb_inner {n : ℕ} {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    (r s : Fin n → E3 → ℝ) (hr : ∀ i, Reg (r i)) (hs : ∀ i, Reg (s i))
    (br : ∀ i x, |r i x| ≤ 1) (bs : ∀ i x, |s i x| ≤ 1)
    (ho : ∀ i j, wt ρ (fun x => r i x * r j x + s i x * s j x) = if i=j then 1 else 0)
    (hz : ∀ i j, wt ρ (fun x => r i x * s j x) = 0) (i j : Fin n) :
    inner2 (orb ρ (r i) (s i)) (orb ρ (r j) (s j)) = if i=j then 1 else 0 := by
  have hrr := wt_product_int hρ (hr i).1.continuous (hr j).1.continuous (br i) (br j)
  have hss := wt_product_int hρ (hs i).1.continuous (hs j).1.continuous (bs i) (bs j)
  have hrs := wt_product_int hρ (hr i).1.continuous (hs j).1.continuous (br i) (bs j)
  have hsr := wt_product_int hρ (hr j).1.continuous (hs i).1.continuous (br j) (bs i)
  have hre : Integrable (fun x => ρ x * (r i x * r j x + s i x * s j x)) := by
    simp only [mul_add]
    exact hrr.add hss
  have he : ∀ x, star (orb ρ (r i) (s i) x) * orb ρ (r j) (s j) x =
      ((ρ x * (r i x * r j x + s i x * s j x) : ℝ) : ℂ) +
      Complex.I * (((ρ x * (r i x * s j x) : ℝ) : ℂ) -
        ((ρ x * (r j x * s i x) : ℝ) : ℂ)) := by
    intro x
    conv_rhs => rw [← Real.sq_sqrt (hp x)]
    apply Complex.ext <;> simp [orb, Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  have hdiff : Integrable (fun x => ((ρ x * (r i x * s j x) : ℝ) : ℂ) -
      ((ρ x * (r j x * s i x) : ℝ) : ℂ)) := hrs.ofReal.sub hsr.ofReal
  have hreal : Integrable (fun x => ((ρ x * (r i x * r j x + s i x * s j x) : ℝ) : ℂ)) := hre.ofReal
  have him : Integrable (fun x => Complex.I * (((ρ x * (r i x * s j x) : ℝ) : ℂ) -
      ((ρ x * (r j x * s i x) : ℝ) : ℂ))) := hdiff.const_mul Complex.I
  have hrsC : Integrable (fun x => ((ρ x * (r i x * s j x) : ℝ) : ℂ)) := hrs.ofReal
  have hsrC : Integrable (fun x => ((ρ x * (r j x * s i x) : ℝ) : ℂ)) := hsr.ofReal
  unfold inner2
  simp_rw [he]
  rw [integral_add hreal him,
    integral_const_mul, integral_sub hrsC hsrC,
    integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]
  change (wt ρ (fun x => r i x * r j x + s i x * s j x) : ℂ) +
    Complex.I * ((wt ρ (fun x => r i x * s j x) : ℂ) -
      (wt ρ (fun x => r j x * s i x) : ℂ)) = _
  rw [ho, hz, hz]
  split_ifs <;> simp

lemma int_norm_mul {f : E3 → ℂ} (hf : MemLp f 2) {r : E3 → ℝ}
    (hr : Continuous r) {C : ℝ} (hb : ∀ x, |r x| ≤ C) :
    Integrable (fun x => ‖f x‖^2 * (r x)^2) := by
  have h := (lp_mul hf hr hb).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

lemma int_density_sq {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2)
    {r : E3 → ℝ} (hr : Continuous r) {C : ℝ} (hb : ∀ x, |r x| ≤ C) :
    Integrable (fun x => ρ x * (r x)^2) := by
  have h := int_norm_mul hf hr hb
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp _)] using h

lemma en_int {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2)
    {n : ℕ} (r : Fin n → E3 → ℝ) (hr : ∀ i, Reg (r i)) (a : Fin 3) :
    Integrable (fun x => ρ x * ∑ i, (D (r i) a x)^2) := by
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro i hi
  obtain ⟨C, hC⟩ := (hr i).2
  exact int_density_sq hp hf (contD (hr i).1 a) (hC a)

lemma sum_grad_bound {n : ℕ} {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2)
    {g : Fin 3 → E3 → ℂ} (hg : ∀ a, MemLp (g a) 2)
    (r s : Fin n → E3 → ℝ) (hr : ∀ i, Reg (r i)) (hs : ∀ i, Reg (s i))
    (hu : ∀ x, ∑ i, ((r i x)^2 + (s i x)^2) = 1) (a : Fin 3) :
    ∑ i, ∫ x, ‖grad ρ g (r i) (s i) a x‖^2 ≤
      2 * (∫ x, ‖g a x‖^2) + 2 * (en ρ r a + en ρ s a) := by
  obtain ⟨br, bs⟩ := unit_bounds hu
  have hi i : Integrable (fun x => ‖grad ρ g (r i) (s i) a x‖^2) :=
    (grad_lp hf hg (hr i) (hs i) (br i) (bs i) a).integrable_norm_pow (by decide)
  have hi0 := (hg a).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have hir := en_int hp hf r hr a
  have his := en_int hp hf s hs a
  have hb : ∀ x, ∑ i, ‖grad ρ g (r i) (s i) a x‖^2 ≤
      2 * ‖g a x‖^2 + 2 * (ρ x * ∑ i, (D (r i) a x)^2 +
        ρ x * ∑ i, (D (s i) a x)^2) := by
    intro x
    calc
      _ ≤ ∑ i, (2 * ‖g a x‖^2 * ((r i x)^2 + (s i x)^2) +
          2 * ρ x * ((D (r i) a x)^2 + (D (s i) a x)^2)) :=
        Finset.sum_le_sum (fun i _ => grad_bound hp g (r i) (s i) a x)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu, mul_one,
          ← Finset.mul_sum, Finset.sum_add_distrib]
        ring
  have hirs : Integrable (fun x => ρ x * ∑ i, (D (r i) a x)^2 +
      ρ x * ∑ i, (D (s i) a x)^2) := hir.add his
  have hright : Integrable (fun x => 2 * ‖g a x‖^2 + 2 *
      (ρ x * ∑ i, (D (r i) a x)^2 + ρ x * ∑ i, (D (s i) a x)^2)) :=
    (hi0.const_mul 2).add (hirs.const_mul 2)
  have h := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hright hb
  rw [integral_finsetSum _ (fun i _ => hi i),
    integral_add (hi0.const_mul 2) (hirs.const_mul 2),
    integral_const_mul, integral_const_mul, integral_add hir his] at h
  exact h

lemma kinetic_le_grad {n : ℕ} {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : MemLp (fun x => (Real.sqrt (ρ x) : ℂ)) 2) (hρ : Integrable ρ)
    {g : Fin 3 → E3 → ℂ} (hg : ∀ a, MemLp (g a) 2)
    (hw : IsWeakGrad (fun x => (Real.sqrt (ρ x) : ℂ)) g)
    (r s : Fin n → E3 → ℝ) (hr : ∀ i, Reg (r i)) (hs : ∀ i, Reg (s i))
    (hu : ∀ x, ∑ i, ((r i x)^2 + (s i x)^2) = 1)
    (ho : ∀ i j, wt ρ (fun x => r i x * r j x + s i x * s j x) = if i=j then 1 else 0)
    (hz : ∀ i j, wt ρ (fun x => r i x * s j x) = 0)
    (B : ℝ) (hB : ∀ a, en ρ r a + en ρ s a ≤ B) :
    kineticS n ρ ≤ (∑ a, ∫ x, ‖g a x‖^2) + 3 * B := by
  obtain ⟨br, bs⟩ := unit_bounds hu
  have hφ i : H1 (orb ρ (r i) (s i)) :=
    ⟨orb_lp hf (hr i) (hs i) (br i) (bs i), grad ρ g (r i) (s i),
      grad_lp hf hg (hr i) (hs i) (br i) (bs i),
      orb_weak hf hg hw (hr i) (hs i) (br i) (bs i)⟩
  have hk : kineticS n ρ ≤ (1/2:ℝ) * ∑ i, dirichlet (orb ρ (r i) (s i)) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro e ⟨φ, hh, hh', hd, rfl⟩
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => dir_nonneg _))
    · refine ⟨fun i => orb ρ (r i) (s i), hφ,
        orb_inner hp hρ r s hr hs br bs ho hz, ?_, rfl⟩
      filter_upwards [] with x
      simp_rw [orb_norm hp]
      rw [← Finset.mul_sum, hu, mul_one]
  have he : (∑ i, dirichlet (orb ρ (r i) (s i))) ≤
      2 * (∑ a, ∫ x, ‖g a x‖^2) + 6 * B := by
    calc
      _ ≤ ∑ i, ∑ a, ∫ x, ‖grad ρ g (r i) (s i) a x‖^2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact dir_le (grad_lp hf hg (hr i) (hs i) (br i) (bs i))
          (orb_weak hf hg hw (hr i) (hs i) (br i) (bs i))
      _ = ∑ a, ∑ i, ∫ x, ‖grad ρ g (r i) (s i) a x‖^2 := Finset.sum_comm
      _ ≤ ∑ a, (2 * (∫ x, ‖g a x‖^2) + 2 * B) := by
        apply Finset.sum_le_sum
        intro a ha
        exact (sum_grad_bound hp hf hg r s hr hs hu a).trans
          (by linarith [hB a])
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  linarith

end Finish

theorem finishBound {n : ℕ} {ρ : E3 → ℝ} (hp : ∀ x, 0 ≤ ρ x)
    (hf : H1 (fun x => (Real.sqrt (ρ x) : ℂ))) (hg : Good ρ)
    (r s : Fin n → E3 → ℝ) (hr : ∀ i, Reg (r i)) (hs : ∀ i, Reg (s i))
    (hu : ∀ x, ∑ i, ((r i x)^2 + (s i x)^2) = 1)
    (ho : ∀ i j, wt ρ (fun x => r i x * r j x + s i x * s j x) = if i=j then 1 else 0)
    (hz : ∀ i j, wt ρ (fun x => r i x * s j x) = 0)
    (B : ℝ) (hB : ∀ a, en ρ r a + en ρ s a ≤ B) :
    kineticS n ρ ≤ dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) + 3 * B := by
  have h : kineticS n ρ - 3 * B ≤ dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) := by
    apply le_csInf
    · obtain ⟨g, hgl, hgw⟩ := hf.2
      exact ⟨_, g, hgl, hgw, rfl⟩
    · rintro e ⟨g, hgl, hgw, rfl⟩
      have hh := Finish.kinetic_le_grad hp hf.1 hg.2.1 hgl hgw r s hr hs hu ho hz B hB
      linarith
  linarith

end

/- 组合各项估计。N 至少为二时，将实坐标分成两组，N 等于一时直接取常数单位向量场。 -/
section
theorem grouping : Grouping := by
  intro m n hn w hw htot
  classical
  have aux (s : Finset (Fin m)) : ∃ g : Fin m → Fin n, ∀ j : Fin n,
      (∑ i ∈ s, if g i = j then w i else 0) ≤ 1/32 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hn⟩, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨g,hg⟩ := ih
      obtain ⟨j,hj⟩ : ∃ j : Fin n, (∑ i ∈ s, if g i = j then w i else 0) ≤ 1/64 := by
        by_contra! h
        have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
        rw [Finset.sum_comm (s := Finset.univ) (t := s)] at ht
        simp at ht
        have hm : ∑ i ∈ s, w i ≤ ∑ i, w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => (hw i).1
        linarith
      refine ⟨Function.update g a j, fun k => ?_⟩
      rw [Finset.sum_insert ha, Function.update_self]
      have he : (∑ i ∈ s, if Function.update g a j i = k then w i else 0) =
          ∑ i ∈ s, if g i = k then w i else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi))]
      rw [he]
      by_cases h : j = k
      · subst k
        rw [if_pos rfl]
        linarith [(hw a).2]
      · simpa only [if_neg h, zero_add] using hg k
  obtain ⟨g,hg⟩ := aux Finset.univ
  refine ⟨g, fun u => ?_⟩
  calc
    _ = ∑ j, (∑ i, if g i = j then w i else 0) * (u j)^2 := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hg j) (sq_nonneg _)

theorem sparseD : SparseD := by
  intro m s hr sp a x i j hi hj
  by_contra h
  have hd (k) : Continuous (D (s k) a) :=
    ((hr k).1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have he : s i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(hd j).continuousAt.eventually_ne hj] with y hy
    by_contra hiy
    have he' : s j =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [(hr i).1.continuous.continuousAt.eventually_ne hiy] with z hz
      by_contra hz'
      exact h (sp z i j hz hz')
    exact hy (by simp [D, he'.fderiv_eq (𝕜 := ℝ)])
  exact hi (by simp [D, he.fderiv_eq (𝕜 := ℝ)])

def Fill : Prop := ∀ {n : ℕ} {ι : Type} [Fintype ι] (_ : 1 ≤ n)
    (A : Fin n → Fin n → ℝ) (w : ι → ℝ),
    (∀ i j, A i j = A j i) →
    (∀ u : Fin n → ℝ, (∑ i, ∑ j, u i * u j * A i j) ≤ (1/2:ℝ) * ∑ i, (u i)^2) →
    (∀ k, 0 ≤ w k ∧ w k ≤ 1/2) →
    (∑ i, A i i) + (∑ k, w k) = n →
    ∃ v : ι → Fin n → ℝ, (∀ k, (∑ i, (v k i)^2) = 1) ∧
      ∀ i j, A i j + (∑ k, w k * v k i * v k j) = if i=j then 1 else 0

namespace Assemble
variable {ρ : E3 → ℝ} {m n : ℕ}

def OK (ρ f : E3 → ℝ) := Integrable (fun x => ρ x * f x)
lemma okProd (hp : Good ρ) {f g : E3 → ℝ} (hf : Reg f) (hg : Reg g)
    (bf : ∀ x, (f x)^2 ≤ 1) (bg : ∀ x, (g x)^2 ≤ 1) :
    OK ρ (fun x => f x * g x) := by
  refine hp.2.1.mul_bdd (hf.1.continuous.mul hg.1.continuous).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [bf x, bg x, sq_nonneg (f x + g x), sq_nonneg (f x - g x)]

lemma OK.const {f : E3 → ℝ} (h : OK ρ f) (c : ℝ) : OK ρ (fun x => c * f x) := by
  unfold OK at *
  simp_rw [mul_left_comm (ρ _) c]
  exact h.const_mul c

lemma OK.add {f g : E3 → ℝ} (h : OK ρ f) (k : OK ρ g) :
    OK ρ (fun x => f x + g x) := by
  unfold OK at *
  simp_rw [mul_add]
  exact h.add k

lemma okSum {f : Fin n → E3 → ℝ} (h : ∀ i, OK ρ (f i)) :
    OK ρ (fun x => ∑ i, f i x) := by
  unfold OK at *
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => h i

lemma wtSum {f : Fin n → E3 → ℝ} (h : ∀ i, OK ρ (f i)) :
    wt ρ (fun x => ∑ i, f i x) = ∑ i, wt ρ (f i) := by
  unfold wt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => h i

lemma wtAdd {f g : E3 → ℝ} (h : OK ρ f) (k : OK ρ g) :
    wt ρ (fun x => f x + g x) = wt ρ f + wt ρ g := by
  unfold wt
  simp_rw [mul_add]
  exact integral_add h k

lemma wtConst (f : E3 → ℝ) (c : ℝ) : wt ρ (fun x => c * f x) = c * wt ρ f := by
  unfold wt
  simp_rw [mul_left_comm (ρ _) c]
  exact integral_const_mul _ _

lemma okEn (hp : Good ρ) {r : Fin n → E3 → ℝ} (hr : ∀ i, Reg (r i)) (a : Fin 3) :
    OK ρ (fun x => ∑ i, (D (r i) a x)^2) := by
  apply okSum (f := fun i x => (D (r i) a x)^2)
  intro i
  obtain ⟨h, C, hc⟩ := hr i
  have hD : Continuous (D (r i) a) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine hp.2.1.mul_bdd (hD.pow 2).aestronglyMeasurable
    (c := C^2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc a x) _

def mix (s : Fin m → E3 → ℝ) (v : Fin m → Fin n → ℝ) (i : Fin n) (x : E3) :=
  ∑ k, v k i * s k x

lemma mixD {s : Fin m → E3 → ℝ} (hs : ∀ k, Reg (s k))
    (v : Fin m → Fin n → ℝ) (i : Fin n) (a : Fin 3) (x : E3) :
    D (mix s v i) a x = mix (fun k => D (s k) a) v i x := by
  have hd (k) : DifferentiableAt ℝ (s k) x := (hs k).1.differentiable (by norm_num) x
  unfold D mix
  rw [fderiv_fun_sum (A := fun k y => v k i * s k y)
    (fun k _ => (hd k).const_mul _), sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_const_mul (hd k)]
  rfl

lemma mixReg {s : Fin m → E3 → ℝ} (hs : ∀ k, Reg (s k))
    (v : Fin m → Fin n → ℝ) (i : Fin n) : Reg (mix s v i) := by
  choose C hc using fun k => (hs k).2
  refine ⟨ContDiff.sum fun k _ => contDiff_const.mul (hs k).1,
    ∑ k, |v k i| * C k, fun a x => ?_⟩
  rw [mixD hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc k a x) (abs_nonneg _)

lemma mixProd {s : Fin m → E3 → ℝ} (sp : Sparse s)
    (v : Fin m → Fin n → ℝ) (i j : Fin n) (x : E3) :
    mix s v i x * mix s v j x = ∑ k, (v k i * v k j) * (s k x)^2 := by
  unfold mix
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single k]
  · ring
  · intro l _ hl
    by_cases he : s k x = 0
    · simp [he]
    · have he' : s l x = 0 := by by_contra h; exact hl (sp x l k h he)
      simp [he']
  · simp

lemma mixNorm {s : Fin m → E3 → ℝ} (sp : Sparse s)
    {v : Fin m → Fin n → ℝ} (hv : ∀ k, (∑ i, (v k i)^2) = 1) (x : E3) :
    (∑ i, (mix s v i x)^2) = ∑ k, (s k x)^2 := by
  simp_rw [sq (mix _ _ _ _), mixProd sp, ← sq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hv, one_mul]

lemma gramQuad {r : Fin n → E3 → ℝ}
    (hir : ∀ i j, OK ρ (fun x => r i x * r j x)) (u : Fin n → ℝ) :
    (∑ i, ∑ j, u i * u j * wt ρ (fun x => r i x * r j x)) = quad ρ r u := by
  let f := fun i j x => (u i * u j) * (r i x * r j x)
  have hf : ∀ i j, OK ρ (f i j) := fun i j => (hir i j).const _
  have eq : (fun x => (∑ i, u i * r i x)^2) = (fun x => ∑ i, ∑ j, f i j x) := by
    funext x
    rw [sq, Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
  rw [quad, eq, wtSum (f := fun i x => ∑ j, f i j x) (fun i => okSum (hf i))]
  exact Finset.sum_congr rfl fun i _ => by rw [wtSum (hf i)]; simp [f, wtConst]

lemma selectFrame (fill : Fill) (hn : 1 ≤ n) (hp : Good ρ) (hm : mass ρ = n)
    {r : Fin n → E3 → ℝ} {s : Fin m → E3 → ℝ} (ha : Prepared ρ r s) :
    ∃ z : Fin n → E3 → ℝ, (∀ i, Reg (z i)) ∧
    (∀ x, ∑ i, ((r i x)^2 + (z i x)^2) = 1) ∧
    (∀ i j, wt ρ (fun x => r i x * r j x + z i x * z j x) = if i=j then 1 else 0) ∧
    (∀ i j, wt ρ (fun x => r i x * z j x) = 0) ∧
    ∀ a, en ρ z a = en ρ s a := by
  obtain ⟨hr, hs, sp, hu, hz, hb, hq⟩ := ha
  have br (i x) : (r i x)^2 ≤ 1 := by
    rw [← hu x]
    exact le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun i => (r i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bs (k x) : (s k x)^2 ≤ 1 := by
    rw [← hu x]
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.single_le_sum (f := fun k => (s k x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  have ir (i j) := okProd hp (hr i) (hr j) (br i) (br j)
  have isq (k) : OK ρ (fun x => (s k x)^2) := by
    simpa only [sq] using okProd hp (hs k) (hs k) (bs k) (bs k)
  let A := fun i j => wt ρ (fun x => r i x * r j x)
  let w := fun k => wt ρ (fun x => (s k x)^2)
  have symm (i j) : A i j = A j i := by simp only [A, mul_comm (r i _) (r j _)]
  have bound (u : Fin n → ℝ) : (∑ i, ∑ j, u i * u j * A i j) ≤ (1/2:ℝ) * ∑ i, (u i)^2 :=
    (gramQuad ir u).le.trans (hq u)
  have wh (k) : 0 ≤ w k ∧ w k ≤ 1/2 :=
    ⟨integral_nonneg fun x => mul_nonneg (hp.1 x) (sq_nonneg _), hb k⟩
  have ht : (∑ i, A i i) + (∑ k, w k) = n := by
    unfold A w
    rw [← wtSum (fun i => ir i i), ← wtSum isq,
      ← wtAdd (okSum fun i => ir i i) (okSum isq)]
    simp_rw [← sq, hu]
    simpa [wt, mass] using hm
  obtain ⟨v, hv, hv'⟩ := fill hn A w symm bound wh ht
  refine ⟨mix s v, mixReg hs v, fun x => ?_, fun i j => ?_, fun i j => ?_, fun a => ?_⟩
  · rw [Finset.sum_add_distrib, mixNorm sp hv]
    exact hu x
  · let f := fun k x => v k i * v k j * (s k x)^2
    have hif (k) : OK ρ (f k) := (isq k).const _
    simp_rw [mixProd sp]
    rw [wtAdd (ir i j) (okSum hif), wtSum hif, ← hv' i j]
    refine congrArg (A i j + ·) (Finset.sum_congr rfl fun k _ => ?_)
    dsimp [w, f]
    rw [wtConst]
    ring
  · let f := fun k x => v k j * (r i x * s k x)
    have hif (k) : OK ρ (f k) := (okProd hp (hr i) (hs k) (br i) (bs k)).const _
    have he : (fun x => r i x * mix s v j x) = fun x => ∑ k, f k x := by
      funext x
      simp only [mix, Finset.mul_sum, f, mul_left_comm (r i x) (v _ _)]
    rw [he, wtSum hif]
    exact Finset.sum_eq_zero fun k _ => by dsimp [f]; rw [wtConst, hz, mul_zero]
  · unfold en
    simp_rw [mixD hs, mixNorm (sparseD s hs sp a) hv]

lemma loss {f : Fin m → E3 → ℝ} (sp : Sparse f)
    (U : Fin m → Set E3) (hU : ∀ i, MeasurableSet (U i))
    (hu : ∀ i x, x ∈ U i → f i x ≠ 0)
    {g : E3 → ℝ} (hp : Good ρ) (hg : Integrable g) (hb : ∀ x, g x ≤ ρ x)
    (hz : ∀ i x, x ∈ U i → g x = 0) :
    mass g + (∑ i, ∫ x in U i, ρ x) ≤ mass ρ := by
  have hi (i) : Integrable ((U i).indicator ρ) := hp.2.1.indicator (hU i)
  have he : (∑ i, ∫ x in U i, ρ x) = ∫ x, ∑ i, (U i).indicator ρ x := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator (hU i)).symm
  unfold mass
  rw [he, ← integral_add hg (integrable_finsetSum _ (fun i _ => hi i))]
  apply integral_mono (hg.add (integrable_finsetSum _ (fun i _ => hi i))) hp.2.1
  intro x
  change g x + ∑ i, (U i).indicator ρ x ≤ ρ x
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i,hx⟩ := hx
    rw [Finset.sum_eq_single i, indicator_of_mem hx, hz i x hx, zero_add]
    · intro j _ hj
      exact indicator_of_notMem (fun h => hj (sp x j i (hu j x h) (hu i x hx))) _
    · simp
  · push Not at hx
    simpa [hx, indicator_of_notMem] using hb x

lemma partMass {f : Fin m → E3 → ℝ} (hp : Good ρ)
    (hf : ∀ i, Reg (f i)) (sp : Sparse f) :
    (∑ i, ∫ x in {x | f i x ≠ 0}, ρ x) ≤ mass ρ := by
  have h := loss sp (fun i => {x | f i x ≠ 0})
    (fun i => ((hf i).1.continuous.measurable (measurableSet_singleton 0)).compl)
    (fun _ _ h => h) hp (integrable_zero E3 ℝ volume) hp.1 (fun _ _ _ => rfl)
  simpa [mass] using h

lemma wtPart {f p : E3 → ℝ} (hp : Good ρ) (hf : Reg f)
    (hz : ∀ x, f x = 0 → p x = 0) (hb : ∀ x, (p x)^2 ≤ 1) :
    wt ρ (fun x => (p x)^2) ≤ ∫ x in {x | f x ≠ 0}, ρ x := by
  have hS : MeasurableSet {x | f x ≠ 0} :=
    ((hf.1.continuous.measurable (measurableSet_singleton 0))).compl
  rw [← integral_indicator hS]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hp.1 x) (sq_nonneg _))
    (hp.2.1.indicator hS)
  filter_upwards with x
  by_cases hx : f x = 0
  · simp [Set.indicator, hx, hz x hx]
  · rw [indicator_of_mem (show x ∈ {x | f x ≠ 0} from hx)]
    exact mul_le_of_le_one_right (hp.1 x) (hb x)

lemma smaller {g : E3 → ℝ} (hp : Good ρ) (hg : Continuous g)
    (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    Good (fun x => ρ x * g x) ∧ mass (TF (fun x => ρ x * g x)) ≤ mass (TF ρ) := by
  let σ := fun x => ρ x * g x
  have hb' (x) : 0 ≤ σ x ∧ σ x ≤ ρ x :=
    ⟨mul_nonneg (hp.1 x) (hb x).1, mul_le_of_le_one_right (hp.1 x) (hb x).2⟩
  have hi : Integrable σ := hp.2.1.mul_bdd hg.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb x).1] using (hb x).2)
  have ht (x) : TF σ x ≤ TF ρ x :=
    Real.rpow_le_rpow (hb' x).1 (hb' x).2 (by norm_num)
  have ht' : Integrable (TF σ) := by
    exact hp.2.2.mono_nonneg
      (hi.aemeasurable.pow_const (5/3:ℝ)).aestronglyMeasurable
      (Eventually.of_forall fun x => Real.rpow_nonneg (hb' x).1 _)
      (Eventually.of_forall ht)
  exact ⟨⟨fun x => (hb' x).1,hi,ht'⟩, integral_mono ht' hp.2.2 ht⟩

lemma totalEn {t p s f : Fin m → E3 → ℝ} (hp : Good ρ)
    (ht : ∀ i, Reg (t i)) (hp' : ∀ i, Reg (p i)) (hs : ∀ i, Reg (s i)) (hf : ∀ i, Reg (f i))
    (a : Fin 3) (C : ℝ)
    (he : ∀ i x, (D (t i) a x)^2 + (D (p i) a x)^2 + (D (s i) a x)^2 ≤ C * (D (f i) a x)^2) :
    en ρ t a + en ρ p a + en ρ s a ≤ C * en ρ f a := by
  have hi := (okEn hp ht a).add (okEn hp hp' a)
  have en_eq (r : Fin m → E3 → ℝ) : en ρ r a = wt ρ (fun x => ∑ i, (D (r i) a x)^2) := rfl
  simp only [en_eq]
  rw [← wtAdd (okEn hp ht a) (okEn hp hp' a), ← wtAdd hi (okEn hp hs a), ← wtConst]
  apply integral_mono (hi.add (okEn hp hs a)) ((okEn hp hf a).const C)
  intro x
  apply mul_le_mul_of_nonneg_left _ (hp.1 x)
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he i x

lemma residual {t p s f : Fin m → E3 → ℝ} (hp : Good ρ)
    (hf : ∀ i, Reg (f i)) (sp : Sparse f) (ht : ∀ i, Reg (t i))
    (hz : ∀ i x, f i x = 0 → t i x = 1 ∧ p i x = 0 ∧ s i x = 0)
    (ho : ∀ i x, f i x = 1 → t i x = 0)
    (hu : ∀ i x, (t i x)^2 + (p i x)^2 + (s i x)^2 = 1) :
    let σ := fun x => ρ x * (Tpart t x)^2
    Good σ ∧ mass (TF σ) ≤ mass (TF ρ) ∧
    mass σ + (∑ i, ∫ x in {x | f i x = 1}, ρ x) ≤ mass ρ := by
  intro σ
  have ct : Continuous (Tpart t) :=
    continuous_const.add (continuous_finsetSum _ fun i _ => (ht i).1.continuous.sub continuous_const)
  have eq (i x) (h : f i x ≠ 0) : Tpart t x = t i x := by
    rw [Tpart, Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      have hj : f j x = 0 := by by_contra h'; exact hji (sp x j i h' h)
      rw [(hz j x hj).1, sub_self]
    · simp
  have hb (x) : 0 ≤ (Tpart t x)^2 ∧ (Tpart t x)^2 ≤ 1 := by
    refine ⟨sq_nonneg _, ?_⟩
    by_cases hx : ∃ i, f i x ≠ 0
    · obtain ⟨i,hi⟩ := hx
      rw [eq i x hi]
      nlinarith [hu i x, sq_nonneg (p i x), sq_nonneg (s i x)]
    · push Not at hx
      have h (i) := (hz i x (hx i)).1
      simp [Tpart, h]
  obtain ⟨hg,hm⟩ := smaller hp (ct.pow 2) hb
  refine ⟨hg, hm, loss sp (fun i => {x | f i x = 1})
    (fun i => (hf i).1.continuous.measurable (measurableSet_singleton 1))
    (fun i x h => ne_of_eq_of_ne h one_ne_zero) hp hg.2.1
    (fun x => mul_le_of_le_one_right (hp.1 x) (hb x).2) ?_⟩
  intro i x hi
  change f i x = 1 at hi
  change ρ x * (Tpart t x)^2 = 0
  rw [eq i x (by simp [hi]), ho i x hi]
  ring

def CanPrepare : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n → ∀ ρ : E3 → ℝ, Good ρ → mass ρ = n →
    ∃ (m : ℕ) (r : Fin n → E3 → ℝ) (s : Fin m → E3 → ℝ), Prepared ρ r s ∧
      ∀ a, en ρ r a + en ρ s a ≤ K * mass (TF ρ)

set_option maxHeartbeats 1600000 in
theorem prepare (pockets : Pockets) (rot : Rotate) (back : Back) (comb : Combine) :
    CanPrepare := by
  obtain ⟨C,hC,hcut⟩ := pockets (1/64) (1/1024) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hback⟩ := back
  obtain ⟨L,hL,hrot⟩ := rot
  refine ⟨2 * (L*C + B), by positivity, ?_⟩
  have step (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) (hl' : l ≤ 2*n) (hn' : n ≤ 2*l)
      (ρ : E3 → ℝ) (hp : Good ρ) (hm : mass ρ = ↑(n+l)) :
      ∃ (m : ℕ) (r : Fin (n+l) → E3 → ℝ) (s : Fin m → E3 → ℝ), Prepared ρ r s ∧
        ∀ a, en ρ r a + en ρ s a ≤ 2 * (L*C + B) * mass (TF ρ) := by
    have h1 : 1 ≤ mass ρ := by rw [hm]; exact_mod_cast (show 1 ≤ n+l by omega)
    obtain ⟨m,f,hf,hi,sp,hsmall,hcover,hE⟩ := hcut ρ hp h1
    choose t p s ht hpr hs hz ho hu hts hps hw hD using fun i => hrot ρ (f i) hp (hf i) (hi i)
    let σ := fun x => ρ x * (Tpart t x)^2
    obtain ⟨hg,htf,hσ⟩ := residual hp hf sp ht hz ho hu
    have hbg : mass σ ≤ (n : ℝ) / 64 := by
      have hc : (l : ℝ) ≤ 2*n := by exact_mod_cast hl'
      push_cast at hm
      dsimp [σ]
      linarith
    obtain ⟨h,hh,hh1,hhq,hhe⟩ := hback σ hg n hn hbg
    let w := fun i => wt ρ (fun x => (p i x)^2)
    have hb (i) : 0 ≤ w i ∧ w i ≤ 1/64 := by
      refine ⟨integral_nonneg fun x => mul_nonneg (hp.1 x) (sq_nonneg _),
        (wtPart hp (hf i) (fun x hx => (hz i x hx).2.1) ?_).trans (hsmall i)⟩
      intro x
      nlinarith [hu i x, sq_nonneg (t i x), sq_nonneg (s i x)]
    have htot : ∑ i, w i ≤ (l : ℝ)/64 := by
      have hc : (n : ℝ) ≤ 2*l := by exact_mod_cast hn'
      have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hle
      push_cast at hm
      unfold w
      linarith [partMass hp hf sp]
    obtain ⟨g,hg'⟩ := grouping hl w hb htot
    have ha : Assembled ρ t p s := by
      refine ⟨ht,hpr,hs,?_,hu,hts,hps,?_⟩
      · intro x i j ha hb'
        have aux (k) (hk : t k x ≠ 1 ∨ p k x ≠ 0 ∨ s k x ≠ 0) : f k x ≠ 0 := by
          intro he
          have := hz k x he
          tauto
        exact sp x i j (aux i ha) (aux j hb')
      · intro i
        apply (wtPart hp (hf i) (fun x hx => (hz i x hx).2.2) ?_).trans
        · linarith [hsmall i]
        intro x
        nlinarith [hu i x, sq_nonneg (t i x), sq_nonneg (p i x)]
    obtain ⟨r,hr,he⟩ := comb ρ t p s h g hp ha hh hh1 hhq hg'
    refine ⟨m,r,s,hr,fun a => ?_⟩
    have ht1 := totalEn hp ht hpr hs hf a L (fun i x => hD i a x)
    have ht2 := mul_le_mul_of_nonneg_left (hE a) hL.le
    have ht3 := (hhe a).trans (mul_le_mul_of_nonneg_left htf hB.le)
    have hnne : 0 ≤ en ρ s a := integral_nonneg fun x =>
      mul_nonneg (hp.1 x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp [σ] at ht3
    linarith [he a]
  intro n hn
  have heq : n = (n/2) + (n - n/2) := by omega
  rw [heq]
  exact step _ _ (by omega) (by omega) (by omega) (by omega)

def Passage : Prop :=
  ∀ {n : ℕ} {ρ : E3 → ℝ}, (∀ x, 0 ≤ ρ x) →
    H1 (fun x => (Real.sqrt (ρ x) : ℂ)) → Good ρ →
    ∀ (r s : Fin n → E3 → ℝ), (∀ i, Reg (r i)) → (∀ i, Reg (s i)) →
    (∀ x, ∑ i, ((r i x)^2 + (s i x)^2) = 1) →
    (∀ i j, wt ρ (fun x => r i x * r j x + s i x * s j x) = if i=j then 1 else 0) →
    (∀ i j, wt ρ (fun x => r i x * s j x) = 0) →
    ∀ (B : ℝ), (∀ a, en ρ r a + en ρ s a ≤ B) →
    kineticS n ρ ≤ dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) + 3 * B

theorem bound (prep : CanPrepare) (fill : Fill) (passage : Passage)
    (sob : ∀ {ρ : E3 → ℝ}, (∀ x, 0 ≤ ρ x) → H1 (fun x => (Real.sqrt (ρ x) : ℂ)) → Good ρ) :
    type_of% @OMA.S_march_young_kinetic_energy_upper_bound_three_dimensions.main := by
  obtain ⟨K,hK,hprep⟩ := prep
  refine ⟨1 + 3*K, fun n ρ hn hp hf hm => ?_⟩
  have hg := sob hp hf
  have ht : 0 ≤ mass (TF ρ) := integral_nonneg fun x => Real.rpow_nonneg (hp x) _
  have hd : 0 ≤ dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) := by
    apply Real.sInf_nonneg
    rintro e ⟨g,_,_,rfl⟩
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change kineticS n ρ ≤ (1 + 3*K) * (mass (TF ρ) + _)
  suffices h : kineticS n ρ ≤
      dirichlet (fun x => (Real.sqrt (ρ x) : ℂ)) + 3 * (K * mass (TF ρ)) by
    linarith [mul_nonneg hK.le hd]
  by_cases hn' : 2 ≤ n
  · obtain ⟨m,r,s,ha,hE⟩ := hprep n hn' ρ hg hm
    obtain ⟨z,hz,hu,ho,hx,he⟩ := selectFrame fill hn hg hm ha
    exact passage hp hf hg r z ha.1 hz hu ho hx _ fun a => by rw [he]; exact hE a
  · have hn1 : n = 1 := by omega
    subst n
    have rc (b : ℝ) : Reg (fun _ => b) :=
      ⟨contDiff_const, 0, by simp [D]⟩
    refine passage hp hf hg (fun _ _ => 1) (fun _ _ => 0) (fun _ => rc 1) (fun _ => rc 0)
      (by simp) ?_ (by simp [wt]) _ ?_
    · intro i j
      simp [Subsingleton.elim i j, wt, hm]
    · intro a
      simpa [en, D] using mul_nonneg hK.le ht
end Assemble

end

end MY
end

open MY in
theorem OMA.solution : type_of% @OMA.S_march_young_kinetic_energy_upper_bound_three_dimensions.main := by
  have cut : Cuts := cutLemma
  have prep := Assemble.prepare (pockets cut) rotate (background cut grouping) (combine sparseD)
  refine Assemble.bound prep (@fillFrame) (@finishBound) ?_
  intro ρ hp hf
  exact ⟨hp, Sob.density_integrable hp hf, Approx.tfInt (@youngBump) hp hf⟩
