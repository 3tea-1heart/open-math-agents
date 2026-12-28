import OMAReductions.R_mo_346293_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

noncomputable section

namespace OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1

section AnalyticCore
open scoped Topology ContDiff BigOperators
open Set Filter MeasureTheory Metric


/-! Part A1: Wirtinger operator dbar and holomorphy characterization -/

def eR {N : ℕ} (j : Fin N) : Fin N → ℂ := Pi.single j (1 : ℂ)
def eI {N : ℕ} (j : Fin N) : Fin N → ℂ := Pi.single j Complex.I

def dbar {N : ℕ} (j : Fin N) (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : ℂ :=
  ((2 : ℂ)⁻¹) * (fderiv ℝ f z (eR j) + Complex.I * fderiv ℝ f z (eI j))

lemma fderiv_eq_of_eqOn {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f g : (Fin N → ℂ) → ℂ} (hfg : EqOn f g U) {z : Fin N → ℂ} (hz : z ∈ U) :
    fderiv ℝ f z = fderiv ℝ g z :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) hfg)

lemma dbar_congr_of_eqOn {N : ℕ} (j : Fin N) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f g : (Fin N → ℂ) → ℂ} (hfg : EqOn f g U) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbar j f z = dbar j g z := by
  simp only [dbar, fderiv_eq_of_eqOn hU hfg hz]

lemma dbar_zero {N : ℕ} (j : Fin N) (z : Fin N → ℂ) :
    dbar j (0 : (Fin N → ℂ) → ℂ) z = 0 := by
  simp [dbar, fderiv_const]

lemma dbar_add {N : ℕ} (j : Fin N) {f g : (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar j (f + g) z = dbar j f z + dbar j g z := by
  simp only [dbar, fderiv_add hf hg, ContinuousLinearMap.add_apply]
  ring

lemma dbar_sub {N : ℕ} (j : Fin N) {f g : (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar j (f - g) z = dbar j f z - dbar j g z := by
  simp only [dbar, fderiv_sub hf hg, ContinuousLinearMap.sub_apply]
  ring

lemma dbar_neg {N : ℕ} (j : Fin N) (f : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) :
    dbar j (-f) z = -dbar j f z := by
  simp only [dbar, fderiv_neg, ContinuousLinearMap.neg_apply]
  ring

lemma dbar_const_mul {N : ℕ} (j : Fin N) (c : ℂ) {f : (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    dbar j (fun w => c * f w) z = c * dbar j f z := by
  have h2 : fderiv ℝ (fun w => c * f w) z = c • fderiv ℝ f z := by
    have hmul : HasFDerivAt (fun x : ℂ => c * x) (c • ContinuousLinearMap.id ℝ ℂ) (f z) := by
      simpa using (hasFDerivAt_id (f z)).const_mul c
    have hcomp : HasFDerivAt (fun w => c * f w) ((c • ContinuousLinearMap.id ℝ ℂ).comp (fderiv ℝ f z)) z :=
      hmul.comp z hf.hasFDerivAt
    rw [hcomp.fderiv]
    ext v
    simp
  simp only [dbar, h2, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma contDiffOn_fderiv_apply {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin N → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) (v : Fin N → ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn hfd

lemma contDiffOn_dbar {N : ℕ} (j : Fin N) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin N → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (dbar j f) U := by
  unfold dbar
  exact contDiffOn_const.mul ((contDiffOn_fderiv_apply hU hf (eR j)).add
    (contDiffOn_const.mul (contDiffOn_fderiv_apply hU hf (eI j))))

lemma fderiv_fderiv_apply_eq {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin N → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z : Fin N → ℂ} (hz : z ∈ U)
    (v w : Fin N → ℂ) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    exact (hfd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hc : HasFDerivAt (fun x => fderiv ℝ f x v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hdiff.hasFDerivAt
  rw [hc.fderiv]
  rfl

lemma dbar_comm {N : ℕ} (j k : Fin N) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin N → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbar j (dbar k f) z = dbar k (dbar j f) z := by
  have hsym : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hfd_apply : ∀ a b : Fin N → ℂ,
      fderiv ℝ (fun x => fderiv ℝ f x a) z b = fderiv ℝ (fderiv ℝ f) z b a :=
    fun a b => fderiv_fderiv_apply_eq hU hf hz a b
  have hdiff : ∀ a : Fin N → ℂ, DifferentiableAt ℝ (fun x => fderiv ℝ f x a) z := fun a =>
    ((contDiffOn_fderiv_apply hU hf a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hexpand : ∀ a b : Fin N,
      dbar a (dbar b f) z = ((2 : ℂ)⁻¹) * ((2 : ℂ)⁻¹) *
        (fderiv ℝ (fderiv ℝ f) z (eR a) (eR b) +
         Complex.I * fderiv ℝ (fderiv ℝ f) z (eR a) (eI b) +
         Complex.I * fderiv ℝ (fderiv ℝ f) z (eI a) (eR b) +
         Complex.I * (Complex.I * fderiv ℝ (fderiv ℝ f) z (eI a) (eI b))) := by
    intro a b
    have h1 : dbar b f = fun x => ((2 : ℂ)⁻¹) * (fderiv ℝ f x (eR b) + Complex.I * fderiv ℝ f x (eI b)) := rfl
    have hsum_diff : DifferentiableAt ℝ (fun x => fderiv ℝ f x (eR b) + Complex.I * fderiv ℝ f x (eI b)) z :=
      (hdiff (eR b)).add ((hdiff (eI b)).const_mul Complex.I)
    rw [h1, dbar_const_mul a ((2 : ℂ)⁻¹) hsum_diff]
    have hadd : dbar a (fun x => fderiv ℝ f x (eR b) + Complex.I * fderiv ℝ f x (eI b)) z =
        dbar a (fun x => fderiv ℝ f x (eR b)) z +
        Complex.I * dbar a (fun x => fderiv ℝ f x (eI b)) z := by
      have h_eq := dbar_add a (f := fun x => fderiv ℝ f x (eR b))
        (g := fun x => Complex.I * fderiv ℝ f x (eI b)) (hdiff (eR b)) ((hdiff (eI b)).const_mul Complex.I)
      have h_mul := dbar_const_mul a Complex.I (hdiff (eI b))
      exact h_eq.trans (by rw [h_mul])
    rw [hadd]
    simp only [dbar, hfd_apply]
    ring
  rw [hexpand j k, hexpand k j,
    hsym.eq (eR j) (eR k), hsym.eq (eR j) (eI k), hsym.eq (eI j) (eR k), hsym.eq (eI j) (eI k)]
  ring

lemma vec_decomp {N : ℕ} (v : Fin N → ℂ) :
    v = ∑ j : Fin N, ((v j).re • eR j + (v j).im • eI j) := by
  ext i
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eR, eI, Complex.real_smul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  exact (Complex.re_add_im (v i)).symm

lemma hasFDerivAt_complex_of_real_dbar {N : ℕ} {f : (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f z) (hd : ∀ j : Fin N, dbar j f z = 0) :
    HasFDerivAt f (∑ j : Fin N, (fderiv ℝ f z (eR j)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j) z := by
  let L : (Fin N → ℂ) →L[ℂ] ℂ :=
    ∑ j : Fin N, (fderiv ℝ f z (eR j)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j
  have hL_eq : L.restrictScalars ℝ = fderiv ℝ f z := by
    ext v
    conv_rhs => rw [vec_decomp v]
    rw [map_sum]
    change L v = _
    simp only [L, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul]
    have hdj : fderiv ℝ f z (eI j) = Complex.I * fderiv ℝ f z (eR j) := by
      have h0 := hd j
      unfold dbar at h0
      have h1 : fderiv ℝ f z (eR j) + Complex.I * fderiv ℝ f z (eI j) = 0 := by
        have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
        exact (mul_eq_zero.mp h0).resolve_left h2
      calc fderiv ℝ f z (eI j) = -(Complex.I * (Complex.I * fderiv ℝ f z (eI j))) := by
            rw [← mul_assoc, Complex.I_mul_I]; ring
        _ = -(Complex.I * (-fderiv ℝ f z (eR j))) := by
            have : Complex.I * fderiv ℝ f z (eI j) = -fderiv ℝ f z (eR j) := eq_neg_of_add_eq_zero_right h1
            rw [this]
        _ = Complex.I * fderiv ℝ f z (eR j) := by ring
    rw [hdj, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hr : HasFDerivAt f (L.restrictScalars ℝ) z := hL_eq ▸ hf.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO] at hr ⊢
  exact hr

lemma contDiffOn_complex_iff_dbar {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin N → ℂ) → ℂ} :
    ContDiffOn ℂ ∞ f U ↔ ContDiffOn ℝ ∞ f U ∧ ∀ j : Fin N, ∀ z ∈ U, dbar j f z = 0 := by
  constructor
  · intro hf
    refine ⟨hf.restrict_scalars ℝ, fun j z hz => ?_⟩
    have hcd : DifferentiableAt ℂ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hfr : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
      (hcd.hasFDerivAt.restrictScalars ℝ).fderiv
    have hI : fderiv ℝ f z (eI j) = Complex.I * fderiv ℝ f z (eR j) := by
      rw [hfr]
      change (fderiv ℂ f z) (eI j) = Complex.I * (fderiv ℂ f z) (eR j)
      have hsingle : eI j = Complex.I • eR j := by
        ext k; simp only [eI, eR, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases h : k = j <;> simp [h]
      rw [hsingle, map_smul, smul_eq_mul]
    simp only [dbar, hI]
    calc ((2 : ℂ)⁻¹) * (fderiv ℝ f z (eR j) + Complex.I * (Complex.I * fderiv ℝ f z (eR j)))
        = ((2 : ℂ)⁻¹) * ((1 + Complex.I * Complex.I) * fderiv ℝ f z (eR j)) := by ring
      _ = 0 := by rw [Complex.I_mul_I]; ring
  · rintro ⟨hf, hd⟩
    have hnat : ∀ (n : ℕ) (g : (Fin N → ℂ) → ℂ), ContDiffOn ℝ ∞ g U →
        (∀ j : Fin N, ∀ z ∈ U, dbar j g z = 0) → ContDiffOn ℂ n g U := by
      intro n
      induction n with
      | zero =>
        intro g hg _
        exact contDiffOn_zero.mpr hg.continuousOn
      | succ n ih =>
        intro g hg hgd
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
        have hdiff : DifferentiableOn ℂ g U := fun z hz =>
          (hasFDerivAt_complex_of_real_dbar
            ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
            (fun j => hgd j z hz)).differentiableAt.differentiableWithinAt
        refine ⟨hdiff, fun h => by simp at h, ?_⟩
        have hfd_eq : EqOn (fderiv ℂ g)
            (fun z => ∑ j : Fin N, (fderiv ℝ g z (eR j)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j) U := by
          intro z hz
          exact (hasFDerivAt_complex_of_real_dbar
            ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
            (fun j => hgd j z hz)).fderiv
        refine ContDiffOn.congr ?_ hfd_eq
        refine ContDiffOn.sum fun j _ => ?_
        have hgj : ContDiffOn ℂ n (fun z => fderiv ℝ g z (eR j)) U := by
          refine ih (fun z => fderiv ℝ g z (eR j)) (contDiffOn_fderiv_apply hU hg (eR j)) ?_
          intro k z hz
          have hsym : IsSymmSndFDerivAt ℝ g z :=
            (hg.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt
              (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
          have hdk0 : fderiv ℝ (dbar k g) z = 0 := by
            rw [fderiv_eq_of_eqOn hU (fun w hw => hgd k w hw) hz]
            exact fderiv_const_apply (0 : ℂ)
          have hdiff_k : ∀ a : Fin N → ℂ, DifferentiableAt ℝ (fun x => fderiv ℝ g x a) z := fun a =>
            ((contDiffOn_fderiv_apply hU hg a).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
          have hcomp : fderiv ℝ (dbar k g) z (eR j) =
              ((2 : ℂ)⁻¹) * (fderiv ℝ (fderiv ℝ g) z (eR j) (eR k) +
                Complex.I * fderiv ℝ (fderiv ℝ g) z (eR j) (eI k)) := by
            have h1 : dbar k g = fun x => ((2 : ℂ)⁻¹) * (fderiv ℝ g x (eR k) + Complex.I * fderiv ℝ g x (eI k)) := rfl
            rw [h1]
            have hmul1 : HasFDerivAt (fun x => ((2 : ℂ)⁻¹) * (fderiv ℝ g x (eR k) + Complex.I * fderiv ℝ g x (eI k)))
                (((2 : ℂ)⁻¹) • (fderiv ℝ (fun x => fderiv ℝ g x (eR k)) z +
                  Complex.I • fderiv ℝ (fun x => fderiv ℝ g x (eI k)) z)) z := by
              have ha := (hdiff_k (eR k)).hasFDerivAt
              have hb := (hdiff_k (eI k)).hasFDerivAt.const_mul Complex.I
              simpa [smul_eq_mul] using (ha.add hb).const_mul ((2 : ℂ)⁻¹)
            rw [hmul1.fderiv]
            simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
              fderiv_fderiv_apply_eq hU hg hz]
          have hd_eq : dbar k (fun x => fderiv ℝ g x (eR j)) z = fderiv ℝ (dbar k g) z (eR j) := by
            rw [hcomp]
            simp only [dbar, fderiv_fderiv_apply_eq hU hg hz,
              hsym.eq (eR k) (eR j), hsym.eq (eI k) (eR j)]
          rw [hd_eq, hdk0]
          simp
        exact hgj.smul contDiffOn_const
    exact contDiffOn_infty.mpr fun n => hnat n f hf hd

/-! Part A2: 1D Cauchy-Pompeiu formula via polar coordinates -/

def dbar1 (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  ((2 : ℂ)⁻¹) * (fderiv ℝ g w 1 + Complex.I * fderiv ℝ g w Complex.I)

lemma dbar1_eq_zero_outside {g : ℂ → ℂ} {R : ℝ} (hg : ∀ w : ℂ, R ≤ ‖w‖ → g w = 0)
    {w : ℂ} (hw : R < ‖w‖) : dbar1 g w = 0 := by
  have hU : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have heq : EqOn g (fun _ => 0) {z : ℂ | R < ‖z‖} := fun z hz => hg z (le_of_lt hz)
  have hfd : fderiv ℝ g w = fderiv ℝ (fun _ : ℂ => (0 : ℂ)) w :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hU.mem_nhds hw) heq)
  simp [dbar1, hfd]

lemma integrable_inv_norm_indicator_closedBall (R : ℝ) (hR : 0 ≤ R) :
    Integrable ((closedBall (0 : ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹)) volume := by
  have hmeas : AEStronglyMeasurable ((closedBall (0 : ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹)) volume :=
    (continuous_norm.measurable.inv.indicator measurableSet_closedBall).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hle : (∫⁻ p in Complex.polarCoord.target,
      ENNReal.ofReal p.1 • ‖(closedBall (0 : ℂ) R).indicator (fun w : ℂ => ‖w‖⁻¹)
        (Complex.polarCoord.symm p)‖ₑ) ≤
      ∫⁻ p in (Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi), (1 : ENNReal) := by
    have hsub : Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨⟨hr1, _⟩, hθ⟩
      exact ⟨hr1, hθ⟩
    rw [Complex.polarCoord_target,
        ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hp]
      have hr : 0 < p.1 := hp.1
      by_cases hleR : p.1 ≤ R
      · have hp' : p ∈ Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr, hleR⟩, hp.2⟩
        rw [Set.indicator_of_mem hp']
        have hmem : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]
          exact hleR
        rw [Set.indicator_of_mem hmem, Complex.norm_polarCoord_symm, abs_of_pos hr]
        rw [smul_eq_mul, Real.enorm_eq_ofReal (inv_nonneg.mpr hr.le), ← ENNReal.ofReal_mul hr.le,
          mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      · have hnotmem : Complex.polarCoord.symm p ∉ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]
          exact hleR
        rw [Set.indicator_of_notMem hnotmem]
        simp
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  exact lt_of_le_of_lt hle (by
    rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

lemma integrable_continuous_div_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ w : ℂ, R < ‖w‖ → f w = 0) :
    Integrable (fun w : ℂ => (w⁻¹ : ℂ) • f w) volume := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hf.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  refine ((integrable_inv_norm_indicator_closedBall R hR).const_mul (max M 0)).mono'
    ((continuous_id.measurable.inv.aestronglyMeasurable).smul hf.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ closedBall (0 : ℂ) R
  · rw [Set.indicator_of_mem hw, norm_smul, norm_inv]
    have hle : ‖f w‖ ≤ max M 0 := le_trans (hM w hw) (le_max_left M 0)
    calc ‖w‖⁻¹ * ‖f w‖ ≤ ‖w‖⁻¹ * max M 0 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg w))
      _ = max M 0 * ‖w‖⁻¹ := mul_comm _ _
  · have hlt : R < ‖w‖ := by
      rw [mem_closedBall_zero_iff] at hw
      exact lt_of_not_ge hw
    rw [hsupp w hlt, smul_zero, norm_zero, Set.indicator_of_notMem hw, mul_zero]

lemma cauchy_pompeiu_one {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp₀ : ∀ w : ℂ, R₀ ≤ ‖w‖ → g w = 0) :
    (-(Real.pi : ℂ)⁻¹) * ∫ w : ℂ, dbar1 g w / w = g 0 := by
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by linarith
  have hsupp : ∀ w : ℂ, R ≤ ‖w‖ → g w = 0 := fun w hw => hsupp₀ w (by linarith)
  have hsupp_dbar : ∀ w : ℂ, R ≤ ‖w‖ → dbar1 g w = 0 := fun w hw =>
    dbar1_eq_zero_outside hsupp₀ (by linarith)
  have hcont_fd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hcont_dbar : Continuous (dbar1 g) := by
    unfold dbar1
    exact continuous_const.mul
      (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp hcont_fd).add
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.comp hcont_fd)))
  have hdiff : ∀ w : ℂ, DifferentiableAt ℝ g w := fun w =>
    (hg.contDiffAt).differentiableAt (by simp)
  -- Express polar integrand h(r, θ) = r • (dbar1 g (r e^{iθ}) / (r e^{iθ}))
  let u : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
  let hu_conj : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I
  have hu_mul : ∀ θ : ℝ, u θ * hu_conj θ = 1 := fun θ => by
    simp only [u, hu_conj]
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    calc ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) *
          ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)
        = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
      _ = 1 := hcs
  have hu_ne : ∀ θ : ℝ, u θ ≠ 0 := fun θ h => by
    have := hu_mul θ; rw [h, zero_mul] at this; exact zero_ne_one this
  let h : ℝ × ℝ → ℂ := fun p => p.1 • (dbar1 g (Complex.polarCoord.symm p) / Complex.polarCoord.symm p)
  have hh_eq : ∀ p : ℝ × ℝ, 0 < p.1 → h p = hu_conj p.2 * dbar1 g (p.1 * u p.2) := by
    intro ⟨r, θ⟩ hr
    simp only [h, Complex.polarCoord_symm_apply, u, Complex.real_smul]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hu_inv : (u θ)⁻¹ = hu_conj θ :=
      inv_eq_of_mul_eq_one_right (hu_mul θ)
    calc (r : ℂ) * (dbar1 g ((r : ℂ) * u θ) / ((r : ℂ) * u θ))
        = (r : ℂ) * (dbar1 g ((r : ℂ) * u θ) * ((r : ℂ)⁻¹ * (u θ)⁻¹)) := by rw [div_eq_mul_inv, mul_inv]
      _ = ((r : ℂ) * (r : ℂ)⁻¹) * (u θ)⁻¹ * dbar1 g ((r : ℂ) * u θ) := by ring
      _ = hu_conj θ * dbar1 g ((r : ℂ) * u θ) := by rw [mul_inv_cancel₀ hrC, one_mul, hu_inv]
  -- Derivatives along r and θ
  let dr : ℝ × ℝ → ℂ := fun p => fderiv ℝ g (p.1 * u p.2) (u p.2)
  let dθ : ℝ × ℝ → ℂ := fun p => fderiv ℝ g (p.1 * u p.2) ((p.1 : ℂ) * (-(Real.sin p.2 : ℂ) + (Real.cos p.2 : ℂ) * Complex.I))
  have hh_decomp : ∀ p : ℝ × ℝ, 0 < p.1 →
      h p = ((2 : ℂ)⁻¹) * dr p + ((2 : ℂ)⁻¹) * Complex.I * ((p.1 : ℂ)⁻¹) * dθ p := by
    intro ⟨r, θ⟩ hr
    rw [hh_eq (r, θ) hr]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hru : u θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
      simp [u, Complex.real_smul]
    have hdu : (r : ℂ) * (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I) =
        (-r * Real.sin θ) • (1 : ℂ) + (r * Real.cos θ) • Complex.I := by
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    set A : ℂ := fderiv ℝ g ((r : ℂ) * u θ) 1
    set B : ℂ := fderiv ℝ g ((r : ℂ) * u θ) Complex.I
    have hdr_val : dr (r, θ) = (Real.cos θ : ℂ) * A + (Real.sin θ : ℂ) * B := by
      change fderiv ℝ g ((r : ℂ) * u θ) (u θ) = _
      conv_lhs => arg 2; rw [hru]
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hdθ_val : dθ (r, θ) = -((r : ℂ) * (Real.sin θ : ℂ)) * A + (r : ℂ) * (Real.cos θ : ℂ) * B := by
      change fderiv ℝ g ((r : ℂ) * u θ) ((r : ℂ) * (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I)) = _
      rw [hdu, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, A, B]
      ring
    rw [hdr_val, hdθ_val]
    have hdb_val : dbar1 g ((r : ℂ) * u θ) = ((2 : ℂ)⁻¹) * (A + Complex.I * B) := rfl
    rw [hdb_val]
    have h1 : ((2 : ℂ)⁻¹) * Complex.I * ((r : ℂ)⁻¹) *
        (-((r : ℂ) * (Real.sin θ : ℂ)) * A + (r : ℂ) * (Real.cos θ : ℂ) * B) =
        ((2 : ℂ)⁻¹) * (-((Real.sin θ : ℂ) * Complex.I) * A + (Real.cos θ : ℂ) * Complex.I * B) := by
      have hrr : (r : ℂ)⁻¹ * (r : ℂ) = 1 := inv_mul_cancel₀ hrC
      calc ((2 : ℂ)⁻¹) * Complex.I * ((r : ℂ)⁻¹) *
            (-((r : ℂ) * (Real.sin θ : ℂ)) * A + (r : ℂ) * (Real.cos θ : ℂ) * B)
          = ((2 : ℂ)⁻¹) * (-(((r : ℂ)⁻¹ * (r : ℂ)) * ((Real.sin θ : ℂ) * Complex.I)) * A +
              ((r : ℂ)⁻¹ * (r : ℂ)) * ((Real.cos θ : ℂ) * Complex.I) * B) := by ring
        _ = _ := by rw [hrr, one_mul, one_mul]
    rw [h1]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [hu_conj]
    calc ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) * (((2 : ℂ)⁻¹) * (A + Complex.I * B))
        = ((2 : ℂ)⁻¹) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) * A +
            ((Real.cos θ : ℂ) * Complex.I - (Real.sin θ : ℂ) * (Complex.I * Complex.I)) * B) := by ring
      _ = ((2 : ℂ)⁻¹) * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) * A +
            ((Real.cos θ : ℂ) * Complex.I + (Real.sin θ : ℂ)) * B) := by rw [hI2]; ring
      _ = _ := by ring
  have hasDeriv_r : ∀ (θ : ℝ) (r : ℝ), HasDerivAt (fun t : ℝ => g ((t : ℂ) * u θ)) (dr (r, θ)) r := by
    intro θ r
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * u θ) (u θ) r := by
      have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (u θ)
      simpa using this
    exact (hdiff ((r : ℂ) * u θ)).hasFDerivAt.comp_hasDerivAt r h1
  have hasDeriv_θ : ∀ (r : ℝ) (θ : ℝ),
      HasDerivAt (fun t : ℝ => g ((r : ℂ) * u t)) (dθ (r, θ)) θ := by
    intro r θ
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.ofRealCLM (Real.cos t))
          (Complex.ofRealCLM (-Real.sin θ)) θ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
      simpa using h1
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ) * Complex.I) ((Real.cos θ : ℂ) * Complex.I) θ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.ofRealCLM (Real.sin t))
          (Complex.ofRealCLM (Real.cos θ)) θ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
      simpa using h1.mul_const Complex.I
    have hu' : HasDerivAt u (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I) θ := hcos.add hsin
    have hru' : HasDerivAt (fun t : ℝ => (r : ℂ) * u t)
        ((r : ℂ) * (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * Complex.I)) θ := hu'.const_mul (r : ℂ)
    exact (hdiff ((r : ℂ) * u θ)).hasFDerivAt.comp_hasDerivAt θ hru'
  -- Step 1: Evaluate rectangle integral for 0 < ε < R
  have hrect : ∀ ε : ℝ, 0 < ε → ε < R →
      ∫ p in (Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi), h p =
        -((2 : ℂ)⁻¹) * ∫ θ in Ioo (-Real.pi) Real.pi, g ((ε : ℂ) * u θ) := by
    intro ε hε hεR
    let S := Ioo ε R ×ˢ Ioo (-Real.pi) Real.pi
    have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have hcont_dr : Continuous dr := by
      unfold dr
      have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * u p.2) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
            ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const))
      have h2 : Continuous (fun p : ℝ × ℝ => u p.2) :=
        (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const)
      exact (isBoundedBilinearMap_apply.continuous).comp ((hcont_fd.comp h1).prodMk h2)
    have hcont_dθ : Continuous dθ := by
      unfold dθ
      have h1 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * u p.2) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
            ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const))
      have h2 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * (-(Real.sin p.2 : ℂ) + (Real.cos p.2 : ℂ) * Complex.I)) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul
          (((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).neg).add
            ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).mul continuous_const))
      exact (isBoundedBilinearMap_apply.continuous).comp ((hcont_fd.comp h1).prodMk h2)
    let K := Icc ε R ×ˢ Icc (-Real.pi) Real.pi
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hSK : S ⊆ K := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hint1 : IntegrableOn (fun p : ℝ × ℝ => ((2 : ℂ)⁻¹) * dr p) S volume := by
      refine (ContinuousOn.integrableOn_compact hK_comp ?_).mono_set hSK
      exact (continuous_const.mul hcont_dr).continuousOn
    have hint2 : IntegrableOn (fun p : ℝ × ℝ => ((2 : ℂ)⁻¹) * Complex.I * ((p.1 : ℂ)⁻¹) * dθ p) S volume := by
      refine (ContinuousOn.integrableOn_compact hK_comp ?_).mono_set hSK
      refine (((continuous_const.continuousOn.mul ?_).mul hcont_dθ.continuousOn))
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp continuous_fst).continuousOn ?_
      rintro ⟨r, θ⟩ ⟨⟨hr, _⟩, _⟩
      exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hε hr).ne'
    have heq_S : ∫ p in S, h p =
        (∫ p in S, ((2 : ℂ)⁻¹) * dr p) +
        (∫ p in S, ((2 : ℂ)⁻¹) * Complex.I * ((p.1 : ℂ)⁻¹) * dθ p) := by
      rw [← integral_add hint1 hint2]
      exact setIntegral_congr_fun hS_meas fun p hp => hh_decomp p (lt_trans hε hp.1.1)
    rw [heq_S]
    -- Second integral vanishes by FTC in θ
    have hI2_zero : (∫ p in S, ((2 : ℂ)⁻¹) * Complex.I * ((p.1 : ℂ)⁻¹) * dθ p) = 0 := by
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r _ => ?_
      have hconst : ∫ θ in Ioo (-Real.pi) Real.pi,
          ((2 : ℂ)⁻¹) * Complex.I * ((r : ℂ)⁻¹) * dθ (r, θ) =
          (((2 : ℂ)⁻¹) * Complex.I * ((r : ℂ)⁻¹)) * ∫ θ in Ioo (-Real.pi) Real.pi, dθ (r, θ) :=
        integral_const_mul _ _
      rw [hconst]
      have hinner : ∫ θ in Ioo (-Real.pi) Real.pi, dθ (r, θ) = 0 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo' (by simp),
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := -Real.pi) (b := Real.pi)
          (f := fun θ => g ((r : ℂ) * u θ)) (f' := fun θ => dθ (r, θ))
          (fun θ _ => hasDeriv_θ r θ)
          ((hcont_dθ.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        rw [hftc]
        have hu_pi : u Real.pi = u (-Real.pi) := by
          simp [u, Real.cos_neg, Real.sin_pi, Real.sin_neg]
        rw [hu_pi, sub_self]
      rw [hinner, mul_zero]
    -- First integral gives -(1/2) ∫ g(ε u θ) by Fubini + FTC in r
    have hI1 : (∫ p in S, ((2 : ℂ)⁻¹) * dr p) =
        -((2 : ℂ)⁻¹) * ∫ θ in Ioo (-Real.pi) Real.pi, g ((ε : ℂ) * u θ) := by
      have hint1_swap : IntegrableOn (fun p : ℝ × ℝ => ((2 : ℂ)⁻¹) * dr p.swap)
          (Ioo (-Real.pi) Real.pi ×ˢ Ioo ε R) volume := by
        refine (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        exact (continuous_const.mul (hcont_dr.comp continuous_swap)).continuousOn
      rw [Measure.volume_eq_prod, ← setIntegral_prod_swap,
        setIntegral_prod _ hint1_swap]
      have hinner : ∀ θ : ℝ, ∫ r in Ioo ε R, ((2 : ℂ)⁻¹) * dr (r, θ) = -((2 : ℂ)⁻¹) * g ((ε : ℂ) * u θ) := by
        intro θ
        rw [integral_const_mul]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo' (by simp),
          ← intervalIntegral.integral_of_le hεR.le]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := ε) (b := R)
          (f := fun r => g ((r : ℂ) * u θ)) (f' := fun r => dr (r, θ))
          (fun r _ => hasDeriv_r θ r)
          ((hcont_dr.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
        rw [hftc]
        have hgR : g ((R : ℂ) * u θ) = 0 := by
          apply hsupp
          have : (R : ℂ) * u θ = Complex.polarCoord.symm (R, θ) := by
            rw [Complex.polarCoord_symm_apply]
          rw [this, Complex.norm_polarCoord_symm, abs_of_pos hR]
        rw [hgR, zero_sub]
        ring
      dsimp only [Prod.swap]
      simp_rw [hinner]
      rw [integral_const_mul]
    rw [hI1, hI2_zero, add_zero]
  -- Step 2: Take ε_n = R / (n + 2) → 0⁺
  let ε : ℕ → ℝ := fun n => R / (n + 2 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n => div_pos hR (by positivity)
  have hε_lt : ∀ n, ε n < R := fun n => by
    have h1 : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_lt_self hR h1
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- LHS limit: ∫ p in polarCoord.target, h p
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont_dbar.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi
  have hB_meas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have htarget_eq_B : ∫ p in Complex.polarCoord.target, h p = ∫ p in B, h p := by
    rw [Complex.polarCoord_target, ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
        ← integral_indicator hB_meas]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hp]
      by_cases hpR : p.1 < R
      · have hpB : p ∈ B := ⟨⟨hp.1, hpR⟩, hp.2⟩
        rw [Set.indicator_of_mem hpB]
      · have hpB : p ∉ B := fun hB => hpR hB.1.2
        rw [Set.indicator_of_notMem hpB]
        have hnorm : R ≤ ‖Complex.polarCoord.symm p‖ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]; exact le_of_not_gt hpR
        dsimp only [h]
        rw [hsupp_dbar (Complex.polarCoord.symm p) hnorm, zero_div, smul_zero]
    · have hpB : p ∉ B := fun hB => hp ⟨hB.1.1, hB.2⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpB]
  -- Wait: use Ioc 0 R instead of Ioo 0 R, or just ae_eq_set!
  -- Actually let's use tendsto_integral_filter_of_dominated_convergence on B directly!
  have hLHS : Tendsto (fun n => ∫ p in (Ioo (ε n) R ×ˢ Ioo (-Real.pi) Real.pi), h p)
      atTop (𝓝 (∫ p in B, h p)) := by
    let F : ℕ → ℝ × ℝ → ℂ := fun n => (Ioo (ε n) R ×ˢ Ioo (-Real.pi) Real.pi).indicator h
    have hF_eq : ∀ n, ∫ p in (Ioo (ε n) R ×ˢ Ioo (-Real.pi) Real.pi), h p = ∫ p in B, F n p := fun n => by
      rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
          ← integral_indicator hB_meas, Set.indicator_indicator,
          Set.inter_eq_self_of_subset_right (Set.prod_mono (Ioo_subset_Ioo (hε_pos n).le le_rfl) Subset.rfl)]
    simp_rw [hF_eq]
    have hcont_h_on_B : ContinuousOn h B := by
      have h1 : Continuous (fun p : ℝ × ℝ => hu_conj p.2 * dbar1 g ((p.1 : ℂ) * u p.2)) := by
        have hc1 : Continuous (fun p : ℝ × ℝ => hu_conj p.2) :=
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).sub
            ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const)
        have hc2 : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * u p.2) :=
          (Complex.continuous_ofReal.comp continuous_fst).mul
            ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
              ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul continuous_const))
        exact hc1.mul (hcont_dbar.comp hc2)
      exact h1.continuousOn.congr fun p hp => hh_eq p hp.1.1
    refine tendsto_integral_of_dominated_convergence (fun _ => max M 0) ?_ ?_ ?_ ?_
    · intro n
      exact (hcont_h_on_B.aestronglyMeasurable hB_meas).indicator (measurableSet_Ioo.prod measurableSet_Ioo)
    · exact integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    · intro n
      refine (ae_restrict_mem hB_meas).mono fun p hp => ?_
      by_cases hp' : p ∈ Ioo (ε n) R ×ˢ Ioo (-Real.pi) Real.pi
      · dsimp only [F]
        rw [Set.indicator_of_mem hp', hh_eq p hp.1.1, norm_mul]
        have hnorm_u : ‖hu_conj p.2‖ = 1 := by
          have h1 : hu_conj p.2 = Complex.polarCoord.symm (1, -p.2) := by
            rw [Complex.polarCoord_symm_apply]
            simp [hu_conj, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
          rw [h1, Complex.norm_polarCoord_symm]
          simp
        rw [hnorm_u, one_mul]
        have hmem : (p.1 : ℂ) * u p.2 ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff]
          have : (p.1 : ℂ) * u p.2 = Complex.polarCoord.symm p := by
            rw [Complex.polarCoord_symm_apply]
          rw [this, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
          exact hp.1.2.le
        exact le_trans (hM _ hmem) (le_max_left M 0)
      · dsimp only [F]
        rw [Set.indicator_of_notMem hp', norm_zero]; exact hM0
    · refine (ae_restrict_mem hB_meas).mono fun p hp => ?_
      have hev : ∀ᶠ n in atTop, F n p = h p := by
        have hlt : ∀ᶠ n in atTop, ε n < p.1 := hε_tendsto.eventually (gt_mem_nhds hp.1.1)
        exact hlt.mono fun n hn =>
          Set.indicator_of_mem (s := Ioo (ε n) R ×ˢ Ioo (-Real.pi) Real.pi) ⟨⟨hn, hp.1.2⟩, hp.2⟩ h
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  -- RHS limit: -π * g 0
  have hRHS : Tendsto (fun n => -((2 : ℂ)⁻¹) * ∫ θ in Ioo (-Real.pi) Real.pi, g ((ε n : ℂ) * u θ))
      atTop (𝓝 (-(Real.pi : ℂ) * g 0)) := by
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hMg0 : 0 ≤ max Mg 0 := le_max_right Mg 0
    have hlim : Tendsto (fun n => ∫ θ in Ioo (-Real.pi) Real.pi, g ((ε n : ℂ) * u θ))
        atTop (𝓝 (∫ _ in Ioo (-Real.pi) Real.pi, g 0)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => max Mg 0) ?_ ?_ ?_ ?_
      · intro n
        exact (hg.continuous.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp Real.continuous_cos).add
            ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)))).aestronglyMeasurable
      · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      · intro n
        refine ae_of_all _ fun θ => ?_
        have hmem : (ε n : ℂ) * u θ ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff]
          have : (ε n : ℂ) * u θ = Complex.polarCoord.symm (ε n, θ) := by
            rw [Complex.polarCoord_symm_apply]
          rw [this, Complex.norm_polarCoord_symm, abs_of_pos (hε_pos n)]
          exact (hε_lt n).le
        exact le_trans (hMg _ hmem) (le_max_left Mg 0)
      · refine ae_of_all _ fun θ => ?_
        have ht : Tendsto (fun n => (ε n : ℂ) * u θ) atTop (𝓝 ((0 : ℂ) * u θ)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_tendsto).mul tendsto_const_nhds
        rw [zero_mul] at ht
        exact hg.continuous.continuousAt.tendsto.comp ht
    have hval : ∫ _ in Ioo (-Real.pi) Real.pi, g 0 = (2 * Real.pi : ℂ) * g 0 := by
      rw [setIntegral_const, Complex.real_smul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      push_cast
      ring
    rw [hval] at hlim
    have := hlim.const_mul (-((2 : ℂ)⁻¹))
    convert this using 1
    ring
  have hB_eq : ∫ p in B, h p = -(Real.pi : ℂ) * g 0 := by
    have hLHS' : Tendsto (fun n => -((2 : ℂ)⁻¹) * ∫ θ in Ioo (-Real.pi) Real.pi, g ((ε n : ℂ) * u θ))
        atTop (𝓝 (∫ p in B, h p)) :=
      hLHS.congr fun n => hrect (ε n) (hε_pos n) (hε_lt n)
    exact tendsto_nhds_unique hLHS' hRHS
  have hmain : ∫ w : ℂ, dbar1 g w / w = -(Real.pi : ℂ) * g 0 := by
    rw [← Complex.integral_comp_polarCoord_symm]
    exact htarget_eq_B.trans hB_eq
  rw [hmain]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hpi]

/-! Part A3: Parametric Cauchy-Pompeiu convolution -/

def cauchyConv {N : ℕ} (m : Fin N) (G : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : ℂ :=
  (-(Real.pi : ℂ)⁻¹) * ∫ w : ℂ, G (z + Pi.single m w) / w

lemma opNorm_complex_smul_le {N : ℕ} (c : ℂ) (L : (Fin N → ℂ) →L[ℝ] ℂ) :
    ‖c • L‖ ≤ ‖c‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (c • L) (mul_nonneg (norm_nonneg c) (norm_nonneg L)) fun v => ?_
  have h1 : (c • L) v = c * L v := rfl
  rw [h1, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg c)

lemma fderiv_supp_outside {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)} (hPm_open : IsOpen Pm)
    {G : (Fin N → ℂ) → ℂ} {R : ℝ} (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0)
    {x : Fin N → ℂ} (hx : x ∈ Pm) (hxm : R < ‖x m‖) :
    fderiv ℝ G x = 0 := by
  have hopen : IsOpen {y : Fin N → ℂ | y ∈ Pm ∧ R < ‖y m‖} :=
    hPm_open.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply m)))
  rw [fderiv_eq_of_eqOn hopen (fun y hy => hG_supp y hy.1 hy.2.le) ⟨hx, hxm⟩]
  exact fderiv_const_apply (0 : ℂ)

lemma norm_coord_add_single_ge {N : ℕ} (m : Fin N) (z : Fin N → ℂ) (w : ℂ) :
    ‖w‖ - ‖z m‖ ≤ ‖(z + Pi.single m w : Fin N → ℂ) m‖ := by
  have hsum : (z + Pi.single m w : Fin N → ℂ) m = z m + w := by simp
  rw [hsum]
  have := norm_add_le (z m + w) (-z m)
  simp only [add_neg_cancel_comm, norm_neg] at this
  linarith

lemma hasFDerivAt_cauchyConv_integral {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)}
    (hPm_open : IsOpen Pm) (hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm)
    {G : (Fin N → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G Pm)
    {R : ℝ} (hR : 0 < R) (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0)
    {z₀ : Fin N → ℂ} (hz₀ : z₀ ∈ Pm) :
    HasFDerivAt (fun z => ∫ w : ℂ, G (z + Pi.single m w) / w)
      (∫ w : ℂ, (w⁻¹ : ℂ) • fderiv ℝ G (z₀ + Pi.single m w)) z₀ := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hPm_open z₀ hz₀
  let s : Set (Fin N → ℂ) := closedBall z₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ (half_pos hδpos)
  have hs_sub : s ⊆ Pm := fun z hz => hball (lt_of_le_of_lt hz (half_lt_self hδpos))
  let Rw : ℝ := R + ‖z₀ m‖ + δ / 2 + 1
  have hRw_pos : 0 < Rw := by positivity
  have hzm_bound : ∀ z ∈ s, ‖z m‖ ≤ ‖z₀ m‖ + δ / 2 := fun z hz => by
    have h1 : ‖z m - z₀ m‖ ≤ δ / 2 :=
      le_trans (norm_le_pi_norm (z - z₀) m) (mem_closedBall_iff_norm.mp hz)
    have := norm_add_le (z m - z₀ m) (z₀ m)
    simp only [sub_add_cancel] at this
    linarith
  have hzero_outside : ∀ z ∈ s, ∀ w : ℂ, Rw - 1 ≤ ‖w‖ → G (z + Pi.single m w) = 0 := fun z hz w hw =>
    hG_supp _ (hPm_inv z (hs_sub hz) w) (by
      have h1 := norm_coord_add_single_ge m z w
      have h2 := hzm_bound z hz
      dsimp only [Rw] at hw; linarith)
  have hfderiv_zero_outside : ∀ z ∈ s, ∀ w : ℂ, Rw ≤ ‖w‖ → fderiv ℝ G (z + Pi.single m w) = 0 := fun z hz w hw =>
    fderiv_supp_outside m hPm_open hG_supp (hPm_inv z (hs_sub hz) w) (by
      have h1 := norm_coord_add_single_ge m z w
      have h2 := hzm_bound z hz
      dsimp only [Rw] at hw; linarith)
  have hfd_cont : ContinuousOn (fderiv ℝ G) Pm :=
    (hG.fderiv_of_isOpen hPm_open (m := ∞) (by simp)).continuousOn
  have hsingle_cont : Continuous (fun w : ℂ => Pi.single (M := fun _ : Fin N => ℂ) m w) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m).continuous
  let K : Set ((Fin N → ℂ) × ℂ) := s ×ˢ closedBall (0 : ℂ) Rw
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ (δ / 2)).prod (isCompact_closedBall 0 Rw)
  have hK_cont : ContinuousOn (fun p : (Fin N → ℂ) × ℂ => fderiv ℝ G (p.1 + Pi.single m p.2)) K :=
    hfd_cont.comp (continuous_fst.add (hsingle_cont.comp continuous_snd)).continuousOn
      (fun p hp => hPm_inv p.1 (hs_sub hp.1) p.2)
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  let bound : ℂ → ℝ := fun w => max M 0 * (closedBall (0 : ℂ) Rw).indicator (fun w : ℂ => ‖w‖⁻¹) w
  have hbound_int : Integrable bound volume :=
    (integrable_inv_norm_indicator_closedBall Rw hRw_pos.le).const_mul (max M 0)
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (fun w : ℂ => G (z + Pi.single m w) / w) volume :=
    Filter.eventually_of_mem hs_nhds fun z hz =>
      ((hG.continuousOn.comp_continuous (continuous_const.add hsingle_cont)
        (fun w => hPm_inv z (hs_sub hz) w)).measurable.div measurable_id).aestronglyMeasurable
  have hF_int : Integrable (fun w : ℂ => G (z₀ + Pi.single m w) / w) volume := by
    have hc : Continuous (fun w : ℂ => G (z₀ + Pi.single m w)) :=
      hG.continuousOn.comp_continuous (continuous_const.add hsingle_cont) (fun w => hPm_inv z₀ hz₀ w)
    have hint := integrable_continuous_div_of_support hc hRw_pos.le (fun w hw =>
      hzero_outside z₀ (mem_closedBall_self (half_pos hδpos).le) w (by linarith))
    simpa [div_eq_inv_mul, smul_eq_mul] using hint
  have hF'_meas : AEStronglyMeasurable (fun w : ℂ => (w⁻¹ : ℂ) • fderiv ℝ G (z₀ + Pi.single m w)) volume :=
    (continuous_id.measurable.inv.aestronglyMeasurable).smul
      (hfd_cont.comp_continuous (continuous_const.add hsingle_cont)
        (fun w => hPm_inv z₀ hz₀ w)).aestronglyMeasurable
  have h_bound : ∀ᵐ w ∂volume, ∀ z ∈ s, ‖(w⁻¹ : ℂ) • fderiv ℝ G (z + Pi.single m w)‖ ≤ bound w := by
    refine ae_of_all _ fun w z hz => ?_
    by_cases hw : w ∈ closedBall (0 : ℂ) Rw
    · dsimp only [bound]
      rw [Set.indicator_of_mem hw]
      have hle : ‖fderiv ℝ G (z + Pi.single m w)‖ ≤ max M 0 :=
        le_trans (hM (z, w) ⟨hz, hw⟩) (le_max_left M 0)
      have h1 : ‖(w⁻¹ : ℂ) • fderiv ℝ G (z + Pi.single m w)‖ ≤ ‖w‖⁻¹ * ‖fderiv ℝ G (z + Pi.single m w)‖ := by
        have := opNorm_complex_smul_le (w⁻¹ : ℂ) (fderiv ℝ G (z + Pi.single m w))
        rwa [norm_inv] at this
      exact le_trans h1 (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (norm_nonneg w)))
    · have hgt : Rw ≤ ‖w‖ := le_of_not_ge (by rwa [mem_closedBall_zero_iff] at hw)
      dsimp only [bound]
      rw [Set.indicator_of_notMem hw, mul_zero, hfderiv_zero_outside z hz w hgt]
      have h0 : (w⁻¹ : ℂ) • (0 : (Fin N → ℂ) →L[ℝ] ℂ) = 0 := by ext v; simp
      rw [h0, norm_zero]
  have h_diff : ∀ᵐ w ∂volume, ∀ z ∈ s,
      HasFDerivAt (fun x => G (x + Pi.single m w) / w)
        ((w⁻¹ : ℂ) • fderiv ℝ G (z + Pi.single m w)) z := by
    refine ae_of_all _ fun w z hz => ?_
    have hGd : HasFDerivAt G (fderiv ℝ G (z + Pi.single m w)) (z + Pi.single m w) :=
      ((hG.contDiffAt (hPm_open.mem_nhds (hPm_inv z (hs_sub hz) w))).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (fun x => G (x + Pi.single m w)) (fderiv ℝ G (z + Pi.single m w)) z := by
      have h1 := hGd.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (Pi.single (M := fun _ : Fin N => ℂ) m w))
      simpa [Function.comp_def] using h1
    have hmul : HasFDerivAt (fun x => (w⁻¹ : ℂ) * G (x + Pi.single m w))
        ((w⁻¹ : ℂ) • fderiv ℝ G (z + Pi.single m w)) z :=
      hcomp.const_mul (w⁻¹ : ℂ)
    simpa [div_eq_inv_mul] using hmul
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff

lemma fderiv_cauchyConv_apply {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)}
    (hPm_open : IsOpen Pm) (hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm)
    {G : (Fin N → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G Pm)
    {R : ℝ} (hR : 0 < R) (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0)
    {z₀ : Fin N → ℂ} (hz₀ : z₀ ∈ Pm) (v : Fin N → ℂ) :
    fderiv ℝ (cauchyConv m G) z₀ v = cauchyConv m (fun z => fderiv ℝ G z v) z₀ := by
  have hI := hasFDerivAt_cauchyConv_integral m hPm_open hPm_inv hG hR hG_supp hz₀
  have hC : HasFDerivAt (cauchyConv m G)
      ((-(Real.pi : ℂ)⁻¹) • ∫ w : ℂ, (w⁻¹ : ℂ) • fderiv ℝ G (z₀ + Pi.single m w)) z₀ :=
    hI.const_mul (-(Real.pi : ℂ)⁻¹)
  rw [hC.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  unfold cauchyConv
  congr 1
  have hint : Integrable (fun w : ℂ => (w⁻¹ : ℂ) • fderiv ℝ G (z₀ + Pi.single m w)) volume := by
    have hadd : Continuous (fun w : ℂ => z₀ + Pi.single m w) :=
      continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m).continuous
    have hfd_cont : Continuous (fun w : ℂ => fderiv ℝ G (z₀ + Pi.single m w)) :=
      (hG.fderiv_of_isOpen hPm_open (m := ∞) (by simp)).continuousOn.comp_continuous hadd (fun w => hPm_inv z₀ hz₀ w)
    refine integrable_continuous_div_of_support hfd_cont (by positivity : 0 ≤ R + ‖z₀ m‖ + 1) ?_
    intro w hw
    have hopen : IsOpen {x : Fin N → ℂ | x ∈ Pm ∧ R < ‖x m‖} :=
      hPm_open.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply m)))
    have hmem : z₀ + Pi.single m w ∈ {x : Fin N → ℂ | x ∈ Pm ∧ R < ‖x m‖} := by
      refine ⟨hPm_inv z₀ hz₀ w, ?_⟩
      have hsum : (z₀ + Pi.single m w : Fin N → ℂ) m = z₀ m + w := by simp
      rw [hsum]
      have htri2 : ‖w‖ - ‖z₀ m‖ ≤ ‖z₀ m + w‖ := by
        have := norm_add_le (z₀ m + w) (-z₀ m)
        simp only [add_neg_cancel_comm, norm_neg] at this
        linarith
      linarith
    rw [fderiv_eq_of_eqOn hopen (fun x hx => hG_supp x hx.1 hx.2.le) hmem]
    exact fderiv_const_apply (0 : ℂ)
  rw [ContinuousLinearMap.integral_apply hint v]
  congr 1
  ext w
  simp [div_eq_inv_mul, smul_eq_mul]

lemma fderiv_apply_supp {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)} (hPm_open : IsOpen Pm)
    {H : (Fin N → ℂ) → ℂ} {R : ℝ} (hH_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → H z = 0) (v : Fin N → ℂ) :
    ∀ z ∈ Pm, R + 1 ≤ ‖z m‖ → fderiv ℝ H z v = 0 := by
  intro z hz hzm
  have hopen : IsOpen {x : Fin N → ℂ | x ∈ Pm ∧ R < ‖x m‖} :=
    hPm_open.inter (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply m)))
  have hmem : z ∈ {x : Fin N → ℂ | x ∈ Pm ∧ R < ‖x m‖} := ⟨hz, by linarith⟩
  rw [fderiv_eq_of_eqOn hopen (fun x hx => hH_supp x hx.1 hx.2.le) hmem, fderiv_const_apply]
  rfl

lemma contDiffOn_cauchyConv {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)}
    (hPm_open : IsOpen Pm) (hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm)
    {G : (Fin N → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G Pm)
    {R : ℝ} (hR : 0 < R) (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0) :
    ContDiffOn ℝ ∞ (cauchyConv m G) Pm := by
  have hnat : ∀ (n : ℕ) (H : (Fin N → ℂ) → ℂ) (R' : ℝ), 0 < R' → ContDiffOn ℝ ∞ H Pm →
      (∀ z ∈ Pm, R' ≤ ‖z m‖ → H z = 0) → ContDiffOn ℝ n (cauchyConv m H) Pm := by
    intro n
    induction n with
    | zero =>
      intro H R' hR' hH hH_supp
      rw [Nat.cast_zero, contDiffOn_zero]
      intro z hz
      exact ((hasFDerivAt_cauchyConv_integral m hPm_open hPm_inv hH hR' hH_supp hz).continuousAt.const_mul
        (-(Real.pi : ℂ)⁻¹)).continuousWithinAt
    | succ n ih =>
      intro H R' hR' hH hH_supp
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hPm_open]
      have hdiff : DifferentiableOn ℝ (cauchyConv m H) Pm := fun z hz =>
        ((hasFDerivAt_cauchyConv_integral m hPm_open hPm_inv hH hR' hH_supp hz).differentiableAt.const_mul
          (-(Real.pi : ℂ)⁻¹)).differentiableWithinAt
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      let pR : Fin N → ((Fin N → ℂ) →L[ℝ] ℝ) := fun j =>
        Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).restrictScalars ℝ)
      let pI : Fin N → ((Fin N → ℂ) →L[ℝ] ℝ) := fun j =>
        Complex.imCLM.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j).restrictScalars ℝ)
      have hdecomp : EqOn (fderiv ℝ (cauchyConv m H))
          (fun z => ∑ j : Fin N,
            ((pR j).smulRight (cauchyConv m (fun x => fderiv ℝ H x (eR j)) z) +
             (pI j).smulRight (cauchyConv m (fun x => fderiv ℝ H x (eI j)) z))) Pm := by
        intro z hz
        ext v
        conv_lhs => rw [vec_decomp v]
        rw [map_sum]
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smulRight_apply, pR, pI, ContinuousLinearMap.comp_apply,
          Complex.reCLM_apply, Complex.imCLM_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_add, map_smul, map_smul,
          fderiv_cauchyConv_apply m hPm_open hPm_inv hH hR' hH_supp hz (eR j),
          fderiv_cauchyConv_apply m hPm_open hPm_inv hH hR' hH_supp hz (eI j)]
        rfl
      refine ContDiffOn.congr ?_ hdecomp
      refine ContDiffOn.sum fun j _ => ContDiffOn.add ?_ ?_
      · have h1 := ih (fun x => fderiv ℝ H x (eR j)) (R' + 1) (by linarith)
          (contDiffOn_fderiv_apply hPm_open hH (eR j)) (fderiv_apply_supp m hPm_open hH_supp (eR j))
        exact (ContinuousLinearMap.smulRightL ℝ (Fin N → ℂ) ℂ (pR j)).contDiff.comp_contDiffOn h1
      · have h2 := ih (fun x => fderiv ℝ H x (eI j)) (R' + 1) (by linarith)
          (contDiffOn_fderiv_apply hPm_open hH (eI j)) (fderiv_apply_supp m hPm_open hH_supp (eI j))
        exact (ContinuousLinearMap.smulRightL ℝ (Fin N → ℂ) ℂ (pI j)).contDiff.comp_contDiffOn h2
  exact contDiffOn_infty.mpr fun n => hnat n G R hR hG hG_supp

lemma dbar_cauchyConv {N : ℕ} (m k : Fin N) {Pm : Set (Fin N → ℂ)}
    (hPm_open : IsOpen Pm) (hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm)
    {G : (Fin N → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G Pm)
    {R : ℝ} (hR : 0 < R) (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0)
    {z : Fin N → ℂ} (hz : z ∈ Pm) :
    dbar k (cauchyConv m G) z = cauchyConv m (dbar k G) z := by
  simp only [dbar, fderiv_cauchyConv_apply m hPm_open hPm_inv hG hR hG_supp hz, cauchyConv]
  have hint_v : ∀ v : Fin N → ℂ,
      Integrable (fun w : ℂ => fderiv ℝ G (z + Pi.single m w) v / w) volume := by
    intro v
    have hadd : Continuous (fun w : ℂ => z + Pi.single m w) :=
      continuous_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m).continuous
    have hc : Continuous (fun w : ℂ => fderiv ℝ G (z + Pi.single m w) v) :=
      (contDiffOn_fderiv_apply hPm_open hG v).continuousOn.comp_continuous hadd (fun w => hPm_inv z hz w)
    have hint := integrable_continuous_div_of_support hc (by positivity : 0 ≤ R + ‖z m‖ + 1) ?_
    · simpa [div_eq_inv_mul, smul_eq_mul] using hint
    · intro w hw
      refine fderiv_apply_supp m hPm_open hG_supp v (z + Pi.single m w) (hPm_inv z hz w) ?_
      have hsum : (z + Pi.single m w : Fin N → ℂ) m = z m + w := by simp
      rw [hsum]
      have htri2 : ‖w‖ - ‖z m‖ ≤ ‖z m + w‖ := by
        have := norm_add_le (z m + w) (-z m)
        simp only [add_neg_cancel_comm, norm_neg] at this
        linarith
      linarith
  have hadd : (∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eR k) / w) +
      Complex.I * (∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eI k) / w) =
      ∫ w : ℂ, (fderiv ℝ G (z + Pi.single m w) (eR k) +
        Complex.I * fderiv ℝ G (z + Pi.single m w) (eI k)) / w := by
    rw [← integral_const_mul, ← integral_add (hint_v (eR k)) ((hint_v (eI k)).const_mul Complex.I)]
    congr 1; ext w; ring
  have hmul : ((2 : ℂ)⁻¹) * ((-(Real.pi : ℂ)⁻¹) * (∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eR k) / w) +
      Complex.I * ((-(Real.pi : ℂ)⁻¹) * (∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eI k) / w))) =
      (-(Real.pi : ℂ)⁻¹) * (((2 : ℂ)⁻¹) * ((∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eR k) / w) +
        Complex.I * (∫ w : ℂ, fderiv ℝ G (z + Pi.single m w) (eI k) / w))) := by ring
  rw [hmul, hadd, ← integral_const_mul]
  congr 1
  congr 1
  ext w
  ring

lemma dbar_self_cauchyConv {N : ℕ} (m : Fin N) {Pm : Set (Fin N → ℂ)}
    (hPm_open : IsOpen Pm) (hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm)
    {G : (Fin N → ℂ) → ℂ} (hG : ContDiffOn ℝ ∞ G Pm)
    {R : ℝ} (hR : 0 < R) (hG_supp : ∀ z ∈ Pm, R ≤ ‖z m‖ → G z = 0)
    {z : Fin N → ℂ} (hz : z ∈ Pm) :
    dbar m (cauchyConv m G) z = G z := by
  rw [dbar_cauchyConv m m hPm_open hPm_inv hG hR hG_supp hz]
  let g : ℂ → ℂ := fun w => G (z + Pi.single m w)
  have hg_cd : ContDiff ℝ ∞ g := by
    have hmap : ContDiff ℝ ∞ (fun w : ℂ => z + Pi.single m w) :=
      contDiff_const.add (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m).contDiff
    exact hG.comp_contDiff hmap (fun w => hPm_inv z hz w)
  have hg_supp : ∀ w : ℂ, R + ‖z m‖ + 1 ≤ ‖w‖ → g w = 0 := by
    intro w hw
    dsimp only [g]
    refine hG_supp (z + Pi.single m w) (hPm_inv z hz w) ?_
    have hsum : (z + Pi.single m w : Fin N → ℂ) m = z m + w := by simp
    rw [hsum]
    have htri2 : ‖w‖ - ‖z m‖ ≤ ‖z m + w‖ := by
      have := norm_add_le (z m + w) (-z m)
      simp only [add_neg_cancel_comm, norm_neg] at this
      linarith
    linarith
  have hdbar_eq : ∀ w : ℂ, dbar m G (z + Pi.single m w) = dbar1 g w := by
    intro w
    have hGd : HasFDerivAt G (fderiv ℝ G (z + Pi.single m w)) (z + Pi.single m w) :=
      ((hG.contDiffAt (hPm_open.mem_nhds (hPm_inv z hz w))).differentiableAt (by simp)).hasFDerivAt
    have hLm : HasFDerivAt (fun t : ℂ => z + Pi.single m t)
        (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m) w := by
      have h1 := (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m).hasFDerivAt (x := w)
      simpa using h1.const_add z
    have hcomp : HasFDerivAt g
        ((fderiv ℝ G (z + Pi.single m w)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) m)) w :=
      hGd.comp w hLm
    rw [dbar1, hcomp.fderiv]
    simp only [dbar, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, eR, eI]
  have hcp := cauchy_pompeiu_one hg_cd (by positivity : 0 < R + ‖z m‖ + 1) hg_supp
  have h0 : g 0 = G z := by simp [g]
  unfold cauchyConv
  simp_rw [hdbar_eq]
  exact hcp.trans h0

/-! Part B1: Concrete (0, q)-forms and Shrunk Polydisc Dolbeault-Grothendieck Lemma -/

abbrev Idx (N q : ℕ) := {I : Finset (Fin N) // I.card = q}

def sgn {N : ℕ} (I : Finset (Fin N)) (j : Fin N) : ℂ :=
  (-1 : ℂ) ^ (I.filter (· < j)).card

def dbarForm {N q : ℕ} (φ : Idx N q → (Fin N → ℂ) → ℂ) (J : Idx N (q + 1)) (z : Fin N → ℂ) : ℂ :=
  ∑ j : Fin N, if h : j ∈ J.1 then
    sgn J.1 j * dbar j (φ ⟨J.1.erase j, by rw [Finset.card_erase_of_mem h, J.2]; rfl⟩) z
  else 0

lemma dbarForm_congr {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {φ₁ φ₂ : Idx N q → (Fin N → ℂ) → ℂ} (h : ∀ I, EqOn (φ₁ I) (φ₂ I) U)
    (J : Idx N (q + 1)) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbarForm φ₁ J z = dbarForm φ₂ J z := by
  unfold dbarForm
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [dbar_congr_of_eqOn j hU (h _) hz]
  · rfl

lemma dbarForm_zero {N q : ℕ} (J : Idx N (q + 1)) (z : Fin N → ℂ) :
    dbarForm (fun (_ : Idx N q) (_ : Fin N → ℂ) => (0 : ℂ)) J z = 0 := by
  unfold dbarForm
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · change sgn J.1 j * dbar j (0 : (Fin N → ℂ) → ℂ) z = 0
    rw [dbar_zero, mul_zero]
  · rfl

lemma dbarForm_add {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {φ₁ φ₂ : Idx N q → (Fin N → ℂ) → ℂ}
    (h₁ : ∀ I, ContDiffOn ℝ ∞ (φ₁ I) U) (h₂ : ∀ I, ContDiffOn ℝ ∞ (φ₂ I) U)
    (J : Idx N (q + 1)) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbarForm (fun I x => φ₁ I x + φ₂ I x) J z = dbarForm φ₁ J z + dbarForm φ₂ J z := by
  unfold dbarForm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · let I : Idx N q := ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩
    have hd1 : DifferentiableAt ℝ (φ₁ I) z := ((h₁ I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (φ₂ I) z := ((h₂ I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hadd := dbar_add j hd1 hd2
    change sgn J.1 j * dbar j (φ₁ I + φ₂ I) z = _
    rw [hadd]; ring
  · ring

lemma dbarForm_sub {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {φ₁ φ₂ : Idx N q → (Fin N → ℂ) → ℂ}
    (h₁ : ∀ I, ContDiffOn ℝ ∞ (φ₁ I) U) (h₂ : ∀ I, ContDiffOn ℝ ∞ (φ₂ I) U)
    (J : Idx N (q + 1)) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbarForm (fun I x => φ₁ I x - φ₂ I x) J z = dbarForm φ₁ J z - dbarForm φ₂ J z := by
  unfold dbarForm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · let I : Idx N q := ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩
    have hd1 : DifferentiableAt ℝ (φ₁ I) z := ((h₁ I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (φ₂ I) z := ((h₂ I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hsub := dbar_sub j hd1 hd2
    change sgn J.1 j * dbar j (φ₁ I - φ₂ I) z = _
    rw [hsub]; ring
  · ring

lemma dbarForm_const_mul {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    (c : ℂ) {φ : Idx N q → (Fin N → ℂ) → ℂ} (hφ : ∀ I, ContDiffOn ℝ ∞ (φ I) U)
    (J : Idx N (q + 1)) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbarForm (fun I x => c * φ I x) J z = c * dbarForm φ J z := by
  unfold dbarForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · let I : Idx N q := ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩
    have hd : DifferentiableAt ℝ (φ I) z := ((hφ I).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    change sgn J.1 j * dbar j (fun x => c * φ I x) z = _
    rw [dbar_const_mul j c hd]; ring
  · ring

lemma contDiffOn_dbarForm {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {φ : Idx N q → (Fin N → ℂ) → ℂ} (hφ : ∀ I, ContDiffOn ℝ ∞ (φ I) U)
    (J : Idx N (q + 1)) :
    ContDiffOn ℝ ∞ (dbarForm φ J) U := by
  unfold dbarForm
  refine ContDiffOn.sum fun j _ => ?_
  split_ifs with hj
  · exact contDiffOn_const.mul (contDiffOn_dbar j hU (hφ _))
  · exact contDiffOn_const

lemma sgn_erase_antisymm {N : ℕ} (K : Finset (Fin N)) {j k : Fin N}
    (hj : j ∈ K) (hk : k ∈ K) (hjk : j ≠ k) :
    sgn K k * sgn (K.erase k) j + sgn K j * sgn (K.erase j) k = 0 := by
  have hlt_case : ∀ {a b : Fin N}, a ∈ K → b ∈ K → a < b →
      sgn K b * sgn (K.erase b) a + sgn K a * sgn (K.erase a) b = 0 := by
    intro a b ha hb hab
    have h1 : (K.erase b).filter (· < a) = K.filter (· < a) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hxK⟩, hxa⟩; exact ⟨hxK, hxa⟩
      · rintro ⟨hxK, hxa⟩; exact ⟨⟨ne_of_lt (lt_trans hxa hab), hxK⟩, hxa⟩
    have h2 : (K.erase a).filter (· < b) = (K.filter (· < b)).erase a := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have ha_mem : a ∈ K.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    have hcard_pos : 1 ≤ (K.filter (· < b)).card := Finset.one_le_card.mpr ⟨a, ha_mem⟩
    have hcard2 : ((K.erase a).filter (· < b)).card + 1 = (K.filter (· < b)).card := by
      rw [h2, Finset.card_erase_add_one ha_mem]
    simp only [sgn, h1]
    set p := (K.filter (· < a)).card
    set q := ((K.erase a).filter (· < b)).card
    have hqb : (K.filter (· < b)).card = q + 1 := hcard2.symm
    rw [hqb, pow_succ]
    ring
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hlt_case hj hk hlt
  · rw [add_comm]
    exact hlt_case hk hj hgt

lemma dbar_finset_sum {N : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : Fin N)
    {f : ι → (Fin N → ℂ) → ℂ} {z : Fin N → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    dbar j (fun x => ∑ i ∈ s, f i x) z = ∑ i ∈ s, dbar j (f i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact dbar_zero j z
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun x => ∑ i ∈ s, f i x) z :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, dbar_add j hfa hfs, Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma dbarForm_dbarForm {N q : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {φ : Idx N q → (Fin N → ℂ) → ℂ} (hφ : ∀ I, ContDiffOn ℝ ∞ (φ I) U)
    (K : Idx N (q + 2)) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbarForm (dbarForm φ) K z = 0 := by
  let term : Fin N → Fin N → ℂ := fun k j =>
    if hk : k ∈ K.1 then
      if hj : j ∈ K.1.erase k then
        sgn K.1 k * sgn (K.1.erase k) j *
          dbar k (dbar j (φ ⟨(K.1.erase k).erase j, by
            rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hk, K.2]; rfl⟩)) z
      else 0
    else 0
  have hexpand : dbarForm (dbarForm φ) K z = ∑ k : Fin N, ∑ j : Fin N, term k j := by
    unfold dbarForm
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · have hdiff : ∀ j ∈ (Finset.univ : Finset (Fin N)),
          DifferentiableAt ℝ (fun x => if hj : j ∈ K.1.erase k then
            sgn (K.1.erase k) j * dbar j (φ ⟨(K.1.erase k).erase j, by
              rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hk, K.2]; rfl⟩) x
          else 0) z := by
        intro j _
        split_ifs with hj
        · exact ((contDiffOn_dbar j hU (hφ _)).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.const_mul _
        · exact differentiableAt_const 0
      rw [dbar_finset_sum Finset.univ k hdiff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      rw [dif_pos hk]
      split_ifs with hj
      · have hdj : DifferentiableAt ℝ (dbar j (φ ⟨(K.1.erase k).erase j, by
            rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hk, K.2]; rfl⟩)) z :=
          ((contDiffOn_dbar j hU (hφ _)).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        rw [dbar_const_mul k _ hdj]; ring
      · change sgn K.1 k * dbar k (0 : (Fin N → ℂ) → ℂ) z = 0
        rw [dbar_zero, mul_zero]
    · simp only [term, dif_neg hk, Finset.sum_const_zero]
  rw [hexpand]
  have hanti : ∀ k j : Fin N, term k j + term j k = 0 := by
    intro k j
    dsimp only [term]
    by_cases hkj : k = j
    · subst hkj
      split_ifs with hk hj
      · exact absurd (Finset.notMem_erase k K.1) (not_not.mpr hj)
      · simp
      · simp
    · by_cases hk : k ∈ K.1
      · by_cases hj : j ∈ K.1
        · have hj' : j ∈ K.1.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkj, hj⟩
          have hk' : k ∈ K.1.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
          rw [dif_pos hk, dif_pos hj', dif_pos hj, dif_pos hk']
          have herase : (⟨(K.1.erase k).erase j, by
              rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hk, K.2]; rfl⟩ : Idx N q) =
            ⟨(K.1.erase j).erase k, by
              rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hj, K.2]; rfl⟩ :=
            Subtype.ext Finset.erase_right_comm
          rw [herase, dbar_comm k j hU (hφ _) hz]
          have hs := sgn_erase_antisymm K.1 hj hk (Ne.symm hkj)
          calc sgn K.1 k * sgn (K.1.erase k) j * dbar j (dbar k (φ _) ) z +
                sgn K.1 j * sgn (K.1.erase j) k * dbar j (dbar k (φ _)) z
              = (sgn K.1 k * sgn (K.1.erase k) j + sgn K.1 j * sgn (K.1.erase j) k) *
                  dbar j (dbar k (φ _)) z := by ring
            _ = 0 := by rw [hs, zero_mul]
        · rw [dif_pos hk, dif_neg (fun h => hj (Finset.mem_of_mem_erase h)), dif_neg hj, add_zero]
      · rw [dif_neg hk]
        by_cases hj : j ∈ K.1
        · rw [dif_pos hj, dif_neg (fun h => hk (Finset.mem_of_mem_erase h)), add_zero]
        · rw [dif_neg hj, add_zero]
  have h2 : (2 : ℂ) * (∑ k : Fin N, ∑ j : Fin N, term k j) = 0 := by
    calc (2 : ℂ) * (∑ k : Fin N, ∑ j : Fin N, term k j)
        = (∑ k : Fin N, ∑ j : Fin N, term k j) + (∑ j : Fin N, ∑ k : Fin N, term k j) := by
          rw [Finset.sum_comm]; ring
      _ = ∑ k : Fin N, ∑ j : Fin N, (term k j + term j k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hanti]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

def polydiscSet {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) : Set (Fin N → ℂ) :=
  {z | ∀ j, ‖z j - c j‖ < r j}

lemma isOpen_polydiscSet {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) :
    IsOpen (polydiscSet c r) := by
  have heq : polydiscSet c r = ⋂ j : Fin N, {z : Fin N → ℂ | ‖z j - c j‖ < r j} := by
    ext z; simp [polydiscSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const

lemma exists_smooth_bump_disc (c₀ : ℂ) {r' r : ℝ} (hr' : 0 < r') (hrr : r' < r) :
    ∃ (χ : ℂ → ℝ) (r₁ : ℝ), ContDiff ℝ ∞ χ ∧ r' < r₁ ∧ r₁ < r ∧
      (∀ w : ℂ, ‖w - c₀‖ ≤ r' → χ w = 1) ∧
      (∀ w : ℂ, r₁ ≤ ‖w - c₀‖ → χ w = 0) := by
  let b : ContDiffBump c₀ :=
    { rIn := (2 * r' + r) / 3
      rOut := (r' + 2 * r) / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨b, (r' + 2 * r) / 3, b.contDiff, by linarith, by linarith, ?_, ?_⟩
  · intro w hw
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_iff_norm]
    change ‖w - c₀‖ ≤ (2 * r' + r) / 3
    linarith
  · intro w hw
    have hnot : w ∉ Function.support b := by
      rw [b.support_eq, mem_ball_iff_norm]
      change ¬ ‖w - c₀‖ < (r' + 2 * r) / 3
      linarith
    exact Function.notMem_support.mp hnot

lemma dbar_mul_coord_bump {N : ℕ} (m k : Fin N) (hkm : k ≠ m)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {f : (Fin N → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) {z : Fin N → ℂ} (hz : z ∈ U) :
    dbar k (fun x => (χ (x m) : ℂ) * f x) z = (χ (z m) : ℂ) * dbar k f z := by
  have hχc : ContDiff ℝ ∞ (fun x : Fin N → ℂ => (χ (x m) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hχ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) m).contDiff)
  have hχd : DifferentiableAt ℝ (fun x : Fin N → ℂ => (χ (x m) : ℂ)) z :=
    hχc.contDiffAt.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hχ_zero : ∀ v : Fin N → ℂ, v m = 0 →
      fderiv ℝ (fun x : Fin N → ℂ => (χ (x m) : ℂ)) z v = 0 := by
    intro v hv
    have hL : HasFDerivAt (fun x : Fin N → ℂ => (χ (x m) : ℂ))
        ((fderiv ℝ (fun t : ℂ => (χ t : ℂ)) (z m)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) m)) z := by
      have h1 : DifferentiableAt ℝ (fun t : ℂ => (χ t : ℂ)) (z m) :=
        (Complex.ofRealCLM.contDiff.comp hχ).contDiffAt.differentiableAt (by simp)
      exact h1.hasFDerivAt.comp z (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) m).hasFDerivAt
    rw [hL.fderiv]
    simp [hv]
  have hprod : HasFDerivAt (fun x => (χ (x m) : ℂ) * f x) _ z := hχd.hasFDerivAt.mul hfd.hasFDerivAt
  have hval : ∀ v : Fin N → ℂ, v m = 0 →
      fderiv ℝ (fun x => (χ (x m) : ℂ) * f x) z v = (χ (z m) : ℂ) * fderiv ℝ f z v := by
    intro v hv
    rw [hprod.fderiv]
    simp [hχ_zero v hv]
  have heR : (eR k) m = 0 := by simp [eR, Pi.single_apply, hkm.symm]
  have heI : (eI k) m = 0 := by simp [eI, Pi.single_apply, hkm.symm]
  simp only [dbar, hval (eR k) heR, hval (eI k) heI]
  ring

lemma dbar_solve_shrunk_step {N : ℕ} :
    ∀ (M : ℕ), M ≤ N → ∀ (q : ℕ) (c : Fin N → ℂ) (r r' : Fin N → ℝ),
      (∀ j, 0 < r' j) → (∀ j, r' j < r j) →
      ∀ (φ : Idx N (q + 1) → (Fin N → ℂ) → ℂ),
        (∀ I, ContDiffOn ℝ ∞ (φ I) (polydiscSet c r)) →
        (∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet c r, dbarForm φ K z = 0) →
        (∀ I : Idx N (q + 1), (∃ i ∈ I.1, M ≤ i.1) → ∀ z ∈ polydiscSet c r, φ I z = 0) →
        ∃ η : Idx N q → (Fin N → ℂ) → ℂ,
          (∀ I, ContDiffOn ℝ ∞ (η I) (polydiscSet c r')) ∧
          (∀ J : Idx N (q + 1), ∀ z ∈ polydiscSet c r', dbarForm η J z = φ J z) := by
  intro M
  induction M with
  | zero =>
    intro _ q c r r' _ hrr φ _ _ hvan
    refine ⟨fun _ _ => 0, fun _ => contDiffOn_const, fun J z hz => ?_⟩
    rw [dbarForm_zero]
    have hne : J.1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hz' : z ∈ polydiscSet c r := fun j => lt_trans (hz j) (hrr j)
    exact (hvan J ⟨i, hi, Nat.zero_le _⟩ z hz').symm
  | succ M ih =>
    intro hMN q c r r' hr' hrr φ hφ_cd hφ_cl hφ_van
    let m : Fin N := ⟨M, by omega⟩
    let rMid : Fin N → ℝ := fun j => (r' j + r j) / 2
    have hrMid_gt : ∀ j, r' j < rMid j := fun j => by dsimp [rMid]; linarith [hrr j]
    have hrMid_lt : ∀ j, rMid j < r j := fun j => by dsimp [rMid]; linarith [hrr j]
    have hrMid_pos : ∀ j, 0 < rMid j := fun j => lt_trans (hr' j) (hrMid_gt j)
    obtain ⟨χ, r₁, hχ_cd, hr₁_gt, hr₁_lt, hχ_one, hχ_zero⟩ :=
      exists_smooth_bump_disc (c m) (hrMid_pos m) (hrMid_lt m)
    -- Open cylinder Pm (no restriction on coord m)
    let Pm : Set (Fin N → ℂ) := {z | ∀ j : Fin N, j ≠ m → ‖z j - c j‖ < r j}
    have hPm_open : IsOpen Pm := by
      have : Pm = ⋂ j : {j : Fin N // j ≠ m}, {z : Fin N → ℂ | ‖z j.1 - c j.1‖ < r j.1} := by
        ext z; simp [Pm]
      rw [this]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_apply j.1).sub continuous_const).norm continuous_const
    have hPm_inv : ∀ z ∈ Pm, ∀ w : ℂ, z + Pi.single m w ∈ Pm := by
      intro z hz w j hjm
      have hcoord : (z + Pi.single m w : Fin N → ℂ) j = z j := by
        simp [Pi.single_apply, hjm]
      rw [hcoord]
      exact hz j hjm
    have hP_sub_Pm : polydiscSet c r ⊆ Pm := fun z hz j _ => hz j
    have hPmid_sub_P : polydiscSet c rMid ⊆ polydiscSet c r := fun z hz j => lt_trans (hz j) (hrMid_lt j)
    let R_supp : ℝ := ‖c m‖ + r₁ + 1
    have hR_pos : 0 < R_supp := by
      dsimp only [R_supp]
      linarith [norm_nonneg (c m), hrMid_pos m, hr₁_gt]
    -- Build G_I and u_I for I : Idx N q
    let G : Idx N q → (Fin N → ℂ) → ℂ := fun I z =>
      if hlt : ∀ i ∈ I.1, i.1 < M then
        if ‖z m - c m‖ < r m then
          (χ (z m) : ℂ) * φ ⟨insert m I.1, by
            have hm_not : m ∉ I.1 := fun hm => lt_irrefl M (hlt m hm)
            rw [Finset.card_insert_of_notMem hm_not, I.2]⟩ z
        else 0
      else 0
    have hG_cd : ∀ I : Idx N q, ContDiffOn ℝ ∞ (G I) Pm := by
      intro I
      by_cases hlt : ∀ i ∈ I.1, i.1 < M
      · intro z hz
        have hPm_nhds : Pm ∈ 𝓝 z := hPm_open.mem_nhds hz
        by_cases hzm : ‖z m - c m‖ < r m
        · have hzP : z ∈ polydiscSet c r := fun j => by
            by_cases hjm : j = m
            · subst hjm; exact hzm
            · exact hz j hjm
          have hP_nhds : polydiscSet c r ∈ 𝓝 z := (isOpen_polydiscSet c r).mem_nhds hzP
          have hprod_cd : ContDiffAt ℝ ∞ (fun x => (χ (x m) : ℂ) * φ ⟨insert m I.1, by
              have hm_not : m ∉ I.1 := fun hm => lt_irrefl M (hlt m hm)
              rw [Finset.card_insert_of_notMem hm_not, I.2]⟩ x) z := by
            have h1 : ContDiff ℝ ∞ (fun x : Fin N → ℂ => (χ (x m) : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp (hχ_cd.comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) m).contDiff)
            exact h1.contDiffAt.mul ((hφ_cd _).contDiffAt hP_nhds)
          refine (hprod_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
          refine Filter.eventually_of_mem hP_nhds fun x hx => ?_
          simp only [G, dif_pos hlt, if_pos (hx m)]
        · have hgt : r₁ < ‖z m - c m‖ := lt_of_lt_of_le hr₁_lt (not_lt.mp hzm)
          have hO_open : IsOpen {x : Fin N → ℂ | r₁ < ‖x m - c m‖} :=
            isOpen_lt continuous_const (((continuous_apply m).sub continuous_const).norm)
          have hO_nhds : {x : Fin N → ℂ | r₁ < ‖x m - c m‖} ∈ 𝓝 z := hO_open.mem_nhds hgt
          refine ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_).contDiffWithinAt
          refine Filter.eventually_of_mem hO_nhds fun x hx => ?_
          simp only [G, dif_pos hlt]
          split_ifs with hxm
          · rw [hχ_zero (x m) (le_of_lt hx)]; simp
          · rfl
      · have hG0 : G I = fun _ => 0 := by ext z; simp [G, dif_neg hlt]
        rw [hG0]; exact contDiffOn_const
    have hG_supp : ∀ I : Idx N q, ∀ z ∈ Pm, R_supp ≤ ‖z m‖ → G I z = 0 := by
      intro I z _ hzm
      dsimp only [G]
      split_ifs with hlt hltm
      · have hdist : r₁ ≤ ‖z m - c m‖ := by
          have := norm_add_le (z m - c m) (c m)
          simp only [sub_add_cancel] at this
          dsimp only [R_supp] at hzm
          linarith
        rw [hχ_zero (z m) hdist]; simp
      · rfl
      · rfl
    let u : Idx N q → (Fin N → ℂ) → ℂ := fun I => cauchyConv m (G I)
    have hu_cd : ∀ I, ContDiffOn ℝ ∞ (u I) Pm := fun I =>
      contDiffOn_cauchyConv m hPm_open hPm_inv (hG_cd I) hR_pos (hG_supp I)
    have hu_cd_mid : ∀ I, ContDiffOn ℝ ∞ (u I) (polydiscSet c rMid) := fun I =>
      (hu_cd I).mono (hPmid_sub_P.trans hP_sub_Pm)
    -- Step A: For I with all elements < M and k > m, dbar k (G I) = 0 on Pm, hence dbar k (u I) = 0
    have hdbar_G_gt : ∀ (I : Idx N q) (hlt : ∀ i ∈ I.1, i.1 < M) (k : Fin N), M < k.1 →
        ∀ z ∈ Pm, dbar k (G I) z = 0 := by
      intro I hlt k hk z hz
      have hkm : k ≠ m := fun h => by rw [h] at hk; exact lt_irrefl M hk
      by_cases hzm : ‖z m - c m‖ < r m
      · have hzP : z ∈ polydiscSet c r := fun j => by
          by_cases hjm : j = m
          · subst hjm; exact hzm
          · exact hz j hjm
        let Im : Idx N (q + 1) := ⟨insert m I.1, by
          have hm_not : m ∉ I.1 := fun hm => lt_irrefl M (hlt m hm)
          rw [Finset.card_insert_of_notMem hm_not, I.2]⟩
        have hEqOn : EqOn (G I) (fun x => (χ (x m) : ℂ) * φ Im x) (polydiscSet c r) := fun x hx => by
          simp only [G, dif_pos hlt, if_pos (hx m), Im]
        rw [dbar_congr_of_eqOn k (isOpen_polydiscSet c r) hEqOn hzP,
            dbar_mul_coord_bump m k hkm (isOpen_polydiscSet c r) hχ_cd (hφ_cd Im) hzP]
        -- Show dbar k (φ Im) z = 0 from (dbarForm φ) (insert k Im) z = 0
        have hk_not : k ∉ Im.1 := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hI
          · exact lt_irrefl M hk
          · exact lt_asymm hk (hlt k hI)
        let K : Idx N (q + 2) := ⟨insert k Im.1, by rw [Finset.card_insert_of_notMem hk_not, Im.2]⟩
        have hcl := hφ_cl K z hzP
        unfold dbarForm at hcl
        have hsingle : (∑ j : Fin N, if hj : j ∈ K.1 then
            sgn K.1 j * dbar j (φ ⟨K.1.erase j, by rw [Finset.card_erase_of_mem hj, K.2]; rfl⟩) z
          else 0) =
            sgn K.1 k * dbar k (φ Im) z := by
          have hkK : k ∈ K.1 := Finset.mem_insert_self k Im.1
          rw [Finset.sum_eq_single k]
          · rw [dif_pos hkK]
            have her : (⟨K.1.erase k, by rw [Finset.card_erase_of_mem hkK, K.2]; rfl⟩ : Idx N (q + 1)) = Im :=
              Subtype.ext (Finset.erase_insert hk_not)
            rw [her]
          · intro j _ hjk
            split_ifs with hj
            · have hk_in : k ∈ K.1.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hkK⟩
              have hvan_j : EqOn (φ ⟨K.1.erase j, by rw [Finset.card_erase_of_mem hj, K.2]; rfl⟩)
                  (0 : (Fin N → ℂ) → ℂ) (polydiscSet c r) := fun x hx =>
                hφ_van _ ⟨k, hk_in, by omega⟩ x hx
              rw [dbar_congr_of_eqOn j (isOpen_polydiscSet c r) hvan_j hzP, dbar_zero, mul_zero]
            · rfl
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [hsingle] at hcl
        have hsgn_ne : sgn K.1 k ≠ 0 := pow_ne_zero _ (by norm_num)
        have hdk0 : dbar k (φ Im) z = 0 := (mul_eq_zero.mp hcl).resolve_left hsgn_ne
        rw [hdk0, mul_zero]
      · have hgt : r₁ < ‖z m - c m‖ := lt_of_lt_of_le hr₁_lt (not_lt.mp hzm)
        have hO_open : IsOpen {x : Fin N → ℂ | r₁ < ‖x m - c m‖} :=
          isOpen_lt continuous_const (((continuous_apply m).sub continuous_const).norm)
        have hEq0 : EqOn (G I) (0 : (Fin N → ℂ) → ℂ) {x : Fin N → ℂ | r₁ < ‖x m - c m‖} := fun x hx => by
          dsimp only [G]
          rw [dif_pos hlt]
          split_ifs with hxm
          · rw [hχ_zero (x m) (le_of_lt hx)]; simp
          · rfl
        rw [dbar_congr_of_eqOn k hO_open hEq0 hgt, dbar_zero]
    have hdbar_u_gt : ∀ (I : Idx N q) (hlt : ∀ i ∈ I.1, i.1 < M) (k : Fin N), M < k.1 →
        ∀ z ∈ Pm, dbar k (u I) z = 0 := by
      intro I hlt k hk z hz
      rw [dbar_cauchyConv m k hPm_open hPm_inv (hG_cd I) hR_pos (hG_supp I) hz]
      unfold cauchyConv
      have h0 : (fun w : ℂ => dbar k (G I) (z + Pi.single m w) / w) = fun _ => 0 := by
        ext w; rw [hdbar_G_gt I hlt k hk _ (hPm_inv z hz w), zero_div]
      rw [h0, integral_zero, mul_zero]
    have hu_zero_of_not : ∀ (I : Idx N q), ¬ (∀ i ∈ I.1, i.1 < M) → ∀ z, u I z = 0 := by
      intro I hnot z
      unfold u cauchyConv
      have h0 : (fun w : ℂ => G I (z + Pi.single m w) / w) = fun _ => 0 := by
        ext w; simp [G, dif_neg hnot]
      rw [h0, integral_zero, mul_zero]
    -- Step B: Define φ' = φ - (-1)^q * dbarForm u on polydiscSet c rMid
    let φ' : Idx N (q + 1) → (Fin N → ℂ) → ℂ := fun J z =>
      φ J z - (-1 : ℂ) ^ q * dbarForm u J z
    have hφ'_cd : ∀ J, ContDiffOn ℝ ∞ (φ' J) (polydiscSet c rMid) := fun J =>
      ((hφ_cd J).mono hPmid_sub_P).sub (contDiffOn_const.mul (contDiffOn_dbarForm (isOpen_polydiscSet c rMid) hu_cd_mid J))
    have hφ'_cl : ∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet c rMid, dbarForm φ' K z = 0 := by
      intro K z hz
      have h1 := dbarForm_sub (isOpen_polydiscSet c rMid) (fun J => (hφ_cd J).mono hPmid_sub_P)
        (fun J => (contDiffOn_const (c := (-1 : ℂ) ^ q)).mul (contDiffOn_dbarForm (isOpen_polydiscSet c rMid) hu_cd_mid J)) K hz
      have h2 := dbarForm_const_mul (isOpen_polydiscSet c rMid) ((-1 : ℂ) ^ q)
        (contDiffOn_dbarForm (isOpen_polydiscSet c rMid) hu_cd_mid) K hz
      have h3 := dbarForm_dbarForm (isOpen_polydiscSet c rMid) hu_cd_mid K hz
      change dbarForm (fun J x => φ J x - (-1 : ℂ) ^ q * dbarForm u J x) K z = 0
      rw [h1, h2, h3, hφ_cl K z (hPmid_sub_P hz)]
      ring
    have hφ'_van : ∀ J : Idx N (q + 1), (∃ i ∈ J.1, M ≤ i.1) → ∀ z ∈ polydiscSet c rMid, φ' J z = 0 := by
      intro J ⟨i₀, hi₀J, hi₀M⟩ z hz
      by_cases hgt : ∃ k ∈ J.1, M < k.1
      · obtain ⟨k, hkJ, hkM⟩ := hgt
        have hφJ0 : φ J z = 0 := hφ_van J ⟨k, hkJ, by omega⟩ z (hPmid_sub_P hz)
        have hdu0 : dbarForm u J z = 0 := by
          unfold dbarForm
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hj
          · by_cases hjk : j = k
            · subst hjk
              by_cases hall : ∀ a ∈ J.1.erase j, a.1 < M
              · rw [hdbar_u_gt _ hall j hkM z (hP_sub_Pm (hPmid_sub_P hz)), mul_zero]
              · have heq0 : EqOn (u ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩)
                    (0 : (Fin N → ℂ) → ℂ) (polydiscSet c rMid) := fun x _ => hu_zero_of_not _ hall x
                rw [dbar_congr_of_eqOn j (isOpen_polydiscSet c rMid) heq0 hz, dbar_zero, mul_zero]
            · have hnot : ¬ (∀ a ∈ J.1.erase j, a.1 < M) := fun hall =>
                lt_asymm hkM (hall k (Finset.mem_erase.mpr ⟨Ne.symm hjk, hkJ⟩))
              have heq0 : EqOn (u ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩)
                  (0 : (Fin N → ℂ) → ℂ) (polydiscSet c rMid) := fun x _ => hu_zero_of_not _ hnot x
              rw [dbar_congr_of_eqOn j (isOpen_polydiscSet c rMid) heq0 hz, dbar_zero, mul_zero]
          · rfl
        simp [φ', hφJ0, hdu0]
      · push_neg at hgt
        have hi₀_eq : i₀ = m := Fin.ext (le_antisymm (hgt i₀ hi₀J) hi₀M)
        have hmJ : m ∈ J.1 := hi₀_eq ▸ hi₀J
        let I : Idx N q := ⟨J.1.erase m, by rw [Finset.card_erase_of_mem hmJ, J.2]; rfl⟩
        have hI_lt : ∀ a ∈ I.1, a.1 < M := fun a ha => by
          have ham : a ≠ m := (Finset.mem_erase.mp ha).1
          have haJ : a ∈ J.1 := (Finset.mem_erase.mp ha).2
          have hle : a.1 ≤ M := hgt a haJ
          exact lt_of_le_of_ne hle (fun heq => ham (Fin.ext heq))
        have hdu_val : dbarForm u J z = (-1 : ℂ) ^ q * φ J z := by
          unfold dbarForm
          rw [Finset.sum_eq_single m]
          · rw [dif_pos hmJ]
            have hfilt : J.1.filter (· < m) = J.1.erase m := by
              ext a; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨haJ, ham⟩; exact ⟨ne_of_lt ham, haJ⟩
              · rintro ⟨ham, haJ⟩
                refine ⟨haJ, ?_⟩
                change a.1 < M
                exact lt_of_le_of_ne (hgt a haJ) (fun heq => ham (Fin.ext heq))
            have hsgn_val : sgn J.1 m = (-1 : ℂ) ^ q := by
              simp only [sgn, hfilt]
              rw [Finset.card_erase_of_mem hmJ, J.2]; rfl
            rw [hsgn_val]
            have hself : dbar m (u I) z = G I z :=
              dbar_self_cauchyConv m hPm_open hPm_inv (hG_cd I) hR_pos (hG_supp I)
                (hP_sub_Pm (hPmid_sub_P hz))
            have hGI_val : G I z = φ J z := by
              dsimp only [G]
              rw [dif_pos hI_lt, if_pos (hPmid_sub_P hz m)]
              have hχ1 : χ (z m) = 1 := hχ_one (z m) (le_of_lt (hz m))
              rw [hχ1, Complex.ofReal_one, one_mul]
              congr 1
              exact Subtype.ext (Finset.insert_erase hmJ)
            exact congrArg ((-1 : ℂ) ^ q * ·) (hself.trans hGI_val)
          · intro j _ hjm
            split_ifs with hj
            · have hnot : ¬ (∀ a ∈ J.1.erase j, a.1 < M) := fun hall =>
                lt_irrefl M (hall m (Finset.mem_erase.mpr ⟨Ne.symm hjm, hmJ⟩))
              have heq0 : EqOn (u ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]; rfl⟩)
                  (0 : (Fin N → ℂ) → ℂ) (polydiscSet c rMid) := fun x _ => hu_zero_of_not _ hnot x
              rw [dbar_congr_of_eqOn j (isOpen_polydiscSet c rMid) heq0 hz, dbar_zero, mul_zero]
            · rfl
          · intro h; exact absurd (Finset.mem_univ m) h
        dsimp only [φ']
        rw [hdu_val, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
    -- Apply IH to φ' on polydiscSet c r' inside polydiscSet c rMid
    obtain ⟨η', hη'_cd, hη'_eq⟩ := ih (by omega) q c rMid r' hr' hrMid_gt φ' hφ'_cd hφ'_cl hφ'_van
    have hP'_sub_Pmid : polydiscSet c r' ⊆ polydiscSet c rMid := fun z hz j => lt_trans (hz j) (hrMid_gt j)
    refine ⟨fun I z => η' I z + (-1 : ℂ) ^ q * u I z, ?_, ?_⟩
    · intro I
      exact (hη'_cd I).add (contDiffOn_const.mul ((hu_cd_mid I).mono hP'_sub_Pmid))
    · intro J z hz
      have h1 := dbarForm_add (isOpen_polydiscSet c r') hη'_cd
        (fun I => (contDiffOn_const (c := (-1 : ℂ) ^ q)).mul ((hu_cd_mid I).mono hP'_sub_Pmid)) J hz
      have h2 := dbarForm_const_mul (isOpen_polydiscSet c r') ((-1 : ℂ) ^ q)
        (fun I => (hu_cd_mid I).mono hP'_sub_Pmid) J hz
      rw [h1, h2, hη'_eq J z hz]
      dsimp only [φ']
      ring

lemma dbar_solve_shrunk {N q : ℕ} (c : Fin N → ℂ) (r r' : Fin N → ℝ)
    (hr' : ∀ j, 0 < r' j) (hrr : ∀ j, r' j < r j)
    (φ : Idx N (q + 1) → (Fin N → ℂ) → ℂ)
    (hφ_cd : ∀ I, ContDiffOn ℝ ∞ (φ I) (polydiscSet c r))
    (hφ_cl : ∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet c r, dbarForm φ K z = 0) :
    ∃ η : Idx N q → (Fin N → ℂ) → ℂ,
      (∀ I, ContDiffOn ℝ ∞ (η I) (polydiscSet c r')) ∧
      (∀ J : Idx N (q + 1), ∀ z ∈ polydiscSet c r', dbarForm η J z = φ J z) :=
  dbar_solve_shrunk_step N le_rfl q c r r' hr' hrr φ hφ_cd hφ_cl
    (fun _ ⟨i, _, hi⟩ => absurd hi (not_le.mpr i.isLt))

/-! Part B2: Cauchy derivative bound, uniform holomorphic series, polydisc entire approx, and full polydisc dbar -/

lemma cauchy_deriv_bound_1d {f : ℂ → ℂ} {z₀ : ℂ} {δ B : ℝ} (hδ : 0 < δ) (hB0 : 0 ≤ B)
    (hf : DifferentiableOn ℂ f (closedBall z₀ δ)) (hB : ∀ ζ ∈ sphere z₀ δ, ‖f ζ‖ ≤ B) :
    ‖deriv f z₀‖ ≤ B / δ := by
  let δnn : NNReal := ⟨δ, hδ.le⟩
  have hps := hf.hasFPowerSeriesOnBall (R := δnn) (show (0 : NNReal) < δnn from hδ)
  have hderiv : deriv f z₀ = cauchyPowerSeries f z₀ δ 1 (fun _ => 1) := by
    have h1 := hps.hasFPowerSeriesAt.hasFDerivAt.hasDerivAt
    exact h1.deriv
  rw [hderiv, cauchyPowerSeries_apply]
  simp only [smul_eq_mul, pow_one, one_div]
  have hnorm_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hci : ‖∮ z in C(z₀, δ), (z - z₀)⁻¹ * ((z - z₀)⁻¹ * f z)‖ ≤
      2 * Real.pi * δ * (δ⁻¹ * (δ⁻¹ * B)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hδ.le fun ζ hζ => ?_
    have hdist : ‖ζ - z₀‖ = δ := by simpa [dist_eq_norm] using hζ
    rw [norm_mul, norm_mul, norm_inv, hdist]
    have h1 : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB ζ hζ) h1) h1
  rw [norm_mul, hnorm_inv]
  calc (2 * Real.pi)⁻¹ * ‖∮ z in C(z₀, δ), (z - z₀)⁻¹ * ((z - z₀)⁻¹ * f z)‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * δ * (δ⁻¹ * (δ⁻¹ * B))) :=
        mul_le_mul_of_nonneg_left hci (by positivity)
    _ = B / δ := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hδ.ne']

lemma fderiv_complex_coord_bound {N : ℕ} {f : (Fin N → ℂ) → ℂ} {z₀ : Fin N → ℂ} {δ B : ℝ}
    (hδ : 0 < δ) (hB0 : 0 ≤ B)
    (hf : ContDiffOn ℂ ∞ f (closedBall z₀ (2 * δ)))
    (hB : ∀ z ∈ closedBall z₀ (2 * δ), ‖f z‖ ≤ B)
    (j : Fin N) {z : Fin N → ℂ} (hz : z ∈ ball z₀ δ) :
    ‖fderiv ℂ f z (eR j)‖ ≤ B / δ := by
  let g : ℂ → ℂ := fun w => f (z + Pi.single j (w - z j))
  have hmaps : MapsTo (fun w : ℂ => z + Pi.single j (w - z j)) (closedBall (z j) δ) (closedBall z₀ (2 * δ)) := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw ⊢
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hzi : ‖z i - z₀ i‖ < δ := lt_of_le_of_lt (norm_le_pi_norm (z - z₀) i) (mem_ball_iff_norm.mp hz)
    by_cases hij : i = j
    · subst hij
      have hcoord : (z + Pi.single i (w - z i) - z₀ : Fin N → ℂ) i = (w - z i) + (z i - z₀ i) := by
        simp [Pi.single_apply]
      rw [hcoord]
      exact le_trans (norm_add_le _ _) (by linarith)
    · have hcoord : (z + Pi.single j (w - z j) - z₀ : Fin N → ℂ) i = z i - z₀ i := by
        simp [Pi.single_apply, hij]
      rw [hcoord]
      linarith
  have hg_diff : DifferentiableOn ℂ g (closedBall (z j) δ) := by
    intro w hw
    have hmap_diff : DifferentiableAt ℂ (fun t : ℂ => z + Pi.single j (t - z j)) w := by
      have h1 : DifferentiableAt ℂ (fun t : ℂ => Pi.single (M := fun _ : Fin N => ℂ) j (t - z j)) w :=
        (ContinuousLinearMap.single ℂ (fun _ : Fin N => ℂ) j).differentiableAt.comp w
          (differentiableAt_id.sub (differentiableAt_const _))
      exact (differentiableAt_const z).add h1
    have hf_diff : DifferentiableWithinAt ℂ f (closedBall z₀ (2 * δ)) (z + Pi.single j (w - z j)) :=
      (hf.differentiableOn (by simp)) _ (hmaps hw)
    exact hf_diff.comp w hmap_diff.differentiableWithinAt hmaps
  have hderiv_eq : deriv g (z j) = fderiv ℂ f z (eR j) := by
    have hz_in : z ∈ ball z₀ (2 * δ) := by
      rw [mem_ball_iff_norm] at hz ⊢; linarith
    have hf_at : DifferentiableAt ℂ f z :=
      (hf.contDiffAt (closedBall_mem_nhds_of_mem hz_in)).differentiableAt (by simp)
    have hmap_at : HasDerivAt (fun t : ℂ => z + Pi.single (M := fun _ : Fin N => ℂ) j (t - z j)) (eR j) (z j) := by
      have h1 : HasFDerivAt (fun t : ℂ => z + Pi.single (M := fun _ : Fin N => ℂ) j (t - z j))
          (ContinuousLinearMap.single ℂ (fun _ : Fin N => ℂ) j) (z j) := by
        have hsub : HasFDerivAt (fun t : ℂ => t - z j) (ContinuousLinearMap.id ℂ ℂ) (z j) :=
          (hasFDerivAt_id (𝕜 := ℂ) (z j)).sub_const (z j)
        have hcomp := (ContinuousLinearMap.single ℂ (fun _ : Fin N => ℂ) j).hasFDerivAt.comp (z j) hsub
        simpa using hcomp.const_add z
      simpa [eR] using h1.hasDerivAt
    have hcomp : HasDerivAt g (fderiv ℂ f z (eR j)) (z j) := by
      have hz0 : z + Pi.single (M := fun _ : Fin N => ℂ) j (z j - z j) = z := by simp
      have hf_at' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single (M := fun _ : Fin N => ℂ) j (z j - z j)) := by
        rw [hz0]; exact hf_at.hasFDerivAt
      exact hf_at'.comp_hasDerivAt (z j) hmap_at
    exact hcomp.deriv
  rw [← hderiv_eq]
  exact cauchy_deriv_bound_1d hδ hB0 hg_diff fun ζ hζ => hB _ (hmaps (sphere_subset_closedBall hζ))

lemma fderiv_complex_opNorm_le {N : ℕ} (L : (Fin N → ℂ) →L[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ j : Fin N, ‖L (eR j)‖ ≤ C) :
    ‖L‖ ≤ (N : ℝ) * C := by
  refine ContinuousLinearMap.opNorm_le_bound L (mul_nonneg (Nat.cast_nonneg N) hC) fun v => ?_
  have hv : v = ∑ j : Fin N, v j • eR j := by
    ext i
    simp [eR, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  calc ‖∑ j : Fin N, L (v j • eR j)‖
      ≤ ∑ j : Fin N, ‖L (v j • eR j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, ‖v j‖ * ‖L (eR j)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, norm_smul]
    _ ≤ ∑ _j : Fin N, ‖v‖ * C := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul (norm_le_pi_norm v j) (hcoord j) (norm_nonneg _) (norm_nonneg v)
    _ = (N : ℝ) * C * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma contDiffOn_tsum_holo {N : ℕ} :
    ∀ (n : ℕ) (U : Set (Fin N → ℂ)), IsOpen U →
      ∀ (f : ℕ → (Fin N → ℂ) → ℂ) (u : ℕ → ℝ),
        Summable u → (∀ k, ContDiffOn ℂ ∞ (f k) U) →
        (∀ k, ∀ z ∈ U, ‖f k z‖ ≤ u k) →
        ContDiffOn ℂ n (fun z => ∑' k, f k z) U := by
  intro n
  induction n with
  | zero =>
    intro U _ f u hu hf hbd
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum (fun k => (hf k).continuousOn) hu (fun k z hz => hbd k z hz)
  | succ n ih =>
    intro U hU f u hu hf hbd
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    have hlocal : ∀ z₀ ∈ U, ∃ δ > 0, ball z₀ δ ⊆ U ∧
        (∀ z ∈ ball z₀ δ, HasFDerivAt (fun x => ∑' k, f k x) (∑' k, fderiv ℂ (f k) z) z) ∧
        ContDiffOn ℂ n (fderiv ℂ (fun x => ∑' k, f k x)) (ball z₀ δ) := by
      intro z₀ hz₀
      obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      let δ : ℝ := r / 4
      have hδpos : 0 < δ := by positivity
      have hcl_sub : closedBall z₀ (2 * δ) ⊆ U := fun z hz =>
        hrsub (lt_of_le_of_lt hz (show 2 * δ < r by dsimp only [δ]; linarith))
      have hball_sub : ball z₀ δ ⊆ U := fun z hz => hcl_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
      have hcoord_bd : ∀ k (j : Fin N), ∀ z ∈ ball z₀ δ, ‖fderiv ℂ (f k) z (eR j)‖ ≤ u k / δ := by
        intro k j z hz
        have huk0 : 0 ≤ u k := le_trans (norm_nonneg _) (hbd k z₀ hz₀)
        exact fderiv_complex_coord_bound hδpos huk0 ((hf k).mono hcl_sub)
          (fun w hw => hbd k w (hcl_sub hw)) j hz
      have hop_bd : ∀ k, ∀ z ∈ ball z₀ δ, ‖fderiv ℂ (f k) z‖ ≤ (N : ℝ) * (u k / δ) := by
        intro k z hz
        have huk0 : 0 ≤ u k := le_trans (norm_nonneg _) (hbd k z₀ hz₀)
        exact fderiv_complex_opNorm_le (fderiv ℂ (f k) z) (div_nonneg huk0 hδpos.le) (fun j => hcoord_bd k j z hz)
      have hsum_op : Summable (fun k => (N : ℝ) * (u k / δ)) :=
        (hu.div_const δ).mul_left (N : ℝ)
      have htend_fd : TendstoUniformlyOn
          (fun t : Finset ℕ => fun z => ∑ k ∈ t, fderiv ℂ (f k) z)
          (fun z => ∑' k, fderiv ℂ (f k) z) atTop (ball z₀ δ) :=
        tendstoUniformlyOn_tsum hsum_op (fun k z hz => hop_bd k z hz)
      have hhasfd : ∀ z ∈ ball z₀ δ, HasFDerivAt (fun x => ∑' k, f k x) (∑' k, fderiv ℂ (f k) z) z := by
        intro z hz
        refine hasFDerivAt_of_tendstoLocallyUniformlyOn
          (f := fun t : Finset ℕ => fun y => ∑ k ∈ t, f k y)
          isOpen_ball htend_fd.tendstoLocallyUniformlyOn ?_ ?_ hz
        · intro t x hx
          have hfin : HasFDerivAt (fun y => ∑ k ∈ t, f k y) (∑ k ∈ t, fderiv ℂ (f k) x) x :=
            HasFDerivAt.fun_sum fun k _ =>
              ((hf k).contDiffAt (hU.mem_nhds (hball_sub hx))).differentiableAt (by simp) |>.hasFDerivAt
          exact hfin
        · intro x hx
          exact (Summable.of_norm_bounded hu (fun k => hbd k x (hball_sub hx))).hasSum
      -- Wait: atTop on Finset ℕ is HasSum directly!
      have hfd_cd : ContDiffOn ℂ n (fderiv ℂ (fun x => ∑' k, f k x)) (ball z₀ δ) := by
        have hEq : EqOn (fderiv ℂ (fun x => ∑' k, f k x))
            (fun z => ∑ j : Fin N, (∑' k, fderiv ℂ (f k) z (eR j)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j) (ball z₀ δ) := by
          intro z hz
          rw [(hhasfd z hz).fderiv]
          ext v
          have hv : v = ∑ j : Fin N, v j • eR j := by
            ext i; simp [eR, Pi.single_apply]
          have hsum_fd : Summable (fun k => fderiv ℂ (f k) z) :=
            Summable.of_norm_bounded hsum_op (fun k => hop_bd k z hz)
          have hsum_j : ∀ j : Fin N, Summable (fun k => fderiv ℂ (f k) z (eR j)) := fun j =>
            Summable.of_norm_bounded (hu.div_const δ) (fun k => hcoord_bd k j z hz)
          conv_lhs => rw [hv]
          have htsum_app : (∑' k, fderiv ℂ (f k) z) (∑ j : Fin N, v j • eR j) =
              ∑' k, (fderiv ℂ (f k) z) (∑ j : Fin N, v j • eR j) :=
            (ContinuousLinearMap.apply ℂ ℂ (∑ j : Fin N, v j • eR j)).map_tsum hsum_fd
          rw [htsum_app]
          simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, map_sum, map_smul]
          rw [Summable.tsum_finsetSum (fun j _ => (hsum_j j).mul_left (v j))]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [tsum_mul_left, mul_comm]
        refine ContDiffOn.congr ?_ hEq
        refine ContDiffOn.sum fun j _ => ?_
        have hgj : ContDiffOn ℂ n (fun z => ∑' k, fderiv ℂ (f k) z (eR j)) (ball z₀ δ) := by
          refine ih (ball z₀ δ) isOpen_ball (fun k z => fderiv ℂ (f k) z (eR j))
            (fun k => u k / δ) (hu.div_const δ) ?_ (fun k z hz => hcoord_bd k j z hz)
          intro k
          have hfd_k : ContDiffOn ℂ ∞ (fderiv ℂ (f k)) (ball z₀ δ) :=
            ((hf k).mono hball_sub).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
          exact (ContinuousLinearMap.apply ℂ ℂ (eR j)).contDiff.comp_contDiffOn hfd_k
        exact hgj.smul contDiffOn_const
      exact ⟨δ, hδpos, hball_sub, hhasfd, hfd_cd⟩
    refine ⟨?_, fun h => by simp at h, ?_⟩
    · intro z hz
      obtain ⟨δ, hδpos, _, hhasfd, _⟩ := hlocal z hz
      exact (hhasfd z (mem_ball_self hδpos)).differentiableAt.differentiableWithinAt
    · intro z hz
      obtain ⟨δ, hδpos, _, _, hfd_cd⟩ := hlocal z hz
      exact (hfd_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hδpos))).contDiffWithinAt

lemma contDiffOn_tsum_holo_infty {N : ℕ} {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : ℕ → (Fin N → ℂ) → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ k, ContDiffOn ℂ ∞ (f k) U) (hbd : ∀ k, ∀ z ∈ U, ‖f k z‖ ≤ u k) :
    ContDiffOn ℂ ∞ (fun z => ∑' k, f k z) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_tsum_holo n U hU f u hu hf hbd

lemma contDiffOn_circleCoeff {N : ℕ} (c₀ : ℂ) {ρ R₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R₀) (m : ℕ)
    {U : Set (Fin N → ℂ)} (hU : IsOpen U)
    {f : (Fin (N + 1) → ℂ) → ℂ}
    (hf : ContDiffOn ℂ ∞ f {w : Fin (N + 1) → ℂ | Fin.init w ∈ U ∧ ‖w (Fin.last N) - c₀‖ < R₀}) :
    ContDiffOn ℂ ∞ (fun z : Fin N → ℂ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m *
          f (Fin.snoc z (c₀ + (ρ : ℂ) * Complex.exp (Complex.I * θ)))) U := by
  let Ω : Set (Fin (N + 1) → ℂ) := {w : Fin (N + 1) → ℂ | Fin.init w ∈ U ∧ ‖w (Fin.last N) - c₀‖ < R₀}
  have hρ_in : ∀ z ∈ U, ∀ θ : ℝ, Fin.snoc z (c₀ + (ρ : ℂ) * Complex.exp (Complex.I * θ)) ∈ Ω := by
    intro z hz θ
    refine ⟨?_, ?_⟩
    · simpa only [Fin.init_snoc] using hz
    · simp only [Fin.snoc_last, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρR
  have hΩ_open : IsOpen Ω :=
    (hU.preimage (continuous_pi fun i => continuous_apply i.castSucc)).inter
      (isOpen_lt (((continuous_apply (Fin.last N)).sub continuous_const).norm) continuous_const)
  let γ : ℝ → ℂ := fun θ => c₀ + (ρ : ℂ) * Complex.exp (Complex.I * θ)
  let wt : ℝ → ℂ := fun θ => ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hwt_cont : Continuous wt := by
    refine Continuous.pow (Continuous.inv₀ ?_ ?_) m
    · exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    · intro θ; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
  let snocMap : (Fin N → ℂ) × ℝ → (Fin (N + 1) → ℂ) := fun p => Fin.snoc p.1 (γ p.2)
  have hsnoc_cont : Continuous snocMap := by
    refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun p : (Fin N → ℂ) × ℝ => snocMap p (Fin.last N)) = fun p => γ p.2 := by
        ext p; exact Fin.snoc_last _ _
      rw [this]; exact hγ_cont.comp continuous_snd
    · have : (fun p : (Fin N → ℂ) × ℝ => snocMap p j.castSucc) = fun p => p.1 j := by
        ext p; exact Fin.snoc_castSucc _ _ _
      rw [this]; exact (continuous_apply j).comp continuous_fst
  have hsnoc_maps : MapsTo snocMap (U ×ˢ univ) Ω := fun p hp => hρ_in p.1 hp.1 p.2
  -- General parametric differentiation of `z ↦ ∫ θ in 0..2π, wt θ * g (Fin.snoc z (γ θ))`
  have hparam : ∀ (n : ℕ) (g : (Fin (N + 1) → ℂ) → ℂ), ContDiffOn ℂ ∞ g Ω →
      ContDiffOn ℂ n (fun z : Fin N → ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * g (Fin.snoc z (γ θ))) U := by
    intro n
    induction n with
    | zero =>
      intro g hg
      rw [Nat.cast_zero, contDiffOn_zero]
      intro z₀ hz₀
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
      let s := closedBall z₀ (δ / 2)
      have hs_sub : s ⊆ U := fun z hz => hball (lt_of_le_of_lt hz (half_lt_self hδpos))
      have hK_comp : IsCompact (s ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc
      have hcont_prod : ContinuousOn (fun p : (Fin N → ℂ) × ℝ => wt p.2 * g (snocMap p))
          (s ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
        (hwt_cont.comp continuous_snd).continuousOn.mul
          (hg.continuousOn.comp hsnoc_cont.continuousOn (fun p hp => hsnoc_maps ⟨hs_sub hp.1, trivial⟩))
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_prod
      have hcontAt : ContinuousAt (fun z : Fin N → ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * g (Fin.snoc z (γ θ))) z₀ := by
        refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
        · refine Filter.eventually_of_mem (closedBall_mem_nhds z₀ (half_pos hδpos)) fun z hz => ?_
          exact ((hwt_cont.mul (hg.continuousOn.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
            (fun θ => hsnoc_maps ⟨hs_sub hz, trivial⟩))).aestronglyMeasurable)
        · refine Filter.eventually_of_mem (closedBall_mem_nhds z₀ (half_pos hδpos)) fun z hz => ?_
          refine ae_of_all _ fun θ hθ => ?_
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          exact le_trans (hM (z, θ) ⟨hz, Ioc_subset_Icc_self hθ⟩) (le_max_left M 0)
        · exact intervalIntegrable_const
        · refine ae_of_all _ fun θ _ => ?_
          have hc : Continuous (fun z : Fin N → ℂ => Fin.snoc (α := fun _ => ℂ) z (γ θ)) :=
            hsnoc_cont.comp (continuous_id.prodMk (continuous_const (y := θ)))
          exact continuousAt_const.mul
            ((hg.continuousOn.continuousAt (hΩ_open.mem_nhds (hρ_in z₀ hz₀ θ))).comp
              (f := fun z => Fin.snoc (α := fun _ => ℂ) z (γ θ)) hc.continuousAt)
      exact hcontAt.continuousWithinAt
    | succ n ih =>
      intro g hg
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      -- Linear inclusion ι : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) sending v to Fin.snoc v 0
      let ι : (Fin N → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v => Fin.snoc v (0 : ℂ)
            map_add' := fun u v => by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
            map_smul' := fun c v => by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
      have hhasfd : ∀ z₀ ∈ U,
          HasFDerivAt (fun z : Fin N → ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * g (Fin.snoc z (γ θ)))
            (∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ • ((fderiv ℂ g (Fin.snoc z₀ (γ θ))).comp ι)) z₀ := by
        intro z₀ hz₀
        obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
        let s := closedBall z₀ (δ / 2)
        have hs_nhds : s ∈ 𝓝 z₀ := closedBall_mem_nhds z₀ (half_pos hδpos)
        have hs_sub : s ⊆ U := fun z hz => hball (lt_of_le_of_lt hz (half_lt_self hδpos))
        have hfd_cont : ContinuousOn (fderiv ℂ g) Ω :=
          (hg.fderiv_of_isOpen hΩ_open (m := ∞) (by simp)).continuousOn
        let F' : (Fin N → ℂ) → ℝ → ((Fin N → ℂ) →L[ℂ] ℂ) := fun z θ =>
          wt θ • ((fderiv ℂ g (Fin.snoc z (γ θ))).comp ι)
        let resL : ((Fin N → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin N → ℂ) →L[ℝ] ℂ) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun L => L.restrictScalars ℝ
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        have hF'_cont : ContinuousOn (fun p : (Fin N → ℂ) × ℝ => F' p.1 p.2)
            (s ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
          have hc1 : ContinuousOn (fun p : (Fin N → ℂ) × ℝ => fderiv ℂ g (snocMap p))
              (s ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
            hfd_cont.comp hsnoc_cont.continuousOn (fun p hp => hsnoc_maps ⟨hs_sub hp.1, trivial⟩)
          have hc2 : ContinuousOn (fun p : (Fin N → ℂ) × ℝ => (fderiv ℂ g (snocMap p)).comp ι)
              (s ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
            ((ContinuousLinearMap.compL ℂ (Fin N → ℂ) (Fin (N + 1) → ℂ) ℂ).flip ι).continuous.comp_continuousOn hc1
          exact (hwt_cont.comp continuous_snd).continuousOn.smul hc2
        obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (δ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
          (resL.continuous.comp_continuousOn hF'_cont)
        have hF'z₀_cont : Continuous (fun θ : ℝ => F' z₀ θ) := by
          have hc1 : Continuous (fun θ : ℝ => fderiv ℂ g (Fin.snoc z₀ (γ θ))) :=
            hfd_cont.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
              (fun θ => hρ_in z₀ hz₀ θ)
          have hc2 : Continuous (fun θ : ℝ => (fderiv ℂ g (Fin.snoc z₀ (γ θ))).comp ι) :=
            ((ContinuousLinearMap.compL ℂ (Fin N → ℂ) (Fin (N + 1) → ℂ) ℂ).flip ι).continuous.comp hc1
          exact hwt_cont.smul hc2
        have hR : HasFDerivAt (fun z : Fin N → ℂ => ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * g (Fin.snoc z (γ θ)))
            (∫ θ in (0 : ℝ)..(2 * Real.pi), resL (F' z₀ θ)) z₀ := by
          refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
            (F := fun z θ => wt θ * g (Fin.snoc z (γ θ)))
            (F' := fun z θ => resL (F' z θ))
            (bound := fun _ => max M 0)
            hs_nhds ?_ ?_ ?_ ?_ ?_ ?_
          · refine Filter.eventually_of_mem hs_nhds fun z hz => ?_
            exact (hwt_cont.mul (hg.continuousOn.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
              (fun θ => hsnoc_maps ⟨hs_sub hz, trivial⟩))).aestronglyMeasurable
          · exact (hwt_cont.mul (hg.continuousOn.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
              (fun θ => hsnoc_maps ⟨hz₀, trivial⟩))).intervalIntegrable _ _
          · exact (resL.continuous.comp hF'z₀_cont).aestronglyMeasurable
          · refine ae_of_all _ fun θ hθ z hz => ?_
            rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
            exact le_trans (hM (z, θ) ⟨hz, Ioc_subset_Icc_self hθ⟩) (le_max_left M 0)
          · exact intervalIntegrable_const
          · refine ae_of_all _ fun θ _ z hz => ?_
            have hg_at : HasFDerivAt g (fderiv ℂ g (Fin.snoc z (γ θ))) (Fin.snoc z (γ θ)) :=
              ((hg.contDiffAt (hΩ_open.mem_nhds (hρ_in z (hs_sub hz) θ))).differentiableAt (by simp)).hasFDerivAt
            have hsnoc_at : HasFDerivAt (fun x : Fin N → ℂ => Fin.snoc x (γ θ)) ι z := by
              have heq : (fun x : Fin N → ℂ => Fin.snoc x (γ θ)) = fun x => ι x + Fin.snoc 0 (γ θ) := by
                ext x i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ι]
              rw [heq]
              exact ι.hasFDerivAt.add_const _
            exact ((hg_at.comp z hsnoc_at).const_mul (wt θ)).restrictScalars ℝ
        have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi), resL (F' z₀ θ)) =
            (∫ θ in (0 : ℝ)..(2 * Real.pi), F' z₀ θ).restrictScalars ℝ :=
          resL.intervalIntegral_comp_comm (hF'z₀_cont.intervalIntegrable _ _)
        rw [hcomm] at hR
        rw [hasFDerivAt_iff_isLittleO] at hR ⊢
        exact hR
      refine ⟨fun z hz => (hhasfd z hz).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
      have hEq : EqOn (fderiv ℂ (fun z => ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * g (Fin.snoc z (γ θ))))
          (fun z => ∑ j : Fin N,
            (∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) j) U := by
        intro z hz
        rw [(hhasfd z hz).fderiv]
        have hfd_cont : ContinuousOn (fderiv ℂ g) Ω :=
          (hg.fderiv_of_isOpen hΩ_open (m := ∞) (by simp)).continuousOn
        have hint : IntervalIntegrable (fun θ => wt θ • ((fderiv ℂ g (Fin.snoc z (γ θ))).comp ι)) volume 0 (2 * Real.pi) := by
          have hc1 : Continuous (fun θ => fderiv ℂ g (Fin.snoc z (γ θ))) :=
            hfd_cont.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
              (fun θ => hρ_in z hz θ)
          have hc2 : Continuous (fun θ => (fderiv ℂ g (Fin.snoc z (γ θ))).comp ι) :=
            ((ContinuousLinearMap.compL ℂ (Fin N → ℂ) (Fin (N + 1) → ℂ) ℂ).flip ι).continuous.comp hc1
          exact (hwt_cont.smul hc2).intervalIntegrable _ _
        ext v
        rw [ContinuousLinearMap.intervalIntegral_apply hint v]
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hv : v = ∑ j : Fin N, v j • eR j := by
          ext i; simp [eR, Pi.single_apply]
        have hι_single : ∀ j : Fin N, ι (eR j) = eR j.castSucc := fun j => by
          ext i; refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [ι, eR, Pi.single_apply]
        have hint_j : ∀ j : Fin N, IntervalIntegrable
            (fun θ => v j * (wt θ * fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc))) volume 0 (2 * Real.pi) := by
          intro j
          have hc : Continuous (fun θ => fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc)) :=
            (ContinuousLinearMap.apply ℂ ℂ (eR j.castSucc)).continuous.comp
              (hfd_cont.comp_continuous (hsnoc_cont.comp (continuous_const.prodMk continuous_id))
                (fun θ => hρ_in z hz θ))
          exact (continuous_const.mul (hwt_cont.mul hc)).intervalIntegrable _ _
        have hpt : ∀ θ : ℝ, wt θ * ((fderiv ℂ g (Fin.snoc z (γ θ))).comp ι) v =
            ∑ j : Fin N, v j * (wt θ * fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc)) := by
          intro θ
          conv_lhs => rw [hv]
          simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, hι_single, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * ((fderiv ℂ g (Fin.snoc z (γ θ))).comp ι) v =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin N, v j * (wt θ * fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc)) :=
          intervalIntegral.integral_congr fun θ _ => hpt θ
        rw [hcongr, intervalIntegral.integral_finset_sum fun j _ => hint_j j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, mul_comm]
      refine ContDiffOn.congr ?_ hEq
      refine ContDiffOn.sum fun j _ => ?_
      have hgj : ContDiffOn ℂ n (fun z : Fin N → ℂ =>
          ∫ θ in (0 : ℝ)..(2 * Real.pi), wt θ * fderiv ℂ g (Fin.snoc z (γ θ)) (eR j.castSucc)) U := by
        refine ih (fun w => fderiv ℂ g w (eR j.castSucc)) ?_
        exact (ContinuousLinearMap.apply ℂ ℂ (eR j.castSucc)).contDiff.comp_contDiffOn
          (hg.fderiv_of_isOpen hΩ_open (m := ∞) (by simp))
      exact hgj.smul contDiffOn_const
  exact contDiffOn_infty.mpr fun n => hparam n f hf

lemma polydisc_entire_approx :
    ∀ (N : ℕ) (c : Fin N → ℂ) (r r' : Fin N → ℝ),
      (∀ j, 0 < r' j) → (∀ j, r' j < r j) →
      ∀ (f : (Fin N → ℂ) → ℂ), ContDiffOn ℂ ∞ f (polydiscSet c r) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : (Fin N → ℂ) → ℂ, ContDiff ℂ ∞ g ∧
          ∀ z ∈ polydiscSet c r', ‖f z - g z‖ < ε := by
  intro N
  induction N with
  | zero =>
    intro c r r' _ _ f _ ε hε
    refine ⟨fun _ => f 0, contDiff_const, fun z _ => ?_⟩
    have hz : z = 0 := Subsingleton.elim z 0
    rw [hz, sub_self, norm_zero]; exact hε
  | succ N ih =>
    intro c r r' hr' hrr f hf ε hε
    let c' : Fin N → ℂ := Fin.init c
    let r0 : Fin N → ℝ := Fin.init r
    let r0' : Fin N → ℝ := Fin.init r'
    let cN : ℂ := c (Fin.last N)
    let rN : ℝ := r (Fin.last N)
    let rN' : ℝ := r' (Fin.last N)
    let ρ : ℝ := (rN' + rN) / 2
    have hrN'_pos : 0 < rN' := hr' (Fin.last N)
    have hρ_gt : rN' < ρ := by dsimp [ρ, rN', rN]; linarith [hrr (Fin.last N)]
    have hρ_lt : ρ < rN := by dsimp [ρ, rN', rN]; linarith [hrr (Fin.last N)]
    have hρ_pos : 0 < ρ := lt_trans hrN'_pos hρ_gt
    have hP_eq : polydiscSet c r = {w : Fin (N + 1) → ℂ | Fin.init w ∈ polydiscSet c' r0 ∧ ‖w (Fin.last N) - cN‖ < rN} := by
      ext w
      simp only [polydiscSet, mem_setOf_eq, c', r0, cN, rN]
      constructor
      · intro hw; exact ⟨fun j => hw j.castSucc, hw (Fin.last N)⟩
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases h2 h1 i
    -- Compactness bound M on closedPolydisc c' r0' × sphere cN ρ
    let K' : Set (Fin N → ℂ) := {z | ∀ j, ‖z j - c' j‖ ≤ r0' j}
    have hK'_comp : IsCompact K' := by
      have heq : K' = Set.univ.pi (fun j => closedBall (c' j) (r0' j)) := by
        ext z; simp [K', dist_eq_norm]
      rw [heq]
      exact isCompact_univ_pi fun j => isCompact_closedBall _ _
    have hK'_sub : K' ⊆ polydiscSet c' r0 := fun z hz j => lt_of_le_of_lt (hz j) (hrr j.castSucc)
    let K : Set ((Fin N → ℂ) × ℝ) := K' ×ˢ Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := hK'_comp.prod isCompact_Icc
    let γ : ℝ → ℂ := fun θ => cN + (ρ : ℂ) * Complex.exp (Complex.I * θ)
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hsnoc_in : ∀ z ∈ polydiscSet c' r0, ∀ θ : ℝ, Fin.snoc z (γ θ) ∈ polydiscSet c r := by
      intro z hz θ
      rw [hP_eq]
      refine ⟨by simpa only [Fin.init_snoc] using hz, ?_⟩
      simp only [Fin.snoc_last, γ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ_lt
    let snocMap : (Fin N → ℂ) × ℝ → (Fin (N + 1) → ℂ) := fun p => Fin.snoc p.1 (γ p.2)
    have hsnoc_cont : Continuous snocMap := by
      refine continuous_pi fun i => Fin.lastCases ?_ (fun j => ?_) i
      · have : (fun p : (Fin N → ℂ) × ℝ => snocMap p (Fin.last N)) = fun p => γ p.2 := by
          ext p; exact Fin.snoc_last _ _
        rw [this]; exact hγ_cont.comp continuous_snd
      · have : (fun p : (Fin N → ℂ) × ℝ => snocMap p j.castSucc) = fun p => p.1 j := by
          ext p; exact Fin.snoc_castSucc _ _ _
        rw [this]; exact (continuous_apply j).comp continuous_fst
    obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn
      (hf.continuousOn.comp hsnoc_cont.continuousOn (fun p hp => hsnoc_in p.1 (hK'_sub hp.1) p.2))
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have hM_bd : ∀ z ∈ K', ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ‖f (Fin.snoc z (γ θ))‖ ≤ M :=
      fun z hz θ hθ => le_trans (hM₀ (z, θ) ⟨hz, hθ⟩) (le_max_left M₀ 1)
    -- Taylor coefficients a m z' via circle integral
    let a : ℕ → (Fin N → ℂ) → ℂ := fun m z' =>
      ((2 * Real.pi : ℂ)⁻¹) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m * f (Fin.snoc z' (γ θ))
    have ha_cd : ∀ m : ℕ, ContDiffOn ℂ ∞ (a m) (polydiscSet c' r0) := fun m => by
      have h1 := contDiffOn_circleCoeff cN hρ_pos hρ_lt m (isOpen_polydiscSet c' r0) (hP_eq ▸ hf)
      exact contDiffOn_const.mul h1
    have ha_bd : ∀ m : ℕ, ∀ z' ∈ K', ‖a m z'‖ ≤ M / ρ ^ m := by
      intro m z' hz'
      dsimp only [a]
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have hInt : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m * f (Fin.snoc z' (γ θ))‖ ≤
          (ρ⁻¹ ^ m * M) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ_pos.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left (hM_bd z' hz' θ (Ioc_subset_Icc_self hθ)) (by positivity)
      rw [sub_zero, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hInt
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m * f (Fin.snoc z' (γ θ))‖
          ≤ (2 * Real.pi)⁻¹ * ((ρ⁻¹ ^ m * M) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hInt (by positivity)
        _ = M / ρ ^ m := by
            have hpi : 2 * Real.pi ≠ 0 := by positivity
            rw [inv_pow]
            field_simp [hpi, hρ_pos.ne']
    -- Power series expansion f (Fin.snoc z' w) = ∑' m, a m z' * (w - cN)^m
    have hseries : ∀ z' ∈ polydiscSet c' r0, ∀ w : ℂ, ‖w - cN‖ < ρ →
        HasSum (fun m : ℕ => a m z' * (w - cN) ^ m) (f (Fin.snoc z' w)) := by
      intro z' hz' w hw
      let f1 : ℂ → ℂ := fun ζ => f (Fin.snoc z' ζ)
      have hf1_diff : DifferentiableOn ℂ f1 (closedBall cN ρ) := by
        intro ζ hζ
        have hmem : Fin.snoc z' ζ ∈ polydiscSet c r := by
          rw [hP_eq]
          refine ⟨by simpa only [Fin.init_snoc] using hz', ?_⟩
          simp only [Fin.snoc_last]
          exact lt_of_le_of_lt (mem_closedBall_iff_norm.mp hζ) hρ_lt
        have hfd_at : DifferentiableAt ℂ f (Fin.snoc z' ζ) :=
          (hf.contDiffAt ((isOpen_polydiscSet c r).mem_nhds hmem)).differentiableAt (by simp)
        have hsnoc_diff : DifferentiableAt ℂ (fun t : ℂ => Fin.snoc (α := fun _ => ℂ) z' t) ζ := by
          have heq : (fun t : ℂ => Fin.snoc (α := fun _ => ℂ) z' t) =
              fun t => Fin.snoc z' 0 + Pi.single (M := fun _ => ℂ) (Fin.last N) t := by
            ext t i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Pi.single_apply]
          rw [heq]
          exact (differentiableAt_const _).add (ContinuousLinearMap.single ℂ (fun _ : Fin (N + 1) => ℂ) (Fin.last N)).differentiableAt
        exact (hfd_at.comp ζ hsnoc_diff).differentiableWithinAt
      let ρnn : NNReal := ⟨ρ, hρ_pos.le⟩
      have hps := hf1_diff.hasFPowerSeriesOnBall (R := ρnn) (show (0 : NNReal) < ρnn from hρ_pos)
      have hsum := hps.hasSum_sub (y := w) (by
        rw [Metric.mem_eball, edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hw)
      refine hsum.congr_fun fun m => ?_
      rw [cauchyPowerSeries_apply]
      have hρnn : (ρnn : ℝ) = ρ := rfl
      rw [hρnn]
      unfold circleIntegral
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap cN ρ) θ • (((w - cN) / (circleMap cN ρ θ - cN)) ^ m •
            ((circleMap cN ρ θ - cN)⁻¹ • f1 (circleMap cN ρ θ)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.I * (w - cN) ^ m * (((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m * f (Fin.snoc z' (γ θ))) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [deriv_circleMap, circleMap, smul_eq_mul, add_sub_cancel_left, zero_add, f1, γ]
        rw [mul_comm (θ : ℂ) Complex.I, div_eq_mul_inv, mul_pow]
        have hne : (ρ : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (Complex.exp_ne_zero _)
        have hcancel : ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ * ((ρ : ℂ) * Complex.exp (Complex.I * θ)) = 1 :=
          inv_mul_cancel₀ hne
        calc ((ρ : ℂ) * Complex.exp (Complex.I * θ) * Complex.I) *
              ((w - cN) ^ m * ((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m *
                (((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ * f (Fin.snoc z' (cN + (ρ : ℂ) * Complex.exp (Complex.I * θ)))))
            = Complex.I * (w - cN) ^ m * (((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ * ((ρ : ℂ) * Complex.exp (Complex.I * θ))) *
              (((ρ : ℂ) * Complex.exp (Complex.I * θ))⁻¹ ^ m * f (Fin.snoc z' (cN + (ρ : ℂ) * Complex.exp (Complex.I * θ)))) := by ring
          _ = _ := by rw [hcancel, mul_one]
      rw [hcongr, smul_eq_mul, intervalIntegral.integral_const_mul]
      dsimp only [a]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
      field_simp [hI, hpi]
    -- Choose truncation degree K so geometric tail < ε / 2
    let q_ratio : ℝ := rN' / ρ
    have hq_nonneg : 0 ≤ q_ratio := by dsimp [q_ratio]; positivity
    have hq_lt1 : q_ratio < 1 := (div_lt_one hρ_pos).mpr hρ_gt
    have hgeom : Tendsto (fun K : ℕ => M * q_ratio ^ K / (1 - q_ratio)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => q_ratio ^ K) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt1
      have h2 := (h1.const_mul M).div_const (1 - q_ratio)
      simpa using h2
    obtain ⟨K, hK⟩ := (hgeom.eventually (gt_mem_nhds (half_pos hε))).exists
    -- Approximate each a m (m < K) by entire p m on polydiscSet c' r0'
    let K'pos : ℝ := (K + 1 : ℝ)
    have happrox_each : ∀ m : ℕ, ∃ p : (Fin N → ℂ) → ℂ, ContDiff ℂ ∞ p ∧
        ∀ z' ∈ polydiscSet c' r0', ‖a m z' - p z'‖ < ε / (2 * K'pos * (1 + rN' ^ m)) := fun m =>
      ih c' r0 r0' (fun j => hr' j.castSucc) (fun j => hrr j.castSucc) (a m) (ha_cd m)
        (ε / (2 * K'pos * (1 + rN' ^ m))) (by positivity)
    choose p hp_cd hp_approx using happrox_each
    let g : (Fin (N + 1) → ℂ) → ℂ := fun z =>
      ∑ m ∈ Finset.range K, p m (Fin.init z) * (z (Fin.last N) - cN) ^ m
    refine ⟨g, ?_, ?_⟩
    · refine ContDiff.sum fun m _ => ?_
      have hinit : ContDiff ℂ ∞ (fun z : Fin (N + 1) → ℂ => Fin.init z) :=
        contDiff_pi.mpr fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) j.castSucc).contDiff
      have hlast : ContDiff ℂ ∞ (fun z : Fin (N + 1) → ℂ => z (Fin.last N) - cN) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) (Fin.last N)).contDiff).sub contDiff_const
      exact ((hp_cd m).comp hinit).mul (hlast.pow m)
    · intro z hz
      have hz'_in : Fin.init z ∈ polydiscSet c' r0' := fun j => hz j.castSucc
      have hz'_K : Fin.init z ∈ K' := fun j => (hz j.castSucc).le
      have hzN_lt : ‖z (Fin.last N) - cN‖ < rN' := hz (Fin.last N)
      have hsnoc_z : Fin.snoc (Fin.init z) (z (Fin.last N)) = z := Fin.snoc_init_self z
      have hs := hseries (Fin.init z) (hK'_sub hz'_K) (z (Fin.last N)) (lt_trans hzN_lt hρ_gt)
      rw [hsnoc_z] at hs
      have htsum_eq : f z = (∑ m ∈ Finset.range K, a m (Fin.init z) * (z (Fin.last N) - cN) ^ m) +
          ∑' m, a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K) := by
        rw [← hs.tsum_eq]
        exact (hs.summable.sum_add_tsum_nat_add K).symm
      rw [htsum_eq]
      dsimp only [g]
      have hsplit : ((∑ m ∈ Finset.range K, a m (Fin.init z) * (z (Fin.last N) - cN) ^ m) +
            ∑' m, a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K)) -
            ∑ m ∈ Finset.range K, p m (Fin.init z) * (z (Fin.last N) - cN) ^ m =
          (∑ m ∈ Finset.range K, (a m (Fin.init z) - p m (Fin.init z)) * (z (Fin.last N) - cN) ^ m) +
            ∑' m, a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K) := by
        rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsplit]
      -- Bound part 1 (< ε / 2)
      have hpart1 : ‖∑ m ∈ Finset.range K, (a m (Fin.init z) - p m (Fin.init z)) * (z (Fin.last N) - cN) ^ m‖ < ε / 2 := by
        calc ‖∑ m ∈ Finset.range K, (a m (Fin.init z) - p m (Fin.init z)) * (z (Fin.last N) - cN) ^ m‖
            ≤ ∑ m ∈ Finset.range K, ‖(a m (Fin.init z) - p m (Fin.init z)) * (z (Fin.last N) - cN) ^ m‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ Finset.range K, ε / (2 * K'pos) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul, norm_pow]
              have h1 := (hp_approx m (Fin.init z) hz'_in).le
              have h2 : ‖z (Fin.last N) - cN‖ ^ m ≤ 1 + rN' ^ m := by
                have := pow_le_pow_left₀ (norm_nonneg _) hzN_lt.le m
                linarith
              calc ‖a m (Fin.init z) - p m (Fin.init z)‖ * ‖z (Fin.last N) - cN‖ ^ m
                  ≤ (ε / (2 * K'pos * (1 + rN' ^ m))) * (1 + rN' ^ m) :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
                _ = ε / (2 * K'pos) := by
                    have hpos : 1 + rN' ^ m ≠ 0 := by positivity
                    field_simp [hpos]
          _ = (K : ℝ) * (ε / (2 * K'pos)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ < ε / 2 := by
              have hKlt : (K : ℝ) < K'pos := by dsimp [K'pos]; linarith
              have hKpos : 0 < K'pos := by dsimp [K'pos]; positivity
              have : (K : ℝ) * (ε / (2 * K'pos)) = (K / K'pos) * (ε / 2) := by ring
              rw [this]
              exact mul_lt_of_lt_one_left (half_pos hε) ((div_lt_one hKpos).mpr hKlt)
      -- Bound part 2 (< ε / 2)
      have hpart2 : ‖∑' m, a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K)‖ < ε / 2 := by
        have hterm : ∀ m : ℕ, ‖a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K)‖ ≤
            (M * q_ratio ^ K) * q_ratio ^ m := by
          intro m
          rw [norm_mul, norm_pow]
          have ha_m := ha_bd (m + K) (Fin.init z) hz'_K
          have hz_m : ‖z (Fin.last N) - cN‖ ^ (m + K) ≤ rN' ^ (m + K) :=
            pow_le_pow_left₀ (norm_nonneg _) hzN_lt.le (m + K)
          calc ‖a (m + K) (Fin.init z)‖ * ‖z (Fin.last N) - cN‖ ^ (m + K)
              ≤ (M / ρ ^ (m + K)) * rN' ^ (m + K) :=
                mul_le_mul ha_m hz_m (by positivity) (by positivity)
            _ = M * (rN' / ρ) ^ (m + K) := by
                have hdp : (rN' / ρ) ^ (m + K) = rN' ^ (m + K) / ρ ^ (m + K) := div_pow rN' ρ (m + K)
                rw [hdp]; ring
            _ = (M * q_ratio ^ K) * q_ratio ^ m := by dsimp only [q_ratio]; rw [pow_add]; ring
        have hsum_geom : Summable (fun m : ℕ => (M * q_ratio ^ K) * q_ratio ^ m) :=
          (summable_geometric_of_lt_one hq_nonneg hq_lt1).mul_left _
        have hle := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_geom hterm).norm
        have hle2 : (∑' m : ℕ, ‖a (m + K) (Fin.init z) * (z (Fin.last N) - cN) ^ (m + K)‖) ≤
            ∑' m : ℕ, (M * q_ratio ^ K) * q_ratio ^ m :=
          Summable.tsum_le_tsum hterm (Summable.of_norm_bounded hsum_geom hterm).norm hsum_geom
        have hval : (∑' m : ℕ, (M * q_ratio ^ K) * q_ratio ^ m) = M * q_ratio ^ K / (1 - q_ratio) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nonneg hq_lt1, div_eq_mul_inv]
        exact lt_of_le_of_lt (hle.trans (hle2.trans hval.le)) hK
      exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Full polydisc Dolbeault-Grothendieck lemma: every dbar-closed (0, q+1)-form on an open
polydisc is globally dbar-exact on the entire polydisc! -/
lemma dbar_solve_polydisc {N q : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (φ : Idx N (q + 1) → (Fin N → ℂ) → ℂ)
    (hφ_cd : ∀ I, ContDiffOn ℝ ∞ (φ I) (polydiscSet c r))
    (hφ_cl : ∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet c r, dbarForm φ K z = 0) :
    ∃ η : Idx N q → (Fin N → ℂ) → ℂ,
      (∀ I, ContDiffOn ℝ ∞ (η I) (polydiscSet c r)) ∧
      (∀ J : Idx N (q + 1), ∀ z ∈ polydiscSet c r, dbarForm η J z = φ J z) := by
  classical
  let rSeq : ℕ → Fin N → ℝ := fun n j => r j * (1 - (1 / 2 : ℝ) ^ (n + 2))
  have hrSeq_pos : ∀ n j, 0 < rSeq n j := fun n j => by
    dsimp [rSeq]
    have hpow : (1 / 2 : ℝ) ^ (n + 2) < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    exact mul_pos (hr j) (by linarith)
  have hrSeq_lt : ∀ n j, rSeq n j < r j := fun n j => by
    dsimp [rSeq]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
    nlinarith [hr j]
  have hrSeq_strict : ∀ n j, rSeq n j < rSeq (n + 1) j := fun n j => by
    dsimp [rSeq]
    have hpow : (1 / 2 : ℝ) ^ (n + 1 + 2) < (1 / 2 : ℝ) ^ (n + 2) :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (by omega)
    nlinarith [hr j]
  have hrSeq_mono : ∀ {a b : ℕ}, a ≤ b → ∀ j, rSeq a j ≤ rSeq b j := by
    intro a b hab j
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hrSeq_strict _ j).le
  let P : ℕ → Set (Fin N → ℂ) := fun n => polydiscSet c (rSeq n)
  have hP_open : ∀ n, IsOpen (P n) := fun n => isOpen_polydiscSet c (rSeq n)
  have hP_sub : ∀ n, P n ⊆ polydiscSet c r := fun n z hz j => lt_trans (hz j) (hrSeq_lt n j)
  have hP_mono : ∀ {a b : ℕ}, a ≤ b → P a ⊆ P b := fun hab z hz j => lt_of_lt_of_le (hz j) (hrSeq_mono hab j)
  have hP_cov : ∀ z ∈ polydiscSet c r, ∃ n : ℕ, z ∈ P n := by
    intro z hz
    have hlim : ∀ j : Fin N, Tendsto (fun n : ℕ => rSeq n j) atTop (𝓝 (r j)) := fun j => by
      have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 2)
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul (r j)
      simpa [rSeq] using h2
    have hev : ∀ j : Fin N, ∀ᶠ n in atTop, ‖z j - c j‖ < rSeq n j := fun j =>
      (hlim j).eventually (lt_mem_nhds (hz j))
    have hall : ∀ᶠ n in atTop, ∀ j : Fin N, ‖z j - c j‖ < rSeq n j :=
      Filter.eventually_all.mpr hev
    exact hall.exists
  -- Shrunk solution α n on P (n + 1)
  have hα_ex : ∀ n : ℕ, ∃ α : Idx N q → (Fin N → ℂ) → ℂ,
      (∀ I, ContDiffOn ℝ ∞ (α I) (P (n + 1))) ∧
      (∀ J : Idx N (q + 1), ∀ z ∈ P (n + 1), dbarForm α J z = φ J z) := fun n =>
    dbar_solve_shrunk c r (rSeq (n + 1)) (hrSeq_pos (n + 1)) (hrSeq_lt (n + 1)) φ hφ_cd hφ_cl
  choose α hα_cd hα_eq using hα_ex
  cases q with
  | succ q' =>
    -- Case q = q' + 1 ≥ 1: glue exact corrections using smooth product bump!
    let Good (n : ℕ) := {β : Idx N (q' + 1) → (Fin N → ℂ) → ℂ //
      (∀ I, ContDiffOn ℝ ∞ (β I) (P (n + 1))) ∧
      (∀ J : Idx N (q' + 2), ∀ z ∈ P (n + 1), dbarForm β J z = φ J z)}
    have hstep : ∀ n (b : Good n), ∃ b' : Good (n + 1),
        ∀ I, EqOn (b'.1 I) (b.1 I) (P n) := by
      intro n b
      let diff : Idx N (q' + 1) → (Fin N → ℂ) → ℂ := fun I z => α (n + 1) I z - b.1 I z
      have hdiff_cd : ∀ I, ContDiffOn ℝ ∞ (diff I) (P (n + 1)) := fun I =>
        ((hα_cd (n + 1) I).mono (hP_mono (Nat.le_succ _))).sub (b.2.1 I)
      have hdiff_cl : ∀ K : Idx N (q' + 2), ∀ z ∈ P (n + 1), dbarForm diff K z = 0 := by
        intro K z hz
        rw [dbarForm_sub (hP_open (n + 1)) (fun I => (hα_cd (n + 1) I).mono (hP_mono (Nat.le_succ _))) b.2.1 K hz,
          hα_eq (n + 1) K z (hP_mono (Nat.le_succ _) hz), b.2.2 K z hz, sub_self]
      let rHalf : Fin N → ℝ := fun j => (rSeq n j + rSeq (n + 1) j) / 2
      have hrHalf_gt : ∀ j, rSeq n j < rHalf j := fun j => by dsimp [rHalf]; linarith [hrSeq_strict n j]
      have hrHalf_lt : ∀ j, rHalf j < rSeq (n + 1) j := fun j => by dsimp [rHalf]; linarith [hrSeq_strict n j]
      have hrHalf_pos : ∀ j, 0 < rHalf j := fun j => lt_trans (hrSeq_pos n j) (hrHalf_gt j)
      obtain ⟨γ, hγ_cd, hγ_eq⟩ := dbar_solve_shrunk c (rSeq (n + 1)) rHalf hrHalf_pos hrHalf_lt diff hdiff_cd hdiff_cl
      -- Smooth cutoff ρ = 1 on P n, supported inside polydiscSet c rHalf
      have hbump : ∀ j : Fin N, ∃ (χ : ℂ → ℝ) (r₁ : ℝ), ContDiff ℝ ∞ χ ∧ rSeq n j < r₁ ∧ r₁ < rHalf j ∧
          (∀ w, ‖w - c j‖ ≤ rSeq n j → χ w = 1) ∧ (∀ w, r₁ ≤ ‖w - c j‖ → χ w = 0) :=
        fun j => exists_smooth_bump_disc (c j) (hrSeq_pos n j) (hrHalf_gt j)
      choose χ r₁ hχ_cd hr₁_gt hr₁_lt hχ_one hχ_zero using hbump
      let ρ : (Fin N → ℂ) → ℝ := fun z => ∏ j : Fin N, χ j (z j)
      have hρ_cd : ContDiff ℝ ∞ ρ := by
        have hfin : ∀ s : Finset (Fin N), ContDiff ℝ ∞ (fun z : Fin N → ℂ => ∏ j ∈ s, χ j (z j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using contDiff_const (c := (1 : ℝ))
          | insert a s ha ih =>
            have h1 : (fun z : Fin N → ℂ => ∏ j ∈ insert a s, χ j (z j)) =
                fun z => χ a (z a) * ∏ j ∈ s, χ j (z j) := by
              ext z; exact Finset.prod_insert ha
            rw [h1]
            exact ((hχ_cd a).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) a).contDiff).mul ih
        exact hfin Finset.univ
      let gammaTilde : Idx N q' → (Fin N → ℂ) → ℂ := fun I z =>
        if z ∈ polydiscSet c rHalf then (ρ z : ℂ) * γ I z else 0
      have hgammaTilde_cd : ∀ I, ContDiff ℝ ∞ (gammaTilde I) := by
        intro I
        rw [contDiff_iff_contDiffAt]
        intro z
        by_cases hz : z ∈ polydiscSet c rHalf
        · have hnhds : polydiscSet c rHalf ∈ 𝓝 z := (isOpen_polydiscSet c rHalf).mem_nhds hz
          have hmul : ContDiffAt ℝ ∞ (fun x => (ρ x : ℂ) * γ I x) z :=
            (Complex.ofRealCLM.contDiff.comp hρ_cd).contDiffAt.mul ((hγ_cd I).contDiffAt hnhds)
          exact hmul.congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun x hx => by dsimp only [gammaTilde]; exact if_pos hx)
        · have hex : ∃ j : Fin N, r₁ j < ‖z j - c j‖ := by
            have hnot : ¬ ∀ j, ‖z j - c j‖ < rHalf j := hz
            push Not at hnot
            obtain ⟨j, hj⟩ := hnot
            exact ⟨j, lt_of_lt_of_le (hr₁_lt j) hj⟩
          obtain ⟨j, hj⟩ := hex
          have hO : IsOpen {x : Fin N → ℂ | r₁ j < ‖x j - c j‖} :=
            isOpen_lt continuous_const (((continuous_apply j).sub continuous_const).norm)
          refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hO.mem_nhds hj) fun x hx => ?_)
          dsimp only [gammaTilde]
          split_ifs with hxh
          · have hρ0 : ρ x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (hχ_zero j (x j) (le_of_lt hx))
            rw [hρ0]; simp
          · rfl
      let β' : Idx N (q' + 1) → (Fin N → ℂ) → ℂ := fun I z => α (n + 1) I z - dbarForm gammaTilde I z
      have hβ'_cd : ∀ I, ContDiffOn ℝ ∞ (β' I) (P (n + 2)) := fun I =>
        (hα_cd (n + 1) I).sub (contDiffOn_dbarForm (hP_open (n + 2)) (fun K => (hgammaTilde_cd K).contDiffOn) I)
      have hβ'_eq : ∀ J : Idx N (q' + 2), ∀ z ∈ P (n + 2), dbarForm β' J z = φ J z := by
        intro J z hz
        rw [dbarForm_sub (hP_open (n + 2)) (hα_cd (n + 1))
            (fun I => contDiffOn_dbarForm (hP_open (n + 2)) (fun K => (hgammaTilde_cd K).contDiffOn) I) J hz,
          dbarForm_dbarForm (hP_open (n + 2)) (fun K => (hgammaTilde_cd K).contDiffOn) J hz,
          hα_eq (n + 1) J z hz, sub_zero]
      refine ⟨⟨β', hβ'_cd, hβ'_eq⟩, fun I z hz => ?_⟩
      have hgammaTilde_eq_γ : ∀ K, EqOn (gammaTilde K) (γ K) (P n) := fun K x hx => by
        have hxh : x ∈ polydiscSet c rHalf := fun j => lt_trans (hx j) (hrHalf_gt j)
        have hρ1 : ρ x = 1 := Finset.prod_eq_one fun j _ => hχ_one j (x j) (hx j).le
        dsimp only [gammaTilde]
        rw [if_pos hxh, hρ1, Complex.ofReal_one, one_mul]
      dsimp only [β']
      rw [dbarForm_congr (hP_open n) hgammaTilde_eq_γ I hz, hγ_eq I z (fun j => lt_trans (hz j) (hrHalf_gt j))]
      dsimp only [diff]
      ring
    choose stepFn hstep_eq using hstep
    let seq : ∀ n : ℕ, Good n := Nat.rec ⟨α 0, hα_cd 0, hα_eq 0⟩ stepFn
    have hseq_agree : ∀ {a b : ℕ}, a ≤ b → ∀ I, EqOn ((seq b).1 I) ((seq a).1 I) (P a) := by
      intro a b hab
      induction hab with
      | refl => intro I z _; rfl
      | step h ih =>
        rename_i b
        intro I z hz
        have h1 : (seq (b + 1)).1 I z = (seq b).1 I z :=
          hstep_eq b (seq b) I (hP_mono h hz)
        exact h1.trans (ih I hz)
    let η : Idx N (q' + 1) → (Fin N → ℂ) → ℂ := fun I z =>
      if h : z ∈ polydiscSet c r then (seq (Classical.choose (hP_cov z h))).1 I z else 0
    have hη_eqOn : ∀ n I, EqOn (η I) ((seq n).1 I) (P n) := by
      intro n I z hz
      have hzP : z ∈ polydiscSet c r := hP_sub n hz
      dsimp only [η]
      rw [dif_pos hzP]
      set m := Classical.choose (hP_cov z hzP)
      have hm : z ∈ P m := Classical.choose_spec (hP_cov z hzP)
      rcases le_total n m with hnm | hmn
      · exact hseq_agree hnm I hz
      · exact (hseq_agree hmn I hm).symm
    refine ⟨η, ?_, ?_⟩
    · intro I z hz
      obtain ⟨n, hn⟩ := hP_cov z hz
      have hcd : ContDiffAt ℝ ∞ ((seq n).1 I) z :=
        ((seq n).2.1 I).contDiffAt ((hP_open (n + 1)).mem_nhds (hP_mono (Nat.le_succ n) hn))
      exact (hcd.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hP_open n).mem_nhds hn) fun x hx => hη_eqOn n I hx)).contDiffWithinAt
    · intro J z hz
      obtain ⟨n, hn⟩ := hP_cov z hz
      rw [dbarForm_congr (hP_open n) (hη_eqOn n) J hn]
      exact (seq n).2.2 J z (hP_mono (Nat.le_succ n) hn)
  | zero =>
    -- Case q = 0: Runge/entire approximation + telescoping holomorphic series!
    let idx0 : Idx N 0 := ⟨∅, rfl⟩
    let Good0 (n : ℕ) := {β : (Fin N → ℂ) → ℂ //
      ContDiffOn ℝ ∞ β (P (n + 1)) ∧
      ∀ J : Idx N 1, ∀ z ∈ P (n + 1), dbarForm (fun _ => β) J z = φ J z}
    have hstep0 : ∀ n (b : Good0 n), ∃ b' : Good0 (n + 1),
        ContDiffOn ℂ ∞ (fun z => b'.1 z - b.1 z) (P (n + 1)) ∧
        ∀ z ∈ P n, ‖b'.1 z - b.1 z‖ < (1 / 2 : ℝ) ^ n := by
      intro n b
      let h : (Fin N → ℂ) → ℂ := fun z => α (n + 1) idx0 z - b.1 z
      have hh_cdR : ContDiffOn ℝ ∞ h (P (n + 1)) :=
        ((hα_cd (n + 1) idx0).mono (hP_mono (Nat.le_succ _))).sub b.2.1
      have hh_dbar : ∀ j : Fin N, ∀ z ∈ P (n + 1), dbar j h z = 0 := by
        intro j z hz
        let Jj : Idx N 1 := ⟨{j}, Finset.card_singleton j⟩
        have hd_eq : ∀ (f : (Fin N → ℂ) → ℂ), dbarForm (fun (_ : Idx N 0) => f) Jj z = dbar j f z := by
          intro f
          unfold dbarForm
          rw [Finset.sum_eq_single j]
          · rw [dif_pos (Finset.mem_singleton_self j)]
            have hsgn : sgn {j} j = 1 := by
              unfold sgn
              have : ({j} : Finset (Fin N)).filter (· < j) = ∅ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
                  iff_false, not_and]
                rintro rfl; exact lt_irrefl _
              rw [this]; simp
            rw [hsgn, one_mul]
          · intro k _ hkj
            rw [dif_neg (Finset.notMem_singleton.mpr hkj)]
          · intro hk; exact absurd (Finset.mem_univ j) hk
        have hα_idx : ∀ I : Idx N 0, α (n + 1) I = α (n + 1) idx0 := fun I => by
          congr 1; exact Subtype.ext (Finset.card_eq_zero.mp I.2)
        have h1 : dbar j (α (n + 1) idx0) z = φ Jj z := by
          rw [← hd_eq (α (n + 1) idx0)]
          have hcongr : dbarForm (fun (_ : Idx N 0) => α (n + 1) idx0) Jj z = dbarForm (α (n + 1)) Jj z :=
            dbarForm_congr (hP_open (n + 1)) (fun I x _ => by rw [hα_idx I]) Jj hz
          exact hcongr.trans (hα_eq (n + 1) Jj z (hP_mono (Nat.le_succ _) hz))
        have h2 : dbar j b.1 z = φ Jj z := by
          rw [← hd_eq b.1]
          exact b.2.2 Jj z hz
        have hd1 := (((hα_cd (n + 1) idx0).mono (hP_mono (Nat.le_succ _))).contDiffAt
          ((hP_open (n + 1)).mem_nhds hz)).differentiableAt (by simp)
        have hd2 := (b.2.1.contDiffAt ((hP_open (n + 1)).mem_nhds hz)).differentiableAt (by simp)
        change dbar j (α (n + 1) idx0 - b.1) z = 0
        rw [dbar_sub j hd1 hd2, h1, h2, sub_self]
      have hh_holo : ContDiffOn ℂ ∞ h (P (n + 1)) :=
        (contDiffOn_complex_iff_dbar (hP_open (n + 1))).mpr ⟨hh_cdR, hh_dbar⟩
      obtain ⟨p, hp_cd, hp_approx⟩ :=
        polydisc_entire_approx N c (rSeq (n + 1)) (rSeq n) (hrSeq_pos n) (hrSeq_strict n)
          h hh_holo ((1 / 2 : ℝ) ^ n) (by positivity)
      let β' : (Fin N → ℂ) → ℂ := fun z => α (n + 1) idx0 z - p z
      have hβ'_cd : ContDiffOn ℝ ∞ β' (P (n + 2)) :=
        (hα_cd (n + 1) idx0).sub (hp_cd.restrict_scalars ℝ).contDiffOn
      have hβ'_eq : ∀ J : Idx N 1, ∀ z ∈ P (n + 2), dbarForm (fun _ => β') J z = φ J z := by
        intro J z hz
        have hp_dbar0 : ∀ j : Fin N, ∀ x ∈ P (n + 2), dbar j p x = 0 :=
          ((contDiffOn_complex_iff_dbar (hP_open (n + 2))).mp hp_cd.contDiffOn).2
        have hp_form0 : dbarForm (fun (_ : Idx N 0) => p) J z = 0 := by
          unfold dbarForm
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hj
          · rw [hp_dbar0 j z hz, mul_zero]
          · rfl
        have hsub := dbarForm_sub (hP_open (n + 2))
          (fun _ => hα_cd (n + 1) idx0) (fun _ => (hp_cd.restrict_scalars ℝ).contDiffOn) J hz
        have hα_idx : ∀ I : Idx N 0, α (n + 1) I = α (n + 1) idx0 := fun I => by
          congr 1; exact Subtype.ext (Finset.card_eq_zero.mp I.2)
        have hcongr : dbarForm (fun (_ : Idx N 0) => α (n + 1) idx0) J z = dbarForm (α (n + 1)) J z :=
          dbarForm_congr (hP_open (n + 2)) (fun I x _ => by rw [hα_idx I]) J hz
        change dbarForm (fun _ x => α (n + 1) idx0 x - p x) J z = φ J z
        rw [hsub, hcongr, hα_eq (n + 1) J z hz, hp_form0, sub_zero]
      refine ⟨⟨β', hβ'_cd, hβ'_eq⟩, ?_, ?_⟩
      · have heq : (fun z => β' z - b.1 z) = fun z => h z - p z := by ext z; dsimp [β', h]; ring
        rw [heq]; exact hh_holo.sub hp_cd.contDiffOn
      · intro z hz
        have heq : β' z - b.1 z = h z - p z := by dsimp [β', h]; ring
        rw [heq]; exact hp_approx z hz
    choose stepFn0 hstep0_holo hstep0_bd using hstep0
    have hα0_idx : ∀ I : Idx N 0, α 0 I = α 0 idx0 := fun I => by
      congr 1; exact Subtype.ext (Finset.card_eq_zero.mp I.2)
    let b0 : Good0 0 := ⟨α 0 idx0, hα_cd 0 idx0, fun J z hz => by
      have hcongr : dbarForm (fun (_ : Idx N 0) => α 0 idx0) J z = dbarForm (α 0) J z :=
        dbarForm_congr (hP_open 1) (fun I x _ => by rw [hα0_idx I]) J hz
      exact hcongr.trans (hα_eq 0 J z hz)⟩
    let seq0 : ∀ n : ℕ, Good0 n := Nat.rec b0 stepFn0
    let diff0 : ℕ → (Fin N → ℂ) → ℂ := fun n z => (seq0 (n + 1)).1 z - (seq0 n).1 z
    have hdiff0_holo : ∀ n, ContDiffOn ℂ ∞ (diff0 n) (P (n + 1)) := fun n =>
      hstep0_holo n (seq0 n)
    have hdiff0_bd : ∀ n, ∀ z ∈ P n, ‖diff0 n z‖ ≤ (1 / 2 : ℝ) ^ n := fun n z hz =>
      (hstep0_bd n (seq0 n) z hz).le
    have htail_holo : ∀ m : ℕ, ContDiffOn ℂ ∞ (fun z => ∑' k : ℕ, diff0 (m + k) z) (P m) := fun m => by
      have hsum_u : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (m + k)) := by
        have : (fun k : ℕ => (1 / 2 : ℝ) ^ (m + k)) = fun k => (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
          ext k; rw [pow_add]
        rw [this]
        exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      refine contDiffOn_tsum_holo_infty (hP_open m) hsum_u ?_ ?_
      · intro k; exact (hdiff0_holo (m + k)).mono (hP_mono (by omega))
      · intro k z hz; exact hdiff0_bd (m + k) z (hP_mono (by omega) hz)
    let tailVal : ℕ → (Fin N → ℂ) → ℂ := fun m z => (seq0 m).1 z + ∑' k : ℕ, diff0 (m + k) z
    have htail_eq : ∀ {a b : ℕ}, a ≤ b → ∀ z ∈ P a, tailVal a z = tailVal b z := by
      intro a b hab
      induction hab with
      | refl => intro z _; rfl
      | step h ih =>
        rename_i b
        intro z hz
        rw [ih z hz]
        dsimp only [tailVal]
        have hsum_b : Summable (fun k : ℕ => diff0 (b + k) z) := by
          have hsum_u : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (b + k)) := by
            have : (fun k : ℕ => (1 / 2 : ℝ) ^ (b + k)) = fun k => (1 / 2 : ℝ) ^ b * (1 / 2 : ℝ) ^ k := by
              ext k; rw [pow_add]
            rw [this]
            exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
          exact Summable.of_norm_bounded hsum_u (fun k => hdiff0_bd (b + k) z (hP_mono (le_trans h (Nat.le_add_right b k)) hz))
        rw [hsum_b.tsum_eq_zero_add]
        have hshift : (∑' k : ℕ, diff0 (b + (k + 1)) z) = ∑' k : ℕ, diff0 (b + 1 + k) z := by
          congr 1; ext k; congr 1; omega
        rw [hshift]
        simp only [add_zero]
        dsimp only [diff0]
        ring
    let η0 : (Fin N → ℂ) → ℂ := fun z =>
      if h : z ∈ polydiscSet c r then tailVal (Classical.choose (hP_cov z h)) z else 0
    have hη0_eqOn : ∀ m, EqOn η0 (tailVal m) (P m) := by
      intro m z hz
      have hzP : z ∈ polydiscSet c r := hP_sub m hz
      dsimp only [η0]
      rw [dif_pos hzP]
      set n := Classical.choose (hP_cov z hzP)
      have hn : z ∈ P n := Classical.choose_spec (hP_cov z hzP)
      rcases le_total m n with hmn | hnm
      · exact (htail_eq hmn z hz).symm
      · exact htail_eq hnm z hn
    refine ⟨fun _ => η0, ?_, ?_⟩
    · intro _ z hz
      obtain ⟨m, hm⟩ := hP_cov z hz
      have hcd : ContDiffOn ℝ ∞ (tailVal m) (P m) :=
        ((seq0 m).2.1.mono (hP_mono (Nat.le_succ m))).add (ContDiffOn.restrict_scalars ℝ (htail_holo m))
      exact ((hcd.contDiffAt ((hP_open m).mem_nhds hm)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hP_open m).mem_nhds hm) (hη0_eqOn m))).contDiffWithinAt
    · intro J z hz
      obtain ⟨m, hm⟩ := hP_cov z hz
      rw [dbarForm_congr (hP_open m) (fun _ => hη0_eqOn m) J hm]
      have htail_dbar0 : dbarForm (fun (_ : Idx N 0) x => ∑' k, diff0 (m + k) x) J z = 0 := by
        have hd0 := ((contDiffOn_complex_iff_dbar (hP_open m)).mp (htail_holo m)).2
        unfold dbarForm
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hj
        · rw [hd0 j z hm, mul_zero]
        · rfl
      have hadd := dbarForm_add (hP_open m)
        (fun _ => (seq0 m).2.1.mono (hP_mono (Nat.le_succ m)))
        (fun _ => ContDiffOn.restrict_scalars ℝ (htail_holo m)) J hm
      change dbarForm (fun _ x => (seq0 m).1 x + ∑' k, diff0 (m + k) x) J z = φ J z
      rw [hadd, htail_dbar0, add_zero]
      exact (seq0 m).2.2 J z (hP_mono (Nat.le_succ m) hm)


end AnalyticCore

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric

/-- Shorthand for the category of abelian sheaves on a topological space `X : TopCat.{0}`. -/
abbrev AbSh (X : TopCat.{0}) :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

/-- Helper to view an `Opens X` as a `TopCat.{0}`. -/
def opensTop {X : TopCat.{0}} (U : Opens X) : TopCat.{0} := TopCat.of ↥U

/-! Section 0: Helper utilities for `Ext`, `freeSheaf`, `H'`, `H` -/

lemma subsingleton_ext_of_isZero_left {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {P F : C} (hP : IsZero P) (n : ℕ) : Subsingleton (Abelian.Ext P F n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : x = (Abelian.Ext.mk₀ (𝟙 P)).comp x (zero_add n) := by simp
  rw [h1, hP.eq_of_src (𝟙 P) 0, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]

lemma subsingleton_ext_of_injective {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P F : C) [Injective F] (n : ℕ) : Subsingleton (Abelian.Ext P F (n + 1)) :=
  subsingleton_of_forall_eq 0 fun x => Abelian.Ext.eq_zero_of_injective x

/-- Free abelian sheaf represented by an open `U`. -/
noncomputable abbrev freeSheaf {X : TopCat.{0}} (U : Opens X) : AbSh X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- Constant sheaf `ℤ` (using `ULift ℤ` to match `Sheaf.H`). -/
noncomputable abbrev constZ (X : TopCat.{0}) : AbSh X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of (ULift.{0} ℤ))

/-- Adjunction equivalence `Hom(freeSheaf U, F) ≃ F(U)`. -/
noncomputable def freeSheafHomEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃ F.obj.obj (op U) :=
  let e1 := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F
  let e2 : ((yoneda.obj U ⋙ AddCommGrpCat.free) ⟶ F.obj) ≃
      (yoneda.obj U ⟶ F.obj ⋙ forget AddCommGrpCat.{0}) :=
    (AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv _ _
  let e3 := yonedaEquiv (F := F.obj ⋙ forget AddCommGrpCat.{0}) (X := U)
  e1.trans (e2.trans e3)

lemma freeSheafHomEquiv_apply {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomEquiv U F f =
      (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
        _ F f).app (op U)) (FreeAbelianGroup.of (𝟙 U)) := by
  dsimp [freeSheafHomEquiv, yonedaEquiv]
  rfl

lemma freeSheafHomEquiv_add {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (f g : freeSheaf U ⟶ F) :
    freeSheafHomEquiv U F (f + g) = freeSheafHomEquiv U F f + freeSheafHomEquiv U F g := by
  simp only [freeSheafHomEquiv_apply]
  have h := ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homAddEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F).map_add f g
  exact congrArg (fun k => (k.app (op U)) (FreeAbelianGroup.of (𝟙 U))) h

/-- Additive equivalence `Hom(freeSheaf U, F) ≃+ F(U)`. -/
noncomputable def freeSheafHomAddEquiv {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) : (freeSheaf U ⟶ F) ≃+ F.obj.obj (op U) :=
  AddEquiv.mk' (freeSheafHomEquiv U F) (freeSheafHomEquiv_add U F)

lemma freeSheafHomAddEquiv_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv U G (f ≫ φ) = φ.hom.app (op U) (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv U G (f ≫ φ) = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_right]
  rfl

lemma freeSheafHomAddEquiv_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U)
    (F : AbSh X) (f : freeSheaf U ⟶ F) :
    freeSheafHomAddEquiv V F
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
        (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) ≫ f) =
      F.obj.map h.op (freeSheafHomAddEquiv U F f) := by
  change freeSheafHomEquiv V F _ = _
  simp only [freeSheafHomEquiv_apply]
  rw [Adjunction.homEquiv_naturality_left]
  set α := (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{0}).homEquiv
    (yoneda.obj U ⋙ AddCommGrpCat.free) F f
  have h1 := congrArg (fun k => k (FreeAbelianGroup.of (𝟙 U))) (α.naturality h.op)
  dsimp [NatTrans.comp_app, AddCommGrpCat.free_map_coe] at h1 ⊢
  change (α.app (op V)) (FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U))) =
    (F.obj.map h.op) ((α.app (op U)) (FreeAbelianGroup.of (𝟙 U))) at h1
  have h2 : FreeAbelianGroup.map (fun g : V ⟶ V => g ≫ h) (FreeAbelianGroup.of (𝟙 V)) =
      FreeAbelianGroup.of h := by simp [FreeAbelianGroup.map_of_apply]
  have h3 : FreeAbelianGroup.map (fun g : U ⟶ U => h ≫ g) (FreeAbelianGroup.of (𝟙 U)) =
      FreeAbelianGroup.of h := by simp [FreeAbelianGroup.map_of_apply]
  rw [h3] at h1
  exact h1

/-- `Ext^0` additive equivalence `F.H' 0 U ≃+ F(U)`. -/
noncomputable def H'_zero_equiv {X : TopCat.{0}} (F : AbSh X) (U : Opens X) :
    Abelian.Ext (freeSheaf U) F 0 ≃+ F.obj.obj (op U) :=
  Abelian.Ext.addEquiv₀.trans (freeSheafHomAddEquiv U F)

lemma H'_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X}
    (φ : F ⟶ G) (U : Opens X) (x : Abelian.Ext (freeSheaf U) F 0) :
    H'_zero_equiv G U (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op U) (H'_zero_equiv F U x) := by
  dsimp [H'_zero_equiv]
  have h : Abelian.Ext.addEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      Abelian.Ext.addEquiv₀ x ≫ φ := by
    apply (Abelian.Ext.mk₀_bijective (freeSheaf U) G).injective
    change Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0))) =
      Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x ≫ φ)
    rw [Abelian.Ext.mk₀_homEquiv₀_apply, ← Abelian.Ext.mk₀_comp_mk₀,
      Abelian.Ext.mk₀_homEquiv₀_apply]
  rw [h, freeSheafHomAddEquiv_naturality]

/-- `H` in degree 0 is equivalent to global sections. -/
noncomputable def H_zero_equiv {X : TopCat.{0}} (F : AbSh X) :
    Abelian.Ext (constZ X) F 0 ≃+ F.obj.obj (op (⊤ : Opens X)) :=
  CategoryTheory.Sheaf.H.equiv₀ F (isTerminalTop : IsTerminal (⊤ : Opens X))

lemma H_zero_equiv_naturality {X : TopCat.{0}} {F G : AbSh X}
    (φ : F ⟶ G) (x : Abelian.Ext (constZ X) F 0) :
    H_zero_equiv G (x.comp (Abelian.Ext.mk₀ φ) (zero_add 0)) =
      φ.hom.app (op (⊤ : Opens X)) (H_zero_equiv F x) := by
  have h := CategoryTheory.Sheaf.H.equiv₀_naturality (F := F) (G := G)
    (isTerminalTop : IsTerminal (⊤ : Opens X)) φ x
  rw [CategoryTheory.Sheaf.H.map_apply] at h
  exact h.symm

/-- Subsingleton transfer across an isomorphism of sheaves for `H`. -/
lemma subsingleton_H_of_iso {X : TopCat.{0}} {F G : AbSh X}
    (e : F ≅ G) (n : ℕ) (h : Subsingleton (G.H n)) : Subsingleton (F.H n) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x.comp (Abelian.Ext.mk₀ e.hom) (add_zero n) = 0 := h.elim _ 0
  have := congrArg (fun y : G.H n => y.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)) hx
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
    e.hom_inv_id] at this
  simpa using this

/-! Section 1: Empty case -/

theorem empty_case {X : TopCat.{0}} (F : AbSh X)
    (U : Opens X) (hU : IsEmpty ↥U) (n : ℕ) : Subsingleton (F.H' n U) := by
  have hbot : U = ⊥ := by
    ext x
    exact ⟨fun hx => (hU.false ⟨x, hx⟩).elim, False.elim⟩
  subst hbot
  have hzero : IsZero (freeSheaf (⊥ : Opens X)) := by
    rw [IsZero.iff_id_eq_zero]
    apply (freeSheafHomEquiv (⊥ : Opens X) (freeSheaf ⊥)).injective
    have hterm : IsTerminal ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      TopCat.Sheaf.isTerminalOfEmpty (X := X) (freeSheaf ⊥)
    have hsub : Subsingleton ((freeSheaf (⊥ : Opens X)).obj.obj (op (⊥ : Opens X))) :=
      ⟨fun a b => by
        have h := hterm.hom_ext
          (AddCommGrpCat.ofHom (zmultiplesHom _ a))
          (AddCommGrpCat.ofHom (zmultiplesHom _ b))
        simpa using congrArg (fun f => f (1 : ℤ)) h⟩
    exact hsub.elim _ _
  exact subsingleton_ext_of_isZero_left hzero n

/-! Section 2: `Injective → IsFlasque`, `IsFlasque` acyclicity, and restriction reduction -/

/-- `FreeAbelianGroup.map` is injective whenever the underlying map is injective. -/
lemma freeAbelianGroup_map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  classical
  intro a b hab
  by_cases hα : Nonempty α
  · let : Nonempty α := hα
    let g : β → FreeAbelianGroup α := fun y =>
      if h : ∃ x, f x = y then FreeAbelianGroup.of h.choose else 0
    have hgf : ∀ x : α, FreeAbelianGroup.lift g (FreeAbelianGroup.map f (FreeAbelianGroup.of x)) =
        FreeAbelianGroup.of x := by
      intro x
      simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of, g]
      have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
      rw [dif_pos hx, hf hx.choose_spec]
    have hcomp : FreeAbelianGroup.lift g ∘ FreeAbelianGroup.map f = id := by
      ext x
      have : (FreeAbelianGroup.lift g).comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ :=
        FreeAbelianGroup.lift_ext _ _ hgf
      exact DFunLike.congr_fun this x
    calc a = FreeAbelianGroup.lift g (FreeAbelianGroup.map f a) := (congrFun hcomp a).symm
      _ = FreeAbelianGroup.lift g (FreeAbelianGroup.map f b) := congrArg _ hab
      _ = b := congrFun hcomp b
  · have : IsEmpty α := not_nonempty_iff.mp hα
    exact Subsingleton.elim a b

/-- For `V ⟶ U` in `Opens X`, the induced morphism `freeSheaf V ⟶ freeSheaf U` is mono. -/
lemma mono_freeSheaf_map {X : TopCat.{0}} {V U : Opens X} (h : V ⟶ U) :
    Mono ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)) := by
  have hmono_pre : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    have : ∀ W, Mono ((Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free).app W) := fun W => by
      rw [AddCommGrpCat.mono_iff_injective]
      have hinj : Function.Injective ((yoneda.map h).app W) := fun f g _ => by
        exact Subsingleton.elim (α := W.unop ⟶ V) f g
      exact freeAbelianGroup_map_injective hinj
    exact NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono _

/-- Every injective abelian sheaf on a topological space is flasque. -/
instance isFlasque_of_injective {X : TopCat.{0}} (I : AbSh X)
    [Injective I] : TopCat.Presheaf.IsFlasque (X := X) I.obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    let h := i.unop
    let m := (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map
      (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)
    have : Mono m := mono_freeSheaf_map h
    let g : freeSheaf V.unop ⟶ I := (freeSheafHomAddEquiv V.unop I).symm s
    let f : freeSheaf U.unop ⟶ I := Injective.factorThru g m
    refine ⟨freeSheafHomAddEquiv U.unop I f, ?_⟩
    change I.obj.map h.op (freeSheafHomAddEquiv U.unop I f) = s
    rw [← freeSheafHomAddEquiv_map h I f, Injective.comp_factorThru]
    exact (freeSheafHomAddEquiv V.unop I).apply_symm_apply s

/-- Helper: `Ext` exactness for `S : ShortComplex` at `Ext P S.X₁ (k+1)` when `Ext P S.X₂ (k+1) = 0`. -/
lemma subsingleton_ext_X₁_of_ext_X₂_X₃ {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    (P : C) {S : ShortComplex C} (hS : S.ShortExact) (k : ℕ)
    (h₂ : Subsingleton (Abelian.Ext P S.X₂ (k + 1)))
    (h₃ : Subsingleton (Abelian.Ext P S.X₃ k)) :
    Subsingleton (Abelian.Ext P S.X₁ (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ P hS x (h₂.elim _ 0) (n₀ := k) rfl
  rw [h₃.elim y 0] at hy
  simpa using hy.symm

/-- Every flasque abelian sheaf has vanishing higher cohomology `H (k + 1)`. -/
theorem subsingleton_H_of_isFlasque {X : TopCat.{0}} :
    ∀ (k : ℕ) (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj],
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ X) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    have hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X))) :=
      (AddCommGrpCat.epi_iff_surjective _).mp
        (TopCat.Sheaf.IsFlasque.epi_of_shortExact (X := X) (U := ⊤) (S := S) hS)
    obtain ⟨t, ht⟩ := hsurj (H_zero_equiv S.X₃ y)
    let y' : Abelian.Ext (constZ X) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv S.X₃).injective
      rw [H_zero_equiv_naturality S.g y']
      simp [y', ht]
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    simp
  | succ k ih =>
    intro F hF
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := X) S.X₃.obj :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (X := X) (S := S) hS
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ X) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃)

/-- `sheafRestrict` preserves flasqueness. -/
instance isFlasque_sheafRestrict {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) [TopCat.Presheaf.IsFlasque (X := X) F.obj] :
    TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj F).obj where
  epi {_ _} i := by
    change Epi (F.obj.map _)
    infer_instance

/-- Helper: inclusion `U ↪ X` as a morphism in `TopCat.{0}`. -/
def opensIncl {X : TopCat.{0}} (U : Opens X) : TopCat.of ↥U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Forward image functor `Opens ↥U ⥤ Opens X`. -/
def opensImg {X : TopCat.{0}} (U : Opens X) : Opens (TopCat.of ↥U) ⥤ Opens X :=
  U.isOpenEmbedding.isOpenMap.functor

/-- Preimage of an open set in `X` under `U ↪ X`. -/
def opensPre {X : TopCat.{0}} (U : Opens X) (W : Opens X) : Opens (TopCat.of ↥U) :=
  ⟨Subtype.val ⁻¹' W.1, continuous_subtype_val.isOpen_preimage _ W.isOpen⟩

/-- Forward image inclusion `(opensImg U).obj (opensPre U W) ⟶ W`. -/
def opensImg_pre_le {X : TopCat.{0}} (U : Opens X) (W : Opens X) :
    (opensImg U).obj (opensPre U W) ⟶ W :=
  homOfLE fun z hz => by rcases hz with ⟨w, hw, rfl⟩; exact hw

lemma opensPre_img_eq {X : TopCat.{0}} (U : Opens X) (V : Opens (TopCat.of ↥U)) :
    V = opensPre U ((opensImg U).obj V) := by
  ext z
  constructor
  · intro hz; exact ⟨z, hz, rfl⟩
  · rintro ⟨w, hw, hwz⟩; exact (Subtype.ext hwz) ▸ hw

/-- Helper: presheaf underlying an abelian sheaf `F`. -/
abbrev shPre {X : TopCat.{0}} (F : AbSh X) : TopCat.Presheaf AddCommGrpCat.{0} X := F.obj

/-- Descend a compatible family of morphisms out of `F(V)` (for `y ∈ V`) to `F.stalk y`. -/
noncomputable def stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV)) :
    F.stalk y ⟶ A :=
  colimit.desc ((OpenNhds.inclusion y).op ⋙ F)
    { pt := A
      ι :=
        { app := fun V => f V.unop.1 V.unop.2
          naturality := fun V W i => by
            have h := hf (homOfLE i.unop.down.down) W.unop.2
            change F.map (homOfLE i.unop.down.down).op ≫ f W.unop.1 W.unop.2 =
              f V.unop.1 V.unop.2 ≫ 𝟙 A
            rw [Category.comp_id]
            exact h } }

@[simp]
lemma germ_stalkDesc {X : TopCat.{0}} (F : TopCat.Presheaf AddCommGrpCat.{0} X) (y : X)
    {A : AddCommGrpCat.{0}}
    (f : ∀ (V : Opens X), y ∈ V → (F.obj (op V) ⟶ A))
    (hf : ∀ {V W : Opens X} (i : V ⟶ W) (hV : y ∈ V), F.map i.op ≫ f V hV = f W (i.le hV))
    (V : Opens X) (hV : y ∈ V) :
    F.germ V y hV ≫ stalkDesc F y f hf = f V hV :=
  colimit.ι_desc (F := (OpenNhds.inclusion y).op ⋙ F)
    (c := { pt := A
            ι := { app := fun W => f W.unop.1 W.unop.2
                   naturality := fun W₁ W₂ i => by
                     have h := hf (homOfLE i.unop.down.down) W₂.unop.2
                     change F.map (homOfLE i.unop.down.down).op ≫ f W₂.unop.1 W₂.unop.2 =
                       f W₁.unop.1 W₁.unop.2 ≫ 𝟙 A
                     rw [Category.comp_id]
                     exact h } })
    (op (⟨V, hV⟩ : OpenNhds y))

/-- Helper: presheaf restriction of `F` to `TopCat.of ↥U`. -/
abbrev restrictPre {X : TopCat.{0}} (U : Opens X) (F : AbSh X) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥U) :=
  (U.sheafRestrict.obj F).obj

/-- Forward map on stalks from `restrictPre U F` at `y` to `F` at `y.val`. -/
noncomputable def stalkRestrictHom {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ⟶ (shPre F).stalk y.val :=
  stalkDesc (restrictPre U F) y
    (fun V hV => (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩)
    (fun i hV => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hV, rfl⟩)

@[simp]
lemma stalkRestrictHom_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (V : Opens (TopCat.of ↥U)) (hV : y ∈ V) :
    (restrictPre U F).germ V y hV ≫ stalkRestrictHom U F y =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
  germ_stalkDesc (restrictPre U F) y
    (fun W hW => (shPre F).germ ((opensImg U).obj W) y.val ⟨y, hW, rfl⟩)
    (fun i hW => (shPre F).germ_res ((opensImg U).map i) y.val ⟨y, hW, rfl⟩) V hV

private lemma stalkRestrictInv_compat {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    {V W : Opens X} (i : V ⟶ W) (hV : y.val ∈ V) :
    (shPre F).map i.op ≫
      ((shPre F).map (opensImg_pre_le U V).op ≫
        (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) := by
  let hle : opensPre U V ⟶ opensPre U W := homOfLE fun z hz => i.le hz
  have hcomm : (opensImg_pre_le U V) ≫ i = (opensImg U).map hle ≫ opensImg_pre_le U W :=
    Subsingleton.elim _ _
  have hm : (shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op =
      (shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op := by
    rw [← (shPre F).map_comp, ← (shPre F).map_comp, ← op_comp, ← op_comp, hcomm]
  have h1 : (shPre F).map ((opensImg U).map hle).op ≫
      (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) =
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
    TopCat.Presheaf.germ_res (restrictPre U F) hle y (show y ∈ opensPre U V from hV)
  calc (shPre F).map i.op ≫
          ((shPre F).map (opensImg_pre_le U V).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV))
      = ((shPre F).map i.op ≫ (shPre F).map (opensImg_pre_le U V).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          (Category.assoc _ _ _).symm
    _ = ((shPre F).map (opensImg_pre_le U W).op ≫ (shPre F).map ((opensImg U).map hle).op) ≫
          (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV) :=
          CategoryTheory.eq_whisker hm _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          ((shPre F).map ((opensImg U).map hle).op ≫
            (restrictPre U F).germ (opensPre U V) y (show y ∈ opensPre U V from hV)) :=
          Category.assoc _ _ _
    _ = (shPre F).map (opensImg_pre_le U W).op ≫
          (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from i.le hV) :=
          CategoryTheory.whisker_eq _ h1

/-- Inverse map on stalks from `F` at `y.val` to `restrictPre U F` at `y`. -/
noncomputable def stalkRestrictInv {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U) :
    (shPre F).stalk y.val ⟶ (restrictPre U F).stalk y :=
  stalkDesc (shPre F) y.val
    (fun W hW => (shPre F).map (opensImg_pre_le U W).op ≫
      (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW))
    (fun i hV => stalkRestrictInv_compat U F y i hV)

@[simp]
lemma stalkRestrictInv_germ {X : TopCat.{0}} (U : Opens X) (F : AbSh X) (y : ↥U)
    (W : Opens X) (hW : y.val ∈ W) :
    (shPre F).germ W y.val hW ≫ stalkRestrictInv U F y =
      (shPre F).map (opensImg_pre_le U W).op ≫
        (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) :=
  germ_stalkDesc (shPre F) y.val
    (fun W' hW' => (shPre F).map (opensImg_pre_le U W').op ≫
      (restrictPre U F).germ (opensPre U W') y (show y ∈ opensPre U W' from hW'))
    (fun i hV => stalkRestrictInv_compat U F y i hV) W hW

/-- Stalk of `U.sheafRestrict.obj F` at `y : U` is naturally isomorphic to stalk of `F` at `y.val`. -/
noncomputable def stalkRestrictIso {X : TopCat.{0}} (U : Opens X)
    (F : AbSh X) (y : ↥U) :
    (restrictPre U F).stalk y ≅ (shPre F).stalk y.val where
  hom := stalkRestrictHom U F y
  inv := stalkRestrictInv U F y
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, ← Category.assoc, stalkRestrictHom_germ]
    refine (stalkRestrictInv_germ U F y ((opensImg U).obj V) ⟨y, hV, rfl⟩).trans ?_
    have hVeq : V = opensPre U ((opensImg U).obj V) := opensPre_img_eq U V
    have hmap : (shPre F).map (opensImg_pre_le U ((opensImg U).obj V)).op =
        (restrictPre U F).map (eqToHom hVeq.symm).op := by
      change (shPre F).map _ = (shPre F).map ((opensImg U).map (eqToHom hVeq.symm)).op
      congr 2
    rw [hmap]
    exact TopCat.Presheaf.germ_res (restrictPre U F) (eqToHom hVeq.symm) y
      (show y ∈ opensPre U ((opensImg U).obj V) from hVeq ▸ hV)
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro W hW
    rw [Category.comp_id, ← Category.assoc]
    have h1 := stalkRestrictInv_germ U F y W hW
    have h2 := stalkRestrictHom_germ U F y (opensPre U W) (show y ∈ opensPre U W from hW)
    calc ((shPre F).germ W y.val hW ≫ stalkRestrictInv U F y) ≫ stalkRestrictHom U F y
        = ((shPre F).map (opensImg_pre_le U W).op ≫
            (restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW)) ≫
            stalkRestrictHom U F y := CategoryTheory.eq_whisker h1 _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            ((restrictPre U F).germ (opensPre U W) y (show y ∈ opensPre U W from hW) ≫
              stalkRestrictHom U F y) := Category.assoc _ _ _
      _ = (shPre F).map (opensImg_pre_le U W).op ≫
            (shPre F).germ ((opensImg U).obj (opensPre U W)) y.val ⟨y, hW, rfl⟩ :=
            CategoryTheory.whisker_eq _ h2
      _ = (shPre F).germ W y.val hW :=
            TopCat.Presheaf.germ_res (shPre F) (opensImg_pre_le U W) y.val ⟨y, hW, rfl⟩

lemma stalkRestrictIso_hom_naturality {X : TopCat.{0}} (U : Opens X)
    {F G : AbSh X} (φ : F ⟶ G) (y : ↥U) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom =
      (stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hV
  have h1 : (restrictPre U F).germ V y hV ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) =
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G).app (op V) ≫
        (restrictPre U G).germ V y hV :=
    TopCat.Presheaf.stalkFunctor_map_germ V y hV
      ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G)
  have h2 : (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map (φ.hom : shPre F ⟶ shPre G) =
      (φ.hom : shPre F ⟶ shPre G).app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    TopCat.Presheaf.stalkFunctor_map_germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩
      (φ.hom : shPre F ⟶ shPre G)
  have hgG : (restrictPre U G).germ V y hV ≫ (stalkRestrictIso U G y).hom =
      (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U G y V hV
  have hgF : (restrictPre U F).germ V y hV ≫ (stalkRestrictIso U F y).hom =
      (shPre F).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    stalkRestrictHom_germ U F y V hV
  have hleft : (restrictPre U F).germ V y hV ≫
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
        ((U.sheafRestrict.map φ).hom : restrictPre U F ⟶ restrictPre U G) ≫
        (stalkRestrictIso U G y).hom) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <|
      (CategoryTheory.eq_whisker h1 _).trans <|
        (Category.assoc _ _ _).trans (CategoryTheory.whisker_eq _ hgG)
  have hright : (restrictPre U F).germ V y hV ≫
      ((stalkRestrictIso U F y).hom ≫
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map
          (φ.hom : shPre F ⟶ shPre G)) =
      φ.hom.app (op ((opensImg U).obj V)) ≫
        (shPre G).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
    (Category.assoc _ _ _).symm.trans <| (CategoryTheory.eq_whisker hgF _).trans h2
  exact hleft.trans hright.symm

/-- `U.sheafRestrict` preserves zero morphisms. -/
instance sheafRestrict_preservesZero {X : TopCat.{0}} (U : Opens X) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).PreservesZeroMorphisms where
  map_zero _ _ := by ext V; rfl

/-- `TopCat.Sheaf.forget ⋙ stalkFunctor` preserves zero morphisms on `AbSh X`. -/
instance stalkFunctorComp_preservesZero {X : TopCat.{0}} (x : X) :
    (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).PreservesZeroMorphisms where
  map_zero F G := by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      ((TopCat.Sheaf.forget AddCommGrpCat.{0} X).map (0 : F ⟶ G)) = 0
    have hz : (TopCat.Sheaf.forget AddCommGrpCat.{0} X).map (0 : F ⟶ G) = 0 := rfl
    rw [hz]
    exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero F.obj G.obj

/-- Exactness of a short complex of abelian sheaves is equivalent to exactness on stalks. -/
lemma exact_iff_stalks {X : TopCat.{0}} (S : ShortComplex (AbSh X)) :
    S.Exact ↔ ∀ x : X,
      (ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map_zero S.X₁.obj S.X₃.obj)).Exact := by
  exact TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X))

/-- `U.sheafRestrict` preserves `ShortExact` sequences of abelian sheaves. -/
lemma sheafRestrict_shortExact {X : TopCat.{0}} (U : Opens X)
    {S : ShortComplex (AbSh X)} (hS : S.ShortExact) :
    (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).ShortExact := by
  have : Mono S.f := hS.mono_f
  have hmono : Mono ((S.map U.sheafRestrict).f) := by
    have hpre : Mono (U.sheafRestrict.map S.f).hom := by
      have hfm : Mono S.f.hom :=
        (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map_mono S.f
      have : ∀ W, Mono ((U.sheafRestrict.map S.f).hom.app W) := fun W => by
        change Mono (S.f.hom.app _)
        infer_instance
      exact NatTrans.mono_of_mono_app _
    exact (sheafToPresheaf (Opens.grothendieckTopology ↥U) AddCommGrpCat.{0}).mono_of_mono_map hpre
  have hexact : (S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).Exact := by
    apply (exact_iff_stalks (X := TopCat.of ↥U) (S.map (U.sheafRestrict (C := AddCommGrpCat.{0})))).mpr
    intro y
    have hX := (exact_iff_stalks S).mp hS.exact y.val
    let eS : ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.f).hom : restrictPre U S.X₁ ⟶ restrictPre U S.X₂))
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
          ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃))
        (by
          rw [← Functor.map_comp]
          have hz : (U.sheafRestrict.map S.f).hom ≫ (U.sheafRestrict.map S.g).hom = 0 :=
            congrArg (fun k : U.sheafRestrict.obj S.X₁ ⟶ U.sheafRestrict.obj S.X₃ => k.hom)
              (S.map U.sheafRestrict).zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero _ _) ≅
      ShortComplex.mk
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.f.hom)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom)
        (by
          rw [← Functor.map_comp]
          have hz : S.f.hom ≫ S.g.hom = 0 := congrArg (fun k : S.X₁ ⟶ S.X₃ => k.hom) S.zero
          rw [hz]
          exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_zero _ _) :=
      ShortComplex.isoMk (stalkRestrictIso U S.X₁ y)
        (stalkRestrictIso U S.X₂ y) (stalkRestrictIso U S.X₃ y)
        (stalkRestrictIso_hom_naturality U S.f y).symm
        (stalkRestrictIso_hom_naturality U S.g y).symm
    exact ShortComplex.exact_of_iso eS.symm hX
  have hepi : Epi ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g) := by
    have hloc : TopCat.Presheaf.IsLocallySurjective (X := TopCat.of ↥U)
        ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃) := by
      rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
      intro y
      have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
        ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := X) S.g).mpr hS.epi_g) y.val
      intro z
      obtain ⟨w, hw⟩ := hsurj ((stalkRestrictIso U S.X₃ y).hom z)
      refine ⟨(stalkRestrictIso U S.X₂ y).inv w, ?_⟩
      apply (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv.injective
      have hnat := ConcreteCategory.congr_hom (stalkRestrictIso_hom_naturality U S.g y)
        ((stalkRestrictIso U S.X₂ y).inv w)
      have h1 : (stalkRestrictIso U S.X₃ y).hom
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
            ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
            ((stalkRestrictIso U S.X₂ y).inv w)) =
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val).map S.g.hom
            ((stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w)) := hnat
      rw [show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y).map
              ((U.sheafRestrict.map S.g).hom : restrictPre U S.X₂ ⟶ restrictPre U S.X₃)
              ((stalkRestrictIso U S.X₂ y).inv w)) =
            (stalkRestrictIso U S.X₃ y).hom _ from rfl,
        show (stalkRestrictIso U S.X₃ y).addCommGroupIsoToAddEquiv z =
            (stalkRestrictIso U S.X₃ y).hom z from rfl, h1]
      rw [show (stalkRestrictIso U S.X₂ y).hom ((stalkRestrictIso U S.X₂ y).inv w) = w from
        ConcreteCategory.congr_hom (stalkRestrictIso U S.X₂ y).inv_hom_id w]
      exact hw
    exact (TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of ↥U)
      ((S.map (U.sheafRestrict (C := AddCommGrpCat.{0}))).g :
        (U.sheafRestrict.obj S.X₂ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)) ⟶
        (U.sheafRestrict.obj S.X₃ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ↥U)))).mp hloc
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

/-- Reduction: to prove `Subsingleton (F.H' (k+1) U)`, it suffices to prove
    `Subsingleton ((U.sheafRestrict.obj F).H (k+1))`. -/
theorem subsingleton_H'_of_subsingleton_H_restrict {X : TopCat.{0}} (U : Opens X) :
    ∀ (k : ℕ) (F : AbSh X),
      Subsingleton ((U.sheafRestrict.obj F).H (k + 1)) →
      Subsingleton (F.H' (k + 1) U) := by
  intro k
  induction k with
  | zero =>
    intro F hsub
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSU : (S.map U.sheafRestrict).ShortExact := sheafRestrict_shortExact U hS
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj I).obj := inferInstance
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (freeSheaf U) hS x
      (Abelian.Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    let q : S.X₃.obj.obj (op U) := H'_zero_equiv S.X₃ U y
    have heqTop : U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens ↥U) = U := by
      ext z
      constructor
      · rintro ⟨w, _, rfl⟩; exact w.2
      · intro hz; exact ⟨⟨z, hz⟩, trivial, rfl⟩
    let eTop : (U.isOpenEmbedding.isOpenMap.functor.obj (⊤ : Opens ↥U)) = U := heqTop
    let qU : (U.sheafRestrict.obj S.X₃).obj.obj (op (⊤ : Opens ↥U)) :=
      S.X₃.obj.map (eqToHom eTop).op q
    let q₀ : Abelian.Ext (constZ (TopCat.of ↥U)) (U.sheafRestrict.obj S.X₃) 0 :=
      (H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₃)).symm qU
    obtain ⟨t₀, ht₀⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥U)) hSU q₀
      (n₁ := 1) rfl (hsub.elim _ 0)
    let tU : (U.sheafRestrict.obj S.X₂).obj.obj (op (⊤ : Opens ↥U)) :=
      H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₂) t₀
    let t : S.X₂.obj.obj (op U) := S.X₂.obj.map (eqToHom eTop.symm).op tU
    let z : Abelian.Ext (freeSheaf U) S.X₂ 0 := (H'_zero_equiv S.X₂ U).symm t
    have hz : z.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H'_zero_equiv S.X₃ U).injective
      rw [H'_zero_equiv_naturality S.g U z]
      have hnat : (U.sheafRestrict.map S.g).hom.app (op (⊤ : Opens ↥U)) tU = qU := by
        have htU : tU = H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₂) t₀ := rfl
        rw [htU, ← H_zero_equiv_naturality (X := TopCat.of ↥U) (U.sheafRestrict.map S.g) t₀]
        exact (congrArg (H_zero_equiv (X := TopCat.of ↥U) (U.sheafRestrict.obj S.X₃)) ht₀).trans
          (by simp [q₀])
      simp only [z, AddEquiv.apply_symm_apply, t]
      have hsnat := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom eTop.symm).op) tU
      dsimp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at hsnat
      calc S.g.hom.app (op U) (S.X₂.obj.map (eqToHom eTop.symm).op tU)
          = S.X₃.obj.map (eqToHom eTop.symm).op ((U.sheafRestrict.map S.g).hom.app (op ⊤) tU) := hsnat
        _ = S.X₃.obj.map (eqToHom eTop.symm).op qU := congrArg _ hnat
        _ = q := by
            change (S.X₃.obj.map (eqToHom eTop).op ≫ S.X₃.obj.map (eqToHom eTop.symm).op) q = q
            rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
              S.X₃.obj.map_id]
            rfl
    rw [← hy, ← hz, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _
  | succ k ih =>
    intro F hsub
    let I : AbSh X := Injective.under F
    let ι : F ⟶ I := Injective.ι F
    let S : ShortComplex (AbSh X) :=
      ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel ι)
        mono_f := inferInstance
        epi_g := inferInstance }
    have hSU : (S.map U.sheafRestrict).ShortExact := sheafRestrict_shortExact U hS
    have : TopCat.Presheaf.IsFlasque (X := X) I.obj := inferInstance
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥U) (U.sheafRestrict.obj I).obj := inferInstance
    have hQsub : Subsingleton ((U.sheafRestrict.obj S.X₃).H (k + 1)) := by
      refine subsingleton_of_forall_eq 0 fun y => ?_
      obtain ⟨t, ht⟩ := Abelian.Ext.covariant_sequence_exact₃ (constZ (TopCat.of ↥U)) hSU y
        (n₁ := k + 2) rfl (hsub.elim _ 0)
      have hIsub := subsingleton_H_of_isFlasque (X := TopCat.of ↥U) k (U.sheafRestrict.obj I)
      have ht0 : t = 0 := hIsub.elim t 0
      rw [ht0, Abelian.Ext.zero_comp] at ht
      exact ht.symm
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (freeSheaf U) hS (k + 1)
      (subsingleton_ext_of_injective _ _ _) (ih S.X₃ hQsub)

/-! Section 2c: Constant sheaf commutes with open restriction -/

/-- The stalk of a constant presheaf at any point is isomorphic to the constant object. -/
noncomputable def constStalkIso {X : TopCat.{0}} (A : AddCommGrpCat.{0}) (x : X) :
    TopCat.Presheaf.stalk ((Functor.const (Opens X)ᵒᵖ).obj A) x ≅ A where
  hom := stalkDesc ((Functor.const (Opens X)ᵒᵖ).obj A) x
    (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _)
  inv := TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x (Set.mem_univ x)
  hom_inv_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro V hV
    rw [Category.comp_id, ← Category.assoc, germ_stalkDesc]
    exact (Category.id_comp _).trans
      (TopCat.Presheaf.germ_res ((Functor.const (Opens X)ᵒᵖ).obj A) (homOfLE le_top : V ⟶ ⊤) x hV).symm
  inv_hom_id := by
    exact germ_stalkDesc ((Functor.const (Opens X)ᵒᵖ).obj A) x
      (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _) ⊤ (Set.mem_univ x)

lemma isIso_of_stalk_isIso {X : TopCat.{0}} {F G : AbSh X} (β : F ⟶ G)
    (hst : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map β.hom)) :
    IsIso β :=
  (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso
    (F := (F : TopCat.Sheaf AddCommGrpCat.{0} X))
    (G := (G : TopCat.Sheaf AddCommGrpCat.{0} X)) β).mpr hst

/-- `constZ (TopCat.of ↥U) ≅ U.sheafRestrict.obj (constZ X)`. -/
noncomputable def constZ_restrict_iso {X : TopCat.{0}} (U : Opens X) :
    constZ (TopCat.of ↥U) ≅ U.sheafRestrict.obj (constZ X) := by
  let A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)
  let cU : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥U) := (Functor.const _).obj A
  let cX : TopCat.Presheaf AddCommGrpCat.{0} X := (Functor.const _).obj A
  let ηX : cX ⟶ (constZ X).obj :=
    CategoryTheory.toSheafify (Opens.grothendieckTopology X) cX
  let ηU : cU ⟶ (constZ (TopCat.of ↥U)).obj :=
    CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of ↥U)) cU
  let α : cU ⟶ restrictPre U (constZ X) :=
    { app := fun V => ηX.app (op ((opensImg U).obj V.unop))
      naturality := fun V W i => ηX.naturality ((opensImg U).map i.unop).op }
  let adj := sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of ↥U)) AddCommGrpCat.{0}
  let β : constZ (TopCat.of ↥U) ⟶ U.sheafRestrict.obj (constZ X) :=
    (adj.homEquiv cU (U.sheafRestrict.obj (constZ X))).symm α
  have hβ_comp : ηU ≫ β.hom = α := by
    exact (adj.homEquiv cU (U.sheafRestrict.obj (constZ X))).apply_symm_apply α
  have hst : ∀ y : TopCat.of ↥U,
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map β.hom) := by
    intro y
    have hηU : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map ηU) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} cU
    have hηX : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map ηX) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y.val AddCommGrpCat.{0} cX
    let stU := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := TopCat.of ↥U) y
    let stX := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (X := X) y.val
    let eR : stU.obj (restrictPre U (constZ X)) ≅ stX.obj (constZ X).obj :=
      stalkRestrictIso U (constZ X) y
    have hcomp : stU.map ηU ≫ (stU.map β.hom ≫ eR.hom) =
        (constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX := by
      have h1 : stU.map ηU ≫ (stU.map β.hom ≫ eR.hom) = stU.map α ≫ eR.hom := by
        rw [← Category.assoc, ← stU.map_comp, hβ_comp]
      rw [h1]
      apply TopCat.Presheaf.stalk_hom_ext
      intro V hV
      have hg1 : cU.germ V y hV ≫ stU.map α =
          α.app (op V) ≫ (restrictPre U (constZ X)).germ V y hV :=
        TopCat.Presheaf.stalkFunctor_map_germ V y hV α
      have hres1 : (restrictPre U (constZ X)).germ V y hV ≫ eR.hom =
          (shPre (constZ X)).germ ((opensImg U).obj V) y.val ⟨y, hV, rfl⟩ :=
        stalkRestrictHom_germ U (constZ X) y V hV
      have hres2 : cU.germ V y hV ≫ (constStalkIso A y).hom = 𝟙 A :=
        germ_stalkDesc cU y (fun _ _ => 𝟙 A) (fun _ _ => Category.id_comp _) V hV
      have h3 := ηX.naturality (homOfLE le_top : (opensImg U).obj V ⟶ ⊤).op
      have h4 := TopCat.Presheaf.germ_res (shPre (constZ X)) (homOfLE le_top : (opensImg U).obj V ⟶ ⊤)
        y.val ⟨y, hV, rfl⟩
      have h3' : ηX.app (op ((opensImg U).obj V)) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).map (homOfLE le_top : (opensImg U).obj V ⟶ ⊤).op := by
        simpa [cX] using h3
      have hL1 : cU.germ V y hV ≫ (stU.map α ≫ eR.hom) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).germ ⊤ y.val (Set.mem_univ y.val) :=
        (Category.assoc _ _ _).symm.trans <|
          (CategoryTheory.eq_whisker hg1 _).trans <|
            (Category.assoc _ _ _).trans <|
              (CategoryTheory.whisker_eq _ hres1).trans <|
                (CategoryTheory.eq_whisker h3' _).trans <|
                  (Category.assoc _ _ _).trans (CategoryTheory.whisker_eq _ h4)
      have hR1 : cU.germ V y hV ≫
          ((constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX) =
          ηX.app (op ⊤) ≫ (shPre (constZ X)).germ ⊤ y.val (Set.mem_univ y.val) :=
        (Category.assoc _ _ _).symm.trans <|
          (CategoryTheory.eq_whisker hres2 _).trans <|
            (Category.id_comp _).trans <|
              TopCat.Presheaf.stalkFunctor_map_germ ⊤ y.val (Set.mem_univ y.val) ηX
      exact hL1.trans hR1.symm
    have hR : IsIso ((constStalkIso A y).hom ≫ (constStalkIso A y.val).inv ≫ stX.map ηX) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hηX)
    have hL : IsIso (stU.map ηU ≫ (stU.map β.hom ≫ eR.hom)) :=
      hcomp ▸ hR
    have hMid : IsIso (stU.map β.hom ≫ eR.hom) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ (stU.map ηU) _ hηU hL
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (stU.map β.hom) eR.hom eR.isIso_hom hMid
  have : IsIso β := isIso_of_stalk_isIso β hst
  exact asIso β

/-! Section 3: Normalized Alexander–Spanier cochain sheaf and exactness -/

/-- Utility: two sections of an abelian sheaf agreeing on all stalks are equal. -/
lemma section_eq_of_germ_eq {X : TopCat.{0}} (F : AbSh X) {V : Opens X}
    {s t : F.obj.obj (op V)}
    (h : ∀ x : X, ∀ hx : x ∈ V, (shPre F).germ V x hx s = (shPre F).germ V x hx t) :
    s = t := by
  have hloc : ∀ x : X, ∀ hx : x ∈ V, ∃ (W : Opens X) (_ : x ∈ W) (hWV : W ≤ V),
      (shPre F).map (homOfLE hWV).op s = (shPre F).map (homOfLE hWV).op t := by
    intro x hx
    obtain ⟨W, hWx, i1, i2, heq⟩ := TopCat.Presheaf.germ_eq (shPre F) x hx hx s t (h x hx)
    exact ⟨W, hWx, i1.le, heq⟩
  choose W hWx hWV hWeq using hloc
  let cov : ↥V → Opens X := fun z => W z.1 z.2
  have hsup : iSup cov = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := Opens.mem_iSup.mp hx
      exact hWV z.1 z.2 hz
    · intro hx
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hWx x hx⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (X := X) F cov V (fun z => homOfLE (hWV z.1 z.2))
    (le_of_eq hsup.symm) s t fun z => hWeq z.1 z.2

/-- A morphism of abelian sheaves inducing injective maps on all stalks is a monomorphism. -/
lemma mono_of_stalk_injective {X : TopCat.{0}} {F G : AbSh X} (φ : F ⟶ G)
    (hinj : ∀ x : X, Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map φ.hom)) :
    Mono φ := by
  have hpre : Mono φ.hom := by
    have : ∀ V : (Opens X)ᵒᵖ, Mono (φ.hom.app V) := fun V => by
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      apply section_eq_of_germ_eq F
      intro x hx
      apply hinj x
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply, hab]
    exact NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).mono_of_mono_map hpre


/-- Godement presheaf `V ↦ ∏_{y ∈ V} F_y`. -/
noncomputable def godementPre {Y : TopCat.{0}} (F : AbSh Y) :
    TopCat.Presheaf AddCommGrpCat.{0} Y where
  obj V := AddCommGrpCat.of ((y : ↥V.unop) → (shPre F).stalk y.val)
  map {_ _} i := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun s y => s ⟨y.val, i.unop.le y.2⟩) (fun _ _ => rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Godement sheaf `G^0(F)`. -/
noncomputable def godementSheaf {Y : TopCat.{0}} (F : AbSh Y) : AbSh Y :=
  ⟨godementPre F, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (godementPre F)).mpr
    fun {ι} U sf hcompat => by
      have hex : ∀ y : ↥(iSup U), ∃ i : ι, y.val ∈ U i := fun y =>
        Opens.mem_iSup.mp y.2
      choose idx hidx using hex
      refine ⟨fun y => sf (idx y) ⟨y.val, hidx y⟩, ?_, ?_⟩
      · intro i
        funext z
        let y : ↥(iSup U) := ⟨z.val, Opens.mem_iSup.mpr ⟨i, z.2⟩⟩
        have hc := congrFun (hcompat (idx y) i) ⟨z.val, hidx y, z.2⟩
        exact hc
      · intro t ht
        funext y
        exact congrFun (ht (idx y)) ⟨y.val, hidx y⟩⟩

/-- Godement sheaf is flasque. -/
instance isFlasque_godementSheaf {Y : TopCat.{0}} (F : AbSh Y) :
    TopCat.Presheaf.IsFlasque (X := Y) (godementSheaf F).obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    classical
    refine ⟨fun y => if h : y.val ∈ V.unop then s ⟨y.val, h⟩ else 0, ?_⟩
    funext y
    change (if h : y.val ∈ V.unop then s ⟨y.val, h⟩ else 0) = s y
    rw [dif_pos y.2]

/-- Canonical inclusion `F ⟶ godementSheaf F`. -/
noncomputable def godementIncl {Y : TopCat.{0}} (F : AbSh Y) : F ⟶ godementSheaf F where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
        (fun s y => (shPre F).germ V.unop y.val y.2 s)
        (fun s t => funext fun y => map_add _ s t)
      naturality := fun V W i => by
        ext s; funext y
        exact TopCat.Presheaf.germ_res_apply (shPre F) i.unop y.val y.2 s }

instance godementIncl_mono {Y : TopCat.{0}} (F : AbSh Y) : Mono (godementIncl F) := by
  have : ∀ V, Mono ((godementIncl F).hom.app V) := fun V => by
    rw [AddCommGrpCat.mono_iff_injective]
    intro s t hst
    exact section_eq_of_germ_eq F fun x hx => congrFun hst ⟨x, hx⟩
  have hpre : Mono (godementIncl F).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).mono_of_mono_map hpre


/-- Dimension shifting: given an acyclic resolution `0 → F → A 0 → A 1 → ...`, vanishing
    of global cohomology in degree `k + 1` implies `Subsingleton (F.H (k + 1))`. -/
theorem subsingleton_H_of_acyclic_res {Y : TopCat.{0}} :
    ∀ (k : ℕ) (A : ℕ → AbSh Y) (d : ∀ q, A q ⟶ A (q + 1))
      (hd : ∀ q, d q ≫ d (q + 1) = 0),
      (∀ q, (ShortComplex.mk (d q) (d (q + 1)) (hd q)).Exact) →
      (∀ q m, Subsingleton ((A q).H (m + 1))) →
      ∀ (F : AbSh Y) (aug : F ⟶ A 0) [Mono aug]
        (haugd : aug ≫ d 0 = 0),
        (ShortComplex.mk aug (d 0) haugd).Exact →
      (∀ s : (A (k + 1)).obj.obj (op ⊤), (d (k + 1)).hom.app (op ⊤) s = 0 →
        ∃ t : (A k).obj.obj (op ⊤), (d k).hom.app (op ⊤) t = s) →
      Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro A d hd hex hacyc F aug hmono haugd hex0 hglob
    let S : ShortComplex (AbSh Y) := ShortComplex.mk aug (cokernel.π aug) (cokernel.condition aug)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel aug)
        mono_f := hmono
        epi_g := inferInstance }
    let j : cokernel aug ⟶ A 1 := cokernel.desc aug (d 0) haugd
    have hj_mono : Mono j := by
      apply mono_of_stalk_injective
      intro y
      have hst := (exact_iff_stalks _).mp hex0 y
      rw [ShortComplex.ab_exact_iff] at hst
      have hsurj : Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom) :=
        (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
          ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (cokernel.π aug)).mpr hS.epi_g) y
      rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro z hz
      obtain ⟨a, rfl⟩ := hsurj z
      have hda : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (d 0).hom a = 0 := by
        have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
          congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
        have hcomp := ConcreteCategory.congr_hom
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) a
        rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
        exact hcomp.symm.trans hz
      obtain ⟨b, hb⟩ := hst a hda
      rw [← hb]
      have hzero : aug.hom ≫ (cokernel.π aug).hom = 0 :=
        congrArg (fun k : F ⟶ cokernel aug => k.hom) (cokernel.condition aug)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hzero) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero] at hcomp
      exact hcomp
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ Y) hS x
      ((hacyc 0 0).elim _ 0) (n₀ := 0) rfl
    let z : (cokernel aug).obj.obj (op ⊤) := H_zero_equiv (cokernel aug) y
    let s : (A 1).obj.obj (op ⊤) := j.hom.app (op ⊤) z
    have hs0 : (d 1).hom.app (op ⊤) s = 0 := by
      have hj1 : j ≫ d 1 = 0 := by
        apply coequalizer.hom_ext
        rw [← Category.assoc, cokernel.π_desc, hd 0, Limits.comp_zero]
      exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op ⊤)) hj1) z
    obtain ⟨t, ht⟩ := hglob s hs0
    have ht_z : (cokernel.π aug).hom.app (op ⊤) t = z := by
      have hjm : Mono (j.hom.app (op ⊤)) := by
        have : Mono j.hom := (sheafToPresheaf _ _).map_mono j
        infer_instance
      apply ((AddCommGrpCat.mono_iff_injective _).mp hjm)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (fun k => k.hom.app (op ⊤)) (cokernel.π_desc aug (d 0) haugd)) t
      exact hcomp.trans ht
    let y' : Abelian.Ext (constZ Y) (A 0) 0 := (H_zero_equiv (A 0)).symm t
    have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
      apply (H_zero_equiv (cokernel aug)).injective
      rw [H_zero_equiv_naturality S.g y']
      dsimp only [y']
      rw [AddEquiv.apply_symm_apply]
      exact ht_z
    rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
    exact Abelian.Ext.comp_zero _ _ _ _ _
  | succ k ih =>
    intro A d hd hex hacyc F aug hmono haugd hex0 hglob
    let S : ShortComplex (AbSh Y) := ShortComplex.mk aug (cokernel.π aug) (cokernel.condition aug)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel aug)
        mono_f := hmono
        epi_g := inferInstance }
    let j : cokernel aug ⟶ A 1 := cokernel.desc aug (d 0) haugd
    have hj_mono : Mono j := by
      apply mono_of_stalk_injective
      intro y
      have hst := (exact_iff_stalks _).mp hex0 y
      rw [ShortComplex.ab_exact_iff] at hst
      have hsurj : Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom) :=
        (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
          ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) (cokernel.π aug)).mpr hS.epi_g) y
      rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
      intro z hz
      obtain ⟨a, rfl⟩ := hsurj z
      have hda : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (d 0).hom a = 0 := by
        have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
          congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
        have hcomp := ConcreteCategory.congr_hom
          (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) a
        rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
        exact hcomp.symm.trans hz
      obtain ⟨b, hb⟩ := hst a hda
      rw [← hb]
      have hzero : aug.hom ≫ (cokernel.π aug).hom = 0 :=
        congrArg (fun k : F ⟶ cokernel aug => k.hom) (cokernel.condition aug)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hzero) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply,
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_zero] at hcomp
      exact hcomp
    have hjd : j ≫ d 1 = 0 := by
      apply coequalizer.hom_ext
      rw [← Category.assoc, cokernel.π_desc, hd 0, Limits.comp_zero]
    have hex1 : (ShortComplex.mk j (d 1) hjd).Exact := by
      rw [exact_iff_stalks]
      intro y
      have hst := (exact_iff_stalks _).mp (hex 0) y
      rw [ShortComplex.ab_exact_iff] at hst ⊢
      intro a ha
      obtain ⟨b, hb⟩ := hst a ha
      refine ⟨(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cokernel.π aug).hom b, ?_⟩
      have hπd : (cokernel.π aug).hom ≫ j.hom = (d 0).hom :=
        congrArg (fun k : A 0 ⟶ A 1 => k.hom) (cokernel.π_desc aug (d 0) haugd)
      have hcomp := ConcreteCategory.congr_hom
        (congrArg (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map hπd) b
      rw [(TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map_comp, ConcreteCategory.comp_apply] at hcomp
      exact hcomp.trans hb
    have hQsub : Subsingleton ((cokernel aug).H (k + 1)) := by
      exact ih (fun q => A (q + 1)) (fun q => d (q + 1))
        (fun q => hd (q + 1)) (fun q => hex (q + 1))
        (fun q m => hacyc (q + 1) m)
        (cokernel aug) j hjd hex1 hglob
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ Y) hS (k + 1)
      (hacyc 0 (k + 1)) hQsub



/-! Part C: Smooth-action sheaves (fine sheaves) and acyclicity -/

section FineSheafAcyclicity

abbrev SmoothReal {N : ℕ} (P : Opens (Fin N → ℂ)) : Type :=
  {φ : ↥P → ℝ // ContMDiff (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ, ℝ)) ∞ φ}

def smoothOne {N : ℕ} (P : Opens (Fin N → ℂ)) : SmoothReal P :=
  ⟨fun _ => 1, contMDiff_const⟩

def smoothZero {N : ℕ} (P : Opens (Fin N → ℂ)) : SmoothReal P :=
  ⟨fun _ => 0, contMDiff_const⟩

def smoothAdd {N : ℕ} {P : Opens (Fin N → ℂ)} (φ ψ : SmoothReal P) : SmoothReal P :=
  ⟨fun y => φ.1 y + ψ.1 y, φ.2.add ψ.2⟩

def smoothSum {N : ℕ} {P : Opens (Fin N → ℂ)} {ι : Type} [DecidableEq ι]
    (I : Finset ι) (φ : ι → SmoothReal P) : SmoothReal P :=
  ⟨fun y => ∑ i ∈ I, (φ i).1 y, by
    induction I using Finset.induction_on with
    | empty => simpa using contMDiff_const (c := (0 : ℝ))
    | insert a s ha ih =>
      have h1 : (fun y : ↥P => ∑ i ∈ insert a s, (φ i).1 y) =
          fun y => (φ a).1 y + ∑ i ∈ s, (φ i).1 y := by
        ext y; exact Finset.sum_insert ha
      rw [h1]
      exact (φ a).2.add ih⟩

class HasSmoothAction {N : ℕ} {P : Opens (Fin N → ℂ)} (F : AbSh (TopCat.of ↥P)) where
  act : SmoothReal P → (F ⟶ F)
  act_one : act (smoothOne P) = 𝟙 F
  act_zero : act (smoothZero P) = 0
  act_add : ∀ φ ψ : SmoothReal P, act (smoothAdd φ ψ) = act φ + act ψ
  act_congr : ∀ (φ ψ : SmoothReal P) (V : Opens (TopCat.of ↥P)),
    (∀ y ∈ V, φ.1 y = ψ.1 y) →
    ∀ s : F.obj.obj (op V), (act φ).hom.app (op V) s = (act ψ).hom.app (op V) s

lemma smoothAct_sum_finset {N : ℕ} {P : Opens (Fin N → ℂ)} (F : AbSh (TopCat.of ↥P))
    [HasSmoothAction F] {ι : Type} [DecidableEq ι]
    (I : Finset ι) (φ : ι → SmoothReal P)
    (V : Opens (TopCat.of ↥P)) (s : F.obj.obj (op V)) :
    ∑ i ∈ I, (HasSmoothAction.act (F := F) (φ i)).hom.app (op V) s =
      (HasSmoothAction.act (F := F) (smoothSum I φ)).hom.app (op V) s := by
  induction I using Finset.induction_on with
  | empty =>
    have h0 : smoothSum ∅ φ = smoothZero P := by
      apply Subtype.ext; ext y; simp [smoothSum, smoothZero]
    rw [Finset.sum_empty, h0, HasSmoothAction.act_zero (F := F)]
    rfl
  | insert a I ha ih =>
    have h1 : smoothSum (insert a I) φ = smoothAdd (φ a) (smoothSum I φ) := by
      apply Subtype.ext; ext y; simp [smoothSum, smoothAdd, Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ih, h1, HasSmoothAction.act_add (F := F)]
    rfl

noncomputable instance instHasSmoothActionGodement {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] : HasSmoothAction (godementSheaf F) where
  act φ :=
    { hom :=
        { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
            (fun s y => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
              (HasSmoothAction.act (F := F) φ).hom (s y))
            (fun s t => funext fun y => map_add _ (s y) (t y))
          naturality := fun _ _ _ => rfl } }
  act_one := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasSmoothAction.act (F := F) (smoothOne P)).hom (s y) = s y
    rw [HasSmoothAction.act_one (F := F)]
    exact ConcreteCategory.congr_hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_id _) (s y)
  act_zero := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasSmoothAction.act (F := F) (smoothZero P)).hom (s y) = 0
    rw [HasSmoothAction.act_zero (F := F)]
    exact ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_zero _ _) (s y)
  act_add φ ψ := by
    apply CategoryTheory.Sheaf.hom_ext
    ext V s; funext y
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
      (HasSmoothAction.act (F := F) (smoothAdd φ ψ)).hom (s y) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasSmoothAction.act (F := F) φ).hom (s y) +
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasSmoothAction.act (F := F) ψ).hom (s y)
    rw [HasSmoothAction.act_add (F := F) φ ψ]
    exact ConcreteCategory.congr_hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map_add
        (f := (HasSmoothAction.act (F := F) φ).hom)
        (g := (HasSmoothAction.act (F := F) ψ).hom)) (s y)
  act_congr φ ψ V hφψ s := by
    funext y
    obtain ⟨W, hWy, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (shPre F) (s y)
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasSmoothAction.act (F := F) φ).hom (s y) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y.val).map
        (HasSmoothAction.act (F := F) ψ).hom (s y)
    rw [← ht, TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply]
    let Z : Opens (TopCat.of ↥P) := W ⊓ V
    have hZy : y.val ∈ Z := ⟨hWy, y.2⟩
    rw [← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ W) y.val hZy,
      ← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ W) y.val hZy]
    congr 1
    have hnat1 := ConcreteCategory.congr_hom
      ((HasSmoothAction.act (F := F) φ).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    have hnat2 := ConcreteCategory.congr_hom
      ((HasSmoothAction.act (F := F) ψ).hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
    calc (shPre F).map (homOfLE inf_le_left : Z ⟶ W).op ((HasSmoothAction.act (F := F) φ).hom.app (op W) t)
        = (HasSmoothAction.act (F := F) φ).hom.app (op Z) ((shPre F).map (homOfLE inf_le_left : Z ⟶ W).op t) := hnat1.symm
      _ = (HasSmoothAction.act (F := F) ψ).hom.app (op Z) ((shPre F).map (homOfLE inf_le_left : Z ⟶ W).op t) :=
          HasSmoothAction.act_congr φ ψ Z (fun z hz => hφψ z hz.2) _
      _ = (shPre F).map (homOfLE inf_le_left : Z ⟶ W).op ((HasSmoothAction.act (F := F) ψ).hom.app (op W) t) := hnat2

lemma godementIncl_smoothAct {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] (φ : SmoothReal P) :
    HasSmoothAction.act (F := F) φ ≫ godementIncl F =
      godementIncl F ≫ HasSmoothAction.act (F := godementSheaf F) φ := by
  apply CategoryTheory.Sheaf.hom_ext
  ext V s; funext y
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply V.unop y.val y.2
    (HasSmoothAction.act (F := F) φ).hom s).symm

noncomputable def smoothCokerAct {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] (φ : SmoothReal P) :
    cokernel (godementIncl F) ⟶ cokernel (godementIncl F) :=
  cokernel.desc (godementIncl F)
    (HasSmoothAction.act (F := godementSheaf F) φ ≫ cokernel.π (godementIncl F))
    (by
      rw [← Category.assoc, ← godementIncl_smoothAct F φ, Category.assoc,
        cokernel.condition, Limits.comp_zero])

lemma π_smoothCokerAct {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] (φ : SmoothReal P) :
    cokernel.π (godementIncl F) ≫ smoothCokerAct F φ =
      HasSmoothAction.act (F := godementSheaf F) φ ≫ cokernel.π (godementIncl F) :=
  cokernel.π_desc _ _ _

lemma coker_act_add_aux {Y : TopCat.{0}} {A B : AbSh Y} (p : A ⟶ B) [Epi p]
    (f₁ f₂ f₁₂ : A ⟶ A) (g₁ g₂ g₁₂ : B ⟶ B)
    (hf : f₁₂ = f₁ + f₂)
    (h₁ : p ≫ g₁ = f₁ ≫ p) (h₂ : p ≫ g₂ = f₂ ≫ p) (h₁₂ : p ≫ g₁₂ = f₁₂ ≫ p) :
    g₁₂ = g₁ + g₂ := by
  apply (cancel_epi p).mp
  rw [h₁₂, hf, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]

lemma coker_act_congr_aux {Y : TopCat.{0}} {A B : AbSh Y} (p : A ⟶ B) [hp : Epi p]
    (f₁ f₂ : A ⟶ A) (g₁ g₂ : B ⟶ B)
    (h₁ : p ≫ g₁ = f₁ ≫ p) (h₂ : p ≫ g₂ = f₂ ≫ p)
    (V : Opens Y) (hfg : ∀ (Z : Opens Y), Z ≤ V → ∀ s : A.obj.obj (op Z),
      f₁.hom.app (op Z) s = f₂.hom.app (op Z) s)
    (s : B.obj.obj (op V)) :
    g₁.hom.app (op V) s = g₂.hom.app (op V) s := by
  apply section_eq_of_germ_eq
  intro y hy
  have hsurj : Function.Surjective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map p.hom) :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
      ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := Y) p).mpr hp) y
  obtain ⟨w, hw⟩ := hsurj ((shPre B).germ V y hy s)
  obtain ⟨W, hWy, t, ht⟩ := TopCat.Presheaf.exists_germ_eq (shPre A) w
  have hnat : ∀ (f : A ⟶ A) (g : B ⟶ B), p ≫ g = f ≫ p →
      (shPre B).germ V y hy (g.hom.app (op V) s) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map p.hom
        ((shPre A).germ W y hWy (f.hom.app (op W) t)) := by
    intro f g hpg
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply V y hy g.hom s, ← hw, ← ht]
    have hcomm : p.hom ≫ g.hom = f.hom ≫ p.hom :=
      congrArg (fun k : A ⟶ B => k.hom) hpg
    have hst := ConcreteCategory.congr_hom
      (congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map) hcomm)
      ((shPre A).germ W y hWy t)
    rw [Functor.map_comp, Functor.map_comp] at hst
    have hg1 := TopCat.Presheaf.stalkFunctor_map_germ_apply W y hWy f.hom t
    exact hst.trans (congrArg
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map p.hom) hg1)
  rw [hnat f₁ g₁ h₁, hnat f₂ g₂ h₂]
  congr 1
  let Z : Opens Y := W ⊓ V
  have hZy : y ∈ Z := ⟨hWy, hy⟩
  rw [← TopCat.Presheaf.germ_res_apply (shPre A) (homOfLE inf_le_left : Z ⟶ W) y hZy,
    ← TopCat.Presheaf.germ_res_apply (shPre A) (homOfLE inf_le_left : Z ⟶ W) y hZy]
  congr 1
  have hnat1 := ConcreteCategory.congr_hom
    (f₁.hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
  have hnat2 := ConcreteCategory.congr_hom
    (f₂.hom.naturality (homOfLE inf_le_left : Z ⟶ W).op) t
  calc (shPre A).map (homOfLE inf_le_left : Z ⟶ W).op (f₁.hom.app (op W) t)
      = f₁.hom.app (op Z) ((shPre A).map (homOfLE inf_le_left : Z ⟶ W).op t) := hnat1.symm
    _ = f₂.hom.app (op Z) ((shPre A).map (homOfLE inf_le_left : Z ⟶ W).op t) :=
        hfg Z inf_le_right _
    _ = (shPre A).map (homOfLE inf_le_left : Z ⟶ W).op (f₂.hom.app (op W) t) := hnat2

noncomputable instance instHasSmoothActionGodementCoker {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] : HasSmoothAction (cokernel (godementIncl F)) where
  act φ := smoothCokerAct F φ
  act_one := (cancel_epi (cokernel.π (godementIncl F))).mp <| by
    rw [π_smoothCokerAct, HasSmoothAction.act_one (F := godementSheaf F), Category.id_comp,
      Category.comp_id]
  act_zero := (cancel_epi (cokernel.π (godementIncl F))).mp <| by
    rw [π_smoothCokerAct, HasSmoothAction.act_zero (F := godementSheaf F),
      Limits.zero_comp, Limits.comp_zero]
  act_add φ ψ := coker_act_add_aux (cokernel.π (godementIncl F)) _ _ _ _ _ _
    (HasSmoothAction.act_add (F := godementSheaf F) φ ψ)
    (π_smoothCokerAct F φ) (π_smoothCokerAct F ψ) (π_smoothCokerAct F (smoothAdd φ ψ))
  act_congr φ ψ V hφψ s := coker_act_congr_aux (cokernel.π (godementIncl F)) _ _ _ _
    (π_smoothCokerAct F φ) (π_smoothCokerAct F ψ) V
    (fun Z hZV t => HasSmoothAction.act_congr (F := godementSheaf F) φ ψ Z
      (fun z hz => hφψ z (hZV hz)) t) s

lemma godementSheaf_sum_apply {Y : TopCat.{0}} (F : AbSh Y) (V : Opens Y)
    {ι : Type*} (J : Finset ι) (g : ι → (godementSheaf F).obj.obj (op V)) (z : ↥V) :
    (∑ i ∈ J, g i) z = ∑ i ∈ J, g i z :=
  Finset.sum_apply z J g

lemma epi_godement_cokernel_calc {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F]
    (s : (shPre (cokernel (godementIncl F))).obj (op ⊤))
    (V : Opens (TopCat.of ↥P))
    (U : ↥P → Opens (TopCat.of ↥P))
    (t₀ : ∀ i : ↥P, (godementSheaf F).obj.obj (op (U i)))
    (ht₀ : ∀ i : ↥P, (cokernel.π (godementIncl F)).hom.app (op (U i)) (t₀ i) =
      (shPre (cokernel (godementIncl F))).map (homOfLE le_top).op s)
    (ρFn : ↥P → SmoothReal P)
    (I : Finset ↥P) [DecidableEq ↥P]
    (hV_sub_U : ∀ i ∈ I, V ≤ U i)
    (t : (godementSheaf F).obj.obj (op ⊤))
    (ht' : (godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t =
      ∑ i ∈ I.attach, (HasSmoothAction.act (F := godementSheaf F) (ρFn i.1)).hom.app (op V)
        ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1)))
    (hsum_one : ∀ z ∈ V, (smoothSum I ρFn).1 z = (smoothOne P).1 z) :
    (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op
        ((cokernel.π (godementIncl F)).hom.app (op ⊤) t) =
      (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s := by
  have hpi_nat := ConcreteCategory.congr_hom
    ((cokernel.π (godementIncl F)).hom.naturality (homOfLE le_top : V ⟶ ⊤).op) t
  rw [show (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op
      ((cokernel.π (godementIncl F)).hom.app (op ⊤) t) =
      (cokernel.π (godementIncl F)).hom.app (op V)
        ((godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t) from hpi_nat.symm]
  calc (cokernel.π (godementIncl F)).hom.app (op V) ((godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t)
      = ∑ i ∈ I.attach, (cokernel.π (godementIncl F)).hom.app (op V)
          ((HasSmoothAction.act (F := godementSheaf F) (ρFn i.1)).hom.app (op V)
            ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) := by
          rw [ht', map_sum]
    _ = ∑ i ∈ I.attach, (HasSmoothAction.act (F := cokernel (godementIncl F)) (ρFn i.1)).hom.app (op V)
          ((cokernel.π (godementIncl F)).hom.app (op V)
            ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hπd : cokernel.π (godementIncl F) ≫
              HasSmoothAction.act (F := cokernel (godementIncl F)) (ρFn i.1) =
              HasSmoothAction.act (F := godementSheaf F) (ρFn i.1) ≫
                cokernel.π (godementIncl F) :=
            π_smoothCokerAct F (ρFn i.1)
          exact (ConcreteCategory.congr_hom
            (congrArg (fun k : godementSheaf F ⟶ cokernel (godementIncl F) => k.hom.app (op V)) hπd) _).symm
    _ = ∑ i ∈ I.attach, (HasSmoothAction.act (F := cokernel (godementIncl F)) (ρFn i.1)).hom.app (op V)
          ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          have hn := ConcreteCategory.congr_hom
            ((cokernel.π (godementIncl F)).hom.naturality (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op) (t₀ i.1)
          exact hn.trans <| (congrArg _ (ht₀ i.1)).trans <| by
            change ((shPre _).map (homOfLE le_top : U i.1 ⟶ ⊤).op ≫
              (shPre _).map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op) s = _
            rw [← (shPre _).map_comp]; rfl
    _ = ∑ i ∈ I, (HasSmoothAction.act (F := cokernel (godementIncl F)) (ρFn i)).hom.app (op V)
          ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
          Finset.sum_attach I (fun i =>
            (HasSmoothAction.act (F := cokernel (godementIncl F)) (ρFn i)).hom.app (op V)
              ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s))
    _ = (HasSmoothAction.act (F := cokernel (godementIncl F)) (smoothSum I ρFn)).hom.app (op V)
          ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
          smoothAct_sum_finset _ I ρFn V _
    _ = (HasSmoothAction.act (F := cokernel (godementIncl F)) (smoothOne P)).hom.app (op V)
          ((shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s) :=
          HasSmoothAction.act_congr _ _ V hsum_one _
    _ = (shPre (cokernel (godementIncl F))).map (homOfLE le_top : V ⟶ ⊤).op s := by
          rw [HasSmoothAction.act_one]; rfl

lemma godement_local_lift {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P))
    (s : (shPre (cokernel (godementIncl F))).obj (op ⊤)) (y : ↥P) :
    ∃ (U : Opens (TopCat.of ↥P)), y ∈ U ∧ ∃ t : (godementSheaf F).obj.obj (op U),
      (cokernel.π (godementIncl F)).hom.app (op U) t =
        (shPre (cokernel (godementIncl F))).map (homOfLE le_top).op s := by
  have hsurj := (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi (X := TopCat.of ↥P) (cokernel.π (godementIncl F))).mpr
      (inferInstance : Epi (cokernel.π (godementIncl F)))) y
  obtain ⟨w, hw⟩ := hsurj ((shPre (cokernel (godementIncl F))).germ ⊤ y (Set.mem_univ y) s)
  obtain ⟨U₀, hU₀y, t₀, rfl⟩ := TopCat.Presheaf.exists_germ_eq (godementSheaf F).obj w
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hw
  obtain ⟨U, hUy, iU₀, _, heq⟩ := TopCat.Presheaf.germ_eq (shPre (cokernel (godementIncl F)))
    y hU₀y (Set.mem_univ y) ((cokernel.π (godementIncl F)).hom.app (op U₀) t₀) s hw
  refine ⟨U, hUy, (godementSheaf F).obj.map iU₀.op t₀, ?_⟩
  have hnat := ConcreteCategory.congr_hom ((cokernel.π (godementIncl F)).hom.naturality iU₀.op) t₀
  exact hnat.trans heq

lemma godement_act_zero_outside_tsupport {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F]
    (φ : SmoothReal P) (z : ↥P) (hz : z ∉ tsupport φ.1) (w : (shPre F).stalk z) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z).map
      (HasSmoothAction.act (F := F) φ).hom w = 0 := by
  obtain ⟨O, hOz, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shPre F) w
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  let Z : Opens (TopCat.of ↥P) := O ⊓ ⟨(tsupport φ.1)ᶜ, (isClosed_tsupport _).isOpen_compl⟩
  have hZz : z ∈ Z := ⟨hOz, hz⟩
  rw [← TopCat.Presheaf.germ_res_apply (shPre F) (homOfLE inf_le_left : Z ⟶ O) z hZz]
  have hn := ConcreteCategory.congr_hom
    ((HasSmoothAction.act (F := F) φ).hom.naturality (homOfLE inf_le_left : Z ⟶ O).op) a
  have hcongr : (HasSmoothAction.act (F := F) φ).hom.app (op Z)
      ((shPre F).map (homOfLE inf_le_left : Z ⟶ O).op a) = 0 := by
    have h := HasSmoothAction.act_congr (F := F) φ (smoothZero P) Z
      (fun x hx => image_eq_zero_of_notMem_tsupport hx.2)
      ((shPre F).map (homOfLE inf_le_left : Z ⟶ O).op a)
    exact h.trans (ConcreteCategory.congr_hom
      (congrArg (fun k : F ⟶ F => k.hom.app (op Z)) (HasSmoothAction.act_zero (F := F))) _)
  exact (congrArg ((shPre F).germ Z z hZz) (hn.symm.trans hcongr)).trans (map_zero _)

lemma godement_smoothAct_eval {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F]
    (φ : SmoothReal P) {V U : Opens (TopCat.of ↥P)} (hVU : V ≤ U)
    (s : (godementSheaf F).obj.obj (op U)) (z : ↥V) :
    ((HasSmoothAction.act (F := godementSheaf F) φ).hom.app (op V)
      ((godementSheaf F).obj.map (homOfLE hVU : V ⟶ U).op s)) z =
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
      (HasSmoothAction.act (F := F) φ).hom (s ⟨z.val, hVU z.2⟩) := rfl

open scoped Classical in
lemma epi_godement_cokernel_ht' {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F]
    (U : ↥P → Opens (TopCat.of ↥P))
    (t₀ : ∀ i : ↥P, (godementSheaf F).obj.obj (op (U i)))
    (ρFn : ↥P → SmoothReal P)
    (htsupp_lf : LocallyFinite (fun i : ↥P => tsupport (ρFn i).1))
    (V : Opens (TopCat.of ↥P))
    (I : Finset ↥P)
    (hV_sub_U : ∀ i ∈ I, V ≤ U i)
    (hV_tsupp : ∀ z ∈ V, ∀ i, z ∈ tsupport (ρFn i).1 → i ∈ I)
    (t : (godementSheaf F).obj.obj (op ⊤))
    (ht_def : ∀ z : ↥(⊤ : Opens (TopCat.of ↥P)),
      t z = ∑ i ∈ (htsupp_lf.point_finite z.val).toFinset,
        if hz : z.val ∈ U i then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
        else 0) :
    (godementSheaf F).obj.map (homOfLE le_top : V ⟶ ⊤).op t =
    ∑ i ∈ I.attach, (HasSmoothAction.act (F := godementSheaf F) (ρFn i.1)).hom.app (op V)
      ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1)) := by
  funext z
  have hsub : (htsupp_lf.point_finite z.val).toFinset ⊆ I := fun i hi =>
    hV_tsupp z.val z.2 i ((htsupp_lf.point_finite z.val).mem_toFinset.mp hi)
  refine Eq.trans (ht_def ⟨z.val, trivial⟩) (Eq.trans ?_ (godementSheaf_sum_apply F V I.attach _ z).symm)
  have hs1 : ∑ i ∈ (htsupp_lf.point_finite z.val).toFinset,
        (if hz : z.val ∈ U i then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
        else 0) =
      ∑ i ∈ I,
        (if hz : z.val ∈ U i then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
        else 0) :=
    Finset.sum_subset hsub fun i _ hi => by
      split_ifs with hz
      · exact godement_act_zero_outside_tsupport F (ρFn i) z.val
          (fun h => hi ((htsupp_lf.point_finite z.val).mem_toFinset.mpr h)) _
      · rfl
  have hs2 : ∑ i ∈ I,
        (if hz : z.val ∈ U i then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
        else 0) =
      ∑ i ∈ I.attach,
        (if hz : z.val ∈ U i.1 then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i.1)).hom (t₀ i.1 ⟨z.val, hz⟩)
        else 0) :=
    (Finset.sum_attach I (fun i =>
      if hz : z.val ∈ U i then
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
          (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
      else 0)).symm
  have hs3 : ∑ i ∈ I.attach,
        (if hz : z.val ∈ U i.1 then
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
            (HasSmoothAction.act (F := F) (ρFn i.1)).hom (t₀ i.1 ⟨z.val, hz⟩)
        else 0) =
      ∑ i ∈ I.attach,
        ((HasSmoothAction.act (F := godementSheaf F) (ρFn i.1)).hom.app (op V)
          ((godementSheaf F).obj.map (homOfLE (hV_sub_U i.1 i.2) : V ⟶ U i.1).op (t₀ i.1))) z :=
    Finset.sum_congr rfl fun i _ => by
      rw [dif_pos (hV_sub_U i.1 i.2 z.2)]
      exact (godement_smoothAct_eval F (ρFn i.1) (hV_sub_U i.1 i.2) (t₀ i.1) z).symm
  exact hs1.trans (hs2.trans hs3)

lemma epi_godement_cokernel_smooth {N : ℕ} {P : Opens (Fin N → ℂ)}
    (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F] :
    Function.Surjective ((cokernel.π (godementIncl F)).hom.app (op (⊤ : Opens (TopCat.of ↥P)))) := by
  classical
  intro s
  choose U hUy t₀ ht₀ using godement_local_lift F s
  have : LocallyCompactSpace ↥P := P.isOpen.locallyCompactSpace
  have : SigmaCompactSpace ↥P := inferInstance
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Fin N → ℂ))
    (s := (Set.univ : Set ↥P)) isClosed_univ (fun y : ↥P => (U y).1) (fun y => (U y).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hUy y⟩)
  let ρFn : ↥P → SmoothReal P := fun i => ⟨fun y => ρ i y, (ρ i).contMDiff⟩
  have htsupp_lf : LocallyFinite (fun i : ↥P => tsupport (ρFn i).1) := ρ.locallyFinite.closure
  let t : (godementSheaf F).obj.obj (op (⊤ : Opens (TopCat.of ↥P))) := fun z =>
    ∑ i ∈ (htsupp_lf.point_finite z.val).toFinset,
      if hz : z.val ∈ U i then
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} z.val).map
          (HasSmoothAction.act (F := F) (ρFn i)).hom (t₀ i ⟨z.val, hz⟩)
      else 0
  refine ⟨t, ?_⟩
  apply section_eq_of_germ_eq
  intro y _
  obtain ⟨t₀_nhds, ht₀_mem, ht₀_fin⟩ := htsupp_lf y
  obtain ⟨V₀, hV₀sub, hV₀open, hV₀y⟩ := _root_.mem_nhds_iff.mp ht₀_mem
  have hV₀fin : { i : ↥P | (tsupport (ρFn i).1 ∩ V₀).Nonempty }.Finite :=
    ht₀_fin.subset fun i hi => hi.mono (Set.inter_subset_inter_right _ hV₀sub)
  let I : Finset ↥P := hV₀fin.toFinset.filter fun i => y ∈ tsupport (ρFn i).1
  have hI_mem : ∀ i, i ∈ I ↔ y ∈ tsupport (ρFn i).1 ∧ (tsupport (ρFn i).1 ∩ V₀).Nonempty := by
    intro i; simp [I, Set.Finite.mem_toFinset, and_comm]
  let Vset : Set ↥P := V₀ ∩ (⋂ i ∈ I, (U i).1) ∩
    (⋂ i ∈ hV₀fin.toFinset \ I, (tsupport (ρFn i).1)ᶜ)
  have hVopen : IsOpen Vset :=
    (hV₀open.inter (isOpen_biInter_finset fun i _ => (U i).isOpen)).inter
      (isOpen_biInter_finset fun i _ => isClosed_tsupport _ |>.isOpen_compl)
  have hVy : y ∈ Vset := by
    refine ⟨⟨hV₀y, Set.mem_iInter₂.mpr fun i hi => hρ i ((hI_mem i).mp hi).1⟩,
      Set.mem_iInter₂.mpr fun i hi => ?_⟩
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, I, Finset.mem_filter, not_and] at hi
    exact hi.2 hi.1
  let V : Opens (TopCat.of ↥P) := ⟨Vset, hVopen⟩
  have hV_sub_U : ∀ i ∈ I, V ≤ U i := fun i hi z hz =>
    Set.mem_iInter₂.mp hz.1.2 i hi
  have hV_tsupp : ∀ z ∈ V, ∀ i, z ∈ tsupport (ρFn i).1 → i ∈ I := by
    intro z hz i hicl
    have hiF : i ∈ hV₀fin.toFinset := hV₀fin.mem_toFinset.mpr ⟨z, hicl, hz.1.1⟩
    by_contra hni
    exact Set.mem_iInter₂.mp hz.2 i (Finset.mem_sdiff.mpr ⟨hiF, hni⟩) hicl
  have ht' := epi_godement_cokernel_ht' F U t₀ ρFn htsupp_lf V I hV_sub_U hV_tsupp t (fun _ => rfl)
  have hsum_one : ∀ z ∈ V, (smoothSum I ρFn).1 z = (smoothOne P).1 z := by
    intro z hz
    change (∑ i ∈ I, ρ i z) = 1
    have hsupp_sub : Function.support (fun i : ↥P => ρ i z) ⊆ (I : Set ↥P) := fun i hi =>
      hV_tsupp z hz i (subset_tsupport (ρ i) hi)
    rw [← finsum_eq_sum_of_support_subset _ hsupp_sub]
    exact ρ.sum_eq_one (Set.mem_univ z)
  have hres := epi_godement_cokernel_calc F s V U t₀ ht₀ ρFn I hV_sub_U t ht' hsum_one
  rw [← TopCat.Presheaf.germ_res_apply (shPre (cokernel (godementIncl F))) (homOfLE le_top : V ⟶ ⊤) y hVy,
    ← TopCat.Presheaf.germ_res_apply (shPre (cokernel (godementIncl F))) (homOfLE le_top : V ⟶ ⊤) y hVy]
  exact congrArg _ hres

lemma subsingleton_H_one_of_ses_surj {X : TopCat.{0}} (S : ShortComplex (AbSh X))
    (hS : S.ShortExact) (h2 : Subsingleton (S.X₂.H 1))
    (hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens X)))) :
    Subsingleton (S.X₁.H 1) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₁ (constZ X) hS x
    (h2.elim _ 0) (n₀ := 0) rfl
  obtain ⟨t, ht⟩ := hsurj (H_zero_equiv S.X₃ y)
  let y' : Abelian.Ext (constZ X) S.X₂ 0 := (H_zero_equiv S.X₂).symm t
  have hy' : y'.comp (Abelian.Ext.mk₀ S.g) (zero_add 0) = y := by
    apply (H_zero_equiv S.X₃).injective
    rw [H_zero_equiv_naturality S.g y']
    dsimp only [y']
    rw [AddEquiv.apply_symm_apply]
    exact ht
  rw [← hy, ← hy', Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass]
  exact Abelian.Ext.comp_zero _ _ _ _ _

theorem subsingleton_H_of_smoothAction {N : ℕ} {P : Opens (Fin N → ℂ)} :
    ∀ (k : ℕ) (F : AbSh (TopCat.of ↥P)) [HasSmoothAction F], Subsingleton (F.H (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    let S : ShortComplex (AbSh (TopCat.of ↥P)) :=
      ShortComplex.mk (godementIncl F) (cokernel.π (godementIncl F)) (cokernel.condition (godementIncl F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel (godementIncl F))
        mono_f := godementIncl_mono F
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥P) (godementSheaf F).obj := inferInstance
    exact subsingleton_H_one_of_ses_surj S hS
      (subsingleton_H_of_isFlasque (X := TopCat.of ↥P) 0 (godementSheaf F))
      (epi_godement_cokernel_smooth F)
  | succ k ih =>
    intro F hF
    let S : ShortComplex (AbSh (TopCat.of ↥P)) :=
      ShortComplex.mk (godementIncl F) (cokernel.π (godementIncl F)) (cokernel.condition (godementIncl F))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel (godementIncl F))
        mono_f := godementIncl_mono F
        epi_g := inferInstance }
    have : TopCat.Presheaf.IsFlasque (X := TopCat.of ↥P) (godementSheaf F).obj := inferInstance
    exact subsingleton_ext_X₁_of_ext_X₂_X₃ (constZ (TopCat.of ↥P)) hS (k + 1)
      (subsingleton_H_of_isFlasque (X := TopCat.of ↥P) (k + 1) (godementSheaf F))
      (@ih (cokernel (godementIncl F)) (instHasSmoothActionGodementCoker F))

end FineSheafAcyclicity

/-! Part D: Dolbeault Sheaf Resolution and Main Theorem -/

section DolbeaultResolution

def holoRawSheaf (N : ℕ) : AbSh (TopCat.of (Fin N → ℂ)) where
  obj := (smoothSheafCommRing (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) (Fin N → ℂ) ℂ).obj ⋙
    (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{0})]
    exact (smoothSheaf (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) (Fin N → ℂ) ℂ).property

def holoSheafIso (N : ℕ) :
    (presheafToSheaf (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ))) AddCommGrpCat.{0}).obj
      ((smoothSheafCommRing (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) (Fin N → ℂ) ℂ).obj ⋙
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0})) ≅
    holoRawSheaf N :=
  (sheafificationIso (holoRawSheaf N)).symm

open scoped Classical in
lemma contMDiff_iff_contDiffOn_open {N : ℕ} {U : Opens (Fin N → ℂ)} (f : ↥U → ℂ) :
    ContMDiff (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ f ↔
    ContDiffOn ℂ ∞ (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0)
      (U : Set (Fin N → ℂ)) := by
  classical
  let fExt : (Fin N → ℂ) → ℂ := fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0
  have hf_eq : f = fun y : ↥U => fExt y.1 := by funext y; simp [fExt, y.2]
  constructor
  · intro hf z hz
    have h1 : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ (fun y : ↥U => fExt y.1) ⟨z, hz⟩ :=
      hf_eq ▸ hf ⟨z, hz⟩
    have h2 : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ fExt z :=
      contMDiffAt_subtype_iff.mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  · intro hf y
    have hcd : ContDiffAt ℂ ∞ fExt y.1 := hf.contDiffAt (U.isOpen.mem_nhds y.2)
    have hmd : ContMDiffAt (𝓘(ℂ, Fin N → ℂ)) (𝓘(ℂ, ℂ)) ∞ fExt y.1 :=
      contMDiffAt_iff_contDiffAt.mpr hcd
    exact hf_eq.symm ▸ contMDiffAt_subtype_iff.mpr hmd

open scoped Classical in
lemma contMDiff_real_iff_contDiffOn_open {N : ℕ} {U : Opens (Fin N → ℂ)} (f : ↥U → ℝ) :
    ContMDiff (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ, ℝ)) ∞ f ↔
    ContDiffOn ℝ ∞ (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0)
      (U : Set (Fin N → ℂ)) := by
  classical
  let fExt : (Fin N → ℂ) → ℝ := fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f ⟨z, h⟩ else 0
  have hf_eq : f = fun y : ↥U => fExt y.1 := by funext y; simp [fExt, y.2]
  constructor
  · intro hf z hz
    have h1 : ContMDiffAt (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ, ℝ)) ∞ (fun y : ↥U => fExt y.1) ⟨z, hz⟩ :=
      hf_eq ▸ hf ⟨z, hz⟩
    have h2 : ContMDiffAt (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ, ℝ)) ∞ fExt z :=
      contMDiffAt_subtype_iff.mp h1
    exact (contMDiffAt_iff_contDiffAt.mp h2).contDiffWithinAt
  · intro hf y
    have hcd : ContDiffAt ℝ ∞ fExt y.1 := hf.contDiffAt (U.isOpen.mem_nhds y.2)
    have hmd : ContMDiffAt (𝓘(ℝ, Fin N → ℂ)) (𝓘(ℝ, ℝ)) ∞ fExt y.1 :=
      contMDiffAt_iff_contDiffAt.mpr hcd
    exact hf_eq.symm ▸ contMDiffAt_subtype_iff.mpr hmd

open scoped Classical in
def extV {N : ℕ} {P : Opens (Fin N → ℂ)} (V : Opens (TopCat.of ↥P)) (f : ↥V → ℂ) : (Fin N → ℂ) → ℂ :=
  fun z => if h : ∃ y : ↥V, y.1.1 = z then f (Classical.choose h) else 0

lemma extV_apply {N : ℕ} {P : Opens (Fin N → ℂ)} (V : Opens (TopCat.of ↥P)) (f : ↥V → ℂ) (y : ↥V) :
    extV V f y.1.1 = f y := by
  dsimp only [extV]
  have hex : ∃ w : ↥V, w.1.1 = y.1.1 := ⟨y, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact Subtype.ext (Subtype.ext (Classical.choose_spec hex))

lemma opensImg_mem_iff {N : ℕ} {P : Opens (Fin N → ℂ)} (V : Opens (TopCat.of ↥P)) (z : Fin N → ℂ) :
    z ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V : Set (Fin N → ℂ)) ↔ ∃ y : ↥V, y.1.1 = z := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩; exact ⟨w, hw, rfl⟩

lemma extV_eqOn_mono {N : ℕ} {P : Opens (Fin N → ℂ)} {W V : Opens (TopCat.of ↥P)} (h : W ≤ V)
    (f : ↥V → ℂ) :
    EqOn (extV W (fun y => f ⟨y.1, h y.2⟩)) (extV V f)
      ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W : Set (Fin N → ℂ)) := by
  intro z hz
  obtain ⟨y, rfl⟩ := (opensImg_mem_iff W z).mp hz
  rw [extV_apply W (fun y => f ⟨y.1, h y.2⟩) y]
  exact (extV_apply V f ⟨y.1, h y.2⟩).symm

def dolbeaultSubgroup {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) (V : Opens (TopCat.of ↥P)) :
    AddSubgroup (Idx N q → ↥V → ℂ) where
  carrier := {α | ∀ I, ContDiffOn ℝ ∞ (extV V (α I))
    ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V : Set (Fin N → ℂ))}
  zero_mem' _ := contDiffOn_const.congr fun z hz => by
    obtain ⟨y, rfl⟩ := (opensImg_mem_iff V z).mp hz
    exact extV_apply V _ y
  add_mem' ha hb I := ((ha I).add (hb I)).congr fun z hz => by
    obtain ⟨y, rfl⟩ := (opensImg_mem_iff V z).mp hz
    simp only [extV_apply]
    rfl
  neg_mem' ha I := (ha I).neg.congr fun z hz => by
    obtain ⟨y, rfl⟩ := (opensImg_mem_iff V z).mp hz
    simp only [extV_apply]
    rfl

abbrev DolbeaultSect {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) (V : Opens (TopCat.of ↥P)) : Type :=
  ↥(dolbeaultSubgroup P q V)

def dolbeaultPre {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of ↥P) where
  obj V := AddCommGrpCat.of (DolbeaultSect P q V.unop)
  map {V W} i := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun a => ⟨fun I y => a.1 I ⟨y.1, i.unop.le y.2⟩, fun I =>
      ((a.2 I).mono ((opensImg (X := TopCat.of (Fin N → ℂ)) P).map i.unop).le).congr
        (extV_eqOn_mono i.unop.le (a.1 I))⟩)
    (fun _ _ => rfl)
  map_id _ := by ext a; rfl
  map_comp _ _ := by ext a; rfl

def dolbeaultSheaf {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) : AbSh (TopCat.of ↥P) :=
  ⟨dolbeaultPre P q, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (dolbeaultPre P q)).mpr
    fun {ι} U sf hcompat => by
      have hex : ∀ y : ↥(iSup U), ∃ i : ι, y.val ∈ U i := fun y => Opens.mem_iSup.mp y.2
      choose idx hidx using hex
      let gluedFn : Idx N q → ↥(iSup U) → ℂ := fun I y => (sf (idx y)).1 I ⟨y.val, hidx y⟩
      have hglued_eq : ∀ i I (y : ↥(U i)), gluedFn I ⟨y.val, Opens.mem_iSup.mpr ⟨i, y.2⟩⟩ = (sf i).1 I y := by
        intro i I y
        let yS : ↥(iSup U) := ⟨y.val, Opens.mem_iSup.mpr ⟨i, y.2⟩⟩
        have hc := congrArg (fun a : DolbeaultSect P q (U (idx yS) ⊓ U i) => a.1 I ⟨y.val, hidx yS, y.2⟩)
          (hcompat (idx yS) i)
        exact hc
      have hglued_cd : ∀ I, ContDiffOn ℝ ∞ (extV (iSup U) (gluedFn I))
          ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj (iSup U) : Set (Fin N → ℂ)) := by
        intro I z hz
        obtain ⟨y, rfl⟩ := (opensImg_mem_iff (iSup U) z).mp hz
        let i := idx y
        have hUi_open : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj (U i) : Set (Fin N → ℂ)) :=
          ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj (U i)).isOpen
        have hzy : y.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj (U i) : Set (Fin N → ℂ)) :=
          (opensImg_mem_iff (U i) y.1.1).mpr ⟨⟨y.1, hidx y⟩, rfl⟩
        have hcd_i : ContDiffAt ℝ ∞ (extV (U i) ((sf i).1 I)) y.1.1 :=
          ((sf i).2 I).contDiffAt (hUi_open.mem_nhds hzy)
        refine (hcd_i.congr_of_eventuallyEq
          (Filter.eventually_of_mem (hUi_open.mem_nhds hzy) fun x hx => ?_)).contDiffWithinAt
        obtain ⟨w, rfl⟩ := (opensImg_mem_iff (U i) x).mp hx
        rw [extV_apply (U i) ((sf i).1 I) w,
          extV_apply (iSup U) (gluedFn I) ⟨w.1, Opens.mem_iSup.mpr ⟨i, w.2⟩⟩,
          hglued_eq i I w]
      refine ⟨⟨gluedFn, hglued_cd⟩, ?_, ?_⟩
      · intro i
        apply Subtype.ext; funext I y
        exact hglued_eq i I y
      · intro t ht
        apply Subtype.ext; funext I y
        have h := congrArg (fun a : DolbeaultSect P q (U (idx y)) => a.1 I ⟨y.1, hidx y⟩) (ht (idx y))
        exact h⟩

noncomputable instance instHasSmoothActionDolbeault {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) :
    HasSmoothAction (dolbeaultSheaf P q) where
  act φ :=
    { hom :=
        { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
            (fun a => ⟨fun I y => (φ.1 y.1 : ℂ) * a.1 I y, fun I => by
              classical
              have hφ_cd : ContDiffOn ℝ ∞ (fun z : Fin N → ℂ =>
                  if h : z ∈ (P : Set (Fin N → ℂ)) then φ.1 ⟨z, h⟩ else 0) (P : Set (Fin N → ℂ)) :=
                (contMDiff_real_iff_contDiffOn_open φ.1).mp φ.2
              have hsub : ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) ⊆ (P : Set (Fin N → ℂ)) := by
                rintro z ⟨w, _, rfl⟩; exact w.2
              have hmul_cd : ContDiffOn ℝ ∞ (fun z : Fin N → ℂ =>
                  ((if h : z ∈ (P : Set (Fin N → ℂ)) then φ.1 ⟨z, h⟩ else 0 : ℝ) : ℂ) * extV V.unop (a.1 I) z)
                  ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
                (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ_cd.mono hsub)).mul (a.2 I)
              refine hmul_cd.congr fun z hz => ?_
              obtain ⟨y, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
              rw [extV_apply V.unop (fun y => (φ.1 y.1 : ℂ) * a.1 I y) y, extV_apply V.unop (a.1 I) y]
              dsimp only
              have hyP : y.1.1 ∈ (P : Set (Fin N → ℂ)) := y.1.2
              rw [dif_pos hyP]⟩)
            (fun a b => by
              apply Subtype.ext; funext I y
              change (φ.1 y.1 : ℂ) * (a.1 I y + b.1 I y) =
                (φ.1 y.1 : ℂ) * a.1 I y + (φ.1 y.1 : ℂ) * b.1 I y
              ring)
          naturality := fun _ _ _ => by ext a; rfl } }
  act_one := by
    apply CategoryTheory.Sheaf.hom_ext; ext V a; apply Subtype.ext; funext I y
    change ((1 : ℝ) : ℂ) * a.1 I y = a.1 I y; simp
  act_zero := by
    apply CategoryTheory.Sheaf.hom_ext; ext V a; apply Subtype.ext; funext I y
    change ((0 : ℝ) : ℂ) * a.1 I y = 0; simp
  act_add φ ψ := by
    apply CategoryTheory.Sheaf.hom_ext; ext V a; apply Subtype.ext; funext I y
    change ((φ.1 y.1 + ψ.1 y.1 : ℝ) : ℂ) * a.1 I y = (φ.1 y.1 : ℂ) * a.1 I y + (ψ.1 y.1 : ℂ) * a.1 I y
    push_cast; ring
  act_congr φ ψ V hφψ a := by
    apply Subtype.ext; funext I y
    change (φ.1 y.1 : ℂ) * a.1 I y = (ψ.1 y.1 : ℂ) * a.1 I y
    rw [hφψ y.1 y.2]

def dbarSheafOp {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) :
    dolbeaultSheaf P q ⟶ dolbeaultSheaf P (q + 1) where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
        (fun a => ⟨fun J y => dbarForm (fun I => extV V.unop (a.1 I)) J y.1.1, fun J => by
          have hOpen : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
            ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop).isOpen
          refine (contDiffOn_dbarForm hOpen a.2 J).congr fun z hz => ?_
          obtain ⟨y, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
          exact extV_apply V.unop _ y⟩)
        (fun a b => by
          apply Subtype.ext; funext J y
          have hOpen : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
            ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop).isOpen
          have hzy : y.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
            (opensImg_mem_iff V.unop y.1.1).mpr ⟨y, rfl⟩
          have hcongr : dbarForm (fun I => extV V.unop ((a + b).1 I)) J y.1.1 =
              dbarForm (fun I x => extV V.unop (a.1 I) x + extV V.unop (b.1 I) x) J y.1.1 := by
            refine dbarForm_congr hOpen (fun I z hz => ?_) J hzy
            obtain ⟨w, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
            exact (extV_apply V.unop _ w).trans (by
              change a.1 I w + b.1 I w = extV V.unop (a.1 I) w.1.1 + extV V.unop (b.1 I) w.1.1
              rw [extV_apply, extV_apply])
          exact hcongr.trans (dbarForm_add hOpen a.2 b.2 J hzy))
      naturality := fun V W i => by
        ext a; apply Subtype.ext; funext J y
        have hOpenW : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W.unop : Set (Fin N → ℂ)) :=
          ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W.unop).isOpen
        have hzy : y.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W.unop : Set (Fin N → ℂ)) :=
          (opensImg_mem_iff W.unop y.1.1).mpr ⟨y, rfl⟩
        exact dbarForm_congr hOpenW (fun I => extV_eqOn_mono i.unop.le (a.1 I)) J hzy }

lemma dbarSheafOp_comp {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) :
    dbarSheafOp P q ≫ dbarSheafOp P (q + 1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext; ext V a; apply Subtype.ext; funext K y
  have hOpen : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
    ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop).isOpen
  have hzy : y.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop : Set (Fin N → ℂ)) :=
    (opensImg_mem_iff V.unop y.1.1).mpr ⟨y, rfl⟩
  have hcongr : dbarForm (fun J => extV V.unop (((dbarSheafOp P q).hom.app V a).1 J)) K y.1.1 =
      dbarForm (dbarForm (fun I => extV V.unop (a.1 I))) K y.1.1 := by
    refine dbarForm_congr hOpen (fun J z hz => ?_) K hzy
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
    exact extV_apply V.unop _ w
  exact hcongr.trans (dbarForm_dbarForm hOpen a.2 K hzy)

def augOp {N : ℕ} (P : Opens (TopCat.of (Fin N → ℂ))) :
    (P.sheafRestrict (C := AddCommGrpCat.{0})).obj (holoRawSheaf N) ⟶
    dolbeaultSheaf P 0 where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom <| AddMonoidHom.mk'
        (fun f => ⟨fun _ y => f.1 ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩, fun _ => by
          classical
          let U : Opens (Fin N → ℂ) := (opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop
          have hf_cd : ContDiffOn ℂ ∞ (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f.1 ⟨z, h⟩ else 0)
              (U : Set (Fin N → ℂ)) := (contMDiff_iff_contDiffOn_open f.1).mp f.2
          refine (ContDiffOn.restrict_scalars ℝ hf_cd).congr fun z hz => ?_
          obtain ⟨y, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
          rw [extV_apply V.unop _ y]
          dsimp only
          rw [dif_pos hz]⟩)
        (fun _ _ => rfl)
      naturality := fun _ _ _ => by ext f; rfl }

instance augOp_mono {N : ℕ} (P : Opens (TopCat.of (Fin N → ℂ))) : Mono (augOp P) := by
  have happ : ∀ V, Mono ((augOp P).hom.app V) := fun V => by
    rw [AddCommGrpCat.mono_iff_injective]
    intro f g hfg
    apply ContMDiffMap.ext
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
    exact congrArg (fun a : DolbeaultSect P 0 V.unop => a.1 ⟨∅, rfl⟩ y) hfg
  have hpre : Mono (augOp P).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of ↥P)) AddCommGrpCat.{0}).mono_of_mono_map hpre

lemma augOp_comp_dbar {N : ℕ} (P : Opens (TopCat.of (Fin N → ℂ))) :
    augOp P ≫ dbarSheafOp P 0 = 0 := by
  classical
  apply CategoryTheory.Sheaf.hom_ext; ext V f; apply Subtype.ext; funext J y
  let U : Opens (Fin N → ℂ) := (opensImg (X := TopCat.of (Fin N → ℂ)) P).obj V.unop
  have hf_cd : ContDiffOn ℂ ∞ (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f.1 ⟨z, h⟩ else 0)
      (U : Set (Fin N → ℂ)) := (contMDiff_iff_contDiffOn_open f.1).mp f.2
  have hd0 := ((contDiffOn_complex_iff_dbar U.isOpen).mp hf_cd).2
  have hzy : y.1.1 ∈ (U : Set (Fin N → ℂ)) := (opensImg_mem_iff V.unop y.1.1).mpr ⟨y, rfl⟩
  change dbarForm (fun I => extV V.unop (((augOp P).hom.app V f).1 I)) J y.1.1 = 0
  unfold dbarForm
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hj
  · let Ij : Idx N 0 := ⟨J.1.erase j, by rw [Finset.card_erase_of_mem hj, J.2]⟩
    have hEq : EqOn (extV V.unop (((augOp P).hom.app V f).1 Ij))
        (fun z => if h : z ∈ (U : Set (Fin N → ℂ)) then f.1 ⟨z, h⟩ else 0) (U : Set (Fin N → ℂ)) := by
      intro z hz
      obtain ⟨w, rfl⟩ := (opensImg_mem_iff V.unop z).mp hz
      rw [extV_apply V.unop _ w]
      dsimp only
      rw [dif_pos hz]
      rfl
    rw [dbar_congr_of_eqOn j U.isOpen hEq hzy, hd0 j y.1.1 hzy, mul_zero]
  · rfl

lemma exact_of_stalk_germs {X : TopCat.{0}} (S : ShortComplex (AbSh X))
    (h : ∀ (y : X) (V : Opens X) (hyV : y ∈ V) (s : S.X₂.obj.obj (op V)),
      (shPre S.X₃).germ V y hyV (S.g.hom.app (op V) s) = 0 →
      ∃ (V₂ : Opens X) (hyV₂ : y ∈ V₂) (q : S.X₁.obj.obj (op V₂)),
        (shPre S.X₂).germ V₂ y hyV₂ (S.f.hom.app (op V₂) q) = (shPre S.X₂).germ V y hyV s) :
    S.Exact := by
  rw [exact_iff_stalks]
  intro y
  rw [ShortComplex.ab_exact_iff]
  intro g hg
  obtain ⟨V, hyV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (shPre S.X₂) g
  have hres : (shPre S.X₃).germ V y hyV (S.g.hom.app (op V) s) = 0 := by
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply V y hyV S.g.hom s]; exact hg
  obtain ⟨V₂, hyV₂, q, hq⟩ := h y V hyV s hres
  exact ⟨(shPre S.X₁).germ V₂ y hyV₂ q, by
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply V₂ y hyV₂ S.f.hom q]; exact hq⟩

lemma exact_of_local_lift {X : TopCat.{0}} (S : ShortComplex (AbSh X))
    (h : ∀ (y : X) (W : Opens X) (hyW : y ∈ W) (s : S.X₂.obj.obj (op W)),
      S.g.hom.app (op W) s = 0 →
      ∃ (Z : Opens X) (hyZ : y ∈ Z) (hZW : Z ≤ W) (q : S.X₁.obj.obj (op Z)),
        S.f.hom.app (op Z) q = S.X₂.obj.map (homOfLE hZW).op s) :
    S.Exact := by
  refine exact_of_stalk_germs S fun y V hyV s hs => ?_
  obtain ⟨W, hWy, iWV, _, hzero⟩ := TopCat.Presheaf.germ_eq (shPre S.X₃) y hyV hyV
    (S.g.hom.app (op V) s) 0 (by rw [map_zero]; exact hs)
  let sW := S.X₂.obj.map iWV.op s
  have hgsW : S.g.hom.app (op W) sW = 0 := by
    have hnat := ConcreteCategory.congr_hom (S.g.hom.naturality iWV.op) s
    exact hnat.trans (hzero.trans (map_zero _))
  obtain ⟨Z, hZy, hZW, q, hq⟩ := h y W hWy sW hgsW
  refine ⟨Z, hZy, q, ?_⟩
  rw [hq]
  exact (TopCat.Presheaf.germ_res_apply (shPre S.X₂) (homOfLE hZW) y hZy sW).trans
    (TopCat.Presheaf.germ_res_apply (shPre S.X₂) iWV y hWy s)

lemma dolbeault_exact_zero {N : ℕ} (P : Opens (TopCat.of (Fin N → ℂ))) :
    (ShortComplex.mk (augOp P) (dbarSheafOp P 0) (augOp_comp_dbar P)).Exact := by
  refine exact_of_local_lift (X := TopCat.of ↥P)
    (ShortComplex.mk (augOp P) (dbarSheafOp P 0) (augOp_comp_dbar P)) fun y W hWy aW hdaW => ?_
  let UW : Opens (Fin N → ℂ) := (opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W
  let idx0 : Idx N 0 := ⟨∅, rfl⟩
  have hdbar0 : ∀ j : Fin N, ∀ z ∈ (UW : Set (Fin N → ℂ)), dbar j (extV W (aW.1 idx0)) z = 0 := by
    intro j z hz
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff W z).mp hz
    let Jj : Idx N 1 := ⟨{j}, Finset.card_singleton j⟩
    have h0 := congrArg (fun b : DolbeaultSect P 1 W => b.1 Jj w) hdaW
    change dbarForm (fun I => extV W (aW.1 I)) Jj w.1.1 = 0 at h0
    unfold dbarForm at h0
    rw [Finset.sum_eq_single j] at h0
    · rw [dif_pos (Finset.mem_singleton_self j)] at h0
      have hsgn : sgn {j} j = 1 := by
        unfold sgn
        have : ({j} : Finset (Fin N)).filter (· < j) = ∅ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; exact lt_irrefl _
        rw [this]; simp
      have hI : (⟨({j} : Finset (Fin N)).erase j, by rw [Finset.card_erase_of_mem (Finset.mem_singleton_self j), Finset.card_singleton]⟩ : Idx N 0) = idx0 :=
        Subtype.ext (Finset.erase_singleton j)
      rw [hsgn, one_mul, hI] at h0
      exact h0
    · intro k _ hkj; rw [dif_neg (Finset.notMem_singleton.mpr hkj)]
    · intro hk; exact absurd (Finset.mem_univ j) hk
  have hholo : ContDiffOn ℂ ∞ (extV W (aW.1 idx0)) (UW : Set (Fin N → ℂ)) :=
    (contDiffOn_complex_iff_dbar UW.isOpen).mpr ⟨aW.2 idx0, hdbar0⟩
  let f : ((P.sheafRestrict (C := AddCommGrpCat.{0})).obj (holoRawSheaf N)).obj.obj (op W) :=
    ⟨fun u => extV W (aW.1 idx0) u.1, fun u =>
      contMDiffAt_subtype_iff.mpr <| contMDiffAt_iff_contDiffAt.mpr <|
        hholo.contDiffAt (UW.isOpen.mem_nhds u.2)⟩
  refine ⟨W, hWy, le_rfl, f, ?_⟩
  apply Subtype.ext; funext I w
  have hI : I = idx0 := Subtype.ext (Finset.card_eq_zero.mp I.2)
  subst hI
  change extV W (aW.1 idx0) w.1.1 = aW.1 idx0 w
  exact extV_apply W (aW.1 idx0) w

lemma dolbeault_exact_succ {N : ℕ} (P : Opens (Fin N → ℂ)) (q : ℕ) :
    (ShortComplex.mk (dbarSheafOp P q) (dbarSheafOp P (q + 1)) (dbarSheafOp_comp P q)).Exact := by
  refine exact_of_local_lift _ fun y W hWy aW hdaW => ?_
  let UW : Opens (Fin N → ℂ) := (opensImg (X := TopCat.of (Fin N → ℂ)) P).obj W
  have hyUW : y.1 ∈ (UW : Set (Fin N → ℂ)) := (opensImg_mem_iff W y.1).mpr ⟨⟨y, hWy⟩, rfl⟩
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp UW.isOpen y.1 hyUW
  let r : Fin N → ℝ := fun _ => δ
  let r' : Fin N → ℝ := fun _ => δ / 2
  have hPr_sub : polydiscSet y.1 r ⊆ (UW : Set (Fin N → ℂ)) := fun z hz => by
    apply hball
    rw [mem_ball_iff_norm, pi_norm_lt_iff hδpos]
    exact fun j => hz j
  have hcl : ∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet y.1 r,
      dbarForm (fun I => extV W (aW.1 I)) K z = 0 := by
    intro K z hz
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff W z).mp (hPr_sub hz)
    exact congrArg (fun b : DolbeaultSect P (q + 2) W => b.1 K w) hdaW
  obtain ⟨η, hη_cd, hη_eq⟩ := dbar_solve_shrunk y.1 r r'
    (fun _ => half_pos hδpos) (fun _ => half_lt_self hδpos)
    (fun I => extV W (aW.1 I)) (fun I => (aW.2 I).mono hPr_sub) hcl
  let Z : Opens (TopCat.of ↥P) := ⟨Subtype.val ⁻¹' polydiscSet y.1 r',
    continuous_subtype_val.isOpen_preimage _ (isOpen_polydiscSet y.1 r')⟩
  have hZy : y ∈ Z := fun _ => by simp [r', half_pos hδpos]
  have hZW : Z ≤ W := fun u hu => by
    have huUW : u.1 ∈ (UW : Set (Fin N → ℂ)) := hPr_sub (fun j => lt_trans (hu j) (half_lt_self hδpos))
    obtain ⟨w, hw⟩ := (opensImg_mem_iff W u.1).mp huUW
    have : w.1 = u := Subtype.ext hw
    exact this ▸ w.2
  have hUZ_sub : ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj Z : Set (Fin N → ℂ)) ⊆ polydiscSet y.1 r' := by
    rintro z ⟨u, hu, rfl⟩; exact hu
  let ηSect : DolbeaultSect P q Z :=
    ⟨fun I u => η I u.1.1, fun I => by
      refine ((hη_cd I).mono hUZ_sub).congr fun z hz => ?_
      obtain ⟨u, rfl⟩ := (opensImg_mem_iff Z z).mp hz
      exact extV_apply Z _ u⟩
  refine ⟨Z, hZy, hZW, ηSect, ?_⟩
  apply Subtype.ext; funext J u
  have hUZ_open : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj Z : Set (Fin N → ℂ)) :=
    ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj Z).isOpen
  have huZ : u.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj Z : Set (Fin N → ℂ)) :=
    (opensImg_mem_iff Z u.1.1).mpr ⟨u, rfl⟩
  have hcongr : dbarForm (fun I => extV Z (ηSect.1 I)) J u.1.1 = dbarForm η J u.1.1 := by
    refine dbarForm_congr hUZ_open (fun I z hz => ?_) J huZ
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff Z z).mp hz
    exact extV_apply Z _ w
  exact hcongr.trans <| (hη_eq J u.1.1 (hUZ_sub huZ)).trans (extV_apply W (aW.1 J) ⟨u.1, hZW u.2⟩)

lemma dolbeault_global_exact {N : ℕ} (c : Fin N → ℂ) (r : Fin N → ℝ) (hr : ∀ j, 0 < r j)
    (P : Opens (Fin N → ℂ)) (hP : (P : Set (Fin N → ℂ)) = polydiscSet c r) (q : ℕ) :
    ∀ s : (dolbeaultSheaf P (q + 1)).obj.obj (op ⊤),
      (dbarSheafOp P (q + 1)).hom.app (op ⊤) s = 0 →
      ∃ t : (dolbeaultSheaf P q).obj.obj (op ⊤),
        (dbarSheafOp P q).hom.app (op ⊤) t = s := by
  intro s hs
  have hTop_eq : ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj ⊤ : Set (Fin N → ℂ)) = polydiscSet c r := by
    rw [← hP]
    ext z
    constructor
    · rintro ⟨w, _, rfl⟩; exact w.2
    · intro hz; exact ⟨⟨z, hz⟩, trivial, rfl⟩
  have hcl : ∀ K : Idx N (q + 2), ∀ z ∈ polydiscSet c r,
      dbarForm (fun I => extV ⊤ (s.1 I)) K z = 0 := by
    intro K z hz
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff (P := P) ⊤ z).mp (hTop_eq.symm ▸ hz)
    exact congrArg (fun b : DolbeaultSect P (q + 2) ⊤ => b.1 K w) hs
  obtain ⟨η, hη_cd, hη_eq⟩ := dbar_solve_polydisc c r hr
    (fun I => extV ⊤ (s.1 I)) (fun I => hTop_eq ▸ s.2 I) hcl
  let t : DolbeaultSect P q ⊤ :=
    ⟨fun I u => η I u.1.1, fun I => by
      refine (hTop_eq.symm ▸ hη_cd I).congr fun z hz => ?_
      obtain ⟨u, rfl⟩ := (opensImg_mem_iff (P := P) ⊤ z).mp hz
      exact extV_apply ⊤ _ u⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext; funext J u
  have hTop_open : IsOpen ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj ⊤ : Set (Fin N → ℂ)) :=
    ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj ⊤).isOpen
  have huTop : u.1.1 ∈ ((opensImg (X := TopCat.of (Fin N → ℂ)) P).obj ⊤ : Set (Fin N → ℂ)) :=
    (opensImg_mem_iff (P := P) ⊤ u.1.1).mpr ⟨u, rfl⟩
  have hcongr : dbarForm (fun I => extV ⊤ (t.1 I)) J u.1.1 = dbarForm η J u.1.1 := by
    refine dbarForm_congr hTop_open (fun I z hz => ?_) J huTop
    obtain ⟨w, rfl⟩ := (opensImg_mem_iff (P := P) ⊤ z).mp hz
    exact extV_apply ⊤ _ w
  exact hcongr.trans <| (hη_eq J u.1.1 (hTop_eq ▸ huTop)).trans (extV_apply ⊤ (s.1 J) u)

end DolbeaultResolution

end OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_346293_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro N c r hr U hU k
  let iso := OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.holoSheafIso N
  let e' := ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ (k + 1)).mapIso iso).app (Opposite.op U)
  have : Subsingleton ((OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.holoRawSheaf N).H' (k + 1) U) := by
    apply OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.subsingleton_H'_of_subsingleton_H_restrict
      (X := TopCat.of (Fin N → ℂ)) U k
    exact OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.subsingleton_H_of_acyclic_res k
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dolbeaultSheaf U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dbarSheafOp U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dbarSheafOp_comp U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dolbeault_exact_succ U)
      (fun q m => OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.subsingleton_H_of_smoothAction m
        (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dolbeaultSheaf U q))
      _
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.augOp U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.augOp_comp_dbar U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dolbeault_exact_zero U)
      (OMA.P_mo_346293_R1_H2_R1_H2_R1_H1_R1_H1.dolbeault_global_exact c r hr U hU k)
  exact e'.addCommGroupIsoToAddEquiv.injective.subsingleton
