import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R2_H2_R1
import Mathlib

/-!
A one-sided prime number theorem for Chebyshev's theta function.
Credit: @mjkang-estrella.

Erdős and Pomerance, https://www.erdosproblems.com/457
The present step was proposed by @bennybuoy:
https://lefttosolve.com/p/Erdos457.erdos_457.variants.one_sub.R2.H2.R1.H1
https://github.com/lefttosolve2/open-math-agents/pull/277413

This is a classical consequence of the prime number theorem of Hadamard
and de la Vallée Poussin. Here we give a direct Wiener–Ikehara argument
using the pole-subtracted von Mangoldt L-series in Mathlib at modulus one.
For prior Lean work on the prime number theorem see
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
This proof was developed independently for the pinned Mathlib.

In logarithmic coordinates the bounded error h has a Laplace transform
continuous up to the imaginary axis. Test against translates of the squared
norm of the Fourier transform of a bump. The limit of each smoothed error
is zero by Fourier decay on the frequency side. Dilating the kernel shows
h cannot stay below a fixed negative number on a fixed length interval far
out on the line. Monotonicity of psi then suffices for the lower bound.
-/
open Complex MeasureTheory Filter Set Chebyshev FourierTransform
open scoped Topology FourierTransform Convolution ComplexConjugate
noncomputable section
namespace DyadicTheta
open ArithmeticFunction
open Asymptotics

private def M : ℝ := Real.log 4 + 4

private lemma pp (t : ℝ) : 0 ≤ psi (Real.exp t) / Real.exp t ∧
    psi (Real.exp t) / Real.exp t ≤ M :=
  ⟨div_nonneg (psi_nonneg _) (Real.exp_pos _).le,
    (div_le_iff₀ (Real.exp_pos _)).mpr (psi_le_const_mul_self (Real.exp_pos _).le)⟩

private def h (t : ℝ) := if 0 < t then psi (Real.exp t) / Real.exp t - 1 else 0

private lemma hm : Measurable h := by
  exact Measurable.ite measurableSet_Ioi
    (((psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp).sub
    measurable_const) measurable_const

private lemma mp : 1 ≤ M := by
  unfold M
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]

private lemma hb (t : ℝ) : |h t| ≤ M := by
  have := pp t
  have := mp
  unfold h
  split <;> rw [abs_le] <;> constructor <;> linarith

private def G (s : ℂ) := (vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s - 1) / s

private lemma gc : ContinuousOn G {s | 1 ≤ s.re} := by
  refine ((vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).sub
    continuousOn_const).div continuousOn_id ?_
  intro s hs he
  change s = 0 at he
  norm_num [he] at hs

private lemma psi_sum (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n = psi x := by
  unfold psi
  congr 1

private lemma psi_L {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (vonMangoldt n : ℂ)) s =
      s * ∫ x in Ioi (0:ℝ),
        ((psi (Real.exp x) / Real.exp x : ℝ) : ℂ) * cexp ((1-s) * x) := by
  have b : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[atTop]
      fun n => (n:ℝ) ^ (1:ℝ) := by
    refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun n => ?_)
    have e := psi_sum (n:ℝ)
    rw [Nat.floor_natCast] at e
    rw [e,Real.norm_of_nonneg (psi_nonneg _),Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact psi_le_const_mul_self (Nat.cast_nonneg _)
  rw [LSeries_eq_mul_integral_of_nonneg (fun n => vonMangoldt n) zero_le_one hs b
    (fun n => by simp)]
  congr 1
  have r := integral_image_eq_integral_abs_deriv_smul (F:=ℂ) (f:=Real.exp) (f':=Real.exp)
    (measurableSet_Ioi (a:=(0:ℝ))) (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn
  simp only [Real.image_exp_Ioi,Real.exp_zero] at r
  rw [r]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  have hx := Real.exp_pos x
  dsimp only
  rw [abs_of_pos hx,Complex.real_smul,← Complex.ofReal_sum,psi_sum,Complex.ofReal_div,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),←Complex.ofReal_log hx.le,
    Real.log_exp,Complex.ofReal_exp,div_eq_mul_inv,← Complex.exp_neg]
  rw [show (x:ℂ) * -(s+1) = -(x:ℂ) + (-(x:ℂ) + (1-s)*x) by ring,
    Complex.exp_add,Complex.exp_add]
  rw [Complex.exp_neg]
  field_simp

private lemma laplace {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi (0:ℝ), (h x : ℂ) * cexp ((1-s) * x)) = G s := by
  have hs0 : s ≠ 0 := fun e => by norm_num [e] at hs
  have hs1 : s ≠ 1 := fun e => by norm_num [e] at hs
  have hs' : (1-s).re < 0 := by simpa
  have hi := integrableOn_exp_mul_complex_Ioi hs' 0
  have he : vonMangoldt.residueClass (1 : ZMod 1) = vonMangoldt := by
    funext n
    simp [vonMangoldt.residueClass,Subsingleton.elim (n : ZMod 1) 1]
  have hG := vonMangoldt.eqOn_LFunctionResidueClassAux (show IsUnit (1 : ZMod 1) from isUnit_one) (show s ∈ {z : ℂ | 1 < z.re} from hs)
  dsimp only at hG
  rw [he,Nat.totient_one, Nat.cast_one,inv_one,psi_L hs] at hG
  unfold G
  rw [hG]
  let F := fun x : ℝ => ((psi (Real.exp x) / Real.exp x : ℝ) : ℂ) * cexp ((1-s) * x)
  have hf : IntegrableOn F (Ioi 0) := by
    refine (hi.norm.const_mul M).mono' ?_ (Eventually.of_forall fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold F
      exact (Complex.measurable_ofReal.comp ((psi_mono.measurable.comp Real.measurable_exp).div
        Real.measurable_exp)).mul (by fun_prop)
    · simp only [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pp x).1]
      exact mul_le_mul_of_nonneg_right (pp x).2 (norm_nonneg _)
  trans ∫ x in Ioi (0:ℝ), F x - cexp ((1-s)*x)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp [F,h,show 0 < x from hx, sub_mul]
  rw [integral_sub hf hi,integral_exp_mul_complex_Ioi hs']
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,show 1-s = -(s-1) by ring]
  simp only [neg_sub]
  field_simp
  ring

private def z (u w : ℝ) : ℂ := 1 + u + ↑(2 * Real.pi * w) * I
private def phase (x w : ℝ) : ℂ := cexp (↑(-2 * Real.pi * x * w) * I)
private def D (u x : ℝ) : ℂ := (h x : ℂ) * cexp (-(u:ℂ) * x)

@[simp] private lemma zr (u w : ℝ) : (z u w).re = 1 + u := by simp [z]
@[simp] private lemma pn (x w : ℝ) : ‖phase x w‖ = 1 := by simp [phase,Complex.norm_exp]

private lemma dc (u : ℝ) : Measurable (D u) :=
  (Complex.measurable_ofReal.comp hm).mul (by fun_prop)

private lemma di {u : ℝ} (hu : 0 < u) : IntegrableOn (D u) (Ioi 0) := by
  have hi := integrableOn_exp_mul_complex_Ioi (a:=-(u:ℂ)) (by simpa) 0
  refine (hi.norm.const_mul M).mono' (dc u).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [D,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private lemma swap (g : ℝ → ℂ) (hg : Continuous g) (gs : HasCompactSupport g)
    (k y : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫ x in Ioi (0:ℝ), D u x * 𝓕 g (k * (x-y))) =
      𝓕 (fun t : ℝ => g t * G (z u (k*t))) (-(k*y)) := by
  let F (x t : ℝ) := D u x * (phase t (k * (x-y)) * g t)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    refine ((di hu).norm.mul_prod (hg.integrable_of_hasCompactSupport gs).norm).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      exact ((dc u).comp measurable_fst).mul (by dsimp only [phase]; fun_prop)
    · exact Eventually.of_forall fun p => by simp [Function.uncurry,F]
  trans ∫ x in Ioi (0:ℝ), ∫ t : ℝ, F x t
  · simp only [F,phase,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul,integral_const_mul]
  rw [integral_integral_swap hF,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  have hs : 1 < (z u (k*t)).re := by rw [zr];linarith
  rw [← laplace hs,smul_eq_mul,←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only [F,D,phase,z]
  rw [show (↑(-2 * Real.pi * t * (k * (x-y))) : ℂ) * I =
    ↑(-2 * Real.pi * t * (-(k*y))) * I + (-(↑(2 * Real.pi * (k*t)):ℂ)*I) * x by
      push_cast;ring, Complex.exp_add]
  rw [show (1 - (1 + (u:ℂ) + ↑(2 * Real.pi * (k*t)) * I)) * x =
    -(u:ℂ) * x + (-(↑(2 * Real.pi * (k*t)):ℂ)*I) * x by ring,Complex.exp_add]
  ring

private lemma gz {u k : ℝ} (hu : 0 ≤ u) :
    Continuous (fun t : ℝ => G (z u (k*t))) := by
  refine gc.comp_continuous (by unfold z; fun_prop) ?_
  intro t
  simp [hu]

private lemma dctR (g : ℝ → ℂ) (hg : Continuous g) (gs : HasCompactSupport g)
    (k y : ℝ) :
    Tendsto (fun u : ℝ => 𝓕 (fun t : ℝ => g t * G (z u (k*t))) (-(k*y))) (𝓝[>] 0)
      (𝓝 (𝓕 (fun t : ℝ => g t * G (z 0 (k*t))) (-(k*y)))) := by
  let v (p : ℝ × ℝ) := z p.1 (k*p.2)
  have co : ContinuousOn (G ∘ v) (Icc 0 1 ×ˢ tsupport g) := by
    refine gc.comp (by unfold v z; fun_prop) fun p hp => ?_
    change 1 ≤ (z p.1 _).re
    rw [zr]
    linarith [hp.1.1]
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod gs).exists_bound_of_continuousOn co
  simp only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖g t‖ * C) ?_ ?_
    ((hg.integrable_of_hasCompactSupport gs).norm.mul_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (Continuous.mul (by fun_prop) (hg.mul (gz (k:=k) (le_of_lt hu)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with u hu hu'
    refine Eventually.of_forall fun t => ?_
    simp only [norm_mul,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
      Real.exp_zero,one_mul]
    by_cases h : g t = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (hC (u,t)
      ⟨⟨(show 0 < u from hu).le,(show u < 1 from hu').le⟩,subset_tsupport _ h⟩) (norm_nonneg _)
  · refine Eventually.of_forall fun t => ?_
    have hv : Tendsto (fun u => z u (k*t)) (𝓝[>] 0) (𝓝 (z 0 (k*t))) :=
      (show Continuous (fun u => z u (k*t)) by unfold z;fun_prop).continuousWithinAt
    have hz : Tendsto (fun u => z u (k*t)) (𝓝[>] 0) (𝓝[{s : ℂ | 1 ≤ s.re}] z 0 (k*t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv, by
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [(show 0 < u from hu).le]⟩
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ((gc _ (by simp)).tendsto.comp hz))

private lemma dctL {g : ℝ → ℂ} (cg : Continuous (𝓕 g)) (ig : Integrable (𝓕 g))
    {k : ℝ} (hk : 0 < k) (y : ℝ) :
    Tendsto (fun u : ℝ => ∫ x in Ioi (0:ℝ), D u x * 𝓕 g (k * (x-y))) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi (0:ℝ), (h x : ℂ) * 𝓕 g (k * (x-y)))) := by
  have iw : Integrable (fun x => 𝓕 g (k * (x-y))) := by
    simp_rw [sub_eq_add_neg]
    exact ((integrable_comp_mul_left_iff _ hk.ne').mpr ig).comp_add_right _
  refine tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖𝓕 g (k * (x-y))‖) ?_ ?_
    ((iw.norm.const_mul M).integrableOn) ?_
  · refine Eventually.of_forall fun u => ((dc u).mul (cg.comp (by fun_prop)).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    rw [norm_mul,D,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hb x))
      (norm_nonneg _)
    have hp := mul_pos (show 0 < u from hu) (show 0 < x from hx)
    simpa using hp.le
  · refine Eventually.of_forall fun x => ?_
    have he : Continuous (fun u => D u x) := by unfold D;fun_prop
    simpa [D] using ((he.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto.mul
      (tendsto_const_nhds (x:=𝓕 g (k * (x-y)))))

private lemma kernel : ∃ (g : ℝ → ℂ) (w : ℝ → ℝ),
    Continuous g ∧ HasCompactSupport g ∧ Continuous w ∧ Integrable w ∧
    (∀ x, 0 ≤ w x) ∧ 0 < (∫ x, w x) ∧ (∀ x, 𝓕 g x = w x) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let p : ℝ → ℂ := fun x => b x
  let q : ℝ → ℂ := fun x => conj (p (-x))
  have hp : HasCompactSupport p := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hq : HasCompactSupport q :=
    (hp.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))
  have hd : ContDiff ℝ (↑(⊤ : ℕ∞)) p := Complex.ofRealCLM.contDiff.comp b.contDiff
  have cp : Continuous p := hd.continuous
  have cq : Continuous q := by unfold q;fun_prop
  have ip : Integrable p := cp.integrable_of_hasCompactSupport hp
  have iq : Integrable q := cq.integrable_of_hasCompactSupport hq
  let g := p ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] q
  let w := fun x => ‖𝓕 p x‖^2
  have cw : Continuous w := by
    have hh : Continuous (𝓕 p) := by
      simpa only [SchwartzMap.fourier_coe] using (𝓕 (hp.toSchwartzMap hd)).continuous
    unfold w
    fun_prop
  have iw : Integrable w := by
    let f := hp.toSchwartzMap hd
    have hm : MemLp (𝓕 p) 2 := by
      simpa only [SchwartzMap.fourier_coe] using ((𝓕 f).memLp 2 volume)
    exact (memLp_two_iff_integrable_sq_norm hm.1).mp hm
  have pw : ∀ x, 0 ≤ w x := fun x => sq_nonneg _
  refine ⟨g,w,hp.continuous_convolution_left _ cp iq.locallyIntegrable,
    hp.convolution _ hq,cw,iw,pw,integral_pos_of_integrable_nonneg_nonzero cw iw pw
      (x:=0) ?_,?_⟩
  · have h0 : 𝓕 p 0 = (↑(∫ x, b x) : ℂ) := by
      simp [Real.fourier_real_eq_integral_exp_smul,p,integral_complex_ofReal]
    have hi : 0 < ∫ x, b x := b.integral_pos
    simp [w,h0,hi.ne']
  intro x
  have hf : 𝓕 q x = conj (𝓕 p x) := by
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul,←integral_conj]
    rw [← integral_neg_eq_self (fun t => cexp (↑(-2 * Real.pi * t * x) * I) • q t)]
    simp [q,smul_eq_mul,←Complex.exp_conj,map_ofNat]
  unfold g
  rw [Real.fourier_mul_convolution_eq ip iq,hf,Complex.mul_conj']
  exact (Complex.ofReal_pow _ _).symm

private lemma smoothed {g : ℝ → ℂ} {w : ℝ → ℝ}
    (hg : Continuous g) (gs : HasCompactSupport g)
    (cw : Continuous w) (iw : Integrable w)
    (hw : ∀ x, 𝓕 g x = w x) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun y : ℝ => ∫ x, h x * w (k * (x-y))) atTop (𝓝 0) := by
  have cf : Continuous (𝓕 g) := by
    rw [funext hw]
    exact Complex.continuous_ofReal.comp cw
  have it : Integrable (𝓕 g) := by
    rw [funext hw]
    exact iw.ofReal
  have e (y : ℝ) :
      𝓕 (fun t : ℝ => g t * G (z 0 (k*t))) (-(k*y)) =
        (↑(∫ x, h x * w (k * (x-y))) : ℂ) := by
    have ee := tendsto_nhds_unique_of_eventuallyEq (dctL cf it hk y)
      (dctR g hg gs k y) (by
        filter_upwards [self_mem_nhdsWithin] with u hu using swap g hg gs k y hu)
    rw [←ee, setIntegral_eq_integral_of_forall_compl_eq_zero,←integral_complex_ofReal]
    · simp only [hw,Complex.ofReal_mul]
    intro x hx
    simp [h,show ¬ 0 < x from hx]
  have hy : Tendsto (fun y : ℝ => -(k*y)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hk)).mono_right atBot_le_cocompact
  have hl := (Real.zero_at_infty_fourier (fun t : ℝ => g t * G (z 0 (k*t)))).comp hy
  simp only [Function.comp_def,e] at hl
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp hl

private lemma mass {w : ℝ → ℝ} (cw : Continuous w) (iw : Integrable w)
    (pw : ∀ x, 0 ≤ w x) (pos : 0 < ∫ x, w x) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ (k : ℝ) (B : ℝ → ℝ), 0 < k ∧ Integrable B ∧ (∫ x, B x) < 0 ∧
      (∀ t, B t = (if |t| ≤ k*δ then -ε else M) * w t) := by
  let B := fun k t : ℝ => (if |t| ≤ k*δ then -ε else M) * w t
  have bm (k : ℝ) : Measurable (B k) := by
    exact (Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
      measurable_const measurable_const).mul cw.measurable
  have bl (k t : ℝ) : ‖B k t‖ ≤ (ε+M) * w t := by
    simp only [B,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pw t)]
    refine mul_le_mul_of_nonneg_right ?_ (pw t)
    have := mp
    split <;> simp only [abs_neg,abs_of_pos he,abs_of_nonneg (by linarith : 0 ≤ M)] <;> linarith
  have hb : Integrable (fun t => (ε+M)*w t) := iw.const_mul _
  have lim : Tendsto (fun k => ∫ t, B k t) atTop (𝓝 (∫ t, -ε * w t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      fun k => (bm k).aestronglyMeasurable) (Eventually.of_forall
      fun k => Eventually.of_forall (bl k)) hb (Eventually.of_forall fun t => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_id.atTop_mul_const hd).eventually (eventually_ge_atTop |t|)]
      with k hk
    exact (congrArg (· * w t) (if_pos (show |t| ≤ k*δ from hk))).symm
  rw [integral_const_mul] at lim
  obtain ⟨k,hk,hb'⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (mul_neg_of_neg_of_pos (neg_lt_zero.mpr he) pos)))).exists
  exact ⟨k,B k,hk,hb.mono' (bm k).aestronglyMeasurable (Eventually.of_forall (bl k)),hb',
    fun _ => rfl⟩

private lemma near {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∃ x, |x-y| ≤ δ ∧ -ε < h x := by
  obtain ⟨g,w,cg,gs,cw,iw,pw,pos,hw⟩ := kernel
  obtain ⟨k,B,hk,ib,nb,e⟩ := mass cw iw pw pos hd he
  have neg : |k⁻¹| * (∫ t, B t) < 0 := mul_neg_of_pos_of_neg (by positivity) nb
  filter_upwards [(smoothed cg gs cw iw hw hk).eventually (lt_mem_nhds neg)] with y hy
  by_contra! hb'
  have ez : (∫ x : ℝ, B (k*(x-y))) = |k⁻¹| * ∫ t, B t := by
    rw [integral_sub_right_eq_self (fun t => B (k*t)) y,Measure.integral_comp_mul_left]
    rfl
  have ib' : Integrable (fun x => B (k*(x-y))) := by
    simp_rw [sub_eq_add_neg]
    exact ((integrable_comp_mul_left_iff _ hk.ne').mpr ib).comp_add_right _
  have iw' : Integrable (fun x => w (k*(x-y))) := by
    simp_rw [sub_eq_add_neg]
    exact ((integrable_comp_mul_left_iff _ hk.ne').mpr iw).comp_add_right _
  have ih : Integrable (fun x => h x * w (k*(x-y))) := by
    refine (iw'.const_mul M).mono' (hm.mul (by fun_prop)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pw _)]
    exact mul_le_mul_of_nonneg_right (hb x) (pw _)
  apply (not_le_of_gt (show |k⁻¹| * (∫ t, B t) < (∫ x, h x * w (k * (x-y))) from hy))
  rw [←ez]
  apply integral_mono ih ib'
  intro x
  dsimp only
  rw [e, abs_mul,abs_of_pos hk]
  refine mul_le_mul_of_nonneg_right ?_ (pw _)
  split
  · exact hb' _ ((mul_le_mul_iff_right₀ hk).mp ‹_›)
  · exact (le_abs_self _).trans (hb _)

private lemma plower {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    ∀ᶠ x : ℝ in atTop, b*x < psi (a*x) := by
  have ha : 0 < a := hb.trans_lt hba
  let ε := (a-b)/(4*a)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have he' : 4 * a * ε = a-b := mul_div_cancel₀ _ (by positivity)
  have h1 : 0 < 1-ε := by
    exact pos_of_mul_pos_right (a:=a) (by nlinarith) ha.le
  have clim : Tendsto (fun x : ℝ => Real.log (a*x) - ε) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually
      (eventually_ge_atTop (b+ε))] with x hx
    exact le_sub_iff_add_le.mpr hx
  filter_upwards [clim.eventually (near he he),clim.eventually (eventually_gt_atTop ε),
    eventually_gt_atTop 0] with x hx hxε hx0
  obtain ⟨t,ht,ht'⟩ := hx
  rw [abs_le] at ht
  have ht0 : 0 < t := by linarith
  rw [h,if_pos ht0] at ht'
  have ht2 : (1-ε)*Real.exp t < psi (Real.exp t) :=
    (lt_div_iff₀ (Real.exp_pos t)).mp (by linarith)
  have hax := mul_pos ha hx0
  have hlow : (1-2*ε)*(a*x) ≤ Real.exp t := by
    calc
      _ ≤ Real.exp (-2*ε) * Real.exp (Real.log (a*x)) := by
        rw [Real.exp_log hax]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-2*ε)]) hax.le
      _ ≤ _ := by rw [←Real.exp_add];exact Real.exp_le_exp.mpr (by linarith)
  have hi : Real.exp t ≤ a*x := (Real.le_log_iff_exp_le hax).mp (by linarith)
  refine lt_of_le_of_lt ?_ (ht2.trans_le (psi_mono hi))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow h1.le)
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg ha.le (sq_nonneg ε)]) hx0.le

private lemma gap {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, psi x - theta x ≤ δ*x := by
  have hi : Real.log =o[atTop] Real.sqrt := by
    simp only [funext Real.sqrt_eq_rpow]
    exact isLittleO_log_rpow_atTop (by norm_num)
  filter_upwards [hi.bound (show 0 < δ/2 by linarith),eventually_ge_atTop 1] with x hx hx'
  rw [Real.norm_of_nonneg (Real.log_nonneg hx'),Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
  refine (psi_sub_theta_le hx').trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*Real.sqrt x by positivity))
  nlinarith [congrArg (δ * ·) (Real.sq_sqrt (show 0 ≤ x by linarith))]

theorem scaled {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) :
    ∀ᶠ x : ℝ in atTop, b*x < theta (a*x) := by
  have ha : 0 < a := hb.trans_lt hba
  obtain ⟨c,hbc,hca⟩ := exists_between hba
  have hd := gap (div_pos (sub_pos.mpr hbc) ha)
  filter_upwards [plower (hb.trans hbc.le) hca,
    (tendsto_id.const_mul_atTop ha).eventually hd] with x hx hx'
  rw [←mul_assoc,div_mul_cancel₀ _ ha.ne'] at hx'
  simp only [id] at hx'
  linarith

end DyadicTheta
end

theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R2_H2_R1.H1 := by
  intro a b hb hba _
  exact DyadicTheta.scaled hb hba
