import OMAReductions.R_mo_359854_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace OMA.P_mo_359854_R1_H2_R1_H2_R1_H3

def band (N : ℝ) := Icc (5*N/4) (7*N/4)

def kernel (K f : ℝ → ℝ) (l x t : ℝ) := l * K (l * (x-t)) * f t

noncomputable def domain (E : Set ℝ) (N : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (band N)).prod ((volume.restrict E).prod volume)

def NegBand (K f : ℝ → ℝ) := ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
  (∫⁻ l in Icc N (2*N), ∫⁻ t in {t : ℝ | r ≤ |t|},
    ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A*N)

private def NegativeAverageFinite : Prop :=
  ∀ K f : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume →
    NegBand K f → ∀ (R : ℝ) (E : Set ℝ), MeasurableSet E → E ⊆ Icc (-R) R →
    ∀ᶠ N : ℝ in atTop,
      (∫⁻ p, ENNReal.ofReal (kernel K (fun t => max (-f t) 0) p.1 p.2.1 p.2.2)
        ∂domain E N) < ∞

private theorem scale (F : ℝ → ℝ≥0∞) (hF : Measurable F) {a : ℝ} (ha : 0 < a) :
    (∫⁻ l : ℝ, F (a*l)) = ENNReal.ofReal a⁻¹ * ∫⁻ l, F l := by
  have hm : Measurable (fun l : ℝ => a*l) := by fun_prop
  rw [← lintegral_map hF hm, Real.map_volume_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha), lintegral_smul_measure]
  rfl

private theorem mass (K : ℝ → ℝ) (kp : ∀ x, 0 < K x) (ki : Integrable K)
    (k1 : (∫ x, K x) = 1) {l : ℝ} (hl : 0 < l) (t : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (l * K (l*(x-t)))) = 1 := by
  have hi := ((ki.comp_mul_left' hl.ne').comp_sub_right t).const_mul l
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x =>
    mul_nonneg hl.le (kp _).le)]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => K (l*x)) t, Measure.integral_comp_mul_left K l,
    abs_of_pos (inv_pos.mpr hl), smul_eq_mul, k1, mul_one, mul_inv_cancel₀ hl.ne']
  simp

private theorem swap_three {F : ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (∫⁻ p, F p.1 p.2.1 p.2.2 ∂μ.prod (ν.prod volume)) =
      ∫⁻ t : ℝ, ∫⁻ x, ∫⁻ l, F l x t ∂μ ∂ν := by
  have h₁ : ∀ l, Measurable (fun p : ℝ × ℝ => F l p.1 p.2) := fun l =>
    hF.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (fun p : ℝ × ℝ × ℝ => F p.2.1 p.2.2 p.1) :=
    hF.comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))
  have h₃ : Measurable (fun p : ℝ × ℝ => ∫⁻ x, F p.1 x p.2 ∂ν) :=
    Measurable.lintegral_prod_right' (hF.comp
      (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)))
  rw [lintegral_prod _ hF.aemeasurable]
  have hs (l : ℝ) : (∫⁻ x, ∫⁻ t, F l x t ∂volume ∂ν) =
      ∫⁻ t, ∫⁻ x, F l x t ∂ν ∂volume := lintegral_lintegral_swap (h₁ l).aemeasurable
  calc
    _ = ∫⁻ l, ∫⁻ t, ∫⁻ x, F l x t ∂ν ∂volume ∂μ := by
      apply lintegral_congr
      intro l
      exact (lintegral_prod _ (h₁ l).aemeasurable).trans (hs l)
    _ = _ := by
      rw [lintegral_lintegral_swap (μ := μ) (ν := volume)
        (f := fun l t => ∫⁻ x, F l x t ∂ν) h₃.aemeasurable]
      exact lintegral_congr fun t =>
        lintegral_lintegral_swap (h₂.comp (measurable_const.prodMk measurable_id)).aemeasurable


private theorem far_bound (K : ℝ → ℝ) (km : Measurable K) (b : ℝ)
    {R N x t : ℝ} (hN : 1 ≤ N) (hx : |x| ≤ R) (ht : 8*R < |t|) (ht' : t ≠ 0) :
    (∫⁻ l in band N, ENNReal.ofReal (l * K (l*(x-t))*b)) ≤
      ENNReal.ofReal (4*N) * ∫⁻ l in Icc N (2*N), ENNReal.ofReal (K (l*(-t))*b) := by
  let c := (x-t)/(-t)
  have htpos := abs_pos.mpr ht'
  have cdev : |c - 1| ≤ 1/8 := by
    have he : c - 1 = x/(-t) := by dsimp [c]; field_simp; ring
    rw [he, abs_div, abs_neg, div_le_iff₀ htpos]
    linarith
  obtain ⟨cl,cu⟩ := abs_le.mp cdev
  have cp : 0 < c := by linarith
  have hc2 : c⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ cp]; linarith
  let F : ℝ → ℝ≥0∞ := fun l => (Icc N (2*N)).indicator
    (fun s => ENNReal.ofReal (K (s*(-t))*b)) l
  have hF : Measurable F := (km.comp (measurable_id.mul_const (-t))).mul_const b
    |>.ennreal_ofReal.indicator measurableSet_Icc
  have hl (l : ℝ) (hm : l ∈ band N) :
      ENNReal.ofReal (l * K (l*(x-t))*b) ≤ ENNReal.ofReal (2*N) * F (c*l) := by
    obtain ⟨hl,hu⟩ : 5*N/4 ≤ l ∧ l ≤ 7*N/4 := hm
    have lp : 0 ≤ l := by linarith
    have hp: 0 ≤ 2*N := by linarith
    have hmem : c*l ∈ Icc N (2*N) := by
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ c - 7/8 by linarith) lp,
        mul_nonneg (show 0 ≤ 9/8 - c by linarith) lp]
    have he : c*l*(-t) = l*(x-t) := by dsimp [c]; field_simp
    dsimp [F]
    rw [indicator_of_mem hmem, he, ← ENNReal.ofReal_mul hp, mul_assoc]
    by_cases hk : 0 ≤ K (l*(x-t))*b
    · change ENNReal.ofReal (l * (K (l*(x-t))*b)) ≤ ENNReal.ofReal ((2*N) * (K (l*(x-t))*b))
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (show l ≤ 2*N by linarith) hk)
    · rw [mul_assoc, ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos lp (le_of_not_ge hk))]
      exact bot_le
  calc
    _ ≤ ∫⁻ l in band N, ENNReal.ofReal (2*N) * F (c*l) :=
      setLIntegral_mono' measurableSet_Icc hl
    _ ≤ ∫⁻ l : ℝ, ENNReal.ofReal (2*N) * F (c*l) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (ENNReal.ofReal (2*N) * ENNReal.ofReal c⁻¹) * ∫⁻ l : ℝ, F l := by
      have hm : Measurable (fun l : ℝ => F (c*l)) := hF.comp (by fun_prop)
      rw [lintegral_const_mul _ hm, scale F hF cp, mul_assoc]
    _ ≤ _ := by
      dsimp [F]
      rw [lintegral_indicator measurableSet_Icc]
      gcongr
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*N)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (show 0 ≤ N by linarith) (sub_nonneg.mpr hc2)])

private theorem neg_finite : NegativeAverageFinite := by
  intro K f km kp ki k1 fm fl hband R E em eR
  obtain ⟨r,A,hr,hA,ha⟩ := hband
  filter_upwards [ha, eventually_ge_atTop (1:ℝ)] with N hN n1
  let S := Icc (-(max r (8*R))) (max r (8*R))
  let b := fun t => max (-f t) 0
  let F := fun l x t => ENNReal.ofReal (kernel K b l x t)
  let G := fun t => ∫⁻ l in Icc N (2*N), ENNReal.ofReal (K (l*(-t))*b t)
  let μ := volume.restrict (band N)
  let ν := volume.restrict E
  have mF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := by
    dsimp [F, kernel, b]
    fun_prop
  have mG : Measurable G := by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (K (p.2*(-p.1))*b p.1)) := by
      dsimp [b]
      fun_prop
    exact hm.lintegral_prod_right'
  have iS : IntegrableOn b S := (fl.integrableOn_isCompact (show IsCompact S from isCompact_Icc)).neg_part
  have finiteE : volume E < ∞ := (measure_mono eR).trans_lt (measure_Icc_lt_top)
  have finiteL : volume (band N) < ∞ := measure_Icc_lt_top
  change (∫⁻ p, F p.1 p.2.1 p.2.2 ∂μ.prod (ν.prod volume)) < ∞
  rw [swap_three mF μ ν, ← lintegral_add_compl _ (measurableSet_Icc (a := -(max r (8*R))))]
  apply ENNReal.add_lt_top.mpr
  constructor
  · calc
      _ ≤ ∫⁻ t in S, ENNReal.ofReal (b t) * volume (band N) := by
        apply lintegral_mono
        intro t
        have mt : Measurable (fun p : ℝ × ℝ => F p.1 p.2 t) :=
          mF.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
        change (∫⁻ x, ∫⁻ l, F l x t ∂μ ∂ν) ≤ _
        rw [← lintegral_lintegral_swap (μ := μ) (ν := ν) (f := fun l x => F l x t) mt.aemeasurable]
        have hb : 0 ≤ b t := le_max_right _ _
        change (∫⁻ l, ∫⁻ x, F l x t ∂ν ∂μ) ≤ ENNReal.ofReal (b t) * volume (band N)
        rw [← setLIntegral_const]
        apply setLIntegral_mono' measurableSet_Icc
        intro l hl
        have lp : 0 < l := by
          have := (show 5*N/4 ≤ l from hl.1)
          linarith
        calc
          _ ≤ ∫⁻ x : ℝ, F l x t := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ENNReal.ofReal (b t) := by
            have m : Measurable (fun x => ENNReal.ofReal (l * K (l*(x-t)))) := by fun_prop
            simp only [F, kernel, ENNReal.ofReal_mul' hb]
            rw [lintegral_mul_const _ m, mass K kp ki k1 lp, one_mul]
      _ < ∞ := by
        have mb : Measurable (fun t => ENNReal.ofReal (b t)) := by dsimp [b]; fun_prop
        rw [lintegral_mul_const _ mb, ← ofReal_integral_eq_lintegral_ofReal iS
          (Eventually.of_forall fun t => le_max_right _ _)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top finiteL
  · have mtG : (∫⁻ t in Sᶜ, G t) ≤ ENNReal.ofReal (A*N) := by
      refine le_trans (lintegral_mono_set (t := {t : ℝ | r ≤ |t|}) (f := G) ?_) ?_
      · intro t ht
        have hs : max r (8*R) < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
        exact (le_max_left r (8*R)).trans hs.le
      · rw [← lintegral_lintegral_swap (μ := volume.restrict (Icc N (2*N)))
          (ν := volume.restrict {t : ℝ | r ≤ |t|})
          (f := fun l t => ENNReal.ofReal (K (l*(-t))*b t)) (by
            apply Measurable.aemeasurable
            dsimp [Function.uncurry, b]
            fun_prop)]
        exact hN
    calc
      _ ≤ ∫⁻ t in Sᶜ, (ENNReal.ofReal (4*N) * G t) * volume E := by
        apply setLIntegral_mono' measurableSet_Icc.compl
        intro t ht
        rw [← setLIntegral_const]
        apply setLIntegral_mono' em
        intro x hx
        have hs : max r (8*R) < |t| := lt_of_not_ge fun h => ht (abs_le.mp h)
        apply far_bound K km (b t) n1 (abs_le.mpr (eR hx))
          ((le_max_right r (8*R)).trans_lt hs)
        exact abs_pos.mp (lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hs.le))
      _ < ∞ := by
        have mm : Measurable (fun t => ENNReal.ofReal (4*N) * G t) := measurable_const.mul mG
        rw [lintegral_mul_const _ mm, lintegral_const_mul _ mG]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (mtG.trans_lt ENNReal.ofReal_lt_top)) finiteE

noncomputable def bump : ContDiffBump (3/2 : ℝ) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

noncomputable def weight (N l : ℝ) := bump.normed volume (l/N) / N

def SignedTests (f : ℝ → ℝ) := ∃ (m : ℕ) (d C : ℝ), 0 < d ∧
  ∀ R : ℝ, 1 ≤ R → ∀ p : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p →
    (∀ t, R < |t| → p t = 0) →
    (∀ n ≤ m, ∀ t, |iteratedDeriv n p t| * (d*R)^n ≤ 1) →
    |∫ t, f t * p t| ≤ C*R

noncomputable def U (K f : ℝ → ℝ) (l x : ℝ) := ∫ t, kernel K f l x t

noncomputable def averaged (K f : ℝ → ℝ) (E : Set ℝ) (N : ℝ) :=
  ∫ l in band N, weight N l * ∫ x in E, U K f l x

-- The smooth dilation average is a signed pairing after changing to the kernel variable.
-- At large shifts the pairing is controlled by an affine copy of one fixed test function.
private def SignedAverageLimit : Prop :=
  ∀ K f : ℝ → ℝ, Measurable K → (∀ x, 0 < K x) → Integrable K →
    (∫ x, K x) = 1 → Measurable f → LocallyIntegrable f volume → SignedTests f →
    ∀ (R : ℝ) (E : Set ℝ), MeasurableSet E → E ⊆ Icc (-R) R →
    (∀ᶠ N : ℝ in atTop,
      Integrable (fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2) (domain E N)) →
    Tendsto (averaged K f E) atTop (𝓝 (∫ t in E, f t))

private theorem joint_of_upper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {F P : α × β → ℝ} {S : α → ℝ}
    (hm : Measurable F) (hp : Integrable P (μ.prod ν)) (hs : Integrable S μ)
    (hrel : ∀ᵐ p ∂μ.prod ν, ‖F p‖ = F p + 2 * P p)
    (h : ∀ᵐ x ∂μ, Integrable (fun y => F (x,y)) ν ∧ (∫ y, F (x,y) ∂ν) ≤ S x) :
    Integrable F (μ.prod ν) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨h.mono fun _ hx => hx.1, ?_⟩
  refine (hs.add (hp.integral_prod_left.const_mul 2)).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [h, hp.prod_right_ae, Measure.ae_ae_of_ae_prod hrel] with x hx hpx hrelx
  have hnn : 0 ≤ ∫ y, ‖F (x,y)‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  calc
    _ = ∫ y, F (x,y) + 2 * P (x,y) ∂ν := integral_congr_ae hrelx
    _ ≤ _ := by
      rw [integral_add hx.1 (hpx.const_mul 2), integral_const_mul]
      exact add_le_add hx.2 le_rfl

private theorem abs_kernel (K f : ℝ → ℝ) (kp : ∀ x, 0 < K x) {l : ℝ}
    (hl : 0 ≤ l) (x t : ℝ) :
    ‖kernel K f l x t‖ = kernel K f l x t + 2 * kernel K (fun t => max (-f t) 0) l x t := by
  have h : 0 ≤ l * K (l*(x-t)) := mul_nonneg hl (kp _).le
  simp only [kernel]
  rcases le_total 0 (f t) with hf | hf
  · rw [max_eq_right (neg_nonpos.mpr hf), Real.norm_of_nonneg (mul_nonneg h hf)]
    ring
  · rw [max_eq_left (neg_nonneg.mpr hf), Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h hf)]
    ring

private theorem joint_kernel (K f : ℝ → ℝ) (km : Measurable K) (fm : Measurable f)
    (kp : ∀ x, 0 < K x)
    (ci : ∀ l : ℝ, 0 < l → ∀ x, Integrable (kernel K f l x))
    {N B : ℝ} (hN : 1 ≤ N) {E : Set ℝ}
    (hn : (∫⁻ p, ENNReal.ofReal
      (kernel K (fun t => max (-f t) 0) p.1 p.2.1 p.2.2) ∂domain E N) < ∞)
    (hb : ∀ l ∈ band N, IntegrableOn (U K f l) E ∧ (∫ x in E, U K f l x) ≤ B) :
    Integrable (fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2) (domain E N) := by
  let μ := volume.restrict (band N)
  let ν := volume.restrict E
  let F := fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2
  let P := fun p : ℝ × ℝ × ℝ => kernel K (fun t => max (-f t) 0) p.1 p.2.1 p.2.2
  have : IsFiniteMeasure μ := ⟨by simpa [μ, Measure.restrict_apply_univ, band] using
    (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := 5*N/4) (b := 7*N/4))⟩
  have hlpos : ∀ᵐ l ∂μ, 0 < l := (ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall fun l hl => by have := (show 5*N/4 ≤ l from hl.1); linarith)
  have hm : Measurable F := by dsimp [F, kernel]; fun_prop
  have pm : Measurable P := by dsimp [P, kernel]; fun_prop
  have hp : Integrable P (μ.prod (ν.prod volume)) := by
    refine ⟨pm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hn
    · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν.prod volume)).ae hlpos] with p hl
      exact mul_nonneg (mul_nonneg hl.le (kp _).le) (le_max_right _ _)
  have hrel : ∀ᵐ p ∂μ.prod (ν.prod volume), ‖F p‖ = F p + 2 * P p := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν.prod volume)).ae hlpos] with p hl
    exact abs_kernel K f kp hl.le p.2.1 p.2.2
  apply joint_of_upper hm hp (integrable_const B) hrel
  have hbound : ∀ᵐ l ∂μ, IntegrableOn (U K f l) E ∧ (∫ x in E, U K f l x) ≤ B :=
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hb)
  filter_upwards [hbound, hp.prod_right_ae, hlpos] with l hb hp hl
  have fm' : Measurable (fun p : ℝ × ℝ => F (l,p)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hslice : Integrable (fun p : ℝ × ℝ => F (l,p)) (ν.prod volume) :=
    joint_of_upper fm' hp hb.1
      (Eventually.of_forall fun p => abs_kernel K f kp hl.le p.1 p.2)
      (Eventually.of_forall fun x => ⟨ci l hl x, le_rfl⟩)
  refine ⟨hslice, ?_⟩
  rw [integral_prod _ hslice]
  exact hb.2

private theorem weight_zero {N : ℝ} (hn : 0 < N) {l : ℝ} (hl : l ∉ band N) :
    weight N l = 0 := by
  have h : bump.normed volume (l/N) = 0 := by
    by_contra hx
    have hs : l/N ∈ Function.support (bump.normed volume) := hx
    rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hs
    change |l/N - 3/2| < 1/4 at hs
    obtain ⟨a,b⟩ := abs_lt.mp hs
    apply hl
    exact ⟨by nlinarith [(le_div_iff₀ hn).mp (show 5/4 ≤ l/N by linarith)],
      by nlinarith [(div_le_iff₀ hn).mp (show l/N ≤ 7/4 by linarith)]⟩
  simp [weight, h]

private theorem weight_mass {N : ℝ} (hn : 0 < N) : (∫ l in band N, weight N l) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun l hl => weight_zero hn hl)]
  simp only [weight, div_eq_mul_inv, integral_mul_const]
  have h := Measure.integral_comp_mul_right (bump.normed volume) N⁻¹
  rw [inv_inv, abs_of_pos hn, smul_eq_mul, bump.integral_normed] at h
  rw [h, mul_one, mul_inv_cancel₀ hn.ne']

private theorem weighted_upper (K f : ℝ → ℝ) {N B : ℝ} (hn : 0 < N) {E : Set ℝ}
    (hi : Integrable (fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2) (domain E N))
    (hb : ∀ l ∈ band N, (∫ x in E, U K f l x) ≤ B) :
    averaged K f E N ≤ B := by
  have wc : Continuous (weight N) := (bump.continuous_normed.comp
    (continuous_id.div_const N)).div_const N
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 5*N/4) (b := 7*N/4)).exists_bound_of_continuousOn wc.continuousOn
  have hu : IntegrableOn (fun l => ∫ x in E, U K f l x) (band N) := by
    refine hi.integral_prod_left.congr ?_
    filter_upwards [hi.prod_right_ae] with l h
    exact integral_prod _ h
  have hw : IntegrableOn (weight N) (band N) := wc.continuousOn.integrableOn_compact isCompact_Icc
  have hw2 : IntegrableOn (fun l => weight N l * ∫ x in E, U K f l x) (band N) :=
    hu.bdd_mul wc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))
  calc
    _ ≤ ∫ l in band N, weight N l * B := by
      apply setIntegral_mono_on hw2 (hw.mul_const B) measurableSet_Icc
      intro l hl
      exact mul_le_mul_of_nonneg_left (hb l hl) (div_nonneg (bump.nonneg_normed _) hn.le)
    _ = B := by rw [integral_mul_const, weight_mass hn, one_mul]

private theorem transfer : NegativeAverageFinite → SignedAverageLimit → OMA.R_mo_359854_R1_H2_R1_H2_R1.H3 := by
  intro h₁ h₂ K f km kp ki k1 fm fl ci hn hs R B E em eR hb
  obtain ⟨L,hL⟩ := eventually_atTop.mp hb
  have hn' := h₁ K f km kp ki k1 fm fl hn R E em eR
  have bounds : ∀ᶠ N : ℝ in atTop, ∀ l ∈ band N,
      IntegrableOn (U K f l) E ∧ (∫ x in E, U K f l x) ≤ B := by
    filter_upwards [eventually_ge_atTop (max 1 L)] with N hN l hl
    have n1 := (le_max_left 1 L).trans hN
    have ln : N ≤ l := by
      have := (show 5*N/4 ≤ l from hl.1)
      linarith
    exact hL l ((le_max_right 1 L).trans (hN.trans ln))
  have hi : ∀ᶠ N : ℝ in atTop,
      Integrable (fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2) (domain E N) := by
    filter_upwards [hn', bounds, eventually_ge_atTop (1:ℝ)] with N hNeg hBound n1
    exact joint_kernel K f km fm kp ci n1 hNeg hBound
  apply le_of_tendsto (h₂ K f km kp ki k1 fm fl hs R E em eR hi)
  filter_upwards [hi, bounds, eventually_ge_atTop (1:ℝ)] with N hInt hBound n1
  exact weighted_upper K f (by linarith) hInt (fun l hl => (hBound l hl).2)



noncomputable def ψ (s : ℝ) := bump.normed volume s⁻¹ / s^2

def recipBand := Icc (4/7 : ℝ) (4/5)

private theorem psi_zero {s : ℝ} (hs : s ∉ recipBand) : ψ s = 0 := by
  unfold ψ
  suffices bump.normed volume s⁻¹ = 0 by simp [this]
  by_contra h
  have hm : s⁻¹ ∈ Function.support (bump.normed volume) := h
  rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hm
  change |s⁻¹ - 3/2| < 1/4 at hm
  obtain ⟨lo,hi⟩ := abs_lt.mp hm
  have sp : 0 < s := inv_pos.mp (by linarith)
  apply hs
  exact ⟨by nlinarith [(div_le_iff₀ sp).mp (show 1/s ≤ 7/4 by simpa [one_div] using (show s⁻¹ ≤ 7/4 by linarith))],
    by nlinarith [(le_div_iff₀ sp).mp (show 5/4 ≤ 1/s by simpa [one_div] using (show 5/4 ≤ s⁻¹ by linarith))]⟩

private theorem psi_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hn : s = 0
  · subst s
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 4/7 by norm_num)] with t ht
    exact psi_zero (fun ha => (not_le_of_gt ht) ha.1)
  · have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump.normed volume) :=
      bump.contDiff_normed
    change ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      ((fun x : ℝ => bump.normed volume x⁻¹) / fun x : ℝ => x^2) s
    exact (hc.contDiffAt.comp s (contDiffAt_inv ℝ hn)).div
      (contDiffAt_id.pow 2) (pow_ne_zero _ hn)

private theorem psi_derivs (m : ℕ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ n ≤ m, ∀ s, |iteratedDeriv n ψ s| ≤ M := by
  classical
  have h (n : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s, |iteratedDeriv n ψ s| ≤ A := by
    have hc : Continuous (iteratedDeriv n ψ) := psi_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨A,ha⟩ := (isCompact_Icc (a := (4/7:ℝ)) (b := 4/5)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max A 0, le_max_right _ _, fun s => ?_⟩
    by_cases hs : s ∈ recipBand
    · exact (ha s hs).trans (le_max_left _ _)
    · have hψ : ψ =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [(isClosed_Icc (a := (4/7:ℝ)) (b := 4/5)).isOpen_compl.mem_nhds hs] with t ht
        exact psi_zero ht
      rw [hψ.iteratedDeriv_eq n]
      simpa [iteratedDeriv_const] using (le_max_right A 0)
  choose A hA ha using h
  refine ⟨1 + ∑ n ∈ Finset.range (m+1), A n, ?_, fun n hn s => ?_⟩
  · linarith [Finset.sum_nonneg (s := Finset.range (m+1)) (fun i _ => hA i)]
  · exact (ha n s).trans (by
      linarith [Finset.single_le_sum (f := A) (fun i _ => hA i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))])

private theorem reciprocal_avg (f : ℝ → ℝ) {N : ℝ} (hN : 0 < N) (x z : ℝ) :
    (∫ l in band N, weight N l * f (x-z/l)) = ∫ s, ψ s * f (x-(z/N)*s) := by
  have sp : ∀ s ∈ recipBand, 0 < s := fun s hs => lt_of_lt_of_le (by norm_num) hs.1
  have im : (fun s : ℝ => N/s) '' recipBand = band N := by
    ext l
    constructor
    · rintro ⟨s,hs,rfl⟩
      have slo := hs.1
      have shi := hs.2
      change 5*N/4 ≤ N/s ∧ N/s ≤ 7*N/4
      exact ⟨(le_div_iff₀ (sp s hs)).2 (by nlinarith),
        (div_le_iff₀ (sp s hs)).2 (by nlinarith)⟩
    · intro hl
      have hlo := hl.1
      have hhi := hl.2
      have lp : 0 < l := by linarith
      refine ⟨N/l, ⟨(le_div_iff₀ lp).2 (by linarith), (div_le_iff₀ lp).2 (by linarith)⟩, ?_⟩
      field_simp
  have inj : InjOn (fun s : ℝ => N/s) recipBand := by
    intro s hs t ht h
    exact inv_injective (mul_left_cancel₀ hN.ne' (by simpa [div_eq_mul_inv] using h))
  have hd (s : ℝ) (hs : s ∈ recipBand) :
      HasDerivWithinAt (fun s => N/s) (N * -(s^2)⁻¹) recipBand s := by
    simpa only [div_eq_mul_inv] using ((hasDerivAt_inv (sp s hs).ne').const_mul N).hasDerivWithinAt
  rw [← im, integral_image_eq_integral_abs_deriv_smul (s := recipBand) measurableSet_Icc hd inj,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := recipBand) (f := fun s =>
      ψ s * f (x-(z/N)*s)) (fun s hs => by rw [psi_zero hs, zero_mul])]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hn : s ≠ 0 := (sp s hs).ne'
  rw [smul_eq_mul, abs_mul, abs_of_pos hN, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (s^2)⁻¹)]
  have e₁ : (N/s)/N = s⁻¹ := by field_simp
  have e₂ : z/(N/s) = (z/N)*s := by field_simp
  rw [weight, e₁, e₂, ψ]
  field_simp

private theorem affine_test (f : ℝ → ℝ) (htest : SignedTests f) {R : ℝ} (hR : 1 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x a : ℝ, |x| ≤ R → 1 ≤ |a| →
      |∫ s, ψ s * f (x-a*s)| ≤ B := by
  obtain ⟨m,d,C,hd,hf⟩ := htest
  obtain ⟨M,hM,hm⟩ := psi_derivs m
  let D := max 1 (d*(R+1))
  let L := M * D^m
  have d1 : 1 ≤ D := le_max_left _ _
  have dl : 0 ≤ D := by linarith
  have lpos : 0 < L := mul_pos (by linarith) (pow_pos (by linarith) _)
  refine ⟨max C 0 * (R+1) * L, by positivity, ?_⟩
  intro x a hx ha
  have ap : 0 < |a| := by linarith
  have an : a ≠ 0 := abs_pos.mp ap
  let T := (R+1)*|a|
  have t1 : 1 ≤ T := by nlinarith [mul_nonneg (show 0 ≤ R + 1 by linarith) (sub_nonneg.mpr ha)]
  let p := fun t : ℝ => ψ ((x-t)/a) / L
  have hpc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p := (psi_smooth.comp (by fun_prop)).div_const _
  have hps (t : ℝ) (ht : T < |t|) : p t = 0 := by
    suffices ((x-t)/a) ∉ recipBand by simp [p, psi_zero this]
    intro hs
    have hq : |(x-t)/a| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [abs_div, div_le_iff₀ ap, one_mul] at hq
    have htri : |t| ≤ |x| + |x-t| := by
      calc
        |t| = |x+(t-x)| := by congr 1; ring
        _ ≤ |x| + |t-x| := abs_add_le _ _
        _ = _ := by rw [abs_sub_comm]
    dsimp [T] at ht
    nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr ha)]
  have hder (n : ℕ) (hn : n ≤ m) (t : ℝ) :
      |iteratedDeriv n p t| * (d*T)^n ≤ 1 := by
    let g := fun y : ℝ => ψ (a⁻¹*y)
    have hde : iteratedDeriv n g (x-t) = a⁻¹ ^ n * iteratedDeriv n ψ ((x-t)/a) := by
      rw [iteratedDeriv_comp_const_mul (psi_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)))]
      simp [div_eq_mul_inv, mul_comm]
    have he : iteratedDeriv n p t =
        ((-1 : ℝ)^n * (a⁻¹ ^ n * iteratedDeriv n ψ ((x-t)/a))) / L := by
      have ep : p = fun t => g (x-t) / L := by ext t; simp [p, g, div_eq_mul_inv, mul_comm]
      rw [ep, iteratedDeriv_div_const, iteratedDeriv_comp_const_sub]
      simp [smul_eq_mul, hde]
    rw [he, abs_div, abs_of_pos lpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_mul, abs_pow, abs_inv, div_mul_eq_mul_div, div_le_iff₀ lpos, one_mul]
    have eq : |a|⁻¹ ^ n * |iteratedDeriv n ψ ((x-t)/a)| * (d*T)^n =
        |iteratedDeriv n ψ ((x-t)/a)| * (d*(R+1))^n := by
      rw [mul_comm (|a|⁻¹ ^ n), mul_assoc, ← mul_pow]
      congr 2
      dsimp [T]
      field_simp
    rw [eq]
    exact mul_le_mul (hm n hn _) ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ d1 hn)) (by positivity) (by linarith)
  have hfp := hf T t1 p hpc hps hder
  have hsub : (∫ s, ψ s * f (x-a*s)) = |a|⁻¹ * (∫ t, f t * p t) * L := by
    let F := fun t : ℝ => f t * p t
    have e (s : ℝ) : ψ s * f (x-a*s) = F (x-a*s) * L := by
      have ea : (x-(x-a*s))/a = s := by field_simp; ring
      simp only [F, p, ea]
      field_simp
    simp_rw [e]
    have e' (s : ℝ) : F (x-a*s) = F (a*(x/a-s)) := by congr 1; field_simp
    simp_rw [e']
    rw [integral_mul_const, integral_sub_left_eq_self (fun s => F (a*s)) volume (x/a)]
    rw [Measure.integral_comp_mul_left F a, smul_eq_mul, abs_inv]
  rw [hsub, abs_mul, abs_mul, abs_inv, abs_abs, abs_of_pos lpos]
  calc
    _ ≤ |a|⁻¹ * (max C 0 * T) * L := by
      gcongr
      exact hfp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    _ = _ := by dsimp [T]; field_simp


private theorem rotate_integral {G : ℝ × ℝ × ℝ → ℝ}
    {μ ν ξ : Measure ℝ} [SFinite μ] [SFinite ν] [SFinite ξ]
    (hG : Integrable G (μ.prod (ν.prod ξ))) :
    (∫ p, G p ∂μ.prod (ν.prod ξ)) = ∫ z, ∫ x, ∫ l, G (l,x,z) ∂μ ∂ν ∂ξ := by
  let e : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have me : MeasurePreserving e (ξ.prod (μ.prod ν)) (μ.prod (ν.prod ξ)) :=
    (measurePreserving_prodAssoc μ ν ξ).comp Measure.measurePreserving_swap
  have hi : Integrable (fun p : ℝ × ℝ × ℝ => G (p.2.1,p.2.2,p.1)) (ξ.prod (μ.prod ν)) :=
    (me.integrable_comp_emb e.measurableEmbedding).2 hG
  rw [← me.integral_comp' G]
  change (∫ p, G (p.2.1,p.2.2,p.1) ∂ξ.prod (μ.prod ν)) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with z hz
  exact (integral_prod _ hz).trans (integral_integral_swap hz)

private theorem kernel_substitution (K f : ℝ → ℝ) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    U K f l x = ∫ z, K z * f (x-z/l) := by
  let F : ℝ → ℝ := fun y => K y * f (x - y / l)
  change (∫ t, kernel K f l x t) = _
  calc
    (∫ t, kernel K f l x t) = ∫ t, l * F (l*(x-t)) := by
      congr 1
      ext t
      simp [kernel, F, mul_assoc, mul_comm l (x-t), hl.ne']
    _ = ∫ t, l * F (l*t) := integral_sub_left_eq_self (fun t => l * F (l*t)) volume x
    _ = ∫ z, F z := by
      rw [integral_const_mul, Measure.integral_comp_mul_left F l, abs_of_pos (inv_pos.mpr hl),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

private theorem norm_change (K f : ℝ → ℝ) (km : Measurable K) (fm : Measurable f)
    {l : ℝ} (hl : 0 < l) (x c : ℝ) :
    (∫⁻ z, ‖c * (K z * f (x-z/l))‖ₑ) = ∫⁻ t, ‖c * kernel K f l x t‖ₑ := by
  let F := fun z => ‖c * (K z * f (x-z/l))‖ₑ
  have hF : Measurable F := by dsimp [F]; fun_prop
  have he (t : ℝ) : ‖c * kernel K f l x t‖ₑ = ENNReal.ofReal l * F (l*(x-t)) := by
    rw [show c * kernel K f l x t = l * (c * (K (l*(x-t)) * f (x-l*(x-t)/l))) by
      rw [show l*(x-t)/l = x-t by field_simp, show x-(x-t) = t by ring]
      unfold kernel
      ring]
    dsimp [F]
    rw [enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_pos hl]
  simp_rw [he]
  have mp : MeasurePreserving (fun t : ℝ => x-t) volume volume :=
    volume.measurePreserving_sub_left x
  have mf : Measurable (fun t : ℝ => ENNReal.ofReal l * F (l*t)) := by fun_prop
  rw [mp.lintegral_comp mf, lintegral_const_mul _ (show Measurable (fun t => F (l*t)) by fun_prop),
    scale F hF hl, ← mul_assoc, ← ENNReal.ofReal_mul hl.le, mul_inv_cancel₀ hl.ne',
    ENNReal.ofReal_one, one_mul]

private theorem averaged_change (K f : ℝ → ℝ) (km : Measurable K) (fm : Measurable f)
    {E : Set ℝ} {N : ℝ} (hN : 1 ≤ N)
    (hi : Integrable (fun p : ℝ × ℝ × ℝ => kernel K f p.1 p.2.1 p.2.2) (domain E N)) :
    averaged K f E N =
      ∫ z, K z * ∫ x in E, ∫ s, ψ s * f (x-(z/N)*s) := by
  let μ := volume.restrict (band N)
  let ν := volume.restrict E
  let J : ℝ × ℝ × ℝ → ℝ := fun p => weight N p.1 * kernel K f p.1 p.2.1 p.2.2
  let G : ℝ × ℝ × ℝ → ℝ := fun p => weight N p.1 * (K p.2.2 * f (p.2.1-p.2.2/p.1))
  have pos : ∀ l ∈ band N, 0 < l := fun l hl => by
    have := (show 5*N/4 ≤ l from hl.1)
    linarith
  have aePos : ∀ᵐ l ∂μ, 0 < l :=
    (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall pos)
  have wc : Continuous (weight N) := (bump.continuous_normed.comp
    (continuous_id.div_const N)).div_const N
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 5*N/4) (b := 7*N/4)).exists_bound_of_continuousOn wc.continuousOn
  have hJ : Integrable J (domain E N) := by
    apply hi.bdd_mul (wc.measurable.comp measurable_fst).aestronglyMeasurable
    exact (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν.prod volume)).ae
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hM))
  have mG : Measurable G := by dsimp [G]; fun_prop
  have mJ : Measurable J := by dsimp [J, kernel]; fun_prop
  have hG : Integrable G (domain E N) := by
    refine ⟨mG.aestronglyMeasurable, ?_⟩
    have hJfin := hJ.2
    change (∫⁻ p, ‖J p‖ₑ ∂μ.prod (ν.prod volume)) < ∞ at hJfin
    change (∫⁻ p, ‖G p‖ₑ ∂μ.prod (ν.prod volume)) < ∞
    rw [lintegral_prod _ mG.enorm.aemeasurable] 
    rw [lintegral_prod _ mJ.enorm.aemeasurable] at hJfin
    refine (lintegral_congr_ae ?_).trans_lt hJfin
    filter_upwards [aePos] with l hl
    have mg : Measurable (fun p : ℝ × ℝ => G (l,p)) :=
      mG.comp (measurable_const.prodMk measurable_id)
    have mj : Measurable (fun p : ℝ × ℝ => J (l,p)) :=
      mJ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ p, ‖G (l,p)‖ₑ ∂ν.prod volume) = ∫⁻ p, ‖J (l,p)‖ₑ ∂ν.prod volume
    rw [lintegral_prod _ mg.enorm.aemeasurable, lintegral_prod _ mj.enorm.aemeasurable]
    exact lintegral_congr fun x => norm_change K f km fm hl x (weight N l)
  have eq₁ : averaged K f E N = ∫ p, G p ∂domain E N := by
    rw [domain, integral_prod _ hG]
    apply integral_congr_ae
    filter_upwards [aePos, hG.prod_right_ae] with l hl hGl
    rw [integral_prod _ hGl]
    change weight N l * (∫ x, U K f l x ∂ν) = ∫ x, (∫ z, weight N l * (K z * f (x-z/l))) ∂ν
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change weight N l * U K f l x = ∫ z, weight N l * (K z * f (x-z/l))
      rw [kernel_substitution K f hl x, integral_const_mul])
  rw [eq₁]
  change (∫ p, G p ∂μ.prod (ν.prod volume)) = _
  rw [rotate_integral (μ := μ) (ν := ν) (ξ := volume) hG]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change (∫ x, (∫ l, G (l,x,z) ∂μ) ∂ν) =
      K z * (∫ x, (∫ s, ψ s * f (x-(z/N)*s)) ∂ν)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (∫ l, weight N l * (K z * f (x-z/l)) ∂μ) =
        K z * ∫ s, ψ s * f (x-(z/N)*s)
      simp_rw [show ∀ l, weight N l * (K z * f (x-z/l)) =
        K z * (weight N l * f (x-z/l)) from fun l => by ring]
      rw [integral_const_mul]
      exact congrArg (fun y : ℝ => K z * y) (reciprocal_avg f (by linarith) x z)

private theorem translation_continuous (u : ℝ → ℝ) (hu : Integrable u) :
    Continuous (fun s : ℝ => ∫ x, ‖u (x - s) - u x‖) := by
  let U : ℝ →₁[volume] ℝ := (memLp_one_iff_integrable.mpr hu).toLp u
  have hU : (U : ℝ → ℝ) =ᵐ[volume] u := MemLp.coeFn_toLp _
  let tr (s : ℝ) : C(ℝ, ℝ) := ⟨fun x => x - s, continuous_id.sub continuous_const⟩
  have htr : Continuous tr := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
    fun_prop
  have hm (s : ℝ) : MeasurePreserving (tr s) volume volume :=
    measurePreserving_sub_right volume s
  let V (s : ℝ) : ℝ →₁[volume] ℝ := Lp.compMeasurePreserving (tr s) (hm s) U
  have hV : Continuous V :=
    Continuous.compMeasurePreservingLp continuous_const htr hm (by simp)
  have heq (s : ℝ) : ‖V s - U‖ = ∫ x, ‖u (x - s) - u x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V s) U, Lp.coeFn_compMeasurePreserving U (hm s),
      (hm s).quasiMeasurePreserving.ae_eq_comp hU, hU] with x h₁ h₂ h₃ h₄
    change V s x = U (x - s) at h₂
    change U (x - s) = u (x - s) at h₃
    change (V s - U) x = V s x - U x at h₁
    rw [h₁, h₂, h₃, h₄]
  have hc : Continuous (fun s => ‖V s - U‖) := (hV.sub continuous_const).norm
  simpa only [heq] using hc

private theorem ψnonneg (s : ℝ) : 0 ≤ ψ s :=
  div_nonneg (bump.nonneg_normed _) (sq_nonneg _)

private theorem ψintegrable : Integrable ψ := by
  have hs : IntegrableOn ψ recipBand := psi_smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hs' := (integrable_indicator_iff (s := recipBand) measurableSet_Icc).2 hs
  refine hs'.congr (Eventually.of_forall fun s => ?_)
  by_cases hm : s ∈ recipBand
  · exact indicator_of_mem hm ψ
  · rw [indicator_of_notMem hm, psi_zero hm]

private theorem ψmass : (∫ s, ψ s) = 1 := by
  have h := reciprocal_avg (fun _ => 1) (N := 1) one_pos 0 0
  simpa only [mul_one, weight_mass one_pos] using h.symm

noncomputable def pair (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :=
  ∫ x in E, ∫ s, ψ s * f (x-a*s)

private theorem shift_int_bound (v : ℝ → ℝ) (hi : Integrable v) (E : Set ℝ) (a : ℝ) :
    (∫ x in E, ‖v (x-a)‖) ≤ ∫ x, ‖v x‖ := by
  calc
    _ ≤ ∫ x, ‖v (x-a)‖ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) (hi.norm.comp_sub_right a)
    _ = _ := integral_sub_right_eq_self (fun x => ‖v x‖) a

private theorem shift_int_lim (v : ℝ → ℝ) (hv : Integrable v) (E : Set ℝ) :
    Tendsto (fun a : ℝ => ∫ x in E, v (x-a)) (𝓝 0) (𝓝 (∫ x in E, v x)) := by
  have hc := (translation_continuous v hv).continuousAt (x := (0:ℝ)).tendsto
  simp only [sub_zero, sub_self, norm_zero, integral_zero] at hc
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun a => ?_) hc
  rw [Real.dist_eq, ← integral_sub (hv.comp_sub_right a).integrableOn hv.integrableOn]
  calc
    _ ≤ ∫ x in E, ‖v (x-a) - v x‖ := abs_integral_le_integral_abs
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) (((hv.comp_sub_right a).sub hv).norm)

private theorem pair_swap (v : ℝ → ℝ) (vm : Measurable v) (vi : Integrable v)
    (E : Set ℝ) (a : ℝ) :
    pair v E a = ∫ s, ψ s * ∫ x in E, v (x-a*s) := by
  let J : ℝ × ℝ → ℝ := fun p => ψ p.1 * v (p.2-a*p.1)
  have jm : Measurable J := by
    have pm := psi_smooth.continuous.measurable
    dsimp [J]
    fun_prop
  have ji : Integrable J (volume.prod (volume.restrict E)) := by
    refine (integrable_prod_iff jm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun s =>
      ((vi.comp_sub_right (a*s)).const_mul (ψ s)).integrableOn, ?_⟩
    apply (ψintegrable.mul_const (∫ x, ‖v x‖)).mono'
      jm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine Eventually.of_forall fun s => ?_
    have hn : 0 ≤ ∫ x in E, ‖J (s,x)‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_of_nonneg hn]
    simp only [J, norm_mul, Real.norm_of_nonneg (ψnonneg s), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (shift_int_bound v vi E (a*s)) (ψnonneg s)
  calc
    _ = ∫ s, ∫ x in E, J (s,x) := (integral_integral_swap ji).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun s => integral_const_mul (ψ s) (fun x => v (x-a*s)))

private theorem pair_truncate (f : ℝ → ℝ) {E : Set ℝ} (em : MeasurableSet E)
    {R M a : ℝ} (eR : E ⊆ Icc (-R) R) (ha : |a| ≤ M) :
    pair f E a = pair ((Icc (-(R+M)) (R+M)).indicator f) E a := by
  apply setIntegral_congr_fun em
  intro x hx
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  change ψ s * f (x-a*s) = ψ s * (Icc (-(R+M)) (R+M)).indicator f (x-a*s)
  by_cases hs : s ∈ recipBand
  · have hsa : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [indicator_of_mem]
    exact abs_le.mp (calc
      |x-a*s| ≤ |x| + |a*s| := abs_sub _ _
      _ ≤ R+M := add_le_add (abs_le.mpr (eR hx)) (by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg a) hsa).trans ha))
  · rw [psi_zero hs, zero_mul, zero_mul]

private theorem pair_v_bound (v : ℝ → ℝ) (vm : Measurable v) (vi : Integrable v)
    (E : Set ℝ) (a : ℝ) :
    |pair v E a| ≤ ∫ x, ‖v x‖ := by
  rw [pair_swap v vm vi E a]
  have h := norm_integral_le_of_norm_le (ψintegrable.mul_const (∫ x, ‖v x‖))
    (f := fun s => ψ s * ∫ x in E, v (x-a*s)) (Eventually.of_forall fun s => by
      rw [norm_mul, Real.norm_of_nonneg (ψnonneg s)]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (shift_int_bound v vi E (a*s))) (ψnonneg s))
  simpa only [Real.norm_eq_abs, integral_mul_const, ψmass, one_mul] using h

private theorem pair_v_lim (v : ℝ → ℝ) (vm : Measurable v) (vi : Integrable v) (E : Set ℝ) :
    Tendsto (pair v E) (𝓝 0) (𝓝 (∫ x in E, v x)) := by
  have mb (a : ℝ) : Measurable (fun s => ψ s * ∫ x in E, v (x-a*s)) := by
    have ms : Measurable (fun p : ℝ × ℝ => v (p.2-a*p.1)) := by fun_prop
    apply psi_smooth.continuous.measurable.mul
    exact ms.stronglyMeasurable.integral_prod_right'.measurable
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun (a s : ℝ) => ψ s * ∫ x in E, v (x-a*s))
    (f := fun s => ψ s * ∫ x in E, v x) (l := 𝓝 0)
    (fun s => ψ s * ∫ x, ‖v x‖)
    (Eventually.of_forall fun a => (mb a).aestronglyMeasurable)
    (Eventually.of_forall fun a => Eventually.of_forall fun s => by
      rw [norm_mul, Real.norm_of_nonneg (ψnonneg s)]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
        (shift_int_bound v vi E (a*s))) (ψnonneg s))
    (ψintegrable.mul_const _)
    (Eventually.of_forall fun s => by
      have ht : Tendsto (fun a : ℝ => a*s) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.mul_const s).continuousAt (x := (0:ℝ)).tendsto
      exact ((shift_int_lim v vi E).comp ht).const_mul (ψ s))
  rw [integral_mul_const, ψmass, one_mul] at h
  exact h.congr (fun a => (pair_swap v vm vi E a).symm)

private theorem pair_f_lim (f : ℝ → ℝ) (fm : Measurable f) (fl : LocallyIntegrable f volume)
    {R : ℝ} {E : Set ℝ} (em : MeasurableSet E) (eR : E ⊆ Icc (-R) R) :
    Tendsto (pair f E) (𝓝 0) (𝓝 (∫ x in E, f x)) := by
  let S := Icc (-(R+1)) (R+1)
  let v := S.indicator f
  have vm : Measurable v := fm.indicator measurableSet_Icc
  have vi : Integrable v := (integrable_indicator_iff (s := S) measurableSet_Icc).2
    (fl.integrableOn_isCompact (show IsCompact S from isCompact_Icc))
  have he : (∫ x in E, v x) = ∫ x in E, f x := by
    apply setIntegral_congr_fun em
    intro x hx
    have h : x ∈ S := abs_le.mp (show |x| ≤ R+1 by linarith [abs_le.mpr (eR hx)])
    exact indicator_of_mem h f
  rw [← he]
  apply (pair_v_lim v vm vi E).congr'
  have hn : ∀ᶠ a : ℝ in 𝓝 0, |a| < 1 :=
    continuous_abs.continuousAt (x := (0:ℝ)).tendsto (gt_mem_nhds (by norm_num))
  filter_upwards [hn] with a ha
  exact (pair_truncate f em eR ha.le).symm

private theorem pair_bound (f : ℝ → ℝ) (fm : Measurable f) (fl : LocallyIntegrable f volume)
    (hs : SignedTests f) {R : ℝ} {E : Set ℝ} (em : MeasurableSet E)
    (eR : E ⊆ Icc (-R) R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, |pair f E a| ≤ B := by
  let S := Icc (-(R+1)) (R+1)
  let v := S.indicator f
  have vm : Measurable v := fm.indicator measurableSet_Icc
  have vi : Integrable v := (integrable_indicator_iff (s := S) measurableSet_Icc).2
    (fl.integrableOn_isCompact (show IsCompact S from isCompact_Icc))
  let R' := max 1 R
  have eR' : ∀ x ∈ E, |x| ≤ R' := fun x hx => (abs_le.mpr (eR hx)).trans (le_max_right _ _)
  obtain ⟨C,hC,hb⟩ := affine_test f hs (R := R') (le_max_left _ _)
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono eR).trans_lt measure_Icc_lt_top⟩
  let B := (∫ x, ‖v x‖) + (volume.restrict E).real univ * C
  have b1 : 0 ≤ ∫ x, ‖v x‖ := integral_nonneg fun _ => norm_nonneg _
  have b2 : 0 ≤ (volume.restrict E).real univ * C := by positivity
  refine ⟨B, add_nonneg b1 b2, fun a => ?_⟩
  rcases le_total |a| 1 with ha | ha
  · rw [pair_truncate f em eR ha]
    exact (pair_v_bound v vm vi E a).trans (le_add_of_nonneg_right b2)
  · have ha' : ∀ᵐ x ∂volume.restrict E, ‖∫ s, ψ s * f (x-a*s)‖ ≤ C :=
      (ae_restrict_iff' em).2 (Eventually.of_forall fun x hx => hb x a (eR' x hx) ha)
    apply (norm_integral_le_of_norm_le_const ha').trans
    change C * (volume.restrict E).real univ ≤ B
    rw [mul_comm C]
    exact le_add_of_nonneg_left b1


private theorem signed_limit : SignedAverageLimit := by
  intro K f km kp ki k1 fm fl hs R E em eR hInt
  obtain ⟨B,hB,hb⟩ := pair_bound f fm fl hs em eR
  have hm : Measurable (pair f E) := by
    have mp := psi_smooth.continuous.measurable
    have h : Measurable (fun p : (ℝ × ℝ) × ℝ => ψ p.2 * f (p.1.2-p.1.1*p.2)) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
  have hd : Tendsto (fun N : ℝ => ∫ z, K z * pair f E (z/N)) atTop
      (𝓝 (∫ z, K z * (∫ x in E, f x))) :=
    tendsto_integral_filter_of_dominated_convergence (fun z => K z * B)
      (Eventually.of_forall fun N => (km.mul (hm.comp (measurable_id.div_const N))).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_of_nonneg (kp z).le, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hb _) (kp z).le)
      (ki.mul_const B)
      (Eventually.of_forall fun z => by
        have ht : Tendsto (fun N : ℝ => z/N) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul z
        exact ((pair_f_lim f fm fl em eR).comp ht).const_mul (K z))
  rw [integral_mul_const, k1, one_mul] at hd
  apply hd.congr'
  filter_upwards [hInt, eventually_ge_atTop (1:ℝ)] with N hi hn
  exact (averaged_change K f km fm hn hi).symm


theorem prove : OMA.R_mo_359854_R1_H2_R1_H2_R1.H3 :=
  transfer neg_finite signed_limit

end OMA.P_mo_359854_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_359854_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_359854_R1_H2_R1_H2_R1_H3.prove
