import OMAStatements.S_mo_368377
import Mathlib

namespace M368377

open Complex Filter Topology

def X : Set ℂ := {z : ℂ | |z⁻¹.re - 2| < 1}

noncomputable def φ (ε : ℝ) (z : ℂ) : ℂ := (2 + (z - 2 * z ^ 2) / (z ^ 2 + ε * (4 * z - 1)))⁻¹

lemma cont {z : ℂ} (h : z ≠ 0) : ContinuousAt (fun z : ℂ => |z⁻¹.re - 2|) z :=
  ((continuous_re.continuousAt.comp (continuousAt_inv₀ h)).sub continuousAt_const).abs

lemma ne0 {z : ℂ} (hz : z ∈ X) : z ≠ 0 := by
  rintro rfl; norm_num [X] at hz

lemma X_open : IsOpen X :=
  isOpen_iff_mem_nhds.2 fun _ hz => (cont (ne0 hz)).eventually_lt_const hz

lemma cl {z : ℂ} (hz : z ∈ closure X) (h : z ≠ 0) : |z⁻¹.re - 2| ≤ 1 :=
  (cont h).continuousWithinAt.closure_le hz continuousWithinAt_const fun _ hy => le_of_lt hy

lemma key {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0 → |z⁻¹.re - 2| ≤ 1) :
    z ^ 2 + ε * (4 * z - 1) ≠ 0 ∧ |((z - 2 * z ^ 2) / (z ^ 2 + ε * (4 * z - 1))).re| < 1 := by
  rcases eq_or_ne z 0 with rfl | h
  · simp [hε.ne']
  have hu : |(z⁻¹ - 2).re| ≤ 1 := by simpa using hz h
  have hD : z ^ 2 + ε * (4 * z - 1) = z ^ 2 * (1 + 4 * ε - ε * (z⁻¹ - 2) ^ 2) := by
    field_simp; ring
  have hN : z - 2 * z ^ 2 = z ^ 2 * (z⁻¹ - 2) := by field_simp
  rw [hD, hN, mul_div_mul_left _ _ (pow_ne_zero 2 h), mul_ne_zero_iff,
    and_iff_right (pow_ne_zero 2 h)]
  generalize z⁻¹ - 2 = u at hu ⊢
  set d := 1 + 4 * ε - ε * u ^ 2 with hd
  have hre : d.re = 1 + 4 * ε - ε * (u.re ^ 2 - u.im ^ 2) := by simp [hd, pow_two]
  have hs : u.re ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hu
  have h1 : 1 + ε * u.im ^ 2 < d.re := by nlinarith
  have h2 : 0 ≤ ε * u.im ^ 2 := by positivity
  have hd0 : d ≠ 0 := fun h => by simp [h] at h1; linarith
  have hp := normSq_pos.2 hd0
  have h3 : u.re * d.re + u.im * d.im = u.re * (d.re - 2 * (ε * u.im ^ 2)) := by
    simp [hd, pow_two]; ring
  refine ⟨hd0, ?_⟩
  rw [div_re, ← add_div, h3, abs_div, abs_of_pos hp, div_lt_one hp, abs_mul, normSq_apply]
  refine (mul_le_of_le_one_left (abs_nonneg _) hu).trans_lt (abs_lt.2 ⟨?_, ?_⟩) <;>
    nlinarith [mul_self_nonneg d.im, mul_self_nonneg (d.re - 1)]

lemma φ_mem {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0 → |z⁻¹.re - 2| ≤ 1) : φ ε z ∈ X := by
  show |(φ ε z)⁻¹.re - 2| < 1
  rw [φ, inv_inv]
  simpa using (key hε hz).2

lemma φ_diff {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ≠ 0 → |z⁻¹.re - 2| ≤ 1) :
    DifferentiableAt ℂ (φ ε) z := by
  obtain ⟨h1, h2⟩ := key hε hz
  have : 2 + (z - 2 * z ^ 2) / (z ^ 2 + ε * (4 * z - 1)) ≠ 0 := fun e => by
    rw [eq_neg_of_add_eq_zero_right e] at h2; norm_num at h2
  unfold φ; fun_prop (disch := assumption)

lemma lim {z : ℂ} (h : z ≠ 0) : Tendsto (fun k : ℕ => φ (1 / (k + 1)) z) atTop (𝓝 z) := by
  have e : 2 + (z - 2 * z ^ 2) / z ^ 2 = z⁻¹ := by field_simp; ring
  have hc : ContinuousAt (fun ε : ℝ => φ ε z) 0 := by
    unfold φ; fun_prop (disch := simp [h, e])
  have e0 : φ 0 z = z := by simp [φ, e]
  have := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rwa [e0] at this

lemma X_conn : IsConnected X := by
  have := (((convex_ball (2 : ℝ) 1).linear_preimage reLm).isConnected ⟨2, by simp⟩).image _
    (continuousOn_inv₀.mono fun w hw (h : w = 0) => by norm_num [h, Real.dist_eq] at hw)
  rwa [Set.image_inv_eq_inv] at this

lemma X_bdd : Bornology.IsBounded X :=
  (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
    have h : 1 < ‖z‖⁻¹ := by
      rw [← norm_inv]; linarith [(abs_lt.1 hz.out).1, re_le_norm z⁻¹]
    simpa using (one_lt_inv_iff₀.1 h).2

lemma front {r : ℝ} (hr : |r - 2| = 1) : (r : ℂ)⁻¹ ∈ frontier X := by
  have h0 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 fun h => by norm_num [h] at hr)
  rw [X_open.frontier_eq]
  exact ⟨mem_closure_of_tendsto (lim h0) (.of_forall fun _ => φ_mem (by positivity) (by simp [hr])),
    by simp [X, hr]⟩

lemma zero_front : (0 : ℂ) ∈ frontier X := by
  rw [X_open.frontier_eq]
  refine ⟨?_, fun h => ne0 h rfl⟩
  have := map_mem_closure (f := fun t : ℝ => (t : ℂ) / (2 * t + I)) (t := X)
    (Continuous.div (by fun_prop) (by fun_prop) fun t => by simp [Complex.ext_iff])
    (by simp : (0 : ℝ) ∈ closure {0}ᶜ) fun t (ht : t ≠ 0) => by
      show |((t : ℂ) / (2 * t + I))⁻¹.re - 2| < 1
      simp only [inv_div]
      simp [add_div, ht]
  simpa using this

lemma not_homeo (h : AddCircle (1 : ℝ) ≃ₜ frontier X) : False := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (h.symm ⟨0, zero_front⟩)
  have hP : IsPreconnected ({↑a}ᶜ : Set (AddCircle (1 : ℝ))) := by
    show IsPreconnected (AddCircle.openPartialHomeomorphCoe 1 a).target
    rw [← (AddCircle.openPartialHomeomorphCoe 1 a).image_source_eq_target]
    exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 1).continuousOn
  have hne : ∀ x ∈ ({↑a}ᶜ : Set (AddCircle (1 : ℝ))), (h x : ℂ) ≠ 0 := fun x hx e =>
    hx ((h.eq_symm_apply.2 (Subtype.ext e)).trans ha.symm)
  have mem : ∀ r : ℝ, |r - 2| = 1 → r ∈ (fun x => (h x : ℂ)⁻¹.re) '' {↑a}ᶜ := fun r hr => by
    refine ⟨h.symm ⟨_, front hr⟩, fun e => ?_, by simp⟩
    rw [Set.mem_singleton_iff, ha, h.symm.injective.eq_iff, Subtype.mk.injEq, inv_eq_zero,
      ofReal_eq_zero] at e
    norm_num [e] at hr
  have hc : ContinuousOn (fun x => (h x : ℂ)⁻¹.re) {↑a}ᶜ :=
    continuous_re.comp_continuousOn
      ((continuous_subtype_val.comp h.continuous).continuousOn.inv₀ hne)
  obtain ⟨x, -, e⟩ := (hP.image _ hc).Icc_subset (mem 1 (by norm_num)) (mem 3 (by norm_num))
    (show (2 : ℝ) ∈ Set.Icc 1 3 by norm_num)
  exact (h x).2.2 (interior_maximal subset_rfl X_open (show |(h x : ℂ)⁻¹.re - 2| < 1 by
    rw [show (h x : ℂ)⁻¹.re = 2 from e]; norm_num))

end M368377

theorem OMA.solution : type_of% @OMA.S_mo_368377.main := by
  intro H
  obtain ⟨h⟩ := (H M368377.X M368377.X_open M368377.X_conn M368377.X_bdd).1
    ⟨fun k => M368377.φ (1 / (k + 1)), fun k => by
      have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
      exact ⟨fun z hz => (M368377.φ_diff hε (M368377.cl hz)).continuousAt.continuousWithinAt,
        fun z hz => M368377.φ_mem hε (M368377.cl hz),
        fun z hz => (M368377.φ_diff hε (M368377.cl (subset_closure hz))).differentiableWithinAt⟩,
      fun z hz => M368377.lim (M368377.ne0 hz)⟩
  exact M368377.not_homeo ((AddCircle.homeomorphCircle one_ne_zero).trans h)
