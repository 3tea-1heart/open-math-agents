import OMAReductions.R_mo_359854_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_359854_R1_H2_R1_H2_R1_H2

open MeasureTheory Filter Set Topology
open scoped ENNReal ContDiff

private lemma setLIntegral_comp_mul_left {α a b : ℝ} (hα : 0 < α) (F : ℝ → ℝ≥0∞) :
    ∫⁻ l in Icc a b, F (α * l) =
      ENNReal.ofReal α⁻¹ * ∫⁻ l' in Icc (α * a) (α * b), F l' := by
  let e := MeasurableEquiv.mulLeft₀ α hα.ne'
  have hpre : ∀ l : ℝ, l ∈ Icc a b ↔ α * l ∈ Icc (α * a) (α * b) := fun l => by
    simp only [mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have heq : (Icc a b).indicator (fun l => F (α * l)) =
      fun l => (Icc (α * a) (α * b)).indicator F (e l) := by
    funext l
    have hel : e l = α * l := rfl
    by_cases hl : l ∈ Icc a b
    · rw [hel, indicator_of_mem hl, indicator_of_mem ((hpre l).mp hl)]
    · rw [hel, indicator_of_notMem hl, indicator_of_notMem (fun h => hl ((hpre l).mpr h))]
  rw [heq, ← lintegral_map_equiv ((Icc (α * a) (α * b)).indicator F) e]
  have mp : Measure.map e volume = ENNReal.ofReal |α⁻¹| • volume :=
    Real.map_volume_mul_left hα.ne'
  rw [mp, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hα)]

private lemma dyadic_band_sum (H : ℝ → ℝ≥0∞) {N1 A : ℝ} (hN1 : 0 < N1) (hA : 0 ≤ A)
    (hband : ∀ M : ℝ, N1 ≤ M → ∫⁻ l in Icc M (2 * M), H l ≤ ENNReal.ofReal (A * M)) :
    ∀ (k : ℕ) (a : ℝ), N1 ≤ a →
      ∫⁻ l in Icc a ((2 : ℝ) ^ k * a), H l ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ k - 1) * a) := by
  intro k
  induction k with
  | zero =>
    intro a _
    simp only [pow_zero, one_mul, sub_self, mul_zero, zero_mul, ENNReal.ofReal_zero]
    rw [show Icc a a = {a} from Icc_self a, Measure.restrict_singleton, measure_singleton]
    simp
  | succ k ih =>
    intro a ha
    have ha_pos : 0 < a := hN1.trans_le ha
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hsub : Icc a ((2 : ℝ) ^ (k + 1) * a) ⊆
        Icc a ((2 : ℝ) ^ k * a) ∪ Icc ((2 : ℝ) ^ k * a) (2 * ((2 : ℝ) ^ k * a)) := by
      intro x hx
      rcases le_total x ((2 : ℝ) ^ k * a) with hle | hge
      · exact Or.inl ⟨hx.1, hle⟩
      · refine Or.inr ⟨hge, ?_⟩
        calc x ≤ (2 : ℝ) ^ (k + 1) * a := hx.2
          _ = 2 * ((2 : ℝ) ^ k * a) := by rw [pow_succ]; ring
    have h1 := ih a ha
    have h2 := hband ((2 : ℝ) ^ k * a) (by nlinarith)
    calc ∫⁻ l in Icc a ((2 : ℝ) ^ (k + 1) * a), H l
        ≤ ∫⁻ l in Icc a ((2 : ℝ) ^ k * a) ∪ Icc ((2 : ℝ) ^ k * a) (2 * ((2 : ℝ) ^ k * a)), H l :=
          lintegral_mono_set hsub
      _ ≤ (∫⁻ l in Icc a ((2 : ℝ) ^ k * a), H l) +
          (∫⁻ l in Icc ((2 : ℝ) ^ k * a) (2 * ((2 : ℝ) ^ k * a)), H l) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ k - 1) * a) +
          ENNReal.ofReal (A * ((2 : ℝ) ^ k * a)) := add_le_add h1 h2
      _ = ENNReal.ofReal (A * ((2 : ℝ) ^ (k + 1) - 1) * a) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hpow_ge)) ha_pos.le)
                (by positivity)]
          congr 1; rw [pow_succ]; ring

private lemma abs_band_estimate (K f : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1)
    (fm : Measurable f) (fl : LocallyIntegrable f volume)
    (ci : ∀ l : ℝ, 0 < l → ∀ x, Integrable (fun t => l * K (l * (x - t)) * f t))
    (hband : ∃ r A : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ ∀ᶠ N : ℝ in atTop,
      (∫⁻ l in Icc N (2 * N), ∫⁻ t in {t : ℝ | r ≤ |t|},
        ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A * N))
    (hB : ∃ B : ℝ, ∀ᶠ l : ℝ in atTop, ∀ R : ℝ, 1 ≤ R →
      let u := fun x : ℝ => ∫ t, l * K (l * (x - t)) * f t
      IntegrableOn u (Icc (-R) R) ∧ (∫ x in Icc (-R) R, |u x|) ≤ B * R) :
    ∃ r1 A1 B1 N1 : ℝ, 2 ≤ r1 ∧ 0 ≤ A1 ∧ 0 ≤ B1 ∧ 1 ≤ N1 ∧
      (∀ l : ℝ, N1 ≤ l → ∀ R : ℝ, 1 ≤ R →
        let u := fun x : ℝ => ∫ t, l * K (l * (x - t)) * f t
        IntegrableOn u (Icc (-R) R) ∧ (∫ x in Icc (-R) R, |u x|) ≤ B1 * R) ∧
      (∀ N : ℝ, N1 ≤ N →
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in {t : ℝ | r1 ≤ |t|},
          ENNReal.ofReal (K (l * (-t)) * |f t|)) ≤ ENNReal.ofReal (A1 * N)) := by
  obtain ⟨r, A, hr, hA, hband_ev⟩ := hband
  obtain ⟨B, hB_ev⟩ := hB
  rw [eventually_atTop] at hband_ev hB_ev
  obtain ⟨Nb, hNb⟩ := hband_ev
  obtain ⟨Nl, hNl⟩ := hB_ev
  have hB0 : 0 ≤ B := by
    have h1 := (hNl (max Nl 1) (le_max_left _ _) 1 le_rfl).2
    have hnn : 0 ≤ ∫ x in Icc (-(1 : ℝ)) 1, |∫ t, max Nl 1 * K (max Nl 1 * (x - t)) * f t| :=
      integral_nonneg (fun _ => abs_nonneg _)
    linarith
  let r1 : ℝ := 2 * r
  have hr1 : 2 ≤ r1 := by dsimp [r1]; linarith
  let N_base : ℝ := max Nb 1
  have hN_base_pos : 0 < N_base := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let N1 : ℝ := max (max (4 * N_base) (2 * max Nl 1)) 2
  have hN1_ge1 : 1 ≤ N1 := le_trans (by norm_num) (le_max_right _ _)
  have hN1_ge_Nl : Nl ≤ N1 := by
    have h1 : Nl ≤ max Nl 1 := le_max_left _ _
    have h2 : max Nl 1 ≤ 2 * max Nl 1 := by linarith [le_max_right Nl 1]
    exact le_trans h1 (le_trans h2 (le_trans (le_max_right _ _) (le_max_left _ _)))
  let M0 : ℝ := ∫ t in Icc (-r1) r1, max (-f t) 0
  have hM0_int : IntegrableOn (fun t => max (-f t) 0) (Icc (-r1) r1) :=
    (fl.integrableOn_isCompact isCompact_Icc).neg.pos_part
  have hM0_nn : 0 ≤ M0 := integral_nonneg (fun _ => le_max_right _ _)
  let A_plus : ℝ := (3 / 4 : ℝ) * (7 * B + 7 * M0 + 32 * A)
  have hAp_nn : 0 ≤ A_plus := by positivity
  refine ⟨r1, A + A_plus, B, N1, hr1, add_nonneg hA hAp_nn, hB0, hN1_ge1, ?_, ?_⟩
  · intro l hl R hR
    exact hNl l (hN1_ge_Nl.trans hl) R hR
  · intro N hN
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (hN1_ge1.trans hN)
    have hN4_ge : N_base ≤ N / 4 := by
      have : 4 * N_base ≤ N1 := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hN2_ge_Nl : Nl ≤ N / 2 := by
      have h1 : 2 * max Nl 1 ≤ N1 := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : Nl ≤ max Nl 1 := le_max_left _ _
      linarith
    have hN_ge_2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    let S_far : Set ℝ := {t : ℝ | r1 ≤ |t|}
    let S_near : Set ℝ := {t : ℝ | |t| < r1}
    have hS_far_m : MeasurableSet S_far :=
      measurableSet_le measurable_const continuous_abs.measurable
    let u : ℝ → ℝ → ℝ := fun l x => ∫ t, l * K (l * (x - t)) * f t
    have hum : Measurable (Function.uncurry u) := by
      have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * K (p.1.1 * (p.1.2 - p.2)) * f p.2) := by
        fun_prop
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hpt (l x : ℝ) (hl : 0 < l) :
        (∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (f t) 0)) ≤
          ENNReal.ofReal (|u l x| / l) +
          (∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
          (∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) := by
      have hint := ci l hl x
      let gp := fun t => l * K (l * (x - t)) * max (f t) 0
      let gm := fun t => l * K (l * (x - t)) * max (-f t) 0
      have hgp_m : Measurable gp := by dsimp [gp]; fun_prop
      have hgm_m : Measurable gm := by dsimp [gm]; fun_prop
      have hgp_int : Integrable gp := by
        refine hint.abs.mono' hgp_m.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hl.le (kp _).le) (le_max_right _ _)),
          abs_mul, abs_of_pos (mul_pos hl (kp _))]
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (mul_pos hl (kp _)).le
      have hgm_int : Integrable gm := by
        refine hint.abs.mono' hgm_m.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hl.le (kp _).le) (le_max_right _ _)),
          abs_mul, abs_of_pos (mul_pos hl (kp _))]
        exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (mul_pos hl (kp _)).le
      have hdiff : (fun t => l * K (l * (x - t)) * f t) = fun t => gp t - gm t := by
        funext t
        dsimp [gp, gm]
        have : f t = max (f t) 0 - max (-f t) 0 := by
          rcases le_total (f t) 0 with h | h
          · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
          · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
        conv_lhs => rw [this]
        ring
      have hu_eq : u l x = (∫ t, gp t) - (∫ t, gm t) := by
        dsimp [u]; rw [hdiff, integral_sub hgp_int hgm_int]
      have hreal : (∫ t, K (l * (x - t)) * max (f t) 0) ≤
          |u l x| / l + ∫ t, K (l * (x - t)) * max (-f t) 0 := by
        have hp_eq : ∫ t, gp t = l * ∫ t, K (l * (x - t)) * max (f t) 0 := by
          rw [← integral_const_mul]; congr 1; funext t; dsimp [gp]; ring
        have hm_eq : ∫ t, gm t = l * ∫ t, K (l * (x - t)) * max (-f t) 0 := by
          rw [← integral_const_mul]; congr 1; funext t; dsimp [gm]; ring
        have hle : ∫ t, gp t ≤ |u l x| + ∫ t, gm t := by
          linarith [le_abs_self (u l x)]
        rw [hp_eq, hm_eq] at hle
        have h1 : l * (∫ t, K (l * (x - t)) * max (f t) 0) ≤
            l * (|u l x| / l + ∫ t, K (l * (x - t)) * max (-f t) 0) := by
          rw [mul_add, mul_div_cancel₀ _ hl.ne']
          exact hle
        exact le_of_mul_le_mul_left h1 hl
      have hkp_int : Integrable (fun t => K (l * (x - t)) * max (f t) 0) := by
        have := hgp_int.const_mul l⁻¹
        refine this.congr (Eventually.of_forall fun t => ?_)
        dsimp [gp]; field_simp [hl.ne']
      have hkm_int : Integrable (fun t => K (l * (x - t)) * max (-f t) 0) := by
        have := hgm_int.const_mul l⁻¹
        refine this.congr (Eventually.of_forall fun t => ?_)
        dsimp [gm]; field_simp [hl.ne']
      have h_all : (∫⁻ t, ENNReal.ofReal (K (l * (x - t)) * max (f t) 0)) ≤
          ENNReal.ofReal (|u l x| / l) +
          ∫⁻ t, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hkp_int
              (Eventually.of_forall fun t => mul_nonneg (kp _).le (le_max_right _ _)),
            ← ofReal_integral_eq_lintegral_ofReal hkm_int
              (Eventually.of_forall fun t => mul_nonneg (kp _).le (le_max_right _ _)),
            ← ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hl.le)
              (integral_nonneg fun t => mul_nonneg (kp _).le (le_max_right _ _))]
        exact ENNReal.ofReal_le_ofReal hreal
      have hsplit : (∫⁻ t, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) =
          (∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
          (∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) := by
        have hc : S_near = S_farᶜ := by
          ext t; simp [S_near, S_far]
        rw [hc, add_comm]
        exact (lintegral_add_compl _ hS_far_m).symm
      rw [hsplit, ← add_assoc] at h_all
      exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans h_all
    let I_band : Set ℝ := Icc (N / 2) (4 * N)
    let I_box : Set ℝ := Icc (-(1 : ℝ)) 1
    have hstep :
        (∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (x - t)) * max (f t) 0)) ≤
        (∫⁻ x in I_box, ∫⁻ l in I_band, ENNReal.ofReal (|u l x| / l)) +
        (∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_near,
          ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
        (∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) := by
      have hm2 : Measurable (fun p : ℝ × ℝ => ∫⁻ t in S_near,
          ENNReal.ofReal (K (p.1 * (p.2 - t)) * max (-f t) 0)) := by
        have hm' : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (K (q.1.1 * (q.1.2 - q.2)) * max (-f q.2) 0)) := by fun_prop
        exact hm'.lintegral_prod_right'
      have hm3 : Measurable (fun p : ℝ × ℝ => ∫⁻ t in S_far,
          ENNReal.ofReal (K (p.1 * (p.2 - t)) * max (-f t) 0)) := by
        have hm' : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (K (q.1.1 * (q.1.2 - q.2)) * max (-f q.2) 0)) := by fun_prop
        exact hm'.lintegral_prod_right'
      have hinner (x : ℝ) :
          (∫⁻ l in I_band, ∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (f t) 0)) ≤
          (∫⁻ l in I_band, ENNReal.ofReal (|u l x| / l)) +
          (∫⁻ l in I_band, ∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
          (∫⁻ l in I_band, ∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) := by
        calc _ ≤ ∫⁻ l in I_band, (ENNReal.ofReal (|u l x| / l) +
                (∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
                (∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0))) := by
              apply setLIntegral_mono' measurableSet_Icc
              intro l hl
              exact hpt l x (by linarith [hl.1])
          _ = _ := by
              have m3_x : Measurable (fun l => ∫⁻ t in S_far,
                  ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) :=
                hm3.comp (measurable_id.prodMk measurable_const)
              have m2_x : Measurable (fun l => ∫⁻ t in S_near,
                  ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) :=
                hm2.comp (measurable_id.prodMk measurable_const)
              rw [lintegral_add_right _ m3_x, lintegral_add_right _ m2_x]
      calc _ ≤ ∫⁻ x in I_box, ((∫⁻ l in I_band, ENNReal.ofReal (|u l x| / l)) +
              (∫⁻ l in I_band, ∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) +
              (∫⁻ l in I_band, ∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0))) :=
            lintegral_mono hinner
        _ = _ := by
            have m3 : Measurable (fun x => ∫⁻ l in I_band,
                ∫⁻ t in S_far, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) :=
              (hm3.comp measurable_swap).lintegral_prod_right'
            have m2 : Measurable (fun x => ∫⁻ l in I_band,
                ∫⁻ t in S_near, ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) :=
              (hm2.comp measurable_swap).lintegral_prod_right'
            rw [lintegral_add_right _ m3, lintegral_add_right _ m2]
    have hT1 : (∫⁻ x in I_box, ∫⁻ l in I_band, ENNReal.ofReal (|u l x| / l)) ≤
        ENNReal.ofReal (7 * B * N) := by
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|u p.2 p.1| / p.2)) := by
        change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|Function.uncurry u p.swap| / p.2))
        fun_prop
      rw [lintegral_lintegral_swap hm.aemeasurable]
      calc _ ≤ ∫⁻ l in I_band, ENNReal.ofReal (2 * B / N) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro l hl
            have hl_pos : 0 < l := by linarith [hl.1]
            have hBl := hNl l (hN2_ge_Nl.trans hl.1) 1 le_rfl
            have hiu : IntegrableOn (fun x => |u l x| / l) I_box :=
              (hBl.1.abs).div_const l
            rw [← ofReal_integral_eq_lintegral_ofReal hiu
                  (Eventually.of_forall fun _ => div_nonneg (abs_nonneg _) hl_pos.le)]
            apply ENNReal.ofReal_le_ofReal
            rw [integral_div]
            have hle1 : (∫ x in I_box, |u l x|) ≤ B := by simpa [I_box, u] using hBl.2
            calc (∫ x in I_box, |u l x|) / l ≤ B / l :=
                  div_le_div_of_nonneg_right hle1 hl_pos.le
              _ ≤ B / (N / 2) := div_le_div_of_nonneg_left hB0 (by positivity) hl.1
              _ = 2 * B / N := by ring
        _ = ENNReal.ofReal (2 * B / N) * volume I_band := setLIntegral_const _ _
        _ = ENNReal.ofReal (7 * B) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hN_pos.ne']; ring
        _ ≤ ENNReal.ofReal (7 * B * N) := ENNReal.ofReal_le_ofReal (by nlinarith)
    have hT2 : (∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_near,
        ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) ≤
        ENNReal.ofReal (7 * M0 * N) := by
      have hm1 : Measurable (fun p : ℝ × ℝ => ∫⁻ t in S_near,
          ENNReal.ofReal (K (p.2 * (p.1 - t)) * max (-f t) 0)) := by
        have hm' : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal (K (q.1.2 * (q.1.1 - q.2)) * max (-f q.2) 0)) := by fun_prop
        exact hm'.lintegral_prod_right'
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      calc _ ≤ ∫⁻ l in I_band, ENNReal.ofReal (2 * M0 / N) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro l hl
            have hl_pos : 0 < l := by linarith [hl.1]
            have hm2 : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (K (l * (p.1 - p.2)) * max (-f p.2) 0)) := by fun_prop
            rw [lintegral_lintegral_swap hm2.aemeasurable]
            calc _ ≤ ∫⁻ t in S_near, ENNReal.ofReal (l⁻¹ * max (-f t) 0) := by
                  apply lintegral_mono
                  intro t
                  simp_rw [ENNReal.ofReal_mul (kp _).le]
                  rw [lintegral_mul_const _ (by fun_prop), ENNReal.ofReal_mul (inv_nonneg.mpr hl_pos.le)]
                  apply mul_le_mul_of_nonneg_right _ zero_le
                  calc ∫⁻ x in I_box, ENNReal.ofReal (K (l * (x - t)))
                      ≤ ∫⁻ x, ENNReal.ofReal (K (l * (x - t))) :=
                        lintegral_mono' Measure.restrict_le_self le_rfl
                    _ = ∫⁻ y, ENNReal.ofReal (K (l * y)) := by
                        simpa [sub_eq_add_neg] using
                          lintegral_add_right_eq_self (fun y => ENNReal.ofReal (K (l * y))) (-t)
                    _ = ENNReal.ofReal l⁻¹ * ∫⁻ u, ENNReal.ofReal (K u) := by
                        let e := MeasurableEquiv.mulLeft₀ l hl_pos.ne'
                        have hmap : Measure.map e volume = ENNReal.ofReal |l⁻¹| • volume :=
                          Real.map_volume_mul_left hl_pos.ne'
                        rw [show (fun y => ENNReal.ofReal (K (l * y))) =
                            fun y => ENNReal.ofReal (K (e y)) from rfl,
                            ← lintegral_map_equiv (fun u => ENNReal.ofReal (K u)) e,
                            hmap, lintegral_smul_measure,
                            smul_eq_mul, abs_of_pos (inv_pos.mpr hl_pos)]
                    _ = ENNReal.ofReal l⁻¹ := by
                        rw [← ofReal_integral_eq_lintegral_ofReal ki
                              (Eventually.of_forall fun _ => (kp _).le), k1, ENNReal.ofReal_one, mul_one]
              _ ≤ ∫⁻ t in Icc (-r1) r1, ENNReal.ofReal (l⁻¹ * max (-f t) 0) :=
                  lintegral_mono_set (fun t ht => abs_le.mp (le_of_lt ht))
              _ = ENNReal.ofReal (l⁻¹ * M0) := by
                  rw [← ofReal_integral_eq_lintegral_ofReal (hM0_int.const_mul l⁻¹)
                        (Eventually.of_forall fun _ => mul_nonneg (inv_nonneg.mpr hl_pos.le) (le_max_right _ _)),
                      integral_const_mul]
              _ ≤ ENNReal.ofReal (2 * M0 / N) := by
                  apply ENNReal.ofReal_le_ofReal
                  rw [inv_mul_eq_div]
                  calc M0 / l ≤ M0 / (N / 2) := div_le_div_of_nonneg_left hM0_nn (by positivity) hl.1
                    _ = 2 * M0 / N := by ring
        _ = ENNReal.ofReal (2 * M0 / N) * volume I_band := setLIntegral_const _ _
        _ = ENNReal.ofReal (7 * M0) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hN_pos.ne']; ring
        _ ≤ ENNReal.ofReal (7 * M0 * N) := ENNReal.ofReal_le_ofReal (by nlinarith)
    have hband_dyad :
        (∫⁻ l' in Icc (N / 4) (8 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l' * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (8 * A * N) := by
      have h1 := dyadic_band_sum
        (fun l' => ∫⁻ t in S_far, ENNReal.ofReal (K (l' * (-t)) * max (-f t) 0))
        hN_base_pos hA (fun M hM => by
          calc ∫⁻ l in Icc M (2 * M), ∫⁻ t in S_far,
                ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)
              ≤ ∫⁻ l in Icc M (2 * M), ∫⁻ t in {t : ℝ | r ≤ |t|},
                ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) :=
                lintegral_mono fun l => lintegral_mono_set (fun t ht => by
                  change r ≤ |t|; change r1 ≤ |t| at ht; dsimp [r1] at ht; linarith)
            _ ≤ ENNReal.ofReal (A * M) := hNb M ((le_max_left Nb 1).trans hM))
        5 (N / 4) hN4_ge
      have heq : (2 : ℝ) ^ 5 * (N / 4) = 8 * N := by norm_num; ring
      rw [heq] at h1
      exact h1.trans (ENNReal.ofReal_le_ofReal (by norm_num; nlinarith))
    have hT3 : (∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_far,
        ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0)) ≤
        ENNReal.ofReal (32 * A * N) := by
      calc _ ≤ ∫⁻ _x in I_box, ENNReal.ofReal (16 * A * N) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro x hx
            have hx_abs : |x| ≤ 1 := abs_le.mpr hx
            have hm : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (K (p.1 * (x - p.2)) * max (-f p.2) 0)) := by fun_prop
            rw [lintegral_lintegral_swap hm.aemeasurable]
            have hpoint : ∫⁻ t in S_far, ∫⁻ l in I_band,
                ENNReal.ofReal (K (l * (x - t)) * max (-f t) 0) ≤
                ENNReal.ofReal 2 * ∫⁻ t in S_far, ∫⁻ l' in Icc (N / 4) (8 * N),
                  ENNReal.ofReal (K (l' * (-t)) * max (-f t) 0) := by
              rw [← lintegral_const_mul _ (by
                have hm' : Measurable (fun p : ℝ × ℝ =>
                    ENNReal.ofReal (K (p.2 * (-p.1)) * max (-f p.1) 0)) := by fun_prop
                exact hm'.lintegral_prod_right')]
              apply setLIntegral_mono' hS_far_m
              intro t ht
              have ht_abs : 2 ≤ |t| := hr1.trans ht
              have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht_abs; linarith
              let α : ℝ := 1 - x / t
              have hdiv : |x / t| ≤ 1 / 2 := by
                rw [abs_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              have hα_lo : 1 / 2 ≤ α := by dsimp [α]; linarith [(abs_le.mp hdiv).2]
              have hα_hi : α ≤ 3 / 2 := by dsimp [α]; linarith [(abs_le.mp hdiv).1]
              have hα_pos : 0 < α := by linarith
              have hmul : ∀ l : ℝ, l * (x - t) = (α * l) * (-t) := fun l => by
                dsimp [α]; field_simp [ht_ne]; ring
              simp_rw [hmul]
              rw [setLIntegral_comp_mul_left hα_pos (fun l' => ENNReal.ofReal (K (l' * (-t)) * max (-f t) 0))]
              apply mul_le_mul'
              · apply ENNReal.ofReal_le_ofReal
                rw [inv_le_comm₀ hα_pos (by norm_num)]
                linarith
              · apply lintegral_mono_set
                intro l' hl'
                exact ⟨by nlinarith [hl'.1], by nlinarith [hl'.2]⟩
            refine hpoint.trans ?_
            have hm' : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (K (p.2 * (-p.1)) * max (-f p.1) 0)) := by fun_prop
            rw [lintegral_lintegral_swap hm'.aemeasurable]
            calc ENNReal.ofReal 2 * ∫⁻ l' in Icc (N / 4) (8 * N), ∫⁻ t in S_far,
                  ENNReal.ofReal (K (l' * (-t)) * max (-f t) 0)
                ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 * A * N) :=
                  mul_le_mul_of_nonneg_left hband_dyad zero_le
              _ = ENNReal.ofReal (16 * A * N) := by
                  rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
        _ = ENNReal.ofReal (16 * A * N) * volume I_box := setLIntegral_const _ _
        _ = ENNReal.ofReal (32 * A * N) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hLHS : ENNReal.ofReal (4 / 3 : ℝ) *
        (∫⁻ l' in Icc N (2 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l' * (-t)) * max (f t) 0)) ≤
        ∫⁻ x in I_box, ∫⁻ l in I_band, ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (x - t)) * max (f t) 0) := by
      have hinner_lb (x : ℝ) (hx : x ∈ I_box) :
          ENNReal.ofReal (2 / 3 : ℝ) *
            (∫⁻ l' in Icc N (2 * N), ∫⁻ t in S_far,
              ENNReal.ofReal (K (l' * (-t)) * max (f t) 0)) ≤
          ∫⁻ l in I_band, ∫⁻ t in S_far,
            ENNReal.ofReal (K (l * (x - t)) * max (f t) 0) := by
        have hx_abs : |x| ≤ 1 := abs_le.mpr hx
        have hm1 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (K (p.1 * (-p.2)) * max (f p.2) 0)) := by fun_prop
        have hm2 : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal (K (p.1 * (x - p.2)) * max (f p.2) 0)) := by fun_prop
        conv_lhs => rw [lintegral_lintegral_swap hm1.aemeasurable]
        conv_rhs => rw [lintegral_lintegral_swap hm2.aemeasurable]
        rw [← lintegral_const_mul _ (by
          have hm' : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal (K (p.2 * (-p.1)) * max (f p.1) 0)) := by fun_prop
          exact hm'.lintegral_prod_right')]
        apply setLIntegral_mono' hS_far_m
        intro t ht
        have ht_abs : 2 ≤ |t| := hr1.trans ht
        have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at ht_abs; linarith
        let α : ℝ := 1 - x / t
        have hdiv : |x / t| ≤ 1 / 2 := by
          rw [abs_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hα_lo : 1 / 2 ≤ α := by dsimp [α]; linarith [(abs_le.mp hdiv).2]
        have hα_hi : α ≤ 3 / 2 := by dsimp [α]; linarith [(abs_le.mp hdiv).1]
        have hα_pos : 0 < α := by linarith
        have hmul : ∀ l : ℝ, l * (x - t) = (α * l) * (-t) := fun l => by
          dsimp [α]; field_simp [ht_ne]; ring
        simp_rw [hmul]
        rw [setLIntegral_comp_mul_left hα_pos (fun l' => ENNReal.ofReal (K (l' * (-t)) * max (f t) 0))]
        apply mul_le_mul'
        · apply ENNReal.ofReal_le_ofReal
          rw [le_inv_comm₀ (by norm_num) hα_pos]
          linarith
        · apply lintegral_mono_set
          intro l' hl'
          exact ⟨by nlinarith [hl'.1], by nlinarith [hl'.2]⟩
      calc ENNReal.ofReal (4 / 3 : ℝ) *
            (∫⁻ l' in Icc N (2 * N), ∫⁻ t in S_far,
              ENNReal.ofReal (K (l' * (-t)) * max (f t) 0))
          = (ENNReal.ofReal (2 / 3 : ℝ) *
              (∫⁻ l' in Icc N (2 * N), ∫⁻ t in S_far,
                ENNReal.ofReal (K (l' * (-t)) * max (f t) 0))) * volume I_box := by
            rw [Real.volume_Icc, mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; norm_num
        _ = ∫⁻ _x in I_box, ENNReal.ofReal (2 / 3 : ℝ) *
              (∫⁻ l' in Icc N (2 * N), ∫⁻ t in S_far,
                ENNReal.ofReal (K (l' * (-t)) * max (f t) 0)) := (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono' measurableSet_Icc hinner_lb
    have hplus_bound :
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (-t)) * max (f t) 0)) ≤ ENNReal.ofReal (A_plus * N) := by
      have hcomb : ENNReal.ofReal (4 / 3 : ℝ) *
          (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
            ENNReal.ofReal (K (l * (-t)) * max (f t) 0)) ≤
          ENNReal.ofReal ((7 * B + 7 * M0 + 32 * A) * N) := by
        calc _ ≤ _ := hLHS
          _ ≤ _ := hstep
          _ ≤ ENNReal.ofReal (7 * B * N) + ENNReal.ofReal (7 * M0 * N) + ENNReal.ofReal (32 * A * N) :=
              add_le_add (add_le_add hT1 hT2) hT3
          _ = ENNReal.ofReal ((7 * B + 7 * M0 + 32 * A) * N) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                  ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hcomb (zero_le (a := ENNReal.ofReal (3 / 4 : ℝ)))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
          show (3 / 4 : ℝ) * (4 / 3 : ℝ) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
          ← ENNReal.ofReal_mul (by norm_num)] at hmul
      simpa [A_plus, mul_assoc] using hmul
    have hminus_bound :
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) ≤ ENNReal.ofReal (A * N) := by
      calc _ ≤ ∫⁻ l in Icc N (2 * N), ∫⁻ t in {t : ℝ | r ≤ |t|},
            ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) :=
            lintegral_mono fun l => lintegral_mono_set (fun t ht => by
              change r ≤ |t|; change r1 ≤ |t| at ht; dsimp [r1] at ht; linarith)
        _ ≤ ENNReal.ofReal (A * N) := hNb N (by linarith [le_max_left Nb 1])
    have habs_eq (l t : ℝ) :
        ENNReal.ofReal (K (l * (-t)) * |f t|) =
        ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) +
        ENNReal.ofReal (K (l * (-t)) * max (f t) 0) := by
      rw [← ENNReal.ofReal_add (mul_nonneg (kp _).le (le_max_right _ _))
            (mul_nonneg (kp _).le (le_max_right _ _))]
      congr 1
      have : |f t| = max (-f t) 0 + max (f t) 0 := by
        rcases le_total (f t) 0 with h | h
        · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h), max_eq_right h, add_zero]
        · rw [abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h), max_eq_left h, zero_add]
      rw [this]; ring
    simp_rw [habs_eq]
    have hsum_eq :
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
          (ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) +
           ENNReal.ofReal (K (l * (-t)) * max (f t) 0))) =
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) +
        (∫⁻ l in Icc N (2 * N), ∫⁻ t in S_far,
          ENNReal.ofReal (K (l * (-t)) * max (f t) 0)) := by
      have hinner (l : ℝ) :
          (∫⁻ t in S_far, (ENNReal.ofReal (K (l * (-t)) * max (-f t) 0) +
            ENNReal.ofReal (K (l * (-t)) * max (f t) 0))) =
          (∫⁻ t in S_far, ENNReal.ofReal (K (l * (-t)) * max (-f t) 0)) +
          (∫⁻ t in S_far, ENNReal.ofReal (K (l * (-t)) * max (f t) 0)) :=
        lintegral_add_right _ (by fun_prop)
      simp_rw [hinner]
      refine lintegral_add_right _ ?_
      have hm' : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (K (p.1 * (-p.2)) * max (f p.2) 0)) := by fun_prop
      exact hm'.lintegral_prod_right'
    rw [hsum_eq, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hminus_bound hplus_bound

private noncomputable def phiKernel (K : ℝ → ℝ) (N : ℝ) (y : ℝ) : ℝ :=
  (1 / N) * ∫ l in Icc N (2 * N), l * K (l * (-y))

private lemma phiKernel_nonneg (K : ℝ → ℝ) (kp : ∀ x, 0 < K x) {N : ℝ} (hN : 0 < N) (y : ℝ) :
    0 ≤ phiKernel K N y := by
  dsimp [phiKernel]
  apply mul_nonneg (by positivity)
  apply setIntegral_nonneg measurableSet_Icc
  intro l hl
  exact mul_nonneg (by linarith [hl.1]) (kp _).le

private lemma phiKernel_measurable (K : ℝ → ℝ) (km : Measurable K) (N : ℝ) :
    Measurable (phiKernel K N) := by
  change Measurable (fun y => (1 / N) * ∫ l in Icc N (2 * N), l * K (l * (-y)))
  have hm : Measurable (fun p : ℝ × ℝ => p.2 * K (p.2 * (-p.1))) := by fun_prop
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma phiKernel_integrable_on_l (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {N : ℝ} (hN : 0 < N) (y : ℝ) :
    IntegrableOn (fun l => l * K (l * (-y))) (Icc N (2 * N)) := by
  by_cases hy : y = 0
  · subst hy
    simp only [neg_zero, mul_zero]
    exact (continuous_id.mul continuous_const).integrableOn_Icc
  · refine ⟨(by fun_prop : Measurable (fun l => l * K (l * (-y)))).aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Icc N (2 * N))] fun l => l * K (l * (-y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
      exact mul_nonneg (by linarith [hl.1]) (kp _).le
    rw [hasFiniteIntegral_iff_ofReal hnn]
    have hle : (∫⁻ l in Icc N (2 * N), ENNReal.ofReal (l * K (l * (-y)))) ≤
        ENNReal.ofReal (2 * N) * ∫⁻ l, ENNReal.ofReal (K ((-y) * l)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      calc _ ≤ ∫⁻ l in Icc N (2 * N), ENNReal.ofReal (2 * N) * ENNReal.ofReal (K ((-y) * l)) := by
            apply setLIntegral_mono' measurableSet_Icc
            intro l hl
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm (-y) l]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hl.2 (kp _).le)
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    have heq : (∫⁻ l, ENNReal.ofReal (K ((-y) * l))) = ENNReal.ofReal |(-y)⁻¹| := by
      let e := MeasurableEquiv.mulLeft₀ (-y) (neg_ne_zero.mpr hy)
      have hmap : Measure.map e volume = ENNReal.ofReal |(-y)⁻¹| • volume :=
        Real.map_volume_mul_left (neg_ne_zero.mpr hy)
      rw [show (fun l => ENNReal.ofReal (K ((-y) * l))) =
          fun l => ENNReal.ofReal (K (e l)) from rfl,
          ← lintegral_map_equiv (fun u => ENNReal.ofReal (K u)) e,
          hmap, lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal ki (Eventually.of_forall fun _ => (kp _).le),
          k1, ENNReal.ofReal_one, mul_one]
    exact lt_of_le_of_lt (hle.trans_eq (by rw [heq])) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma ofReal_phiKernel (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {N : ℝ} (hN : 0 < N) (y : ℝ) :
    ENNReal.ofReal (phiKernel K N y) =
      ENNReal.ofReal (1 / N) * ∫⁻ l in Icc N (2 * N), ENNReal.ofReal (l * K (l * (-y))) := by
  dsimp [phiKernel]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  refine ofReal_integral_eq_lintegral_ofReal (phiKernel_integrable_on_l K km kp ki k1 hN y) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
  exact mul_nonneg (by linarith [hl.1]) (kp _).le

private lemma phiKernel_integrable_and_integral (K : ℝ → ℝ) (km : Measurable K)
    (kp : ∀ x, 0 < K x) (ki : Integrable K) (k1 : ∫ x, K x = 1) {N : ℝ} (hN : 0 < N) :
    Integrable (phiKernel K N) ∧ ∫ y, phiKernel K N y = 1 := by
  have hlint : ∫⁻ y, ENNReal.ofReal (phiKernel K N y) = 1 := by
    simp_rw [ofReal_phiKernel K km kp ki k1 hN]
    rw [lintegral_const_mul _ (by
      have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * K (p.2 * (-p.1)))) := by fun_prop
      exact hm.lintegral_prod_right')]
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * K (p.2 * (-p.1)))) := by fun_prop
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hinner (l : ℝ) (hl : l ∈ Icc N (2 * N)) :
        ∫⁻ y, ENNReal.ofReal (l * K (l * (-y))) = 1 := by
      have hl_pos : 0 < l := by linarith [hl.1]
      simp_rw [ENNReal.ofReal_mul hl_pos.le]
      rw [lintegral_const_mul _ (by fun_prop)]
      let e := MeasurableEquiv.mulLeft₀ (-l) (neg_ne_zero.mpr hl_pos.ne')
      have hmap : Measure.map e volume = ENNReal.ofReal |(-l)⁻¹| • volume :=
        Real.map_volume_mul_left (neg_ne_zero.mpr hl_pos.ne')
      have heq : (fun y => ENNReal.ofReal (K (l * (-y)))) =
          fun y => ENNReal.ofReal (K (e y)) := by
        funext y; dsimp [e]; congr 2; ring
      rw [heq, ← lintegral_map_equiv (fun u => ENNReal.ofReal (K u)) e,
          hmap, lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal ki (Eventually.of_forall fun _ => (kp _).le),
          k1, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hl_pos.le,
          abs_inv, abs_neg, abs_of_pos hl_pos, mul_inv_cancel₀ hl_pos.ne', ENNReal.ofReal_one]
    have heq : (∫⁻ l in Icc N (2 * N), ∫⁻ y, ENNReal.ofReal (l * K (l * (-y)))) =
        ∫⁻ _l in Icc N (2 * N), (1 : ℝ≥0∞) :=
      setLIntegral_congr_fun measurableSet_Icc hinner
    rw [heq, setLIntegral_const, one_mul, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
    rw [show 1 / N * (2 * N - N) = 1 by field_simp [hN.ne']; ring, ENNReal.ofReal_one]
  have hint : Integrable (phiKernel K N) := by
    refine ⟨(phiKernel_measurable K km N).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (phiKernel_nonneg K kp hN)), hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  have h1 : ENNReal.ofReal (∫ y, phiKernel K N y) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (phiKernel_nonneg K kp hN)),
        hlint, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (phiKernel_nonneg K kp hN)) zero_le_one).mp h1

private lemma phiKernel_tail (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ) :
    (∫ y in {y : ℝ | δ ≤ |y|}, phiKernel K N y) ≤ ∫ u in {u : ℝ | N * δ ≤ |u|}, K u := by
  have hS1 : MeasurableSet {y : ℝ | δ ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hS2 : MeasurableSet {u : ℝ | N * δ ≤ |u|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint1 : IntegrableOn (phiKernel K N) {y : ℝ | δ ≤ |y|} :=
    (phiKernel_integrable_and_integral K km kp ki k1 hN).1.integrableOn
  have hint2 : IntegrableOn K {u : ℝ | N * δ ≤ |u|} := ki.integrableOn
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (kp _).le),
      ofReal_integral_eq_lintegral_ofReal hint1 (Eventually.of_forall (phiKernel_nonneg K kp hN)),
      ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall fun _ => (kp _).le)]
  simp_rw [ofReal_phiKernel K km kp ki k1 hN]
  rw [lintegral_const_mul _ (by
    have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * K (p.2 * (-p.1)))) := by fun_prop
    exact hm.lintegral_prod_right')]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.2 * K (p.2 * (-p.1)))) := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc ENNReal.ofReal (1 / N) * ∫⁻ l in Icc N (2 * N), ∫⁻ y in {y : ℝ | δ ≤ |y|},
        ENNReal.ofReal (l * K (l * (-y)))
      ≤ ENNReal.ofReal (1 / N) * ∫⁻ _l in Icc N (2 * N), ∫⁻ u in {u : ℝ | N * δ ≤ |u|},
        ENNReal.ofReal (K u) := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        apply setLIntegral_mono' measurableSet_Icc
        intro l hl
        have hl_pos : 0 < l := by linarith [hl.1]
        simp_rw [ENNReal.ofReal_mul hl_pos.le]
        rw [lintegral_const_mul _ (by fun_prop)]
        let e := MeasurableEquiv.mulLeft₀ (-l) (neg_ne_zero.mpr hl_pos.ne')
        have hS_l : MeasurableSet {u : ℝ | l * δ ≤ |u|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        rw [← lintegral_indicator hS1]
        have heq : ({y : ℝ | δ ≤ |y|}).indicator (fun y => ENNReal.ofReal (K (l * (-y)))) =
            fun y => ({u : ℝ | l * δ ≤ |u|}).indicator (fun u => ENNReal.ofReal (K u)) (e y) := by
          funext y
          have hiff : y ∈ {y : ℝ | δ ≤ |y|} ↔ e y ∈ {u : ℝ | l * δ ≤ |u|} := by
            change δ ≤ |y| ↔ l * δ ≤ |(-l) * y|
            rw [abs_mul, abs_neg, abs_of_pos hl_pos]
            constructor <;> intro h <;> nlinarith
          by_cases hy : y ∈ {y : ℝ | δ ≤ |y|}
          · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
            dsimp [e]; congr 2; ring
          · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (hiff.mpr h))]
        have hmap : Measure.map e volume = ENNReal.ofReal |(-l)⁻¹| • volume :=
          Real.map_volume_mul_left (neg_ne_zero.mpr hl_pos.ne')
        rw [heq, ← lintegral_map_equiv _ e,
            hmap, lintegral_smul_measure,
            smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hl_pos.le,
            abs_inv, abs_neg, abs_of_pos hl_pos, mul_inv_cancel₀ hl_pos.ne',
            ENNReal.ofReal_one, one_mul, lintegral_indicator hS_l]
        exact lintegral_mono_set (fun u hu => le_trans (mul_le_mul_of_nonneg_right hl.1 hδ) hu)
    _ = ∫⁻ u in {u : ℝ | N * δ ≤ |u|}, ENNReal.ofReal (K u) := by
        rw [setLIntegral_const, Real.volume_Icc, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            show 1 / N * (2 * N - N) = 1 by field_simp [hN.ne']; ring, ENNReal.ofReal_one, mul_one]

private noncomputable def conv (Φ p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ y, Φ y * p (t - y)

private lemma conv_continuous {Φ g : ℝ → ℝ} (hΦ : Integrable Φ) (hg : Continuous g)
    (hM : ∃ M : ℝ, ∀ x, |g x| ≤ M) : Continuous (conv Φ g) := by
  obtain ⟨M, hM⟩ := hM
  refine continuous_of_dominated (bound := fun y => ‖Φ y‖ * max M 0) ?_ ?_ (hΦ.norm.mul_const _) ?_
  · intro t
    exact hΦ.aestronglyMeasurable.mul ((hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · intro t
    filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs (g (t - y))]
    exact mul_le_mul_of_nonneg_left ((hM (t - y)).trans (le_max_left _ _)) (norm_nonneg _)
  · filter_upwards with y
    exact continuous_const.mul (hg.comp (continuous_id.sub continuous_const))

private lemma conv_hasDerivAt {Φ g : ℝ → ℝ} (hΦ : Integrable Φ) (hg : Differentiable ℝ g)
    (hdg : Continuous (deriv g)) (hM0 : ∃ M0 : ℝ, ∀ x, |g x| ≤ M0)
    (hM1 : ∃ M1 : ℝ, ∀ x, |deriv g x| ≤ M1) (t : ℝ) :
    HasDerivAt (conv Φ g) (conv Φ (deriv g) t) t := by
  obtain ⟨M0, hM0⟩ := hM0
  obtain ⟨M1, hM1⟩ := hM1
  have hcont : Continuous g := hg.continuous
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s y => Φ y * g (s - y)) (F' := fun s y => Φ y * deriv g (s - y))
    (bound := fun y => ‖Φ y‖ * max M1 0) (s := univ) (x₀ := t)
    univ_mem
    (Eventually.of_forall fun s =>
      hΦ.aestronglyMeasurable.mul ((hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (by
      refine (hΦ.norm.mul_const (max M0 0)).mono'
        (hΦ.aestronglyMeasurable.mul ((hcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_eq_abs (g (t - y))]
      exact mul_le_mul_of_nonneg_left ((hM0 (t - y)).trans (le_max_left _ _)) (norm_nonneg _))
    (hΦ.aestronglyMeasurable.mul ((hdg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
    (Eventually.of_forall fun y s _ => by
      rw [norm_mul, Real.norm_eq_abs (deriv g (s - y))]
      exact mul_le_mul_of_nonneg_left ((hM1 (s - y)).trans (le_max_left _ _)) (norm_nonneg _))
    (hΦ.norm.mul_const _)
    (Eventually.of_forall fun y s _ => by
      have h1 : HasDerivAt (fun z => g (z - y)) (deriv g (s - y)) s := by
        simpa [Function.comp_def] using (hg (s - y)).hasDerivAt.comp s ((hasDerivAt_id s).sub_const y)
      exact h1.const_mul (Φ y))
  exact h.2

private lemma conv_contDiff_and_iteratedDeriv {Φ : ℝ → ℝ} (hΦ : Integrable Φ) :
    ∀ (n : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g →
      (∀ k : ℕ, ∃ M : ℝ, ∀ x, |iteratedDeriv k g x| ≤ M) →
      ContDiff ℝ n (conv Φ g) ∧ iteratedDeriv n (conv Φ g) = conv Φ (iteratedDeriv n g) := by
  intro n
  induction n with
  | zero =>
    intro g hg hbd
    refine ⟨contDiff_zero.mpr (conv_continuous hΦ hg.continuous (by simpa using hbd 0)), ?_⟩
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro g hg hbd
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hdg_cd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
    have hdg_bd : ∀ k : ℕ, ∃ M : ℝ, ∀ x, |iteratedDeriv k (deriv g) x| ≤ M := by
      intro k
      obtain ⟨M, hM⟩ := hbd (k + 1)
      refine ⟨M, fun x => ?_⟩
      simpa [iteratedDeriv_succ'] using hM x
    have hderiv_eq : ∀ t, HasDerivAt (conv Φ g) (conv Φ (deriv g) t) t :=
      conv_hasDerivAt hΦ hdiff hdg_cd.continuous (by simpa using hbd 0)
        (by simpa [iteratedDeriv_one] using hbd 1)
    have hconv_diff : Differentiable ℝ (conv Φ g) := fun t => (hderiv_eq t).differentiableAt
    have hconv_deriv : deriv (conv Φ g) = conv Φ (deriv g) := funext fun t => (hderiv_eq t).deriv
    obtain ⟨hcd, hid⟩ := ih (deriv g) hdg_cd hdg_bd
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hconv_diff, ?_, ?_⟩
      · intro h; simp at h
      · rw [hconv_deriv]; exact hcd
    · rw [iteratedDeriv_succ', hconv_deriv, hid]
      congr 1; exact (iteratedDeriv_succ' (n := n) (f := g)).symm

private lemma compact_contDiff_bounded_derivs {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    {R0 : ℝ} (_hR0 : 0 ≤ R0) (hsupp : ∀ t, R0 < |t| → p t = 0) :
    ∀ k : ℕ, ∃ M : ℝ, ∀ x, |iteratedDeriv k p x| ≤ M := by
  intro k
  have hc : Continuous (iteratedDeriv k p) := (contDiff_infty.mp hp k).continuous_iteratedDeriv' k
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R0) R0) hc.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases hx : |x| ≤ R0
  · exact (hM x (abs_le.mp hx)).trans (le_max_left _ _)
  · have hlt : R0 < |x| := lt_of_not_ge hx
    have hev : p =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      have hopen : IsOpen {t : ℝ | R0 < |t|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hlt] with t ht
      exact hsupp t ht
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, abs_zero]
    exact le_max_right _ _

private lemma smoothTransition_deriv_bound (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ x : ℝ, |iteratedDeriv k Real.smoothTransition x| ≤ S := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [iteratedDeriv_zero, abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ k =>
    have hc : Continuous (iteratedDeriv (k + 1) Real.smoothTransition) :=
      (contDiff_infty.mp (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))) (k + 1)).continuous_iteratedDeriv' (k + 1)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hc.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases h0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h0] with t ht
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_const_zero, abs_zero]
      exact le_max_right _ _
    · by_cases h1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds h1] with t ht
          exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
        rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_succ',
            show deriv (fun _ : ℝ => (1 : ℝ)) = (0 : ℝ → ℝ) from funext fun _ => deriv_const _ _,
            iteratedDeriv_const_zero, abs_zero]
        exact le_max_right _ _
      · exact (hM x ⟨le_of_not_gt h0, le_of_not_gt h1⟩).trans (le_max_left _ _)

private lemma iteratedDeriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (c d : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      iteratedDeriv k (fun s => g (c * s + d)) t = c ^ k * iteratedDeriv k g (c * t + d) := by
  intro k
  induction k generalizing g with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hderiv : deriv (fun s => g (c * s + d)) = fun s => c * deriv g (c * s + d) := by
      funext s
      have h1 : HasDerivAt (fun z => c * z + d) c s := by
        simpa using ((hasDerivAt_id s).const_mul c).add_const d
      simpa [Function.comp_def, mul_comm] using ((hdiff (c * s + d)).hasDerivAt.comp s h1).deriv
    rw [iteratedDeriv_succ', hderiv,
        iteratedDeriv_const_mul_field c (fun s => deriv g (c * s + d)),
        ih ((contDiff_infty_iff_deriv.mp hg).2) t, ← mul_assoc, ← pow_succ', iteratedDeriv_succ']

private noncomputable def cutoff (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((b - t) / (b - a)) * Real.smoothTransition ((b + t) / (b - a))

private lemma cutoff_props {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (cutoff a b) ∧
    (∀ t, 0 ≤ cutoff a b t ∧ cutoff a b t ≤ 1) ∧
    (∀ t, |t| ≤ a → cutoff a b t = 1) ∧
    (∀ t, b ≤ |t| → cutoff a b t = 0) ∧
    (∀ (k : ℕ) (S : ℝ), (∀ x, |iteratedDeriv k Real.smoothTransition x| ≤ S) →
      ∀ t, |iteratedDeriv k (cutoff a b) t| ≤ S * (b - a)⁻¹ ^ k) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun t =>
      Real.smoothTransition ((b - t) / (b - a)) * Real.smoothTransition ((b + t) / (b - a)))
    exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_const.sub contDiff_id).div_const (b - a))).mul
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
        ((contDiff_const.add contDiff_id).div_const (b - a)))
  · intro t
    dsimp [cutoff]
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · intro t ht
    obtain ⟨h1, h2⟩ := abs_le.mp ht
    dsimp [cutoff]
    rw [Real.smoothTransition.one_of_one_le (x := (b - t) / (b - a)) ((one_le_div hba).mpr (by linarith)),
        Real.smoothTransition.one_of_one_le (x := (b + t) / (b - a)) ((one_le_div hba).mpr (by linarith)),
        mul_one]
  · intro t ht
    dsimp [cutoff]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := (b - t) / (b - a))
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le),
          zero_mul]
    · rw [abs_of_nonpos h] at ht
      rw [Real.smoothTransition.zero_of_nonpos (x := (b + t) / (b - a))
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le),
          mul_zero]
  · intro k S hS t
    by_cases ht : -a < t
    · have hev : cutoff a b =ᶠ[𝓝 t]
          fun s => Real.smoothTransition ((-(b - a)⁻¹) * s + b / (b - a)) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        dsimp [cutoff]
        rw [Real.smoothTransition.one_of_one_le (x := (b + s) / (b - a))
              ((one_le_div hba).mpr (by linarith [mem_Ioi.mp hs])),
            mul_one]
        congr 1; field_simp [hba.ne']; ring
      rw [hev.iteratedDeriv_eq k,
          iteratedDeriv_comp_affine Real.smoothTransition.contDiff (-(b - a)⁻¹) (b / (b - a)) k t,
          abs_mul, abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hba), mul_comm]
      exact mul_le_mul_of_nonneg_right (hS _) (by positivity)
    · have ht' : t < a := by linarith
      have hev : cutoff a b =ᶠ[𝓝 t]
          fun s => Real.smoothTransition ((b - a)⁻¹ * s + b / (b - a)) := by
        filter_upwards [isOpen_Iio.mem_nhds ht'] with s hs
        dsimp [cutoff]
        rw [Real.smoothTransition.one_of_one_le (x := (b - s) / (b - a))
              ((one_le_div hba).mpr (by linarith [mem_Iio.mp hs])),
            one_mul]
        congr 1; field_simp [hba.ne']; ring
      rw [hev.iteratedDeriv_eq k,
          iteratedDeriv_comp_affine Real.smoothTransition.contDiff (b - a)⁻¹ (b / (b - a)) k t,
          abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hba), mul_comm]
      exact mul_le_mul_of_nonneg_right (hS _) (by positivity)

private lemma conv_phiKernel_eq (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {N Rj : ℝ} (hN : 0 < N) (_hRj : 0 ≤ Rj)
    {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_supp : ∀ t, Rj < |t| → p t = 0)
    (hp_bd : ∀ t, |p t| ≤ 1) (t : ℝ) :
    conv (phiKernel K N) p t =
      (1 / N) * ∫ l in Icc N (2 * N), ∫ x in Icc (-Rj) Rj, l * K (l * (x - t)) * p x := by
  dsimp [conv, phiKernel]
  have h1 : (∫ y, (1 / N) * (∫ l in Icc N (2 * N), l * K (l * (-y))) * p (t - y)) =
      (1 / N) * ∫ y, ∫ l in Icc N (2 * N), l * K (l * (-y)) * p (t - y) := by
    rw [← integral_const_mul]
    congr 1; funext y
    rw [mul_assoc, ← integral_mul_const]
  rw [h1]
  congr 1
  have hprod_int : Integrable (Function.uncurry fun y l : ℝ => l * K (l * (-y)) * p (t - y))
      (volume.prod (volume.restrict (Icc N (2 * N)))) := by
    refine ⟨?_, ?_⟩
    · have hm : Measurable (fun q : ℝ × ℝ => q.2 * K (q.2 * (-q.1)) * p (t - q.1)) := by
        exact ((measurable_snd.mul (km.comp (measurable_snd.mul measurable_fst.neg))).mul
          (hp_cont.measurable.comp (measurable_const.sub measurable_fst)))
      exact hm.aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      have hle : (∫⁻ q, ENNReal.ofReal ‖Function.uncurry (fun y l => l * K (l * (-y)) * p (t - y)) q‖
          ∂(volume.prod (volume.restrict (Icc N (2 * N))))) ≤ ENNReal.ofReal N := by
        rw [lintegral_prod_symm _ (by
          have hm : Measurable (fun q : ℝ × ℝ =>
              ENNReal.ofReal ‖q.2 * K (q.2 * (-q.1)) * p (t - q.1)‖) := by
            exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
              ((measurable_snd.mul (km.comp (measurable_snd.mul measurable_fst.neg))).mul
                (hp_cont.measurable.comp (measurable_const.sub measurable_fst))))
          exact hm.aemeasurable)]
        calc _ ≤ ∫⁻ _l in Icc N (2 * N), (1 : ℝ≥0∞) := by
              apply setLIntegral_mono' measurableSet_Icc
              intro l hl
              have hl_pos : 0 < l := by linarith [hl.1]
              calc ∫⁻ y, ENNReal.ofReal ‖l * K (l * (-y)) * p (t - y)‖
                  ≤ ∫⁻ y, ENNReal.ofReal (l * K (l * (-y))) := by
                    apply lintegral_mono; intro y
                    apply ENNReal.ofReal_le_ofReal
                    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hl_pos (kp _))]
                    exact mul_le_of_le_one_right (mul_pos hl_pos (kp _)).le (hp_bd _)
                _ = 1 := by
                    simp_rw [ENNReal.ofReal_mul hl_pos.le]
                    rw [lintegral_const_mul _ (by fun_prop)]
                    let e := MeasurableEquiv.mulLeft₀ (-l) (neg_ne_zero.mpr hl_pos.ne')
                    have heq : (fun y => ENNReal.ofReal (K (l * (-y)))) =
                        fun y => ENNReal.ofReal (K (e y)) := by
                      funext y; dsimp [e]; congr 2; ring
                    have hmap : Measure.map e volume = ENNReal.ofReal |(-l)⁻¹| • volume :=
                      Real.map_volume_mul_left (neg_ne_zero.mpr hl_pos.ne')
                    rw [heq, ← lintegral_map_equiv (fun u => ENNReal.ofReal (K u)) e,
                        hmap, lintegral_smul_measure,
                        smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal ki
                          (Eventually.of_forall fun _ => (kp _).le),
                        k1, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hl_pos.le,
                        abs_inv, abs_neg, abs_of_pos hl_pos, mul_inv_cancel₀ hl_pos.ne',
                        ENNReal.ofReal_one]
          _ = ENNReal.ofReal N := by
              rw [setLIntegral_const, one_mul, Real.volume_Icc]
              congr 1; ring
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  rw [integral_integral_swap hprod_int]
  apply setIntegral_congr_fun measurableSet_Icc
  intro l _
  dsimp only
  have hsub : (∫ y, l * K (l * (-y)) * p (t - y)) = ∫ x, l * K (l * (x - t)) * p x := by
    have := integral_sub_left_eq_self (fun y => l * K (l * (-y)) * p (t - y)) volume t
    rw [← this]
    congr 1; funext x
    have h1 : -(t - x) = x - t := by ring
    have h2 : t - (t - x) = x := by ring
    rw [h1, h2]
  rw [hsub]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hlt : Rj < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  rw [hp_supp x hlt, mul_zero]

private lemma setLIntegral_kernel_le_one (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {l : ℝ} (hl_pos : 0 < l) (S : Set ℝ) (t : ℝ) :
    (∫⁻ x in S, ENNReal.ofReal (l * K (l * (x - t)))) ≤ 1 := by
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (l * K (l * (x - t))) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ y, ENNReal.ofReal (l * K (l * y)) := by
        simpa [sub_eq_add_neg] using
          lintegral_add_right_eq_self (fun y => ENNReal.ofReal (l * K (l * y))) (-t)
    _ = 1 := by
        simp_rw [ENNReal.ofReal_mul hl_pos.le]
        rw [lintegral_const_mul _ (by fun_prop)]
        let e := MeasurableEquiv.mulLeft₀ l hl_pos.ne'
        have hmap : Measure.map e volume = ENNReal.ofReal |l⁻¹| • volume :=
          Real.map_volume_mul_left hl_pos.ne'
        rw [show (fun y => ENNReal.ofReal (K (l * y))) =
            fun y => ENNReal.ofReal (K (e y)) from rfl,
            ← lintegral_map_equiv (fun u => ENNReal.ofReal (K u)) e,
            hmap, lintegral_smul_measure, smul_eq_mul,
            ← ofReal_integral_eq_lintegral_ofReal ki (Eventually.of_forall fun _ => (kp _).le),
            k1, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul hl_pos.le,
            abs_of_pos (inv_pos.mpr hl_pos), mul_inv_cancel₀ hl_pos.ne', ENNReal.ofReal_one]

private lemma lintegral_inner_strip_le (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) {N : ℝ} (hN_pos : 0 < N) (I_Rj : Set ℝ) (ft : ℝ)
    (t : ℝ) :
    (∫⁻ l in Icc N (2 * N), ∫⁻ x in I_Rj,
      ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |ft|))) ≤ ENNReal.ofReal |ft| := by
  have hinner (l : ℝ) (hl : l ∈ Icc N (2 * N)) :
      (∫⁻ x in I_Rj, ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |ft|))) ≤
      ENNReal.ofReal (1 / N) * ENNReal.ofReal |ft| := by
    have hl_pos : 0 < l := by linarith [hl.1]
    have hfactor : ∀ x, ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |ft|)) =
        ENNReal.ofReal (1 / N) * (ENNReal.ofReal (l * K (l * (x - t))) * ENNReal.ofReal |ft|) := fun x => by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg hl_pos.le (kp _).le)]
    simp_rw [hfactor]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
    apply mul_le_mul_of_nonneg_left _ zero_le
    calc (∫⁻ x in I_Rj, ENNReal.ofReal (l * K (l * (x - t)))) * ENNReal.ofReal |ft|
        ≤ 1 * ENNReal.ofReal |ft| :=
          mul_le_mul_of_nonneg_right (setLIntegral_kernel_le_one K km kp ki k1 hl_pos I_Rj t) zero_le
      _ = ENNReal.ofReal |ft| := one_mul _
  calc _ ≤ ∫⁻ _l in Icc N (2 * N), ENNReal.ofReal (1 / N) * ENNReal.ofReal |ft| :=
        setLIntegral_mono' measurableSet_Icc hinner
    _ = ENNReal.ofReal |ft| := by
        rw [setLIntegral_const, Real.volume_Icc, mul_right_comm,
            ← ENNReal.ofReal_mul (by positivity),
            show 1 / N * (2 * N - N) = 1 by field_simp [hN_pos.ne']; ring,
            ENNReal.ofReal_one, one_mul]

private lemma q_test_bound (K : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1)
    (S : ℕ → ℝ) (hS_nn : ∀ k, 0 ≤ S k)
    (hS_bd : ∀ k x, |iteratedDeriv k Real.smoothTransition x| ≤ S k)
    {MK N0 R : ℝ} (hMK_ge1 : 1 ≤ MK) (hR : 1 ≤ R)
    (j : ℕ) (p : ℝ → ℝ)
    (hMK_tail : ∀ L : ℝ, MK ≤ L → ∫ v in {y : ℝ | L ≤ |y|}, K v ≤
      1 / (100 * (1 + ∑ k ∈ Finset.range 7, ((6 : ℕ).choose k : ℝ) * S k * (2 : ℝ) ^ k)))
    (hN0_ge_MK : MK / (1 / (100 * (1 + ∑ k ∈ Finset.range 7, ((6 : ℕ).choose k : ℝ) * S k * (2 : ℝ) ^ k))) ≤ N0)
    (hN0_pos : 0 < N0)
    (hp_cd : ContDiff ℝ ∞ p)
    (hp_supp : ∀ t, R * (2 - 1 / (2 : ℝ) ^ j) < |t| → p t = 0)
    (hp_deriv : ∀ n ≤ 6, ∀ t, |iteratedDeriv n p t| * (1 * R / (2 : ℝ) ^ j) ^ n ≤ 1) :
    let N : ℝ := N0 * (2 : ℝ) ^ j
    let Rj : ℝ := R * (2 - 1 / (2 : ℝ) ^ j)
    let Δ : ℝ := R / (2 : ℝ) ^ (j + 1)
    let η := cutoff (Rj + Δ / 4) (Rj + 3 * Δ / 4)
    let q : ℝ → ℝ := fun t => 16 * (η t * (p t - conv (phiKernel K N) p t))
    ContDiff ℝ ∞ q ∧
    (∀ t, R * (2 - 1 / (2 : ℝ) ^ (j + 1)) < |t| → q t = 0) ∧
    (∀ n ≤ 6, ∀ t, |iteratedDeriv n q t| * (1 * R / (2 : ℝ) ^ (j + 1)) ^ n ≤ 1) := by
  intro N Rj Δ η q
  let S_star : ℝ := ∑ k ∈ Finset.range 7, ((6 : ℕ).choose k : ℝ) * S k * (2 : ℝ) ^ k
  have hS_star_nn : 0 ≤ S_star :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS_nn k)) (by positivity)
  let ε : ℝ := 1 / (100 * (1 + S_star))
  have hε_pos : 0 < ε := by positivity
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hRj_ge_R : R ≤ Rj := by
    dsimp [Rj]
    have : 1 / (2 : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ hpow_ge1 (by positivity)
    nlinarith
  let a : ℝ := Rj + Δ / 4
  let b : ℝ := Rj + 3 * Δ / 4
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt_Rj1 : b < R * (2 - 1 / (2 : ℝ) ^ (j + 1)) := by
    dsimp [b, Rj, Δ]
    rw [pow_succ]
    have : (0 : ℝ) < R / (2 : ℝ) ^ j := by positivity
    have heq : R * (2 - 1 / ((2 : ℝ) ^ j * 2)) -
        (R * (2 - 1 / (2 : ℝ) ^ j) + 3 * (R / ((2 : ℝ) ^ j * 2)) / 4) =
        (1 / 8) * (R / (2 : ℝ) ^ j) := by ring
    linarith
  have hba_eq : b - a = R / (2 : ℝ) ^ (j + 2) := by
    dsimp [a, b, Δ]
    rw [pow_succ (2 : ℝ) (j + 1)]
    ring
  let Φ := phiKernel K N
  have hΦ_nn : ∀ y, 0 ≤ Φ y := phiKernel_nonneg K kp hN_pos
  have ⟨hΦ_int, hΦ_mass⟩ := phiKernel_integrable_and_integral K km kp ki k1 hN_pos
  obtain ⟨hη_cd, hη_rng, _, hη_zero, hη_deriv⟩ := cutoff_props ha_pos hab
  let w : ℝ → ℝ := fun t => p t - conv Φ p t
  have hp_bd_all := compact_contDiff_bounded_derivs hp_cd (by linarith) hp_supp
  have hconv_all := conv_contDiff_and_iteratedDeriv hΦ_int
  have hconv_cd : ContDiff ℝ ∞ (conv Φ p) := contDiff_infty.mpr fun n => (hconv_all n p hp_cd hp_bd_all).1
  have hconv_id : ∀ n : ℕ, iteratedDeriv n (conv Φ p) = conv Φ (iteratedDeriv n p) :=
    fun n => (hconv_all n p hp_cd hp_bd_all).2
  have hw_cd : ContDiff ℝ ∞ w := hp_cd.sub hconv_cd
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.mul (hη_cd.mul hw_cd)
  let Lj : ℝ := 1 * R / (2 : ℝ) ^ j
  let Lj1 : ℝ := 1 * R / (2 : ℝ) ^ (j + 1)
  have hLj_pos : 0 < Lj := by dsimp [Lj]; positivity
  have hLj1_pos : 0 < Lj1 := by dsimp [Lj1]; positivity
  have hLj_eq : Lj = 2 * Lj1 := by
    dsimp [Lj, Lj1]; rw [pow_succ]; ring
  have hw_id (n : ℕ) (t : ℝ) :
      iteratedDeriv n w t = iteratedDeriv n p t - conv Φ (iteratedDeriv n p) t := by
    have hw_eq : w = p - conv Φ p := rfl
    rw [hw_eq, iteratedDeriv_sub ((contDiff_infty.mp hp_cd n).contDiffAt)
          ((contDiff_infty.mp hconv_cd n).contDiffAt),
        hconv_id n]
  have hw_bd_top (t : ℝ) : |iteratedDeriv 6 w t| * Lj1 ^ 6 ≤ 2 / (2 : ℝ) ^ 6 := by
    rw [hw_id 6 t]
    have hp6' : ∀ s, |iteratedDeriv 6 p s| * Lj ^ 6 ≤ 1 := fun s => hp_deriv 6 le_rfl s
    have hconv6 : |conv Φ (iteratedDeriv 6 p) t| * Lj ^ 6 ≤ 1 := by
      dsimp [conv]
      have hle : |∫ y, Φ y * iteratedDeriv 6 p (t - y)| ≤ ∫ y, Φ y * (1 / Lj ^ 6) := by
        refine abs_integral_le_integral_abs.trans ?_
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (hΦ_int.mul_const _)
        filter_upwards with y
        rw [abs_mul, abs_of_nonneg (hΦ_nn y)]
        apply mul_le_mul_of_nonneg_left _ (hΦ_nn y)
        rw [le_div_iff₀ (pow_pos hLj_pos 6)]
        exact hp6' (t - y)
      rw [integral_mul_const, hΦ_mass, one_mul] at hle
      exact (le_div_iff₀ (pow_pos hLj_pos 6)).mp hle
    have htri : |iteratedDeriv 6 p t - conv Φ (iteratedDeriv 6 p) t| * Lj ^ 6 ≤ 2 := by
      calc |iteratedDeriv 6 p t - conv Φ (iteratedDeriv 6 p) t| * Lj ^ 6
          ≤ (|iteratedDeriv 6 p t| + |conv Φ (iteratedDeriv 6 p) t|) * Lj ^ 6 :=
            mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ = |iteratedDeriv 6 p t| * Lj ^ 6 + |conv Φ (iteratedDeriv 6 p) t| * Lj ^ 6 := by ring
        _ ≤ 1 + 1 := add_le_add (hp6' t) hconv6
        _ = 2 := by norm_num
    have hpow : Lj ^ 6 = (2 : ℝ) ^ 6 * Lj1 ^ 6 := by rw [hLj_eq, mul_pow]
    rw [hpow] at htri
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hw_bd_lt {n : ℕ} (hn : n < 6) (t : ℝ) : |iteratedDeriv n w t| * Lj1 ^ n ≤ 3 * ε := by
    rw [hw_id n t]
    have hpn : ∀ s, |iteratedDeriv n p s| ≤ 1 / Lj ^ n := fun s => by
      rw [le_div_iff₀ (pow_pos hLj_pos n)]
      exact hp_deriv n (le_of_lt hn) s
    have hpn1 : ∀ s, |iteratedDeriv (n + 1) p s| ≤ 1 / Lj ^ (n + 1) := fun s => by
      rw [le_div_iff₀ (pow_pos hLj_pos (n + 1))]
      exact hp_deriv (n + 1) (Nat.succ_le_of_lt hn) s
    have hdiff_lip (y : ℝ) : |iteratedDeriv n p t - iteratedDeriv n p (t - y)| ≤
        |y| / Lj ^ (n + 1) := by
      have hd : ∀ s ∈ (univ : Set ℝ),
          ‖deriv (iteratedDeriv n p) s‖ ≤ 1 / Lj ^ (n + 1) := fun s _ => by
        rw [← iteratedDeriv_succ, Real.norm_eq_abs]
        exact hpn1 s
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ => ((contDiff_infty.mp hp_cd (n + 1)).differentiable_iteratedDeriv' n).differentiableAt)
        hd convex_univ (mem_univ (t - y)) (mem_univ t)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel] at hmv
      calc |iteratedDeriv n p t - iteratedDeriv n p (t - y)|
          = |iteratedDeriv n p (t - y) - iteratedDeriv n p t| := abs_sub_comm _ _
        _ ≤ (1 / Lj ^ (n + 1)) * |t - y - t| := by simpa [abs_sub_comm] using hmv
        _ = |y| / Lj ^ (n + 1) := by rw [sub_sub_cancel_left, abs_neg]; ring
    have hdiff_bd (y : ℝ) : |iteratedDeriv n p t - iteratedDeriv n p (t - y)| ≤ 2 / Lj ^ n := by
      calc |iteratedDeriv n p t - iteratedDeriv n p (t - y)|
          ≤ |iteratedDeriv n p t| + |iteratedDeriv n p (t - y)| := abs_sub _ _
        _ ≤ 1 / Lj ^ n + 1 / Lj ^ n := add_le_add (hpn t) (hpn (t - y))
        _ = 2 / Lj ^ n := by ring
    let δ : ℝ := ε * Lj
    have hδ_pos : 0 < δ := mul_pos hε_pos hLj_pos
    have htail_Φ : ∫ y in {y : ℝ | δ ≤ |y|}, Φ y ≤ ε := by
      have h1 := phiKernel_tail K km kp ki k1 hN_pos hδ_pos.le
      have hMK_le : MK ≤ N * δ := by
        dsimp [δ, N, Lj]
        have heq : N0 * (2 : ℝ) ^ j * (ε * (1 * R / (2 : ℝ) ^ j)) = N0 * ε * R := by
          field_simp [hpow_pos.ne']
        rw [heq]
        have hN0ε : MK ≤ N0 * ε := (div_le_iff₀ hε_pos).mp hN0_ge_MK
        nlinarith [hMK_ge1]
      exact h1.trans (hMK_tail (N * δ) hMK_le)
    have hrepr : iteratedDeriv n p t - conv Φ (iteratedDeriv n p) t =
        ∫ y, Φ y * (iteratedDeriv n p t - iteratedDeriv n p (t - y)) := by
      dsimp [conv]
      have h1 : iteratedDeriv n p t = ∫ y, Φ y * iteratedDeriv n p t := by
        rw [integral_mul_const, hΦ_mass, one_mul]
      have hi1 : Integrable (fun y => Φ y * iteratedDeriv n p t) := hΦ_int.mul_const _
      have hi2 : Integrable (fun y => Φ y * iteratedDeriv n p (t - y)) := by
        refine (hΦ_int.mul_const (1 / Lj ^ n)).mono'
          (hΦ_int.aestronglyMeasurable.mul
            ((((contDiff_infty.mp hp_cd n).continuous_iteratedDeriv' n).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable))
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nn y)]
        exact mul_le_mul_of_nonneg_left (hpn (t - y)) (hΦ_nn y)
      conv_lhs => rw [h1]
      rw [← integral_sub hi1 hi2]
      congr 1; funext y; ring
    have hS : MeasurableSet {y : ℝ | δ ≤ |y|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hmaj_int : Integrable (fun y =>
        ({y : ℝ | δ ≤ |y|}).indicator (fun y => Φ y * (2 / Lj ^ n)) y +
        ({y : ℝ | δ ≤ |y|}ᶜ).indicator (fun y => Φ y * (δ / Lj ^ (n + 1))) y) :=
      ((hΦ_int.mul_const _).indicator hS).add ((hΦ_int.mul_const _).indicator hS.compl)
    have habs_le : |iteratedDeriv n p t - conv Φ (iteratedDeriv n p) t| ≤
        (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y) + δ / Lj ^ (n + 1) := by
      rw [hrepr]
      calc |∫ y, Φ y * (iteratedDeriv n p t - iteratedDeriv n p (t - y))|
          ≤ ∫ y, |Φ y * (iteratedDeriv n p t - iteratedDeriv n p (t - y))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y, (({y : ℝ | δ ≤ |y|}).indicator (fun y => Φ y * (2 / Lj ^ n)) y +
              ({y : ℝ | δ ≤ |y|}ᶜ).indicator (fun y => Φ y * (δ / Lj ^ (n + 1))) y) := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hmaj_int
            filter_upwards with y
            rw [abs_mul, abs_of_nonneg (hΦ_nn y)]
            by_cases hy : y ∈ {y : ℝ | δ ≤ |y|}
            · rw [indicator_of_mem hy, indicator_of_notMem (by simp [hy]), add_zero]
              exact mul_le_mul_of_nonneg_left (hdiff_bd y) (hΦ_nn y)
            · have hlt : |y| < δ := lt_of_not_ge hy
              rw [indicator_of_notMem hy, indicator_of_mem (by simp [hy]), zero_add]
              apply mul_le_mul_of_nonneg_left _ (hΦ_nn y)
              exact (hdiff_lip y).trans (div_le_div_of_nonneg_right hlt.le (by positivity))
        _ = (∫ y in {y : ℝ | δ ≤ |y|}, Φ y * (2 / Lj ^ n)) +
            (∫ y in {y : ℝ | δ ≤ |y|}ᶜ, Φ y * (δ / Lj ^ (n + 1))) := by
            rw [integral_add ((hΦ_int.mul_const _).indicator hS)
                  ((hΦ_int.mul_const _).indicator hS.compl),
                integral_indicator hS, integral_indicator hS.compl]
        _ ≤ (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y) + δ / Lj ^ (n + 1) := by
            rw [integral_mul_const, integral_mul_const, mul_comm (∫ y in _, Φ y)]
            apply add_le_add le_rfl
            have hle1 : (∫ y in {y : ℝ | δ ≤ |y|}ᶜ, Φ y) ≤ 1 := by
              rw [← hΦ_mass]
              exact setIntegral_le_integral hΦ_int (Eventually.of_forall hΦ_nn)
            calc (∫ y in {y : ℝ | δ ≤ |y|}ᶜ, Φ y) * (δ / Lj ^ (n + 1))
                ≤ 1 * (δ / Lj ^ (n + 1)) :=
                  mul_le_mul_of_nonneg_right hle1 (by positivity)
              _ = δ / Lj ^ (n + 1) := one_mul _
    have hbound_Lj : |iteratedDeriv n p t - conv Φ (iteratedDeriv n p) t| * Lj ^ n ≤ 3 * ε := by
      have h1 : (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y) + δ / Lj ^ (n + 1) ≤
          3 * ε / Lj ^ n := by
        have hδeq : δ / Lj ^ (n + 1) = ε / Lj ^ n := by
          dsimp [δ]; rw [pow_succ]; field_simp [hLj_pos.ne']
        rw [hδeq]
        have h2 : (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y) ≤ 2 * ε / Lj ^ n := by
          calc (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y)
              ≤ (2 / Lj ^ n) * ε := mul_le_mul_of_nonneg_left htail_Φ (by positivity)
            _ = 2 * ε / Lj ^ n := by ring
        calc (2 / Lj ^ n) * (∫ y in {y : ℝ | δ ≤ |y|}, Φ y) + ε / Lj ^ n
            ≤ 2 * ε / Lj ^ n + ε / Lj ^ n := add_le_add h2 le_rfl
          _ = 3 * ε / Lj ^ n := by ring
      exact (le_div_iff₀ (pow_pos hLj_pos n)).mp (habs_le.trans h1)
    have hLj1_le : Lj1 ^ n ≤ Lj ^ n :=
      pow_le_pow_left₀ hLj1_pos.le (by linarith) n
    exact (mul_le_mul_of_nonneg_left hLj1_le (abs_nonneg _)).trans hbound_Lj
  have hεS : 3 * ε * S_star ≤ 3 / 100 := by
    have h1 : S_star / (1 + S_star) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have heq : 3 * ε * S_star = (3 / 100) * (S_star / (1 + S_star)) := by
      dsimp [ε]
      have hne : (1 + S_star : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    rw [heq]; linarith
  refine ⟨hq_cd, ?_, ?_⟩
  · intro t ht
    have hη_z : η t = 0 := hη_zero t (le_of_lt (hb_lt_Rj1.trans ht))
    dsimp [q]
    rw [hη_z, zero_mul, mul_zero]
  · intro n hn t
    dsimp [q]
    rw [iteratedDeriv_const_mul_field (16 : ℝ) (fun t => η t * w t),
        iteratedDeriv_fun_mul ((contDiff_infty.mp hη_cd n).contDiffAt)
          ((contDiff_infty.mp hw_cd n).contDiffAt),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hη_scaled (k : ℕ) : |iteratedDeriv k η t| * Lj1 ^ k ≤ S k * (2 : ℝ) ^ k := by
      have h1 := hη_deriv k (S k) (hS_bd k) t
      have hinv : (b - a)⁻¹ * Lj1 = 2 := by
        rw [hba_eq]; dsimp [Lj1]; rw [pow_succ (2 : ℝ) (j + 1)]
        field_simp [hR_pos.ne', hpow_pos.ne']
      calc |iteratedDeriv k η t| * Lj1 ^ k
          ≤ (S k * (b - a)⁻¹ ^ k) * Lj1 ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = S k * ((b - a)⁻¹ * Lj1) ^ k := by rw [mul_assoc, ← mul_pow]
        _ = S k * (2 : ℝ) ^ k := by rw [hinv]
    have hsum_le : |∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k η t * iteratedDeriv (n - k) w t| * Lj1 ^ n ≤
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (|iteratedDeriv k η t| * Lj1 ^ k) *
            (|iteratedDeriv (n - k) w t| * Lj1 ^ (n - k)) := by
      calc _ ≤ (∑ k ∈ Finset.range (n + 1),
            |(n.choose k : ℝ) * iteratedDeriv k η t * iteratedDeriv (n - k) w t|) * Lj1 ^ n :=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ∑ k ∈ Finset.range (n + 1),
            |(n.choose k : ℝ) * iteratedDeriv k η t * iteratedDeriv (n - k) w t| * Lj1 ^ n :=
            Finset.sum_mul _ _ _
        _ = ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (|iteratedDeriv k η t| * Lj1 ^ k) *
              (|iteratedDeriv (n - k) w t| * Lj1 ^ (n - k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hpow : Lj1 ^ n = Lj1 ^ k * Lj1 ^ (n - k) := by
              rw [← pow_add, Nat.add_sub_of_le hk_le]
            rw [hpow]; ring
    have hchoose_le (k : ℕ) : (n.choose k : ℝ) ≤ ((6 : ℕ).choose k : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose k hn)
    have hmain : ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (|iteratedDeriv k η t| * Lj1 ^ k) *
            (|iteratedDeriv (n - k) w t| * Lj1 ^ (n - k)) ≤ 1 / 16 := by
      by_cases hn6 : n = 6
      · subst hn6
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, Nat.sub_zero]
        have h0 : |iteratedDeriv 0 η t| * (|iteratedDeriv 6 w t| * Lj1 ^ 6) ≤ 2 / (2 : ℝ) ^ 6 := by
          rw [iteratedDeriv_zero, abs_of_nonneg (hη_rng t).1]
          calc η t * (|iteratedDeriv 6 w t| * Lj1 ^ 6)
              ≤ 1 * (|iteratedDeriv 6 w t| * Lj1 ^ 6) :=
                mul_le_mul_of_nonneg_right (hη_rng t).2 (by positivity)
            _ = |iteratedDeriv 6 w t| * Lj1 ^ 6 := one_mul _
            _ ≤ 2 / (2 : ℝ) ^ 6 := hw_bd_top t
        have hrest : ∑ k ∈ Finset.range 6,
            ((6 : ℕ).choose (k + 1) : ℝ) * (|iteratedDeriv (k + 1) η t| * Lj1 ^ (k + 1)) *
              (|iteratedDeriv (6 - (k + 1)) w t| * Lj1 ^ (6 - (k + 1))) ≤ 3 * ε * S_star := by
          calc _ ≤ ∑ k ∈ Finset.range 6,
                ((6 : ℕ).choose (k + 1) : ℝ) * (S (k + 1) * (2 : ℝ) ^ (k + 1)) * (3 * ε) := by
                apply Finset.sum_le_sum
                intro k _
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left (hη_scaled (k + 1)) (Nat.cast_nonneg _)
                · exact hw_bd_lt (by omega) t
                · positivity
                · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hS_nn (k + 1)) (by positivity))
            _ = (∑ k ∈ Finset.range 6,
                ((6 : ℕ).choose (k + 1) : ℝ) * S (k + 1) * (2 : ℝ) ^ (k + 1)) * (3 * ε) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl; intro k _; ring
            _ ≤ S_star * (3 * ε) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                dsimp [S_star]
                conv_rhs => rw [Finset.sum_range_succ']
                have h0nn : 0 ≤ ((6 : ℕ).choose 0 : ℝ) * S 0 * (2 : ℝ) ^ 0 :=
                  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS_nn 0)) (by positivity)
                linarith
            _ = 3 * ε * S_star := by ring
        linarith [show (2 : ℝ) / (2 : ℝ) ^ 6 = 1 / 32 by norm_num]
      · have hn_lt : n < 6 := lt_of_le_of_ne hn hn6
        calc _ ≤ ∑ k ∈ Finset.range (n + 1),
              ((6 : ℕ).choose k : ℝ) * (S k * (2 : ℝ) ^ k) * (3 * ε) := by
              apply Finset.sum_le_sum
              intro k hk
              have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              apply mul_le_mul
              · exact mul_le_mul (hchoose_le k) (hη_scaled k) (by positivity) (Nat.cast_nonneg _)
              · exact hw_bd_lt (by omega) t
              · positivity
              · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hS_nn k) (by positivity))
          _ = (∑ k ∈ Finset.range (n + 1), ((6 : ℕ).choose k : ℝ) * S k * (2 : ℝ) ^ k) * (3 * ε) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
          _ ≤ S_star * (3 * ε) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega))
                (fun k _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS_nn k)) (by positivity))
          _ = 3 * ε * S_star := by ring
          _ ≤ 1 / 16 := by linarith
    calc 16 * |∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * iteratedDeriv k η t * iteratedDeriv (n - k) w t| * Lj1 ^ n
        = 16 * (|∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * iteratedDeriv k η t * iteratedDeriv (n - k) w t| * Lj1 ^ n) := by ring
      _ ≤ 16 * (1 / 16) := mul_le_mul_of_nonneg_left (hsum_le.trans hmain) (by norm_num)
      _ = 1 := by norm_num

private lemma tail_triple_lintegral (K f : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) (fm : Measurable f) (fl : LocallyIntegrable f volume)
    {r1 A1 N1 N0 R : ℝ} (hA1 : 0 ≤ A1) (hN1_pos : 0 < N1)
    (hN0_ge_16N1 : 16 * N1 ≤ N0) (hR : 1 ≤ R) (j : ℕ)
    (hband_abs : ∀ N : ℝ, N1 ≤ N →
      (∫⁻ l in Icc N (2 * N), ∫⁻ t in {t : ℝ | r1 ≤ |t|},
        ENNReal.ofReal (K (l * (-t)) * |f t|)) ≤ ENNReal.ofReal (A1 * N)) :
    let N : ℝ := N0 * (2 : ℝ) ^ j
    let Rj : ℝ := R * (2 - 1 / (2 : ℝ) ^ j)
    let a : ℝ := Rj + (R / (2 : ℝ) ^ (j + 1)) / 4
    let M1 : ℝ := ∫ t in Icc (-r1) r1, |f t|
    (∫⁻ t in {t : ℝ | a ≤ |t|}, ∫⁻ l in Icc N (2 * N), ∫⁻ x in Icc (-Rj) Rj,
      ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) ≤
    ENNReal.ofReal (M1 * R + 512 * A1 * N0 * R * (4 : ℝ) ^ j) := by
  intro N Rj a M1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hN0_pos : 0 < N0 := by linarith
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_div_ge_N1 : N1 ≤ N / (2 : ℝ) ^ (j + 4) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (j + 4) = 16 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    rw [hpow]; dsimp [N]; nlinarith
  let Δ : ℝ := R / (2 : ℝ) ^ (j + 1)
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hRj_ge_R : R ≤ Rj := by
    dsimp [Rj]
    have : 1 / (2 : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ hpow_ge1 (by positivity)
    nlinarith
  have hRj_le_2R : Rj ≤ 2 * R := by
    dsimp [Rj]
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ j := by positivity
    nlinarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_lt_2R : a < 2 * R := by
    dsimp [a, Rj]
    rw [pow_succ]
    have : (0 : ℝ) < R / (2 : ℝ) ^ j := by positivity
    have heq : R * (2 - 1 / (2 : ℝ) ^ j) + R / ((2 : ℝ) ^ j * 2) / 4 =
        2 * R - 7 / 8 * (R / (2 : ℝ) ^ j) := by ring
    rw [heq]; linarith
  let I_N : Set ℝ := Icc N (2 * N)
  let I_Rj : Set ℝ := Icc (-Rj) Rj
  let S_tail : Set ℝ := {t : ℝ | a ≤ |t|}
  have hS_tail_m : MeasurableSet S_tail :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hM1_int : IntegrableOn (fun t => |f t|) (Icc (-r1) r1) :=
    (fl.integrableOn_isCompact isCompact_Icc).abs
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  have hfar_r1 :
      (∫⁻ t in S_tail ∩ {t : ℝ | r1 ≤ |t|}, ∫⁻ l in I_N, ∫⁻ x in I_Rj,
        ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) ≤
      ENNReal.ofReal (512 * A1 * N0 * R * (4 : ℝ) ^ j) := by
    have hS_int_m : MeasurableSet (S_tail ∩ {t : ℝ | r1 ≤ |t|}) :=
      hS_tail_m.inter (measurableSet_le measurable_const continuous_abs.measurable)
    have hswap1 : ∀ t, (∫⁻ l in I_N, ∫⁻ x in I_Rj,
        ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) =
        ∫⁻ x in I_Rj, ∫⁻ l in I_N,
          ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) := fun t =>
      lintegral_lintegral_swap (by
        have hm : Measurable (fun q : ℝ × ℝ =>
            ENNReal.ofReal ((1 / N) * (q.1 * K (q.1 * (q.2 - t)) * |f t|))) := by fun_prop
        exact hm.aemeasurable)
    simp_rw [hswap1]
    have hswap2 : (∫⁻ t in S_tail ∩ {t : ℝ | r1 ≤ |t|}, ∫⁻ x in I_Rj, ∫⁻ l in I_N,
        ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) =
        ∫⁻ x in I_Rj, ∫⁻ t in S_tail ∩ {t : ℝ | r1 ≤ |t|}, ∫⁻ l in I_N,
          ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) :=
      lintegral_lintegral_swap (by
        have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal ((1 / N) * (q.2 * K (q.2 * (q.1.2 - q.1.1)) * |f q.1.1|))) := by fun_prop
        exact hm.lintegral_prod_right'.aemeasurable)
    rw [hswap2]
    have hdyad : (∫⁻ l' in Icc (N / (2 : ℝ) ^ (j + 4)) (4 * N),
        ∫⁻ t in {t : ℝ | r1 ≤ |t|}, ENNReal.ofReal (K (l' * (-t)) * |f t|)) ≤
        ENNReal.ofReal (4 * A1 * N) := by
      have h1 := dyadic_band_sum
        (fun l' => ∫⁻ t in {t : ℝ | r1 ≤ |t|}, ENNReal.ofReal (K (l' * (-t)) * |f t|))
        hN1_pos hA1 hband_abs (j + 6) (N / (2 : ℝ) ^ (j + 4)) hN_div_ge_N1
      have heq : (2 : ℝ) ^ (j + 6) * (N / (2 : ℝ) ^ (j + 4)) = 4 * N := by
        rw [show j + 6 = (j + 4) + 2 by omega, pow_add]
        have hne : (2 : ℝ) ^ (j + 4) ≠ 0 := by positivity
        field_simp [hne]; norm_num
      rw [heq] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : A1 * ((2 : ℝ) ^ (j + 6) - 1) * (N / (2 : ℝ) ^ (j + 4)) ≤
          A1 * (2 : ℝ) ^ (j + 6) * (N / (2 : ℝ) ^ (j + 4)) := by
        have : 0 ≤ A1 * (N / (2 : ℝ) ^ (j + 4)) := by positivity
        nlinarith
      calc A1 * ((2 : ℝ) ^ (j + 6) - 1) * (N / (2 : ℝ) ^ (j + 4))
          ≤ A1 * (2 : ℝ) ^ (j + 6) * (N / (2 : ℝ) ^ (j + 4)) := h2
        _ = A1 * ((2 : ℝ) ^ (j + 6) * (N / (2 : ℝ) ^ (j + 4))) := by ring
        _ = 4 * A1 * N := by rw [heq]; ring
    calc _ ≤ ∫⁻ _x in I_Rj, ENNReal.ofReal (128 * A1 * N0 * (4 : ℝ) ^ j) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro x hx
          have hx_abs : |x| ≤ Rj := abs_le.mpr hx
          have hpt_t : (∫⁻ t in S_tail ∩ {t : ℝ | r1 ≤ |t|}, ∫⁻ l in I_N,
              ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) ≤
              ENNReal.ofReal (2 * (2 : ℝ) ^ (j + 4)) *
              ∫⁻ t in {t : ℝ | r1 ≤ |t|}, ∫⁻ l' in Icc (N / (2 : ℝ) ^ (j + 4)) (4 * N),
                ENNReal.ofReal (K (l' * (-t)) * |f t|) := by
            rw [← lintegral_const_mul _ (by
              have hm : Measurable (fun q : ℝ × ℝ =>
                  ENNReal.ofReal (K (q.2 * (-q.1)) * |f q.1|)) := by fun_prop
              exact hm.lintegral_prod_right')]
            calc _ ≤ ∫⁻ t in S_tail ∩ {t : ℝ | r1 ≤ |t|},
                  ENNReal.ofReal (2 * (2 : ℝ) ^ (j + 4)) *
                    ∫⁻ l' in Icc (N / (2 : ℝ) ^ (j + 4)) (4 * N),
                      ENNReal.ofReal (K (l' * (-t)) * |f t|) := by
                  apply setLIntegral_mono' hS_int_m
                  intro t ht
                  have ht_a : a ≤ |t| := ht.1
                  have ht_pos : 0 < |t| := ha_pos.trans_le ht_a
                  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
                  let α : ℝ := 1 - x / t
                  have hα_lo : 1 / (2 : ℝ) ^ (j + 4) ≤ α := by
                    have hdiv : |x| / |t| ≤ Rj / a := by
                      calc |x| / |t| ≤ Rj / |t| := div_le_div_of_nonneg_right hx_abs ht_pos.le
                        _ ≤ Rj / a := div_le_div_of_nonneg_left (by linarith) ha_pos ht_a
                    have hgap : 1 - Rj / a ≥ 1 / (2 : ℝ) ^ (j + 4) := by
                      have heq : 1 - Rj / a = (Δ / 4) / a := by
                        rw [← div_self ha_pos.ne', ← sub_div]
                        congr 1; dsimp [a, Δ]; ring
                      rw [heq]
                      have h1 : (Δ / 4) / a ≥ (Δ / 4) / (2 * R) :=
                        div_le_div_of_nonneg_left (by positivity) ha_pos ha_lt_2R.le
                      have h2 : (Δ / 4) / (2 * R) = 1 / (2 : ℝ) ^ (j + 4) := by
                        dsimp [Δ]
                        rw [show j + 4 = (j + 1) + 3 by omega, pow_add]
                        field_simp [hR_pos.ne', (show (2 : ℝ) ^ (j + 1) ≠ 0 by positivity)]
                        rw [pow_add]; norm_num; ring
                      linarith
                    have hxt : x / t ≤ |x| / |t| := by
                      rw [← abs_div]; exact le_abs_self _
                    dsimp [α]; linarith
                  have hα_hi : α ≤ 2 := by
                    have hxt : -(x / t) ≤ |x| / |t| := by
                      rw [← abs_div]; exact neg_le_abs _
                    have hRj_le_a : Rj ≤ a := by dsimp [a]; linarith [hΔ_pos]
                    have h1 : |x| / |t| ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
                    dsimp [α]; linarith
                  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lo
                  have hmul_eq (l : ℝ) : l * (x - t) = (α * l) * (-t) := by
                    dsimp [α]; field_simp [ht_ne]; ring
                  calc ∫⁻ l in I_N, ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))
                      ≤ ∫⁻ l in I_N, ENNReal.ofReal 2 * ENNReal.ofReal (K ((α * l) * (-t)) * |f t|) := by
                        apply setLIntegral_mono' measurableSet_Icc
                        intro l hl
                        rw [← ENNReal.ofReal_mul (by norm_num), hmul_eq l]
                        apply ENNReal.ofReal_le_ofReal
                        have hle2 : (1 / N) * l ≤ 2 := by
                          rw [one_div_mul_eq_div, div_le_iff₀ hN_pos]; linarith [hl.2]
                        have hnn : 0 ≤ K (α * l * (-t)) * |f t| := mul_nonneg (kp _).le (abs_nonneg _)
                        calc (1 / N) * (l * K (α * l * (-t)) * |f t|)
                            = ((1 / N) * l) * (K (α * l * (-t)) * |f t|) := by ring
                          _ ≤ 2 * (K (α * l * (-t)) * |f t|) :=
                              mul_le_mul_of_nonneg_right hle2 hnn
                    _ = ENNReal.ofReal 2 * ∫⁻ l in I_N, ENNReal.ofReal (K ((α * l) * (-t)) * |f t|) :=
                        lintegral_const_mul _ (by fun_prop)
                    _ = ENNReal.ofReal 2 * (ENNReal.ofReal α⁻¹ *
                          ∫⁻ l' in Icc (α * N) (α * (2 * N)), ENNReal.ofReal (K (l' * (-t)) * |f t|)) := by
                        rw [setLIntegral_comp_mul_left hα_pos (fun l' => ENNReal.ofReal (K (l' * (-t)) * |f t|))]
                    _ ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (j + 4)) *
                          ∫⁻ l' in Icc (N / (2 : ℝ) ^ (j + 4)) (4 * N),
                            ENNReal.ofReal (K (l' * (-t)) * |f t|) := by
                        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
                        apply mul_le_mul'
                        · apply ENNReal.ofReal_le_ofReal
                          have hinv : α⁻¹ ≤ (2 : ℝ) ^ (j + 4) := by
                            rw [inv_le_comm₀ hα_pos (by positivity)]
                            simpa [one_div] using hα_lo
                          linarith
                        · apply lintegral_mono_set
                          intro l' hl'
                          refine ⟨?_, ?_⟩
                          · have : N / (2 : ℝ) ^ (j + 4) ≤ α * N := by
                              rw [div_eq_mul_inv, mul_comm N]
                              exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hα_lo) hN_pos.le
                            linarith [hl'.1]
                          · nlinarith [hl'.2]
              _ ≤ _ := lintegral_mono_set inter_subset_right
          refine hpt_t.trans ?_
          have hm : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (K (q.2 * (-q.1)) * |f q.1|)) := by
            fun_prop
          rw [lintegral_lintegral_swap hm.aemeasurable]
          calc ENNReal.ofReal (2 * (2 : ℝ) ^ (j + 4)) *
                ∫⁻ l' in Icc (N / (2 : ℝ) ^ (j + 4)) (4 * N),
                  ∫⁻ t in {t : ℝ | r1 ≤ |t|}, ENNReal.ofReal (K (l' * (-t)) * |f t|)
              ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ (j + 4)) * ENNReal.ofReal (4 * A1 * N) :=
                mul_le_mul_of_nonneg_left hdyad zero_le
            _ = ENNReal.ofReal (128 * A1 * N0 * (4 : ℝ) ^ j) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                dsimp [N]
                rw [pow_add, show (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j by rw [← mul_pow]; norm_num]
                norm_num; ring
      _ = ENNReal.ofReal (128 * A1 * N0 * (4 : ℝ) ^ j) * volume I_Rj := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (512 * A1 * N0 * R * (4 : ℝ) ^ j) := by
          rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hvol : Rj - (-Rj) ≤ 4 * R := by linarith
          nlinarith [show 0 ≤ 128 * A1 * N0 * (4 : ℝ) ^ j by positivity]
  have hsub : S_tail ⊆ (S_tail ∩ {t : ℝ | |t| < r1}) ∪ (S_tail ∩ {t : ℝ | r1 ≤ |t|}) := by
    intro t ht
    rcases lt_or_ge |t| r1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have h1 : (∫⁻ t in S_tail ∩ {t : ℝ | |t| < r1}, ∫⁻ l in I_N, ∫⁻ x in I_Rj,
      ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) ≤ ENNReal.ofReal (M1 * R) := by
    calc _ ≤ ∫⁻ t in S_tail ∩ {t : ℝ | |t| < r1}, ENNReal.ofReal |f t| :=
          lintegral_mono fun t => lintegral_inner_strip_le K km kp ki k1 hN_pos I_Rj (f t) t
      _ ≤ ∫⁻ t in Icc (-r1) r1, ENNReal.ofReal |f t| :=
          lintegral_mono_set (fun t ht => abs_le.mp (le_of_lt ht.2))
      _ = ENNReal.ofReal M1 :=
          (ofReal_integral_eq_lintegral_ofReal hM1_int (Eventually.of_forall fun _ => abs_nonneg _)).symm
      _ ≤ ENNReal.ofReal (M1 * R) := ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (M1 * R) + ENNReal.ofReal (512 * A1 * N0 * R * (4 : ℝ) ^ j) :=
        add_le_add h1 hfar_r1
    _ = ENNReal.ofReal (M1 * R + 512 * A1 * N0 * R * (4 : ℝ) ^ j) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

private lemma termA_and_termB_bounds (K f : ℝ → ℝ) (km : Measurable K) (kp : ∀ x, 0 < K x)
    (ki : Integrable K) (k1 : ∫ x, K x = 1) (fm : Measurable f) (fl : LocallyIntegrable f volume)
    {B1 N Rj a b T_bound R : ℝ} (_hB1 : 0 ≤ B1) (hN_pos : 0 < N) (hR : 1 ≤ R)
    (hRj_nn : 0 ≤ Rj) (hRj_le_2R : Rj ≤ 2 * R) (ha_pos : 0 < a) (hab : a < b)
    (hT_nn : 0 ≤ T_bound)
    (hB_l_ok : ∀ l ∈ Icc N (2 * N),
      let u := fun x : ℝ => ∫ t, l * K (l * (x - t)) * f t
      IntegrableOn u (Icc (-(2 * R)) (2 * R)) ∧ (∫ x in Icc (-(2 * R)) (2 * R), |u x|) ≤ B1 * (2 * R))
    (htail_lint :
      (∫⁻ t in {t : ℝ | a ≤ |t|}, ∫⁻ l in Icc N (2 * N), ∫⁻ x in Icc (-Rj) Rj,
        ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) ≤ ENNReal.ofReal T_bound)
    {p : ℝ → ℝ} (hp_cont : Continuous p) (hp_supp : ∀ t, Rj < |t| → p t = 0)
    (hp_bd1 : ∀ t, |p t| ≤ 1) :
    let Φ := phiKernel K N
    let η := cutoff a b
    Integrable (fun t => f t * conv Φ p t) ∧
    |∫ t, f t * conv Φ p t| ≤ 2 * B1 * R ∧
    Integrable (fun t => f t * ((1 - η t) * conv Φ p t)) ∧
    |∫ t, f t * ((1 - η t) * conv Φ p t)| ≤ T_bound := by
  intro Φ η
  let I_N : Set ℝ := Icc N (2 * N)
  let I_Rj : Set ℝ := Icc (-Rj) Rj
  let S_tail : Set ℝ := {t : ℝ | a ≤ |t|}
  have hS_tail_m : MeasurableSet S_tail :=
    measurableSet_le measurable_const continuous_abs.measurable
  obtain ⟨hη_cd, hη_rng, hη_one, _, _⟩ := cutoff_props ha_pos hab
  have hΦ_int : Integrable Φ := (phiKernel_integrable_and_integral K km kp ki k1 hN_pos).1
  have hconv_cont : Continuous (conv Φ p) := conv_continuous hΦ_int hp_cont ⟨1, hp_bd1⟩
  let μ_lx : Measure (ℝ × ℝ) := (volume.restrict I_N).prod (volume.restrict I_Rj)
  let F : (ℝ × ℝ) → ℝ → ℝ := fun lx t => (1 / N) * (lx.1 * K (lx.1 * (lx.2 - t)) * f t * p lx.2)
  have hF_norm (l x t : ℝ) (hl_pos : 0 < l) :
      ‖F (l, x) t‖ ≤ (1 / N) * (l * K (l * (x - t)) * |f t|) := by
    dsimp [F]
    calc |(1 / N) * (l * K (l * (x - t)) * f t * p x)|
        = (1 / N) * (l * K (l * (x - t)) * |f t| * |p x|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos one_pos hN_pos),
              abs_of_pos (mul_pos hl_pos (kp (l * (x - t))))]
      _ ≤ (1 / N) * (l * K (l * (x - t)) * |f t|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (mul_nonneg (mul_pos hl_pos (kp _)).le (abs_nonneg _)) (hp_bd1 x))
            (div_nonneg zero_le_one hN_pos.le)
  have hF_t_int (t : ℝ) : Integrable (fun lx => F lx t) μ_lx := by
    refine ⟨?_, ?_⟩
    · dsimp [F]
      exact (measurable_const.mul (((measurable_fst.mul (km.comp (measurable_fst.mul
        (measurable_snd.sub measurable_const)))).mul measurable_const).mul
        (hp_cont.measurable.comp measurable_snd))).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      rw [lintegral_prod _ (by
        dsimp [F]
        exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
          (measurable_const.mul (((measurable_fst.mul (km.comp (measurable_fst.mul
            (measurable_snd.sub measurable_const)))).mul measurable_const).mul
            (hp_cont.measurable.comp measurable_snd))))).aemeasurable)]
      have hle : (∫⁻ l in I_N, ∫⁻ x in I_Rj, ENNReal.ofReal ‖F (l, x) t‖) ≤
          ENNReal.ofReal |f t| := by
        calc _ ≤ ∫⁻ l in I_N, ∫⁻ x in I_Rj,
              ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) := by
              apply setLIntegral_mono' measurableSet_Icc; intro l hl
              apply setLIntegral_mono' measurableSet_Icc; intro x _
              exact ENNReal.ofReal_le_ofReal (hF_norm l x t (by linarith [hl.1]))
          _ ≤ ENNReal.ofReal |f t| := lintegral_inner_strip_le K km kp ki k1 hN_pos I_Rj (f t) t
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hF_t_eq (t : ℝ) : (∫ lx, F lx t ∂μ_lx) = f t * conv Φ p t := by
    rw [conv_phiKernel_eq K km kp ki k1 hN_pos hRj_nn hp_cont hp_supp hp_bd1 t,
        integral_prod (fun lx => F lx t) (hF_t_int t)]
    dsimp [F]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext l
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext x; ring
  have hF_int : Integrable (Function.uncurry F) (μ_lx.prod volume) := by
    refine ⟨?_, ?_⟩
    · dsimp [Function.uncurry, F]
      exact (measurable_const.mul
        (((measurable_fst.fst.mul (km.comp (measurable_fst.fst.mul
          (measurable_fst.snd.sub measurable_snd)))).mul (fm.comp measurable_snd)).mul
          (hp_cont.measurable.comp measurable_fst.snd))).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_norm]
      have hm_norm : Measurable (fun z : (ℝ × ℝ) × ℝ => ENNReal.ofReal ‖Function.uncurry F z‖) := by
        dsimp [Function.uncurry, F]
        exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
          (measurable_const.mul
            (((measurable_fst.fst.mul (km.comp (measurable_fst.fst.mul
              (measurable_fst.snd.sub measurable_snd)))).mul (fm.comp measurable_snd)).mul
              (hp_cont.measurable.comp measurable_fst.snd))))
      rw [lintegral_prod_symm _ hm_norm.aemeasurable]
      have hpt_le (t : ℝ) : (∫⁻ lx, ENNReal.ofReal ‖F lx t‖ ∂μ_lx) ≤
          ∫⁻ l in I_N, ∫⁻ x in I_Rj, ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) := by
        rw [lintegral_prod _ (by
          dsimp [F]
          exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
            (measurable_const.mul (((measurable_fst.mul (km.comp (measurable_fst.mul
              (measurable_snd.sub measurable_const)))).mul measurable_const).mul
              (hp_cont.measurable.comp measurable_snd))))).aemeasurable)]
        apply setLIntegral_mono' measurableSet_Icc; intro l hl
        apply setLIntegral_mono' measurableSet_Icc; intro x _
        exact ENNReal.ofReal_le_ofReal (hF_norm l x t (by linarith [hl.1]))
      have htot_le : (∫⁻ t, ∫⁻ lx, ENNReal.ofReal ‖F lx t‖ ∂μ_lx) ≤
          (∫⁻ t in Icc (-a) a, ENNReal.ofReal |f t|) + ENNReal.ofReal T_bound := by
        calc _ ≤ ∫⁻ t, ∫⁻ l in I_N, ∫⁻ x in I_Rj,
                ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) := lintegral_mono hpt_le
          _ = (∫⁻ t in S_tail, ∫⁻ l in I_N, ∫⁻ x in I_Rj,
                ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) +
              (∫⁻ t in S_tailᶜ, ∫⁻ l in I_N, ∫⁻ x in I_Rj,
                ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|))) :=
              (lintegral_add_compl _ hS_tail_m).symm
          _ ≤ ENNReal.ofReal T_bound + (∫⁻ t in Icc (-a) a, ENNReal.ofReal |f t|) := by
              apply add_le_add htail_lint
              calc _ ≤ ∫⁻ t in S_tailᶜ, ENNReal.ofReal |f t| :=
                    lintegral_mono fun t => lintegral_inner_strip_le K km kp ki k1 hN_pos I_Rj (f t) t
                _ ≤ ∫⁻ t in Icc (-a) a, ENNReal.ofReal |f t| :=
                    lintegral_mono_set (fun t ht => abs_le.mp (le_of_lt (lt_of_not_ge ht)))
          _ = _ := add_comm _ _
      have ha_fin : (∫⁻ t in Icc (-a) a, ENNReal.ofReal |f t|) < ⊤ := by
        have hi := (fl.integrableOn_isCompact (k := Icc (-a) a) isCompact_Icc).abs
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _)]
        exact ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt htot_le (ENNReal.add_lt_top.mpr ⟨ha_fin, ENNReal.ofReal_lt_top⟩)
  have hfΦp_int : Integrable (fun t => f t * conv Φ p t) :=
    hF_int.integral_prod_right.congr (Eventually.of_forall hF_t_eq)
  have htermA : |∫ t, f t * conv Φ p t| ≤ 2 * B1 * R := by
    have hEq1 : (∫ t, f t * conv Φ p t) = ∫ t, ∫ lx, F lx t ∂μ_lx := by
      congr 1; funext t; exact (hF_t_eq t).symm
    have hG_int : Integrable (fun lx : ℝ × ℝ => ∫ t, F lx t) μ_lx := hF_int.integral_prod_left
    rw [hEq1, ← integral_integral_swap hF_int, integral_prod (fun lx : ℝ × ℝ => ∫ t, F lx t) hG_int]
    have hinner_eval (l : ℝ) (hl : l ∈ I_N) :
        |∫ x in I_Rj, ∫ t, F (l, x) t| ≤ (1 / N) * (2 * B1 * R) := by
      have hB_l := hB_l_ok l hl
      have heq_x (x : ℝ) : (∫ t, F (l, x) t) =
          (1 / N) * ((∫ t, l * K (l * (x - t)) * f t) * p x) := by
        dsimp [F]; rw [integral_const_mul, integral_mul_const]
      simp_rw [heq_x]
      rw [integral_const_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hiu : IntegrableOn (fun x => |∫ t, l * K (l * (x - t)) * f t|) I_Rj :=
        (hB_l.1.mono_set (Icc_subset_Icc (by linarith) (by linarith))).abs
      calc |∫ x in I_Rj, (∫ t, l * K (l * (x - t)) * f t) * p x|
          ≤ ∫ x in I_Rj, |(∫ t, l * K (l * (x - t)) * f t) * p x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in I_Rj, |∫ t, l * K (l * (x - t)) * f t| := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hiu
            filter_upwards with x
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp_bd1 x)
        _ ≤ ∫ x in Icc (-(2 * R)) (2 * R), |∫ t, l * K (l * (x - t)) * f t| :=
            integral_mono_measure (Measure.restrict_mono (Icc_subset_Icc (by linarith) (by linarith)) le_rfl)
              (Eventually.of_forall fun _ => abs_nonneg _) hB_l.1.abs
        _ ≤ B1 * (2 * R) := hB_l.2
        _ = 2 * B1 * R := by ring
    have hc_const : IntegrableOn (fun _l : ℝ => (1 / N) * (2 * B1 * R)) I_N :=
      integrableOn_const measure_Icc_lt_top.ne
    calc |∫ l in I_N, ∫ x in I_Rj, ∫ t, F (l, x) t|
        ≤ ∫ l in I_N, |∫ x in I_Rj, ∫ t, F (l, x) t| := abs_integral_le_integral_abs
      _ ≤ ∫ _l in I_N, (1 / N) * (2 * B1 * R) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hc_const
          filter_upwards [ae_restrict_mem measurableSet_Icc] with l hl
          exact hinner_eval l hl
      _ = 2 * B1 * R := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
          field_simp [hN_pos.ne']; ring
  have htermB_int : Integrable (fun t => f t * ((1 - η t) * conv Φ p t)) := by
    refine hfΦp_int.abs.mono'
      ((fm.mul ((continuous_const.sub hη_cd.continuous).measurable.mul
        hconv_cont.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun t => ?_)
    have h1 : 0 ≤ 1 - cutoff a b t := sub_nonneg.mpr (hη_rng t).2
    have h2 : 1 - cutoff a b t ≤ 1 := sub_le_self 1 (hη_rng t).1
    dsimp only [η]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h2) (abs_nonneg _)
  have htermB : |∫ t, f t * ((1 - η t) * conv Φ p t)| ≤ T_bound := by
    have hsupp_tail : ∀ t, t ∉ S_tail → f t * ((1 - η t) * conv Φ p t) = 0 := fun t ht => by
      dsimp only [η]
      rw [hη_one t (le_of_lt (lt_of_not_ge ht)), sub_self, zero_mul, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_tail]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff hT_nn,
        ofReal_integral_eq_lintegral_ofReal htermB_int.integrableOn.abs
          (Eventually.of_forall fun _ => abs_nonneg _)]
    refine le_trans ?_ htail_lint
    apply setLIntegral_mono' hS_tail_m
    intro t _
    have hle_pt : |f t * ((1 - η t) * conv Φ p t)| ≤ |f t * conv Φ p t| := by
      have h1 : 0 ≤ 1 - cutoff a b t := sub_nonneg.mpr (hη_rng t).2
      have h2 : 1 - cutoff a b t ≤ 1 := sub_le_self 1 (hη_rng t).1
      dsimp only [η]
      rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h2) (abs_nonneg _)
    calc ENNReal.ofReal |f t * ((1 - η t) * conv Φ p t)|
        ≤ ENNReal.ofReal |f t * conv Φ p t| := ENNReal.ofReal_le_ofReal hle_pt
      _ = ENNReal.ofReal ‖∫ lx, F lx t ∂μ_lx‖ := by rw [hF_t_eq t, Real.norm_eq_abs]
      _ ≤ ∫⁻ lx, ENNReal.ofReal ‖F lx t‖ ∂μ_lx := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hF_t_int t).norm
                (Eventually.of_forall fun _ => norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ ≤ ∫⁻ l in I_N, ∫⁻ x in I_Rj,
            ENNReal.ofReal ((1 / N) * (l * K (l * (x - t)) * |f t|)) := by
          rw [lintegral_prod _ (by
            dsimp [F]
            exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp
              (measurable_const.mul (((measurable_fst.mul (km.comp (measurable_fst.mul
                (measurable_snd.sub measurable_const)))).mul measurable_const).mul
                (hp_cont.measurable.comp measurable_snd))))).aemeasurable)]
          apply setLIntegral_mono' measurableSet_Icc; intro l hl
          apply setLIntegral_mono' measurableSet_Icc; intro x _
          exact ENNReal.ofReal_le_ofReal (hF_norm l x t (by linarith [hl.1]))
  exact ⟨hfΦp_int, htermA, htermB_int, htermB⟩

private theorem H2_proof : OMA.R_mo_359854_R1_H2_R1_H2_R1.H2 := by
  intro K f km kp ki k1 fm fl ci hband hB
  obtain ⟨r1, A1, B1, N1, _, hA1, hB1, hN1, hB_ok, hband_abs⟩ :=
    abs_band_estimate K f km kp ki k1 fm fl ci hband hB
  have hN1_pos : 0 < N1 := lt_of_lt_of_le zero_lt_one hN1
  choose S hS_nn hS_bd using smoothTransition_deriv_bound
  let S_star : ℝ := ∑ k ∈ Finset.range 7, ((6 : ℕ).choose k : ℝ) * S k * (2 : ℝ) ^ k
  have hS_star_nn : 0 ≤ S_star :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hS_nn k)) (by positivity)
  let ε : ℝ := 1 / (100 * (1 + S_star))
  have hε_pos : 0 < ε := by positivity
  have hmv := OMA.R_mo_359854_R1_H2_R1.massVanish K km ki
  have hmv_ev : ∀ᶠ L : ℝ in atTop, ∫ v in {y : ℝ | L ≤ |y|}, K v ≤ ε := by
    obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp hmv) ε hε_pos
    rw [eventually_atTop]
    refine ⟨L0, fun L hL => ?_⟩
    have hd := hL0 L hL
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => (kp _).le)] at hd
    exact hd.le
  rw [eventually_atTop] at hmv_ev
  obtain ⟨MK0, hMK0⟩ := hmv_ev
  let MK : ℝ := max MK0 1
  have hMK_ge1 : 1 ≤ MK := le_max_right _ _
  have hMK_tail : ∀ L : ℝ, MK ≤ L → ∫ v in {y : ℝ | L ≤ |y|}, K v ≤ ε :=
    fun L hL => hMK0 L ((le_max_left MK0 1).trans hL)
  let M1 : ℝ := ∫ t in Icc (-r1) r1, |f t|
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
  let N0 : ℝ := max (MK / ε) (16 * N1)
  have hN0_ge_16N1 : 16 * N1 ≤ N0 := le_max_right _ _
  have hN0_ge_MK : MK / ε ≤ N0 := le_max_left _ _
  have hN0_pos : 0 < N0 := by linarith
  let C : ℝ := 2 * B1 + M1 + 512 * A1 * N0
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨6, 1, C, zero_lt_one, hC_nn, ?_⟩
  intro R hR
  dsimp only
  intro j p ⟨hp_cd, hp_supp, hp_deriv⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  let N : ℝ := N0 * (2 : ℝ) ^ j
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_ge_N1 : N1 ≤ N := by dsimp [N]; nlinarith
  let Rj : ℝ := R * (2 - 1 / (2 : ℝ) ^ j)
  let Rj1 : ℝ := R * (2 - 1 / (2 : ℝ) ^ (j + 1))
  let Δ : ℝ := R / (2 : ℝ) ^ (j + 1)
  let a : ℝ := Rj + Δ / 4
  let b : ℝ := Rj + 3 * Δ / 4
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hRj_ge_R : R ≤ Rj := by
    dsimp [Rj]
    have : 1 / (2 : ℝ) ^ j ≤ 1 := div_le_one_of_le₀ hpow_ge1 (by positivity)
    nlinarith
  have hRj_le_2R : Rj ≤ 2 * R := by
    dsimp [Rj]
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ j := by positivity
    nlinarith
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  let Φ := phiKernel K N
  let η := cutoff a b
  let q : ℝ → ℝ := fun t => 16 * (η t * (p t - conv Φ p t))
  obtain ⟨hq_cd, hq_supp, hq_deriv⟩ :=
    q_test_bound K km kp ki k1 S hS_nn hS_bd hMK_ge1 hR j p hMK_tail hN0_ge_MK hN0_pos
      hp_cd hp_supp hp_deriv
  refine ⟨q, ⟨hq_cd, hq_supp, hq_deriv⟩, ?_⟩
  have hp_bd1 : ∀ t, |p t| ≤ 1 := fun t => by simpa using hp_deriv 0 (Nat.zero_le 6) t
  have hq_bd1 : ∀ t, |q t| ≤ 1 := fun t => by
    have h := hq_deriv 0 (Nat.zero_le 6) t
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at h
    exact h
  have htail_lint := tail_triple_lintegral K f km kp ki k1 fm fl hA1 hN1_pos hN0_ge_16N1 hR j hband_abs
  obtain ⟨hfΦp_int, htermA, htermB_int, htermB⟩ :=
    termA_and_termB_bounds K f km kp ki k1 fm fl hB1 hN_pos hR (by linarith) hRj_le_2R
      ha_pos hab (by positivity)
      (fun l hl => hB_ok l (hN_ge_N1.trans hl.1) (2 * R) (by linarith))
      htail_lint hp_cd.continuous hp_supp hp_bd1
  have hfp_int : Integrable (fun t => f t * p t) := by
    have hcomp : IntegrableOn (fun t => f t * p t) (Icc (-Rj) Rj) :=
      ((fl.integrableOn_isCompact isCompact_Icc).abs).mono'
        ((fm.mul hp_cd.continuous.measurable).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hp_bd1 t))
    have hind : (Icc (-Rj) Rj).indicator (fun t => f t * p t) = fun t => f t * p t := by
      funext t
      by_cases ht : t ∈ Icc (-Rj) Rj
      · exact indicator_of_mem ht _
      · rw [indicator_of_notMem ht, hp_supp t (lt_of_not_ge fun h => ht (abs_le.mp h)), mul_zero]
    rw [← hind]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hcomp
  have hfq_int : Integrable (fun t => f t * q t / 16) := by
    have hcomp : IntegrableOn (fun t => f t * q t / 16) (Icc (-Rj1) Rj1) :=
      ((fl.integrableOn_isCompact isCompact_Icc).abs).mono'
        (((fm.mul hq_cd.continuous.measurable).div_const 16).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
          have h1 : |f t| * |q t| ≤ |f t| := mul_le_of_le_one_right (abs_nonneg _) (hq_bd1 t)
          linarith [abs_nonneg (f t)])
    have hind : (Icc (-Rj1) Rj1).indicator (fun t => f t * q t / 16) = fun t => f t * q t / 16 := by
      funext t
      by_cases ht : t ∈ Icc (-Rj1) Rj1
      · exact indicator_of_mem ht _
      · have hqt : q t = 0 := hq_supp t (lt_of_not_ge fun h => ht (abs_le.mp h))
        rw [indicator_of_notMem ht, hqt, mul_zero, zero_div]
    rw [← hind]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hcomp
  obtain ⟨_, _, hη_one, _, _⟩ := cutoff_props ha_pos hab
  have hdiff_pt : (fun t => f t * p t - f t * q t / 16) =
      fun t => f t * conv Φ p t - f t * ((1 - η t) * conv Φ p t) := by
    funext t
    dsimp [q]
    have hηp : η t * p t = p t := by
      by_cases ht : |t| ≤ Rj
      · dsimp [η]; rw [hη_one t (by dsimp [a]; linarith), one_mul]
      · rw [hp_supp t (lt_of_not_ge ht), mul_zero]
    calc f t * p t - f t * (16 * (η t * (p t - conv Φ p t))) / 16
        = f t * (p t - η t * p t + η t * conv Φ p t) := by ring
      _ = f t * (η t * conv Φ p t) := by rw [hηp, sub_self, zero_add]
      _ = f t * conv Φ p t - f t * ((1 - η t) * conv Φ p t) := by ring
  have hdiff_int : (∫ t, f t * p t) - (∫ t, f t * q t) / 16 =
      (∫ t, f t * conv Φ p t) - (∫ t, f t * ((1 - η t) * conv Φ p t)) := by
    rw [← integral_div, ← integral_sub hfp_int hfq_int, hdiff_pt,
        integral_sub hfΦp_int htermB_int]
  rw [hdiff_int]
  have h1_le_8 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have h4_le_8 : (4 : ℝ) ^ j ≤ (8 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  calc |(∫ t, f t * conv Φ p t) - (∫ t, f t * ((1 - η t) * conv Φ p t))|
      ≤ |∫ t, f t * conv Φ p t| + |∫ t, f t * ((1 - η t) * conv Φ p t)| := abs_sub _ _
    _ ≤ 2 * B1 * R + (M1 * R + 512 * A1 * N0 * R * (4 : ℝ) ^ j) :=
        add_le_add htermA htermB
    _ ≤ 2 * B1 * R * (8 : ℝ) ^ j + (M1 * R * (8 : ℝ) ^ j + 512 * A1 * N0 * R * (8 : ℝ) ^ j) := by
        apply add_le_add
        · nlinarith [mul_nonneg hB1 hR_pos.le]
        · apply add_le_add
          · nlinarith [mul_nonneg hM1_nn hR_pos.le]
          · exact mul_le_mul_of_nonneg_left h4_le_8 (by positivity)
    _ = C * R * (8 : ℝ) ^ j := by dsimp [C]; ring

end OMA.P_mo_359854_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_359854_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_359854_R1_H2_R1_H2_R1_H2.H2_proof
