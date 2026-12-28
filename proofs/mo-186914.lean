import OMAStatements.S_mo_186914
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

section

open OMA.S_mo_186914 MeasureTheory Set
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z]

private theorem measurable_observe (b : Bool) : Measurable (observe b : Design Z × ℝ → _) := by
  have h : MeasurableSet {x : Design Z × ℝ | x.2 ≤ x.1.1} :=
    measurableSet_le measurable_snd (by fun_prop)
  have hd : Measurable fun x : Design Z × ℝ => occurred x.1.1 x.2 :=
    measurable_to_bool (by simpa [preimage, occurred] using h)
  have hv : Measurable fun x : Design Z × ℝ => delay x.1.1 x.2 b :=
    .ite (by cases b <;> simp [occurred, h]) (by fun_prop) measurable_const
  unfold observe record
  fun_prop

private theorem measurable_setMass {q : Design Z → ℝ → ℝ≥0∞} (hq : Measurable (Function.uncurry q))
    {S : Design Z → Set ℝ} (h : MeasurableSet {x : Design Z × ℝ | x.2 ∈ S x.1}) :
    Measurable fun a => ∫⁻ t in S a, q a t := by
  convert (hq.indicator h).lintegral_prod_right' (ν := volume) using 2 with a
  exact (lintegral_indicator (measurable_prodMk_left h) _).symm

private theorem lintegral_observed (ν : Measure (Design Z))
    {g : Design Z → ℝ≥0∞} {f r : Design Z → ℝ → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable (Function.uncurry f))
    (hr : Measurable (Function.uncurry r)) {φ : Recorded Z → ℝ≥0∞} (hφ : Measurable φ) :
    (∫⁻ x, φ x ∂observedLaw ν g f r) =
      ∫⁻ a, g a * (∫⁻ t, f a t * (r a t * φ (observe true (a, t)) +
        (1 - r a t) * φ (observe false (a, t)))) ∂ν := by
  have hm := measurable_observe (Z := Z)
  have ho : ∀ b, Measurable fun x => φ (observe b x) := fun b => hφ.comp (hm b)
  have hw : ∀ b, Measurable (branchWeight g f r b) := fun b => by
    unfold branchWeight
    cases b <;> simp <;> fun_prop
  simp only [observedLaw, lintegral_add_measure, lintegral_map hφ (hm _),
    lintegral_withDensity_eq_lintegral_mul _ (hw _) (ho _), Pi.mul_apply]
  rw [← lintegral_add_left (by fun_prop), lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun t => ?_
  simp only [branchWeight, if_true, Bool.false_eq_true, if_false]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_186914.main := by
  intro Z _ ν _ η surv g f r hg hf hr hl h1 h2 hs
  have hb : ∀ lo hi : ℝ, MeasurableSet (binSet (Z := Z) lo hi) := fun lo hi =>
    (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hq : Measurable (Function.uncurry fun a t => f a t * (1 - r a t)) :=
    hf.mul (measurable_const.sub hr)
  have hB : ∀ lo hi, Measurable (binMass f r lo hi) := fun lo hi => measurable_setMass hq (hb lo hi)
  have hU : Measurable (unrecalledMass f r) :=
    measurable_setMass hq (measurableSet_le measurable_snd (by fun_prop))
  have hF : Measurable (futureMass f) :=
    measurable_setMass hf (measurableSet_lt (by fun_prop) measurable_snd)
  have hp : Measurable (density g f r) := by
    unfold density
    refine .mul (by fun_prop) (.ite ?_ (.ite ?_ (by fun_prop) (by fun_prop))
      (.ite ?_ (by fun_prop) measurable_const)) <;> measurability
  let e : Design Z × ℝ × Bool ≃ᵐ Recorded Z :=
    .trans .prodAssoc (.prodCongr (.refl _) (.trans .prodComm .prodAssoc))
  refine ⟨measurable_observe, e.sigmaFinite_map, hp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [add_tsub_cancel_of_le (hl _ _), h1, h2] using
      lintegral_observed ν hg hf hr (φ := 1) measurable_const
  · refine Measure.ext_of_lintegral _ fun φ hφ => ?_
    rw [lintegral_observed ν hg hf hr hφ, lintegral_withDensity_eq_lintegral_mul _ hp hφ,
      show reference ν = Measure.map e _ from rfl, lintegral_map_equiv,
      lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun a => ?_
    rw [lintegral_prod _ (by fun_prop)]
    simp only [lintegral_add_measure, lintegral_dirac,
      show ∀ v d, e (a, v, d) = (a.1, v, d, a.2) from fun _ _ => rfl]
    have h3 : ∫⁻ t in Iic a.1, f a t * (r a t * φ (a.1, a.1 - t, true, a.2)) =
        ∫⁻ v in Ioi (0 : ℝ), f a (a.1 - v) * (r a (a.1 - v) * φ (a.1, v, true, a.2)) := by
      rw [restrict_Ioi_eq_restrict_Ici, ← lintegral_indicator measurableSet_Iic,
        ← lintegral_indicator measurableSet_Ici, ← lintegral_sub_left_eq_self _ a.1]
      exact lintegral_congr fun v => by simp [indicator_apply]
    rw [← lintegral_add_compl _ (measurableSet_Iic (a := a.1)), compl_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun t (ht : t ≤ a.1) =>
        show _ = f a t * (r a t * φ (a.1, a.1 - t, true, a.2)) +
          f a t * (1 - r a t) * φ (a.1, 0, true, a.2) by
          simp [observe, record, delay, occurred, ht]; ring,
      setLIntegral_congr_fun measurableSet_Ioi fun t (ht : a.1 < t) =>
        show _ = f a t * φ (a.1, 0, false, a.2) by
          simp [observe, record, delay, occurred, ht.not_ge, ← add_mul,
            add_tsub_cancel_of_le (hl a t)],
      setLIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) =>
        show _ = g a * (f a (a.1 - v) * (r a (a.1 - v) * φ (a.1, v, true, a.2))) by
          simp [density, hv.ne', hv]; ring,
      lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
      lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop), h3]
    simp [density, futureMass, unrecalledMass]
    ring
  · intro a
    simp [density, record, futureMass, hs]
  · intro lo hi
    refine ⟨hB lo hi, Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
    have hw := (show Measurable (branchWeight g f r false) by
      unfold branchWeight; simp; fun_prop).indicator (hb lo hi)
    have ho : Measurable fun x => φ (observe false x) :=
      hφ.comp (measurable_observe (Z := Z) false)
    unfold record
    rw [unrecalledBinLaw, lintegral_map hφ (measurable_observe false), lintegral_map hφ (by fun_prop),
      lintegral_withDensity_eq_lintegral_mul _ hw ho,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      lintegral_prod _ (by exact (hw.mul ho).aemeasurable)]
    refine lintegral_congr fun a => ?_
    simp only [Pi.mul_apply, binMass]
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioc (a.1 - hi) (min (a.1 - lo) a.1) <;>
      simp [-mem_Ioc, binSet, ht]
    simp [observe, record, delay, occurred, ht.2.trans (min_le_right _ _), branchWeight, mul_assoc]
  · intro a
    refine ⟨by simp [observation, delay, positiveRecall], ?_⟩
    rw [← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun t => ?_
    by_cases h : t ≤ a.1 <;> simp [delay, occurred, positiveRecall, indicator_apply, h, mt le_of_lt]

end
