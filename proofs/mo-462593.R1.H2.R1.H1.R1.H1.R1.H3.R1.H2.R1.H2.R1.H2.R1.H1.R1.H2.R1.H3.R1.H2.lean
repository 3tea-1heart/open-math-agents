import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1


open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

private def ReflectsBounds (A Y : Type) [SMul A Y] [MeasurableSpace Y]
    (β : ProbabilityMeasure Y) : Prop :=
  ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
    (∀ a : A, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
    ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K

private def HasMean {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]
    (β : ProbabilityMeasure Y) (η : Measure W) (F : Y → ProbabilityMeasure W) : Prop :=
  ∀ s : Set W, MeasurableSet s →
    (∫ y, (F y : Measure W).real s ∂(β : Measure Y)) = η.real s

private def Covariant {A Y W : Type} [SMul A Y] [SMul A W]
    [MeasurableSpace Y] [MeasurableSpace W]
    (β : Measure Y) (F : Y → ProbabilityMeasure W) : Prop :=
  ∀ a : A, ∀ᵐ y ∂β, (F (a • y) : Measure W) = (F y : Measure W).map (a • ·)

open scoped BoundedContinuousFunction

private def StationaryUnder {B A W : Type} [MeasurableSpace B] [MeasurableSpace W]
    [SMul A W] (i : B → A) (μ : Measure B) (η : Measure W) : Prop :=
  (μ.prod η).map (fun p : B × W => i p.1 • p.2) = η

private def HaarClass {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A]
    (μ : ProbabilityMeasure A) : Prop :=
  ∃ ξ : Measure A, ξ.IsHaarMeasure ∧ (μ : Measure A) ≪ ξ ∧ ξ ≪ (μ : Measure A)

private def PoissonModel {A Y : Type} [Group A] [MeasurableSpace A] [TopologicalSpace A]
    [MeasurableSpace Y] [MulAction A Y] (η : Measure A) (β : ProbabilityMeasure Y) : Prop :=
  let T (f : Y → ℝ) (x : A) := ∫ b, f (x • b) ∂(β : Measure Y)
  let bounded (f : Y → ℝ) := ∃ K : ℝ, ∀ b, |f b| ≤ K
  let harmonic (u : A → ℝ) := ∀ x, (∫ z, u (x * z) ∂η) = u x
  (∀ f : Y → ℝ, Measurable f → bounded f →
    ∃ u : A →ᵇ ℝ, (∀ x, T f x = u x) ∧ harmonic u) ∧
  (∀ u : A →ᵇ ℝ, harmonic u →
    ∃ f : Y → ℝ, Measurable f ∧ bounded f ∧ ∀ x, T f x = u x) ∧
  ReflectsBounds A Y β

private def FactorErgodic (L R X : Type) [Group L] [Group R] [MulAction (L × R) X]
    [MeasurableSpace X] (ρ : Measure X) : Prop :=
  letI : MulAction L X := MulAction.compHom X (MonoidHom.inl L R)
  letI : MulAction R X := MulAction.compHom X (MonoidHom.inr L R)
  ErgodicSMul L X ρ ∧ ErgodicSMul R X ρ

private def CoordinateDescent (L R X Y : Type) [Group L] [Group R]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MulAction (L × R) X] [MulAction (L × R) Y]
    (ρ : ProbabilityMeasure X) (β : ProbabilityMeasure Y) : Prop :=
    ∀ (C : Type) [MeasurableSpace C] [StandardBorelSpace C] (f : Y × X → C), Measurable f →
      ((∀ r : R, ∀ᵐ p ∂(β : Measure Y).prod (ρ : Measure X), f (((1 : L), r) • p) = f p) ∨
       (∀ l : L, ∀ᵐ p ∂(β : Measure Y).prod (ρ : Measure X), f ((l, (1 : R)) • p) = f p)) →
      ∃ c : Y → C, Measurable c ∧
        (fun p : Y × X => c p.1) =ᵐ[(β : Measure Y).prod (ρ : Measure X)] f

private theorem measurableProbabilityMap {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {f : U → V} (hf : Measurable f) :
    Measurable (fun m : ProbabilityMeasure U => m.map hf.aemeasurable) :=
  Measurable.subtype_mk ((Measure.measurable_map f hf).comp measurable_subtype_coe)

private theorem measurableSlice {Y X W : Type} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (ρ : ProbabilityMeasure X)
    {ψ : Y × X → W} (hψ : Measurable ψ) :
    Measurable (fun y => ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable) := by

  apply Measurable.subtype_mk
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  change Measurable (fun y : Y => (ρ : Measure X).map (ψ ∘ Prod.mk y) s)
  have hApply (y : Y) :
      (ρ : Measure X).map (ψ ∘ Prod.mk y) s = (ρ : Measure X) ((Prod.mk y) ⁻¹' (ψ ⁻¹' s)) :=
    (Measure.map_apply (hψ.comp (measurable_prodMk_left (x := y))) hs).trans
      (congrArg (ρ : Measure X) Set.preimage_preimage)
  simp_rw [hApply]
  exact measurable_measure_prodMk_left (hs.preimage hψ)

private theorem stationaryImage {B A X Y W : Type} [Group A]
    [MeasurableSpace B] [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace W] [MulAction A X] [MulAction A Y] [MulAction A W]
    [MeasurableSMul₂ A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A W]
    (ρ : ProbabilityMeasure X) [SMulInvariantMeasure A X (ρ : Measure X)]
    (β : ProbabilityMeasure Y) (μ : ProbabilityMeasure B)
    {i : B → A} (hi : Measurable i) (hst : StationaryUnder i (μ : Measure B) (β : Measure Y))
    {ψ : Y × X → W} (hψ : Measurable ψ)
    (hψeq : ∀ (a : A) y x, ψ (a • y, a • x) = a • ψ (y, x)) :
    StationaryUnder i (μ : Measure B) (((β : Measure Y).prod (ρ : Measure X)).map ψ) := by
  let μB := (μ : Measure B)
  let βY := (β : Measure Y)
  let ρX := (ρ : Measure X)
  let g : B × Y → Y := fun p => i p.1 • p.2
  let v : B × W → W := fun p => i p.1 • p.2
  have hg : Measurable g := (hi.comp measurable_fst).smul measurable_snd
  have hv : Measurable v := (hi.comp measurable_fst).smul measurable_snd
  change (μB.prod ((βY.prod ρX).map ψ)).map v = (βY.prod ρX).map ψ
  have h₁ : μB.prod ((βY.prod ρX).map ψ) =
      ((μB.prod (βY.prod ρX)).map (Prod.map id ψ)) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μB (βY.prod ρX) measurable_id hψ)
  rw [h₁, Measure.map_map hv (measurable_id.prodMap hψ)]
  rw [← Measure.prodAssoc_prod (μ := μB) (ν := βY) (τ := ρX),
    Measure.map_map (hv.comp (measurable_id.prodMap hψ)) MeasurableEquiv.prodAssoc.measurable]
  let k : (B × Y) × X → Y × X := fun p => (g p.1, i p.1.1 • p.2)
  have hgp : MeasurePreserving g (μB.prod βY) βY := ⟨hg, hst⟩
  have hgm : Measurable (fun p : (B × Y) × X => i p.1.1 • p.2) :=
    (hi.comp measurable_fst.fst).smul measurable_snd
  have hkp : MeasurePreserving k ((μB.prod βY).prod ρX) (βY.prod ρX) :=
    hgp.skew_product hgm (Eventually.of_forall fun p => (measurePreserving_smul (i p.1) ρX).map_eq)
  have hComp : (v ∘ Prod.map id ψ) ∘ MeasurableEquiv.prodAssoc = ψ ∘ k := by
    funext p
    exact (hψeq (i p.1.1) p.1.2 p.2).symm
  rw [hComp, ← Measure.map_map hψ hkp.measurable, hkp.map_eq]

private theorem meanSlice {Y X W : Type} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace W] (β : ProbabilityMeasure Y) (ρ : ProbabilityMeasure X)
    {ψ : Y × X → W} (hψ : Measurable ψ) :
    HasMean β (((β : Measure Y).prod (ρ : Measure X)).map ψ)
      (fun y => ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable) := by
  intro s hs
  let S := ψ ⁻¹' s
  have hS : MeasurableSet S := hs.preimage hψ
  let f := S.indicator (fun _ : Y × X => (1 : ℝ))
  have hf : Integrable f ((β : Measure Y).prod (ρ : Measure X)) :=
    Integrable.indicator (integrable_const _) hS
  calc
    _ = ∫ y, ∫ x, f (y, x) ∂(ρ : Measure X) ∂(β : Measure Y) := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      let g : X → W := fun x => ψ (y, x)
      have hg : Measurable g := hψ.comp (measurable_prodMk_left (x := y))
      change ((ρ : Measure X).map g).real s =
        ∫ x, (g ⁻¹' s).indicator (fun _ : X => (1 : ℝ)) x ∂(ρ : Measure X)
      refine Eq.trans ?_ (integral_indicator_one (μ := (ρ : Measure X)) (hs.preimage hg)).symm
      change ((ρ : Measure X).map g s).toReal = ((ρ : Measure X) (g ⁻¹' s)).toReal
      rw [Measure.map_apply hg hs]
    _ = ∫ p, f p ∂(β : Measure Y).prod (ρ : Measure X) := (integral_prod f hf).symm
    _ = ((β : Measure Y).prod (ρ : Measure X)).real S := integral_indicator_one hS
    _ = _ := by
      change (((β : Measure Y).prod (ρ : Measure X)) (ψ ⁻¹' s)).toReal =
        (Measure.map ψ ((β : Measure Y).prod (ρ : Measure X)) s).toReal
      rw [Measure.map_apply hψ hs]
-- Relative measure preservation over the two coordinate invariant factors.
-- This is the conditional-law form of Proposition 5.9 in Houdayer's notes.
def H1 : Prop :=
  ∀ (L R W : Type) [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [MeasurableSpace W] [StandardBorelSpace W] [MulAction (L × R) W]
    [MeasurableSMul₂ (L × R) W]
    (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R) (η : ProbabilityMeasure W),
    HaarClass μ → HaarClass ν →
    StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (η : Measure W) →
    StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (η : Measure W) →
    (∀ a : L × R, Measure.QuasiMeasurePreserving (a • ·) (η : Measure W) (η : Measure W)) →
    ∃ (C₁ C₂ : Type) (m₁ : MeasurableSpace C₁) (m₂ : MeasurableSpace C₂),
      letI := m₁
      letI := m₂
      StandardBorelSpace C₁ ∧ StandardBorelSpace C₂ ∧
      ∃ (q₁ : W → C₁) (q₂ : W → C₂) (κ : C₁ × C₂ → ProbabilityMeasure W),
        Measurable q₁ ∧ Measurable q₂ ∧ Measurable κ ∧
        (∀ r : R, ∀ᵐ w ∂(η : Measure W), q₁ (((1 : L), r) • w) = q₁ w) ∧
        (∀ l : L, ∀ᵐ w ∂(η : Measure W), q₂ ((l, (1 : R)) • w) = q₂ w) ∧
        HasMean η (η : Measure W) (fun w => κ (q₁ w, q₂ w)) ∧
        Covariant (A := L × R) (η : Measure W) (fun w => κ (q₁ w, q₂ w))

-- On the product Poisson boundary times a factorwise ergodic pmp action,
-- coordinate invariant observables descend to the boundary.
-- Use Corollaries 5.10 and 3.29 in Houdayer's notes.
def H2 : Prop :=
  ∀ (L R X Y : Type) [Group L] [Group R]
    [TopologicalSpace L] [TopologicalSpace R] [IsTopologicalGroup L] [IsTopologicalGroup R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] [SecondCountableTopology L]
    [SecondCountableTopology R] [T2Space L] [T2Space R]
    [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MulAction (L × R) X] [MulAction (L × R) Y]
    [MeasurableSMul₂ (L × R) X] [MeasurableSMul₂ (L × R) Y]
    (ρ : ProbabilityMeasure X) (β : ProbabilityMeasure Y),
    SMulInvariantMeasure (L × R) X (ρ : Measure X) →
    FactorErgodic L R X (ρ : Measure X) →
    ∀ (μ : ProbabilityMeasure L) (ν : ProbabilityMeasure R),
    HaarClass μ → HaarClass ν →
    (∀ p : L × R, Measure.QuasiMeasurePreserving (p • ·) (β : Measure Y) (β : Measure Y)) →
    PoissonModel ((μ : Measure L).prod (ν : Measure R)) β →
    StationaryUnder id ((μ : Measure L).prod (ν : Measure R)) (β : Measure Y) →
    StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (β : Measure Y) ∧
    StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (β : Measure Y) ∧
    CoordinateDescent L R X Y ρ β
def H3 : Prop :=
  ∀ (A Y W : Type) [Group A] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace W]
    [MeasurableSpace.CountablyGenerated W] [MulAction A Y] [MulAction A W]
    [MeasurableSMul₂ A Y] [MeasurableSMul₂ A W]
    (β : ProbabilityMeasure Y) (η : Measure W)
    (F D : Y → ProbabilityMeasure W), ReflectsBounds A Y β →
    Measurable F → Measurable D → HasMean β η F → HasMean β η D →
    Covariant (A := A) (β : Measure Y) F → Covariant (A := A) (β : Measure Y) D →
    F =ᵐ[(β : Measure Y)] D

theorem main : H1 → H2 → H3 → OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 L R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    X Y W _ _ _ _ _ _ _ _ _ _ _ _ ρ β hρ hErg μ ν hμ hν hNS hModel hStat
    π hπ _hπEq ψ hψ hψπ hψEq
  let A := L × R
  let μYX := (β : Measure Y).prod (ρ : Measure X)
  let η : ProbabilityMeasure W :=
    ProbabilityMeasure.map ⟨μYX, inferInstance⟩ hψ.aemeasurable
  letI : SMulInvariantMeasure A X (ρ : Measure X) := hρ
  have hη : (η : Measure W) = μYX.map ψ := rfl
  have hQΨ : Measure.QuasiMeasurePreserving ψ μYX (η : Measure W) :=
    ⟨hψ, by rw [hη]⟩
  have hQ (a : A) : Measure.QuasiMeasurePreserving (a • · : Y × X → Y × X) μYX μYX := by
    have hY : Measurable (a • · : Y → Y) := measurable_const_smul a
    have hX : Measurable (a • · : X → X) := measurable_const_smul a
    refine ⟨hY.prodMap hX, ?_⟩
    change μYX.map (Prod.map (a • · : Y → Y) (a • · : X → X)) ≪ μYX
    rw [show μYX = (β : Measure Y).prod (ρ : Measure X) from rfl,
      ← Measure.map_prod_map _ _ hY hX, (measurePreserving_smul a (ρ : Measure X)).map_eq]
    exact (hNS a).absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
  have hNSη (a : A) :
      Measure.QuasiMeasurePreserving (a • · : W → W) (η : Measure W) η := by
    have hqa := hQΨ.comp (hQ a)
    have heq : ψ ∘ (a • · : Y × X → Y × X) = (a • · : W → W) ∘ ψ := by
      funext p
      exact hψEq a p.1 p.2
    rw [heq] at hqa
    refine ⟨measurable_const_smul a, ?_⟩
    rw [hη, Measure.map_map (measurable_const_smul a) hψ, ← hη]
    exact hqa.absolutelyContinuous
  obtain ⟨hL, hR, hDesc⟩ := h2 L R X Y ρ β hρ hErg μ ν hμ hν hNS hModel hStat
  have hηL : StationaryUnder (fun l : L => (l, (1 : R))) (μ : Measure L) (η : Measure W) :=
    stationaryImage ρ β μ (measurable_id.prodMk measurable_const) hL hψ hψEq
  have hηR : StationaryUnder (fun r : R => ((1 : L), r)) (ν : Measure R) (η : Measure W) :=
    stationaryImage ρ β ν (measurable_const.prodMk measurable_id) hR hψ hψEq
  obtain ⟨C₁, C₂, m₁, m₂, sb₁, sb₂, q₁, q₂, κ, hq₁, hq₂, hκ, hi₁, hi₂, hMean, hCov⟩ :=
    h1 L R W μ ν η hμ hν hηL hηR hNSη
  letI := m₁
  letI := m₂
  letI := sb₁
  letI := sb₂
  obtain ⟨c₁, hc₁, hC₁⟩ := hDesc C₁ (q₁ ∘ ψ) (hq₁.comp hψ) (Or.inl fun r => by
    filter_upwards [hQΨ.ae (hi₁ r)] with p hp
    change q₁ (ψ (((1 : L), r) • p.1, (1, r) • p.2)) = q₁ (ψ p)
    rw [hψEq]
    exact hp)
  obtain ⟨c₂, hc₂, hC₂⟩ := hDesc C₂ (q₂ ∘ ψ) (hq₂.comp hψ) (Or.inr fun l => by
    filter_upwards [hQΨ.ae (hi₂ l)] with p hp
    change q₂ (ψ ((l, (1 : R)) • p.1, (l, 1) • p.2)) = q₂ (ψ p)
    rw [hψEq]
    exact hp)
  let e : W → ProbabilityMeasure W := fun w => κ (q₁ w, q₂ w)
  let d : Y → ProbabilityMeasure W := fun y => κ (c₁ y, c₂ y)
  have he : Measurable e := hκ.comp (hq₁.prodMk hq₂)
  have hd : Measurable d := hκ.comp (hc₁.prodMk hc₂)
  have hdψ : ∀ᵐ p ∂μYX, d p.1 = e (ψ p) := by
    filter_upwards [hC₁, hC₂] with p hp₁ hp₂
    change c₁ p.1 = q₁ (ψ p) at hp₁
    change c₂ p.1 = q₂ (ψ p) at hp₂
    simp only [d, e, hp₁, hp₂]
  have hMeand : HasMean β (η : Measure W) d := by
    intro s hs
    have hRe : Measurable (fun w => (e w : Measure W).real s) :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp he)).ennreal_toReal
    have hM := hMean s hs
    change (∫ w, (e w : Measure W).real s ∂(η : Measure W)) = _ at hM
    rw [hη, integral_map hψ.aemeasurable hRe.aestronglyMeasurable] at hM
    rw [hη, ← hM]
    have hAE : (fun p : Y × X => (e (ψ p) : Measure W).real s) =ᵐ[μYX]
        fun p => (d p.1 : Measure W).real s :=
      hdψ.mono fun _ hp => congrArg (fun m : ProbabilityMeasure W => (m : Measure W).real s) hp.symm
    rw [integral_congr_ae hAE]
    have hdRe : Measurable (fun y => (d y : Measure W).real s) :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hd)).ennreal_toReal
    have hf := measurePreserving_fst (μ := (β : Measure Y)) (ν := (ρ : Measure X))
    have hI := integral_map (μ := μYX) hf.measurable.aemeasurable hdRe.aestronglyMeasurable
    rw [hf.map_eq] at hI
    exact hI
  have hCovd : Covariant (A := A) (β : Measure Y) d := by
    intro a
    have hOver : ∀ᵐ p ∂μYX,
        (d (a • p.1) : Measure W) = (d p.1 : Measure W).map (a • ·) := by
      filter_upwards [hdψ, (hQ a).ae hdψ, hQΨ.ae (hCov a)] with p hp hpa hCa
      change d (a • p.1) = e (ψ (a • p.1, a • p.2)) at hpa
      rw [hpa, hp, hψEq]
      exact hCa
    exact (Measure.ae_ae_of_ae_prod hOver).mono fun _ hy => hy.exists.choose_spec
  let F : Y → ProbabilityMeasure W := fun y =>
    ρ.map (hψ.comp (measurable_prodMk_left (x := y))).aemeasurable
  have hF : Measurable F := measurableSlice ρ hψ
  have hMeanF : HasMean β (η : Measure W) F := meanSlice β ρ hψ
  have hCovF : Covariant (A := A) (β : Measure Y) F := by
    intro a
    refine Eventually.of_forall fun y => ?_
    let f (y : Y) (x : X) := ψ (y, x)
    have hf (y : Y) : Measurable (f y) := hψ.comp measurable_prodMk_left
    change (ρ : Measure X).map (f (a • y)) =
      ((ρ : Measure X).map (f y)).map (a • ·)
    rw [Measure.map_map (measurable_const_smul a) (hf y)]
    have heq : (a • · : W → W) ∘ f y = f (a • y) ∘ (a • · : X → X) := by
      funext x
      exact (hψEq a y x).symm
    rw [heq, ← Measure.map_map (hf (a • y)) (measurable_const_smul a),
      (measurePreserving_smul a (ρ : Measure X)).map_eq]
  have hdF : d =ᵐ[(β : Measure Y)] F :=
    h3 A Y W β η d F hModel.2.2 hd hF hMeand hMeanF hCovd hCovF
  let j : W → X × W := fun w => (π w, w)
  have hj : Measurable j := hπ.prodMk measurable_id
  let enc : W → ProbabilityMeasure (X × W) := fun w => (e w).map hj.aemeasurable
  refine ⟨enc, (measurableProbabilityMap hj).comp he, ?_⟩
  have hSupport : ∀ᵐ p ∂μYX, e (ψ p) = F p.1 := by
    filter_upwards [hdψ, Measure.quasiMeasurePreserving_fst.ae hdF] with p hp hp'
    exact hp.symm.trans hp'
  have hSwapped := (Measure.measurePreserving_swap (μ := (ρ : Measure X))
    (ν := (β : Measure Y))).quasiMeasurePreserving.ae hSupport
  filter_upwards [hSwapped] with p hp
  apply Subtype.ext
  change (e (ψ (p.2, p.1)) : Measure W).map j =
    (ρ : Measure X).map (fun x => (x, ψ (p.2, x)))
  change e (ψ (p.2, p.1)) = F p.2 at hp
  rw [hp]
  change ((ρ : Measure X).map (fun x => ψ (p.2, x))).map j = _
  have hSlice : Measurable (fun x : X => ψ (p.2, x)) :=
    hψ.comp (measurable_prodMk_left (x := p.2))
  rw [Measure.map_map hj hSlice]
  congr 1
  funext x
  exact Prod.ext (hψπ p.2 x) rfl

end

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1


open MeasureTheory Set Filter

-- A stationary coupling with a conditional mean identity is supported
-- on equality. Truncated affine tests avoid a second moment assumption.
theorem ae_eq_of_same_law_of_setIntegral_preimage {Ω : Type} [MeasurableSpace Ω]
    (τ : Measure Ω) [IsFiniteMeasure τ] {u v : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hui : Integrable u τ) (hvi : Integrable v τ)
    (hlaw : τ.map u = τ.map v)
    (hcond : ∀ s : Set ℝ, MeasurableSet s →
      (∫ z in v ⁻¹' s, u z ∂τ) = ∫ z in v ⁻¹' s, v z ∂τ) :
    u =ᵐ[τ] v := by
  have hCut (q : ℚ) : ∀ᵐ z ∂τ,
      max (u z - (q : ℝ)) 0 = (v ⁻¹' Ioi (q : ℝ)).indicator (fun w => u w - q) z := by
    let c : ℝ := q
    let S := v ⁻¹' Ioi c
    have hS : MeasurableSet S := hv measurableSet_Ioi
    let g : ℝ → ℝ := fun x => max (x - c) 0
    have hg : Measurable g := (measurable_id.sub measurable_const).max measurable_const
    have hgu : Integrable (g ∘ u) τ :=
      (hui.sub (integrable_const c)).mono (hg.comp hu).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          change ‖max (u z - c) 0‖ ≤ ‖u z - c‖
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
          exact max_le (le_abs_self _) (abs_nonneg _))
    have hgmap : (∫ z, (g ∘ u) z ∂τ) = ∫ z, (g ∘ v) z ∂τ := by
      change (∫ z, g (u z) ∂τ) = ∫ z, g (v z) ∂τ
      rw [← integral_map hu.aemeasurable hg.aestronglyMeasurable, hlaw,
        integral_map hv.aemeasurable hg.aestronglyMeasurable]
    have heq : g ∘ v = S.indicator (fun z => v z - c) := by
      funext z
      by_cases hz : z ∈ S
      · have hz' : c < v z := hz
        simp only [Function.comp_apply, g, indicator_of_mem hz, max_eq_left (sub_nonneg.mpr hz'.le)]
      · have hz' : ¬c < v z := hz
        simp only [Function.comp_apply, g, indicator_of_notMem hz,
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hz'))]
    have hEval : (∫ z, S.indicator (fun w => u w - c) z ∂τ) = ∫ z, (g ∘ u) z ∂τ := by
      rw [hgmap, heq, integral_indicator hS, integral_indicator hS,
        integral_sub hui.integrableOn (integrable_const c).integrableOn,
        integral_sub hvi.integrableOn (integrable_const c).integrableOn, hcond _ measurableSet_Ioi]
    let err : Ω → ℝ := fun z => (g ∘ u) z - S.indicator (fun w => u w - c) z
    have herr : Integrable err τ := hgu.sub ((hui.sub (integrable_const c)).indicator hS)
    have herr0 : 0 ≤ err := by
      intro z
      by_cases hz : z ∈ S
      · exact sub_nonneg.mpr (by simp only [Function.comp_apply, indicator_of_mem hz, g, le_max_left])
      · exact sub_nonneg.mpr (by simp only [Function.comp_apply, indicator_of_notMem hz, g, le_max_right])
    have hZero : ∫ z, err z ∂τ = 0 := by
      exact (integral_sub hgu ((hui.sub (integrable_const c)).indicator hS)).trans
        (sub_eq_zero.mpr hEval.symm)
    have hae := (integral_eq_zero_iff_of_nonneg herr0 herr).mp hZero
    filter_upwards [hae] with z hz
    exact sub_eq_zero.mp hz
  filter_upwards [ae_all_iff.2 hCut] with z hz
  rcases lt_trichotomy (u z) (v z) with h | h | h
  · obtain ⟨q, huq, hqv⟩ := exists_rat_btwn h
    have hmem : z ∈ v ⁻¹' Ioi (q : ℝ) := hqv
    have hq := hz q
    rw [indicator_of_mem hmem, max_eq_right (sub_nonpos.mpr huq.le)] at hq
    linarith
  · exact h
  · obtain ⟨q, hvq, hqu⟩ := exists_rat_btwn h
    have hmem : z ∉ v ⁻¹' Ioi (q : ℝ) := not_lt_of_ge hvq.le
    have hq := hz q
    rw [indicator_of_notMem hmem, max_eq_left (sub_nonneg.mpr hqu.le)] at hq
    linarith

-- For two stationary laws, the density is invariant for almost every random step.
theorem stationary_rnDeriv_ae {G W : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableSpace W] [MeasurableSMul₂ G W]
    (μ : Measure G) [IsProbabilityMeasure μ] (η ξ : Measure W)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] (hξ : ξ ≪ η)
    (hηstat : (μ.prod η).map (fun p : G × W => p.1 • p.2) = η)
    (hξstat : (μ.prod ξ).map (fun p : G × W => p.1 • p.2) = ξ) :
    ∀ᵐ g ∂μ, ∀ᵐ w ∂η, ξ.rnDeriv η (g • w) = ξ.rnDeriv η w := by
  let h : G × W → W := fun p => p.1 • p.2
  have hh : Measurable h := measurable_fst.smul measurable_snd
  let τ := μ.prod η
  let τ' := μ.prod ξ
  let f : W → ℝ := fun w => (ξ.rnDeriv η w).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let u : G × W → ℝ := f ∘ Prod.snd
  let v : G × W → ℝ := f ∘ h
  have hu : Measurable u := hf.comp measurable_snd
  have hv : Measurable v := hf.comp hh
  have hSnd : MeasurePreserving Prod.snd τ η := measurePreserving_snd
  have hAct : MeasurePreserving h τ η := ⟨hh, hηstat⟩
  have hAct' : MeasurePreserving h τ' ξ := ⟨hh, hξstat⟩
  have hfi : Integrable f η := by
    simpa only [mul_one] using
      (integrable_toReal_rnDeriv_mul_iff hξ (f := (fun _ : W => (1 : ℝ)))).2 (integrable_const 1)
  have hui : Integrable u τ := hSnd.integrable_comp_of_integrable hfi
  have hvi : Integrable v τ := hAct.integrable_comp_of_integrable hfi
  have hLaw : τ.map u = τ.map v := by
    change τ.map (f ∘ Prod.snd) = τ.map (f ∘ h)
    rw [← Measure.map_map hf measurable_snd, ← Measure.map_map hf hh,
      hSnd.map_eq, hAct.map_eq]
  have hτ' : τ' = τ.withDensity (fun p => ξ.rnDeriv η p.2) := by
    change μ.prod ξ = _
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq ξ η hξ]
    exact prod_withDensity_right (Measure.measurable_rnDeriv _ _)
  have hτ'ac : τ' ≪ τ := by rw [hτ']; exact withDensity_absolutelyContinuous _ _
  have huDensity : (fun p => (τ'.rnDeriv τ p).toReal) =ᵐ[τ] u := by
    rw [hτ']
    exact (Measure.rnDeriv_withDensity τ ((Measure.measurable_rnDeriv ξ η).comp measurable_snd)).mono
      fun p hp => congrArg ENNReal.toReal hp
  have hMom (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ p in v ⁻¹' s, u p ∂τ) = ∫ p in v ⁻¹' s, v p ∂τ := by
    let D := f ⁻¹' s
    have hD : MeasurableSet D := hf hs
    have hs' : MeasurableSet (v ⁻¹' s) := hv hs
    have hξD :
        (∫ p in v ⁻¹' s, u p ∂τ) = ξ.real D := by
      calc
        _ = ∫ p in v ⁻¹' s, (τ'.rnDeriv τ p).toReal * (1 : ℝ) ∂τ := by
          simp only [mul_one]
          exact setIntegral_congr_ae hs' (huDensity.symm.mono fun _ hp _ => hp)
        _ = ∫ _p in v ⁻¹' s, (1 : ℝ) ∂τ' := setIntegral_toReal_rnDeriv_mul hτ'ac hs'
        _ = _ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]
          change (τ' (h ⁻¹' D)).toReal = (ξ D).toReal
          rw [← Measure.map_apply hh hD, hAct'.map_eq]
    have hηD :
        (∫ p in v ⁻¹' s, v p ∂τ) = ξ.real D := by
      rw [← integral_indicator hs']
      have hd : D.indicator f ∘ h = (v ⁻¹' s).indicator v := by
        funext p
        change D.indicator f (h p) = (h ⁻¹' D).indicator (f ∘ h) p
        by_cases hp : h p ∈ D
        · exact (indicator_of_mem hp f).trans
            (indicator_of_mem (show p ∈ h ⁻¹' D from hp) (f ∘ h)).symm
        · exact (indicator_of_notMem hp f).trans
            (indicator_of_notMem (show p ∉ h ⁻¹' D from hp) (f ∘ h)).symm
      rw [← hd]
      have hi := integral_map (μ := τ) hh.aemeasurable (hf.indicator hD).aestronglyMeasurable
      rw [hAct.map_eq] at hi
      change ∫ p, (D.indicator f) (h p) ∂τ = _
      rw [← hi, integral_indicator hD]
      have hD' := setIntegral_toReal_rnDeriv_mul (f := (fun _ : W => (1 : ℝ))) hξ hD
      simpa only [Pi.one_apply, mul_one, setIntegral_const, smul_eq_mul] using hD'
    exact hξD.trans hηD.symm
  have huv := ae_eq_of_same_law_of_setIntegral_preimage τ hu hv hui hvi hLaw hMom
  have hFinite : ∀ᵐ w ∂η, ξ.rnDeriv η w ≠ ⊤ := Measure.rnDeriv_ne_top ξ η
  have hJoint : ∀ᵐ p ∂τ, ξ.rnDeriv η (h p) = ξ.rnDeriv η p.2 := by
    filter_upwards [huv, hAct.quasiMeasurePreserving.ae hFinite,
      hSnd.quasiMeasurePreserving.ae hFinite] with p hp h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' h1 h2).mp hp.symm
  exact Measure.ae_ae_of_ae_prod hJoint

-- An almost-everywhere invariant observable for almost every Haar step
-- is invariant for each step, with an exceptional set depending on that step.
theorem invariance_of_haar_ae {G W U : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace W]
    (μ ζ : Measure G) (η : Measure W) [Measure.IsMulLeftInvariant ζ] [NeZero ζ] (hζ : ζ ≪ μ)
    (hNS : ∀ g : G, Measure.QuasiMeasurePreserving (g • ·) η η)
    (f : W → U) (hAE : ∀ᵐ g ∂μ, ∀ᵐ w ∂η, f (g • w) = f w) :
    ∀ g : G, ∀ᵐ w ∂η, f (g • w) = f w := by
  intro g
  have hHaar : ∀ᵐ z ∂ζ, ∀ᵐ w ∂η, f (z • w) = f w := hζ.ae_le hAE
  have hPair : ∀ᵐ z ∂ζ, (∀ᵐ w ∂η, f (z • w) = f w) ∧
      (∀ᵐ w ∂η, f ((g * z) • w) = f w) :=
    hHaar.and ((measurePreserving_mul_left ζ g).quasiMeasurePreserving.ae hHaar)
  obtain ⟨z, hz, hgz⟩ := hPair.exists
  have hz' := (hNS z⁻¹).ae hz
  have hgz' := (hNS z⁻¹).ae hgz
  filter_upwards [hz', hgz'] with w hw₁ hw₂
  change f (z • (z⁻¹ • w)) = f (z⁻¹ • w) at hw₁
  change f ((g * z) • (z⁻¹ • w)) = f (z⁻¹ • w) at hw₂
  simp only [smul_inv_smul] at hw₁
  rw [← mul_smul, mul_inv_cancel_right] at hw₂
  exact hw₂.trans hw₁.symm

-- A commuting translate of a stationary law is stationary for the same walk.
theorem stationary_commuting_map {G W : Type} [Group G] [MulAction G W]
    [MeasurableSpace G] [MeasurableSpace W] [MeasurableSMul₂ G W]
    (μ : Measure G) [IsProbabilityMeasure μ] (η : Measure W) [IsProbabilityMeasure η]
    {t : W → W} (ht : Measurable t) (hcomm : ∀ (g : G) w, t (g • w) = g • t w)
    (hstat : (μ.prod η).map (fun p : G × W => p.1 • p.2) = η) :
    (μ.prod (η.map t)).map (fun p : G × W => p.1 • p.2) = η.map t := by
  let h : G × W → W := fun p => p.1 • p.2
  have hh : Measurable h := measurable_fst.smul measurable_snd
  have hprod : μ.prod (η.map t) = (μ.prod η).map (Prod.map id t) := by
    simpa only [Measure.map_id] using (Measure.map_prod_map μ η measurable_id ht)
  have hcomp : h ∘ Prod.map id t = t ∘ h := by
    funext p
    exact (hcomm p.1 p.2).symm
  change (μ.prod (η.map t)).map h = η.map t
  rw [hprod, Measure.map_map hh (measurable_id.prodMap ht), hcomp,
    ← Measure.map_map ht hh, hstat]

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

private theorem map_withDensity_observable {W C : Type} [MeasurableSpace W] [MeasurableSpace C]
    (η : Measure W) {q : W → C} (hq : Measurable q)
    {d : C → ℝ≥0∞} (hd : Measurable d) :
    (η.withDensity (d ∘ q)).map q = (η.map q).withDensity d := by
  ext s hs
  rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs),
    withDensity_apply _ hs, setLIntegral_map hs hd hq]
  rfl

private theorem compProd_withDensity_base {W C : Type} [MeasurableSpace W] [MeasurableSpace C]
    (μ : Measure C) [IsFiniteMeasure μ] (d : C → ℝ≥0∞) (hd : Measurable d)
    [IsFiniteMeasure (μ.withDensity d)] (K : Kernel C W) [IsMarkovKernel K] :
    (μ.withDensity d) ⊗ₘ K = (μ ⊗ₘ K).withDensity (d ∘ Prod.fst) := by
  refine Measure.ext_prod ?_
  intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
    Measure.setLIntegral_compProd (hd.comp measurable_fst) hs ht,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hd (K.measurable_coe ht) hs]
  refine lintegral_congr fun c => ?_
  change d c * (K c) t = ∫⁻ _ : W in t, d c ∂K c
  rw [lintegral_const, Measure.restrict_apply_univ]

set_option maxHeartbeats 1000000 in
theorem condDistrib_withDensity_observable {W C : Type} [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] [MeasurableSpace C]
    (η : Measure W) [IsFiniteMeasure η] {ξ : Measure W} [IsFiniteMeasure ξ]
    {q : W → C} (hq : Measurable q)
    {d : C → ℝ≥0∞} (hd : Measurable d) (hξ : ξ = η.withDensity (d ∘ q)) :
    condDistrib id q ξ =ᵐ[ξ.map q] condDistrib id q η := by
  have hqξ : ξ.map q = (η.map q).withDensity d :=
    hξ.symm ▸ map_withDensity_observable η hq hd
  have hFinite : IsFiniteMeasure ((η.map q).withDensity d) := hqξ ▸ inferInstanceAs (IsFiniteMeasure (ξ.map q))
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hq measurable_id ?_
  let v : W → C × W := fun w => (q w, w)
  have hv : Measurable v := hq.prodMk measurable_id
  change ξ.map v = ξ.map q ⊗ₘ condDistrib id q η
  have hvξ : ξ.map v = (η.map v).withDensity (d ∘ Prod.fst) := by
    rw [hξ]
    exact map_withDensity_observable η hv (hd.comp measurable_fst)
  have hdis : η.map v = (η.map q) ⊗ₘ condDistrib id q η :=
    (compProd_map_condDistrib (μ := η) (X := q)
      (Y := id) measurable_id.aemeasurable).symm
  rw [hvξ, hqξ, compProd_withDensity_base _ _ hd, hdis]

-- A change of observation with an almost everywhere measurable inverse
-- preserves the conditional law, evaluated at the corresponding observation.
set_option maxHeartbeats 1000000 in
theorem condDistrib_changeIndex_ae {W C D : Type}
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace C] [StandardBorelSpace C] [MeasurableSpace D]
    (η : Measure W) [IsFiniteMeasure η] {q : W → C} (hq : Measurable q)
    {s : C → D} (hs : Measurable s) {t : D → C} (ht : Measurable t)
    (hinv : ∀ᵐ c ∂η.map q, t (s c) = c) :
    condDistrib id (s ∘ q) η =ᵐ[η.map (s ∘ q)]
      (condDistrib id q η).comap t ht := by
  let κ := condDistrib id q η
  let μ := η.map q
  let K := κ.comap t ht
  have h := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := η) (hs.comp hq) measurable_id (κ := K)
  apply h
  have hp : Measurable (fun w : W => (q w, w)) := hq.prodMk measurable_id
  have hsprod : Measurable (Prod.map s (id : W → W)) := hs.prodMap measurable_id
  have hdist : η.map (fun w => (q w, w)) = μ ⊗ₘ κ := by
    exact (compProd_map_condDistrib (μ := η) (X := q)
      (Y := id) measurable_id.aemeasurable).symm
  calc
    η.map (fun w => ((s ∘ q) w, id w)) =
        (η.map (fun w => (q w, w))).map (Prod.map s id) :=
      (Measure.map_map hsprod hp).symm
    _ = (μ ⊗ₘ κ).map (Prod.map s id) := by rw [hdist]
    _ = (μ.map s) ⊗ₘ K := by
      refine Measure.ext_prod ?_
      intro U V hU hV
      rw [Measure.map_apply hsprod (hU.prod hV), Set.preimage_prod_map_prod, Set.preimage_id_eq]
      change (μ ⊗ₘ κ) ((s ⁻¹' U) ×ˢ V) = ((μ.map s) ⊗ₘ K) (U ×ˢ V)
      rw [Measure.compProd_apply_prod (hs hU) hV,
        Measure.compProd_apply_prod hU hV, setLIntegral_map hU (K.measurable_coe hV) hs]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hinv] with c hc
      change κ c V = κ (t (s c)) V
      rw [hc]
    _ = η.map (s ∘ q) ⊗ₘ K := by rw [Measure.map_map hs hq]

set_option maxHeartbeats 1000000 in
theorem condDistrib_covariance_of_density {W C : Type}
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace C] [StandardBorelSpace C]
    (η : Measure W) [IsFiniteMeasure η] {q : W → C} (hq : Measurable q)
    {a : W → W} (ha : Measurable a)
    {s t : C → C} (hs : Measurable s) (ht : Measurable t)
    (hobs : q ∘ a =ᵐ[η] s ∘ q)
    (hinv : ∀ᵐ c ∂η.map q, t (s c) = c)
    {d : C → ℝ≥0∞} (hd : Measurable d)
    (hdens : η.map a = η.withDensity (d ∘ q)) :
    ∀ᵐ w ∂η, condDistrib id q η (q (a w)) = (condDistrib id q η (q w)).map a := by
  let κ := condDistrib id q η
  have hrw : (η.map a).map q = η.map (q ∘ a) := Measure.map_map hq ha
  have hKeep := condDistrib_withDensity_observable η hq hd hdens
  rw [hrw] at hKeep
  have hMap := condDistrib_map (X := q) (Y := id) hq.aemeasurable
    measurable_id.aemeasurable (ν := η) ha.aemeasurable
  have hMap' : condDistrib id q (η.map a) =ᵐ[η.map (q ∘ a)] condDistrib a (q ∘ a) η := hMap
  have hPush' : condDistrib a (q ∘ a) η =ᵐ[η.map (q ∘ a)]
      (condDistrib id (q ∘ a) η).map a :=
    condDistrib_comp (q ∘ a) (Y := id) (μ := η) (mβ := ‹MeasurableSpace C›)
      measurable_id.aemeasurable ha
  have hChanged := condDistrib_changeIndex_ae η hq hs ht hinv
  rw [← Measure.map_congr hobs, ← condDistrib_congr_right hobs (Y := id)] at hChanged
  have hAll := (hKeep.symm.trans (hMap'.trans hPush'))
  have hAE := ae_of_ae_map (hq.comp ha).aemeasurable hAll
  have hLabel := ae_of_ae_map (hq.comp ha).aemeasurable hChanged
  have hInv := ae_of_ae_map hq.aemeasurable hinv
  filter_upwards [hAE, hLabel, hInv, hobs] with w hw hlabel hinv' hobs'
  change q (a w) = s (q w) at hobs'
  change t (s (q w)) = q w at hinv'
  change condDistrib id (q ∘ a) η (q (a w)) = κ (t (q (a w))) at hlabel
  have hlabel' : condDistrib id (q ∘ a) η (q (a w)) = κ (q w) :=
    hlabel.trans (congrArg κ ((congrArg t hobs').trans hinv'))
  rw [Kernel.map_apply _ ha] at hw
  change κ (q (a w)) = Measure.map a (condDistrib id (q ∘ a) η (q (a w))) at hw
  rw [hlabel'] at hw
  exact hw

open scoped Topology

-- A family of integrable functions on a countably generated finite measure
-- space has a countable subfamily that generates every member modulo null sets.
theorem countable_observable_family {W I : Type} [MeasurableSpace W] [StandardBorelSpace W]
    (η : Measure W) [IsFiniteMeasure η] (f : I → W → ℝ)
    (hf : ∀ i, Measurable (f i)) (hfI : ∀ i, Integrable (f i) η) :
    ∃ (J : Type) (_ : Countable J) (k : J → I),
      Measurable (fun w j => f (k j) w) ∧
      ∀ i, ∃ s : (J → ℝ) → ℝ, Measurable s ∧
        ∀ᵐ w ∂η, f i w = s (fun j => f (k j) w) := by
  classical
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  letI : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let m (i : I) : MemLp (f i) 1 η := memLp_one_iff_integrable.mpr (hfI i)
  let U (i : I) : Lp ℝ 1 η := (m i).toLp (f i)
  let S := Set.range U
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense S
  let J := T
  letI : Countable J := hTc.to_subtype
  let k (j : J) : I := j.1.2.choose
  have hk (j : J) : U (k j) = j.1.1 := j.1.2.choose_spec
  refine ⟨J, inferInstance, k, measurable_pi_lambda _ (fun j => hf (k j)), ?_⟩
  intro i
  let x : S := ⟨U i, Set.mem_range_self i⟩
  obtain ⟨z, hzT, hz⟩ := mem_closure_iff_seq_limit.mp (hTd x)
  let seq (n : ℕ) : J := ⟨z n, hzT n⟩
  have hConv : Tendsto (fun n => U (k (seq n))) atTop (𝓝 (U i)) := by
    simp only [hk]
    change Tendsto (Subtype.val ∘ z) atTop (𝓝 x.val)
    exact ((continuous_subtype_val : Continuous (Subtype.val : S → Lp ℝ 1 η)).tendsto x).comp hz
  obtain ⟨ns, _hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hConv).exists_seq_tendsto_ae
  let s (r : J → ℝ) := Filter.limsup (fun n => r (seq (ns n))) atTop
  have hs : Measurable s := Measurable.limsup fun n => measurable_pi_apply (seq (ns n))
  refine ⟨s, hs, ?_⟩
  have hAll := ae_all_iff.2
    (fun n => (m (k (seq (ns n)))).coeFn_toLp)
  filter_upwards [hlim, (m i).coeFn_toLp, hAll] with w hw hwi hwAll
  change Tendsto (fun n => U (k (seq (ns n))) w) atTop (𝓝 (U i w)) at hw
  have hwi' : U i w = f i w := hwi
  have heq : (fun n => U (k (seq (ns n))) w) = fun n => f (k (seq (ns n))) w :=
    funext fun n => hwAll n
  rw [heq, hwi'] at hw
  exact hw.limsup_eq.symm

noncomputable def jacobian {A W : Type} [SMul A W] [MeasurableSpace W]
    (η : Measure W) (a : A) (w : W) : ℝ :=
  ((η.map (a • ·)).rnDeriv η w).toReal

private theorem translate_mul {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) (a b : A) :
    (η.map (b • ·)).map (a • ·) = η.map ((a * b) • ·) := by
  rw [Measure.map_map (measurable_const_smul a) (measurable_const_smul b)]
  simp only [Function.comp_def, mul_smul]

theorem jacobian_cocycle {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a b : A) :
    ∀ᵐ w ∂η, jacobian η (a * b) w =
      jacobian η b (a⁻¹ • w) * jacobian η a w := by
  have hEmb : MeasurableEmbedding (a • · : W → W) := measurableEmbedding_const_smul a
  have hAC : η.map ((a * b) • ·) ≪ η.map (a • ·) := by
    rw [← translate_mul η a b]
    exact hEmb.absolutelyContinuous_map (hNS b).absolutelyContinuous
  have hChain := Measure.rnDeriv_mul_rnDeriv (κ := η) hAC
  have hRN := hEmb.rnDeriv_map_aux (hNS b).absolutelyContinuous
  rw [translate_mul] at hRN
  have hRN' := (hNS a⁻¹).ae hRN
  filter_upwards [hChain, hRN'] with w hw hww
  change ((η.map ((a * b) • ·)).rnDeriv (η.map (a • ·)) (a • (a⁻¹ • w))) =
    (η.map (b • ·)).rnDeriv η (a⁻¹ • w) at hww
  simp only [smul_inv_smul] at hww
  change (η.map ((a * b) • ·)).rnDeriv (η.map (a • ·)) w *
    (η.map (a • ·)).rnDeriv η w = (η.map ((a * b) • ·)).rnDeriv η w at hw
  rw [hww] at hw
  exact (congrArg ENNReal.toReal hw.symm).trans ENNReal.toReal_mul

theorem jacobian_nonzero {A W : Type} [Group A] [MulAction A W] [MeasurableSpace W]
    [MeasurableConstSMul A W] (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a : A) :
    ∀ᵐ w ∂η, jacobian η a w ≠ 0 := by
  have hAC : η ≪ η.map (a • ·) := by
    have h := (measurableEmbedding_const_smul (α := W) a).absolutelyContinuous_map
      (hNS a⁻¹).absolutelyContinuous
    simpa only [translate_mul, mul_inv_cancel, one_smul, Measure.map_id'] using h
  have hp := hAC.ae_le (Measure.rnDeriv_pos (hNS a).absolutelyContinuous)
  filter_upwards [hp, Measure.rnDeriv_ne_top (η.map (a • ·)) η] with w hw hwtop
  exact (ENNReal.toReal_pos hw.ne' hwtop).ne'
theorem jacobian_isInvariant {G A W : Type} [Group G] [Group A]
    [MulAction A W] [MeasurableSpace A] [MeasurableSpace W] [MeasurableSMul₂ A W]
    [MeasurableSpace G] [MeasurableMul G] (i : G →* A) (hi : Measurable i)
    (μ ζ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant ζ] [NeZero ζ]
    (hζ : ζ ≪ μ) (η : Measure W) [IsProbabilityMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (hstat : (μ.prod η).map (fun p : G × W => i p.1 • p.2) = η)
    (a : A) (hcomm : ∀ g, a * i g = i g * a) :
    ∀ g : G, ∀ᵐ w ∂η, jacobian η a (i g • w) = jacobian η a w := by
  letI : MulAction G W := MulAction.compHom W i
  letI : MeasurableSMul₂ G W :=
    ⟨(hi.comp measurable_fst).smul measurable_snd⟩
  let ξ := η.map (a • · : W → W)
  letI : IsProbabilityMeasure ξ :=
    Measure.isProbabilityMeasure_map (measurable_const_smul a).aemeasurable
  have hξstat : (μ.prod ξ).map (fun p : G × W => p.1 • p.2) = ξ :=
    stationary_commuting_map μ η (measurable_const_smul a) (fun g w => by
      change a • (i g • w) = i g • (a • w)
      rw [← mul_smul, ← mul_smul, hcomm g]) hstat
  have hAE := stationary_rnDeriv_ae μ η ξ (hNS a).absolutelyContinuous hstat hξstat
  have hall := invariance_of_haar_ae μ ζ η hζ (fun g => hNS (i g))
    (ξ.rnDeriv η) hAE
  intro g
  exact (hall g).mono fun _ hw => congrArg ENNReal.toReal hw

theorem jacobian_division {G A W : Type} [Group G] [Group A]
    [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    (i : G →* A) (η : Measure W) [IsFiniteMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (g t : G) :
    ∀ᵐ w ∂η, jacobian η (i t) (i g • w) =
      jacobian η (i (g⁻¹ * t)) w / jacobian η (i g⁻¹) w := by
  filter_upwards [jacobian_cocycle η hNS (i g⁻¹) (i t), jacobian_nonzero η hNS (i g⁻¹)]
    with w hw hne
  rw [← map_mul, map_inv, inv_inv] at hw
  apply (eq_div_iff hne).2
  simpa only [map_inv] using hw.symm

theorem jacobian_integrable {A W : Type} [Group A]
    [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    (η : Measure W) [IsProbabilityMeasure η]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η) (a : A) :
    Integrable (jacobian η a) η := by
  have h := (integrable_toReal_rnDeriv_mul_iff (hNS a).absolutelyContinuous
    (f := fun _ : W => (1 : ℝ))).2 (integrable_const 1)
  change Integrable (fun w => ((η.map (a • ·)).rnDeriv η w).toReal) η
  simpa only [mul_one] using h

-- The chosen coordinates for one subgroup transform using the density cocycle.
theorem covariant_along {G A W J C : Type}
    [Group G] [Group A] [MulAction A W] [MeasurableSpace W] [MeasurableConstSMul A W]
    [StandardBorelSpace W] [Nonempty W] [Countable J]
    [MeasurableSpace C] [StandardBorelSpace C]
    (η : Measure W) [IsProbabilityMeasure η] (i : G →* A)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (k : J → G) (b : W → C) (hb : Measurable b)
    (hbInv : ∀ g, ∀ᵐ w ∂η, b (i g • w) = b w)
    (d : G → (J → ℝ) → ℝ) (hd : ∀ g, Measurable (d g))
    (hRep : ∀ g, ∀ᵐ w ∂η, jacobian η (i g) w = d g (fun j => jacobian η (i (k j)) w)) :
    let q (w : W) : (J → ℝ) × C := (fun j => jacobian η (i (k j)) w, b w)
    ∀ g, ∀ᵐ w ∂η,
      condDistrib id q η (q (i g • w)) = (condDistrib id q η (q w)).map (i g • ·) := by
  intro q g
  let u (g : G) (c : (J → ℝ) × C) : (J → ℝ) × C :=
    (fun j => d (g⁻¹ * k j) c.1 / d g⁻¹ c.1, c.2)
  have hq : Measurable q := (measurable_pi_lambda _ fun j =>
    (Measure.measurable_rnDeriv _ _).ennreal_toReal).prodMk hb
  have hu (g : G) : Measurable (u g) :=
    (measurable_pi_lambda _ fun j =>
      ((hd (g⁻¹ * k j)).comp measurable_fst).div ((hd g⁻¹).comp measurable_fst)).prodMk
      measurable_snd
  have hObs (g : G) : q ∘ (i g • ·) =ᵐ[η] u g ∘ q := by
    have hRepAll := ae_all_iff.2 (fun j : J => hRep (g⁻¹ * k j))
    have hDivAll := ae_all_iff.2 (fun j : J => jacobian_division i η hNS g (k j))
    filter_upwards [hbInv g, hRepAll, hDivAll, hRep g⁻¹] with w hbW hr hdiv hr'
    apply Prod.ext
    · funext j
      change jacobian η (i (k j)) (i g • w) = d (g⁻¹ * k j) (q w).1 / d g⁻¹ (q w).1
      exact (hdiv j).trans (congrArg₂ (· / ·) (hr j) hr')
    · exact hbW
  have hInv : ∀ᵐ c ∂η.map q, u g⁻¹ (u g c) = c := by
    apply (ae_map_iff hq.aemeasurable
      (measurableSet_eq_fun ((hu g⁻¹).comp (hu g)) measurable_id)).2
    filter_upwards [hObs g, (hNS (i g)).ae (hObs g⁻¹)] with w hw hwi
    change q (i g • w) = u g (q w) at hw
    change q (i g⁻¹ • (i g • w)) = u g⁻¹ (q (i g • w)) at hwi
    rw [map_inv, inv_smul_smul, hw] at hwi
    exact hwi.symm
  let D (c : (J → ℝ) × C) := ENNReal.ofReal (d g c.1)
  have hD : Measurable D := ((hd g).comp measurable_fst).ennreal_ofReal
  have hDens : η.map (i g • ·) = η.withDensity (D ∘ q) := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ (hNS (i g)).absolutelyContinuous]
    apply withDensity_congr_ae
    filter_upwards [hRep g, Measure.rnDeriv_ne_top (η.map (i g • ·)) η] with w hw hfin
    change (η.map (i g • ·)).rnDeriv η w = ENNReal.ofReal (d g (q w).1)
    rw [← hw, jacobian, ENNReal.ofReal_toReal hfin]
  exact condDistrib_covariance_of_density η hq (measurable_const_smul (i g))
    (hu g) (hu g⁻¹) (hObs g) hInv hD hDens


end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

set_option maxHeartbeats 1800000 in
theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro L R W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ ν η hμ hν hL hR hNS
  let A := L × R
  let i : L →* A := MonoidHom.inl L R
  let j : R →* A := MonoidHom.inr L R
  have hi : Measurable i := measurable_id.prodMk measurable_const
  have hj : Measurable j := measurable_const.prodMk measurable_id
  have hComm (l : L) (r : R) : i l * j r = j r * i l := by
    change (l, (1 : R)) * ((1 : L), r) = (1, r) * (l, 1)
    simp
  let M := (η : Measure W)
  let fL (l : L) := jacobian M (i l)
  let fR (r : R) := jacobian M (j r)
  have hmL (l : L) : Measurable (fL l) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hmR (r : R) : Measurable (fR r) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  obtain ⟨ζL, hζL, _, hζLmu⟩ := hμ
  obtain ⟨ζR, hζR, _, hζRnu⟩ := hν
  letI := hζL
  letI := hζR
  have hInvL (l : L) (r : R) : ∀ᵐ w ∂M, fL l (j r • w) = fL l w :=
    jacobian_isInvariant j hj ν ζR hζRnu M hNS hR (i l) (fun r => hComm l r) r
  have hInvR (r : R) (l : L) : ∀ᵐ w ∂M, fR r (i l • w) = fR r w :=
    jacobian_isInvariant i hi μ ζL hζLmu M hNS hL (j r) (fun l => (hComm l r).symm) l
  obtain ⟨I, hI, kL, hqL, hdL⟩ :=
    countable_observable_family M fL hmL (fun l => jacobian_integrable M hNS (i l))
  obtain ⟨J, hJ, kR, hqR, hdR⟩ :=
    countable_observable_family M fR hmR (fun r => jacobian_integrable M hNS (j r))
  letI := hI
  letI := hJ
  choose dL hdLm hdLr using hdL
  choose dR hdRm hdRr using hdR
  let C := I → ℝ
  let D := J → ℝ
  let qL (w : W) : C := fun k => fL (kL k) w
  let qR (w : W) : D := fun k => fR (kR k) w
  let q (w : W) := (qL w, qR w)
  have hq : Measurable q := hqL.prodMk hqR
  have hqInvL (r : R) : ∀ᵐ w ∂M, qL (j r • w) = qL w := by
    filter_upwards [ae_all_iff.2 fun k : I => hInvL (kL k) r] with w hw
    exact funext hw
  have hqInvR (l : L) : ∀ᵐ w ∂M, qR (i l • w) = qR w := by
    filter_upwards [ae_all_iff.2 fun k : J => hInvR (kR k) l] with w hw
    exact funext hw
  letI : Nonempty W := η.nonempty
  let K := condDistrib id q M
  let κ (c : C × D) : ProbabilityMeasure W := ⟨K c, inferInstance⟩
  have hκ : Measurable κ := Measurable.subtype_mk K.measurable
  have hCovL (l : L) : ∀ᵐ w ∂M, K (q (i l • w)) = (K (q w)).map (i l • ·) :=
    covariant_along M i hNS kL qR hqR hqInvR dL hdLm hdLr l
  have hCovR (r : R) : ∀ᵐ w ∂M, K (q (j r • w)) = (K (q w)).map (j r • ·) := by
    let q' : W → D × C := Prod.swap ∘ q
    have hChanged := condDistrib_changeIndex_ae M hq (s := Prod.swap) measurable_swap
      (t := Prod.swap) measurable_swap (Eventually.of_forall Prod.swap_swap)
    have heq : ∀ᵐ w ∂M, condDistrib id q' M (q' w) = K (q w) := by
      have hl := ae_of_ae_map (measurable_swap.comp hq).aemeasurable hChanged
      filter_upwards [hl] with w hw
      exact hw
    have hCov : ∀ᵐ w ∂M,
        condDistrib id q' M (q' (j r • w)) = (condDistrib id q' M (q' w)).map (j r • ·) :=
      covariant_along M j hNS kR qL hqL hqInvL dR hdRm hdRr r
    filter_upwards [hCov, heq, (hNS (j r)).ae heq] with w hw h₁ h₂
    exact h₂.symm.trans (hw.trans (congrArg (Measure.map (j r • ·)) h₁))
  refine ⟨C, D, inferInstance, inferInstance, inferInstance, inferInstance,
    qL, qR, κ, hqL, hqR, hκ, hqInvL, hqInvR, ?_, ?_⟩
  · intro s hs
    change (∫ w, (K (q w)).real s ∂M) = M.real s
    rw [integral_congr_ae (condDistrib_ae_eq_condExp (μ := M) hq measurable_id hs),
      integral_condExp hq.comap_le]
    exact integral_indicator_one hs
  · rintro ⟨l, r⟩
    filter_upwards [hCovR r, (hNS (j r)).ae (hCovL l)] with w hr hl
    have hprod : i l * j r = (l, r) := by
      change (l, (1 : R)) * ((1 : L), r) = (l, r)
      simp
    change K (q ((l, r) • w)) = (K (q w)).map ((l, r) • ·)
    conv_lhs => rw [← hprod, mul_smul]
    change K (q (i l • (j r • w))) = (K (q (j r • w))).map (i l • ·) at hl
    rw [hl, hr, translate_mul, hprod]

end Child0

namespace Child1

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

noncomputable section

theorem intBounded {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f : P → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K) : Integrable f μ :=
  (integrable_const K).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hK p)

theorem absMeanLe {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsProbabilityMeasure μ] {f : P → ℝ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K) : |∫ p, f p ∂μ| ≤ K := by
  calc
    _ ≤ ∫ p, |f p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : P, K ∂μ := integral_mono (intBounded μ hf hK).abs (integrable_const _) hK
    _ = K := by simp

theorem energyEq {P : Type} [MeasurableSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {u v : P → ℝ} (hu : Measurable u) (hv : Measurable v)
    {K : ℝ} (hKu : ∀ p, |u p| ≤ K) (hKv : ∀ p, |v p| ≤ K)
    (hSq : (∫ p, u p ^ 2 ∂μ) = ∫ p, v p ^ 2 ∂μ)
    (hMix : (∫ p, u p * v p ∂μ) = ∫ p, v p ^ 2 ∂μ) :
    u =ᵐ[μ] v := by
  have hb (p : P) : |u p - v p| ≤ K + K := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (hKu p) (by simpa using hKv p))
  have hm (f g : P → ℝ) (hf : ∀ p, |f p| ≤ K) (hg : ∀ p, |g p| ≤ K) (p : P) :
      |f p * g p| ≤ K * K :=
    (abs_mul _ _).trans_le (mul_le_mul (hf p) (hg p) (abs_nonneg _) ((abs_nonneg _).trans (hf p)))
  have hU := intBounded μ (hu.mul hu) (hm u u hKu hKu)
  have hV := intBounded μ (hv.mul hv) (hm v v hKv hKv)
  have hUV := intBounded μ (hu.mul hv) (hm u v hKu hKv)
  have hI : Integrable (fun p => (u p - v p) ^ 2) μ := by
    apply intBounded μ ((hu.sub hv).pow_const 2)
    intro p
    rw [pow_two, abs_mul]
    exact mul_le_mul (hb p) (hb p) (abs_nonneg _) ((abs_nonneg _).trans (hb p))
  have he : (∫ p, (u p - v p) ^ 2 ∂μ) = 0 := by
    have hPoly : (fun p => (u p - v p) ^ 2) =
        fun p => (u p * u p - 2 * (u p * v p)) + v p * v p := by
      funext p
      ring
    rw [hPoly]
    have hAdd := integral_add (hU.sub (hUV.const_mul 2)) hV
    have hSub := integral_sub hU (hUV.const_mul 2)
    simp only [Pi.sub_apply, Pi.mul_apply, integral_const_mul] at hAdd hSub
    rw [hAdd, hSub]
    simp only [pow_two] at hSq hMix
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (u p - v p)) hI).mp he]
    with p hp
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

theorem haarLeft {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [IsTopologicalGroup A] {μ ξ : Measure A}
    [ξ.IsHaarMeasure] (h : μ ≪ ξ) (h' : ξ ≪ μ) (a : A) :
    Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ := by
  have ha := measurePreserving_mul_left ξ a
  refine ⟨ha.measurable, ?_⟩
  have hh := h.map ha.measurable
  rw [ha.map_eq] at hh
  exact hh.trans h'

theorem jointHaarLeft {L R : Type} [Group L] [Group R] [TopologicalSpace L]
    [TopologicalSpace R] [MeasurableSpace L] [MeasurableSpace R] [BorelSpace L] [BorelSpace R]
    [IsTopologicalGroup L] [IsTopologicalGroup R] [SecondCountableTopology L]
    [SecondCountableTopology R] [LocallyCompactSpace L] [LocallyCompactSpace R]
    {μ ξ : Measure L} {ν ζ : Measure R} [ξ.IsHaarMeasure] [ζ.IsHaarMeasure]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : μ ≪ ξ) (hm' : ξ ≪ μ) (hn : ν ≪ ζ) (hn' : ζ ≪ ν) (a : L × R) :
    Measure.QuasiMeasurePreserving (fun b : L × R => a * b) (μ.prod ν) (μ.prod ν) := by
  have hL := haarLeft hm hm' a.1
  have hR := haarLeft hn hn' a.2
  refine ⟨hL.measurable.prodMap hR.measurable, ?_⟩
  change (μ.prod ν).map (Prod.map (a.1 * ·) (a.2 * ·)) ≪ μ.prod ν
  rw [← Measure.map_prod_map _ _ hL.measurable hR.measurable]
  exact hL.absolutelyContinuous.prod hR.absolutelyContinuous

theorem invariantEverywhere {A Y C : Type} [Group A] [MeasurableSpace A]
    [MeasurableSpace Y] [MulAction A Y] {μ : Measure A} [IsProbabilityMeasure μ]
    {η : Measure Y} {f : Y → C}
    (hLeft : ∀ a : A, Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) η η)
    (h : ∀ᵐ a ∂μ, ∀ᵐ y ∂η, f (a • y) = f y) :
    ∀ a : A, ∀ᵐ y ∂η, f (a • y) = f y := by
  intro a
  obtain ⟨b, hb, hab⟩ := (h.and ((hLeft a).ae h)).exists
  have hh : ∀ᵐ y ∂η, f (a • (b • y)) = f (b • y) := by
    filter_upwards [hb, hab] with y hby haby
    exact (by simpa only [mul_smul] using haby : f (a • (b • y)) = f y).trans hby.symm
  have h' := (hNS b⁻¹).ae hh
  change ∀ᵐ y ∂η, f (a • (b • (b⁻¹ • y))) = f (b • (b⁻¹ • y)) at h'
  simpa only [smul_inv_smul] using h'

theorem integralPreserving {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    {μ : Measure P} {ν : Measure Q} {f : P → Q} (h : MeasurePreserving f μ ν)
    {g : Q → ℝ} (hg : Measurable g) :
    (∫ p, g (f p) ∂μ) = ∫ q, g q ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

theorem absSubBound (u v : ℝ) : |u - v| ≤ |u| + |v| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)

-- Stationarity forces the bounded density to have zero squared change.
theorem stationaryUnique {A Y : Type} [Group A] [MeasurableSpace A]
    [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    (μ : Measure A) [IsProbabilityMeasure μ] (β : ProbabilityMeasure Y)
    (η : Measure Y) [IsProbabilityMeasure η]
    (hLeft : ∀ a : A, Measure.QuasiMeasurePreserving (fun b : A => a * b) μ μ)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) (β : Measure Y) (β : Measure Y))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
      ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K)
    (hηβ : η ≪ (β : Measure Y))
    (hβ : (μ.prod (β : Measure Y)).map (fun p : A × Y => p.1 • p.2) = β)
    (hη : (μ.prod η).map (fun p : A × Y => p.1 • p.2) = η) :
    η = β := by
  let βY : Measure Y := β
  let mix := βY + η
  let act : A × Y → Y := fun p => p.1 • p.2
  have hact : Measurable act := measurable_smul
  have hMixStat : (μ.prod mix).map act = mix := by
    dsimp only [mix]
    rw [Measure.prod_add, Measure.map_add _ _ hact, hβ, hη]
  have hle : βY ≤ mix := Measure.le_add_right le_rfl
  have hBaseToMix := Measure.absolutelyContinuous_of_le hle
  have hMixToBase : mix ≪ βY := Measure.AbsolutelyContinuous.add_left_iff.mpr ⟨Measure.AbsolutelyContinuous.rfl, hηβ⟩
  let r : Y → ℝ≥0∞ := βY.rnDeriv mix
  let g : Y → ℝ := fun y => min (r y).toReal 1
  have hg : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const
  have hg₀ (y : Y) : 0 ≤ g y := le_min ENNReal.toReal_nonneg zero_le_one
  have hg₁ (y : Y) : |g y| ≤ 1 := (abs_of_nonneg (hg₀ y)).trans_le (min_le_right _ _)
  have hgr : g =ᵐ[mix] fun y => (r y).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
    exact min_eq_left (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy)
  have hA : MeasurePreserving act (μ.prod mix) mix := ⟨hact, hMixStat⟩
  have hS : MeasurePreserving (Prod.snd : A × Y → Y) (μ.prod mix) mix :=
    measurePreserving_snd
  have hAβ : MeasurePreserving act (μ.prod βY) βY := ⟨hact, hβ⟩
  have hintegral (f : Y → ℝ) :
      (∫ y, g y * f y ∂mix) = ∫ y, f y ∂βY := by
    rw [integral_congr_ae (hgr.mono (fun y hy => congrArg (fun x => x * f y) hy))]
    exact integral_toReal_rnDeriv_mul hBaseToMix
  have hProd :
      (∫ p : A × Y, g p.2 * g (act p) ∂μ.prod mix) =
        ∫ p : A × Y, g (act p) ∂μ.prod βY := by
    have H : μ.prod βY = (μ.prod mix).withDensity (r ∘ Prod.snd) := by
      rw [← Measure.withDensity_rnDeriv_eq _ _ hBaseToMix, prod_withDensity_right (Measure.measurable_rnDeriv _ _)]
      rfl
    conv_rhs =>
      rw [H, integral_withDensity_eq_integral_toReal_smul
        ((Measure.measurable_rnDeriv _ _).comp measurable_snd)
        (hS.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top βY mix))]
    apply integral_congr_ae
    filter_upwards [hS.quasiMeasurePreserving.ae hgr] with p hp
    simp only [Function.comp_apply, smul_eq_mul]
    rw [hp]
  have hi : (∫ p : A × Y, g p.2 * g (act p) ∂μ.prod mix) =
        ∫ p : A × Y, g (act p) ^ 2 ∂μ.prod mix := by
    rw [hProd, integralPreserving hAβ hg, ← hintegral g]
    simpa only [pow_two, Pi.mul_apply] using (integralPreserving hA (hg.mul hg)).symm
  have hAE := energyEq (μ.prod mix) (hg.comp measurable_snd) (hg.comp hact)
    (fun p => hg₁ p.2) (fun p => hg₁ (act p))
    ((integralPreserving hS (hg.pow_const 2)).trans
      (integralPreserving hA (hg.pow_const 2)).symm) hi
  have hG : ∀ a : A, ∀ᵐ y ∂βY, g (a • y) = g y :=
    invariantEverywhere hLeft hNS ((Measure.ae_ae_of_ae_prod hAE.symm).mono
      fun _ h => hBaseToMix.ae_le h)
  let c : ℝ := ∫ y, g y ∂βY
  have hcAE : g =ᵐ[βY] fun _ => c := by
    have h := hReflect (fun y => g y - c) (hg.sub measurable_const)
      ⟨1 + |c|, fun y => (absSubBound _ _).trans (add_le_add_left (hg₁ y) _)⟩ 0
      (fun a => by
        have hshift : (fun y => g (a • y) - c) =ᵐ[βY] fun y => g y - c :=
          (hG a).mono fun y hy => congrArg (· - c) hy
        rw [integral_congr_ae hshift, integral_sub (intBounded βY hg hg₁) (integrable_const c)]
        simp [c, βY])
    exact h.mono fun y hy => sub_eq_zero.mp (abs_nonpos_iff.mp hy)
  have hcMix : g =ᵐ[mix] fun _ => c := hMixToBase.ae_le hcAE
  have hβeq : βY = ENNReal.ofReal c • mix := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hBaseToMix, ← withDensity_const]
    apply withDensity_congr_ae
    filter_upwards [hgr, hcMix, Measure.rnDeriv_lt_top βY mix] with y hy hy' hy''
    rw [← hy', hy, ENNReal.ofReal_toReal hy''.ne]
  have hc : ENNReal.ofReal c = (2 : ℝ≥0∞)⁻¹ := by
    have H := congrArg (fun m : Measure Y => m univ) hβeq
    simp [mix, βY] at H
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [mul_two]
    exact H.symm
  have hsum : βY + βY = βY + η := by
    calc
      βY + βY = (2 : ℝ≥0∞) • βY := by rw [two_smul]
      _ = βY + η := by
        nth_rw 1 [hβeq]
        rw [hc, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_smul]
  exact le_antisymm (Measure.le_of_add_le_add_left hsum.ge)
    (Measure.le_of_add_le_add_left hsum.le)

def step {B A Y : Type} [MeasurableSpace B] [MeasurableSpace Y] [SMul A Y]
    (i : B → A) (μ : Measure B) (η : Measure Y) : Measure Y :=
  (μ.prod η).map (fun p : B × Y => i p.1 • p.2)

theorem stepMeasurable {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i) :
    Measurable (fun p : B × Y => i p.1 • p.2) :=
  (hi.comp measurable_fst).smul measurable_snd

theorem stepProb {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i)
    (μ : Measure B) (η : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    IsProbabilityMeasure (step i μ η) :=
  Measure.isProbabilityMeasure_map (stepMeasurable hi).aemeasurable

theorem stepAC {B A Y : Type} [MeasurableSpace B] [MeasurableSpace A]
    [MeasurableSpace Y] [SMul A Y] [MeasurableSMul₂ A Y] {i : B → A} (hi : Measurable i)
    (μ : Measure B) (β : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure β]
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β) :
    step i μ β ≪ β := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [step, Measure.map_apply (stepMeasurable hi) hs, Measure.prod_apply (hs.preimage (stepMeasurable hi))]
  refine (lintegral_congr_ae (Eventually.of_forall fun b => ?_)).trans (lintegral_zero)
  change β ((i b • ·) ⁻¹' s) = 0
  rw [← Measure.map_apply (hNS (i b)).measurable hs]
  exact (hNS (i b)).absolutelyContinuous hzero

theorem stepComp {B D A Y : Type} [Group A] [MeasurableSpace B] [MeasurableSpace D]
    [MeasurableSpace A] [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    {i : B → A} {j : D → A} (hi : Measurable i) (hj : Measurable j)
    (μ : Measure B) (ν : Measure D) (η : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    step i μ (step j ν η) = step (fun p : B × D => i p.1 * j p.2) (μ.prod ν) η := by
  let fj : D × Y → Y := fun p => j p.1 • p.2
  have hfj : Measurable fj := stepMeasurable hj
  have hProd : μ.prod ((ν.prod η).map fj) =
      (μ.prod (ν.prod η)).map (Prod.map id fj) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ (ν.prod η) measurable_id hfj
  change (μ.prod ((ν.prod η).map fj)).map (fun p : B × Y => i p.1 • p.2) = _
  rw [hProd, Measure.map_map (stepMeasurable hi) (measurable_id.prodMap hfj)]
  have hassoc := measurePreserving_prodAssoc μ ν η
  rw [← hassoc.map_eq, Measure.map_map ((stepMeasurable hi).comp (measurable_id.prodMap hfj))
    hassoc.measurable]
  change ((μ.prod ν).prod η).map _ = ((μ.prod ν).prod η).map _
  apply congrArg (fun f => ((μ.prod ν).prod η).map f)
  funext p
  exact (mul_smul (i p.1.1) (j p.1.2) p.2).symm

theorem stepComm {B D A Y : Type} [Group A] [MeasurableSpace B] [MeasurableSpace D]
    [MeasurableSpace A] [MeasurableSpace Y] [MulAction A Y] [MeasurableSMul₂ A Y]
    {i : B → A} {j : D → A} (hi : Measurable i) (hj : Measurable j)
    (μ : Measure B) (ν : Measure D) (η : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hc : ∀ b d, Commute (i b) (j d)) :
    step i μ (step j ν η) = step j ν (step i μ η) := by
  rw [stepComp hi hj, stepComp hj hi]
  let f : (D × B) × Y → Y := fun p => (j p.1.1 * i p.1.2) • p.2
  have hf : Measurable f := by
    have hEq : f = fun p => j p.1.1 • (i p.1.2 • p.2) := by
      funext p
      exact mul_smul _ _ _
    rw [hEq]
    exact (hj.comp measurable_fst.fst).smul ((hi.comp measurable_fst.snd).smul measurable_snd)
  let e : (B × D) × Y → (D × B) × Y := Prod.map Prod.swap id
  have he : Measurable e := measurable_swap.prodMap measurable_id
  have hmap : ((μ.prod ν).prod η).map e = (ν.prod μ).prod η := by
    rw [show e = Prod.map Prod.swap id from rfl, ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.measurePreserving_swap.map_eq, Measure.map_id]
  change _ = ((ν.prod μ).prod η).map f
  rw [← hmap, Measure.map_map hf he]
  change ((μ.prod ν).prod η).map _ = ((μ.prod ν).prod η).map _
  apply congrArg (fun f => ((μ.prod ν).prod η).map f)
  funext p
  exact congrArg (· • p.2) (hc p.1.1 p.1.2).eq

theorem marginalStationarity {L R Y : Type} [Group L] [Group R]
    [MeasurableSpace L] [MeasurableSpace R] [MeasurableSpace Y]
    [MulAction (L × R) Y] [MeasurableSMul₂ (L × R) Y]
    (μ : Measure L) (ν : Measure R) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (β : ProbabilityMeasure Y)
    (hLeft : ∀ a : L × R, Measure.QuasiMeasurePreserving (fun b : L × R => a * b)
      (μ.prod ν) (μ.prod ν))
    (hNS : ∀ a : L × R, Measure.QuasiMeasurePreserving (a • ·) (β : Measure Y) (β : Measure Y))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : L × R, |∫ y, f (a • y) ∂(β : Measure Y)| ≤ K) →
      ∀ᵐ y ∂(β : Measure Y), |f y| ≤ K)
    (hStat : step id (μ.prod ν) (β : Measure Y) = β) :
    step (fun l : L => (l, (1 : R))) μ (β : Measure Y) = β ∧
      step (fun r : R => ((1 : L), r)) ν (β : Measure Y) = β := by
  let i : L → L × R := fun l => (l, 1)
  let j : R → L × R := fun r => (1, r)
  have hi : Measurable i := measurable_id.prodMk measurable_const
  have hj : Measurable j := measurable_const.prodMk measurable_id
  have hComm (l : L) (r : R) : Commute (i l) (j r) := by
    change (l * 1, 1 * r) = (1 * l, r * 1)
    simp
  have hEq (η : Measure Y) [IsFiniteMeasure η] :
      step i μ (step j ν η) = step id (μ.prod ν) η := by
    rw [stepComp hi hj]
    congr 1
    funext p
    simp [i, j]
  let ηL := step i μ (β : Measure Y)
  let ηR := step j ν (β : Measure Y)
  letI : IsProbabilityMeasure ηL := stepProb hi μ (β : Measure Y)
  letI : IsProbabilityMeasure ηR := stepProb hj ν (β : Measure Y)
  have hL : step id (μ.prod ν) ηL = ηL := by
    rw [← hEq ηL]
    change step i μ (step j ν (step i μ (β : Measure Y))) = ηL
    rw [← stepComm hi hj _ _ _ hComm, hEq, hStat]
  have hR : step id (μ.prod ν) ηR = ηR := by
    rw [← hEq ηR, stepComm hi hj _ _ _ hComm]
    change step j ν (step i μ (step j ν (β : Measure Y))) = ηR
    rw [hEq, hStat]
  exact ⟨stationaryUnique _ β ηL hLeft hNS hReflect (stepAC hi μ _ hNS) hStat hL,
    stationaryUnique _ β ηR hLeft hNS hReflect (stepAC hj ν _ hNS) hStat hR⟩

theorem qmpPair {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {β : Measure Y} {ρ : Measure X} [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    {f : Y → Y} {g : X → X} (hf : Measure.QuasiMeasurePreserving f β β)
    (hg : MeasurePreserving g ρ ρ) :
    Measure.QuasiMeasurePreserving (Prod.map f g) (β.prod ρ) (β.prod ρ) := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hg.map_eq]
  exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl

theorem ergConst {R X : Type} [Group R] [MulAction R X] [MeasurableSpace X]
    (ρ : Measure X) [ErgodicSMul R X ρ] {g : X → ℝ}
    (hg : Measurable g) (hi : ∀ r : R, ∀ᵐ x ∂ρ, g (r • x) = g x) :
    ∃ c : ℝ, g =ᵐ[ρ] fun _ => c := by
  apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
  intro s hs
  have h := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := R) (μ := ρ)
    (hg hs) fun r => (hi r).mono fun x hx => by
      change (g (r • x) ∈ s) = (g x ∈ s)
      rw [hx]
  exact eventuallyConst_set.mp h

theorem measurableMean {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    (ρ : Measure X) [SFinite ρ] {f : Y × X → ℝ} (hf : Measurable f) :
    Measurable (fun y => ∫ x, f (y, x) ∂ρ) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

-- Average over the boundary before applying ergodicity to the slice.
theorem averagedSlice {R A Y X : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, |f p| ≤ K)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p)
    (b : A) (hb : ∀ r, Commute b (j r)) :
    ∃ c : ℝ, (fun x => ∫ y, f (b • y, x) ∂β) =ᵐ[ρ] fun _ => c := by
  let g : X → ℝ := fun x => ∫ y, f (b • y, x) ∂β
  have hg : Measurable g :=
    measurableMean β (hf.comp (((measurable_const_smul b).comp measurable_snd).prodMk measurable_fst))
  have hKg (x : X) : |g x| ≤ K :=
    absMeanLe β (hf.comp ((measurable_const_smul b).prodMk measurable_const)) fun y => hK (b • y, x)
  let τ : R × X → X := fun p => (j p.1)⁻¹ • p.2
  have hτ : Measurable τ := by
    have heq : τ = fun p => j p.1⁻¹ • p.2 := by
      funext p
      rw [map_inv]
    rw [heq]
    exact ((hj.comp measurable_inv).comp measurable_fst).smul measurable_snd
  let u : R × X → ℝ := g ∘ τ
  let v : R × X → ℝ := g ∘ Prod.snd
  have hu : Measurable u := hg.comp hτ
  have hv : Measurable v := hg.comp measurable_snd
  have hsquare : (∫ p, u p ^ 2 ∂ν.prod ρ) = ∫ p, v p ^ 2 ∂ν.prod ρ := by
    rw [integral_prod _ (intBounded _ (hu.pow_const 2) (K := K * K) (fun p => by
      rw [pow_two, abs_mul]
      exact mul_le_mul (hKg (τ p)) (hKg (τ p)) (abs_nonneg _) ((abs_nonneg _).trans (hKg (τ p))))),
      integral_prod _ (intBounded _ (hv.pow_const 2) (K := K * K) (fun p => by
        rw [pow_two, abs_mul]
        exact mul_le_mul (hKg p.2) (hKg p.2) (abs_nonneg _) ((abs_nonneg _).trans (hKg p.2))))]
    apply integral_congr_ae (Eventually.of_forall fun r => ?_)
    exact integralPreserving (measurePreserving_smul (j r)⁻¹ ρ) (hg.pow_const 2)
  let F : R × X → ℝ := fun p => ∫ y, f (b • (j p.1 • y), p.2) ∂β
  have hF : Measurable F := by
    exact measurableMean β (hf.comp
      (((measurable_const_smul b).comp (((hj.comp measurable_fst.fst).smul measurable_snd))).prodMk
        measurable_fst.snd))
  have hKF (p : R × X) : |F p| ≤ K :=
    absMeanLe β (hf.comp (((measurable_const_smul b).comp (measurable_const_smul (j p.1))).prodMk
      measurable_const)) fun _ => hK _
  have hFu : F =ᵐ[ν.prod ρ] u := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF hu)).mpr
    refine Eventually.of_forall fun r => ?_
    have he := (qmpPair (hNS b) (measurePreserving_smul (j r)⁻¹ ρ)).ae (hinv r)
    have hfr : ∀ᵐ p ∂β.prod ρ,
        f (b • (j r • p.1), p.2) = f (b • p.1, (j r)⁻¹ • p.2) := by
      filter_upwards [he] with p hp
      change f (j r • (b • p.1), j r • ((j r)⁻¹ • p.2)) =
        f (b • p.1, (j r)⁻¹ • p.2) at hp
      rwa [smul_inv_smul, ← mul_smul, ← (hb r).eq, mul_smul] at hp
    have hSet : MeasurableSet {p : Y × X |
        f (b • (j r • p.1), p.2) = f (b • p.1, (j r)⁻¹ • p.2)} :=
      measurableSet_eq_fun
        (hf.comp ((((measurable_const_smul b).comp (measurable_const_smul (j r))).comp measurable_fst).prodMk
          measurable_snd))
        (hf.comp (((measurable_const_smul b).comp measurable_fst).prodMk
          ((measurable_const_smul (j r)⁻¹).comp measurable_snd)))
    exact ((Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hfr)).mono
      fun x hx => integral_congr_ae hx
  have hmean (x : X) : (∫ r, F (r, x) ∂ν) = g x := by
    let k : Y → ℝ := fun y => f (b • y, x)
    have hk : Measurable k := hf.comp ((measurable_const_smul b).prodMk measurable_const)
    have hm : MeasurePreserving (fun p : R × Y => j p.1 • p.2) (ν.prod β) β :=
      ⟨stepMeasurable hj, hStat⟩
    rw [← integral_prod (fun p : R × Y => k (j p.1 • p.2))
      (intBounded _ (hk.comp hm.measurable) (fun _ => hK _))]
    exact integralPreserving hm hk
  have hmix : (∫ p, u p * v p ∂ν.prod ρ) = ∫ p, v p ^ 2 ∂ν.prod ρ := by
    rw [integral_congr_ae (hFu.symm.mono fun p hp => congrArg (· * v p) hp)]
    have hmul (a b : ℝ) (ha : |a| ≤ K) (hb : |b| ≤ K) :
        |a * b| ≤ K * K :=
      (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    have hInt : Integrable (fun p => F p * v p) (ν.prod ρ) :=
      intBounded _ (hF.mul hv) (fun p => hmul _ _ (hKF p) (hKg p.2))
    have hIntV : Integrable (fun p => v p ^ 2) (ν.prod ρ) :=
      intBounded _ (hv.pow_const 2) (fun p => by
        rw [pow_two]
        exact hmul _ _ (hKg p.2) (hKg p.2))
    rw [integral_prod_symm _ hInt, integral_prod_symm _ hIntV]
    apply integral_congr_ae (Eventually.of_forall fun x => ?_)
    change (∫ r, F (r, x) * g x ∂ν) = ∫ _ : R, g x ^ 2 ∂ν
    rw [integral_mul_const, hmean]
    simp [pow_two]
  have hinvInv := Measure.ae_ae_of_ae_prod
    (energyEq _ hu hv (fun _ => hKg _) (fun _ => hKg _) hsquare hmix)
  have hinvPos : ∀ᵐ r ∂ν, ∀ᵐ x ∂ρ, g (j r • x) = g x := by
    filter_upwards [hinvInv] with r hr
    have hh := (measurePreserving_smul (j r) ρ).quasiMeasurePreserving.ae hr
    change ∀ᵐ x ∂ρ, g ((j r)⁻¹ • (j r • x)) = g (j r • x) at hh
    exact hh.mono fun x hx => by simpa only [inv_smul_smul] using hx.symm
  letI : MulAction R X := MulAction.compHom X j
  letI : ErgodicSMul R X ρ := hErg
  exact ergConst ρ hg (invariantEverywhere hLeft
    (fun r => (measurePreserving_smul (j r) ρ).quasiMeasurePreserving) hinvPos)

theorem shiftedSlice {R A Y X : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    (hSplit : ∀ a : A, ∃ (r : R) (b : A), a = j r * b ∧ ∀ t, Commute b (j t))
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, |f p| ≤ K)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p) (a : A) :
    ∃ c : ℝ, (fun x => ∫ y, f (a • y, x) ∂β) =ᵐ[ρ] fun _ => c := by
  obtain ⟨r, b, rfl, hb⟩ := hSplit a
  obtain ⟨c, hc⟩ := averagedSlice j hj ν β ρ hErg hLeft hNS hStat hf hK hinv b hb
  refine ⟨c, ?_⟩
  have he := (qmpPair (hNS b) (measurePreserving_smul (j r)⁻¹ ρ)).ae (hinv r)
  have hfr : ∀ᵐ p ∂β.prod ρ,
       f ((j r * b) • p.1, p.2) = f (b • p.1, (j r)⁻¹ • p.2) := by
    filter_upwards [he] with p hp
    change f (j r • (b • p.1), j r • ((j r)⁻¹ • p.2)) =
      f (b • p.1, (j r)⁻¹ • p.2) at hp
    simpa only [smul_inv_smul, mul_smul] using hp
  have hSet : MeasurableSet {p : Y × X |
      f ((j r * b) • p.1, p.2) = f (b • p.1, (j r)⁻¹ • p.2)} :=
    measurableSet_eq_fun
      (hf.comp (((measurable_const_smul (j r * b)).comp measurable_fst).prodMk measurable_snd))
      (hf.comp (((measurable_const_smul b).comp measurable_fst).prodMk
        ((measurable_const_smul (j r)⁻¹).comp measurable_snd)))
  have hAE := (Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hfr)
  filter_upwards [hAE, (measurePreserving_smul (j r)⁻¹ ρ).quasiMeasurePreserving.ae hc]
    with x hx hx'
  exact (integral_congr_ae hx).trans hx'

theorem descentReal {A X Y : Type} [Group A] [MeasurableSpace Y] [MeasurableSpace X]
    [MulAction A Y] [MeasurableSpace A] [MeasurableSMul₂ A Y]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂β| ≤ K) →
      ∀ᵐ y ∂β, |f y| ≤ K)
    {f : Y × X → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ p, 0 ≤ f p ∧ f p ≤ K)
    (hAvg : ∀ a : A, ∃ c : ℝ, (fun x => ∫ y, f (a • y, x) ∂β) =ᵐ[ρ] fun _ => c) :
    ∀ᵐ p ∂β.prod ρ, f p = ∫ x, f (p.1, x) ∂ρ := by
  let m : Y → ℝ := fun y => ∫ x, f (y, x) ∂ρ
  have hm : Measurable m := measurableMean ρ hf
  have hKm (y : Y) : |m y| ≤ K :=
    absMeanLe ρ (hf.comp measurable_prodMk_left) fun x => by
      change |f (y, x)| ≤ K
      rw [abs_of_nonneg (hK (y, x)).1]
      exact (hK (y, x)).2
  have hm₀ (y : Y) : 0 ≤ m y := integral_nonneg fun x => (hK (y, x)).1
  have hSlice (s : Set X) :
      ∀ᵐ y ∂β, (∫ x in s, f (y, x) ∂ρ) = ρ.real s * m y := by
    let d : Y → ℝ := fun y => (∫ x in s, f (y, x) ∂ρ) - ρ.real s * m y
    have hd : Measurable d :=
      (measurableMean (ρ.restrict s) hf).sub (measurable_const.mul hm)
    have hds (y : Y) : |∫ x in s, f (y, x) ∂ρ| ≤ K := by
      rw [abs_of_nonneg (integral_nonneg fun x => (hK (y, x)).1)]
      refine (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun x => (hK (y, x)).1)
        (intBounded _ (hf.comp measurable_prodMk_left) (K := K) (fun x => ?_))).trans
        ((le_abs_self _).trans (hKm y))
      simpa [abs_of_nonneg (hK (y, x)).1] using (hK (y, x)).2
    have hbound (y : Y) : |d y| ≤ K + |ρ.real s| * K :=
      (absSubBound _ _).trans (add_le_add (hds y) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hKm y) (abs_nonneg _)))
    have hT (a : A) : (∫ y, d (a • y) ∂β) = 0 := by
      obtain ⟨c, hc⟩ := hAvg a
      let F : Y × X → ℝ := fun p => f (a • p.1, p.2)
      have hF : Measurable F :=
        hf.comp (((measurable_const_smul a).comp measurable_fst).prodMk measurable_snd)
      have hKF (p : Y × X) : |F p| ≤ K := by
        simpa [F, abs_of_nonneg (hK (a • p.1, p.2)).1] using (hK (a • p.1, p.2)).2
      have hSwap (ξ : Measure X) [IsFiniteMeasure ξ] :
          (∫ y, ∫ x, F (y, x) ∂ξ ∂β) = ∫ x, ∫ y, F (y, x) ∂β ∂ξ :=
        integral_integral_swap (intBounded _ hF hKF)
      change (∫ y, (∫ x in s, F (y, x) ∂ρ) - ρ.real s * m (a • y) ∂β) = 0
      have hIs : Integrable (fun y => ∫ x in s, F (y, x) ∂ρ) β :=
        intBounded _ (measurableMean _ hF) (fun y => hds (a • y))
      have hIm : Integrable (fun y => m (a • y)) β :=
        intBounded _ (hm.comp (measurable_const_smul a)) (fun y => hKm (a • y))
      rw [integral_sub hIs (hIm.const_mul (ρ.real s)), integral_const_mul]
      change (∫ y, ∫ x in s, F (y, x) ∂ρ ∂β) -
        ρ.real s * (∫ y, ∫ x, F (y, x) ∂ρ ∂β) = 0
      rw [hSwap (ρ.restrict s), hSwap ρ, integral_congr_ae (ae_restrict_of_ae hc),
        integral_congr_ae hc, setIntegral_const, smul_eq_mul]
      simp
    exact (hReflect d hd ⟨_, hbound⟩ 0 (fun a => by simp [hT a])).mono
      fun y hy => sub_eq_zero.mp (abs_nonpos_iff.mp hy)
  let F : Y × X → ℝ≥0∞ := fun p => ENNReal.ofReal (f p)
  let M : Y × X → ℝ≥0∞ := fun p => ENNReal.ofReal (m p.1)
  have hF : Measurable F := hf.ennreal_ofReal
  have hM : Measurable M := (hm.comp measurable_fst).ennreal_ofReal
  letI : IsFiniteMeasure ((β.prod ρ).withDensity F) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal K) _) _)
    · exact fun p => ENNReal.ofReal_le_ofReal (hK p).2
    · simp
  -- The slice identities give equality on measurable rectangles.
  have hEq : (β.prod ρ).withDensity F = (β.prod ρ).withDensity M := by
    apply Measure.ext_prod
    intro t s ht hs
    rw [withDensity_apply _ (ht.prod hs), withDensity_apply _ (ht.prod hs),
      ← Measure.prod_restrict]
    have hFirst : Integrable f ((β.restrict t).prod (ρ.restrict s)) :=
      intBounded _ hf (fun p => by simpa [abs_of_nonneg (hK p).1] using (hK p).2)
    have hSecond : Integrable (fun p : Y × X => m p.1) ((β.restrict t).prod (ρ.restrict s)) :=
      intBounded _ (hm.comp measurable_fst) fun p => hKm p.1
    change (∫⁻ p, ENNReal.ofReal (f p) ∂(β.restrict t).prod (ρ.restrict s)) =
      ∫⁻ p, ENNReal.ofReal (m p.1) ∂(β.restrict t).prod (ρ.restrict s)
    rw [← ofReal_integral_eq_lintegral_ofReal hFirst (Eventually.of_forall fun p => (hK p).1),
      ← ofReal_integral_eq_lintegral_ofReal hSecond (Eventually.of_forall fun p => hm₀ p.1),
      integral_prod _ hFirst, integral_prod _ hSecond]
    apply congrArg ENNReal.ofReal
    exact integral_congr_ae ((ae_restrict_of_ae (hSlice s)).mono fun y hy => by
      change (∫ x in s, f (y, x) ∂ρ) = ∫ _ in s, m y ∂ρ
      rw [hy, setIntegral_const, smul_eq_mul])
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hF.aemeasurable hM.aemeasurable).mp hEq]
    with p hp
  exact (ENNReal.ofReal_eq_ofReal_iff (hK p).1 (hm₀ p.1)).mp hp

theorem descent {R A Y X C : Type} [Group R] [Group A]
    [MeasurableSpace R] [MeasurableInv R] [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace C] [StandardBorelSpace C]
    [MulAction A Y] [MulAction A X] [MeasurableSMul₂ A Y] [MeasurableSMul₂ A X]
    (j : R →* A) (hj : Measurable j) (ν : Measure R) [IsProbabilityMeasure ν]
    (β : Measure Y) (ρ : Measure X) [IsProbabilityMeasure β] [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure A X ρ]
    (hErg : letI : MulAction R X := MulAction.compHom X j; ErgodicSMul R X ρ)
    (hLeft : ∀ r : R, Measure.QuasiMeasurePreserving (fun t : R => r * t) ν ν)
    (hNS : ∀ a : A, Measure.QuasiMeasurePreserving (a • ·) β β)
    (hStat : step j ν β = β)
    (hSplit : ∀ a : A, ∃ (r : R) (b : A), a = j r * b ∧ ∀ t, Commute b (j t))
    (hReflect : ∀ f : Y → ℝ, Measurable f → (∃ K : ℝ, ∀ y, |f y| ≤ K) → ∀ K : ℝ,
      (∀ a : A, |∫ y, f (a • y) ∂β| ≤ K) →
      ∀ᵐ y ∂β, |f y| ≤ K)
    {f : Y × X → C} (hf : Measurable f)
    (hinv : ∀ r, ∀ᵐ p ∂β.prod ρ, f (j r • p) = f p) :
    ∃ c : Y → C, Measurable c ∧ (fun p : Y × X => c p.1) =ᵐ[β.prod ρ] f := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real C
  let g : Y × X → ℝ := fun p => Real.arctan (e (f p)) + Real.pi / 2
  have hg : Measurable g :=
    (Real.continuous_arctan.measurable.comp (he.measurable.comp hf)).add measurable_const
  have hKg (p : Y × X) : 0 ≤ g p ∧ g p ≤ Real.pi := by
    dsimp [g]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan (e (f p))]
    · linarith [Real.arctan_lt_pi_div_two (e (f p))]
  have hInvG (r : R) : ∀ᵐ p ∂β.prod ρ, g (j r • p) = g p :=
    (hinv r).mono fun _ hp => congrArg (fun z => Real.arctan (e z) + Real.pi / 2) hp
  have hAE := descentReal β ρ hReflect hg hKg
    (shiftedSlice j hj ν β ρ hErg hLeft hNS hStat hSplit hg
      (fun p => by rw [abs_of_nonneg (hKg p).1]; exact (hKg p).2) hInvG)
  let m : Y → ℝ := fun y => ∫ x, g (y, x) ∂ρ
  have hm : Measurable m := measurableMean ρ hg
  have hSet : MeasurableSet {p : Y × X | g p = m p.1} :=
    measurableSet_eq_fun hg (hm.comp measurable_fst)
  obtain ⟨x₀, hx₀⟩ := ((Measure.ae_ae_comm hSet).mp (Measure.ae_ae_of_ae_prod hAE)).exists
  refine ⟨fun y => f (y, x₀), hf.comp measurable_prodMk_right, ?_⟩
  filter_upwards [hAE, (measurePreserving_fst (μ := β) (ν := ρ)).quasiMeasurePreserving.ae hx₀]
    with p hp hp'
  exact he.injective (Real.arctan_injective (add_right_cancel (hp'.trans hp.symm)))

end

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2 in
theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro L R X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ β hρ hErg μ ν hμ hν hNS hModel hStat
  letI : SMulInvariantMeasure (L × R) X (ρ : Measure X) := hρ
  obtain ⟨ξ, hξ, hμξ, hξμ⟩ := hμ
  obtain ⟨ζ, hζ, hνζ, hζν⟩ := hν
  letI := hξ
  letI := hζ
  have hLeft := jointHaarLeft hμξ hξμ hνζ hζν
  obtain ⟨hL, hR⟩ := marginalStationarity (μ : Measure L) (ν : Measure R) β hLeft hNS
    hModel.2.2 hStat
  refine ⟨hL, hR, ?_⟩
  intro C _ _ f hf hinv
  rcases hinv with hinv | hinv
  · exact descent (MonoidHom.inr L R) (measurable_const.prodMk measurable_id) (ν : Measure R)
      (β : Measure Y) (ρ : Measure X) hErg.2 (haarLeft hνζ hζν) hNS hR
      (fun a => ⟨a.2, (a.1, 1), by ext <;> simp, fun r => by
        show (a.1 * 1, 1 * r) = (1 * a.1, r * 1)
        simp⟩) hModel.2.2 hf hinv
  · exact descent (MonoidHom.inl L R) (measurable_id.prodMk measurable_const) (μ : Measure L)
      (β : Measure Y) (ρ : Measure X) hErg.1 (haarLeft hμξ hξμ) hNS hL
      (fun a => ⟨a.1, (1, a.2), by ext <;> simp, fun l => by
        show (1 * l, a.2 * 1) = (l * 1, 1 * a.2)
        simp⟩) hModel.2.2 hf hinv

end Child1

namespace Child2

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter
open scoped ENNReal ProbabilityTheory

theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro A Y W _ _ _ _ _ _ _ _ _ β η F D reflect hF hD hMeanF hMeanD hCovF hCovD
  have hApply (s : Set W) (hs : MeasurableSet s) :
      ∀ᵐ y ∂(β : Measure Y), (F y : Measure W) s = (D y : Measure W) s := by
    let f : Y → ℝ := fun y => (F y : Measure W).real s
    let d : Y → ℝ := fun y => (D y : Measure W).real s
    have hf : Measurable f :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hF)).ennreal_toReal
    have hd : Measurable d :=
      ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hD)).ennreal_toReal
    have hfB (y : Y) : |f y| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ f y from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
    have hdB (y : Y) : |d y| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ d y from ENNReal.toReal_nonneg)]
      exact measureReal_le_one
    have hMoment (a : A) : (∫ y, f (a • y) ∂(β : Measure Y)) =
        (∫ y, d (a • y) ∂(β : Measure Y)) := by
      have ha : Measurable (a • · : W → W) := measurable_const_smul a
      have hsa := hs.preimage ha
      have hF' : (fun y => f (a • y)) =ᵐ[(β : Measure Y)]
          fun y => (F y : Measure W).real ((a • ·) ⁻¹' s) := by
        filter_upwards [hCovF a] with y hy
        change (F (a • y) : Measure W).real s = _
        simp only [Measure.real, hy, Measure.map_apply ha hs]
      have hD' : (fun y => d (a • y)) =ᵐ[(β : Measure Y)]
          fun y => (D y : Measure W).real ((a • ·) ⁻¹' s) := by
        filter_upwards [hCovD a] with y hy
        change (D (a • y) : Measure W).real s = _
        simp only [Measure.real, hy, Measure.map_apply ha hs]
      rw [integral_congr_ae hF', integral_congr_ae hD', hMeanF _ hsa, hMeanD _ hsa]
    have boundedIntegrable (g : Y → ℝ) (hg : Measurable g) (hB : ∀ y, |g y| ≤ 1)
        (a : A) : Integrable (fun y => g (a • y)) (β : Measure Y) :=
      (integrable_const (1 : ℝ)).mono'
        (hg.comp (measurable_const_smul a)).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hB (a • y))
    have hz := reflect (fun y => f y - d y) (hf.sub hd)
      ⟨2, fun y => (abs_sub _ _).trans (by linarith [hfB y, hdB y])⟩ 0 (fun a => by
        rw [integral_sub (boundedIntegrable f hf hfB a) (boundedIntegrable d hd hdB a),
          hMoment a, sub_self, abs_zero])
    filter_upwards [hz] with y hy
    have hEq : f y = d y := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hy (abs_nonneg _)))
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq
  obtain ⟨S, hSc, hSgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := W)
  let T := generateSetAlgebra S
  have hTc : T.Countable := countable_generateSetAlgebra hSc
  have hTgen : ‹MeasurableSpace W› = MeasurableSpace.generateFrom T :=
    hSgen.trans generateFrom_generateSetAlgebra_eq.symm
  have hTpi : IsPiSystem T := fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have hAll : ∀ᵐ y ∂(β : Measure Y), ∀ s ∈ T,
      (F y : Measure W) s = (D y : Measure W) s := by
    rw [ae_ball_iff hTc]
    intro s hs
    apply hApply s
    rw [hTgen]
    exact MeasurableSpace.measurableSet_generateFrom hs
  filter_upwards [hAll] with y hy
  apply Subtype.ext
  letI : IsProbabilityMeasure (F y : Measure W) := (F y).prop
  letI : IsProbabilityMeasure (D y : Measure W) := (D y).prop
  exact ext_of_generate_finite (μ := (F y : Measure W)) (ν := (D y : Measure W))
    T hTgen hTpi hy (by simp)

end Child2

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.main Child0.result Child1.result Child2.result
