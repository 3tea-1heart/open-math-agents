import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private def position {C : Type} [Mul C] (w : Walk C) (n : ℕ) : C :=
  Nat.rec w.1 (fun i x => x * w.2 i) n

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def Bounded {X : Type} (f : X → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x, |f x| ≤ K

private def Harmonic {C : Type} [Mul C] [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (u : C → ℝ) : Prop :=
  ∀ p, (∫ z, u (p * z) ∂(μ : Measure C)) = u p

private def HaarPair {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) : Prop :=
  (μ : Measure C) ≪ m ∧ m ≪ (μ : Measure C)

private noncomputable def walkMoment {C : Type} [Mul C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (f : Walk C → ℝ) (p : C) : ℝ :=
  ∫ w, f (translate p w) ∂walkLaw μ

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private structure WalkFactor {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) where
  Space : Type
  measurableSpace : MeasurableSpace Space
  standardBorel : @StandardBorelSpace Space measurableSpace
  action : MulAction C Space
  measurableAction : @MeasurableSMul₂ C Space action.toSMul _ measurableSpace
  project : Walk C → Space
  measurableProject : @Measurable (Walk C) Space _ measurableSpace project
  shiftFixed : (fun w => project (advance w)) =ᵐ[walkLaw μ] project
  equivariant :
    letI := action
    ∀ p : C, (fun w => project (translate p w)) =ᵐ[walkLaw μ] fun w => p • project w
  lift :
    letI := measurableSpace
    ∀ f : Walk C → ℝ, Measurable f → Bounded f →
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f →
      ∃ g : Space → ℝ, Measurable g ∧ Bounded g ∧ f =ᵐ[walkLaw μ] g ∘ project

private theorem bounded_integrable {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private theorem measurable_translate {C : Type} [Mul C] [MeasurableSpace C]
    [MeasurableMul₂ C] :
    Measurable (fun v : C × Walk C => translate v.1 v.2) :=
  (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)

private theorem stationaryMoment {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (h : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) (hb : Bounded f)
    (hs : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) :
    Harmonic μ (walkMoment μ f) := by
  obtain ⟨K, hK⟩ := hb
  intro p
  let F : Walk C → ℝ := fun w => f (translate p w)
  have hF : Measurable F := hf.comp (h.translateQMP p).measurable
  have hsmul : Measurable (fun v : C × Walk C => translate v.1 v.2) := measurable_translate
  have hfub : Integrable (fun v : C × Walk C => F (translate v.1 v.2))
      ((μ : Measure C).prod (walkLaw μ)) :=
    bounded_integrable (hF.comp hsmul) K (fun v => hK _)
  have hShift : (fun w => F (advance w)) =ᵐ[walkLaw μ] F := by
    filter_upwards [(h.translateQMP p).ae_eq_comp hs] with w hw
    simpa only [F, Function.comp_apply, advance, translate, mul_assoc] using hw
  calc
    (∫ z, walkMoment μ f (p * z) ∂(μ : Measure C)) =
        ∫ v : C × Walk C, F (translate v.1 v.2) ∂((μ : Measure C).prod (walkLaw μ)) := by
      rw [integral_prod _ hfub]
      simp only [walkMoment, F, translate, mul_assoc]
    _ = ∫ w, F w ∂(walkLaw μ).map advance := by
      rw [h.advanceMap, integral_map hsmul.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ w, F (advance w) ∂walkLaw μ := by
      rw [integral_map h.advanceQMP.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = walkMoment μ f p := integral_congr_ae hShift

/-- Product measure for the initial position and the independent increments. -/
def H1 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ

/-- The two martingale limits for shift-invariant path observables and harmonic functions. -/
def H2 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ →
    (∀ f : Walk C → ℝ, Measurable f → Bounded f →
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f →
      ∀ᵐ w ∂walkLaw μ,
        Tendsto (fun n => walkMoment μ f (position w n)) atTop (𝓝 (f w))) ∧
    (∀ u : C →ᵇ ℝ, Harmonic μ u →
      ∃ f : Walk C → ℝ, Measurable f ∧ Bounded f ∧
        (fun w => f (advance w)) =ᵐ[walkLaw μ] f ∧ ∀ p, walkMoment μ f p = u p)

/-- Standard Borel realization of the shift-invariant factor of the path space.
The shift commutes with the group translations. Its fixed observables form an
invariant subalgebra of the essentially bounded functions. Proposition 3.3
and Section 3 of Chapter 3 in Houdayer give the equivariant realization.
Clipping a representative gives the everywhere bound required by the lift. -/
def H3 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], HaarPair μ m → WalkLaws μ → Nonempty (WalkFactor μ)

/-- Averaging a bounded measurable function against a law with Haar density is continuous. -/
def H4 : Prop :=
  ∀ (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure], (μ : Measure C) ≪ m →
    ∀ v : C → ℝ, Measurable v → Bounded v →
      Continuous (fun p => ∫ z, v (p * z) ∂(μ : Measure C))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 C gC tC tgC lcC scC t2C msC bC μ hEq
  obtain ⟨m, hm, hμ, hmμ⟩ := hEq
  let := hm
  have hPair : HaarPair μ m := ⟨hμ, hmμ⟩
  have hLaw := h1 C μ m hPair
  obtain ⟨hLimit, hRepresent⟩ := h2 C μ m hPair hLaw
  obtain ⟨B⟩ := h3 C μ m hPair hLaw
  let : MeasurableSpace B.Space := B.measurableSpace
  let : MulAction C B.Space := B.action
  let : MeasurableSMul₂ C B.Space := B.measurableAction
  have hπ : Measurable B.project := B.measurableProject
  let η : Measure B.Space := (walkLaw μ).map B.project
  let : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map hπ.aemeasurable
  have hmap (p : C) : η.map (p • ·) = ((walkLaw μ).map (translate p)).map B.project := by
    rw [show η = (walkLaw μ).map B.project from rfl,
      Measure.map_map (measurable_const_smul p) hπ,
      Measure.map_map hπ (hLaw.translateQMP p).measurable]
    exact Measure.map_congr (B.equivariant p).symm
  have hNonsingular (p : C) : Measure.QuasiMeasurePreserving (p • ·) η η := by
    refine ⟨measurable_const_smul p, ?_⟩
    rw [hmap]
    exact Measure.AbsolutelyContinuous.map (hLaw.translateQMP p).absolutelyContinuous hπ
  let ηp : ProbabilityMeasure B.Space := ⟨η, inferInstance⟩
  have hMoment (g : B.Space → ℝ) (hg : Measurable g) (p : C) :
      walkMoment μ (g ∘ B.project) p = ∫ b, g (p • b) ∂η := by
    have hg' : Measurable (fun b => g (p • b)) := hg.comp (measurable_const_smul p)
    rw [show η = (walkLaw μ).map B.project from rfl,
      integral_map hπ.aemeasurable hg'.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [B.equivariant p] with w hw
    exact congrArg g hw
  refine ⟨?model, ?isModel⟩
  case model =>
    constructor
    case Space => exact B.Space
    case measurableSpace => exact B.measurableSpace
    case standardBorel => exact B.standardBorel
    case action => exact B.action
    case measurableAction => exact B.measurableAction
    case law => exact ηp
    case nonsingular => exact hNonsingular
  case isModel =>
    constructor
    · intro g hg hgb
      change Measurable g at hg
      change Bounded g at hgb
      let f := g ∘ B.project
      have hf : Measurable f := hg.comp hπ
      obtain ⟨K, hK⟩ := hgb
      have hfb : Bounded f := ⟨K, fun w => hK (B.project w)⟩
      have hfix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f := by
        filter_upwards [B.shiftFixed] with w hw
        exact congrArg g hw
      have hH := stationaryMoment μ hLaw hf hfb hfix
      have hMeas : Measurable (walkMoment μ f) := by
        exact ((hf.comp measurable_translate).stronglyMeasurable.integral_prod_right'
          (ν := walkLaw μ)).measurable
      have hBound (p : C) : |walkMoment μ f p| ≤ K := by
        rw [← Real.norm_eq_abs]
        have hN : ∀ᵐ w ∂walkLaw μ, ‖f (translate p w)‖ ≤ K :=
          Filter.Eventually.of_forall fun w => by
            simpa [Real.norm_eq_abs, f] using hK (B.project (translate p w))
        simpa [walkMoment] using norm_integral_le_of_norm_le_const hN
      have hCont : Continuous (walkMoment μ f) := by
        have hMean : (fun p => ∫ z, walkMoment μ f (p * z) ∂(μ : Measure C)) =
            walkMoment μ f := funext hH
        rw [← hMean]
        exact h4 C μ m hμ (walkMoment μ f) hMeas ⟨K, hBound⟩
      let u := BoundedContinuousFunction.mkOfBound ⟨walkMoment μ f, hCont⟩ (K + K)
        (fun x y => (Real.dist_eq _ _).trans_le ((abs_sub _ _).trans (add_le_add (hBound x) (hBound y))))
      have hu : ∀ p, u p = walkMoment μ f p := by
        intro p
        rfl
      exact ⟨u, fun p => (hMoment g hg p).symm.trans (hu p).symm, hH⟩
    · intro u hu
      obtain ⟨f, hf, hb, hfix, hRep⟩ := hRepresent u hu
      obtain ⟨g, hg, hgb, heq⟩ := B.lift f hf hb hfix
      exact ⟨g, hg, hgb, fun p => (hMoment g hg p).symm.trans <|
        (integral_congr_ae ((hLaw.translateQMP p).ae_eq_comp heq.symm)).trans (hRep p)⟩
    · intro g hg hgb K hK
      change Measurable g at hg
      change Bounded g at hgb
      change ∀ p, |∫ b, g (p • b) ∂η| ≤ K at hK
      let f := g ∘ B.project
      have hf : Measurable f := hg.comp hπ
      obtain ⟨L, hL⟩ := hgb
      have hfb : Bounded f := ⟨L, fun w => hL (B.project w)⟩
      have hfix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f := by
        filter_upwards [B.shiftFixed] with w hw
        exact congrArg g hw
      change ∀ᵐ b ∂η, |g b| ≤ K
      refine (ae_map_iff hπ.aemeasurable (measurableSet_le hg.abs measurable_const)).2 ?_
      filter_upwards [hLimit f hf hfb hfix] with w hw
      apply le_of_tendsto hw.abs
      exact Filter.Eventually.of_forall fun n => by
        rw [hMoment g hg]
        exact hK (position w n)

end OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def HaarPair {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) : Prop :=
  (μ : Measure C) ≪ m ∧ m ≪ (μ : Measure C)

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private theorem splitIncrements {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (Measure.infinitePi fun _ : ℕ => (μ : Measure C)).map
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = walkLaw μ := by
  let P := Measure.infinitePi fun _ : ℕ => (μ : Measure C)
  let eval (n : ℕ) (w : ℕ → C) := w n
  let tail (w : ℕ → C) (n : ℕ) := w (n + 1)
  let M (n : ℕ) := MeasurableSpace.comap (eval n) (inferInstance : MeasurableSpace C)
  have hInd : iIndep M P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => (μ : Measure C))
      (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  have hLe (n : ℕ) : M n ≤ (inferInstance : MeasurableSpace (ℕ → C)) :=
    (measurable_pi_apply n).comap_le
  have hDisjoint : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by simp
  have hind := indep_iSup_of_disjoint hLe hInd hDisjoint
  have htail : MeasurableSpace.comap tail inferInstance = ⨆ n ∈ Set.range Nat.succ, M n := by
    rw [MeasurableSpace.comap_process_pi]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
    · exact le_iSup_of_le (n + 1) (le_iSup_of_le ⟨n, rfl⟩ le_rfl)
    · obtain ⟨n, rfl⟩ := hi
      exact le_iSup (fun j => M (j + 1)) n
  have hIndFun : IndepFun (eval 0) tail P := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    rw [htail]
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, M] using hind
  change P.map (fun w => (eval 0 w, tail w)) = walkLaw μ
  rw [hIndFun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)).aemeasurable]
  have h0 : P.map (eval 0) = (μ : Measure C) := Measure.infinitePi_map_eval _ _
  have htailMap : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  rw [h0, htailMap]
  rfl

theorem path_laws {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [MeasurableSpace C] [BorelSpace C] [MeasurableMul₂ C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure] (hPair : HaarPair μ m) : WalkLaws μ := by
  let smulWalk (p : C × Walk C) := translate p.1 p.2
  have hSmulWalk : Measurable smulWalk :=
    (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hShift : Measurable (advance : Walk C → Walk C) :=
    (measurable_fst.mul ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ fun n => (measurable_pi_apply (n + 1)).comp measurable_snd)
  have hLeft (p : C) : Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ) := by
    have hp : Measurable (p * · : C → C) := measurable_const_mul p
    have hMap : ((μ : Measure C).map (p * ·)) ≪ (μ : Measure C) := by
      have h := hPair.1.map hp
      rw [map_mul_left_eq_self m p] at h
      exact h.trans hPair.2
    refine ⟨(hp.comp measurable_fst).prodMk measurable_snd, ?_⟩
    change ((μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map
      (Prod.map (p * ·) id) ≪ walkLaw μ
    rw [← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id]
    exact hMap.prod (Measure.AbsolutelyContinuous.refl _)
  have hShiftMap : (walkLaw μ).map advance =
      ((μ : Measure C).prod (walkLaw μ)).map smulWalk := by
    let split (w : ℕ → C) : Walk C := (w 0, fun n => w (n + 1))
    have hSplit : Measurable split := (measurable_pi_apply 0).prodMk
      (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1))
    have hp : Measurable (Prod.map (id : C → C) split) := measurable_id.prodMap hSplit
    have hmapSplit : (walkLaw μ).map (Prod.map id split) =
        (μ : Measure C).prod (walkLaw μ) := by
      change ((μ : Measure C).prod
        (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map (Prod.map id split) =
        (μ : Measure C).prod (walkLaw μ)
      rw [← Measure.map_prod_map _ _ measurable_id hSplit, Measure.map_id]
      exact congrArg ((μ : Measure C).prod) (splitIncrements μ)
    rw [← hmapSplit, Measure.map_map hSmulWalk hp]
    rfl
  refine ⟨hLeft, ⟨hShift, ?_⟩, hShiftMap⟩
  rw [hShiftMap]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hSmulWalk hs, Measure.prod_apply (hSmulWalk hs)]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply Filter.Eventually.of_forall
  intro p
  change (walkLaw μ) (translate p ⁻¹' s) = 0
  rw [← Measure.map_apply (hLeft p).measurable hs]
  exact (hLeft p).absolutelyContinuous hz

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair
  obtain ⟨hLeft, hAdvance, hMap⟩ := path_laws μ m hPair
  constructor
  · exact hLeft
  · exact hAdvance
  · exact hMap

end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private abbrev Walk (C : Type) := C × (ℕ → C)

private def translate {C : Type} [Mul C] (p : C) (w : Walk C) : Walk C :=
  (p * w.1, w.2)

private def advance {C : Type} [Mul C] (w : Walk C) : Walk C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private def position {C : Type} [Mul C] (w : Walk C) (n : ℕ) : C :=
  Nat.rec w.1 (fun i x => x * w.2 i) n

private noncomputable def walkLaw {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Measure (Walk C) :=
  (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))

private instance {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    IsProbabilityMeasure (walkLaw μ) := by
  unfold walkLaw
  infer_instance

private def Bounded {X : Type} (f : X → ℝ) : Prop :=
  ∃ K : ℝ, ∀ x, |f x| ≤ K

private def Harmonic {C : Type} [Mul C] [MeasurableSpace C] (μ : ProbabilityMeasure C)
    (u : C → ℝ) : Prop :=
  ∀ p, (∫ z, u (p * z) ∂(μ : Measure C)) = u p

private noncomputable def walkMoment {C : Type} [Mul C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (f : Walk C → ℝ) (p : C) : ℝ :=
  ∫ w, f (translate p w) ∂walkLaw μ

private structure WalkLaws {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) : Prop where
  translateQMP : ∀ p : C, Measure.QuasiMeasurePreserving (translate p) (walkLaw μ) (walkLaw μ)
  advanceQMP : Measure.QuasiMeasurePreserving advance (walkLaw μ) (walkLaw μ)
  advanceMap : (walkLaw μ).map advance =
    ((μ : Measure C).prod (walkLaw μ)).map (fun pw : C × Walk C => translate pw.1 pw.2)

private theorem splitIncrements {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (Measure.infinitePi fun _ : ℕ => (μ : Measure C)).map
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = walkLaw μ := by
  let P := Measure.infinitePi fun _ : ℕ => (μ : Measure C)
  let eval (n : ℕ) (w : ℕ → C) := w n
  let tail (w : ℕ → C) (n : ℕ) := w (n + 1)
  let M (n : ℕ) := MeasurableSpace.comap (eval n) (inferInstance : MeasurableSpace C)
  have hInd : iIndep M P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => (μ : Measure C))
      (X := fun _ x => x) (fun _ => measurable_id)).iIndep
  have hLe (n : ℕ) : M n ≤ (inferInstance : MeasurableSpace (ℕ → C)) :=
    (measurable_pi_apply n).comap_le
  have hDisjoint : Disjoint ({0} : Set ℕ) (Set.range Nat.succ) := by simp
  have hind := indep_iSup_of_disjoint hLe hInd hDisjoint
  have htail : MeasurableSpace.comap tail inferInstance = ⨆ n ∈ Set.range Nat.succ, M n := by
    rw [MeasurableSpace.comap_process_pi]
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun i => iSup_le fun hi => ?_)
    · exact le_iSup_of_le (n + 1) (le_iSup_of_le ⟨n, rfl⟩ le_rfl)
    · obtain ⟨n, rfl⟩ := hi
      exact le_iSup (fun j => M (j + 1)) n
  have hIndFun : IndepFun (eval 0) tail P := by
    apply (IndepFun_iff_Indep _ _ _).mpr
    rw [htail]
    simpa only [Set.mem_singleton_iff, iSup_iSup_eq_left, M] using hind
  change P.map (fun w => (eval 0 w, tail w)) = walkLaw μ
  rw [hIndFun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)).aemeasurable]
  have h0 : P.map (eval 0) = (μ : Measure C) := Measure.infinitePi_map_eval _ _
  have htailMap : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective
  rw [h0, htailMap]
  rfl

open Filter Topology
open scoped BoundedContinuousFunction

private def coordinate {C : Type} (n : ℕ) (w : Walk C) : C :=
  match n with
  | 0 => w.1
  | n + 1 => w.2 n

private theorem measurable_coordinate {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (coordinate (C := C) n) := by
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private theorem coordinate_law {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    (walkLaw μ).map (fun w n => coordinate n w) =
      Measure.infinitePi (fun _ : ℕ => (μ : Measure C)) := by
  have hs : Measurable (fun w : ℕ → C => (w 0, fun n => w (n + 1))) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1))
  rw [← splitIncrements μ, Measure.map_map (measurable_pi_lambda _ measurable_coordinate) hs]
  have hc : (fun w n => coordinate (C := C) n w) ∘
      (fun w : ℕ → C => (w 0, fun n => w (n + 1))) = id := by
    funext w n
    cases n <;> rfl
  rw [hc, Measure.map_id]

private theorem iid_coordinate {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) :
    iIndepFun (coordinate (C := C)) (walkLaw μ) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_coordinate).mpr
  rw [coordinate_law]
  congr 1
  funext n
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => (μ : Measure C)) n,
    ← coordinate_law μ, Measure.map_map (measurable_pi_apply n)
      (measurable_pi_lambda _ measurable_coordinate)]
  rfl

private def history {C : Type} (n : ℕ) (w : Walk C) (i : Set.Iic n) : C :=
  coordinate i w

private def future {C : Type} (n : ℕ) (w : Walk C) (k : ℕ) : C :=
  w.2 (n + k)

private theorem measurable_history {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (history (C := C) n) :=
  measurable_pi_lambda _ fun i => measurable_coordinate i

private theorem measurable_future {C : Type} [MeasurableSpace C] (n : ℕ) :
    Measurable (future (C := C) n) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply (n + i)).comp measurable_snd

private theorem history_future_indep {C : Type} [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (n : ℕ) :
    IndepFun (history (C := C) n) (future n) (walkLaw μ) := by
  let M (i : ℕ) := MeasurableSpace.comap (coordinate (C := C) i) inferInstance
  have hDisjoint : Disjoint (Set.Iic n) (Set.range fun k : ℕ => n + k + 1) := by
    rw [Set.disjoint_left]
    rintro i hi ⟨k, rfl⟩
    simp only [Set.mem_Iic] at hi
    omega
  have hi := indep_iSup_of_disjoint (m := M)
    (fun i => (measurable_coordinate i).comap_le) (iid_coordinate μ).iIndep hDisjoint
  apply (IndepFun_iff_Indep _ _ _).mpr
  change Indep (MeasurableSpace.comap (fun w (i : Set.Iic n) => coordinate (C := C) i w) _)
    (MeasurableSpace.comap (fun w (k : ℕ) => coordinate (C := C) (n + k + 1) w) _)
    (walkLaw μ)
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  change Indep (⨆ i : Set.Iic n, M i) (⨆ k : ℕ, M (n + k + 1)) (walkLaw μ)
  have hL : (⨆ i : Set.Iic n, M i) = ⨆ k ∈ Set.Iic n, M k := by
    refine le_antisymm (iSup_le fun i => ?_) (iSup_le fun i => iSup_le fun hi' => ?_)
    · exact le_iSup_of_le i (le_iSup_of_le i.property le_rfl)
    · exact le_iSup (fun j : Set.Iic n => M j) ⟨i, hi'⟩
  have hR : (⨆ k : ℕ, M (n + k + 1)) = ⨆ k ∈ Set.range (fun k : ℕ => n + k + 1), M k := by
    refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun i => iSup_le fun hi' => ?_)
    · exact le_iSup_of_le (n + k + 1) (le_iSup_of_le ⟨k, rfl⟩ le_rfl)
    · obtain ⟨k, rfl⟩ := hi'
      exact le_iSup (fun k => M (n + k + 1)) k
  rwa [hL, hR]

private theorem future_law {C : Type} [MeasurableSpace C] (μ : ProbabilityMeasure C) (n : ℕ) :
    (walkLaw μ).map (future n) = Measure.infinitePi (fun _ : ℕ => (μ : Measure C)) := by
  let indices (k : ℕ) := n + k + 1
  have hI : Function.Injective indices := by
    intro a b h
    dsimp [indices] at h
    omega
  have hc : future (C := C) n =
      (fun w : ℕ → C => fun k => w (indices k)) ∘ (fun w k => coordinate k w) := rfl
  rw [hc, ← Measure.map_map
    (measurable_pi_lambda _ fun k => measurable_pi_apply (indices k))
    (measurable_pi_lambda _ measurable_coordinate), coordinate_law,
    Measure.map_infinitePi_infinitePi_of_inj hI]

private def endpoint {C : Type} [Mul C] : (n : ℕ) → (Set.Iic n → C) → C
  | 0, h => h ⟨0, by simp⟩
  | n + 1, h => endpoint n (fun i => h ⟨i, Set.mem_Iic.mpr ((Set.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩) *
      h ⟨n + 1, by simp⟩

private theorem endpoint_history {C : Type} [Mul C] (w : Walk C) (n : ℕ) :
    endpoint n (history n w) = position w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change endpoint n (history n w) * w.2 n = position w n * w.2 n
    rw [ih]

private theorem measurable_endpoint {C : Type} [Mul C] [MeasurableSpace C]
    [MeasurableMul₂ C] (n : ℕ) : Measurable (endpoint (C := C) n) := by
  induction n with
  | zero => exact measurable_pi_apply (⟨0, by simp⟩ : Set.Iic (0 : ℕ))
  | succ n ih =>
    let take (h : Set.Iic (n + 1) → C) (i : Set.Iic n) := h
      ⟨i, Set.mem_Iic.mpr ((Set.mem_Iic.mp i.2).trans (Nat.le_succ n))⟩
    have ht : Measurable take :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply _)
    exact (ih.comp ht).mul (measurable_pi_apply (⟨n + 1, by simp⟩ : Set.Iic (n + 1)))

private theorem bounded_integrable {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private theorem condExp_indep_integral {Ω A D : Type} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → A) (Y : Ω → D) (hX : Measurable X) (hY : Measurable Y)
    (hI : IndepFun X Y P) (f : A × D → ℝ) (hf : Measurable f) (K : ℝ)
    (hb : ∀ v, |f v| ≤ K) :
    (fun w => ∫ y, f (X w, y) ∂P.map Y) =ᵐ[P]
      P[fun w => f (X w, Y w) | MeasurableSpace.comap X inferInstance] := by
  let q : A → ℝ := fun x => ∫ y, f (x, y) ∂P.map Y
  let : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  let : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hq : Measurable q := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hqB (x : A) : |q x| ≤ K := by
    rw [← Real.norm_eq_abs]
    simpa [q] using norm_integral_le_of_norm_le_const (μ := P.map Y) (f := fun y => f (x, y))
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hb (x, y))
  have hfI : Integrable (fun w => f (X w, Y w)) P :=
    bounded_integrable (hf.comp (hX.prodMk hY)) K (fun w => hb (X w, Y w))
  have hRestrict (s : Set A) :
      Integrable f ((P.map X).restrict s |>.prod (P.map Y)) :=
    bounded_integrable hf K hb
  have hMap := hI.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hfI
    (fun _ _ _ => (bounded_integrable (hq.comp hX) K (fun w => hqB (X w))).integrableOn) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ _
    change (∫ w in X ⁻¹' s, q (X w) ∂P) = _
    rw [← setIntegral_map hs hq.aestronglyMeasurable hX.aemeasurable]
    change (∫ x in s, ∫ y, f (x, y) ∂P.map Y ∂P.map X) = _
    rw [← integral_prod _ (hRestrict s), Measure.restrict_prod_eq_prod_univ,
      ← hMap, setIntegral_map (hs.prod MeasurableSet.univ)
        hf.aestronglyMeasurable (hX.prodMk hY).aemeasurable]
    simp [Set.mk_preimage_prod]
  · exact (hq.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable


private def walkFiltration {C : Type} [MeasurableSpace C] :
    Filtration ℕ (inferInstance : MeasurableSpace (Walk C)) where
  seq n := MeasurableSpace.comap (history (C := C) n) inferInstance
  mono' i j hij := by
    change MeasurableSpace.comap (fun w (k : Set.Iic i) => coordinate (C := C) k w) _ ≤
      MeasurableSpace.comap (fun w (k : Set.Iic j) => coordinate (C := C) k w) _
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    exact iSup_le fun k => le_iSup_of_le
      (⟨k, Set.mem_Iic.mpr ((Set.mem_Iic.mp k.property).trans hij)⟩ : Set.Iic j) le_rfl
  le' n := (measurable_history n).comap_le

private theorem measurable_history_filtration {C : Type} [MeasurableSpace C] (n : ℕ) :
    @Measurable (Walk C) (Set.Iic n → C) (walkFiltration n) _ (history n) :=
  Measurable.of_comap_le le_rfl

private theorem walkFiltration_sup {C : Type} [MeasurableSpace C] :
    (⨆ n, (walkFiltration (C := C)) n) = (inferInstance : MeasurableSpace (Walk C)) := by
  refine le_antisymm (iSup_le fun n => walkFiltration.le n) ?_
  have hCoord (i : ℕ) : @Measurable (Walk C) C (⨆ n, walkFiltration (C := C) n) _
      (coordinate i) :=
    ((measurable_pi_apply (⟨i, by simp⟩ : Set.Iic i)).comp (measurable_history_filtration i)).mono
      (le_iSup (fun n => walkFiltration (C := C) n) i) le_rfl
  have hId : @Measurable (Walk C) (Walk C) (⨆ n, walkFiltration (C := C) n) _ id := by
    let : MeasurableSpace (Walk C) := ⨆ n, walkFiltration (C := C) n
    have hHead : Measurable (coordinate (C := C) 0) := hCoord 0
    have hTail : Measurable (fun w : Walk C => fun i : ℕ => coordinate (i + 1) w) :=
      measurable_pi_lambda _ fun i => hCoord (i + 1)
    exact hHead.prodMk hTail
  have hLe : MeasurableSpace.comap (id : Walk C → Walk C)
      (inferInstance : MeasurableSpace (Walk C)) ≤ ⨆ n, walkFiltration (C := C) n :=
    measurable_iff_comap_le.mp hId
  simpa only [MeasurableSpace.comap_id] using hLe

private theorem advance_iterate {C : Type} [Mul C] (n : ℕ) (w : Walk C) :
    advance^[n] w = (position w n, future n w) := by
  induction n with
  | zero =>
    apply Prod.ext
    · rfl
    · funext i
      simp [future, Function.iterate_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Prod.ext
    · rfl
    · funext i
      change w.2 (n + (i + 1)) = w.2 (n + 1 + i)
      exact congrArg w.2 (show n + (i + 1) = n + 1 + i by omega)

private theorem position_advance {C : Type} [Mul C] (n : ℕ) (w : Walk C) :
    position (advance w) n = position w (n + 1) := by
  simpa only [advance_iterate] using congrArg Prod.fst
    (Function.iterate_succ_apply advance n w).symm

private theorem fixed_iterate {C : Type} [Group C] [MeasurableSpace C]
    (μ : ProbabilityMeasure C) (hL : WalkLaws μ) {f : Walk C → ℝ}
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) (n : ℕ) :
    (fun w => f (advance^[n] w)) =ᵐ[walkLaw μ] f := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n ih =>
    filter_upwards [(hL.advanceQMP.iterate n).ae_eq_comp hFix, ih] with w h1 h2
    simpa only [Function.iterate_succ_apply', Function.comp_apply] using h1.trans h2

private theorem moment_condExp {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ w, |f w| ≤ K)
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) (n : ℕ) :
    (fun w => walkMoment μ f (position w n)) =ᵐ[walkLaw μ] (walkLaw μ)[f | walkFiltration n] := by
  let F := fun v : (Set.Iic n → C) × (ℕ → C) =>
    f (endpoint n v.1 * v.2 0, fun k => v.2 (k + 1))
  let split := fun w : ℕ → C => (w 0, fun i => w (i + 1))
  have hSplit : Measurable split := (measurable_pi_apply 0).prodMk
    (measurable_pi_lambda _ fun i => measurable_pi_apply (i + 1))
  have hEval : Measurable (fun v : (Set.Iic n → C) × (ℕ → C) =>
      translate (endpoint n v.1) (split v.2)) :=
    ((measurable_endpoint n |>.comp measurable_fst).mul
      ((measurable_pi_apply 0).comp measurable_snd)).prodMk
        (measurable_pi_lambda _ fun k => (measurable_pi_apply (k + 1)).comp measurable_snd)
  have hF : Measurable F := hf.comp hEval
  have hCond := condExp_indep_integral (walkLaw μ) (history n) (future n)
    (measurable_history n) (measurable_future n) (history_future_indep μ n)
    F hF K (fun v => hK _)
  have hEq : (fun w => F (history n w, future n w)) =ᵐ[walkLaw μ] f := by
    filter_upwards [fixed_iterate μ hL hFix (n + 1)] with w hw
    rw [Function.iterate_succ_apply', advance_iterate] at hw
    simpa only [F, endpoint_history, advance, future] using hw
  change (fun w => walkMoment μ f (position w n)) =ᵐ[walkLaw μ]
    (walkLaw μ)[f | MeasurableSpace.comap (history n) inferInstance]
  refine (Filter.EventuallyEq.of_eq (funext fun w => ?_)).trans
    (hCond.trans (condExp_congr_ae hEq))
  change walkMoment μ f (position w n) = ∫ y, F (history n w, y) ∂(walkLaw μ).map (future n)
  rw [future_law, walkMoment, ← splitIncrements μ]
  have hMeas : Measurable fun v => f (translate (position w n) v) :=
    hf.comp (hL.translateQMP _).measurable
  rw [integral_map hSplit.aemeasurable hMeas.aestronglyMeasurable]
  simp only [F, endpoint_history, translate, split]

private theorem observe_limit {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    {f : Walk C → ℝ} (hf : Measurable f) (hb : Bounded f)
    (hFix : (fun w => f (advance w)) =ᵐ[walkLaw μ] f) :
    ∀ᵐ w ∂walkLaw μ,
      Tendsto (fun n => walkMoment μ f (position w n)) atTop (𝓝 (f w)) := by
  obtain ⟨K, hK⟩ := hb
  have hInt : Integrable f (walkLaw μ) := bounded_integrable hf K hK
  have hMeas : StronglyMeasurable[⨆ n, walkFiltration n] f := by
    rw [walkFiltration_sup]
    exact hf.stronglyMeasurable
  filter_upwards [hInt.tendsto_ae_condExp hMeas,
    ae_all_iff.mpr (fun n => moment_condExp μ hL hf hK hFix n)] with w hw heq
  exact (funext heq).symm ▸ hw

private theorem harmonic_martingale {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) {v : C → ℝ}
    (hv : Measurable v) {K : ℝ} (hK : ∀ p, |v p| ≤ K) (hH : Harmonic μ v) :
    Martingale (fun n w => v (position w n)) walkFiltration (walkLaw μ) := by
  have hAdapt (n : ℕ) : StronglyMeasurable[walkFiltration n]
      (fun w => v (position w n)) := by
    have h := (hv.comp (measurable_endpoint n)).comp (measurable_history_filtration n)
    simpa only [Function.comp_def, endpoint_history] using h.stronglyMeasurable
  refine martingale_nat hAdapt (fun n => bounded_integrable ((hAdapt n).measurable.mono
    (walkFiltration.le n) le_rfl) K (fun w => hK _)) (fun n => ?_)
  let F := fun a : (Set.Iic n → C) × (ℕ → C) => v (endpoint n a.1 * a.2 0)
  have hF : Measurable F :=
    hv.comp (((measurable_endpoint n).comp measurable_fst).mul
      ((measurable_pi_apply 0).comp measurable_snd))
  have hCond := condExp_indep_integral (walkLaw μ) (history n) (future n)
    (measurable_history n) (measurable_future n) (history_future_indep μ n)
    F hF K (fun a => hK _)
  have hEq (w : Walk C) : F (history n w, future n w) = v (position w (n + 1)) := by
    simp [F, endpoint_history, future, position]
  change (fun w => v (position w n)) =ᵐ[walkLaw μ]
    (walkLaw μ)[fun w => v (position w (n + 1)) | MeasurableSpace.comap (history n) inferInstance]
  simp_rw [hEq] at hCond
  refine (Filter.EventuallyEq.of_eq (funext fun w => ?_)).trans hCond
  change v (position w n) = ∫ y, F (history n w, y) ∂(walkLaw μ).map (future n)
  rw [future_law]
  simp only [F, endpoint_history]
  have hV : Measurable (fun z => v (position w n * z)) :=
    hv.comp (measurable_const_mul _)
  have hm : Measurable (fun y : ℕ → C => y 0) := measurable_pi_apply 0
  rw [← integral_map hm.aemeasurable hV.aestronglyMeasurable,
    Measure.infinitePi_map_eval]
  exact (hH (position w n)).symm


private theorem position_translate {C : Type} [Semigroup C] (p : C) (w : Walk C) (n : ℕ) :
    position (translate p w) n = p * position w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change position (translate p w) n * w.2 n = p * (position w n * w.2 n)
    rw [ih, mul_assoc]

private theorem harmonic_path_limit {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] (μ : ProbabilityMeasure C) (hL : WalkLaws μ)
    (u : C → ℝ) (hu : Measurable u) (K : ℝ) (hK0 : 0 ≤ K) (hK : ∀ x, |u x| ≤ K)
    (hH : Harmonic μ u) :
    ∃ f : Walk C → ℝ, Measurable f ∧ Bounded f ∧
      (fun w => f (advance w)) =ᵐ[walkLaw μ] f ∧ ∀ p, walkMoment μ f p = u p := by
  let P := walkLaw μ
  let U (n : ℕ) (w : Walk C) := u (position w n)
  have hM : Martingale U walkFiltration P := harmonic_martingale μ hu hK hH
  let g := walkFiltration.limitProcess U P
  have hg : Measurable g := Filtration.stronglyMeasurable_limit_process'.measurable
  have hLp (n : ℕ) : eLpNorm (U n) 1 P ≤ ENNReal.ofReal K := by
    simpa [P] using eLpNorm_le_of_ae_bound (p := 1) (μ := P) (f := U n)
      (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs, U] using hK (position w n))
  have hConv : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 (g w)) :=
    hM.submartingale.ae_tendsto_limitProcess hLp
  let f (w : Walk C) := max (-K) (min K (g w))
  have hf : Measurable f := measurable_const.max (measurable_const.min hg)
  have hfBound (w : Walk C) : |f w| ≤ K := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hfConv : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 (f w)) := by
    filter_upwards [hConv] with w hw
    have hb : |g w| ≤ K := le_of_tendsto hw.abs (Filter.Eventually.of_forall fun n => hK _)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hb
    simpa only [f, min_eq_right hhi, max_eq_right hlo] using hw
  have hFix : (fun w => f (advance w)) =ᵐ[P] f := by
    filter_upwards [hL.advanceQMP.ae hfConv, hfConv] with w hAdv hw
    have ht : Tendsto (fun n => U (n + 1) w) atTop (𝓝 (f w)) :=
      hw.comp (tendsto_add_atTop_nat 1)
    have hs : Tendsto (fun n => U (n + 1) w) atTop (𝓝 (f (advance w))) := by
      simpa only [U, position_advance] using hAdv
    exact tendsto_nhds_unique hs ht
  refine ⟨f, hf, ⟨K, hfBound⟩, hFix, fun p => ?_⟩
  have hp : Measurable (fun x => u (p * x)) := hu.comp (measurable_const_mul p)
  have hHp : Harmonic μ (fun x => u (p * x)) := by
    intro x
    simpa only [mul_assoc] using hH (p * x)
  have hMp : Martingale (fun n w => u (p * position w n)) walkFiltration P :=
    harmonic_martingale μ hp (fun x => hK (p * x)) hHp
  have hAve (n : ℕ) : (∫ w, u (p * position w n) ∂P) = u p := by
    calc
      (∫ w, u (p * position w n) ∂P) =
          ∫ w, P[(fun w => u (p * position w n)) | walkFiltration 0] w ∂P :=
        (integral_condExp (walkFiltration.le 0)).symm
      _ = ∫ w, u (p * w.1) ∂P :=
        integral_congr_ae (hMp.condExp_ae_eq (Nat.zero_le n))
      _ = ∫ x, u (p * x) ∂(μ : Measure C) := by
        rw [← integral_map measurable_fst.aemeasurable hp.aestronglyMeasurable]
        change (∫ x, u (p * x) ∂((μ : Measure C).prod
          (Measure.infinitePi fun _ : ℕ => (μ : Measure C))).map Prod.fst) = _
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      _ = u p := hH p
  have hTrans : ∀ᵐ w ∂P,
      Tendsto (fun n => u (p * position w n)) atTop (𝓝 (f (translate p w))) := by
    filter_upwards [(hL.translateQMP p).ae hfConv] with w hw
    simpa only [U, position_translate] using hw
  have hDCT := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => ((hMp.stronglyAdapted n).mono (walkFiltration.le n)).aestronglyMeasurable)
    (integrable_const K)
    (fun n => Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs] using hK (p * position w n)) hTrans
  exact tendsto_nhds_unique (by simpa only [hAve] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => u p) atTop (𝓝 (u p)))) hDCT |>.symm

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair hL
  obtain ⟨hLeft, hAdvance, hMap⟩ := hL
  have hLaw : WalkLaws μ := ⟨hLeft, hAdvance, hMap⟩
  constructor
  · intro f hf hb hFix
    with_unfolding_all exact observe_limit μ hLaw hf hb hFix
  · intro u hu
    exact harmonic_path_limit μ hLaw u u.continuous.measurable ‖u‖
      (norm_nonneg u) u.norm_coe_le_norm hu

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

open MeasureTheory Filter Topology TopologicalSpace Set
open scoped ENNReal

noncomputable section
local instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

private theorem measurable_limit_real {X : Type} [MeasurableSpace X]
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) :
    ∃ g : X → ℝ, Measurable g ∧
      ∀ x c, Tendsto (fun n => f n x) atTop (𝓝 c) → g x = c := by
  classical
  let s := {x | ∃ c, Tendsto (fun n => f n x) atTop (𝓝 c)}
  have hs : MeasurableSet s := measurableSet_exists_tendsto hf
  let g (x : X) := if h : x ∈ s then h.choose else 0
  have hlim (x : X) : Tendsto (fun n => s.indicator (f n) x) atTop (𝓝 (g x)) := by
    by_cases hx : x ∈ s
    · simpa only [g, dif_pos hx, indicator_of_mem hx] using hx.choose_spec
    · simp only [g, dif_neg hx, indicator_of_notMem hx, tendsto_const_nhds]
  exact ⟨g, measurable_of_tendsto_metrizable (fun n => (hf n).indicator hs)
    (tendsto_pi_nhds.mpr hlim), fun x c hc => by
      have hx : x ∈ s := ⟨c, hc⟩
      exact tendsto_nhds_unique (by simpa only [indicator_of_mem hx] using hlim x) hc⟩

private theorem tends_ae_subseq {X : Type} [MeasurableSpace X] {η : Measure X}
    {f : ℕ → Lp ℝ 1 η} {g : Lp ℝ 1 η} (h : Tendsto f atTop (𝓝 g)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂η, Tendsto (fun n => f (k n) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

private theorem closed_unit_bound {X : Type} [MeasurableSpace X] (η : Measure X) :
    IsClosed {f : Lp ℝ 1 η | ∀ᵐ x ∂η, |f x| ≤ 1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨k, -, hk⟩ := tends_ae_subseq hg
  have hbound : ∀ᵐ x ∂η, ∀ n, |f (k n) x| ≤ 1 :=
    ae_all_iff.mpr fun n => hf (k n)
  filter_upwards [hk, hbound] with x hx hb
  exact le_of_tendsto hx.abs (Eventually.of_forall hb)

private theorem integrable_bound {X : Type} [MeasurableSpace X] {η : Measure X}
    [IsFiniteMeasure η] {f : X → ℝ} (hf : Measurable f) (K : ℝ)
    (hK : ∀ x, |f x| ≤ K) : Integrable f η :=
  (integrable_const K).mono' hf.aestronglyMeasurable <|
    Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x

private noncomputable def nearIndex {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (r : ℝ) (hr : 0 < r) (x : X) : ℕ := by
  classical
  exact Nat.find (Metric.denseRange_iff.mp (denseRange_denseSeq X) x r hr)

private theorem nearIndex_dist {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (r : ℝ) (hr : 0 < r) (x : X) :
    dist x (denseSeq X (nearIndex r hr x)) < r := by
  classical
  exact Nat.find_spec (Metric.denseRange_iff.mp (denseRange_denseSeq X) x r hr)

private theorem nearIndex_measurable {X Y : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] [MeasurableSpace Y] {f : Y → X}
    (h : ∀ n, Measurable fun y => dist (f y) (denseSeq X n)) (r : ℝ) (hr : 0 < r) :
    Measurable (fun y => nearIndex r hr (f y)) := by
  classical
  exact measurable_find (fun y => Metric.denseRange_iff.mp (denseRange_denseSeq X) (f y) r hr)
    (fun n => measurableSet_lt (h n) measurable_const)

private def rate (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

private theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem near_tendsto {X : Type} [MetricSpace X] [SeparableSpace X]
    [Nonempty X] (x : X) :
    Tendsto (fun n => denseSeq X (nearIndex (rate n) (rate_pos n) x)) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) rate_zero
  rw [dist_comm]
  exact (nearIndex_dist _ _ _).le

local instance LpMeasurable {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    MeasurableSpace (Lp ℝ 1 η) := borel _

local instance {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    BorelSpace (Lp ℝ 1 η) := ⟨rfl⟩

private theorem measurable_lp_section {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [IsFiniteMeasure η] [MeasurableSpace.CountablyGenerated Y]
    (f : X × Y → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ xy, |f xy| ≤ K) :
    Measurable (fun x => ((memLp_one_iff_integrable.mpr
      (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y)))).toLp
      (fun y => f (x, y)) : Lp ℝ 1 η)) := by
  let F (x : X) : Lp ℝ 1 η := (memLp_one_iff_integrable.mpr
    (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y)))).toLp
      (fun y => f (x, y))
  change Measurable F
  have hDist (n : ℕ) : Measurable fun x => dist (F x) (denseSeq (Lp ℝ 1 η) n) := by
    let v := denseSeq (Lp ℝ 1 η) n
    have hEq (x : X) : dist (F x) v = (∫⁻ y, ‖f (x, y) - v y‖ₑ ∂η).toReal := by
      rw [Lp.dist_def, eLpNorm_one_eq_lintegral_enorm]
      unfold F
      congr 1
      apply lintegral_congr_ae
      filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        (integrable_bound (hf.comp (measurable_const.prodMk measurable_id)) K (fun y => hK (x, y))))] with y hy
      exact congrArg (fun z : ℝ => ‖z - v y‖ₑ) hy
    change Measurable (fun x => dist (F x) v)
    rw [funext hEq]
    exact ENNReal.measurable_toReal.comp ((hf.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).enorm.lintegral_prod_right')
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.mpr fun x => near_tendsto (F x))
  exact (measurable_of_countable (denseSeq (Lp ℝ 1 η))).comp
    (nearIndex_measurable hDist (rate n) (rate_pos n))

-- Fast measurable approximations provide one joint representative for all classes.
private theorem measurable_lp_representative {Y : Type} [MeasurableSpace Y]
    (η : Measure Y) [MeasurableSpace.CountablyGenerated Y] [IsFiniteMeasure η] :
    ∃ e : Lp ℝ 1 η × Y → ℝ, Measurable e ∧
      ∀ v : Lp ℝ 1 η, (fun y => e (v, y)) =ᵐ[η] v := by
  let a (n : ℕ) (v : Lp ℝ 1 η) :=
    denseSeq (Lp ℝ 1 η) (nearIndex (rate n) (rate_pos n) v)
  let f (n : ℕ) (p : Lp ℝ 1 η × Y) : ℝ := a n p.1 p.2
  have hf (n : ℕ) : Measurable (f n) := by
    have hm := (nearIndex_measurable (X := Lp ℝ 1 η) (Y := Lp ℝ 1 η) (f := id)
      (fun j => measurable_id.dist measurable_const) (rate n) (rate_pos n))
    exact measurable_from_prod_countable_right
      (f := fun p : ℕ × Y => (denseSeq (Lp ℝ 1 η) p.1) p.2)
      (fun j => (Lp.stronglyMeasurable (denseSeq (Lp ℝ 1 η) j)).measurable) |>.comp
        ((hm.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨e, he, hlim⟩ := measurable_limit_real f hf
  refine ⟨e, he, fun v => ?_⟩
  let B (n : ℕ) := (2 : ℝ≥0∞) * (1 / 2) ^ n
  have hB : ∑' n, B n ≠ ∞ := by
    simpa [B, div_eq_mul_inv, ENNReal.tsum_mul_left] using
      ENNReal.mul_ne_top (a := (2 : ℝ≥0∞)) (b := 2) (by simp) (by simp)
  have hC (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
      eLpNorm ((a n v : Y → ℝ) - (a m v : Y → ℝ)) 1 η < B N := by
    rw [← Lp.edist_def, edist_dist]
    have hnn : dist (a n v) v < rate n := by
      rw [dist_comm]
      exact nearIndex_dist _ _ _
    have hmm : dist v (a m v) < rate m := nearIndex_dist _ _ _
    have hrate : Antitone rate := by
      intro i j hij
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    have hh := (dist_triangle (a n v) v (a m v)).trans_lt
      (add_lt_add (hnn.trans_le (hrate hn)) (hmm.trans_le (hrate hm)))
    have hb : B N = ENNReal.ofReal (rate N + rate N) := by
      rw [← two_mul (rate N), ENNReal.ofReal_mul (by norm_num)]
      simp [B, rate, ENNReal.ofReal_pow, ENNReal.inv_pow]
    rw [hb]
    exact (ENNReal.ofReal_lt_ofReal_iff (add_pos (rate_pos N) (rate_pos N))).mpr hh
  have hc := Lp.ae_tendsto_of_cauchy_eLpNorm (μ := η) (p := 1)
    (f := fun n => (a n v : Y → ℝ)) (by
    intro n
    exact Lp.aestronglyMeasurable (a n v)) (by simp) hB hC
  obtain ⟨k, hk, hkv⟩ := tends_ae_subseq (near_tendsto v)
  filter_upwards [hc, hkv] with y hy hky
  obtain ⟨l, hl⟩ := hy
  have hv : l = v y := tendsto_nhds_unique (hl.comp hk.tendsto_atTop) hky
  exact (hlim (v, y) l hl).trans hv

private abbrev UnitBall {Y : Type} [MeasurableSpace Y] (η : Measure Y) :=
  {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1}

private instance {Y : Type} [MeasurableSpace Y] (η : Measure Y) :
    MeasurableSpace (UnitBall η) := inferInstanceAs (MeasurableSpace {v : Lp ℝ 1 η // _})

private theorem unitBall_standard {Y : Type} [MeasurableSpace Y]
    (η : Measure Y) [MeasurableSpace.CountablyGenerated Y] [IsFiniteMeasure η] :
    StandardBorelSpace (UnitBall η) := by
  change StandardBorelSpace {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1}
  haveI : IsCompletelyMetrizableSpace (Lp ℝ 1 η) :=
    MetricSpace.toIsCompletelyMetrizableSpace
  have : PolishSpace (Lp ℝ 1 η) := inferInstance
  letI : PolishSpace {v : Lp ℝ 1 η // ∀ᵐ y ∂η, |v y| ≤ 1} :=
    (closed_unit_bound η).polishSpace
  infer_instance

private def clip (K x : ℝ) : ℝ := max (-K) (min K x)

private theorem clip_bound {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {K x : ℝ} (h : |x| ≤ K) : clip K x = x := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp [clip, min_eq_right hu, max_eq_right hl]

private theorem measurable_clip (K : ℝ) : Measurable (clip K) :=
  measurable_const.max (measurable_const.min measurable_id)

private def encode {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsFiniteMeasure η]
    (f : Y → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) : UnitBall η :=
  let h := memLp_one_iff_integrable.mpr (integrable_bound hf 1 hb)
  ⟨h.toLp f, (MemLp.coeFn_toLp h).mono fun y hy => by simpa only [hy] using hb y⟩

private theorem encode_ae {Y : Type} [MeasurableSpace Y] {η : Measure Y} [IsFiniteMeasure η]
    (f : Y → ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1) :
    ((encode (η := η) f hf hb).1 : Y → ℝ) =ᵐ[η] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (integrable_bound hf 1 hb))

private theorem measurable_encode {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (η : Measure Y) [IsFiniteMeasure η] [MeasurableSpace.CountablyGenerated Y]
    (f : X × Y → ℝ) (hf : Measurable f) (hb : ∀ p, |f p| ≤ 1) :
    Measurable (fun x => encode (η := η) (fun y => f (x, y))
      (hf.comp (measurable_const.prodMk measurable_id)) (fun y => hb (x, y))) :=
  (measurable_lp_section η f hf 1 hb).subtype_mk

private theorem exists_ball_action {C : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] [MeasurableSpace.CountablyGenerated C]
    (η : Measure C) [IsFiniteMeasure η]
    (hq : ∀ g : C, Measure.QuasiMeasurePreserving (· * g) η η) :
    ∃ A : MulAction C (UnitBall η), @MeasurableSMul₂ C (UnitBall η) A.toSMul _ _ ∧
      letI := A
      ∀ (g : C) (v : UnitBall η), ((g • v).1 : C → ℝ) =ᵐ[η] fun p => v.1 (p * g) := by
  obtain ⟨e, he, hev⟩ := measurable_lp_representative η
  let f (xy : (C × UnitBall η) × C) := clip 1 (e (xy.1.2.1, xy.2 * xy.1.1))
  have hf : Measurable f := by
    exact (measurable_clip 1).comp (he.comp
      ((measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.mul (measurable_fst.comp measurable_fst))))
  have hb (xy) : |f xy| ≤ 1 := clip_bound zero_le_one _
  let act (g : C) (v : UnitBall η) := encode (η := η) (fun p => f ((g, v), p))
    (hf.comp (measurable_const.prodMk measurable_id)) (fun p => hb ((g, v), p))
  have hact (g : C) (v : UnitBall η) :
      ((act g v).1 : C → ℝ) =ᵐ[η] fun p => v.1 (p * g) := by
    refine (encode_ae _ _ _).trans ?_
    have hv : (fun y => clip 1 (e (v.1, y))) =ᵐ[η] (v.1 : C → ℝ) := by
      filter_upwards [hev v.1, v.2] with y hy hyb
      rw [hy, clip_eq hyb]
    exact (hq g).ae_eq_comp hv
  let A : MulAction C (UnitBall η) :=
    { smul := act
      one_smul := fun v => by
        change act 1 v = v
        exact Subtype.ext (Lp.ext (by simpa only [mul_one] using hact 1 v))
      mul_smul := fun g h v => by
        change act (g * h) v = act g (act h v)
        apply Subtype.ext
        apply Lp.ext
        refine (hact (g * h) v).trans ?_
        have hcomp := (hq g).ae_eq_comp (hact h v)
        have hh : (fun p => v.1 (p * (g * h))) =ᵐ[η]
            fun p => v.1 ((p * g) * h) :=
          Eventually.of_forall fun p => congrArg (v.1 : C → ℝ) (mul_assoc p g h).symm
        exact hh.trans (((hact g (act h v)).trans hcomp).symm) }
  exact ⟨A, ⟨measurable_encode η f hf hb⟩, hact⟩

-- The coordinates record the group translates of a dense family of fixed observables.
private theorem realize_factor {C X : Type} [Group C] [MeasurableSpace C]
    [MeasurableMul₂ C] [MeasurableSpace.CountablyGenerated C] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] [MulAction C X] [MeasurableSMul₂ C X]
    (μ : Measure C) [IsProbabilityMeasure μ] (η : Measure X) [IsProbabilityMeasure η]
    (hq : ∀ g : C, Measure.QuasiMeasurePreserving (· * g) μ μ)
    (ht : ∀ g : C, Measure.QuasiMeasurePreserving (g • · : X → X) η η)
    (shift : X → X) (hshift : Measurable shift)
    (hcomm : ∀ (p : C) (x : X), p • shift x = shift (p • x)) :
    ∃ B : Type, ∃ mB : MeasurableSpace B, ∃ _ : @StandardBorelSpace B mB,
      ∃ A : MulAction C B, ∃ _ : @MeasurableSMul₂ C B A.toSMul _ mB,
      letI := mB
      letI := A
      ∃ π : X → B, Measurable π ∧
        (fun x => π (shift x)) =ᵐ[η] π ∧
        (∀ p : C, (fun x => π (p • x)) =ᵐ[η] fun x => p • π x) ∧
        ∀ f : X → ℝ, Measurable f → (∃ K : ℝ, ∀ x, |f x| ≤ K) →
          (fun x => f (shift x)) =ᵐ[η] f →
          ∃ g : B → ℝ, Measurable g ∧ (∃ K : ℝ, ∀ b, |g b| ≤ K) ∧ f =ᵐ[η] g ∘ π := by
  classical
  let Obs := {f : X → ℝ // Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
    (fun x => f (shift x)) =ᵐ[η] f}
  let enc (f : Obs) : Lp ℝ 1 η := (encode f.1 f.2.1 f.2.2.1).1
  let D := Set.range enc
  have hD : Nonempty D := ⟨⟨enc ⟨fun _ => 0, measurable_const, by simp, EventuallyEq.rfl⟩,
    mem_range_self _⟩⟩
  let d := denseSeq D
  
  let obs (n : ℕ) : Obs := (d n).2.choose
  have hobs (n : ℕ) : enc (obs n) = (d n).1 := (d n).2.choose_spec
  obtain ⟨A, hA, hact⟩ := exists_ball_action μ hq
  letI : MulAction C (UnitBall μ) := A
  letI : MeasurableSMul₂ C (UnitBall μ) := hA
  let B := ℕ → UnitBall μ
  letI : StandardBorelSpace (UnitBall μ) := unitBall_standard μ
  have hB : StandardBorelSpace B := inferInstanceAs (StandardBorelSpace (ℕ → UnitBall μ))
  letI : MulAction C B := inferInstanceAs (MulAction C (ℕ → UnitBall μ))
  letI : MeasurableSMul₂ C B := ⟨measurable_pi_lambda _ (fun n =>
    (measurable_fst.smul ((measurable_pi_apply n).comp measurable_snd)))⟩
  let orbit (n : ℕ) (p : X × C) := (obs n).1 (p.2 • p.1)
  have hmo (n : ℕ) : Measurable (orbit n) :=
    (obs n).2.1.comp (measurable_snd.smul measurable_fst)
  have hbo (n : ℕ) (p) : |orbit n p| ≤ 1 := (obs n).2.2.1 _
  let π (x : X) : B := fun n => encode (η := μ) (fun p => orbit n (x, p))
    ((hmo n).comp (measurable_const.prodMk measurable_id)) (fun p => hbo n (x, p))
  have hmπ : Measurable π := measurable_pi_lambda _ (fun n => measurable_encode μ _ (hmo n) (hbo n))
  have hπae (x : X) (n : ℕ) :
      ((π x n).1 : C → ℝ) =ᵐ[μ] fun p => (obs n).1 (p • x) := encode_ae _ _ _
  have heq (p : C) (x : X) : π (p • x) = p • π x := by
    funext n
    apply Subtype.ext
    apply Lp.ext
    refine (hπae _ _).trans ?_
    have h := ((hact p (π x n)).trans ((hq p).ae_eq_comp (hπae x n))).symm
    filter_upwards [h] with q hq'
    change (obs n).1 (q • p • x) = ((p • π x n).1 : C → ℝ) q
    exact (congrArg (obs n).1 (mul_smul q p x).symm).trans hq'
  have hsπ : (fun x => π (shift x)) =ᵐ[η] π := by
    have each (n : ℕ) : ∀ᵐ x ∂η, ∀ᵐ p ∂μ, orbit n (shift x, p) = orbit n (x, p) := by
      have hm : MeasurableSet {xp : X × C | orbit n (shift xp.1, xp.2) = orbit n xp} :=
        measurableSet_eq_fun ((hmo n).comp ((hshift.comp measurable_fst).prodMk measurable_snd)) (hmo n)
      apply (Measure.ae_ae_comm hm).mpr
      refine Eventually.of_forall fun p => ?_
      filter_upwards [(ht p).ae_eq_comp (obs n).2.2.2] with x hx
      simpa only [orbit, hcomm, Function.comp_apply] using hx
    filter_upwards [ae_all_iff.mpr each] with x hx
    funext n
    have hn : (fun p => (obs n).1 (p • shift x)) =ᵐ[μ]
        fun p => (obs n).1 (p • x) := hx n
    exact Subtype.ext (Lp.ext ((hπae _ _).trans (hn.trans (hπae _ _).symm)))
  obtain ⟨e, he, hev⟩ := measurable_lp_representative μ
  have hlift (n : ℕ) : ∃ g : B → ℝ, Measurable g ∧ (obs n).1 =ᵐ[η] g ∘ π := by
    have hh : ∀ᵐ p ∂μ, ∀ᵐ x ∂η, e ((π x n).1, p) = orbit n (x, p) := by
      have hm : MeasurableSet {xp : X × C | e ((π xp.1 n).1, xp.2) = orbit n xp} :=
        measurableSet_eq_fun (he.comp
          ((measurable_subtype_coe.comp ((measurable_pi_apply n).comp (hmπ.comp measurable_fst))).prodMk
            measurable_snd)) (hmo n)
      apply (Measure.ae_ae_comm hm).mp
      exact Eventually.of_forall fun x => (hev (π x n).1).trans (hπae x n)
    obtain ⟨p, hp⟩ := hh.exists
    let g (b : B) := e (((p⁻¹ • b) n).1, p)
    refine ⟨g, he.comp ?_, ?_⟩
    · exact (measurable_subtype_coe.comp
        ((measurable_pi_apply n).comp (measurable_const_smul p⁻¹))).prodMk measurable_const
    · filter_upwards [(ht p⁻¹).ae_eq_comp hp] with x hx
      simpa only [g, orbit, Function.comp_apply, heq, smul_inv_smul] using hx.symm
  choose lift hlm hle using hlift
  refine ⟨B, inferInstance, hB, inferInstance, inferInstance, π, hmπ, hsπ,
    fun p => Eventually.of_forall (heq p), ?_⟩
  intro f hf hb hsf
  obtain ⟨K, hK⟩ := hb
  let L := max 1 K
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u (x : X) := f x / L
  have hmu : Measurable u := hf.div_const L
  have hbu (x : X) : |u x| ≤ 1 := by
    rw [show |u x| = |f x| / L by simp [u, abs_div, abs_of_pos hL]]
    exact (div_le_one hL).mpr ((hK x).trans (le_max_right _ _))
  have hsu : (fun x => u (shift x)) =ᵐ[η] u := hsf.mono fun x hx => by simp [u, hx]
  let v : Obs := ⟨u, hmu, hbu, hsu⟩
  let z : D := ⟨enc v, mem_range_self v⟩
  let a (n : ℕ) := nearIndex (rate n) (rate_pos n) z
  have ha : Tendsto (fun n => enc (obs (a n))) atTop (𝓝 (enc v)) := by
    simp only [hobs]
    exact continuous_subtype_val.continuousAt.tendsto.comp (near_tendsto z)
  obtain ⟨k, -, hk⟩ := tends_ae_subseq ha
  obtain ⟨lim, hml, hl⟩ := measurable_limit_real (fun n => lift (a (k n))) (fun n => hlm _)
  have hRep : u =ᵐ[η] lim ∘ π := by
    have h1 : ∀ᵐ x ∂η, ∀ n, enc (obs (a (k n))) x = (obs (a (k n))).1 x :=
      ae_all_iff.mpr fun _ => encode_ae _ _ _
    have h2 : ∀ᵐ x ∂η, ∀ n, (obs (a (k n))).1 x = lift (a (k n)) (π x) :=
      ae_all_iff.mpr fun _ => hle _
    filter_upwards [hk, h1, h2, encode_ae (η := η) u hmu hbu] with x hx hx1 hx2 hx3
    have hh (n : ℕ) : enc (obs (a (k n))) x = lift (a (k n)) (π x) := (hx1 n).trans (hx2 n)
    change enc v x = u x at hx3
    rw [hx3] at hx
    simp only [hh] at hx
    exact (hl (π x) (u x) hx).symm
  let g (b : B) := clip L (lim b * L)
  refine ⟨g, (measurable_clip L).comp (hml.mul_const L), ⟨L, fun _ => clip_bound hL.le _⟩, ?_⟩
  filter_upwards [hRep] with x hx
  change u x = lim (π x) at hx
  change f x = clip L (lim (π x) * L)
  rw [← hx, show u x * L = f x from div_mul_cancel₀ (f x) hL.ne',
    clip_eq ((hK x).trans (le_max_right _ _))]

private abbrev PathSpace (C : Type) := C × (ℕ → C)

private def pathTranslate {C : Type} [Mul C] (p : C) (w : PathSpace C) : PathSpace C :=
  (p * w.1, w.2)

private def pathShift {C : Type} [Mul C] (w : PathSpace C) : PathSpace C :=
  (w.1 * w.2 0, fun n => w.2 (n + 1))

private theorem pathFactor {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure]
    (hμ : (μ : Measure C) ≪ m) (hm : m ≪ (μ : Measure C))
    (η : Measure (PathSpace C)) [IsProbabilityMeasure η]
    (ht : ∀ p : C, Measure.QuasiMeasurePreserving (pathTranslate p) η η) :
    ∃ B : Type, ∃ mB : MeasurableSpace B, ∃ _ : @StandardBorelSpace B mB,
      ∃ A : MulAction C B, ∃ _ : @MeasurableSMul₂ C B A.toSMul _ mB,
      letI := mB
      letI := A
      ∃ π : PathSpace C → B, Measurable π ∧
        (fun x => π (pathShift x)) =ᵐ[η] π ∧
        (∀ p : C, (fun x => π (pathTranslate p x)) =ᵐ[η] fun x => p • π x) ∧
        ∀ f : PathSpace C → ℝ, Measurable f → (∃ K : ℝ, ∀ x, |f x| ≤ K) →
          (fun x => f (pathShift x)) =ᵐ[η] f →
          ∃ g : B → ℝ, Measurable g ∧ (∃ K : ℝ, ∀ b, |g b| ≤ K) ∧ f =ᵐ[η] g ∘ π := by
  let action : MulAction C (PathSpace C) :=
    { smul := pathTranslate
      one_smul := fun w => Prod.ext (one_mul _) rfl
      mul_smul := fun p q w => Prod.ext (mul_assoc _ _ _) rfl }
  have hAction : @MeasurableSMul₂ C (PathSpace C) action.toSMul _ _ := by
    refine @MeasurableSMul₂.mk C (PathSpace C) action.toSMul _ _ ?_
    change Measurable (fun p : C × PathSpace C => pathTranslate p.1 p.2)
    exact (measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hs : Measurable (pathShift : PathSpace C → PathSpace C) := by
    exact (measurable_fst.mul ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      (measurable_pi_lambda _ (fun n => (measurable_pi_apply (n + 1)).comp measurable_snd))
  exact @realize_factor C (PathSpace C) _ _ _ _ _ _ action hAction (μ : Measure C) _ η _
    (fun p => (quasiMeasurePreserving_mul_right m p).mono hμ hm) ht pathShift hs
    (fun p x => Prod.ext (mul_assoc _ _ _).symm rfl)


end
end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3 MeasureTheory

theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hPair hLaws
  obtain ⟨hμ, hmμ⟩ := hPair
  obtain ⟨ht, _, _⟩ := hLaws
  let η : Measure (PathSpace C) := (μ : Measure C).prod (Measure.infinitePi fun _ : ℕ => (μ : Measure C))
  letI : IsProbabilityMeasure η := by unfold η; infer_instance
  have htranslate : ∀ p : C, Measure.QuasiMeasurePreserving (pathTranslate p) η η := ht
  obtain ⟨B, mB, hB, A, hA, π, hπ, hs, he, hl⟩ := pathFactor μ m hμ hmμ η htranslate
  refine ⟨?_⟩
  constructor
  case Space => exact B
  case measurableSpace => exact mB
  case standardBorel => exact hB
  case action => exact A
  case measurableAction => exact hA
  case project => exact π
  case measurableProject => exact hπ
  case shiftFixed => exact hs
  case equivariant => exact he
  case lift => exact hl

end Child2

namespace Child3

-- Credit: @bigdegenenergy

namespace OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem smoothing (C : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [LocallyCompactSpace C] [SecondCountableTopology C] [T2Space C]
    [MeasurableSpace C] [BorelSpace C] (μ : ProbabilityMeasure C)
    (m : Measure C) [m.IsHaarMeasure] (hμ : (μ : Measure C) ≪ m)
    (v : C → ℝ) (hv : Measurable v) (K : ℝ) (hK : ∀ x, |v x| ≤ K) :
    Continuous (fun p => ∫ z, v (p * z) ∂(μ : Measure C)) := by
  let density : C → ℝ := fun z => ((μ : Measure C).rnDeriv m z).toReal
  have hDensity : MemLp density 1 m :=
    memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv
  have hvLp : MemLp v ∞ m := memLp_top_of_bound hv.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hK x)
  let leftInv (p : C) : C(C, C) := ⟨fun z => p⁻¹ * z, by fun_prop⟩
  have hInv : Continuous leftInv :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : C × C => z.1⁻¹ * z.2)
      fun_prop)
  have hMP (p : C) : MeasurePreserving (leftInv p) m m :=
    measurePreserving_mul_left m p⁻¹
  let moved (p : C) : Lp ℝ 1 m := Lp.compMeasurePreserving (leftInv p) (hMP p) (hDensity.toLp density)
  have hMoved : Continuous moved :=
    continuous_const.compMeasurePreservingLp hInv hMP ENNReal.one_ne_top
  let pairing := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing m 1 ∞
  have hCont : Continuous (fun p => pairing (moved p) (hvLp.toLp v)) :=
    (pairing.continuous.comp hMoved).clm_apply continuous_const
  convert hCont using 1
  ext p
  rw [show pairing (moved p) (hvLp.toLp v) =
    ∫ z, moved p z * hvLp.toLp v z ∂m from
    ContinuousLinearMap.lpPairing_eq_integral _ _ _]
  have hDp : (fun z => moved p z) =ᵐ[m] fun z => density (p⁻¹ * z) := by
    exact (Lp.coeFn_compMeasurePreserving _ (hMP p)).trans
      ((hMP p).quasiMeasurePreserving.ae_eq_comp (hDensity.coeFn_toLp))
  calc
    (∫ z, v (p * z) ∂(μ : Measure C)) =
        ∫ z, density z * v (p * z) ∂m := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hμ]
      simpa [density, smul_eq_mul] using
        (integral_withDensity_eq_integral_toReal_smul
          (μ := m) (Measure.measurable_rnDeriv (μ : Measure C) m)
          (Measure.rnDeriv_lt_top (μ : Measure C) m) (fun z => v (p * z)))
    _ = ∫ z, density (p⁻¹ * z) * v z ∂m := by
      simpa [Function.comp_def] using ((measurePreserving_mul_left m p).integral_comp
        ((MeasurableEquiv.mulLeft p).measurableEmbedding)
        (fun z => density (p⁻¹ * z) * v z))
    _ = ∫ z, moved p z * hvLp.toLp v z ∂m := by
      apply integral_congr_ae
      filter_upwards [hDp, hvLp.coeFn_toLp] with z hz hvz
      rw [hz, hvz]

end OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

open OMA.P_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4

theorem result : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro C gC tC tgC lcC scC t2C msC bC μ m hm hμ v hv hB
  obtain ⟨K, hK⟩ := hB
  exact smoothing C μ m hμ v hv K hK

end Child3

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.main Child0.result Child1.result Child2.result Child3.result
