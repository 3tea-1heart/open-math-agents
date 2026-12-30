import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation CollarVelocity PhaseGeometry SurfaceJetCoordinates
variable {ι : Type*} [Finite ι]
theorem actual_supported_curve_crossing_loop {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    {K : ι → Set Base} (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ T)
    {P : Set Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ i, K i) \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ (⋃ i, K i) ∩ N, f x = 0) ∧
        fderiv ℝ f p (0,1) ≠ 0)
    {E : Set Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c k : ι → Base → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hbc : ∀ i, ∀ x ∈ K i, b i x ≠ 0 ∨ c i x ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hkb : ∀ i, ∀ x ∈ K i, -B ≤ k i x)
    (hold : ∀ i, ∀ x ∈ K i, a x = 0 →
      0 < ((coordDeriv dy (coordDeriv dx F) x ⬝ᵥ normalize (realSecondForm F dy dy x))*b i x +
        Real.sqrt (realSecondForm F dy dy x ⬝ᵥ realSecondForm F dy dy x)*c i x)^2 + k i x*(b i x)^2) :
    ∃ Z : TopologicalSpace.Opens GeometricJet,
      jetSection F '' T ⊆ Z ∧ (Z : Set GeometricJet) ⊆ supportedJetDomain U n a ∧
    ∃ l : Loop (jetDomain Z),
      (∀ J, l.amplitude J = a (decode J).1) ∧
      (∃ W : Set GeometricJet, IsOpen W ∧ jetSection F '' {p ∈ T | a p = 0} ⊆ W ∧
        ∀ J, decode J ∈ W → a (decode J).1 = 0 → ∀ t, l.velocity (J,t) = normal J) ∧
    ∃ e₁ e₂ : GeometricJet → Vec, ∃ α : GeometricJet × ℝ → ℝ,
      ContDiffOn ℝ ∞ e₁ Z ∧ ContDiffOn ℝ ∞ e₂ Z ∧ ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
      (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
      (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
    (∀ x ∈ T, ∀ t : ℝ, surfaceCircularProfile F a e₁ e₂ α (x,t) ∈ regularBoundaryProfiles) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ z : ℝ, 0 < z → z < η →
      ∀ i, ∀ x ∈ K i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile F a e₁ e₂ α (x,t)‖ < η →
      k i x ≤ coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p →
      realSecondForm G (b i x,c i x) (b i x,c i x) p ≠ 0 ∧
      normalize (realSecondForm G (b i x,c i x) (b i x,c i x) p) ≠
        -profilePreferred (realBoundaryProfile G z p)) ∧
      ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile F a e₁ e₂ α (x,t)‖ < η →
      ∀ κ : ℝ,
      coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p =
        κ*gramDet (coordDeriv dx G p) (coordDeriv dy G p) →
      -B ≤ coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p →
      ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        0 < orderedCrossing G (1,r) (1,s) p κ ∧
        0 < orderedCrossing G (1,s) (1,r) p κ ∧
        ((0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p) ∧
          0 < realSecondForm G (1,s) (1,s) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p)) ∨
         (0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ realSecondForm G (1,s) (1,s) p ∧
           ∃ w : Vec, profilePreferred (realBoundaryProfile G z p) ⬝ᵥ w = 0 ∧
             0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ w ∧
             0 < realSecondForm G (1,s) (1,s) p ⬝ᵥ w)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨Ω,hTΩ,hΩ,e₁,e₂,h₁,h₂,hframe,hadapt,sLo,sHi,D,hsLo,hsHi,hD,hfamily⟩ :=
    actual_surface_collar_profile_family hF ha hT hU hTU hn hI hN hHess haT hboundary
  obtain ⟨A,hA,hCA,hAe⟩ := hadapt
  let C₀ : Set Base := {p ∈ T | a p = 0}
  have hC : IsCompact C₀ := hT.inter_right (isClosed_eq ha.continuous continuous_const)
  have hcol (i : ι) := surface_zero_amplitude_collar hF ha hΩ (hK i)
    (fun _ hx => hTΩ (image_mono (hKT i) hx)) hC.isClosed (fun x hx => hx.2) h₁ h₂ hframe hA hCA
    (fun j hj => (hAe j hj).2) (hb i).contDiffOn (hc i).contDiffOn (hk i).contDiffOn
    (fun x hx => hold i x hx.1 hx.2.2)
  choose W hW hCW ε hε hcollar using hcol
  obtain ⟨δ,hδ,hδε⟩ := finite_positive_lower hε
  obtain ⟨V,hV,hCV,hconstruct⟩ := hfamily δ hδ
  let W₀ : Set Base := V ∩ ⋂ i, W i
  have hW₀ : IsOpen W₀ := hV.inter (isOpen_iInter_of_finite hW)
  have hCW₀ : C₀ ⊆ W₀ := fun x hx => ⟨hCV hx,mem_iInter.mpr (fun i => hCW i hx)⟩
  obtain ⟨V₀,hV₀,hCV₀,_,hV₀W⟩ := compact_open_thickening hC hW₀ hCW₀
  let L : Set Base := ⋃ i, K i
  have hL : IsCompact L := isCompact_iUnion hK
  have hLT : L ⊆ T := iUnion_subset hKT
  let I : Set Base := (L \ V₀) ∪ E
  have hIc : IsCompact I := (hL.diff hV₀).union hE.isCompact
  have hIT : I ⊆ T := union_subset (fun _ hx => hLT hx.1) hET
  have haI : ∀ x ∈ I, 0 < a x := by
    intro x hx
    rcases hx with hx | hx
    · apply lt_of_le_of_ne (haT x (hLT hx.1))
      intro hz
      exact hx.2 (hCV₀ ⟨hLT hx.1,hz.symm⟩)
    · exact haE x hx
  let P₀ := (P ∩ I) ∪ E
  have hP₀ : P₀.Finite := (hP.inter_of_left I).union hE
  have hP₀I : P₀ ⊆ I := union_subset inter_subset_right subset_union_right
  have hlocalI : ∀ p ∈ I \ P₀, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ I ∩ N, f x = 0) ∧
        fderiv ℝ f p (0,1) ≠ 0 := by
    intro p hp
    have hpE : p ∉ E := fun h => hp.2 (Or.inr h)
    have hpL : p ∈ L := (hp.1.resolve_right hpE).1
    obtain ⟨N,hN,hpN,f,hf,hzero,hderiv⟩ := hlocal p ⟨hpL,fun h => hp.2 (Or.inl ⟨h,hp.1⟩)⟩
    refine ⟨N ∩ Eᶜ,hN.inter hE.isClosed.isOpen_compl,⟨hpN,hpE⟩,f,hf.mono inter_subset_left,?_,hderiv⟩
    intro x hx
    have hxL := hx.1.resolve_right hx.2.2
    exact hzero x ⟨hxL.1,hx.2.1⟩
  let X (i : ι) := ↥(K i ×ˢ Icc (0 : ℝ) 1)
  let (i : ι) : CompactSpace (X i) := isCompact_iff_compactSpace.mp ((hK i).prod isCompact_Icc)
  let C (i : ι) : Set (X i) := {w | w.val.1 ∈ closure V₀}
  let Q (i : ι) : Set (X i) := {w | w.val.1 ∉ V₀}
  have hC' (i : ι) : IsClosed (C i) := isClosed_closure.preimage (continuous_fst.comp continuous_subtype_val)
  have hQ' (i : ι) : IsClosed (Q i) := hV₀.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have hcover (i : ι) : ∀ w : X i, w ∈ C i ∨ w ∈ Q i := by
    intro w
    by_cases h : w.val.1 ∈ V₀
    · exact Or.inl (subset_closure h)
    · exact Or.inr h
  have hthreshold (i : ι) := compact_actual_profile_curve_cover (hC' i) (hQ' i) (hcover i)
    sLo B D hsLo hB hD
  choose H hH htransfer using hthreshold
  obtain ⟨Hbase,hHbase,hHHbase⟩ := finite_positive_upper H
  let Y := ↥(E ×ˢ Icc (0 : ℝ) 1)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (hE.isCompact.prod isCompact_Icc)
  obtain ⟨Hcross,hHcross,hcross⟩ := compact_actual_profile_crossings (X := Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  obtain ⟨Hnormal,hHnormal,hnormal⟩ := compact_actual_profile_crossing_choice (X := Y)
    sLo sHi B D slopeBound hsLo hsHi hB hD hSlope
  let H₀ := max Hbase (max Hcross Hnormal)
  have hH₀ : 0 < H₀ := hHbase.trans_le (le_max_left _ _)
  have hHH₀ (i : ι) : H i ≤ H₀ := (hHHbase i).trans (le_max_left _ _)
  have hCrossH : Hcross ≤ H₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hNormalH : Hnormal ≤ H₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Z,hTZ,hZΩ,l,hamp,hzero,α,hα,hper,hvel,hsmall,hprofile,hturn⟩ :=
    hconstruct I P₀ hIc hIT haI hP₀ hP₀I hlocalI H₀ hH₀.le
  have hgood (i : ι) : ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η →
      ∀ w : X i, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile F a e₁ e₂ α w.val‖ < η →
      k i w.val.1 ≤ coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p →
      realSecondForm G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p ≠ 0 ∧
      normalize (realSecondForm G (b i w.val.1,c i w.val.1) (b i w.val.1,c i w.val.1) p) ≠
        -profilePreferred (realBoundaryProfile G z p) := by
    let J : X i → BoundaryProfile := fun w => surfaceCircularProfile F a e₁ e₂ α w.val
    have hJ : Continuous J := by
      exact ((surfaceCircularProfile_smoothOn hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
        (fun w hw => ⟨hTZ (mem_image_of_mem _ (hKT i hw.1)),mem_univ _⟩)).domRestrict
    have hd (w : X i) := hprofile w.val.1 (hKT i w.property.1) w.val.2
    have hturn' : ∀ w ∈ Q i, profileCoefficients (J w) 3 = 0 →
        H i+2 < |profileCoefficients (J w) 2| := by
      intro w hw hz
      have hh := hturn w.val.1 (Or.inl ⟨mem_iUnion.mpr ⟨i,w.property.1⟩,hw⟩) w.val.2 w.property.2 hz
      linarith [hHH₀ i]
    apply htransfer i J hJ (fun w => (hd w).1) (fun w => (hd w).2.1)
      (fun w => (hd w).2.2.2) hturn'
      (fun w => b i w.val.1) (fun w => c i w.val.1) (fun w => k i w.val.1)
      ((hb i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hc i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      ((hk i).continuous.comp (continuous_fst.comp continuous_subtype_val))
      (fun w => hbc i w.val.1 w.property.1) (fun w => hkb i w.val.1 w.property.1)
    intro w hw
    have hWmem : w.val.1 ∈ W i := mem_iInter.mp (hV₀W hw).2 i
    have hVmem : w.val.1 ∈ V := (hV₀W hw).1
    have hθ := (hsmall w.val.1 hVmem w.val.2).trans_le (hδε i)
    obtain ⟨hS,hD'⟩ := surfaceCircularProfile_frozen_coefficients hF ha hΩ hZΩ h₁ h₂ hframe hα
      (hTZ (mem_image_of_mem _ (hKT i w.property.1))) w.val.2
    change 0 < (profileCoefficients _ 1 * _ + profileCoefficients _ 0 * _)^2 + _
    rw [hS,hD']
    exact hcollar i w.val.1 ⟨w.property.1,hWmem⟩ _ hθ
  choose η hη hgood' using hgood
  obtain ⟨η₀,hη₀,hη₀η⟩ := finite_positive_lower hη
  let J : Y → BoundaryProfile := fun w => surfaceCircularProfile F a e₁ e₂ α w.val
  have hJ : Continuous J :=
    ((surfaceCircularProfile_smoothOn hF ha hΩ hZΩ h₁ h₂ hα).continuousOn.mono
      (fun w hw => ⟨hTZ (mem_image_of_mem _ (hET hw.1)),mem_univ _⟩)).domRestrict
  have hd (w : Y) := hprofile w.val.1 (hET w.property.1) w.val.2
  have ht (w : Y) (hz : profileCoefficients (J w) 3 = 0) :=
    hturn w.val.1 (Or.inr w.property.1) w.val.2 w.property.2 hz
  obtain ⟨ηc,hηc,hcross'⟩ := hcross J hJ (fun w => (hd w).1) (fun w => (hd w).2.1)
    (fun w => (hd w).2.2.1) (fun w => (hd w).2.2.2)
    (fun w hz => lt_of_le_of_lt (add_le_add hCrossH le_rfl) (ht w hz))
  obtain ⟨ηn,hηn,hnormal'⟩ := hnormal J hJ (fun w => (hd w).1) (fun w => (hd w).2.1)
    (fun w => (hd w).2.2.1) (fun w => (hd w).2.2.2)
    (fun w hz => lt_of_le_of_lt (add_le_add hNormalH le_rfl) (ht w hz))
  let ηall := min η₀ (min ηc ηn)
  have hηall : 0 < ηall := lt_min hη₀ (lt_min hηc hηn)
  have hηcurve : ηall ≤ η₀ := min_le_left _ _
  have hηcross : ηall ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hηnormal : ηall ≤ ηn := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Z,hTZ,fun j hj => hΩ (hZΩ hj),l,hamp,hzero,e₁,e₂,α,h₁.mono hZΩ,h₂.mono hZΩ,
    hα,hper,hvel,(fun x hx t => (hprofile x hx t).1),ηall,hηall,?_,?_⟩
  · intro z hz hzη i x hx t ht G hG p herr hcurv
    exact hgood' i z hz (hzη.trans_le (hηcurve.trans (hη₀η i))) ⟨(x,t),hx,ht⟩ G hG p
      (herr.trans_le (hηcurve.trans (hη₀η i))) hcurv
  · intro z hz hzη x hx t ht G hG p herr κ hκ hcurv r s hr hs
    obtain ⟨hleft,hright⟩ := hcross' z hz (hzη.trans_le hηcross) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηcross) κ hκ hcurv r s hr hs
    exact ⟨hleft,hright,hnormal' z hz (hzη.trans_le hηnormal) ⟨(x,t),hx,ht⟩
      G hG p (herr.trans_le hηnormal) hcurv r s hr hs⟩
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily
open SmallModes RealModes VelocityFrame NormalFrame GeometryPreservation CollarVelocity PhaseGeometry SurfaceJetCoordinates
variable {ι : Type*} [Finite ι]
theorem actual_analytic_curve_crossing_loop {F n : Base → Vec} {a : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (ha : ContDiff ℝ ∞ a)
    {T U : Set Base} (hT : IsCompact T) (hU : IsOpen U) (hTU : T ⊆ U)
    (hn : ContDiffOn ℝ ∞ n U)
    (hI : ∀ p ∈ U, Function.Injective (fderiv ℝ F p))
    (hN : ∀ p ∈ U, coordDeriv dx F p ⬝ᵥ n p = 0 ∧ coordDeriv dy F p ⬝ᵥ n p = 0 ∧ n p ⬝ᵥ n p = 1)
    (hHess : ∀ p ∈ U, 0 < coordinateMetricHessian (inducedCoordinateMetric F) Prod.fst p dy dy)
    (haT : ∀ p ∈ T, 0 ≤ a p)
    (hboundary : ∀ p ∈ T, a p = 0 → realSecondForm F dy dy p ≠ 0 ∧
      normalize (realSecondForm F dy dy p) ≠ -n p)
    {K : ι → Set Base} (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ T)
    {P : Set Base} (hP : P.Finite)
    (hlocal : ∀ p ∈ (⋃ i, K i) \ P, ∃ N : Set Base, IsOpen N ∧ p ∈ N ∧
      ∃ f : Base → ℝ, ContDiffOn ℝ ∞ f N ∧ (∀ x ∈ (⋃ i, K i) ∩ N, f x = 0) ∧
        fderiv ℝ f p (0,1) ≠ 0)
    {E : Set Base} (hE : E.Finite) (hET : E ⊆ T) (haE : ∀ x ∈ E, 0 < a x)
    (slopeBound : ℝ) (hSlope : 0 ≤ slopeBound)
    {b c k : ι → Base → ℝ}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hk : ∀ i, ContDiff ℝ ∞ (k i))
    (hbc : ∀ i, ∀ x ∈ K i, b i x ≠ 0 ∨ c i x ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hkb : ∀ i, ∀ x ∈ K i, -B ≤ k i x)
    (hold : ∀ i, ∀ x ∈ K i, a x = 0 →
      0 < ((coordDeriv dy (coordDeriv dx F) x ⬝ᵥ normalize (realSecondForm F dy dy x))*b i x +
        Real.sqrt (realSecondForm F dy dy x ⬝ᵥ realSecondForm F dy dy x)*c i x)^2 + k i x*(b i x)^2) :
    ∃ Z : TopologicalSpace.Opens GeometricJet,
      jetSection F '' T ⊆ Z ∧ (Z : Set GeometricJet) ⊆ supportedJetDomain U n a ∧
    ∃ O : TopologicalSpace.Opens JetPolynomial.LowJet, (O : Set JetPolynomial.LowJet) ⊆ jetDomain Z ∧
    ∃ l : Loop O,
      IsCompact (JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T)) ∧
      JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T) ⊆ O ∧
      l.HasSpatialAmplitude (a ∘ baseEquiv) ∧
      (∀ J ∈ O, a (baseEquiv (JetPolynomial.lowJetPosition J)) = 0 →
        ∀ t, l.velocity (J,t) = normal J) ∧
    ∃ e₁ e₂ : GeometricJet → Vec, ∃ α : GeometricJet × ℝ → ℝ,
      ContDiffOn ℝ ∞ e₁ Z ∧ ContDiffOn ℝ ∞ e₂ Z ∧ ContDiffOn ℝ ∞ α (Z ×ˢ univ) ∧
      (∀ j ∈ Z, Function.Periodic (fun t => α (j,t)) 1) ∧
      (∀ J t, l.velocity (J,t) = velocityRadius (normal J) (a (decode J).1) •
        direction (e₁ (decode J)) (e₂ (decode J)) (α (decode J,t))) ∧
    (∀ x ∈ T, ∀ t : ℝ, surfaceCircularProfile F a e₁ e₂ α (x,t) ∈ regularBoundaryProfiles) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ z : ℝ, 0 < z → z < η →
      ∀ i, ∀ x ∈ K i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile F a e₁ e₂ α (x,t)‖ < η →
      k i x ≤ coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p →
      realSecondForm G (b i x,c i x) (b i x,c i x) p ≠ 0 ∧
      normalize (realSecondForm G (b i x,c i x) (b i x,c i x) p) ≠
        -profilePreferred (realBoundaryProfile G z p)) ∧
      ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ E, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ G : RField 4, ContDiff ℝ ∞ G → ∀ p : Base,
      ‖realBoundaryProfile G z p-surfaceCircularProfile F a e₁ e₂ α (x,t)‖ < η →
      ∀ κ : ℝ,
      coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p =
        κ*gramDet (coordDeriv dx G p) (coordDeriv dy G p) →
      -B ≤ coordinateGauss (realMetric G dx dx) (realMetric G dx dy) (realMetric G dy dy) p →
      ∀ r s : ℝ, |r| ≤ slopeBound → |s| ≤ slopeBound →
        0 < orderedCrossing G (1,r) (1,s) p κ ∧
        0 < orderedCrossing G (1,s) (1,r) p κ ∧
        ((0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p) ∧
          0 < realSecondForm G (1,s) (1,s) p ⬝ᵥ profilePreferred (realBoundaryProfile G z p)) ∨
         (0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ realSecondForm G (1,s) (1,s) p ∧
           ∃ w : Vec, profilePreferred (realBoundaryProfile G z p) ⬝ᵥ w = 0 ∧
             0 < realSecondForm G (1,r) (1,r) p ⬝ᵥ w ∧
             0 < realSecondForm G (1,s) (1,s) p ⬝ᵥ w)) := by
  obtain ⟨Z,hTZ,hZU,l,hl,⟨W,hW,hCW,hzero⟩,e₁,e₂,α,h₁,h₂,hα,hper,hvel,hreg,η,hη,hcurves,hcross⟩ :=
    actual_supported_curve_crossing_loop hF ha hT hU hTU hn hI hN hHess haT hboundary
      hK hKT hP hlocal hE hET haE slopeBound hSlope hb hc hk hbc B hB hkb hold
  let Q := JetPolynomial.lowJet (F ∘ baseEquiv) '' (baseEquiv ⁻¹' T)
  have hQ : Q ⊆ jetDomain Z := by
    rintro _ ⟨p,hp,rfl⟩
    exact actual_jet_mem hF (hTZ (mem_image_of_mem _ hp))
  have hepos (J : JetPolynomial.LowJet) :
      (decode J).1 = baseEquiv (JetPolynomial.lowJetPosition J) := rfl
  have hamp : l.HasSpatialAmplitude (a ∘ baseEquiv) := by
    intro J _
    exact hl J
  have hQW : ∀ J ∈ Q, (a ∘ baseEquiv) (JetPolynomial.lowJetPosition J) = 0 →
      J ∈ decode ⁻¹' W := by
    rintro _ ⟨p,hp,rfl⟩ hz
    rw [JetPolynomial.lowJetPosition_lowJet] at hz
    change decode (JetPolynomial.lowJet (F ∘ baseEquiv) p) ∈ W
    rw [decode_lowJet hF]
    exact hCW (mem_image_of_mem _ ⟨hp,hz⟩)
  have hz : ∀ J ∈ decode ⁻¹' W,
      (a ∘ baseEquiv) (JetPolynomial.lowJetPosition J) = 0 →
      ∀ t, l.velocity (J,t) = normal J := by
    intro J hJ haJ t
    apply hzero J hJ _ t
    rw [hepos]
    exact haJ
  obtain ⟨O,hQO,hOZ,l',ha',hvel',hz'⟩ := l.restrict_zero_collar (ha.comp baseEquiv.contDiff) hamp
    hQ (hW.preimage decode_smooth.continuous) hQW hz
  refine ⟨Z,hTZ,hZU,O,hOZ,l',?_,hQO,ha',hz',e₁,e₂,α,h₁,h₂,hα,hper,?_,hreg,η,hη,hcurves,hcross⟩
  · exact (baseEquiv.toHomeomorph.isCompact_preimage.mpr hT).image
      (JetPolynomial.lowJet_smooth (hF.comp baseEquiv.contDiff)).continuous
  · intro J t
    rw [hvel']
    exact hvel J t
end ClosedSurfaceR4.SurfaceVelocityFamily
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology Matrix
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates
lemma amplitude_eq_zero_of_velocity_eq_normal {O : TopologicalSpace.Opens LowJet}
    (l : SurfaceVelocityFamily.Loop O) {J : LowJet} (hJ : J ∈ O)
    (hv : l.velocity (J,0) = SurfaceVelocityFamily.normal J) : l.amplitude J = 0 := by
  have hh := l.length J hJ 0
  rw [hv] at hh
  nlinarith [sq_nonneg (l.amplitude J)]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
local instance primitiveMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance primitiveMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance primitiveMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance primitiveMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance primitiveMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance primitiveMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def primitiveTensor (i : A.centers) (a : JetPolynomial.Base → ℝ) : ∀ p : M, CovariantTwoTensor p :=
  A.bundleRestore A.tensorTriv i (fun y => fiberFromThree ![a y^2,0,0])
omit [CompactSpace M] in
lemma primitiveTensor_smooth (i : A.centers) {a : JetPolynomial.Base → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.primitiveTensor i a p)) := by
  apply A.bundleRestore_smooth A.tensorTriv A.tensorTriv_domain i
  apply fiberFromThree.contDiff.comp
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact ha.pow 2
  · exact contDiff_const
  · exact contDiff_const
omit [CompactSpace M] in
lemma primitiveTensor_symmetric (i : A.centers) (a : JetPolynomial.Base → ℝ)
    (p : M) (v w : TangentSpace planeModel p) :
    A.primitiveTensor i a p v w = A.primitiveTensor i a p w v := by
  by_cases hp : p ∈ (chart (i : M)).source
  · rw [primitiveTensor,A.tensorRestore_apply i _ hp,A.tensorRestore_apply i _ hp,
      fiberFromThree_symmetric]
  · have hz : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hp (A.outer_support i h))
    simp [primitiveTensor,bundleRestore,hz]
omit [CompactSpace M] in
lemma primitiveTensor_nonneg (i : A.centers) (a : JetPolynomial.Base → ℝ)
    (hzero : ∀ p ∈ tsupport (A.outer i), p ∉ tsupport (A.weight i) →
      a (chart (i : M) p) = 0) (p : M) (v : TangentSpace planeModel p) :
    0 ≤ A.primitiveTensor i a p v v := by
  by_cases ho : p ∈ tsupport (A.outer i)
  · rw [primitiveTensor,A.tensorRestore_apply i _ (A.outer_support i ho),fiberFromThree_apply]
    by_cases hw : p ∈ tsupport (A.weight i)
    · rw [A.outer_one i p hw]
      have hsquare (r t : ℝ) : 0 ≤ r^2*t*t := by nlinarith [sq_nonneg (r*t)]
      simpa [PhaseMean.evaluate] using hsquare (a (chart (i : M) p))
        (planeCoordinates ((trivializationAt Plane (TangentSpace planeModel) (i : M)).continuousLinearMapAt ℝ p v)).1
    · rw [hzero p ho hw]
      simp [PhaseMean.evaluate]
  · have hz : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport ho
    simp [primitiveTensor,bundleRestore,hz]
public def primitiveMetric (g : SmoothMetric M) (i : A.centers) (a : JetPolynomial.Base → ℝ)
    (ha : ContDiff ℝ ∞ a)
    (hzero : ∀ p ∈ tsupport (A.outer i), p ∉ tsupport (A.weight i) →
      a (chart (i : M) p) = 0) : SmoothMetric M where
  inner p := g.inner p+A.primitiveTensor i a p
  symm p v w := by
    change g.inner p v w+A.primitiveTensor i a p v w = _
    rw [g.symm p v w,A.primitiveTensor_symmetric i a p v w]
    rfl
  pos p v hv := lt_of_lt_of_le (g.pos p v hv)
    (le_add_of_nonneg_right (A.primitiveTensor_nonneg i a hzero p v))
  isVonNBounded p := (g.isVonNBounded p).subset (by
    intro v hv
    exact lt_of_le_of_lt (le_add_of_nonneg_right (A.primitiveTensor_nonneg i a hzero p v)) hv)
  contMDiff := g.contMDiff.add_section (A.primitiveTensor_smooth i ha)
lemma primitive_amplitude_zero_off_weight (i : A.centers)
    {O : TopologicalSpace.Opens LowJet} (l : SurfaceVelocityFamily.Loop O)
    {a : JetPolynomial.Base → ℝ} (hamp : l.HasSpatialAmplitude a)
    (S : TopologicalSpace.Opens JetPolynomial.Base)
    (houter : (chart (i : M)) '' tsupport (A.outer i) ⊆ S)
    (G : JetPolynomial.Base → JetPolynomial.Space) (hGO : MapsTo (lowJet G) S O)
    (K : Set JetPolynomial.Base) (hKA : K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hv : ∀ J ∈ O, lowJetPosition J ∉ K → ∀ t, l.velocity (J,t) = SurfaceVelocityFamily.normal J) :
    ∀ p ∈ tsupport (A.outer i), p ∉ tsupport (A.weight i) → a (chart (i : M) p) = 0 := by
  intro p hp hwp
  let x := chart (i : M) p
  have hx : x ∈ S := houter ⟨p,hp,rfl⟩
  have hxK : x ∉ K := by
    intro hk
    obtain ⟨q,hq,he⟩ := hKA hk
    have hqp : q = p := (chart (i : M)).injOn (A.weight_support i hq) (A.outer_support i hp) he
    exact hwp (hqp ▸ hq)
  rw [← l.amplitude_at_lowJet hamp G (hGO hx)]
  exact l.amplitude_eq_zero_of_velocity_eq_normal (hGO hx)
    (hv _ (hGO hx) (by simpa only [lowJetPosition_lowJet] using hxK) 0)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes VelocityFrame NormalFrame
lemma inverse_phase_chart_geometry {F n : Base → Fin 4 → ℝ} {φ : Base → ℝ}
    (hF : ContDiff ℝ ∞ F) (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hphase : ∀ x, (e x).1 = φ x)
    (hI : ∀ x ∈ e.source, Function.Injective (fderiv ℝ F x))
    (hN : ∀ x ∈ e.source, (∀ v, fderiv ℝ F x v ⬝ᵥ n x = 0) ∧ n x ⬝ᵥ n x = 1)
    (hH : ∀ x ∈ e.source, ∀ v : Base, v ≠ 0 →
      0 < coordinateMetricHessian (inducedCoordinateMetric F) φ x v v) :
    ∀ p ∈ e.target,
      Function.Injective (fderiv ℝ (F ∘ e.symm) p) ∧
      (coordDeriv dx (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p = 0 ∧
       coordDeriv dy (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p = 0 ∧
       (n ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p = 1) ∧
      0 < coordinateMetricHessian (inducedCoordinateMetric (F ∘ e.symm)) Prod.fst p dy dy := by
  intro p hp
  have hip := inverse_chart_derivative_injective e he hi hp
  have hD : coordDet (fderiv ℝ e.symm p) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source hi.contDiffOn
      he.contDiffOn (fun _ hx => e.map_target hx) (fun x hx => e.right_inv hx) hp
  have hv : fderiv ℝ e.symm p dy ≠ 0 := by
    intro hz
    have heq := hip (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
    exact (show (dy : Base) ≠ 0 from by simp [dy]) heq
  refine ⟨?_,?_,?_⟩
  · rw [fderiv_comp p (hF.differentiable (by simp) _) (hi.differentiable (by simp) _)]
    exact (hI _ (e.map_target hp)).comp hip
  · have hc (v : Base) :
        coordDeriv v (F ∘ e.symm) p ⬝ᵥ (n ∘ e.symm) p = 0 := by
      rw [coordDeriv_comp_smooth hF hi]
      exact (hN _ (e.map_target hp)).1 _
    exact ⟨hc dx,hc dy,(hN _ (e.map_target hp)).2⟩
  · have hcomp : φ ∘ e.symm =ᶠ[𝓝 p] Prod.fst := by
      filter_upwards [e.open_target.mem_nhds hp] with x hx
      change φ (e.symm x) = x.1
      rw [← hphase,e.right_inv hx]
    rw [phase_chart_hessian_dy hF hφ hi p hcomp (hI _ (e.map_target hp)) hD]
    exact hH _ (e.map_target hp) _ hv
lemma inverse_phase_chart_antipode {F n : Base → Fin 4 → ℝ}
    (hF : ContDiff ℝ ∞ F)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {p : Base} (hp : p ∈ e.target)
    (hI : Function.Injective (fderiv ℝ F (e.symm p)))
    (hB : ∀ v : Base, v ≠ 0 → realSecondForm F v v (e.symm p) ≠ 0 ∧
      normalize (realSecondForm F v v (e.symm p)) ≠ -n (e.symm p)) :
    realSecondForm (F ∘ e.symm) dy dy p ≠ 0 ∧
      normalize (realSecondForm (F ∘ e.symm) dy dy p) ≠ -(n ∘ e.symm) p := by
  have hD : coordDet (fderiv ℝ e.symm p) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source hi.contDiffOn
      he.contDiffOn (fun _ hx => e.map_target hx) (fun x hx => e.right_inv hx) hp
  have hv : fderiv ℝ e.symm p dy ≠ 0 := by
    intro hz
    have heq := inverse_chart_derivative_injective e he hi hp
      (hz.trans (map_zero (fderiv ℝ e.symm p)).symm)
    exact (show (dy : Base) ≠ 0 from by simp [dy]) heq
  rw [realSecondForm_comp_smooth hF hi dy dy p (gramDet_ne_zero_of_injective _ hI) hD]
  exact hB _ hv
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma phase_chart_normal_transport
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {W V : RField 4} (hW : ContDiff ℝ ∞ W) (hV : ContDiff ℝ ∞ V)
    (hrel : ∀ x ∈ e.source, W x = V (e x)) {x : Base} (hx : x ∈ e.source)
    (hI : Function.Injective (fderiv ℝ V (e x))) :
    Function.Injective (fderiv ℝ W x) ∧
      ‖realSecondTensor V (e x)‖ ≤
        4*‖realSecondTensor W x‖*‖fderiv ℝ e.symm (e x)‖^2 := by
  have hR : W =ᶠ[𝓝 x] V ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact hrel y hy
  have hIx : Function.Injective (fderiv ℝ W x) := by
    rw [hR.fderiv_eq,fderiv_comp x (hV.differentiable (by simp) _) (he.differentiable (by simp) _)]
    exact hI.comp (inverse_chart_derivative_injective e.symm hi he hx)
  refine ⟨hIx,?_⟩
  have hVrel : V =ᶠ[𝓝 (e x)] W ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    simpa only [Function.comp_apply,e.right_inv hy] using (hrel (e.symm y) (e.map_target hy)).symm
  have hD : coordDet (fderiv ℝ e.symm (e x)) ≠ 0 :=
    coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source hi.contDiffOn he.contDiffOn
      (fun _ hy => e.map_target hy) (fun y hy => e.right_inv hy) (e.map_source hx)
  have hh := norm_realSecondTensor_comp_smooth hW hi (e x)
    (by simpa only [e.left_inv hx,coordDeriv] using gramDet_ne_zero_of_injective _ hIx) hD
  rw [← (realSecondTensor_eventuallyEq hVrel).eq_of_nhds,e.left_inv hx] at hh
  exact hh
theorem compact_phase_chart_normal_margin
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {K : Set Base} (hK : IsCompact K) (hKS : K ⊆ e.source) :
    ∃ D : ℝ, 0 < D ∧ ∀ (W V : RField 4), ContDiff ℝ ∞ W → ContDiff ℝ ∞ V →
      (∀ x ∈ e.source, W x = V (e x)) →
      ∀ x ∈ K, Function.Injective (fderiv ℝ V (e x)) →
      ∀ c : ℝ, c < ‖realSecondTensor V (e x)‖ →
        Function.Injective (fderiv ℝ W x) ∧ c/D < ‖realSecondTensor W x‖ := by
  have hd : Continuous (fun x => fderiv ℝ e.symm (e x)) :=
    ((hi.fderiv_right (m := ∞) (by simp)).continuous).comp he.continuous
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  let D : ℝ := 4*(1+|B|)^2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro W V hW hV hrel x hx hI c hc
  obtain ⟨hIx,hbound⟩ := phase_chart_normal_transport e he hi hW hV hrel (hKS hx) hI
  refine ⟨hIx,(div_lt_iff₀ hD).mpr ?_⟩
  have hnorm : ‖fderiv ℝ e.symm (e x)‖ ≤ 1+|B| := (hB x hx).trans (by linarith [le_abs_self B])
  have hb : 4*‖realSecondTensor W x‖*‖fderiv ℝ e.symm (e x)‖^2 ≤
      ‖realSecondTensor W x‖*D := by
    dsimp [D]
    calc
      _ ≤ 4*‖realSecondTensor W x‖*(1+|B|)^2 := by gcongr
      _ = _ := by ring
  exact hc.trans_le (hbound.trans hb)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetVelocityCoordinates SurfaceVelocityFamily.Loop SurfaceJetCoordinates RealModes
lemma normalTriple_secondTensor_margin {F : SmallModes.Base → RealModes.RVec 4}
    (hF : ContDiff ℝ ∞ F) (p : JetPolynomial.Base) {c : ℝ}
    (hN : c < ‖realNormalPart
      (primitiveNormalTriple (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p 0)
      (primitiveNormalTriple (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p 1)
      (primitiveNormalTriple (fun q => JetVelocityCoordinates.toEuclidean (F (baseEquiv q))) p 2)‖) :
    c < ‖realSecondTensor F (baseEquiv p)‖ := by
  rw [primitiveNormalTriple_chart hF] at hN
  change c < ‖realSecondForm F SmallModes.dy SmallModes.dy (baseEquiv p)‖ at hN
  exact hN.trans_le (norm_le_pi_norm (realSecondTensor F (baseEquiv p)) (2 : Fin 3))
theorem compact_phase_normalTriple_margin
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    {K : Set JetPolynomial.Base} (hK : IsCompact K) (hKS : K ⊆ e.source) :
    ∃ D : ℝ, 0 < D ∧ ∀ (H : JetPolynomial.Base → Space), ContDiff ℝ ∞ H →
      ∀ x ∈ K, ∀ c : ℝ, 0 < c →
        (let J := primitiveNormalTriple (H ∘ e.symm) (e x)
         NormalFrame.gramDet (J 0) (J 1) ≠ 0 ∧ c < ‖realNormalPart (J 0) (J 1) (J 2)‖) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ H ∘ planeCoordinateIsometry.symm)
          (planeCoordinateIsometry x)) ∧
        c/D < ‖realSecondTensor (spaceCoordinates ∘ H ∘ planeCoordinateIsometry.symm)
          (planeCoordinateIsometry x)‖ := by
  let er := realPhaseChart e
  have her := realPhaseChart_smooth e he
  have hir := realPhaseChart_symm_smooth e hi
  obtain ⟨D,hD,hd⟩ := PhaseGeometry.compact_phase_chart_normal_margin er her hir
    (hK.image planeCoordinateIsometry.continuous) (by
      rintro _ ⟨x,hx,rfl⟩
      change planeCoordinateIsometry.symm (planeCoordinateIsometry x) ∈ e.source
      simpa only [LinearIsometryEquiv.symm_apply_apply] using hKS hx)
  refine ⟨D,hD,?_⟩
  intro H hH x hx c hc hn
  let W := spaceCoordinates ∘ H ∘ planeCoordinateIsometry.symm
  let V := W ∘ er.symm
  have hW : ContDiff ℝ ∞ W := spaceCoordinates.contDiff.comp (hH.comp planeCoordinateIsometry.symm.contDiff)
  have hV : ContDiff ℝ ∞ V := hW.comp hir
  have hbase (q : JetPolynomial.Base) : baseEquiv q = planeCoordinateIsometry q := rfl
  have hrepr : (fun q => JetVelocityCoordinates.toEuclidean (V (baseEquiv q))) = H ∘ e.symm := by
    funext q
    simp only [V,W,er,hbase,realPhaseChart_symm_apply,Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply,JetVelocityCoordinates.toEuclidean,ContinuousLinearEquiv.symm_apply_apply]
  have htriple := hn
  rw [← hrepr] at htriple
  have hgood := good_phase_of_primitive_normal hV (e x) htriple.1
    (norm_pos_iff.mp (hc.trans htriple.2))
  have hmargin := normalTriple_secondTensor_margin hV (e x) htriple.2
  rw [hbase] at hgood hmargin
  have hrel : ∀ y ∈ er.source, W y = V (er y) := by
    intro y hy
    change W y = W (er.symm (er y))
    rw [er.left_inv hy]
  have hout := hd W V hW hV hrel (planeCoordinateIsometry x) ⟨x,hx,rfl⟩
    (by simpa only [er,realPhaseChart_apply,LinearIsometryEquiv.symm_apply_apply] using hgood.1)
    c (by simpa only [er,realPhaseChart_apply,LinearIsometryEquiv.symm_apply_apply] using hmargin)
  exact hout
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial RealModes SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_normal_margin (i : A.centers)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hcover : (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ e.source) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : M → Space), ContMDiff planeModel spaceModel ∞ V →
      ∀ x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base), ∀ c : ℝ, 0 < c →
        (let J := primitiveNormalTriple (A.vectorChartRead i V ∘ e.symm) (e x)
         NormalFrame.gramDet (J 0) (J 1) ≠ 0 ∧ c < ‖realNormalPart (J 0) (J 1) (J 2)‖) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i V)
          (planeCoordinateIsometry x)) ∧
        c/D < ‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i V)
          (planeCoordinateIsometry x)‖ := by
  obtain ⟨D,hD,hd⟩ := compact_phase_normalTriple_margin e he hi
    (A.chartWeightCompact i).isCompact hcover
  refine ⟨D,hD,?_⟩
  intro V hV x hx c hc hn
  have hh := hd (A.vectorChartRead i V) (A.vectorChartRead_smooth i hV) x hx c hc hn
  have heq : spaceCoordinates ∘ A.vectorChartRead i V ∘ planeCoordinateIsometry.symm =
      spaceCoordinates ∘ A.vectorPlaneRead i V := rfl
  rwa [heq] at hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace ClosedSurfaceR4.SurfaceVelocityFamily.Loop
open JetPolynomial JetVelocityCoordinates
lemma primitiveNormalTriple_germ {f g : Base → Euclidean} {p : Base}
    (h : f =ᶠ[𝓝 p] g) : primitiveNormalTriple f p = primitiveNormalTriple g p := by
  have hd : (fun q => fderiv ℝ f q (coordinateVector 1)) =ᶠ[𝓝 p]
      (fun q => fderiv ℝ g q (coordinateVector 1)) :=
    h.fderiv.mono (fun _ hh => congrArg (fun L : Base →L[ℝ] Euclidean => L (coordinateVector 1)) hh)
  ext k a
  fin_cases k <;> simp only [primitiveNormalTriple,h.fderiv_eq,hd.fderiv_eq]
end ClosedSurfaceR4.SurfaceVelocityFamily.Loop
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial LocalPeriodicExpansion CovarianceCorrector SurfaceVelocityFamily.Loop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma phaseAtlasAnsatz_inverse_germ (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : JetPolynomial.Base} (hp : p ∈ e.target) :
    A.vectorChartRead i (A.phaseAtlasAnsatz i F e χ U ℓ L z) ∘ e.symm =ᶠ[𝓝 p]
      finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z := by
  filter_upwards [e.open_target.mem_nhds hp] with y hy
  have hh := A.phaseAtlasAnsatz_coordinate i F e hi hχ U hK hKA hzero hone ℓ L z (e.map_target hy)
  apply spaceCoordinates.injective
  simpa only [jetChartMap,Function.comp_apply,e.right_inv hy] using hh
lemma phaseAtlasAnsatz_normalTriple (i : A.centers) (F : M → Space)
    (e : OpenPartialHomeomorph JetPolynomial.Base JetPolynomial.Base)
    (hi : ContDiff ℝ ∞ e.symm) {χ : JetPolynomial.Base → ℝ} (hχ : tsupport χ ⊆ e.source)
    {O : TopologicalSpace.Opens JetPolynomial.Base} (U : ℕ → Family O Space)
    {K : Set JetPolynomial.Base} (hK : IsCompact K)
    (hKA : e.symm '' K ⊆ (A.chartWeightCompact i : Set JetPolynomial.Base))
    (hzero : ∀ j x, x ∉ K → (U j).val x = 0)
    (hone : ∀ x ∈ e.symm '' K, χ x = 1)
    (ℓ : JetPolynomial.Base →L[ℝ] ℝ) (L : ℕ) (z : ℝ)
    {p : JetPolynomial.Base} (hp : p ∈ e.target) :
    primitiveNormalTriple (A.vectorChartRead i (A.phaseAtlasAnsatz i F e χ U ℓ L z) ∘ e.symm) p =
      primitiveNormalTriple (finiteAnsatz (A.vectorChartRead i F ∘ e.symm) U ℓ L z) p :=
  primitiveNormalTriple_germ
    (A.phaseAtlasAnsatz_inverse_germ i F e hi hχ U hK hKA hzero hone ℓ L z hp)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma coordinateRealLinearized_add {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (ε : ℝ) (G : Base → Space) {X Y : RealModes.RField 4}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (t : ℝ) :
    coordinateRealLinearized P ε G (X+Y) t =
      coordinateRealLinearized P ε G X t+coordinateRealLinearized P ε G Y t := by
  funext p k
  change linearized (P k) ε G (fun x => X (planeCoordinateIsometry x)+Y (planeCoordinateIsometry x))
    t (planeCoordinateIsometry.symm p) = _
  exact linearized_add (P k) ε G (hX.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) t (planeCoordinateIsometry.symm p)
end ClosedSurfaceR4.JetPolynomial.Perturbation
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialLinearFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialLinearFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialLinearDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialLinearDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialLinearSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialLinearSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma atlasPolynomialVariation_add {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression) (ε : ℝ) (F : M → Space)
    {X Y : M → Space} (hX : ContMDiff planeModel spaceModel ∞ X)
    (hY : ContMDiff planeModel spaceModel ∞ Y) :
    A.atlasPolynomialVariation P ε F (X+Y) =
      A.atlasPolynomialVariation P ε F X+A.atlasPolynomialVariation P ε F Y := by
  unfold atlasPolynomialVariation
  rw [← A.tensorPlaneRestore_add]
  congr 1
  funext i
  have he : A.jetChartMap i (X+Y) ∘ planeCoordinateIsometry.symm =
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)+
        (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm) := by
    rw [A.jetChartMap_add]
    rfl
  rw [he,coordinateRealLinearized_add (P i) ε _
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
    ((A.jetChartMap_smooth i hY).comp planeCoordinateIsometry.symm.contDiff)]
  rfl
omit [CompactSpace M] in
lemma atlasPolynomialVariation_zero {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression) (ε : ℝ) (F : M → Space) :
    A.atlasPolynomialVariation P ε F 0 = 0 := by
  funext p
  exact A.atlasPolynomialVariation_zero_of_notMem P ε F 0 (by simp)
lemma atlasPolynomialVariation_sum {n : A.centers → ℕ} {ι : Type*}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression) (ε : ℝ) (F : M → Space)
    (S : Finset ι) (X : ι → M → Space) (hX : ∀ i, ContMDiff planeModel spaceModel ∞ (X i)) :
    A.atlasPolynomialVariation P ε F (∑ i ∈ S, X i) =
      ∑ i ∈ S, A.atlasPolynomialVariation P ε F (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,A.atlasPolynomialVariation_zero]
  | @insert i S hi ih =>
    have hs : ContMDiff planeModel spaceModel ∞ (∑ j ∈ S, X j) := by
      convert ContMDiff.sum (t := S) (fun j _ => hX j) using 1
      funext p
      simp only [Finset.sum_apply]
    rw [Finset.sum_insert hi,A.atlasPolynomialVariation_add P ε F (hX i) hs,ih,
      Finset.sum_insert hi]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialAssemblyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialAssemblyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialAssemblyDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialAssemblyDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialAssemblySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialAssemblySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_linearized_representatives {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) :
    ∃ Q : A.centers → Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ i k r, (Q i k r).SmoothCoeffs univ) ∧
      A.PolynomialQuadraticRepresentation P Q ∧
      ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ (X : A.centers → RealModes.RField 4), (∀ i, ContDiff ℝ ∞ (X i)) →
      (∀ i, tsupport (X i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ ε : ℝ,
        A.atlasPolynomialVariation P ε F (spaceCoordinates.symm ∘ A.vectorPlaneRestore X) =
          A.tensorPlaneRestore (fun i => coordinateRealLinearized (Q i) ε (A.jetChartMap i F) (X i) 0) := by
  classical
  choose Q hQ _ hfirst hsecond using fun i => A.atlas_polynomial_local_model P hP i
  refine ⟨Q,hQ,?_,?_⟩
  · intro F X hF hX i x hx ε
    exact hsecond i F X hF hX x hx ε
  · intro F hF X hX hsp ε
    let Y : A.centers → M → Space := fun i => restore (i : M) (A.outer i)
      ((spaceCoordinates.symm ∘ X i) ∘ planeCoordinateIsometry)
    have hY (i : A.centers) : ContMDiff planeModel spaceModel ∞ (Y i) :=
      restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
        ((spaceCoordinates.symm.contDiff.comp (hX i)).comp planeCoordinateIsometry.contDiff)
    have hdir (i : A.centers) : A.atlasPolynomialVariation P ε F (Y i) =
        A.bundleRestore A.tensorTriv i (fun x => fiberFromThree
          (coordinateRealLinearized (Q i) ε (A.jetChartMap i F) (X i) 0 (planeCoordinateIsometry x))) := by
      apply A.restored_polynomial_direction P i (Q i) F (X i) (hsp i) ε
      intro x hx
      have hh := hfirst i F (Y i) hF (hY i) x hx ε
      have he : A.jetChartMap i (Y i) ∘ planeCoordinateIsometry.symm = X i := by
        rw [show Y i = restore (i : M) (A.outer i)
          ((spaceCoordinates.symm ∘ X i) ∘ planeCoordinateIsometry) from rfl,
          A.jetChartMap_restored_direction i (X i) (hsp i)]
        funext y
        simp only [Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
      rwa [he] at hh
    have he : spaceCoordinates.symm ∘ A.vectorPlaneRestore X = ∑ i : A.centers, Y i :=
      A.euclidean_vectorPlaneRestore X
    rw [he,A.atlasPolynomialVariation_sum P ε F Finset.univ Y hY]
    funext p
    simp only [tensorPlaneRestore,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrFun (hdir i) p
public def PolynomialLinearRepresentation {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression) : Prop :=
  ∀ (F : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ∀ (X : A.centers → RealModes.RField 4), (∀ i, ContDiff ℝ ∞ (X i)) →
      (∀ i, tsupport (X i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ ε : ℝ,
        linearMetricTensor F (spaceCoordinates.symm ∘ A.vectorPlaneRestore X)+
            A.atlasPolynomialVariation P ε F (spaceCoordinates.symm ∘ A.vectorPlaneRestore X) =
          A.tensorPlaneRestore (fun i => coordinateFullLinearized (Q i) ε (A.jetChartMap i F) (X i))
theorem full_linearized_representatives {n : A.centers → ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (hP : ∀ j k r, (P j k r).SmoothCoeffs univ) :
    ∃ Q : A.centers → Fin 3 → Fin (polynomialFamilyDegree n) → Expression,
      (∀ i k r, (Q i k r).SmoothCoeffs univ) ∧
      A.PolynomialQuadraticRepresentation P Q ∧
      A.PolynomialLinearRepresentation P Q := by
  obtain ⟨Q,hQ,hquad,hpoly⟩ := A.polynomial_linearized_representatives P hP
  refine ⟨Q,hQ,hquad,?_⟩
  intro F hF X hX hsp ε
  rw [A.euclidean_vectorPlaneRestore_linearized hF X hX hsp,hpoly F hF X hX hsp ε,
    ← A.tensorPlaneRestore_add]
  congr 1
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression WeightedEstimates
namespace MixedExpression
lemma rescale_succ (G : Fin 4 → Base → Space) (c : Fin 3 → ℝ) (i : Fin 3) :
    rescale G c i.succ = fun p => c i • G i.succ p := by
  fin_cases i <;> rfl
lemma rescale_inverse (G : Fin 4 → Base → Space) (C : Fin 3 → ℝ)
    (hC : ∀ i, C i ≠ 0) : rescale (rescale G (fun i => (C i)⁻¹)) C = G := by
  funext i p
  fin_cases i <;> simp [rescale, smul_smul, hC]
end MixedExpression
namespace Expression
theorem compact_multilinear_variation_bound {U : Set Base} {O K : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (e : Expression) (he : e.SmoothCoeffs O) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Fin 4 → Base → Space) (s : ℝ) (C : Fin 3 → ℝ),
      0 < s → s ≤ 1 → (∀ i, 0 < C i) →
      (∀ i, ContDiff ℝ ∞ (G i)) → Set.MapsTo (lowJet (G 0)) U K →
      WeightedBound U s (m + e.order) B (lowJet (G 0)) →
      (∀ i : Fin 3, WeightedBound U s (m + e.order) (C i) (G i.succ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m
          (D * (C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)) /
            s ^ (e.loss + 6)) (fun p => (e.variations i).eval G (p, t)) := by
  obtain ⟨D, hD, hb⟩ := e.compact_three_variation_bound hU hO hK hKO he m B hB
  refine ⟨D, hD, ?_⟩
  intro G s C hs hs1 hC hG hGK hGb hHb t ht i
  let H := rescale G (fun j => (C j)⁻¹)
  have hH := rescale_smooth hG (fun j => (C j)⁻¹)
  have hunit : ∀ j : Fin 3, WeightedBound U s (m + e.order) 1 (H j.succ) := by
    intro j
    have h := (hHb j).const_smul hU.uniqueDiffOn (hG j.succ).contDiffOn (C j)⁻¹
    simpa only [H, rescale_succ, abs_of_pos (inv_pos.mpr (hC j)),
      inv_mul_cancel₀ (ne_of_gt (hC j))] using h
  have hnorm := hb H s hs hs1 hH hGK hGb hunit t ht i
  let W : ℝ := C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)
  have hW : 0 < W := by
    have h₀ := hC 0
    have h₁ := hC 1
    have h₂ := hC 2
    dsimp only [W]
    split_ifs <;> positivity
  have heval : (fun p => (e.variations i).eval G (p, t)) =
      (fun p => W • (e.variations i).eval H (p, t)) := by
    funext p
    have hr := rescale_inverse G C (fun j => ne_of_gt (hC j))
    have hv := e.variations_rescale hH C (p, t) i
    rw [hr] at hv
    exact hv
  rw [heval]
  have hsmooth := MixedExpression.parameter_smooth hH
    (fun p hp => hKO (hGK hp)) (e := e.variations i) (e.variations_smoothCoeffs hO he i) t
  have h := hnorm.const_smul hU.uniqueDiffOn hsmooth W
  convert h using 1
  rw [abs_of_pos hW]
  ring
end Expression
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Expression
open MixedExpression ParameterTaylor SmoothParameterIntegral WeightedEstimates
theorem compact_taylorRemainder_bound {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q) (e : Expression) (he : e.SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G H : Base → Space) (s C : ℝ),
      0 < s → s ≤ 1 → 0 < C → ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (lowJet (fun p => G p + t • H p)) U Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s (m + e.order) B
        (lowJet (fun p => G p + t • H p))) →
      WeightedBound U s (m + e.order) C H →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D * C ^ 3 / s ^ (e.loss + 6) / 2) (e.taylorRemainder G H θ) := by
  obtain ⟨D, hD, hd⟩ := e.compact_multilinear_variation_bound hU isOpen_univ hQ
    (Set.subset_univ Q) he m B hB
  refine ⟨D, hD, ?_⟩
  intro G H s C hs hs1 hC hG hH hGQ hGb hHb θ hθ
  apply weighted_taylorRemainder he hG hH θ hU hs
    (show 0 ≤ D * C ^ 3 / s ^ (e.loss + 6) by positivity) m
  intro j hj p hp t ht
  let V := varyBase (diagonalFamily G H) H t
  have hV : ∀ i, ContDiff ℝ ∞ (V i) :=
    varyBase_smooth (diagonalFamily_smooth hG hH) hH t
  have hVQ : Set.MapsTo (lowJet (V 0)) U Q := hGQ t ht
  have hVb : WeightedBound U s (m + e.order) B (lowJet (V 0)) := hGb t ht
  have hdirs : ∀ i : Fin 3, WeightedBound U s (m + e.order) C (V i.succ) := by
    intro i
    simpa only [V, varyBase_other _ _ _ (Fin.succ_ne_zero i), diagonalFamily_succ] using hHb
  have hv := hd V s (fun _ => C) hs hs1 (fun _ => hC) hV hVQ hVb hdirs θ hθ 2
  change WeightedBound U s m (D * (C * C * C) / s ^ (e.loss + 6))
    (fun p => (e.variations 2).eval V (p, θ)) at hv
  have hcubic : D * (C * C * C) / s ^ (e.loss + 6) = D * C ^ 3 / s ^ (e.loss + 6) := by ring
  rw [hcubic] at hv
  have hval := hv j hj p hp
  have hJ := eval_varyBase_joint_smooth (diagonalFamily_smooth hG hH) hH
    (e.variations_smoothCoeffs isOpen_univ he 2) θ
  have hslice := hJ.comp (contDiff_id.prodMk (contDiff_const (c := t)))
  change ContDiff ℝ ∞ (fun p => (e.variations 2).eval V (p, θ)) at hslice
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
    ((hslice.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt) hp] at hval
  exact hval
end ClosedSurfaceR4.JetPolynomial.Expression
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open MixedExpression ParameterTaylor WeightedEstimates
variable {n : ℕ}
public def taylorRemainder (P : Fin n → Expression) (ε : ℝ) (G H : Base → Space) (θ : ℝ) : Base → ℝ :=
  fun p => ∑ l, ε ^ (l.val + 1) * (P l).taylorRemainder G H θ p
lemma taylorRemainder_identity (P : Fin n → Expression) (ε : ℝ) (G H : Base → Space)
    (θ : ℝ) (p : Base) :
    taylorRemainder P ε G H θ p =
      eval P ε (fun q => G q + H q) (p, θ) - eval P ε G (p, θ) - variation P ε G H (p, θ) -
        (1 / 2 : ℝ) * ∑ l, ε ^ (l.val + 1) * ((P l).variations 1).eval (diagonalFamily G H) (p, θ) := by
  simp only [taylorRemainder, Expression.taylorRemainder, eval, variation, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma expression_taylorRemainder_smooth {e : Expression} (he : e.SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (θ : ℝ) :
    ContDiff ℝ ∞ (e.taylorRemainder G H θ) := by
  rw [← Expression.cubicRemainder_affine he hG hH θ]
  exact cubicRemainder_smooth (Expression.affinePolynomial_smooth he hG hH θ)
theorem compact_taylorRemainder_bound {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q) (P : Fin n → Expression)
    (hP : ∀ l, (P l).SmoothCoeffs Set.univ) (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G H : Base → Space) (s C ε : ℝ),
      0 < s → s ≤ 1 → 0 < C → 0 ≤ ε → ε ≤ 1 → ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (lowJet (fun p => G p + t • H p)) U Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s (m + order P) B
        (lowJet (fun p => G p + t • H p))) →
      WeightedBound U s (m + order P) C H →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (D * ε * C ^ 3 / s ^ loss P) (taylorRemainder P ε G H θ) := by
  classical
  have hex := fun l => (P l).compact_taylorRemainder_bound hU hQ (hP l) m B hB
  choose D hD hd using hex
  refine ⟨∑ l, D l / 2, Finset.sum_nonneg (fun l _ => div_nonneg (hD l) (by norm_num)), ?_⟩
  intro G H s C ε hs hs1 hC hε hε1 hG hH hGQ hGb hHb θ hθ
  have hval (l : Fin n) : WeightedBound U s m (D l / 2 * ε * C ^ 3 / s ^ loss P)
      (fun p => ε ^ (l.val + 1) * (P l).taylorRemainder G H θ p) := by
    have hDl := hD l
    have hl : (P l).order ≤ order P := Finset.le_sup (f := fun k => (P k).order) (Finset.mem_univ l)
    have hp := hd l G H s C hs hs1 hC hG hH hGQ
      (fun t ht => (hGb t ht).mono_order (Nat.add_le_add_left hl m))
      (hHb.mono_order (Nat.add_le_add_left hl m)) θ hθ
    have hp' : WeightedBound U s m (D l / 2 * C ^ 3 / s ^ loss P)
        ((P l).taylorRemainder G H θ) := by
      apply hp.mono_const
      have hpow := pow_le_pow_of_le_one hs.le hs1
        (Finset.le_sup (f := fun k => (P k).loss + 6) (Finset.mem_univ l))
      calc
        _ = (D l / 2 * C ^ 3) / s ^ ((P l).loss + 6) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hs _) hpow
    have hsm := expression_taylorRemainder_smooth (hP l) hG hH θ
    have hscaled := hp'.const_smul hU.uniqueDiffOn hsm.contDiffOn (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have hpow : ε ^ (l.val + 1) ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1 ≤ l.val + 1 by omega)
    calc
      _ ≤ ε * (D l / 2 * C ^ 3 / s ^ loss P) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
  have hsum := WeightedBound.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l => D l / 2 * ε * C ^ 3 / s ^ loss P)
    (fun l p => ε ^ (l.val + 1) * (P l).taylorRemainder G H θ p)
    (fun l _ => (contDiffOn_const.mul
      (expression_taylorRemainder_smooth (hP l) hG hH θ).contDiffOn)) (fun l _ => hval l)
  change WeightedBound U s m ((∑ l, D l / 2) * ε * C ^ 3 / s ^ loss P)
    (fun p => ∑ l, ε ^ (l.val + 1) * (P l).taylorRemainder G H θ p)
  simpa only [← Finset.sum_div, ← Finset.sum_mul] using hsum
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates MixedExpression
public def realVariation {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Fin 4 → Base → Space) (i : Fin 3) (t : ℝ) : Base → ℝ :=
  fun p => ∑ l, ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t)
theorem compact_real_variation_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : Fin 4 → Base → Space) (s ε : ℝ) (C : Fin 3 → ℝ),
      0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → (∀ j, 0 < C j) →
      (∀ j, ContDiff ℝ ∞ (G j)) → Set.MapsTo (lowJet (G 0)) U Q →
      WeightedBound U s (m + order P) B (lowJet (G 0)) →
      (∀ j : Fin 3, WeightedBound U s (m + order P) (C j) (G j.succ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin 3,
        WeightedBound U s m
          (D * ε * (C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)) / s ^ loss P)
          (realVariation P ε G i t) := by
  have hex (l : Fin n) := (P l).compact_multilinear_variation_bound hU hO hQ hQO (hP l) m B hB
  choose D hD hd using hex
  refine ⟨∑ l, D l, Finset.sum_nonneg (fun l _ => hD l), ?_⟩
  intro G s ε C hs hs1 hε hε1 hC hG hGQ hGb hHb t ht i
  let W := C 0 * (if 1 ≤ i then C 1 else 1) * (if 2 ≤ i then C 2 else 1)
  have hW : 0 ≤ W := by
    have h0 := (hC 0).le
    have h1 := (hC 1).le
    have h2 := (hC 2).le
    dsimp only [W]
    split_ifs <;> positivity
  have hv (l : Fin n) : WeightedBound U s m (D l * ε * W / s ^ loss P)
      (fun p => ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t)) := by
    have hDl := hD l
    have ho : (P l).order ≤ order P := Finset.le_sup (f := fun k => (P k).order) (Finset.mem_univ l)
    have hh := hd l G s C hs hs1 hC hG hGQ
      (hGb.mono_order (Nat.add_le_add_left ho m))
      (fun j => (hHb j).mono_order (Nat.add_le_add_left ho m)) t ht i
    have hsmall := hh.mono_const (div_le_div_of_nonneg_left (mul_nonneg (hD l) hW) (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1
        (Finset.le_sup (f := fun k => (P k).loss + 6) (Finset.mem_univ l))))
    have hsm := MixedExpression.parameter_smooth hG (fun p hp => hQO (hGQ hp))
      (e := (P l).variations i) ((P l).variations_smoothCoeffs hO (hP l) i) t
    have hscaled := hsmall.const_smul hU.uniqueDiffOn hsm (ε ^ (l.val + 1))
    apply hscaled.mono_const
    rw [abs_of_nonneg (pow_nonneg hε _)]
    have he : ε ^ (l.val + 1) ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one hε hε1 (show 1 ≤ l.val + 1 by omega)
    calc
      _ ≤ ε * (D l * W / s ^ loss P) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hh := WeightedBound.finset_sum hU.uniqueDiffOn hs.le Finset.univ
    (fun l => D l * ε * W / s ^ loss P)
    (fun l p => ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t))
    (fun l _ => contDiffOn_const.mul (MixedExpression.parameter_smooth hG (fun p hp => hQO (hGQ hp))
      (e := (P l).variations i) ((P l).variations_smoothCoeffs hO (hP l) i) t))
    (fun l _ => hv l)
  change WeightedBound U s m ((∑ l, D l) * ε * W / s ^ loss P)
    (fun p => ∑ l, ε ^ (l.val + 1) * ((P l).variations i).eval G (p,t))
  simpa only [← Finset.sum_div, ← Finset.sum_mul] using hh
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates MixedExpression
public def quadraticCross {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G H K : Base → Space) (t : ℝ) : Base → ℝ :=
  fun p => (1 / 2 : ℝ) * (realVariation P ε ![G,H,K,0] 1 t p +
    realVariation P ε ![G,K,H,0] 1 t p)
lemma pairFamily_smooth {G H K : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) :
    ∀ i, ContDiff ℝ ∞ (![G,H,K,0] i) := by
  intro i
  fin_cases i
  · exact hG
  · exact hH
  · exact hK
  · exact contDiff_const
lemma realVariation_smooth {n : ℕ} {P : Fin n → Expression}
    {U : Set Base} {O : Set LowJet} (hO : IsOpen O) (hP : ∀ l, (P l).SmoothCoeffs O)
    {G : Fin 4 → Base → Space} (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hQ : Set.MapsTo (lowJet (G 0)) U O) (ε : ℝ) (i : Fin 3) (t : ℝ) :
    ContDiffOn ℝ ∞ (realVariation P ε G i t) U :=
  ContDiffOn.sum fun l _ => contDiffOn_const.mul
    (MixedExpression.parameter_smooth hG hQ ((P l).variations_smoothCoeffs hO (hP l) i) t)
theorem quadraticCross_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G H K : Base → Space) (s ε C D : ℝ),
      0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C → 0 < D →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ H → ContDiff ℝ ∞ K →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      WeightedBound U s (m + order P) C H → WeightedBound U s (m + order P) D K →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C * D / s ^ loss P) (quadraticCross P ε G H K t) := by
  obtain ⟨E,hE,he⟩ := compact_real_variation_bound hU hO hQ hQO P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ hGb hHb hKb t ht
  have hh (X Y : Base → Space) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
      (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
      (hbX : WeightedBound U s (m + order P) A X)
      (hbY : WeightedBound U s (m + order P) B Y) :
      WeightedBound U s m (E * ε * A * B / s ^ loss P) (realVariation P ε ![G,X,Y,0] 1 t) := by
    have hb : ∀ j : Fin 3, WeightedBound U s (m + order P) (![A,B,1] j) (![G,X,Y,0] j.succ) := by
      intro j
      fin_cases j
      · exact hbX
      · exact hbY
      · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
    have hx := he ![G,X,Y,0] s ε ![A,B,1] hs hs1 hε hε1
      (fun j => by fin_cases j; exact hA; exact hB; norm_num)
      (pairFamily_smooth hG hX hY) hGQ hGb hb t ht 1
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 3) ≤ 1 by decide,
      show ¬ (2 : Fin 3) ≤ 1 by decide, ↓reduceIte, mul_one, mul_assoc] using hx
  have hsHK := realVariation_smooth hO hP (pairFamily_smooth hG hH hK)
    (fun _ hp => hQO (hGQ hp)) ε 1 t
  have hsKH := realVariation_smooth hO hP (pairFamily_smooth hG hK hH)
    (fun _ hp => hQO (hGQ hp)) ε 1 t
  have hb := (hh H K C D hC hD hH hK hHb hKb).add hU.uniqueDiffOn hs.le hsHK hsKH
    (hh K H D C hD hC hK hH hKb hHb)
  have hf := hb.const_smul hU.uniqueDiffOn (hsHK.add hsKH) (1 / 2 : ℝ)
  change WeightedBound U s m _ (quadraticCross P ε G H K t) at hf
  convert hf using 1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
public def tensorQuadraticCross {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G H K : Base → Space) (t : ℝ) : Base → PhaseMean.Tensor :=
  fun p k => quadraticCross (P k) ε G H K t p
public def tensorTaylorRemainder {n : ℕ} (P : Fin 3 → Fin n → Expression) (ε : ℝ)
    (G H : Base → Space) (t : ℝ) : Base → PhaseMean.Tensor :=
  fun p k => taylorRemainder (P k) ε G H t p
lemma tensorQuadraticCross_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    {G H K : Base → Space} (hG : ContDiff ℝ ∞ G)
    (hH : ContDiff ℝ ∞ H) (hK : ContDiff ℝ ∞ K) (ε t : ℝ) :
    ContDiff ℝ ∞ (tensorQuadraticCross P ε G H K t) := by
  apply contDiff_pi.mpr
  intro k
  apply contDiffOn_univ.mp
  exact contDiffOn_const.mul
    ((realVariation_smooth isOpen_univ (hP k) (pairFamily_smooth hG hH hK)
      (fun _ _ => Set.mem_univ _) ε 1 t).add
    (realVariation_smooth isOpen_univ (hP k) (pairFamily_smooth hG hK hH)
      (fun _ _ => Set.mem_univ _) ε 1 t))
lemma tensorTaylorRemainder_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (ε t : ℝ) :
    ContDiff ℝ ∞ (tensorTaylorRemainder P ε G H t) := by
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p => ∑ l, ε ^ (l.val + 1) * (P k l).taylorRemainder G H t p)
  exact ContDiff.sum fun l _ => contDiff_const.mul
    (expression_taylorRemainder_smooth (hP k l) hG hH t)
theorem tensorQuadraticCross_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G H K : Base → Space) (s ε C D : ℝ),
      0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C → 0 < D →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ H → ContDiff ℝ ∞ K →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      WeightedBound U s (m + tensorOrder P) C H →
      WeightedBound U s (m + tensorOrder P) D K → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C * D / s ^ tensorLoss P)
          (tensorQuadraticCross P ε G H K t) := by
  have hex (k : Fin 3) := quadraticCross_bound hU isOpen_univ hQ (Set.subset_univ Q)
    (P k) (hP k) m B hB
  choose E hE he using hex
  refine ⟨∑ k, E k, Finset.sum_nonneg (fun k _ => hE k), ?_⟩
  intro G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ hGb hHb hKb t ht
  have hsum : 0 ≤ ∑ k, E k := Finset.sum_nonneg (fun k _ => hE k)
  apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (tensorQuadraticCross_smooth hP hG hH hK ε t).contDiffOn
  · intro k
    have hEk := hE k
    have ho : order (P k) ≤ tensorOrder P :=
      Finset.le_sup (f := fun j => order (P j)) (Finset.mem_univ k)
    have hl : loss (P k) ≤ tensorLoss P :=
      Finset.le_sup (f := fun j => loss (P j)) (Finset.mem_univ k)
    have hb := he k G H K s ε C D hs hs1 hε hε1 hC hD hG hH hK hGQ
      (hGb.mono_order (Nat.add_le_add_left ho m))
      (hHb.mono_order (Nat.add_le_add_left ho m)) (hKb.mono_order (Nat.add_le_add_left ho m)) t ht
    apply hb.mono_const
    calc
      _ ≤ E k * ε * C * D / s ^ tensorLoss P :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 hl)
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ k)
theorem tensorTaylorRemainder_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G H : Base → Space) (s ε C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo (lowJet (fun p => G p + t • H p)) U Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s (m + tensorOrder P) B
        (lowJet (fun p => G p + t • H p))) →
      WeightedBound U s (m + tensorOrder P) C H → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C ^ 3 / s ^ tensorLoss P)
          (tensorTaylorRemainder P ε G H t) := by
  have hex (k : Fin 3) := compact_taylorRemainder_bound hU hQ (P k) (hP k) m B hB
  choose E hE he using hex
  refine ⟨∑ k, E k, Finset.sum_nonneg (fun k _ => hE k), ?_⟩
  intro G H s ε C hs hs1 hε hε1 hC hG hH hGQ hGb hHb t ht
  have hsum : 0 ≤ ∑ k, E k := Finset.sum_nonneg (fun k _ => hE k)
  apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
  · exact contDiffOn_pi.mp (tensorTaylorRemainder_smooth hP hG hH ε t).contDiffOn
  · intro k
    have hEk := hE k
    have ho : order (P k) ≤ tensorOrder P :=
      Finset.le_sup (f := fun j => order (P j)) (Finset.mem_univ k)
    have hl : loss (P k) ≤ tensorLoss P :=
      Finset.le_sup (f := fun j => loss (P j)) (Finset.mem_univ k)
    have hb := he k G H s C ε hs hs1 hC hε hε1 hG hH hGQ
      (fun t ht => (hGb t ht).mono_order (Nat.add_le_add_left ho m))
      (hHb.mono_order (Nat.add_le_add_left ho m)) t ht
    apply hb.mono_const
    calc
      _ ≤ E k * ε * C ^ 3 / s ^ tensorLoss P :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 hl)
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ k)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma coordinateQuadraticPolynomial_eq_cross {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (X : RealModes.RField 4) (t : ℝ) :
    coordinateQuadraticPolynomial P ε G X t = fun p => (1 / 2 : ℝ) •
      tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry) (X ∘ planeCoordinateIsometry) t
        (planeCoordinateIsometry.symm p) := by
  funext p k
  simp only [coordinateQuadraticPolynomial, tensorQuadraticCross, quadraticCross,
    realVariation, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma coordinateQuadraticInteraction_eq_cross {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (X Y : RealModes.RField 4) :
    coordinateQuadraticInteraction P ε G X Y = fun p =>
      (RealModes.realLinearizedTensor X Y p + RealModes.realMetricTensor Y p) +
      tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry) (Y ∘ planeCoordinateIsometry) 0
        (planeCoordinateIsometry.symm p) + coordinateQuadraticPolynomial P ε G Y 0 p := by
  funext p k
  simp only [coordinateQuadraticInteraction, tensorQuadraticCross, quadraticCross,
    realVariation, Pi.add_apply]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring
lemma coordinateTaylorRemainder_eq_tensor {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (X : RealModes.RField 4) :
    coordinateTaylorRemainder P ε G X =
      tensorTaylorRemainder P ε G (X ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm := rfl
theorem coordinateCross_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (X Y : RealModes.RField 4)
      (s ε C D : ℝ), 0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C → 0 < D →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (m + tensorOrder P) C X →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (m + tensorOrder P) D Y →
        WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) s m (E * ε * C * D / s ^ tensorLoss P)
          (tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry)
            (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm) := by
  obtain ⟨E,hE,he⟩ := tensorQuadraticCross_bound hU hQ P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G X Y s ε C D hs hs1 hε hε1 hC hD hG hX hY hGQ hGb hXb hYb
  have hx := weightedBound_comp_isometry planeCoordinateIsometry hX hXb
  have hy := weightedBound_comp_isometry planeCoordinateIsometry hY hYb
  have hb := he G (X ∘ planeCoordinateIsometry) (Y ∘ planeCoordinateIsometry)
    s ε C D hs hs1 hε hε1 hC hD hG (hX.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) hGQ hGb
    (fun j hj p hp => by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp, iteratedFDerivWithin_univ]
        using hx j hj p (Set.mem_univ p))
    (fun j hj p hp => by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp, iteratedFDerivWithin_univ]
        using hy j hj p (Set.mem_univ p)) 0 (by constructor <;> norm_num)
  exact weightedBound_comp_isometry_on planeCoordinateIsometry.symm hU
    (tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
      (hY.comp planeCoordinateIsometry.contDiff) ε 0) hb
theorem coordinateTaylorRemainder_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (X : RealModes.RField 4)
      (s ε C : ℝ), 0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ X →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo
        (lowJet (fun p => G p + t • X (planeCoordinateIsometry p))) U Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U s (m + tensorOrder P) B
        (lowJet (fun p => G p + t • X (planeCoordinateIsometry p)))) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (m + tensorOrder P) C X →
        WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) s m
          (E * ε * C ^ 3 / s ^ tensorLoss P) (coordinateTaylorRemainder P ε G X) := by
  obtain ⟨E,hE,he⟩ := tensorTaylorRemainder_bound hU hQ P hP m B hB
  refine ⟨E,hE,?_⟩
  intro G X s ε C hs hs1 hε hε1 hC hG hX hGQ hGb hXb
  have hx := weightedBound_comp_isometry planeCoordinateIsometry hX hXb
  have hb := he G (X ∘ planeCoordinateIsometry) s ε C hs hs1 hε hε1 hC hG
    (hX.comp planeCoordinateIsometry.contDiff) hGQ hGb
    (fun j hj p hp => by
      simpa only [iteratedFDerivWithin_of_isOpen j hU hp, iteratedFDerivWithin_univ]
        using hx j hj p (Set.mem_univ p)) 0 (by constructor <;> norm_num)
  rw [coordinateTaylorRemainder_eq_tensor]
  exact weightedBound_comp_isometry_on planeCoordinateIsometry.symm hU
    (tensorTaylorRemainder_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff) ε 0) hb
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
lemma polynomial_mixed_scale {E ε A B δ τ : ℝ} {p : ℕ}
    (hE : 0 ≤ E) (_hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : ε / τ ^ p ≤ 1) :
    E * ε * (A * δ * τ) * (B * δ ^ 2) / τ ^ p ≤ E * A * B * (δ ^ 3 / τ) := by
  have hτ2 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ.le hτ1
  calc
    _ = (E * A * B * (δ ^ 3 / τ)) * ((ε / τ ^ p) * τ ^ 2) := by field_simp
    _ ≤ (E * A * B * (δ ^ 3 / τ)) * 1 := by gcongr; exact (mul_le_of_le_one_left (sq_nonneg τ) hsmall).trans hτ2
    _ = _ := mul_one _
lemma polynomial_self_scale {E ε B δ τ : ℝ} {p : ℕ}
    (hE : 0 ≤ E) (_hε : 0 ≤ ε) (_hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδτ : δ ≤ τ) (hsmall : ε / τ ^ p ≤ 1) :
    E * ε * (B * δ ^ 2) * (B * δ ^ 2) / τ ^ p ≤ E * B ^ 2 * (δ ^ 3 / τ) := by
  have hδ1 : δ ≤ 1 := hδτ.trans hτ1
  have hdt : δ * τ ≤ 1 := (mul_le_of_le_one_left hτ.le hδ1).trans hτ1
  calc
    _ = (E * B ^ 2 * (δ ^ 3 / τ)) * ((ε / τ ^ p) * (δ * τ)) := by field_simp
    _ ≤ (E * B ^ 2 * (δ ^ 3 / τ)) * 1 := by gcongr; exact (mul_le_of_le_one_left (mul_nonneg hδ hτ.le) hsmall).trans hdt
    _ = _ := mul_one _
lemma polynomial_cubic_scale {E ε A δ τ : ℝ} {p : ℕ}
    (hE : 0 ≤ E) (_hε : 0 ≤ ε) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : ε / τ ^ p ≤ 1) :
    E * ε * (A * δ * τ) ^ 3 / τ ^ p ≤ E * A ^ 3 * (δ ^ 3 / τ) := by
  have hτ4 : τ ^ 4 ≤ 1 := pow_le_one₀ hτ.le hτ1
  calc
    _ = (E * A ^ 3 * (δ ^ 3 / τ)) * ((ε / τ ^ p) * τ ^ 4) := by field_simp
    _ ≤ (E * A ^ 3 * (δ ^ 3 / τ)) * 1 := by gcongr; exact (mul_le_of_le_one_left (pow_nonneg hτ.le _) hsmall).trans hτ4
    _ = _ := mul_one _
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma coordinateQuadraticPolynomial_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ) {G : Base → Space}
    {X : RealModes.RField 4} (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) (ε t : ℝ) :
    ContDiff ℝ ∞ (coordinateQuadraticPolynomial P ε G X t) := by
  rw [coordinateQuadraticPolynomial_eq_cross]
  exact ((tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
    (hX.comp planeCoordinateIsometry.contDiff) ε t).comp
    planeCoordinateIsometry.symm.contDiff).const_smul (1 / 2 : ℝ)
theorem scaled_coordinate_interaction_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (X Y : RealModes.RField 4)
      (τ ε δ A B : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ τ →
      0 < A → 0 < B → ε / τ ^ tensorLoss P ≤ 1 →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y →
      Set.MapsTo (lowJet G) U Q → WeightedBound U τ (m + tensorOrder P) B₀ (lowJet G) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m + tensorOrder P + 1) (A * δ * τ) X →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m + tensorOrder P + 1) (B * δ ^ 2) Y →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) τ m
        ((4 * 2 ^ m * (2 * A * B + B ^ 2) + E * (A * B + B ^ 2)) * (δ ^ 3 / τ))
        (coordinateQuadraticInteraction P ε G X Y) := by
  obtain ⟨E,hE,he⟩ := coordinateCross_bound hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall hG hX hY hGQ hGb hXb hYb
  let V := planeCoordinateIsometry.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage planeCoordinateIsometry.symm.continuous
  have hX0 := hXb.mono_order (show m + tensorOrder P ≤ m + tensorOrder P + 1 by omega)
  have hY0 := hYb.mono_order (show m + tensorOrder P ≤ m + tensorOrder P + 1 by omega)
  have hc := he G X Y τ ε (A * δ * τ) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hX hY hGQ hGb hX0 hY0
  have hcc := hc.mono_const (polynomial_mixed_scale hE hε hA.le hB.le hδ.le hτ hτ1 hsmall)
  have hy := he G Y Y τ ε (B * δ ^ 2) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hY hY hGQ hGb hY0 hY0
  have hyy := hy.mono_const (polynomial_self_scale hE hε hB.le hδ.le hτ hτ1 hδτ hsmall)
  have hsYY : ContDiffOn ℝ ∞ (tensorQuadraticCross P ε G (Y ∘ planeCoordinateIsometry)
      (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm) V := ((tensorQuadraticCross_smooth hP hG (hY.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
  have hyhalf := hyy.const_smul hV.uniqueDiffOn hsYY (1 / 2 : ℝ)
  have hys : WeightedBound V τ m (E * B ^ 2 * (δ ^ 3 / τ))
      (coordinateQuadraticPolynomial P ε G Y 0) := by
    rw [coordinateQuadraticPolynomial_eq_cross]
    apply hyhalf.mono_const
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hm := RealModes.weighted_cubic_remainder (n := 4) (m := m) isOpen_univ hτ hδ.le hδτ hA.le hB.le
    hX.contDiffOn hY.contDiffOn (hXb.mono_order (by omega)) (hYb.mono_order (by omega))
  have hsmetric : ContDiffOn ℝ ∞ (fun p => RealModes.realLinearizedTensor X Y p +
      RealModes.realMetricTensor Y p) V :=
    (RealModes.contDiffOn_realLinearizedTensor hV hX.contDiffOn hY.contDiffOn).add
      (RealModes.contDiffOn_realMetricTensor hV hY.contDiffOn)
  have hscross : ContDiffOn ℝ ∞ (tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry)
      (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm) V := ((tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
  have hmV := hm.restrict_open hV
  have hadd := (hmV.add hV.uniqueDiffOn hτ.le hsmetric hscross hcc).add hV.uniqueDiffOn hτ.le
    (hsmetric.add hscross) (coordinateQuadraticPolynomial_smooth hP hG hY ε 0).contDiffOn hys
  rw [coordinateQuadraticInteraction_eq_cross]
  convert hadd using 1 <;> first | rfl | ring
theorem scaled_coordinate_taylor_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (X : RealModes.RField 4)
      (τ ε δ A : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ → 0 < A →
      ε / τ ^ tensorLoss P ≤ 1 → ContDiff ℝ ∞ G → ContDiff ℝ ∞ X →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo
        (lowJet (fun p => G p + t • X (planeCoordinateIsometry p))) U Q) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U τ (m + tensorOrder P) B₀
        (lowJet (fun p => G p + t • X (planeCoordinateIsometry p)))) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m + tensorOrder P) (A * δ * τ) X →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) τ m
        (E * A ^ 3 * (δ ^ 3 / τ)) (coordinateTaylorRemainder P ε G X) := by
  obtain ⟨E,hE,he⟩ := coordinateTaylorRemainder_bound hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X τ ε δ A hτ hτ1 hε hε1 hδ hA hsmall hG hX hGQ hGb hXb
  exact (he G X τ ε (A * δ * τ) hτ hτ1 hε hε1 (by positivity) hG hX hGQ hGb hXb).mono_const
    (polynomial_cubic_scale hE hε hA.le hδ.le hτ hτ1 hsmall)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma free_forced_size {X Y : RealModes.RField 4}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    {τ δ A B : ℝ} {m : ℕ} (hτ : 0 < τ) (hδ : 0 ≤ δ) (hδτ : δ ≤ τ) (hB : 0 ≤ B)
    (hXb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (A * δ * τ) X)
    (hYb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (B * δ ^ 2) Y) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m ((A + B) * δ * τ) (X + Y) := by
  have hb := hXb.add isOpen_univ.uniqueDiffOn hτ.le hX.contDiffOn hY.contDiffOn hYb
  apply hb.mono_const
  calc
    _ ≤ A * δ * τ + B * (δ * τ) := by
      gcongr
      nlinarith
    _ = _ := by ring
lemma free_forced_lowJet_bounds {U : Set Base} (hU : IsOpen U)
    {G : Base → Space} {X Y : RealModes.RField 4}
    (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    {τ δ A B B₀ : ℝ} {m : ℕ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 ≤ δ) (hδτ : δ ≤ τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGb : WeightedBound U τ m B₀ (lowJet G))
    (hXb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m + 2) (A * δ * τ) X)
    (hYb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m + 2) (B * δ ^ 2) Y) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, WeightedBound U τ m (B₀ + A + B)
      (lowJet (fun p => G p + t • (X + Y) (planeCoordinateIsometry p))) := by
  have hs := free_forced_size hX hY hτ hδ hδτ hB hXb hYb
  have hsource := (weightedBound_comp_isometry planeCoordinateIsometry (hX.add hY) hs).restrict_open hU
  intro t ht
  have hb := lowJet_segment_bound hU hG ((hX.add hY).comp planeCoordinateIsometry.contDiff)
    hτ hτ1 (by positivity : 0 ≤ (A + B) * δ * τ) hGb hsource ht
  apply hb.mono_const
  have he : (A + B) * δ * τ / τ ^ 2 = (A + B) * (δ / τ) := by field_simp
  rw [he]
  have hratio : δ / τ ≤ 1 := (div_le_one hτ).2 hδτ
  have hh := mul_le_of_le_one_right (add_nonneg hA hB) hratio
  linarith
theorem free_forced_segment_margin {Q O : Set LowJet}
    (hQ : IsCompact Q) (hO : IsOpen O) (hQO : Q ⊆ O) :
    ∃ (ρ : ℝ) (Q' : Set LowJet), 0 < ρ ∧ IsCompact Q' ∧ Q ⊆ Q' ∧ Q' ⊆ O ∧
      ∀ {U : Set Base}, IsOpen U → ∀ {G : Base → Space} {X Y : RealModes.RField 4},
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y → Set.MapsTo (lowJet G) U Q →
      ∀ {τ δ A B : ℝ}, 0 < τ → τ ≤ 1 → 0 ≤ δ → δ ≤ τ → 0 ≤ A → 0 ≤ B →
      (A + B) * (δ / τ) ≤ ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ 2 (A * δ * τ) X →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ 2 (B * δ ^ 2) Y →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.MapsTo
        (lowJet (fun p => G p + t • (X + Y) (planeCoordinateIsometry p))) U Q' := by
  obtain ⟨ρ,Q',hρ,hQ',hQQ',hQ'O,hm⟩ := exists_lowJet_segment_margin hQ hO hQO
  refine ⟨ρ,Q',hρ,hQ',hQQ',hQ'O,?_⟩
  intro U hU G X Y hG hX hY hGQ τ δ A B hτ hτ1 hδ hδτ hA hB hsmall hXb hYb t ht
  have hs := free_forced_size hX hY hτ hδ hδτ hB hXb hYb
  have hsource := (weightedBound_comp_isometry planeCoordinateIsometry (hX.add hY) hs).restrict_open hU
  apply hm hU hG ((hX.add hY).comp planeCoordinateIsometry.contDiff) hGQ hτ hτ1
    (by positivity : 0 ≤ (A + B) * δ * τ) _ hsource t ht
  convert hsmall using 1
  field_simp
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
lemma coordinateFullLinearized_smooth_global {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    {G : Base → Space} {X : RField 4} (hG : ContDiff ℝ ∞ G)
    (hX : ContDiff ℝ ∞ X) (ε : ℝ) :
    ContDiff ℝ ∞ (coordinateFullLinearized P ε G X) := by
  apply (contDiffOn_univ.mp (contDiffOn_realLinearizedTensor isOpen_univ
    (hG.comp planeCoordinateIsometry.symm.contDiff).contDiffOn hX.contDiffOn)).add
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p => ∑ l, ε^(l.val+1) *
    (P k l).variation G (X ∘ planeCoordinateIsometry) (planeCoordinateIsometry.symm p,0))
  apply ContDiff.sum
  intro l _
  apply contDiff_const.mul
  have hs := (P k l).variation_smooth (U := univ) isOpen_univ hG
    (hX.comp planeCoordinateIsometry.contDiff) (fun _ _ => mem_univ _) (hP k l)
  have hs' : ContDiff ℝ ∞ ((P k l).variation G (X ∘ planeCoordinateIsometry)) := by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ] using hs
  exact hs'.comp (planeCoordinateIsometry.symm.contDiff.prodMk contDiff_const)
lemma combinedQuadraticMean_smooth_global {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    {G : Base → Space} {φ : ι → Base → ℝ} {H : ι → Base → Fin 4 → ℂ}
    (hG : ContDiff ℝ ∞ G) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hH : ∀ i, ContDiff ℝ ∞ (H i)) (ε τ : ℝ) :
    ContDiff ℝ ∞ (combinedQuadraticMean P ε G φ H τ 0) := by
  have hs : ContDiff ℝ ∞ (RealModes.zeroPhaseSum τ
      (fun i => coordinatePhase (φ i)) (fun i => coordinateAmplitude (H i))) := by
    apply contDiffOn_univ.mp
    apply ContDiffOn.sum
    intro i _
    apply contDiffOn_pi.mpr
    intro k
    exact QuadraticMean.contDiffOn_zeroPair
      (QuadraticMean.contDiffOn_derivativeAmplitude isOpen_univ
        ((hφ i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
        ((hH i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn τ _)
      (QuadraticMean.contDiffOn_derivativeAmplitude isOpen_univ
        ((hφ i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
        ((hH i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn τ _)
  apply hs.add
  apply contDiff_pi.mpr
  intro k
  apply ContDiff.sum
  intro i _
  exact (contDiffOn_univ.mp (quadraticMeanCoefficient_smooth isOpen_univ (hP k)
    hG (hφ i) (hH i) (fun _ _ => mem_univ _) ε τ 0)).comp
      planeCoordinateIsometry.symm.contDiff
lemma coordinateQuadraticInteraction_smooth_global {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    {G : Base → Space} {X Y : RField 4} (hG : ContDiff ℝ ∞ G)
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (ε : ℝ) :
    ContDiff ℝ ∞ (coordinateQuadraticInteraction P ε G X Y) := by
  rw [coordinateQuadraticInteraction_eq_cross]
  exact (((contDiffOn_univ.mp (contDiffOn_realLinearizedTensor isOpen_univ
    hX.contDiffOn hY.contDiffOn)).add
    (contDiffOn_univ.mp (contDiffOn_realMetricTensor isOpen_univ hY.contDiffOn))).add
    ((tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
      (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp
      planeCoordinateIsometry.symm.contDiff)).add
    (coordinateQuadraticPolynomial_smooth hP hG hY ε 0)
theorem perturbed_increment_estimate {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Set Base} {Q : Set LowJet} (hD : IsOpen D) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs univ)
    (m : ℕ) (B₀ A B : ℝ) (hB₀ : 1 ≤ B₀) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Base → Space) (φ : ι → Base → ℝ)
      (H : ι → Base → Fin 4 → ℂ) (Y : RField 4) (T : SmallModes.Base → PhaseMean.Tensor),
      ContDiff ℝ ∞ G → (∀ i, ContDiff ℝ ∞ (φ i)) →
      (∀ i, ContDiff ℝ ∞ (H i)) → ContDiff ℝ ∞ Y → ContDiff ℝ ∞ T →
      ∀ (τ ε δ η F E M : ℝ) (q : ℕ),
      0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ τ → 0 ≤ η →
      0 ≤ F → 0 ≤ E → 0 ≤ M → ε/τ^tensorLoss P ≤ 1 →
      let X := QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
        (fun i => coordinateAmplitude (H i))
      MapsTo (lowJet G) D Q → WeightedBound D τ (m+tensorOrder P) B₀ (lowJet G) →
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo
        (lowJet (fun p => G p+t • (X+Y) (planeCoordinateIsometry p))) D Q) →
      (∀ t ∈ Icc (0 : ℝ) 1, WeightedBound D τ (m+tensorOrder P) B₀
        (lowJet (fun p => G p+t • (X+Y) (planeCoordinateIsometry p)))) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ (m+tensorOrder P+1) (A*δ*τ) X →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ (m+tensorOrder P+1) (B*δ^2) Y →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' D) τ m
        (F*(δ*τ)*η^(q+1)) (coordinateFullLinearized P ε G X) →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' D) τ m
        (E*δ^2*η^(q+1))
        (coordinateFullLinearized P ε G Y+combinedNonzeroQuadratic P ε G φ H τ) →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' D) τ m
        (M*δ^2*η^(q+1)) (combinedQuadraticMean P ε G φ H τ 0-T) →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' D) τ m
        ((F+E+M+C)*(δ*η^(q+1)+δ^3/τ))
        (coordinateMetricMap P ε (fun p => G p+(X+Y) (planeCoordinateIsometry p))-
          coordinateMetricMap P ε G-T) := by
  obtain ⟨C₁,hC₁,h₁⟩ := scaled_coordinate_interaction_bound hD hQ P hP m B₀ hB₀
  obtain ⟨C₂,hC₂,h₂⟩ := scaled_coordinate_taylor_bound hD hQ P hP m B₀ hB₀
  let C := 4*2^m*(2*A*B+B^2)+C₁*(A*B+B^2)+C₂*(A+B)^3
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro G φ H Y T hG hφ hH hY hT τ ε δ η F E M q
    hτ hτ1 hε hε1 hδ hδτ hη hF hE hM hsmall X hGQ hGb hseg hsegb hXb hYb hlin hforced hmean
  have hX : ContDiff ℝ ∞ X := by
    apply ContDiff.sum
    intro i _
    exact contDiffOn_univ.mp (contDiffOn_displacement
      ((hφ i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
      ((hH i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn τ)
  let V := planeCoordinateIsometry.symm ⁻¹' D
  have hV : IsOpen V := hD.preimage planeCoordinateIsometry.symm.continuous
  have hsmX := coordinateFullLinearized_smooth_global hP hG hX ε
  have hsmY := coordinateFullLinearized_smooth_global hP hG hY ε
  have hsmMean := combinedQuadraticMean_smooth_global hP hG hφ hH ε τ
  have hsmNonzero : ContDiff ℝ ∞ (combinedNonzeroQuadratic P ε G φ H τ) := by
    have he := combined_quadratic_expansion P ε G φ H hφ hH τ 0
    have hs := ((contDiffOn_univ.mp (contDiffOn_realMetricTensor isOpen_univ hX.contDiffOn)).add
      (coordinateQuadraticPolynomial_smooth hP hG hX ε 0)).sub hsmMean
    have heq : combinedNonzeroQuadratic P ε G φ H τ =
        (realMetricTensor X + coordinateQuadraticPolynomial P ε G X 0) -
          combinedQuadraticMean P ε G φ H τ 0 := by
      ext p k
      have hh := congrArg (fun f => f p k) he
      change realMetricTensor X p k + coordinateQuadraticPolynomial P ε G X 0 p k =
        combinedQuadraticMean P ε G φ H τ 0 p k +
          combinedNonzeroQuadratic P ε G φ H τ p k at hh
      change combinedNonzeroQuadratic P ε G φ H τ p k =
        realMetricTensor X p k + coordinateQuadraticPolynomial P ε G X 0 p k -
          combinedQuadraticMean P ε G φ H τ 0 p k
      linarith only [hh]
    rw [heq]
    exact hs
  have hint := h₁ G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall
    hG hX hY hGQ hGb hXb hYb
  have hsum := free_forced_size hX hY hτ hδ.le hδτ hB.le hXb hYb
  have htaylor := h₂ G (X+Y) τ ε δ (A+B) hτ hτ1 hε hε1 hδ
    (add_pos hA hB) hsmall hG (hX.add hY) hseg hsegb (hsum.mono_order (by omega))
  have hsInt := coordinateQuadraticInteraction_smooth_global hP hG hX hY ε
  have hsTaylor : ContDiff ℝ ∞ (coordinateTaylorRemainder P ε G (X+Y)) :=
    (tensorTaylorRemainder_smooth hP hG
      ((hX.add hY).comp planeCoordinateIsometry.contDiff) ε 0).comp
      planeCoordinateIsometry.symm.contDiff
  have hb := (((hlin.add hV.uniqueDiffOn hτ.le hsmX.contDiffOn
    (hsmY.add hsmNonzero).contDiffOn hforced).add hV.uniqueDiffOn hτ.le
      (hsmX.add (hsmY.add hsmNonzero)).contDiffOn (hsmMean.sub hT).contDiffOn hmean).add
      hV.uniqueDiffOn hτ.le ((hsmX.add (hsmY.add hsmNonzero)).add (hsmMean.sub hT)).contDiffOn
      hsInt.contDiffOn hint).add hV.uniqueDiffOn hτ.le
      (((hsmX.add (hsmY.add hsmNonzero)).add (hsmMean.sub hT)).add hsInt).contDiffOn
      hsTaylor.contDiffOn htaylor
  have hi := free_forced_metric_increment_identity P ε hG φ H hφ hH τ hY T
  have hb' := hb.congr (fun p _ => congrFun hi p)
  apply hb'.mono_const
  have hd1 : δ ≤ 1 := hδτ.trans hτ1
  have hdt : δ*τ ≤ δ := mul_le_of_le_one_right hδ.le hτ1
  have hd2 : δ^2 ≤ δ := by nlinarith
  have hp : 0 ≤ η^(q+1) := pow_nonneg hη _
  have hx : 0 ≤ δ^3/τ := by positivity
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt hF) hp
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hE) hp
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hM) hp
  change _ ≤ (F+E+M+C)*(δ*η^(q+1)+δ^3/τ)
  dsimp [C]
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hF hE) hM) hx,
    mul_nonneg hC (mul_nonneg hδ.le hp)]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialFreeResidualFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialFreeResidualFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialFreeResidualDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialFreeResidualDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialFreeResidualSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialFreeResidualSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_atlas_polynomial_free_residual
    {n : A.centers → ℕ} {mQ : ℕ}
    (Pglobal : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (P : A.centers → Fin 3 → Fin mQ → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (hrep : A.PolynomialLinearRepresentation Pglobal P)
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (q m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
      {ε τ η : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i, (d i).G = A.jetChartMap i F) →
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → 0 ≤ η → η ≤ 1 →
      (∀ i, τ/s + ε/τ^tensorLoss (P i) ≤ η) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      A.TensorWeightedBound s N C u →
      A.TensorWeightedBound τ m (B*(δ*τ)*η^(q+1))
        (linearMetricTensor F (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u)+
          A.atlasPolynomialVariation Pglobal ε F
            (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u)) := by
  classical
  dsimp only
  let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
  choose D hD hread using fun i : A.centers => A.tensorPlaneRead_bound i
    (PolynomialSolveData.inputOrder (P := P i) q m)
  let C' := fun i => max 1 (D i*C)
  choose B E hB hE hfree using fun i : A.centers =>
    uniform_charted_free_family (R := R) (r := r i) (reference := reference i) (p i) hρ q m (C' i)
  let S := 1 + ∑ i : A.centers, E i
  have hS (i : A.centers) : E i ≤ S := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset A.centers))
      (f := E) (fun i _ => zero_le_one.trans (hE i)) (Finset.mem_univ i)
    change E i ≤ 1 + ∑ i : A.centers, E i
    linarith
  have hS0 : 0 ≤ S := by
    have hh : 0 ≤ ∑ i : A.centers, E i := Finset.sum_nonneg (fun i _ => zero_le_one.trans (hE i))
    change 0 ≤ 1 + ∑ i : A.centers, E i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩ := A.tensorPlaneRestore_bound m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro F hF ε τ η s d hG hd hτ hs hτs hs1 hε hη hη1 hηle hK δ hδ u hu hball hbu
  have hlocal (i : A.centers) : WeightedEstimates.WeightedBound univ s
      (PolynomialSolveData.inputOrder (P := P i) q m) (C' i) (A.tensorPlaneRead i u) := by
    have horder : PolynomialSolveData.inputOrder (P := P i) q m ≤ N := Finset.le_sup
      (f := fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
      (Finset.mem_univ i)
    have hbu' : A.TensorWeightedBound s (PolynomialSolveData.inputOrder (P := P i) q m) C u :=
      fun k => (hbu k).mono_order horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  let f := fun i => chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u)
  have hf (i : A.centers) : ContDiff ℝ ∞ (f i) :=
    (chartedFreeSum_smooth_support (d i).data hρ δ q (A.tensorPlaneRead i u)).1
  have hsp (i : A.centers) : tsupport (f i) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp
      ((chartedFreeSum_smooth_support (d i).data hρ δ q (A.tensorPlaneRead i u)).2 hx)
    exact hK i j hj
  have hres (i : A.centers) : WeightedEstimates.WeightedBound univ τ m
      (S*(δ*τ)*η^(q+1))
      (coordinateFullLinearized (P i) ε (A.jetChartMap i F) (f i)) := by
    have hh := (hfree i (d i).data (hd i) hτ hs hτs hs1 hε
      ((hηle i).trans hη1) δ hδ
      (A.tensorPlaneRead i u) (zero_le_one.trans (le_max_left _ _))
      (A.tensorPlaneRead_smooth i hu) (hball i) (hlocal i)).2
    change WeightedEstimates.WeightedBound univ τ m
      (E i*(δ*τ)*(τ/s+ε/τ^tensorLoss (P i))^(q+1))
      (coordinateFullLinearized (P i) ε (d i).G (f i)) at hh
    rw [hG i] at hh
    apply hh.mono_const
    have hlocalη : 0 ≤ τ/s+ε/τ^tensorLoss (P i) :=
      add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
      (pow_le_pow_left₀ hlocalη (hηle i) _) (pow_nonneg hlocalη _)
      (mul_nonneg hS0 (mul_nonneg hδ hτ.le))
  change A.TensorWeightedBound τ m _
    (linearMetricTensor F (spaceCoordinates.symm ∘ A.vectorPlaneRestore f)+
      A.atlasPolynomialVariation Pglobal ε F (spaceCoordinates.symm ∘ A.vectorPlaneRestore f))
  rw [hrep F hF f hf hsp ε]
  have hh := hrestore _ τ (S*(δ*τ)*η^(q+1)) hτ (hτs.trans hs1)
    (by positivity) (fun i => coordinateFullLinearized_smooth_global (hP i)
      (A.jetChartMap_smooth i hF) (hf i) ε) hres
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ)*η^(q+1)) = (D₀*S)*(δ*τ)*η^(q+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
      (pow_nonneg hη _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialSmoothFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialSmoothFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance polynomialSmoothDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialSmoothDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialSmoothSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialSmoothSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma atlasPolynomialVariation_smooth {n : A.centers → ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {F X : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hX : ContMDiff planeModel spaceModel ∞ X)
    (ε : ℝ) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.atlasPolynomialVariation P ε F X p)) := by
  apply A.tensorPlaneRestore_smooth
  intro i
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun p => ∑ l, ε^(l.val+1) *
    (P i k l).variation (A.jetChartMap i F)
      ((A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry)
      (planeCoordinateIsometry.symm p,0))
  apply ContDiff.sum
  intro l _
  apply contDiff_const.mul
  have hs := (P i k l).variation_smooth (U := univ) isOpen_univ
    (A.jetChartMap_smooth i hF)
    (((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff).comp
      planeCoordinateIsometry.contDiff) (fun _ _ => mem_univ _) (hP i k l)
  have hs' : ContDiff ℝ ∞ ((P i k l).variation (A.jetChartMap i F)
      ((A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry)) := by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ] using hs
  exact hs'.comp (planeCoordinateIsometry.symm.contDiff.prodMk contDiff_const)
lemma atlasPolynomialQuadratic_smooth {n : A.centers → ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {F X : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hX : ContMDiff planeModel spaceModel ∞ X)
    (ε : ℝ) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.atlasPolynomialQuadratic P ε F X p)) :=
  A.tensorPlaneRestore_smooth (fun i => coordinateQuadraticPolynomial_smooth (hP i)
    (A.jetChartMap_smooth i hF)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff) ε 0)
lemma atlasPolynomialRemainder_smooth {n : A.centers → ℕ}
    {P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression}
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) {F X : M → Space}
    (hF : ContMDiff planeModel spaceModel ∞ F) (hX : ContMDiff planeModel spaceModel ∞ X)
    (ε : ℝ) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.atlasPolynomialRemainder P ε F X p)) :=
  A.tensorPlaneRestore_smooth (fun i =>
    (tensorTaylorRemainder_smooth (hP i) (A.jetChartMap_smooth i hF)
      (((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff).comp
        planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance polynomialIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_increment_bound (m : ℕ) (A₀ B₀ : ℝ)
    (hA : 0 ≤ A₀) (hB : 0 ≤ B₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : A.centers → ℕ}
      (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
      (_hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
      (F U V : M → Space), ContMDiff planeModel spaceModel ∞ F →
      ContMDiff planeModel spaceModel ∞ U → ContMDiff planeModel spaceModel ∞ V →
      ∀ (T H : ∀ p : M, CovariantTwoTensor p),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (T p)) →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p)) →
      ∀ (τ ε δ C₁ C₂ C₃ E₁ E₂ : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ δ → δ ≤ τ →
      A.WeightedBound τ (m+1) (A₀*(δ*τ)) U →
      A.WeightedBound τ (m+1) (B₀*δ^2) V →
      A.TensorWeightedBound τ m C₁
        (linearMetricTensor F U+A.atlasPolynomialVariation P ε F U) →
      A.TensorWeightedBound τ m C₂
        (linearMetricTensor F V+A.atlasPolynomialVariation P ε F V+
          (inducedTensor U+A.atlasPolynomialQuadratic P ε F U)-H) →
      A.TensorWeightedBound τ m C₃ (H-T) →
      A.TensorWeightedBound τ m (E₁*(δ^3/τ))
        (A.atlasPolynomialQuadratic P ε F (U+V)-A.atlasPolynomialQuadratic P ε F U) →
      A.TensorWeightedBound τ m (E₂*(δ^3/τ)) (A.atlasPolynomialRemainder P ε F (U+V)) →
      A.TensorWeightedBound τ m (C₁+C₂+C₃+(D+E₁+E₂)*(δ^3/τ))
        (A.atlasPolynomialMetric P ε (F+(U+V))-A.atlasPolynomialMetric P ε F-T) := by
  obtain ⟨D,hD,hd⟩ := A.global_cubic_remainder_bound m A₀ B₀ hA hB
  refine ⟨D,hD,?_⟩
  intro n P hP F U V hF hU hV T H hT hH τ ε δ C₁ C₂ C₃ E₁ E₂
    hτ hτ1 hδ hδτ hbU hbV h₁ h₂ h₃ h₄ h₅
  have hUV := hU.add hV
  have hLU := (A.linearMetricTensor_smooth hF hU).add_section
    (A.atlasPolynomialVariation_smooth hP hF hU ε)
  have hLV := (A.linearMetricTensor_smooth hF hV).add_section
    (A.atlasPolynomialVariation_smooth hP hF hV ε)
  have hQU := (A.inducedTensor_smooth hU).add_section
    (A.atlasPolynomialQuadratic_smooth hP hF hU ε)
  have hs₂ := (hLV.add_section hQU).sub_section hH
  have hs₃ := hH.sub_section hT
  have hM := (A.linearMetricTensor_smooth hU hV).add_section (A.inducedTensor_smooth hV)
  have hPol := (A.atlasPolynomialQuadratic_smooth hP hF hUV ε).sub_section
    (A.atlasPolynomialQuadratic_smooth hP hF hU ε)
  have hRem := A.atlasPolynomialRemainder_smooth hP hF hUV ε
  have hb₁ := A.tensorWeightedBound_add hLU hs₂ hτ.le h₁ h₂
  have hb₂ := A.tensorWeightedBound_add (hLU.add_section hs₂) hs₃ hτ.le hb₁ h₃
  have hb₃ := A.tensorWeightedBound_add ((hLU.add_section hs₂).add_section hs₃) hM hτ.le hb₂
    (hd τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV)
  have hb₄ := A.tensorWeightedBound_add
    (((hLU.add_section hs₂).add_section hs₃).add_section hM) hPol hτ.le hb₃ h₄
  have hb₅ := A.tensorWeightedBound_add
    ((((hLU.add_section hs₂).add_section hs₃).add_section hM).add_section hPol) hRem hτ.le hb₄ h₅
  have hlin : linearMetricTensor F (U+V) = linearMetricTensor F U+linearMetricTensor F V := by
    have hh := linearMetricTensor_finite_sum F ![U,V] (by
      intro j
      fin_cases j
      · exact hU
      · exact hV)
    convert hh using 1
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    · funext p
      simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.add_apply]
  have herr : A.atlasPolynomialMetric P ε (F+(U+V))-A.atlasPolynomialMetric P ε F-T =
      (((((linearMetricTensor F U+A.atlasPolynomialVariation P ε F U)+
        (linearMetricTensor F V+A.atlasPolynomialVariation P ε F V+
          (inducedTensor U+A.atlasPolynomialQuadratic P ε F U)-H))+(H-T))+
        (linearMetricTensor U V+inducedTensor V))+
        (A.atlasPolynomialQuadratic P ε F (U+V)-A.atlasPolynomialQuadratic P ε F U))+
        A.atlasPolynomialRemainder P ε F (U+V) := by
    rw [A.atlas_polynomial_metric_taylor_identity P ε hF hUV,
      A.atlasPolynomialVariation_add P ε F hU hV,hlin,inducedTensor_add hU hV]
    abel
  rw [herr]
  convert hb₅ using 1
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialValueFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialValueFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance polynomialValueDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialValueDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialValueSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialValueSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_outer_cutoff (i : A.centers)
    {U : Set JetPolynomial.Base} (hU : IsOpen U)
    (houter : (chart (i : M)) '' tsupport (A.outer i) ⊆ U) :
    ∃ (K : Compacts JetPolynomial.Base) (χ : SupportedField (F := ℝ) K),
      tsupport (χ : JetPolynomial.Base → ℝ) ⊆ U ∧
      ∀ p ∈ tsupport (A.outer i), χ (chart (i : M) p) = 1 := by
  let S : Set JetPolynomial.Base := (chart (i : M)) '' tsupport (A.outer i)
  have hS : IsCompact S := (isClosed_tsupport (A.outer i)).isCompact.image_of_continuousOn
    ((chart (i : M)).continuousOn.mono (A.outer_support i))
  obtain ⟨V,hV,hSV,hVU,hVc⟩ := exists_open_between_and_isCompact_closure hS hU houter
  have hχex : ∃ χ : JetPolynomial.Base → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ range χ ⊆ Icc 0 1 ∧
      Function.support χ = V ∧ ∀ x, χ x = 1 ↔ x ∈ S := by
    obtain ⟨f₀, hf₀s, hf₀, hf₀r⟩ := hV.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    obtain ⟨g₀, hg₀s, hg₀, hg₀r⟩ := hS.isClosed.isOpen_compl.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    have hpos : ∀ x, f₀ x + g₀ x ≠ 0 := fun x hx => by
      have hf0 : f₀ x = 0 := by linarith [(hf₀r ⟨x, rfl⟩).1, (hg₀r ⟨x, rfl⟩).1]
      have hg0 : g₀ x = 0 := by linarith [(hf₀r ⟨x, rfl⟩).1, (hg₀r ⟨x, rfl⟩).1]
      have hnv : x ∉ V := by rw [← hf₀s]; exact not_not.mpr hf0
      have hnk : x ∉ Sᶜ := by rw [← hg₀s]; exact not_not.mpr hg0
      exact hnv (hSV (not_not.mp hnk))
    refine ⟨fun x => f₀ x / (f₀ x + g₀ x), hf₀.div (hf₀.add hg₀) hpos, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have ha : 0 < f₀ x + g₀ x := lt_of_le_of_ne (add_nonneg (hf₀r ⟨x, rfl⟩).1 (hg₀r ⟨x, rfl⟩).1) (Ne.symm (hpos x))
      exact ⟨div_nonneg (hf₀r ⟨x, rfl⟩).1 ha.le, (div_le_one ha).mpr (le_add_of_nonneg_right (hg₀r ⟨x, rfl⟩).1)⟩
    · ext x
      simp only [Function.mem_support, ne_eq, div_eq_zero_iff, hpos x, or_false]
      exact (hf₀s ▸ Iff.rfl : x ∈ Function.support f₀ ↔ x ∈ V)
    · intro x
      constructor
      · intro h1
        have hfg : f₀ x = f₀ x + g₀ x := (div_eq_one_iff_eq (hpos x)).mp h1
        have hg0 : g₀ x = 0 := by linarith
        have hnk : x ∉ Sᶜ := by rw [← hg₀s]; exact not_not.mpr hg0
        exact not_not.mp hnk
      · intro hx
        have hg0 : g₀ x = 0 := by by_contra h; exact (hg₀s ▸ h : x ∈ Sᶜ) hx
        simp only [hg0, add_zero]
        exact div_self (by simpa [hg0] using hpos x)
  obtain ⟨χ,hχ,_,hχs,hχone⟩ := hχex
  let K : Compacts JetPolynomial.Base := ⟨closure V,hVc⟩
  let χ' : SupportedField (F := ℝ) K := ContDiffMapSupportedIn.of_support_subset hχ
    (by rw [hχs]; exact subset_closure)
  refine ⟨K,χ',?_,?_⟩
  · change closure (Function.support χ) ⊆ U
    rw [hχs]
    exact hVU
  · intro p hp
    exact (hχone (chart (i : M) p)).mpr ⟨p,hp,rfl⟩
theorem atlas_polynomial_value_bound {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i)
    (Q : A.centers → Set LowJet) (hQ : ∀ i, IsCompact (Q i))
    (m : ℕ) (B : A.centers → ℝ) (hB : ∀ i, 1 ≤ B i) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      (∀ i, MapsTo (lowJet (A.jetChartMap i G)) (U i) (Q i)) →
      ∀ (s ε : ℝ), 0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      (∀ i, WeightedEstimates.WeightedBound (U i) s (m + tensorOrder (P i)) (B i)
        (lowJet (A.jetChartMap i G))) →
      A.TensorWeightedBound s m
        (D * ε / s ^ (Finset.univ.sup fun i : A.centers => tensorLoss (P i)))
        (A.atlasPolynomialValue P ε G) := by
  classical
  choose K χ hχU hχone using fun i => A.polynomial_outer_cutoff i (hU i) (houter i)
  choose C hC hc using fun i => coordinatePolynomialValue_bound (hQ i) (P i) (hP i)
    m (B i) (hB i)
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let N : A.centers → ℝ := fun i => supportedWeightedSeminorm (K i) 1 m (χ i)
  have hN (i) : 0 ≤ N i := apply_nonneg _ _
  let E : A.centers → ℝ := fun i => 2 ^ m * N i * C i
  have hE (i) : 0 ≤ E i := mul_nonneg (mul_nonneg (by positivity) (hN i)) (hC i)
  let E₀ : ℝ := ∑ i, E i
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun i _ => hE i)
  let loss : ℕ := Finset.univ.sup fun i : A.centers => tensorLoss (P i)
  refine ⟨D * E₀,mul_nonneg hD hE₀,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hb
  let f : A.centers → SmallModes.Base → Tensor :=
    fun i => coordinatePolynomialValue (P i) ε (A.jetChartMap i G) 0
  let ψ : A.centers → SmallModes.Base → ℝ :=
    fun i => (χ i) ∘ planeCoordinateIsometry.symm
  let g : A.centers → SmallModes.Base → Tensor := fun i x => ψ i x • f i x
  have hf (i) : ContDiff ℝ ∞ (f i) :=
    coordinatePolynomialValue_smooth (hP i) (A.jetChartMap_smooth i hG) ε
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := (χ i).contDiff.comp planeCoordinateIsometry.symm.contDiff
  have hg (i) : ContDiff ℝ ∞ (g i) := (hψ i).smul (hf i)
  have hψsp (i) : tsupport (ψ i) ⊆ planeCoordinateIsometry.symm ⁻¹' U i := by
    apply (show tsupport (ψ i) ⊆
      planeCoordinateIsometry.symm ⁻¹' tsupport (χ i) from ?_).trans (preimage_mono (hχU i))
    apply closure_minimal _ ((isClosed_tsupport (χ i)).preimage
      planeCoordinateIsometry.symm.continuous)
    intro x hx
    exact subset_tsupport (χ i) hx
  have hψb (i) : WeightedEstimates.WeightedBound univ s m (N i) (ψ i) :=
    weightedBound_comp_isometry planeCoordinateIsometry.symm (χ i).contDiff
      ((weightedBound_of_supportedSeminorm (1 : ℝ≥0) m (χ i)).shrink_scale hs.le hs1)
  have hgb (i) : WeightedEstimates.WeightedBound univ s m (E i * ε / s ^ tensorLoss (P i)) (g i) := by
    let V := planeCoordinateIsometry.symm ⁻¹' U i
    have hV : IsOpen V := (hU i).preimage planeCoordinateIsometry.symm.continuous
    have hlocal := (hψb i).restrict_open hV
    have hpoly := hc i (U i) (hU i) (A.jetChartMap_smooth i hG) (hGQ i)
      s ε hs hs1 hε hε1 (hb i)
    have hprod := hlocal.smul_real hV.uniqueDiffOn hs.le (hN i)
      (div_nonneg (mul_nonneg (hC i) hε) (pow_nonneg hs.le _))
      (hψ i).contDiffOn (hf i).contDiffOn hpoly
    have heq : 2 ^ m * N i * (C i * ε / s ^ tensorLoss (P i)) =
        E i * ε / s ^ tensorLoss (P i) := by dsimp [E]; ring
    rw [heq] at hprod
    exact hprod.extend_support hV
      ((tsupport_smul_subset_left (ψ i) (f i)).trans (hψsp i))
      (div_nonneg (mul_nonneg (hE i) hε) (pow_nonneg hs.le _))
  have hglobal (i) : WeightedEstimates.WeightedBound univ s m (E₀ * ε / s ^ loss) (g i) := by
    apply (hgb i).mono_const
    have hEi : E i ≤ E₀ := Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)
    calc
      E i * ε / s ^ tensorLoss (P i) ≤ E₀ * ε / s ^ tensorLoss (P i) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hEi hε) (pow_nonneg hs.le _)
      _ ≤ E₀ * ε / s ^ loss := div_le_div_of_nonneg_left (mul_nonneg hE₀ hε)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1
          (Finset.le_sup (f := fun i : A.centers => tensorLoss (P i)) (Finset.mem_univ i)))
  have hout := hd g s (E₀ * ε / s ^ loss) hs hs1
    (div_nonneg (mul_nonneg hE₀ hε) (pow_nonneg hs.le _)) hg hglobal
  have heq : A.tensorPlaneRestore g = A.atlasPolynomialValue P ε G := by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : p ∈ tsupport (A.outer i)
    · have hχp := hχone i p hp
      change A.outer i p • (A.tensorTriv i).symmL ℝ p
          (fiberFromThree ((χ i) (planeCoordinateIsometry.symm
            (planeCoordinateIsometry (chart (i : M) p))) • f i
              (planeCoordinateIsometry (chart (i : M) p)))) = _
      simp only [LinearIsometryEquiv.symm_apply_apply,hχp,one_smul]
      rfl
    · have hz : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp only [bundleRestore,hz,zero_smul]
  rw [heq] at hout
  convert hout using 1
  dsimp [loss]
  ring
theorem atlas_polynomial_value_bounds {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i)
    (Q : A.centers → Set LowJet) (hQ : ∀ i, IsCompact (Q i))
    (B : A.centers → ℕ → ℝ) (hB : ∀ i m, 1 ≤ B i m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      (∀ i, MapsTo (lowJet (A.jetChartMap i G)) (U i) (Q i)) →
      ∀ (s ε : ℝ), 0 < s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      (∀ i m, WeightedEstimates.WeightedBound (U i) s (m + tensorOrder (P i)) (B i m)
        (lowJet (A.jetChartMap i G))) →
      ∀ m, A.TensorWeightedBound s m
        (D m * ε / s ^ (Finset.univ.sup fun i : A.centers => tensorLoss (P i)))
        (A.atlasPolynomialValue P ε G) := by
  choose D hD hb using fun m => A.atlas_polynomial_value_bound P hP U hU houter Q hQ
    m (fun i => B i m) (fun i => hB i m)
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s ε hs hs1 hε hε1 hjet m
  exact hb m G hG hGQ s ε hs hs1 hε hε1 (fun i => hjet i m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance tensorLocalFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance tensorLocalFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance tensorLocalDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance tensorLocalDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance tensorLocalSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance tensorLocalSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem tensorPlaneRestore_bound_on_outer
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i)
    (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : A.centers → SmallModes.Base → Tensor),
      (∀ i, ContDiff ℝ ∞ (f i)) → ∀ (s C : ℝ), 0 < s → s ≤ 1 → 0 ≤ C →
      (∀ i, WeightedEstimates.WeightedBound (planeCoordinateIsometry.symm ⁻¹' U i) s m C (f i)) →
      A.TensorWeightedBound s m (D*C) (A.tensorPlaneRestore f) := by
  classical
  choose K χ hχU hχone using fun i => A.polynomial_outer_cutoff i (hU i) (houter i)
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let N : A.centers → ℝ := fun i => supportedWeightedSeminorm (K i) 1 m (χ i)
  have hN (i) : 0 ≤ N i := apply_nonneg _ _
  let E : A.centers → ℝ := fun i => 2^m * N i
  have hE (i) : 0 ≤ E i := mul_nonneg (by positivity) (hN i)
  let E₀ := ∑ i : A.centers, E i
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun i _ => hE i)
  refine ⟨D*E₀,mul_nonneg hD hE₀,?_⟩
  intro f hf s C hs hs1 hC hb
  let ψ : A.centers → SmallModes.Base → ℝ := fun i => (χ i) ∘ planeCoordinateIsometry.symm
  let g : A.centers → SmallModes.Base → Tensor := fun i x => ψ i x • f i x
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := (χ i).contDiff.comp planeCoordinateIsometry.symm.contDiff
  have hg (i) : ContDiff ℝ ∞ (g i) := (hψ i).smul (hf i)
  have hψsp (i) : tsupport (ψ i) ⊆ planeCoordinateIsometry.symm ⁻¹' U i := by
    apply (show tsupport (ψ i) ⊆ planeCoordinateIsometry.symm ⁻¹' tsupport (χ i) from ?_).trans
      (preimage_mono (hχU i))
    apply closure_minimal _ ((isClosed_tsupport (χ i)).preimage planeCoordinateIsometry.symm.continuous)
    intro x hx
    exact subset_tsupport (χ i) hx
  have hψb (i) : WeightedEstimates.WeightedBound univ s m (N i) (ψ i) :=
    weightedBound_comp_isometry planeCoordinateIsometry.symm (χ i).contDiff
      ((weightedBound_of_supportedSeminorm (1 : ℝ≥0) m (χ i)).shrink_scale hs.le hs1)
  have hgb (i) : WeightedEstimates.WeightedBound univ s m (E i*C) (g i) := by
    let V := planeCoordinateIsometry.symm ⁻¹' U i
    have hV : IsOpen V := (hU i).preimage planeCoordinateIsometry.symm.continuous
    have hprod := ((hψb i).restrict_open hV).smul_real hV.uniqueDiffOn hs.le (hN i) hC
      (hψ i).contDiffOn (hf i).contDiffOn (hb i)
    exact hprod.extend_support hV
      ((tsupport_smul_subset_left (ψ i) (f i)).trans (hψsp i)) (mul_nonneg (hE i) hC)
  have hglobal (i) : WeightedEstimates.WeightedBound univ s m (E₀*C) (g i) := by
    apply (hgb i).mono_const
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ i)) hC
  have hout := hd g s (E₀*C) hs hs1 (mul_nonneg hE₀ hC) hg hglobal
  have heq : A.tensorPlaneRestore g = A.tensorPlaneRestore f := by
    funext p
    apply Finset.sum_congr rfl
    intro i _
    by_cases hp : p ∈ tsupport (A.outer i)
    · have hχp := hχone i p hp
      change A.outer i p • (A.tensorTriv i).symmL ℝ p
        (fiberFromThree ((χ i) (planeCoordinateIsometry.symm
          (planeCoordinateIsometry (chart (i : M) p))) • f i
            (planeCoordinateIsometry (chart (i : M) p)))) = _
      simp only [planeCoordinateIsometry.symm_apply_apply,hχp,one_smul]
      rfl
    · have hz : A.outer i p = 0 := image_eq_zero_of_notMem_tsupport hp
      simp only [bundleRestore,hz,zero_smul]
  rw [heq] at hout
  simpa only [mul_assoc] using hout
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
public def coordinatePolynomialInteraction {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (X Y : RealModes.RField 4) : SmallModes.Base → PhaseMean.Tensor :=
  (tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry)
    (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm)+
    coordinateQuadraticPolynomial P ε G Y 0
lemma coordinatePolynomialInteraction_smooth {n : ℕ}
    {P : Fin 3 → Fin n → Expression} (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    {G : Base → Space} {X Y : RealModes.RField 4}
    (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (ε : ℝ) :
    ContDiff ℝ ∞ (coordinatePolynomialInteraction P ε G X Y) :=
  ((tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff).add
    (coordinateQuadraticPolynomial_smooth hP hG hY ε 0)
lemma coordinate_quadratic_add {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {X Y : RealModes.RField 4} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    coordinateQuadraticPolynomial P ε G (X+Y) 0 =
      coordinateQuadraticPolynomial P ε G X 0+coordinatePolynomialInteraction P ε G X Y := by
  have hh := coordinateFullQuadratic_add P ε G hX hY
  funext x k
  have he := congrArg (fun f => f x k) hh
  have hm := congrFun (RealModes.realMetricTensor_add
    (hX.differentiable (by simp) x) (hY.differentiable (by simp) x)) k
  have hc := congrArg (fun f => f x k) (coordinateQuadraticInteraction_eq_cross P ε G X Y)
  change RealModes.realMetricTensor (X+Y) x k+_ =
    (RealModes.realMetricTensor X x k+_)+coordinateQuadraticInteraction P ε G X Y x k at he
  change coordinateQuadraticPolynomial P ε G (X+Y) 0 x k =
    coordinateQuadraticPolynomial P ε G X 0 x k+
      (tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry) (Y ∘ planeCoordinateIsometry) 0
        (planeCoordinateIsometry.symm x) k+coordinateQuadraticPolynomial P ε G Y 0 x k)
  simp only [Pi.add_apply] at hm hc
  change RealModes.realMetricTensor (X+Y) x k =
    RealModes.realMetricTensor X x k+RealModes.realLinearizedTensor X Y x k+
      RealModes.realMetricTensor Y x k at hm
  linarith only [he,hm,hc]
theorem scaled_polynomial_interaction_bound {n : ℕ} {U : Set Base} {Q : Set LowJet}
    (hU : IsOpen U) (hQ : IsCompact Q)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs Set.univ)
    (m : ℕ) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (X Y : RealModes.RField 4)
      (τ ε δ A B : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ τ →
      0 < A → 0 < B → ε/τ^tensorLoss P ≤ 1 →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ X → ContDiff ℝ ∞ Y →
      Set.MapsTo (lowJet G) U Q → WeightedBound U τ (m+tensorOrder P) B₀ (lowJet G) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m+tensorOrder P+1) (A*δ*τ) X →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ (m+tensorOrder P+1) (B*δ^2) Y →
      WeightedBound (planeCoordinateIsometry.symm ⁻¹' U) τ m
        (E*(A*B+B^2)*(δ^3/τ)) (coordinatePolynomialInteraction P ε G X Y) := by
  obtain ⟨E,hE,he⟩ := coordinateCross_bound hU hQ P hP m B₀ hB₀
  refine ⟨E,hE,?_⟩
  intro G X Y τ ε δ A B hτ hτ1 hε hε1 hδ hδτ hA hB hsmall hG hX hY hGQ hGb hXb hYb
  let V := planeCoordinateIsometry.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage planeCoordinateIsometry.symm.continuous
  have hX0 := hXb.mono_order (show m + tensorOrder P ≤ m + tensorOrder P + 1 by omega)
  have hY0 := hYb.mono_order (show m + tensorOrder P ≤ m + tensorOrder P + 1 by omega)
  have hc := he G X Y τ ε (A * δ * τ) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hX hY hGQ hGb hX0 hY0
  have hcc := hc.mono_const (polynomial_mixed_scale hE hε hA.le hB.le hδ.le hτ hτ1 hsmall)
  have hy := he G Y Y τ ε (B * δ ^ 2) (B * δ ^ 2) hτ hτ1 hε hε1
    (by positivity) (by positivity) hG hY hY hGQ hGb hY0 hY0
  have hyy := hy.mono_const (polynomial_self_scale hE hε hB.le hδ.le hτ hτ1 hδτ hsmall)
  have hsYY : ContDiffOn ℝ ∞ (tensorQuadraticCross P ε G (Y ∘ planeCoordinateIsometry)
      (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm) V := ((tensorQuadraticCross_smooth hP hG (hY.comp planeCoordinateIsometry.contDiff)
    (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
  have hyhalf := hyy.const_smul hV.uniqueDiffOn hsYY (1 / 2 : ℝ)
  have hys : WeightedBound V τ m (E * B ^ 2 * (δ ^ 3 / τ))
      (coordinateQuadraticPolynomial P ε G Y 0) := by
    rw [coordinateQuadraticPolynomial_eq_cross]
    apply hyhalf.mono_const
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  have hscross : ContDiffOn ℝ ∞ (tensorQuadraticCross P ε G (X ∘ planeCoordinateIsometry)
      (Y ∘ planeCoordinateIsometry) 0 ∘ planeCoordinateIsometry.symm) V :=
    ((tensorQuadraticCross_smooth hP hG (hX.comp planeCoordinateIsometry.contDiff)
      (hY.comp planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
  have hadd := hcc.add hV.uniqueDiffOn hτ.le hscross
    (coordinateQuadraticPolynomial_smooth hP hG hY ε 0).contDiffOn hys
  convert hadd using 1 <;> first | rfl | ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasInteractionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasInteractionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance atlasInteractionDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasInteractionDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasInteractionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasInteractionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma atlasPolynomialQuadratic_difference {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    (F X Y : M → Space) (hX : ContMDiff planeModel spaceModel ∞ X)
    (hY : ContMDiff planeModel spaceModel ∞ Y) :
    A.atlasPolynomialQuadratic P ε F (X+Y)-A.atlasPolynomialQuadratic P ε F X =
      A.tensorPlaneRestore (fun i => coordinatePolynomialInteraction (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)
        (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm)) := by
  unfold atlasPolynomialQuadratic
  rw [← A.tensorPlaneRestore_sub]
  congr 1
  funext i
  have he : A.jetChartMap i (X+Y) ∘ planeCoordinateIsometry.symm =
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)+
        (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm) := by
    rw [A.jetChartMap_add]
    rfl
  simp only [Pi.sub_apply,he,coordinate_quadratic_add (P i) ε (A.jetChartMap i F)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
    ((A.jetChartMap_smooth i hY).comp planeCoordinateIsometry.symm.contDiff),add_sub_cancel_left]
theorem atlas_polynomial_interaction_bound {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i)
    (Q : A.centers → Set LowJet) (hQ : ∀ i, IsCompact (Q i))
    (m : ℕ) (B C D : A.centers → ℝ) (hB : ∀ i, 1 ≤ B i)
    (hC : ∀ i, 0 < C i) (hD : ∀ i, 0 < D i) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (F X Y : M → Space),
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ X →
      ContMDiff planeModel spaceModel ∞ Y →
      ∀ τ ε δ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ τ →
      (∀ i, ε/τ^tensorLoss (P i) ≤ 1) →
      (∀ i, MapsTo (lowJet (A.jetChartMap i F)) (U i) (Q i)) →
      (∀ i, WeightedEstimates.WeightedBound (U i) τ (m+tensorOrder (P i)) (B i)
        (lowJet (A.jetChartMap i F))) →
      (∀ i, WeightedEstimates.WeightedBound univ τ (m+tensorOrder (P i)+1)
        (C i*δ*τ) (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)) →
      (∀ i, WeightedEstimates.WeightedBound univ τ (m+tensorOrder (P i)+1)
        (D i*δ^2) (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm)) →
      A.TensorWeightedBound τ m (E*(δ^3/τ))
        (A.atlasPolynomialQuadratic P ε F (X+Y)-A.atlasPolynomialQuadratic P ε F X) := by
  classical
  choose E hE he using fun i : A.centers => scaled_polynomial_interaction_bound (hU i) (hQ i)
    (P i) (hP i) m (B i) (hB i)
  obtain ⟨D₀,hD₀,hd⟩ := A.tensorPlaneRestore_bound_on_outer U hU houter m
  let S := ∑ i : A.centers, E i*(C i*D i+(D i)^2)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (hE i)
    (add_nonneg (mul_nonneg (hC i).le (hD i).le) (sq_nonneg _)))
  refine ⟨D₀*S,mul_nonneg hD₀ hS,?_⟩
  intro F X Y hF hX hY τ ε δ hτ hτ1 hε hε1 hδ hδτ hsmall hGQ hGb hXb hYb
  have hlocal (i : A.centers) := he i (A.jetChartMap i F)
    (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)
    (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm) τ ε δ (C i) (D i)
    hτ hτ1 hε hε1 hδ hδτ (hC i) (hD i) (hsmall i) (A.jetChartMap_smooth i hF)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
    ((A.jetChartMap_smooth i hY).comp planeCoordinateIsometry.symm.contDiff)
    (hGQ i) (hGb i) (hXb i) (hYb i)
  have hb (i : A.centers) : WeightedEstimates.WeightedBound
      (planeCoordinateIsometry.symm ⁻¹' U i) τ m (S*(δ^3/τ))
      (coordinatePolynomialInteraction (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)
        (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm)) :=
    (hlocal i).mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => mul_nonneg (hE j)
        (add_nonneg (mul_nonneg (hC j).le (hD j).le) (sq_nonneg _))) (Finset.mem_univ i))
      (div_nonneg (pow_nonneg hδ.le _) hτ.le))
  have hh := hd _ (fun i => coordinatePolynomialInteraction_smooth (hP i)
    (A.jetChartMap_smooth i hF)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
    ((A.jetChartMap_smooth i hY).comp planeCoordinateIsometry.symm.contDiff) ε)
    τ (S*(δ^3/τ)) hτ hτ1 (mul_nonneg hS (div_nonneg (pow_nonneg hδ.le _) hτ.le)) hb
  rw [A.atlasPolynomialQuadratic_difference P ε F X Y hX hY]
  simpa only [mul_assoc] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasRemainderFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasRemainderFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
local instance atlasRemainderDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasRemainderDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasRemainderSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasRemainderSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_remainder_bound {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ U i)
    (Q : A.centers → Set LowJet) (hQ : ∀ i, IsCompact (Q i))
    (m : ℕ) (B C : A.centers → ℝ) (hB : ∀ i, 1 ≤ B i) (hC : ∀ i, 0 < C i) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (F X : M → Space),
      ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ X →
      ∀ τ ε δ : ℝ, 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < δ →
      (∀ i, ε/τ^tensorLoss (P i) ≤ 1) →
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → MapsTo
        (lowJet (fun x => A.jetChartMap i F x+t • A.jetChartMap i X x)) (U i) (Q i)) →
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → WeightedEstimates.WeightedBound (U i) τ
        (m+tensorOrder (P i)) (B i)
        (lowJet (fun x => A.jetChartMap i F x+t • A.jetChartMap i X x))) →
      (∀ i, WeightedEstimates.WeightedBound univ τ (m+tensorOrder (P i))
        (C i*δ*τ) (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)) →
      A.TensorWeightedBound τ m (E*(δ^3/τ)) (A.atlasPolynomialRemainder P ε F X) := by
  classical
  choose E hE he using fun i : A.centers => scaled_coordinate_taylor_bound (hU i) (hQ i)
    (P i) (hP i) m (B i) (hB i)
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound_on_outer U hU houter m
  let S := ∑ i : A.centers, E i*(C i)^3
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (hE i) (pow_nonneg (hC i).le _))
  refine ⟨D*S,mul_nonneg hD hS,?_⟩
  intro F X hF hX τ ε δ hτ hτ1 hε hε1 hδ hsmall hseg hsegb hXb
  have hlocal (i : A.centers) := he i (A.jetChartMap i F)
    (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) τ ε δ (C i)
    hτ hτ1 hε hε1 hδ (hC i) (hsmall i) (A.jetChartMap_smooth i hF)
    ((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff)
  have hbound (i : A.centers) : WeightedEstimates.WeightedBound
      (planeCoordinateIsometry.symm ⁻¹' U i) τ m (S*(δ^3/τ))
      (coordinateTaylorRemainder (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)) := by
    have hb := hlocal i
      (by simpa only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply] using hseg i)
      (by simpa only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply] using hsegb i)
      (hXb i)
    exact hb.mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => mul_nonneg (hE j) (pow_nonneg (hC j).le _))
        (Finset.mem_univ i)) (div_nonneg (pow_nonneg hδ.le _) hτ.le))
  have hsmooth (i : A.centers) : ContDiff ℝ ∞
      (coordinateTaylorRemainder (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)) := by
    exact (tensorTaylorRemainder_smooth (hP i) (A.jetChartMap_smooth i hF)
      (((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff).comp
        planeCoordinateIsometry.contDiff) ε 0).comp planeCoordinateIsometry.symm.contDiff
  have hh := hd _ hsmooth τ (S*(δ^3/τ)) hτ hτ1
    (mul_nonneg hS (div_nonneg (pow_nonneg hδ.le _) hτ.le)) hbound
  simpa only [atlasPolynomialRemainder,mul_assoc] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff Pointwise
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma lowJet_segment_mem_add_closedBall {U : Set Base} (hU : IsOpen U)
    {G H : Base → Space} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    {K : Set LowJet} (hmap : MapsTo (lowJet G) U K)
    {τ δ C : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 ≤ δ) (hδτ : δ ≤ τ) (hC : 0 ≤ C)
    (hHb : WeightedBound U τ 2 (C*δ*τ) H) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    MapsTo (lowJet (fun x => G x+t • H x)) U (K+Metric.closedBall 0 C) := by
  have hc : (C*δ*τ)/τ^2 ≤ C := by
    apply (div_le_iff₀ (sq_pos_of_pos hτ)).2
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hδτ hτ.le) hC]
  have hv := weighted_variationLowJet hU hH hτ hτ1
    (mul_nonneg (mul_nonneg hC hδ) hτ.le) 0 hHb
  intro x hx
  rw [lowJet_affine hG hH t x]
  apply Set.add_mem_add (hmap hx)
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((hv.norm_le hx).trans hc)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_jet_profiles
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hUK : ∀ i, U i ⊆ KU i)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) :
    ∃ (Q : A.centers → Set LowJet) (B : A.centers → ℕ → ℝ),
      (∀ i, IsCompact (Q i)) ∧ (∀ i m, 1 ≤ B i m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
      (∀ m, A.ShiftedBound 2 m s (R m) G) →
      (∀ i, MapsTo (lowJet (A.jetChartMap i G)) (U i) (Q i)) ∧
      ∀ i m, WeightedEstimates.WeightedBound (U i) s m (B i m) (lowJet (A.jetChartMap i G)) := by
  classical
  choose E hE he using fun i m => A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  let C := fun i m => ‖spaceCoordinates.toContinuousLinearMap‖ * E i m * R m
  have hC (i m) : 0 ≤ C i m := mul_nonneg
    (mul_nonneg (norm_nonneg _) (hE i m)) (hR m)
  have hpref (G : M → Space) (hG : ContMDiff planeModel spaceModel ∞ G)
      (s : ℝ≥0) (hs : 0 < (s:ℝ)) (hs1 : s ≤ 1)
      (hb : ∀ m, A.ShiftedBound 2 m s (R m) G) (i m j) (hj : j ≤ m+2) :
      WeightedEstimates.WeightedBound (U i) 1 j (C i m/(s:ℝ)^(j-2)) (A.jetChartMap i G) := by
    have hh := (he i m G s (R m) hs hs1 (hR m) hG (hb m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i hG).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    have hc := weightedBound_comp_isometry planeCoordinateIsometry
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)) hh
    have heq : (spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ planeCoordinateIsometry =
        A.jetChartMap i G := by
      funext x
      have hx := congrFun (A.jetChartMap_plane i G) (planeCoordinateIsometry x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    change WeightedEstimates.WeightedBound univ 1 j _
      ((spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ planeCoordinateIsometry) at hc
    rw [heq] at hc
    have hb' : WeightedEstimates.WeightedBound univ 1 j (C i m/(s:ℝ)^(j-2)) (A.jetChartMap i G) := by
      simpa only [C,mul_div_assoc,mul_assoc] using hc
    exact hb'.restrict_open (hU i)
  choose Q hQ hmaps using fun i => bounded_lowJet_range (hU i) (KU i) (hUK i) (hC i 0)
  choose D hD hd using fun i m => bounded_lowJet_prefix (hU i) (KU i) (hUK i) m
  refine ⟨Q,fun i m => D i m+C i m,hQ,fun i m => (hD i m).trans
    (le_add_of_nonneg_right (hC i m)),?_⟩
  intro G hG s hs hs1 hb
  constructor
  · intro i
    apply hmaps i _ (A.jetChartMap_smooth i hG)
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref G hG s hs hs1 hb i 0 2 (by omega)
  · intro i m
    exact hd i m (A.jetChartMap i G) (A.jetChartMap_smooth i hG) s (C i m)
      hs hs1 (hC i m) (hpref G hG s hs hs1 hb i m)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators Pointwise
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_nonlinear_profiles {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (Ω : A.centers → Set JetPolynomial.Base) (hΩ : ∀ i, IsOpen (Ω i))
    (KΩ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hΩK : ∀ i, Ω i ⊆ KΩ i)
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ Ω i)
    (R U V : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (hU : ∀ m, 0 ≤ U m) (hV : ∀ m, 0 ≤ V m) :
    ∃ E₁ E₂ : ℕ → ℝ, (∀ m, 0 ≤ E₁ m) ∧ (∀ m, 0 ≤ E₂ m) ∧
      ∀ (G X Y : M → Space), ContMDiff planeModel spaceModel ∞ G →
      ContMDiff planeModel spaceModel ∞ X → ContMDiff planeModel spaceModel ∞ Y →
      ∀ (s : ℝ≥0) (τ ε δ : ℝ), 0 < τ → 0 < (s:ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → 0 < δ → δ ≤ τ →
      (∀ i, ε/τ^tensorLoss (P i) ≤ 1) →
      (∀ m, A.ShiftedBound 2 m s (R m) G) →
      (∀ m, A.WeightedBound τ m (U m*(δ*τ)) X) →
      (∀ m, A.WeightedBound τ m (V m*δ^2) Y) →
      (∀ m, A.TensorWeightedBound τ m (E₁ m*(δ^3/τ))
        (A.atlasPolynomialQuadratic P ε G (X+Y)-A.atlasPolynomialQuadratic P ε G X)) ∧
      (∀ m, A.TensorWeightedBound τ m (E₂ m*(δ^3/τ))
        (A.atlasPolynomialRemainder P ε G (X+Y))) := by
  classical
  obtain ⟨K,B,hK,hB,hjet⟩ := A.atlas_jet_profiles Ω hΩ KΩ hΩK R hR
  choose D hD hd using fun i m => A.jetPlaneRead_bound i m
  let Cx := fun i m => 1+D i m*U m
  let Cy := fun i m => 1+D i m*V m
  let C := fun i m => Cx i m+Cy i m
  have hCx (i m) : 0 < Cx i m := by
    dsimp [Cx]
    linarith [mul_nonneg (hD i m) (hU m)]
  have hCy (i m) : 0 < Cy i m := by
    dsimp [Cy]
    linarith [mul_nonneg (hD i m) (hV m)]
  have hC (i m) : 0 < C i m := add_pos (hCx i m) (hCy i m)
  let K' := fun i => K i+Metric.closedBall (0 : LowJet) (C i 2)
  have hK' (i) : IsCompact (K' i) := (hK i).add (isCompact_closedBall _ _)
  choose E₁ hE₁ he₁ using fun m => A.atlas_polynomial_interaction_bound P hP Ω hΩ houter K hK m
    (fun i => B i (m+tensorOrder (P i)))
    (fun i => Cx i (m+tensorOrder (P i)+1)) (fun i => Cy i (m+tensorOrder (P i)+1))
    (fun i => hB i _) (fun i => hCx i _) (fun i => hCy i _)
  choose E₂ hE₂ he₂ using fun m => A.atlas_polynomial_remainder_bound P hP Ω hΩ houter K' hK' m
    (fun i => B i (m+tensorOrder (P i))+C i (m+tensorOrder (P i)+2))
    (fun i => C i (m+tensorOrder (P i)))
    (fun i => (hB i _).trans (le_add_of_nonneg_right (hC i _).le)) (fun i => hC i _)
  refine ⟨E₁,E₂,hE₁,hE₂,?_⟩
  intro G X Y hG hX hY s τ ε δ hτ hs hτs hs1 hε hε1 hδ hδτ hsmall hGb hXb hYb
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  have hδ2 : δ^2 ≤ δ*τ := by nlinarith
  obtain ⟨hmap,hbound⟩ := hjet G hG s hs hs1 hGb
  have hx (i m) : WeightedEstimates.WeightedBound univ τ m (Cx i m*δ*τ)
      (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) := by
    have hh := hd i m X hX τ (U m*(δ*τ)) hτ hτ1 (mul_nonneg (hU m) (mul_nonneg hδ.le hτ.le)) (hXb m)
    apply hh.mono_const
    dsimp [Cx]
    nlinarith [mul_nonneg hδ.le hτ.le]
  have hy (i m) : WeightedEstimates.WeightedBound univ τ m (Cy i m*δ^2)
      (A.jetChartMap i Y ∘ planeCoordinateIsometry.symm) := by
    have hh := hd i m Y hY τ (V m*δ^2) hτ hτ1 (mul_nonneg (hV m) (sq_nonneg δ)) (hYb m)
    apply hh.mono_const
    dsimp [Cy]
    nlinarith [sq_nonneg δ]
  have hc (i m) : WeightedEstimates.WeightedBound univ τ m (C i m*δ*τ)
      (A.jetChartMap i (X+Y) ∘ planeCoordinateIsometry.symm) := by
    have hh := (hx i m).add uniqueDiffOn_univ hτ.le
      (((A.jetChartMap_smooth i hX).comp planeCoordinateIsometry.symm.contDiff).contDiffOn)
      (((A.jetChartMap_smooth i hY).comp planeCoordinateIsometry.symm.contDiff).contDiffOn) (hy i m)
    have he : A.jetChartMap i (X+Y) ∘ planeCoordinateIsometry.symm =
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm)+(A.jetChartMap i Y ∘ planeCoordinateIsometry.symm) := by
      rw [A.jetChartMap_add]
      rfl
    rw [he]
    apply hh.mono_const
    have hh' := mul_le_mul_of_nonneg_left hδ2 (hCy i m).le
    dsimp only [C]
    nlinarith only [hh']
  have hc' (i m) : WeightedEstimates.WeightedBound (Ω i) τ m (C i m*δ*τ)
      (A.jetChartMap i (X+Y)) := by
    have hh := weightedBound_comp_isometry planeCoordinateIsometry
      ((A.jetChartMap_smooth i (hX.add hY)).comp planeCoordinateIsometry.symm.contDiff) (hc i m)
    have he : (A.jetChartMap i (X+Y) ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry =
        A.jetChartMap i (X+Y) := by
      funext x
      simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    rw [he] at hh
    exact hh.restrict_open (hΩ i)
  have hseg (i t) (ht : t ∈ Icc (0:ℝ) 1) : MapsTo
      (lowJet (fun x => A.jetChartMap i G x+t • A.jetChartMap i (X+Y) x)) (Ω i) (K' i) :=
    lowJet_segment_mem_add_closedBall (hΩ i) (A.jetChartMap_smooth i hG)
      (A.jetChartMap_smooth i (hX.add hY)) (hmap i) hτ hτ1 hδ.le hδτ (hC i 2).le (hc' i 2) ht
  have hsegb (i m t) (ht : t ∈ Icc (0:ℝ) 1) : WeightedEstimates.WeightedBound (Ω i) τ m
      (B i m+C i (m+2))
      (lowJet (fun x => A.jetChartMap i G x+t • A.jetChartMap i (X+Y) x)) := by
    have hh := lowJet_segment_bound (hΩ i) (A.jetChartMap_smooth i hG)
      (A.jetChartMap_smooth i (hX.add hY)) hτ hτ1 (mul_nonneg (mul_nonneg (hC i (m+2)).le hδ.le) hτ.le)
      ((hbound i m).shrink_scale hτ.le hτs) (hc' i (m+2)) ht
    apply hh.mono_const
    apply add_le_add le_rfl
    apply (div_le_iff₀ (sq_pos_of_pos hτ)).2
    nlinarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hδτ hτ.le) (hC i (m+2)).le]
  constructor
  · intro m
    exact he₁ m G X Y hG hX hY τ ε δ hτ hτ1 hε hε1 hδ hδτ hsmall hmap
      (fun i => (hbound i _).shrink_scale hτ.le hτs) (fun i => hx i _) (fun i => hy i _)
  · intro m
    exact he₂ m G (X+Y) hG (hX.add hY) τ ε δ hτ hτ1 hε hε1 hδ hsmall hseg
      (fun i t ht => hsegb i _ t ht) (fun i => hc i _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma jetChartMap_euclidean (i : A.centers) (X : M → RealModes.RVec 4) :
    A.jetChartMap i (spaceCoordinates.symm ∘ X) = A.vectorChartRead i X := by
  funext x
  change spaceCoordinates (localize (i : M) (A.outer i) (spaceCoordinates.symm ∘ X) x) = _
  by_cases hx : x ∈ (chart (i : M)).target
  · simp only [localize,indicator_of_mem hx,Function.comp_apply,map_smul,
      ContinuousLinearEquiv.apply_symm_apply,vectorChartRead]
  · simp only [localize,indicator_of_notMem hx,map_zero,vectorChartRead]
lemma jetChartMap_modes_germ {ι : Type*} [Fintype ι]
    (i : A.centers) (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    {x : Base} (hx : A.chartWeight i x ≠ 0) :
    A.jetChartMap i (spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)) =ᶠ[𝓝 x]
      (QuadraticMean.sumDisplacement τ
        (fun j => coordinatePhase (A.vectorChartRead i (φ j)))
        (fun j => coordinateAmplitude (A.vectorChartRead i (Z j))) ∘ planeCoordinateIsometry) := by
  have hopen := (A.chartWeight_smooth i).continuous.isOpen_support
  rw [A.jetChartMap_euclidean]
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hys : y ∈ (A.chartWeightCompact i : Set Base) := by
    rw [← A.chartWeight_tsupport i]
    exact subset_tsupport (A.chartWeight i) hy
  change localize (i : M) (A.outer i) (∑ j, surfaceMode τ (φ j) (Z j)) y = _
  rw [localize_sum]
  simp only [Function.comp_apply,QuadraticMean.sumDisplacement,
    QuadraticMean.displacement,coordinatePhase,coordinateAmplitude,
    planeCoordinateIsometry.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact A.vectorChartRead_mode_on_support i τ (φ j) (Z j) hys
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.JetPolynomial
lemma MixedExpression.eval_eq_of_eventuallyEq {F G : Fin 4 → Base → Space} {x : Base}
    (h : ∀ i, F i =ᶠ[𝓝 x] G i) (e : MixedExpression) (t : ℝ) :
    e.eval F (x,t) = e.eval G (x,t) := by
  induction e with
  | coeff c =>
    change c (lowJet (F 0) x,t) = c (lowJet (G 0) x,t)
    rw [lowJet_eventuallyEq (h 0)]
  | atom i w a e ih =>
    change jet (F i) w a x * e.eval F (x,t) = jet (G i) w a x * e.eval G (x,t)
    rw [(jet_eventuallyEq (h i) w a).self_of_nhds,ih]
  | add e f ihe ihf =>
    change e.eval F (x,t)+f.eval F (x,t) = e.eval G (x,t)+f.eval G (x,t)
    rw [ihe,ihf]
namespace Perturbation
lemma coordinateQuadraticPolynomial_eq_of_eventuallyEq {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {X Y : RealModes.RField 4} {x : Base}
    (h : X ∘ planeCoordinateIsometry =ᶠ[𝓝 x] Y ∘ planeCoordinateIsometry) (t : ℝ) :
    coordinateQuadraticPolynomial P ε G X t (planeCoordinateIsometry x) =
      coordinateQuadraticPolynomial P ε G Y t (planeCoordinateIsometry x) := by
  have hf : ∀ i : Fin 4, (![G,X ∘ planeCoordinateIsometry,X ∘ planeCoordinateIsometry,0] i) =ᶠ[𝓝 x]
      (![G,Y ∘ planeCoordinateIsometry,Y ∘ planeCoordinateIsometry,0] i) := by
    intro i
    fin_cases i
    · exact Filter.EventuallyEq.rfl
    · exact h
    · exact h
    · exact Filter.EventuallyEq.rfl
  funext k
  simp only [coordinateQuadraticPolynomial,planeCoordinateIsometry.symm_apply_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [MixedExpression.eval_eq_of_eventuallyEq hf ((P k l).variations 1) t]
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem local_mode_polynomial_quadratic {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : A.centers)
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → JetPolynomial.Space)
    (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j))
    {x : Base} (hx : A.chartWeight i x ≠ 0) :
    let φlocal := fun j => A.vectorChartRead i (φ j)
    let Zlocal := fun j => A.vectorChartRead i (Z j)
    coordinateQuadraticPolynomial P ε G
        (A.jetChartMap i (spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)) ∘
          planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
      coordinateQuadraticMean P ε G φlocal Zlocal τ 0 (planeCoordinateIsometry x)+
        ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ
            (RealModes.quadraticPhase (fun j => coordinatePhase (φlocal j)) l)
            (coordinateQuadraticCoefficient P ε G φlocal Zlocal τ 0 l)
            (planeCoordinateIsometry x) := by
  dsimp only
  let V := QuadraticMean.sumDisplacement τ
    (fun j => coordinatePhase (A.vectorChartRead i (φ j)))
    (fun j => coordinateAmplitude (A.vectorChartRead i (Z j)))
  have hg :
      (A.jetChartMap i (spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)) ∘
        planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry =ᶠ[𝓝 x]
          V ∘ planeCoordinateIsometry := by
    have hh := A.jetChartMap_modes_germ i τ φ Z hx
    simpa only [Function.comp_def,planeCoordinateIsometry.symm_apply_apply,V] using hh
  rw [coordinateQuadraticPolynomial_eq_of_eventuallyEq P ε G hg 0]
  exact congrFun (coordinate_quadratic_polynomial_expansion P ε G
    (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j))
    (fun j => A.vectorChartRead_smooth i (hφ j))
    (fun j => A.vectorChartRead_smooth i (hZ j)) τ 0) (planeCoordinateIsometry x)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance modePolynomialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance modePolynomialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance modePolynomialDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance modePolynomialDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance modePolynomialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance modePolynomialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_mode_polynomial_quadratic {n : A.centers → ℕ} {m : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j)) :
    A.atlasPolynomialQuadratic P ε F
        (spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)) =
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        coordinateQuadraticMean (Q i) ε (A.jetChartMap i F)
          (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 x)+
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ
            (RealModes.quadraticPhase (fun j => coordinatePhase (A.vectorChartRead i (φ j))) l)
            (coordinateQuadraticCoefficient (Q i) ε (A.jetChartMap i F)
              (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 l) x) := by
  let W : M → Space := spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)
  have hsum : ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞
      (∑ j, surfaceMode τ (φ j) (Z j)) := by
    convert ContMDiff.sum (t := Finset.univ) (fun j _ => surfaceMode_smooth τ (hφ j) (hZ j)) using 1
    funext p
    simp only [Finset.sum_apply]
  have hW : ContMDiff planeModel spaceModel ∞ W :=
    spaceCoordinates.symm.contDiff.contMDiff.comp hsum
  have hsym : ∀ p v w, A.atlasPolynomialQuadratic P ε F W p v w =
      A.atlasPolynomialQuadratic P ε F W p w v := A.tensorPlaneRestore_symmetric _
  change A.atlasPolynomialQuadratic P ε F W = _
  rw [← A.tensorPlaneRestore_encode (A.atlasPolynomialQuadratic P ε F W) hsym,
    ← A.tensorPlaneRestore_add]
  congr 1
  funext i y
  rw [A.tensorPlaneEncode_weight]
  by_cases hz : A.planeWeight i y = 0
  · simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx : A.chartWeight i (planeCoordinateIsometry.symm y) ≠ 0 := hz
    have hs : planeCoordinateIsometry.symm y ∈ (A.chartWeightCompact i : Set Base) := by
      rw [← A.chartWeight_tsupport i]
      exact subset_tsupport (A.chartWeight i) hx
    have hr := hrep F W hF hW i (planeCoordinateIsometry.symm y) hs ε
    simp only [planeCoordinateIsometry.apply_symm_apply] at hr
    have he := A.local_mode_polynomial_quadratic i (Q i) ε (A.jetChartMap i F)
      τ φ Z hφ hZ hx
    simp only [planeCoordinateIsometry.apply_symm_apply] at he
    change (A.planeWeight i y)^2 • A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F W)
      (planeCoordinateIsometry.symm y) = _
    rw [← hr,he,smul_add]
    rfl
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance combinedModesFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance combinedModesFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance combinedModesDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance combinedModesDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance combinedModesSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance combinedModesSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def globalPolynomialQuadraticMean {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression) (F : M → Space) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ) : ∀ p : M, CovariantTwoTensor p :=
  A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
    combinedQuadraticMean (Q i) ε (A.jetChartMap i F)
      (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 x)
public def globalPolynomialQuadraticTarget {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j))
    (i : A.centers) (l : RealModes.QuadraticLabel ι) :
    SupportedField (F := ComplexTensor) (modeSupport (A.chartWeightCompact i)) where
  toFun := fun x => (A.planeWeight i x)^2 •
    combinedQuadraticCoefficient (Q i) ε (A.jetChartMap i F)
      (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 l x
  contDiff' := by
    apply ((A.planeWeight_smooth i).pow 2).smul
    apply ContDiff.add
    · exact RealModes.quadraticAmplitude_smooth
        (fun j => A.vectorPlaneRead_smooth i (hφ j))
        (fun j => A.vectorPlaneRead_smooth i (hZ j)) τ l
    · apply contDiff_pi.mpr
      intro k
      exact (contDiffOn_univ.mp (quadraticFamilyCoefficient_smooth isOpen_univ (hQ i k)
        (A.jetChartMap_smooth i hF) (fun j => A.vectorChartRead_smooth i (hφ j))
        (fun j => A.vectorChartRead_smooth i (hZ j)) (fun _ _ => mem_univ _) ε τ 0 l)).comp
          planeCoordinateIsometry.symm.contDiff
  zero_on_compl' := by
    intro x hx
    have hw := (A.supportedPlaneWeight i).zero_on_compl hx
    change A.planeWeight i x = 0 at hw
    simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul,Pi.zero_apply]
theorem globalPolynomialQuadraticTarget_expansion {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j)) :
    A.tensorPlaneRestore (fun i x => ∑ l : RealModes.QuadraticLabel ι,
      QuadraticMean.displacement τ (coordinatePhase (A.globalQuadraticPhase φ i l))
        (A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ i l) x) =
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        (RealModes.nonzeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
          (fun j => A.vectorPlaneRead i (Z j)) x +
         ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ
            (RealModes.quadraticPhase (fun j => coordinatePhase (A.vectorChartRead i (φ j))) l)
            (coordinateQuadraticCoefficient (Q i) ε (A.jetChartMap i F)
              (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 l) x)) := by
  congr 1
  funext i x
  rw [RealModes.nonzeroPhaseSum_eq_quadraticFamily,← Finset.sum_add_distrib,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hp : coordinatePhase (A.globalQuadraticPhase φ i l) =
      RealModes.quadraticPhase (fun j => A.vectorPlaneRead i (φ j)) l := by
    funext y
    simp only [coordinatePhase,globalQuadraticPhase,Function.comp_apply,
      planeCoordinateIsometry.apply_symm_apply]
  rw [hp]
  change QuadraticMean.realMode _ ((A.planeWeight i x)^2 • (_ + _)) = _
  rw [realMode_smul]
  change (A.planeWeight i x)^2 • QuadraticMean.displacement τ _
    (combinedQuadraticCoefficient (Q i) ε (A.jetChartMap i F)
      (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 l) x = _
  rw [combinedQuadraticCoefficient,displacement_add]
  rfl
theorem global_modes_full_quadratic {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j)) :
    let W := spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)
    inducedTensor W + A.atlasPolynomialQuadratic P ε F W =
      A.globalPolynomialQuadraticMean Q F ε τ φ Z +
      A.tensorPlaneRestore (fun i x => ∑ l : RealModes.QuadraticLabel ι,
        QuadraticMean.displacement τ (coordinatePhase (A.globalQuadraticPhase φ i l))
          (A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ i l) x) := by
  dsimp only
  rw [A.global_modes_metric τ φ Z hφ hZ,
    A.atlas_mode_polynomial_quadratic P Q hrep F hF ε τ φ Z hφ hZ,
    A.globalPolynomialQuadraticTarget_expansion Q hQ F hF ε τ φ Z hφ hZ]
  have hm : A.globalPolynomialQuadraticMean Q F ε τ φ Z =
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        RealModes.zeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
          (fun j => A.vectorPlaneRead i (Z j)) x) +
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        coordinateQuadraticMean (Q i) ε (A.jetChartMap i F)
          (fun j => A.vectorChartRead i (φ j)) (fun j => A.vectorChartRead i (Z j)) τ 0 x) := by
    rw [← A.tensorPlaneRestore_add]
    unfold globalPolynomialQuadraticMean
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [hm]
  have ha (f g : A.centers → SmallModes.Base → Tensor) :
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • (f i x + g i x)) =
        A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • f i x) +
        A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • g i x) := by
    rw [← A.tensorPlaneRestore_add]
    congr 1
    funext i x
    exact smul_add _ _ _
  rw [ha]
  abel
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Filter Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance quadraticSupportFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance quadraticSupportFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance quadraticSupportDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance quadraticSupportDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance quadraticSupportSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance quadraticSupportSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
lemma second_variation_zero_of_notMem (e : Expression) (G : Base → JetPolynomial.Space)
    {H : Base → JetPolynomial.Space} {p : Base} (hp : p ∉ tsupport H) (t : ℝ) :
    (e.variations 1).eval ![G,H,H,0] (p,t) = 0 := by
  let J : DirectionJets := fun w a p => (jet H w a p : ℂ)
  have hz : quadraticComplex e G J J (p,t) = 0 := by
    apply quadraticComplex_zero_at
    intro w a
    change (jet H w a p : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_jet H w a h))]
    rfl
  have he := quadraticComplex_real_fields e G H H (p,t)
  rw [show quadraticComplex e G (fun w a p => (jet H w a p : ℂ))
    (fun w a p => (jet H w a p : ℂ)) (p,t) = 0 from hz] at he
  exact Complex.ofReal_eq_zero.mp he.symm
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma atlasPolynomialQuadratic_zero_of_notMem {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression) (ε : ℝ)
    (F X : M → Space) {p : M} (hp : p ∉ tsupport X) :
    A.atlasPolynomialQuadratic P ε F X p = 0 := by
  classical
  unfold atlasPolynomialQuadratic tensorPlaneRestore
  apply Finset.sum_eq_zero
  intro i _
  by_cases ho : A.outer i p = 0
  · simp only [bundleRestore,ho,zero_smul]
  · have hps := A.outer_support i (subset_tsupport (A.outer i) ho)
    have hz := A.jetChartMap_eventually_zero i hps (notMem_tsupport_iff_eventuallyEq.mp hp)
    have hn : chart (i : M) p ∉ tsupport (A.jetChartMap i X) :=
      notMem_tsupport_iff_eventuallyEq.mpr hz
    have hcomp : (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘
        planeCoordinateIsometry = A.jetChartMap i X := by
      funext y
      simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    have he : coordinateQuadraticPolynomial (P i) ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0
        (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
      funext k
      simp only [coordinateQuadraticPolynomial,hcomp,
        planeCoordinateIsometry.symm_apply_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [second_variation_zero_of_notMem (P i k l) (A.jetChartMap i F) hn 0,mul_zero,mul_zero]
    simp only [bundleRestore,he,map_zero,smul_zero]
theorem supported_polynomial_quadratic {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (i : A.centers) (Q : Fin 3 → Fin m → Expression)
    (F X : M → Space)
    (hsp : tsupport X ⊆ tsupport (A.weight i)) (ε : ℝ)
    (hread : ∀ x ∈ (A.chartWeightCompact i : Set Base),
      coordinateQuadraticPolynomial Q ε (A.jetChartMap i F)
          (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F X) x) :
    A.atlasPolynomialQuadratic P ε F X = A.bundleRestore A.tensorTriv i
      (fun x => fiberFromThree (coordinateQuadraticPolynomial Q ε (A.jetChartMap i F)
        (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0 (planeCoordinateIsometry x))) := by
  funext p
  by_cases hp : p ∈ tsupport (A.weight i)
  · have he := A.restore_chart_read_on_weight i (A.atlasPolynomialQuadratic P ε F X) hp
      (A.tensorPlaneRestore_symmetric _ p)
    have hr := hread (chart (i : M) p) ⟨p,hp,rfl⟩
    change _ = A.outer i p • (A.tensorTriv i).symmL ℝ p (fiberFromThree _)
    rw [hr]
    exact he.symm
  · have hX : p ∉ tsupport X := fun hx => hp (hsp hx)
    rw [A.atlasPolynomialQuadratic_zero_of_notMem P ε F X hX]
    by_cases ho : A.outer i p = 0
    · simp only [bundleRestore,ho,zero_smul]
    · have hsource := A.outer_support i (subset_tsupport (A.outer i) ho)
      have hn : chart (i : M) p ∉ tsupport (A.jetChartMap i X) :=
        notMem_tsupport_iff_eventuallyEq.mpr
          (A.jetChartMap_eventually_zero i hsource (notMem_tsupport_iff_eventuallyEq.mp hX))
      have hcomp : (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) ∘
          planeCoordinateIsometry = A.jetChartMap i X := by
        funext y
        simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
      have hz : coordinateQuadraticPolynomial Q ε (A.jetChartMap i F)
          (A.jetChartMap i X ∘ planeCoordinateIsometry.symm) 0
          (planeCoordinateIsometry (chart (i : M) p)) = 0 := by
        funext k
        simp only [coordinateQuadraticPolynomial,hcomp,
          planeCoordinateIsometry.symm_apply_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [second_variation_zero_of_notMem (Q k l) (A.jetChartMap i F) hn 0,mul_zero,mul_zero]
      simp only [bundleRestore,hz,map_zero,smul_zero]
theorem restored_polynomial_quadratic {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (i : A.centers) (Q : Fin 3 → Fin m → Expression)
    (F : M → Space) (X : RealModes.RField 4)
    (hsp : tsupport X ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) (ε : ℝ)
    (hread : ∀ x ∈ (A.chartWeightCompact i : Set Base),
      coordinateQuadraticPolynomial Q ε (A.jetChartMap i F) X 0 (planeCoordinateIsometry x) =
        A.tensorChartRead i (A.atlasPolynomialQuadratic P ε F
          (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry))) x) :
    A.atlasPolynomialQuadratic P ε F
      (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun x => fiberFromThree
        (coordinateQuadraticPolynomial Q ε (A.jetChartMap i F) X 0 (planeCoordinateIsometry x))) := by
  have hs := A.restore_plane_tsupport i (spaceCoordinates.symm ∘ X)
    ((tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) X).trans hsp)
  have he : A.jetChartMap i (restore (i : M) (A.outer i)
      ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) ∘ planeCoordinateIsometry.symm = X := by
    rw [A.jetChartMap_restored_direction i X hsp]
    funext y
    simp only [Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
  have hh := A.supported_polynomial_quadratic P i Q F
    (restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)) hs ε
  simpa only [he] using hh (by simpa only [he] using hread)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial
open MixedExpression ModulatedJets
lemma complexJet_const_smul {H : Base → Fin 4 → ℂ}
    (hH : ContDiff ℝ ∞ H) (c : ℂ) :
    complexJet (fun p => c • H p) = c • complexJet H := by
  funext w a p
  exact congrFun (directional_clm (c • ContinuousLinearMap.id ℝ ℂ)
    (contDiff_pi.mp hH a) (w.map coordinateVector)) p
lemma starDirectionJets_const_smul (J : DirectionJets) (c : ℂ) :
    starDirectionJets (c • J) = star c • starDirectionJets J := by
  funext w a p
  simp only [starDirectionJets,Pi.smul_apply,smul_eq_mul,star_mul']
lemma half_second_variation_quadrature (e : Expression) (G : Base → Space)
    {H : Base → Fin 4 → ℂ} (hH : ContDiff ℝ ∞ H) (z : Base × ℝ) :
    (1 / 2 : ℝ) * (e.variations 1).eval ![G,realField H,realField H,0] z +
      (1 / 2 : ℝ) * (e.variations 1).eval
        ![G,realField (fun p => Complex.I • H p),realField (fun p => Complex.I • H p),0] z =
      2 * (quadraticComplex e G (complexJet H)
        (starDirectionJets (complexJet H)) z).re / 4 := by
  have hI : ContDiff ℝ ∞ (fun p => Complex.I • H p) :=
    (contDiff_const (c := Complex.I)).smul hH
  rw [half_second_variation_real e G hH,half_second_variation_real e G hI,
    complexJet_const_smul hH,starDirectionJets_const_smul,
    quadraticComplex_smul_left,quadraticComplex_smul_right,
    quadraticComplex_smul_left,quadraticComplex_smul_right]
  simp only [Complex.star_def,Complex.conj_I]
  simp only [← mul_assoc,Complex.I_mul_I,neg_mul,mul_neg,neg_neg,one_mul,
    Complex.neg_re]
  ring
namespace Perturbation
lemma polynomial_quadrature_sum {n : ℕ} (P : Fin n → Expression) (ε : ℝ)
    (G : Base → Space) {φ : Base → ℝ} {H : Base → Fin 4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hH : ContDiff ℝ ∞ H) (τ t : ℝ) (x : Base) :
    (∑ l, ε^(l.val+1) * ((1/2 : ℝ) * ((P l).variations 1).eval
      ![G,realField (fun p => phase τ φ p • H p),realField (fun p => phase τ φ p • H p),0] (x,t))) +
    (∑ l, ε^(l.val+1) * ((1/2 : ℝ) * ((P l).variations 1).eval
      ![G,realField (fun p => phase τ φ p • (Complex.I • H p)),
        realField (fun p => phase τ φ p • (Complex.I • H p)),0] (x,t))) =
    2 * quadraticMeanCoefficient P ε G φ H τ t x := by
  rw [← quadraticMeanPair_self P ε G hφ hH]
  unfold quadraticMeanPair
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have he : (fun p => phase τ φ p • (Complex.I • H p)) =
      fun p => Complex.I • (phase τ φ p • H p) := by
    funext p
    exact smul_comm _ _ _
  rw [he,← mul_add]
  rw [half_second_variation_quadrature (P l) G
    (H := fun p => phase τ φ p • H p) ((phase_smooth hφ τ).smul hH)]
  ring
lemma real_mode_coordinates (τ : ℝ) (φ : Base → ℝ) (H : Base → Fin 4 → ℂ) :
    realField (fun p => phase τ φ p • H p) =
      QuadraticMean.displacement τ (coordinatePhase φ) (coordinateAmplitude H) ∘
        planeCoordinateIsometry := by
  funext x a
  simp only [realField,QuadraticMean.displacement,QuadraticMean.realMode,
    QuadraticMean.realPart,Function.comp_apply,coordinatePhase,coordinateAmplitude,
    planeCoordinateIsometry.symm_apply_apply,Pi.smul_apply,smul_eq_mul,coordinate_phase_value]
theorem coordinate_polynomial_quadrature {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    {φ : Base → ℝ} {H : Base → Fin 4 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hH : ContDiff ℝ ∞ H) (τ t : ℝ) :
    coordinateQuadraticPolynomial P ε G
        (QuadraticMean.displacement τ (coordinatePhase φ) (coordinateAmplitude H)) t +
      coordinateQuadraticPolynomial P ε G
        (QuadraticMean.displacement τ (coordinatePhase φ)
          (coordinateAmplitude (fun p => Complex.I • H p))) t =
      (2 : ℝ) • (fun y k => quadraticMeanCoefficient (P k) ε G φ H τ t
        (planeCoordinateIsometry.symm y)) := by
  ext y k
  have hh := polynomial_quadrature_sum (P k) ε G hφ hH τ t
    (planeCoordinateIsometry.symm y)
  simp only [real_mode_coordinates,coordinateQuadraticPolynomial,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at hh ⊢
  exact hh
end Perturbation
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance modeMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance modeMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance modeMeanDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance modeMeanDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance modeMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance modeMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def polynomialModeMean {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression) (F : M → Space) (ε τ : ℝ)
    (φ : M → ℝ) (Z : M → Fin 4 → ℂ) : ∀ p : M, CovariantTwoTensor p :=
  A.tensorPlaneRestore (fun i y => (A.planeWeight i y)^2 •
    (fun k => quadraticMeanCoefficient (Q i k) ε (A.jetChartMap i F)
      (A.vectorChartRead i φ) (A.vectorChartRead i Z) τ 0 (planeCoordinateIsometry.symm y)))
lemma local_single_mode_quadratic {m : ℕ} (i : A.centers)
    (Q : Fin 3 → Fin m → Expression) (ε : ℝ) (G : Base → JetPolynomial.Space)
    (τ : ℝ) (φ : M → ℝ) (Z : M → Fin 4 → ℂ)
    {x : Base} (hx : A.chartWeight i x ≠ 0) :
    coordinateQuadraticPolynomial Q ε G
      (A.jetChartMap i (spaceCoordinates.symm ∘ surfaceMode τ φ Z) ∘ planeCoordinateIsometry.symm)
      0 (planeCoordinateIsometry x) =
    coordinateQuadraticPolynomial Q ε G
      (QuadraticMean.displacement τ (A.vectorPlaneRead i φ) (A.vectorPlaneRead i Z))
      0 (planeCoordinateIsometry x) := by
  have hh := A.jetChartMap_modes_germ (ι := Unit) i τ (fun _ => φ) (fun _ => Z) hx
  have he : (A.jetChartMap i (spaceCoordinates.symm ∘ surfaceMode τ φ Z) ∘
      planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry =ᶠ[𝓝 x]
      QuadraticMean.displacement τ (A.vectorPlaneRead i φ) (A.vectorPlaneRead i Z) ∘
        planeCoordinateIsometry := by
    simpa only [Fintype.sum_unique,QuadraticMean.sumDisplacement,vectorPlaneRead,
      Function.comp_def,planeCoordinateIsometry.symm_apply_apply] using hh
  exact coordinateQuadraticPolynomial_eq_of_eventuallyEq Q ε G he 0
theorem polynomial_mode_quadrature {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : M → ℝ) (Z : M → Fin 4 → ℂ)
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ Z) :
    A.atlasPolynomialQuadratic P ε F (spaceCoordinates.symm ∘ surfaceMode τ φ Z)+
      A.atlasPolynomialQuadratic P ε F
        (spaceCoordinates.symm ∘ surfaceMode τ φ (fun p => Complex.I • Z p)) =
      (2 : ℝ) • A.polynomialModeMean Q F ε τ φ Z := by
  let W := spaceCoordinates.symm ∘ surfaceMode τ φ Z
  let WI := spaceCoordinates.symm ∘ surfaceMode τ φ (fun p => Complex.I • Z p)
  have hi : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (fun p => Complex.I • Z p) :=
    ((contDiff_const (c := Complex.I)).smul contDiff_id).contMDiff.comp hZ
  have hW : ContMDiff planeModel spaceModel ∞ W :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (surfaceMode_smooth τ hφ hZ)
  have hWI : ContMDiff planeModel spaceModel ∞ WI :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (surfaceMode_smooth τ hφ hi)
  let R := A.atlasPolynomialQuadratic P ε F W+A.atlasPolynomialQuadratic P ε F WI
  have hs : ∀ p v w, R p v w = R p w v := by
    intro p v w
    exact congrArg₂ (· + ·) (A.tensorPlaneRestore_symmetric _ p v w)
      (A.tensorPlaneRestore_symmetric _ p v w)
  change R = _
  rw [← A.tensorPlaneRestore_encode R hs]
  unfold polynomialModeMean
  rw [← A.tensorPlaneRestore_smul]
  congr 1
  funext i y
  rw [A.tensorPlaneEncode_weight]
  by_cases hz : A.planeWeight i y = 0
  · simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_smul,Pi.smul_apply,smul_zero]
  · have hx : A.chartWeight i (planeCoordinateIsometry.symm y) ≠ 0 := hz
    have hc : planeCoordinateIsometry.symm y ∈ (A.chartWeightCompact i : Set Base) := by
      rw [← A.chartWeight_tsupport i]
      exact subset_tsupport _ hx
    have hr := hrep F W hF hW i _ hc ε
    have hri := hrep F WI hF hWI i _ hc ε
    have he := A.local_single_mode_quadratic i (Q i) ε (A.jetChartMap i F) τ φ Z hx
    have hei := A.local_single_mode_quadratic i (Q i) ε (A.jetChartMap i F) τ φ
      (fun p => Complex.I • Z p) hx
    simp only [planeCoordinateIsometry.apply_symm_apply] at hr hri he hei
    change (A.planeWeight i y)^2 • A.tensorChartRead i R (planeCoordinateIsometry.symm y) = _
    dsimp only [R]
    rw [A.tensorChartRead_add]
    simp only [Pi.add_apply]
    rw [← hr,← hri,he,hei]
    have hreadI : A.vectorPlaneRead i (fun p => Complex.I • Z p) =
        coordinateAmplitude (fun x => Complex.I • A.vectorChartRead i Z x) := by
      rw [A.vectorPlaneRead_const_smul]
      rfl
    rw [hreadI]
    have hq := congrFun (coordinate_polynomial_quadrature (Q i) ε (A.jetChartMap i F)
      (A.vectorChartRead_smooth i hφ) (A.vectorChartRead_smooth i hZ) τ 0) y
    simp only [Pi.add_apply,Pi.smul_apply] at hq ⊢
    rw [show A.vectorPlaneRead i φ = coordinatePhase (A.vectorChartRead i φ) from rfl,
      show A.vectorPlaneRead i Z = coordinateAmplitude (A.vectorChartRead i Z) from rfl,hq]
    exact smul_comm _ _ _
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance restoredPolynomialMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredPolynomialMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredPolynomialMeanDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredPolynomialMeanDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredPolynomialMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredPolynomialMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma real_restored_polynomial_quadratic {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε : ℝ)
    (i : A.centers) (X : RealModes.RField 4) (hX : ContDiff ℝ ∞ X)
    (hsp : tsupport X ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.atlasPolynomialQuadratic P ε F
      (spaceCoordinates.symm ∘ restore (i : M) (A.outer i) (X ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun x => fiberFromThree
        (coordinateQuadraticPolynomial (Q i) ε (A.jetChartMap i F) X 0
          (planeCoordinateIsometry x))) := by
  let W := restore (i : M) (A.outer i)
    ((spaceCoordinates.symm ∘ X) ∘ planeCoordinateIsometry)
  have hW : ContMDiff planeModel spaceModel ∞ W := restore_smooth (i : M)
    (A.outer_smooth i) (A.outer_support i)
    ((spaceCoordinates.symm.contDiff.comp hX).comp planeCoordinateIsometry.contDiff)
  have he : W = spaceCoordinates.symm ∘
      restore (i : M) (A.outer i) (X ∘ planeCoordinateIsometry) := by
    funext p
    by_cases hp : p ∈ (chart (i : M)).source <;>
      simp [W,restore,hp,Function.comp_apply,map_smul]
  have hj : A.jetChartMap i W ∘ planeCoordinateIsometry.symm = X := by
    rw [A.jetChartMap_restored_direction i X hsp]
    funext x
    simp only [Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
  rw [← he]
  apply A.restored_polynomial_quadratic P i (Q i) F X hsp ε
  intro x hx
  have hr := hrep F W hF hW i x hx ε
  simpa only [hj] using hr
theorem restored_polynomial_mode_mean {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (i : A.centers) (φ : SmallModes.Base → ℝ) (Z : SmallModes.Base → Fin 4 → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z)
    (hs : tsupport Z ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    let Φ := restore (i : M) (A.outer i) (φ ∘ planeCoordinateIsometry)
    let W := restore (i : M) (A.outer i) (Z ∘ planeCoordinateIsometry)
    A.polynomialModeMean Q F ε τ Φ W =
      A.bundleRestore A.tensorTriv i (fun y => fiberFromThree
        (fun k => quadraticMeanCoefficient (Q i k) ε (A.jetChartMap i F)
          (φ ∘ planeCoordinateIsometry) (Z ∘ planeCoordinateIsometry) τ 0 y)) := by
  dsimp only
  let Φ := restore (i : M) (A.outer i) (φ ∘ planeCoordinateIsometry)
  let W := restore (i : M) (A.outer i) (Z ∘ planeCoordinateIsometry)
  let ZI := fun x => Complex.I • Z x
  have hΦ : ContMDiff planeModel 𝓘(ℝ) ∞ Φ := restore_smooth (i : M)
    (A.outer_smooth i) (A.outer_support i) (hφ.comp planeCoordinateIsometry.contDiff)
  have hW : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ W := restore_smooth (i : M)
    (A.outer_smooth i) (A.outer_support i) (hZ.comp planeCoordinateIsometry.contDiff)
  have hZI : ContDiff ℝ ∞ ZI := (contDiff_const (c := Complex.I)).smul hZ
  have hsI : tsupport ZI ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    (tsupport_smul_subset_right (fun _ => Complex.I) Z).trans hs
  have hWI : (fun p => Complex.I • W p) =
      restore (i : M) (A.outer i) (ZI ∘ planeCoordinateIsometry) := by
    funext p
    by_cases hp : p ∈ (chart (i : M)).source
    · simp only [W,ZI,restore,indicator_of_mem hp,Function.comp_apply]
      exact smul_comm _ _ _
    · simp only [W,restore,indicator_of_notMem hp,smul_zero]
  have hdisp := contDiffOn_univ.mp (RealModes.contDiffOn_displacement hφ.contDiffOn hZ.contDiffOn τ)
  have hdispI := contDiffOn_univ.mp (RealModes.contDiffOn_displacement hφ.contDiffOn hZI.contDiffOn τ)
  have hsdisp := (surfaceMode_tsupport τ φ Z).trans hs
  have hsdispI := (surfaceMode_tsupport τ φ ZI).trans hsI
  have he := A.polynomial_mode_quadrature P Q hrep F hF ε τ Φ W hΦ hW
  rw [hWI,← A.restore_displacement i τ φ Z hs,← A.restore_displacement i τ φ ZI hsI,
    A.real_restored_polynomial_quadratic P Q hrep F hF ε i _ hdisp hsdisp,
    A.real_restored_polynomial_quadratic P Q hrep F hF ε i _ hdispI hsdispI] at he
  have hc :
      (fun y => fiberFromThree (coordinateQuadraticPolynomial (Q i) ε (A.jetChartMap i F)
        (QuadraticMean.displacement τ φ Z) 0 (planeCoordinateIsometry y)))+
      (fun y => fiberFromThree (coordinateQuadraticPolynomial (Q i) ε (A.jetChartMap i F)
        (QuadraticMean.displacement τ φ ZI) 0 (planeCoordinateIsometry y))) =
      (2 : ℝ) • (fun y => fiberFromThree (fun k =>
        quadraticMeanCoefficient (Q i k) ε (A.jetChartMap i F)
          (φ ∘ planeCoordinateIsometry) (Z ∘ planeCoordinateIsometry) τ 0 y)) := by
    have hq := coordinate_polynomial_quadrature (Q i) ε (A.jetChartMap i F)
      (hφ.comp planeCoordinateIsometry.contDiff) (hZ.comp planeCoordinateIsometry.contDiff) τ 0
    have hφback : coordinatePhase (φ ∘ planeCoordinateIsometry) = φ := by
      funext x
      simp only [coordinatePhase,Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
    have hZback : coordinateAmplitude (Z ∘ planeCoordinateIsometry) = Z := by
      funext x
      simp only [coordinateAmplitude,Function.comp_apply,planeCoordinateIsometry.apply_symm_apply]
    have hZIback : coordinateAmplitude (fun p => Complex.I • (Z ∘ planeCoordinateIsometry) p) = ZI := by
      funext x
      simp only [coordinateAmplitude,Function.comp_apply,planeCoordinateIsometry.apply_symm_apply,ZI]
    rw [hφback,hZback,hZIback] at hq
    funext y
    change fiberFromThree _ + fiberFromThree _ = (2 : ℝ) • fiberFromThree _
    rw [← map_add]
    have hh := congrFun hq (planeCoordinateIsometry y)
    simp only [Pi.add_apply,Pi.smul_apply,planeCoordinateIsometry.symm_apply_apply] at hh
    rw [hh,map_smul]
  rw [← A.bundleRestore_add,hc,A.bundleRestore_smul] at he
  have hh := congrArg (fun X => (1/2 : ℝ) • X) he
  simpa only [smul_smul,show (1/2 : ℝ)*2 = 1 by norm_num,one_smul] using hh.symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance globalPolynomialMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance globalPolynomialMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance globalPolynomialMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance globalPolynomialMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance globalPolynomialMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance globalPolynomialMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_global_polynomial_mean {n : A.centers → ℕ} {m : ℕ}
    (P : ∀ j : A.centers, Fin 3 → Fin (n j) → Expression)
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hrep : A.PolynomialQuadraticRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (Q i) ε τ s (r i) ρ R (reference i))
    (hmap : ∀ i, (d i).G = A.jetChartMap i F)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.globalPolynomialQuadraticMean Q F ε τ
      (fun a : A.centers × Fin 3 => A.freeGlobalPhase d a.1 a.2)
      (fun a : A.centers × Fin 3 => A.freeGlobalAmplitude d hρ δ q u a.1 a.2) =
      A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) := by
  classical
  let Z₀ := fun (a : A.centers × Fin 3) (x : SmallModes.Base) =>
    RealModes.phaseZeroTensor τ (coordinatePhase ((d a.1).phase a.2))
      (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u))) x +
    (fun k => quadraticMeanCoefficient (Q a.1 k) ε (A.jetChartMap a.1 F)
      ((d a.1).phase a.2)
      ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)) τ 0
      (planeCoordinateIsometry.symm x))
  let T := fun (a : A.centers × Fin 3) (k : A.centers) (x : SmallModes.Base) =>
    (A.planeWeight k x)^2 •
      (RealModes.phaseZeroTensor τ
        (A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
        (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x +
      (fun j => quadraticMeanCoefficient (Q k j) ε (A.jetChartMap k F)
        (A.vectorChartRead k (A.freeGlobalPhase d a.1 a.2))
        (A.vectorChartRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) τ 0
        (planeCoordinateIsometry.symm x)))
  have ht (a : A.centers × Fin 3) : A.tensorPlaneRestore (T a) =
      A.bundleRestore A.tensorTriv a.1 (fun y => fiberFromThree (Z₀ a (planeCoordinateIsometry y))) := by
    have hs := (coordinateAmplitude_support
      ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u))).trans (hK a.1 a.2)
    have hp := A.restored_zeroPhase a.1 τ (coordinatePhase ((d a.1).phase a.2))
      (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp planeCoordinateIsometry.symm.contDiff)
      ((((d a.1).data a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff.comp
        planeCoordinateIsometry.symm.contDiff) hs
    have hpoly := A.restored_polynomial_mode_mean P Q hrep F hF ε τ a.1
      (coordinatePhase ((d a.1).phase a.2))
      (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp planeCoordinateIsometry.symm.contDiff)
      ((((d a.1).data a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff.comp
        planeCoordinateIsometry.symm.contDiff) hs
    have hT : T a =
        (fun k x => (A.planeWeight k x)^2 • RealModes.phaseZeroTensor τ
          (A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
          (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x) +
        (fun k x => (A.planeWeight k x)^2 • (fun j =>
          quadraticMeanCoefficient (Q k j) ε (A.jetChartMap k F)
            (A.vectorChartRead k (A.freeGlobalPhase d a.1 a.2))
            (A.vectorChartRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) τ 0
            (planeCoordinateIsometry.symm x))) := by
      funext k x
      exact smul_add _ _ _
    rw [hT,A.tensorPlaneRestore_add]
    have hp' : A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
        RealModes.phaseZeroTensor τ (A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
          (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x) =
        A.bundleRestore A.tensorTriv a.1 (fun y => fiberFromThree
          (RealModes.phaseZeroTensor τ (coordinatePhase ((d a.1).phase a.2))
            (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
            (planeCoordinateIsometry y))) := by
      simpa only [freeGlobalPhase,freeGlobalAmplitude,coordinatePhase,coordinateAmplitude,
        Function.comp_def,planeCoordinateIsometry.symm_apply_apply] using hp
    rw [hp']
    have hpoly' : A.polynomialModeMean Q F ε τ (A.freeGlobalPhase d a.1 a.2)
        (A.freeGlobalAmplitude d hρ δ q u a.1 a.2) =
        A.bundleRestore A.tensorTriv a.1 (fun y => fiberFromThree
          (fun k => quadraticMeanCoefficient (Q a.1 k) ε (A.jetChartMap a.1 F)
            ((d a.1).phase a.2)
            ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)) τ 0 y)) := by
      simpa only [freeGlobalPhase,freeGlobalAmplitude,coordinatePhase,coordinateAmplitude,
        Function.comp_def,planeCoordinateIsometry.symm_apply_apply] using hpoly
    change _ + A.polynomialModeMean Q F ε τ _ _ = _
    rw [hpoly',← A.bundleRestore_add]
    congr 1
    funext y
    simp only [Pi.add_apply,Z₀,planeCoordinateIsometry.symm_apply_apply,map_add]
  have he : (fun k x => (A.planeWeight k x)^2 •
      combinedQuadraticMean (Q k) ε (A.jetChartMap k F)
        (fun a : A.centers × Fin 3 => A.vectorChartRead k (A.freeGlobalPhase d a.1 a.2))
        (fun a : A.centers × Fin 3 => A.vectorChartRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) τ 0 x) =
        ∑ a : A.centers × Fin 3, T a := by
    funext k x j
    simp only [T,combinedQuadraticMean,RealModes.zeroPhaseSum,coordinateQuadraticMean,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum,
      Finset.sum_add_distrib,mul_add]
    rfl
  have hz (i : A.centers) : (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u) =
      ∑ j : Fin 3, Z₀ (i,j) := by
    ext x k
    simp only [ChartedMeanFamilyData.quadraticMean,combinedQuadraticMean,
      coordinateQuadraticMean,RealModes.zeroPhaseSum,Z₀,hmap,Pi.add_apply,
      Finset.sum_apply,Finset.sum_add_distrib]
  unfold globalPolynomialQuadraticMean
  rw [he,A.tensorPlaneRestore_sum]
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  funext p
  simp only [tensorPlaneRestore,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hz i]
  simp only [bundleRestore,Finset.sum_apply,map_sum,Finset.smul_sum]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance ampReadPolynomialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance ampReadPolynomialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance ampReadPolynomialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance ampReadPolynomialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance ampReadPolynomialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance ampReadPolynomialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_polynomial_atlas_amplitude_reads
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (q m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ε τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → (∀ i, τ/s+ε/τ^tensorLoss (P i) ≤ 1) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      A.TensorWeightedBound s N C u →
      ∀ k i j, WeightedEstimates.WeightedBound univ s m (B*(δ*τ))
        (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u i j)) := by
  classical
  dsimp only
  let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
  choose D hD hread using fun i : A.centers => A.tensorPlaneRead_bound i
    (PolynomialSolveData.inputOrder (P := P i) q m)
  let C' := fun i => max 1 (D i*C)
  choose B hB hb using fun (i : A.centers) (j : Fin 3) =>
    uniform_charted_seed_bound (R := R) (p i j) hρ q m (C' i)
  choose E hE he using fun k i : A.centers =>
    A.localize_outer_restore_bound (V := Fin 4 → ℂ) k i m
  let Q := fun a : A.centers × A.centers × Fin 3 => E a.1 a.2.1 * B a.2.1 a.2.2
  have hQ (a) : 0 ≤ Q a := mul_nonneg (hE a.1 a.2.1) (zero_le_one.trans (hB a.2.1 a.2.2))
  have htotal : 0 ≤ ∑ a, Q a := Finset.sum_nonneg (fun a _ => hQ a)
  refine ⟨1+∑ a, Q a,by linarith,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu k i j
  have horder : PolynomialSolveData.inputOrder (P := P i) q m ≤ N := Finset.le_sup
    (f := fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m) (Finset.mem_univ i)
  have hlocal := (hread i u s C hs hs1 hC hu (fun k => (hbu k).mono_order horder)).mono_const
    (le_max_right 1 (D i*C))
  have hseed := hb i j ((d i).data j) (hd i j) hτ hs hτs hs1 hε (hsmall i) δ hδ
    (A.tensorPlaneRead i u) (zero_le_one.trans (le_max_left _ _))
    (A.tensorPlaneRead_smooth i hu) (hball i) hlocal
  have hout := he k i ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u)) s
    (B i j*(δ*τ)) hs hs1 (mul_nonneg (zero_le_one.trans (hB i j)) (mul_nonneg hδ hτ.le))
    (((d i).data j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)).contDiff hseed
  have hplane := weightedBound_comp_isometry planeCoordinateIsometry.symm
    (A.vectorChartRead_smooth k (A.freeGlobalAmplitude_smooth d hρ δ q u i j)) hout
  change WeightedEstimates.WeightedBound univ s m (E k i*(B i j*(δ*τ)))
    (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have ht : E k i*B i j ≤ ∑ a, Q a :=
    Finset.single_le_sum (fun a _ => hQ a) (Finset.mem_univ (k,i,j))
  calc
    E k i*(B i j*(δ*τ)) = (E k i*B i j)*(δ*τ) := by ring
    _ ≤ (1+∑ a, Q a)*(δ*τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance polyCancellationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polyCancellationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polyCancellationDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polyCancellationDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polyCancellationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polyCancellationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_finite_cancellation
    {n : A.centers → ℕ} {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ) :
    ∃ (Q : A.centers → Fin 3 → Fin (polynomialFamilyDegree n) → Expression)
      (Dv Dt : ℕ → ℝ),
      (∀ i k l, (Q i k l).SmoothCoeffs univ) ∧
      A.PolynomialQuadraticRepresentation P Q ∧
      A.PolynomialLinearRepresentation P Q ∧
      (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : ∀ i : A.centers, ι i → Base → ℝ)
        (K : ∀ i : A.centers, ι i → TopologicalSpace.Compacts Base)
        (ε τ : ℝ) (s : ℝ≥0)
        (c : ∀ i j, PolynomialSolveData (Q i) ε (A.jetChartMap i F)
          (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε →
      (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ 1) →
      (∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)), ∀ q : ℕ,
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (Dv m * ∑ i : A.centers, ∑ j, (c i j).size (target i j) q m) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (Dt m * ∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W)+
            A.atlasPolynomialVariation P ε F (spaceCoordinates.symm ∘ W)+
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  obtain ⟨Q,hQ,hquad,hrepr⟩ := A.full_linearized_representatives P hP
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.tensorPlaneRestore_bound m
  refine ⟨Q,Dv,Dt,hQ,hquad,hrepr,hDv,hDt,?_⟩
  intro F hF φ K ε τ s c hτ hs hτs hs1 hε hsmall hK target q
  choose X hX hsupport hsize hres using fun i : A.centers =>
    finite_polynomial_cancellation (Q i) ε (A.jetChartMap_smooth i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 hε (hsmall i) (target i) q
  have hsp (i : A.centers) : tsupport (X i) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hsupport i hx)
    exact hK i j hj
  let T : A.centers → SmallModes.Base → Tensor := fun i x => ∑ j,
    QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x
  have hT (i : A.centers) : ContDiff ℝ ∞ (T i) := by
    apply ContDiff.sum
    intro j _
    exact contDiffOn_univ.mp (RealModes.contDiffOn_displacement
      ((c i j).smoothPhase.comp planeCoordinateIsometry.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hsz (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, (c i j).size (target i j) q m :=
    Finset.sum_nonneg (fun j _ => (c i j).size_nonneg (target i j) q m)
  have hrr (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, (c i j).residual (target i j) q m :=
    Finset.sum_nonneg (fun j _ => (c i j).residual_nonneg
      (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
      (target i j) q m)
  refine ⟨A.vectorPlaneRestore X,A.vectorPlaneRestore_smooth X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i : A.centers, ∑ j, (c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _ => hsz k m) (Finset.mem_univ i))
  · intro m
    rw [hrepr F hF X hX hsp ε,← A.tensorPlaneRestore_add]
    apply ht m _ τ (∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hrr i m))
    · intro i
      apply ContDiff.add _ (hT i)
      exact coordinateFullLinearized_smooth isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.jetChartMap_smooth i hF) (fun _ _ => mem_univ _)
        (A.chartWeightCompact i) (subset_univ _) (hX i) (hsp i) ε
    · intro i
      exact (hres i m).mono_const (Finset.single_le_sum (fun k _ => hrr k m) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem polynomial_profiled_split_cancellation {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression) (K : Compacts SmallModes.Base)
    (L : ι → Compacts JetPolynomial.Base)
    (T : (i : ι) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (modeSupport (L i)))
    (hLK : ∀ i, (modeSupport (L i) : Set SmallModes.Base) ⊆ K)
    (C D J I : ι → ℕ → ℝ) (hC : ∀ i m, 0 ≤ C i m)
    (hJ : ∀ i m, 1 ≤ J i m) (hI : ∀ i m, 1 ≤ I i m)
    (S : ℕ → ℝ) (hS : ∀ m, 1 ≤ S m)
    (hT : ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 → ∀ m i A,
      supportedWeightedSeminorm (modeSupport (L i)) s m (T i A) ≤
        S m * supportedWeightedSeminorm K s m A)
    (hsum : ∀ A x, ∑ i, T i A x = A x) (q : ℕ) :
    ∃ Cv Ct : ℕ → ℝ, (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (φ : JetPolynomial.Base → ℝ) (τ ε : ℝ) (s : ℝ≥0),
        0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → τ/s+ε/τ^tensorLoss P ≤ 1 →
      ∀ (c : (i : ι) → PolynomialSolveData P ε G hG φ (L i) τ s),
        (∀ i, (c i).C = C i) → (∀ i, (c i).D = D i) → (∀ i, (c i).J = J i) →
        (∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m) →
      ∀ A : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (Cv m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ / s + ε/τ^tensorLoss P) ^ (q + 1) * Ct m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A)
          (coordinateFullLinearized P ε G X +
            QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  let b : ι → ℕ → ℝ := fun i m =>
    tensorChartBudget m (I i m) (I i (m + 1)) * S m
  have hbn (i : ι) (m : ℕ) : 0 ≤ b i m :=
    mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let V : ι → ℕ → ℝ := fun i m =>
    PolynomialSolveData.sizeProfile P (C i) (D i) (J i) q m
  let R : ι → ℕ → ℝ := fun i m =>
    PolynomialSolveData.residualProfile P (C i) (D i) (J i) q m
  have hV (i : ι) (m : ℕ) : 0 ≤ V i m :=
    PolynomialSolveData.sizeProfile_nonneg P (C i) (D i) (J i) (hC i)
      (fun m => zero_le_one.trans (hJ i m)) q m
  have hR (i : ι) (m : ℕ) : 0 ≤ R i m :=
    PolynomialSolveData.residualProfile_nonneg P (C i) (D i) (J i) (hC i)
      (fun m => zero_le_one.trans (hJ i m)) q m
  let Cv := fun m => ∑ i, V i m * b i (PolynomialSolveData.inputOrder (P := P) q m)
  let Ct := fun m => ∑ i, R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)
  refine ⟨Cv, Ct, ?_, ?_, ?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hV i m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hR i m) (hbn i _))
  · intro G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
    obtain ⟨X, hX, hsp, hb, hr⟩ := finite_polynomial_cancellation P ε hG
      (fun _ : ι => φ) L c hτ hs hτs hs1 hε hsmall (fun i => T i A) q
    have hn (i : ι) (m : ℕ) : (c i).norm (T i A) m ≤
        b i m * supportedWeightedSeminorm K s m A := by
      have hbound := (c i).norm_le_of_weightedBound hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((weightedBound_of_supportedSeminorm s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b, mul_assoc] using hbound
    have hsz (i : ι) (m : ℕ) : (c i).size (T i A) q m ≤
        (V i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
      rw [(c i).size_eq_factor, (c i).sizeFactor_eq_sizeProfile (hc i) (hd i) (hj i)]
      exact (mul_le_mul_of_nonneg_left (hn i _) (hV i m)).trans_eq (mul_assoc _ _ _).symm
    have hres (i : ι) (m : ℕ) : (c i).residual (T i A) q m ≤
        (τ / s + ε/τ^tensorLoss P) ^ (q + 1) * (R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
      rw [(c i).residual_eq_factor, (c i).residualFactor_eq_residualProfile (hc i) (hd i) (hj i)]
      calc
        _ ≤ ((τ / s + ε/τ^tensorLoss P) ^ (q + 1) * R i m) *
            (b i (PolynomialSolveData.inputOrder (P := P) q m) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A) :=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _) (hR i m))
        _ = _ := by ring
    have hdisp (x : SmallModes.Base) :
        ∑ i, QuadraticMean.displacement τ (coordinatePhase φ) (T i A) x =
          QuadraticMean.displacement τ (coordinatePhase φ) A x := by
      simp only [QuadraticMean.displacement]
      rw [← QuadraticMean.realMode_sum, hsum A x]
    refine ⟨X, hX, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsp hx)
      exact hLK i hi
    · intro m
      apply (hb m).mono_const
      calc
        _ ≤ ∑ i, (V i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A :=
          Finset.sum_le_sum (fun i _ => hsz i m)
        _ = _ := (Finset.sum_mul _ _ _).symm
    · intro m
      have hbound : (∑ i, (c i).residual (T i A) q m) ≤
          (τ / s + ε/τ^tensorLoss P) ^ (q + 1) * Ct m *
            supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
        calc
          _ ≤ ∑ i, (τ / s + ε/τ^tensorLoss P) ^ (q + 1) *
              (R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A :=
            Finset.sum_le_sum (fun i _ => hres i m)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      simpa only [hdisp, Pi.add_def] using
        (hr m).mono_const hbound
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates RealModes PhaseGeometry
theorem GoodPhaseChart.uniform_polynomial_solvers_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (g : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (S : Compacts JetPolynomial.Base) (hS : (modeSupport S : Set SmallModes.Base) ⊆ g.chart.source)
    {U₀ : Set JetPolynomial.Base} (hU₀ : IsOpen U₀) (K₀ : Compacts JetPolynomial.Base)
    (hU₀K : U₀ ⊆ K₀) (hSU₀ : (S : Set JetPolynomial.Base) ⊆ U₀)
    :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (H Pjet : ℕ → ℝ),
      (∀ m, 1 ≤ H m) → (∀ m, 0 ≤ Pjet m) →
      ∃ (Qjet : Set LowJet) (C D J I : ℕ → ℝ), IsCompact Qjet ∧
      (∀ m, 0 ≤ C m) ∧ (∀ m, 0 ≤ D m) ∧
      (∀ m, 1 ≤ J m) ∧ (∀ m, 1 ≤ I m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
      0 ≤ C₀ → C₀ < ρ₀ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
      (∀ m, WeightedBound g.chart.target s (m + 1) (H (m + 1))
        (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
          g.chart.symm))) →
      (∀ m j, j ≤ m + 2 → WeightedBound U₀ 1 j
        (Pjet m / (s : ℝ) ^ (j - 2)) G) →
      ∀ τ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
      MapsTo (lowJet G) U₀ Qjet ∧
      ∃ c : PolynomialSolveData P ε G hG φ S τ s,
        c.U = U₀ ∧ c.O = univ ∧ c.e = g.chart ∧
        c.C = C ∧ c.D = D ∧ c.J = J ∧
        ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m := by
  classical
  let e := g.chart
  have hsm := And.intro g.smooth g.smoothInverse
  obtain ⟨ρ₀,R,N,hρ₀,hR,_hN,hnear⟩ :=
    g.uniform_mode_bounds (hF.comp planeCoordinateIsometry.symm.contDiff)
  choose J hJ hj using fun m => compact_local_weighted_bound e.open_source isOpen_univ
    g.sourceCompact.isCompact g.sourceBound (subset_univ _) hsm.1.contDiffOn m
  choose I hI hi using fun m => compact_local_weighted_bound e.open_target isOpen_univ
    g.targetCompact.isCompact g.targetBound (subset_univ _) hsm.2.contDiffOn (m + 1)
  have hJb (m j : ℕ) (_ : 1 ≤ j) (hjm : j ≤ m)
      (x : SmallModes.Base) (hx : x ∈ e.source) :
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m := by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j : ℕ) (_ : 1 ≤ j) (hjm : j ≤ m + 1)
      (x : SmallModes.Base) (hx : x ∈ e.target) :
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m := by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  have hφd (v : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (coordinateVector v)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose Fp hFp hf using fun m v => compact_local_weighted_bound hU₀ isOpen_univ
    K₀.isCompact hU₀K (subset_univ _) (hφd v).contDiffOn (m + tensorOrder P)
  let Ph : ℕ → ℝ := fun m => ∑ v : Fin 2, Fp m v
  have hPh (m : ℕ) : 0 ≤ Ph m :=
    Finset.sum_nonneg (fun v _ => zero_le_one.trans (hFp m v))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose B₀ hB₀ hb using fun m => bounded_lowJet_prefix hU₀ K₀ hU₀K (m + tensorOrder P)
  let B : ℕ → ℝ := fun m => B₀ m + Pjet (m + tensorOrder P)
  have hB (m : ℕ) : 1 ≤ B m :=
    (hB₀ m).trans (le_add_of_nonneg_right (hPjet _))
  obtain ⟨Qjet,hQjet,hQrange⟩ := bounded_lowJet_range hU₀ K₀ hU₀K (hPjet 0)
  obtain ⟨D,hD,hd⟩ := phaseChartPolynomialOperator_bounds hU₀ isOpen_univ hQjet
    (subset_univ _) P hP S hSU₀ e hsm.1.contDiffOn hsm.2.contDiffOn hS
    B Ph J I hB hPh hJ hI hJb hIb
  let C : ℕ → ℝ := fun m => ((m + 1).factorial : ℝ) * R (m + 1) * H (m + 1) ^ (m + 1)
  have hC (m : ℕ) : 0 ≤ C m := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hR _)))
    (pow_nonneg (zero_le_one.trans (hH _)) _)
  refine ⟨Qjet,C,D,J,I,hQjet,hC,hD,hJ,hI,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  have hGQ : MapsTo (lowJet G) U₀ Qjet := by
    apply hQrange G hG
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref 0 2 (by omega)
  have hGb (m : ℕ) : WeightedBound U₀ s (m + tensorOrder P) (B m) (lowJet G) :=
    hb m G hG s (Pjet (m + tensorOrder P)) hs hs1 (hPjet _) (hpref _)
  have hφb (m : ℕ) (v : Fin 2) : WeightedBound U₀ s (m + tensorOrder P) (Ph m)
      (fun x => fderiv ℝ φ x (coordinateVector v)) :=
    (hf m v s s.coe_nonneg hs1).mono_const (Finset.single_le_sum
      (fun w _ => zero_le_one.trans (hFp m w)) (Finset.mem_univ v))
  obtain ⟨hdom,hbounds⟩ := hnear (G ∘ planeCoordinateIsometry.symm)
    (hG.comp planeCoordinateIsometry.symm.contDiff) C₀ hC₀ hCρ hclose
  have hmap : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) :=
    (hG.comp planeCoordinateIsometry.symm.contDiff).comp hsm.2
  let c : PolynomialSolveData P ε G hG φ S τ s := {
    U := U₀
    O := univ
    openU := hU₀
    openO := isOpen_univ
    smoothP := hP
    mapsG := mapsTo_univ _ _
    supportU := hSU₀
    smoothPhase := hφ
    e := e
    smoothForward := hsm.1.contDiffOn
    smoothInverse := hsm.2.contDiffOn
    supportChart := hS
    phase := fun x _ => g.phase x
    smoothMap := hmap
    domain := by simpa only [Function.comp_def] using hdom.complexDomain hmap
    C := C
    D := D
    J := J
    nonnegC := hC
    nonnegD := hD
    oneLEJ := hJ
    coordinates := hJb
    coefficients := by
      intro m
      simpa only [C,Function.comp_def] using
        (hbounds (m + 1) s (H (m + 1)) hs (hH _) (hjet m)).1
    polynomial := hd G φ hG hφ hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  }
  refine ⟨hGQ,c,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro m j hj hjm x hx
  exact hIb m j hj (hjm.trans (Nat.le_succ m)) x hx
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation WeightedEstimates PhaseMean RealModes PhaseGeometry
theorem GoodPhaseChart.uniform_polynomial_solvers_of_prefix_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (K : Compacts JetPolynomial.Base) (hK : (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source)
    {U : Set JetPolynomial.Base} (hU : IsOpen U) (KU : Compacts JetPolynomial.Base)
    (hUK : U ⊆ KU) (hKU : (K : Set JetPolynomial.Base) ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℕ → ℝ, (∀ m, 0 ≤ R m) →
    ∃ C D J I : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ (∀ m, 0 ≤ D m) ∧
      (∀ m, 1 ≤ J m) ∧ (∀ m, 1 ≤ I m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G) (B : ℝ),
      0 ≤ B → B < ρ → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm)-(F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ ε : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : PolynomialSolveData P ε G hG φ K τ s,
        c.e = e.chart ∧ c.C = C ∧ c.D = D ∧ c.J = J ∧
        ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m := by
  obtain ⟨ρ,hρ,hall⟩ := e.uniform_polynomial_solvers_all_profiles P hP hF hφ K hK hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose E hE he using fun m => compact_realTwoJet_comp_prefix_bound e.smoothInverse
    e.targetCompact e.chart.open_target e.targetBound m
  let H := fun m => 1+E m*R m
  have hH (m) : 1 ≤ H m := le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans (hE m)) (hR m))
  obtain ⟨Q,C,D,J,I,_,hC,hD,hJ,hI,hsolve⟩ := hall H R hH hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  have hjet (m) : WeightedBound e.chart.target s (m+1) (H (m+1))
      (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘ e.chart.symm)) := by
    apply (he (m+1) (G ∘ planeCoordinateIsometry.symm)
      (hG.comp planeCoordinateIsometry.symm.contDiff) s (R (m+1)) hs hs1 (hR _) (hp _)).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hpref (m j) (hj : j ≤ m+2) : WeightedBound U 1 j (R m/(s:ℝ)^(j-2)) G := by
    have hh := weightedBound_comp_isometry planeCoordinateIsometry
      (hG.comp planeCoordinateIsometry.symm.contDiff) (hp m j hj)
    have hcomp : (G ∘ planeCoordinateIsometry.symm) ∘ planeCoordinateIsometry = G := by
      funext x
      simp only [Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    rw [hcomp] at hh
    exact hh.restrict_open hU
  obtain ⟨_,c,_,_,heq,hc,hd,hj,hi⟩ :=
    hsolve G hG B hB hBρ hb s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  exact ⟨c,heq,hc,hd,hj,hi⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem CompactPhaseFamily.uniform_polynomial_solvers_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : Compacts SmallModes.Base} (a : CompactPhaseFamily F φ K)
    {U : Set JetPolynomial.Base} (hU : IsOpen U) (KU : Compacts JetPolynomial.Base)
    (hUK : U ⊆ KU) (hKU : (jetSupport K : Set JetPolynomial.Base) ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℕ → ℝ, (∀ m, 0 ≤ R m) →
    ∃ C D J I : a.centers → ℕ → ℝ,
      (∀ i m, 0 ≤ C i m) ∧ (∀ i m, 0 ≤ D i m) ∧
      (∀ i m, 1 ≤ J i m) ∧ (∀ i m, 1 ≤ I i m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G) (B : ℝ),
      0 ≤ B → B < ρ → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm)-(F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ ε : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : (i : a.centers) → PolynomialSolveData P ε G hG φ (a.support i) τ s,
        (∀ i, (c i).C = C i) ∧ (∀ i, (c i).D = D i) ∧ (∀ i, (c i).J = J i) ∧
        ∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m := by
  classical
  have hs (i : a.centers) : (a.support i : Set JetPolynomial.Base) ⊆ U := by
    intro x hx
    apply hKU
    have hp : planeCoordinateIsometry x ∈ (K : Set SmallModes.Base) :=
      a.support_subset i ⟨x,hx,rfl⟩
    exact ⟨planeCoordinateIsometry x,hp,planeCoordinateIsometry.symm_apply_apply x⟩
  choose r hr hall using fun i => (a.charts i).uniform_polynomial_solvers_of_prefix_all_profiles
    P hP hF hφ (a.support i) (a.support_chart i) hU KU hUK (hs i)
  obtain ⟨ρ,hρ,_,hρr⟩ := finite_positive_threshold r hr
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose C D J I hC hD hJ hI hsolve using fun i => hall i R hR
  refine ⟨C,D,J,I,hC,hD,hJ,hI,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  choose c _ hc hd hj hi using fun i => hsolve i G hG B hB (hBρ.trans_le (hρr i))
    hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact ⟨c,hc,hd,hj,hi⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem uniform_polynomial_nearby_cancellation_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Compacts SmallModes.Base)
    (hImm : ∀ x ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) x))
    (hgood : ∀ x ∈ (K : Set SmallModes.Base),
      Good (RealModes.realSecondTensor (F ∘ planeCoordinateIsometry.symm) x)
        (phaseDerivative (coordinatePhase φ) x))
    {U : Set JetPolynomial.Base} (hU : IsOpen U) (KU : Compacts JetPolynomial.Base)
    (hUK : U ⊆ KU) (hKU : (jetSupport K : Set JetPolynomial.Base) ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℕ → ℝ, (∀ m, 0 ≤ R m) → ∀ q : ℕ,
    ∃ Cv Ct : ℕ → ℝ, (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G) (B : ℝ),
      0 ≤ B → B < ρ → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm)-(F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ ε : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → τ/s+ε/τ^tensorLoss P ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∀ A : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (Cv m * supportedWeightedSeminorm K s
          (PolynomialSolveData.inputOrder (P := P) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m ((τ/s+ε/τ^tensorLoss P)^(q+1)*Ct m *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A)
          (coordinateFullLinearized P ε G X+QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  obtain ⟨a⟩ := exists_compactPhaseFamily hF hφ K hImm hgood
  obtain ⟨ρ,hρ,hall⟩ := a.uniform_polynomial_solvers_all_profiles P hP hF hφ hU KU hUK hKU
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  obtain ⟨C,D,J,I,hC,_,hJ,hI,hsol⟩ := hall R hR
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩ := polynomial_profiled_split_cancellation P K
    a.support a.split a.support_subset C D J I hC hJ hI a.partition.splitConstant
    a.partition.one_le_splitConstant a.split_bound a.split_sum q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hsmall hp A
  obtain ⟨c,hc,hd,hj,hi⟩ := hsol G hG B hB hBρ hb τ ε s hτ hs hτs hs1 hε hε1 hp
  exact hcancel G hG φ τ ε s hτ hs hτs hs1 hε hsmall c hc hd hj hi A
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance nearbyPhasePolynomialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance nearbyPhasePolynomialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance nearbyPhasePolynomialDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance nearbyPhasePolynomialDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance nearbyPhasePolynomialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance nearbyPhasePolynomialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_nearby_cancellation_all_profiles
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    {n : A.centers → ℕ} {nq : ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (Q : A.centers → Fin 3 → Fin nq → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hrepr : A.PolynomialLinearRepresentation P Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : (i : A.centers) → ι i → JetPolynomial.Base → ℝ)
    (hφ : ∀ i j, ContDiff ℝ ∞ (φ i j))
    (K : (i : A.centers) → ι i → TopologicalSpace.Compacts JetPolynomial.Base)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (hImm : ∀ i j p, p ∈ (modeSupport (K i j) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) p))
    (hgood : ∀ i j p, p ∈ (modeSupport (K i j) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) p)
        (phaseDerivative (coordinatePhase (φ i j)) p))
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hUK : ∀ i, U i ⊆ KU i) (hKU : ∀ i j, (K i j : Set JetPolynomial.Base) ⊆ U i)
    : ∃ ρ : (i : A.centers) → ι i → ℝ, (∀ i j, 0 < ρ i j) ∧
      ∀ (R : A.centers → ℕ → ℝ), (∀ i m, 0 ≤ R i m) → ∀ q : ℕ,
      ∃ C D : (i : A.centers) → ι i → ℕ → ℝ,
      (∀ i j m, 0 ≤ C i j m) ∧ (∀ i j m, 0 ≤ D i j m) ∧
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G)
        (B : (i : A.centers) → ι i → ℝ),
        (∀ i j, 0 ≤ B i j) → (∀ i j, B i j < ρ i j) →
        (∀ i j, WeightedEstimates.WeightedBound univ 1 2 (B i j)
          ((spaceCoordinates ∘ A.vectorPlaneRead i G) -
            (spaceCoordinates ∘ A.vectorPlaneRead i F))) →
      ∀ (τ ε η : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 →
        (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ η) →
        (∀ i m l, l ≤ m + 2 → WeightedEstimates.WeightedBound univ 1 l
          (R i m / (s : ℝ) ^ (l - 2)) (spaceCoordinates ∘ A.vectorPlaneRead i G)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (η ^ (q + 1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.atlasPolynomialVariation P ε G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  have hlocal (i : A.centers) (j : ι i) :=
    PhaseGeometry.uniform_polynomial_nearby_cancellation_all_profiles (Q i) (hQ i) (A.jetChartMap_smooth i hF)
      (hφ i j) (modeSupport (K i j))
      (by simpa only [A.jetChartMap_plane] using hImm i j)
      (by simpa only [A.jetChartMap_plane] using hgood i j)
      (hU i) (KU i) (hUK i) (by
        rintro x ⟨y,⟨z,hz,rfl⟩,rfl⟩
        simpa only [planeCoordinateIsometry.symm_apply_apply] using hKU i j hz)
  choose ρ hρ hall using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  choose Cv Ct hCv hCt solve using fun i j => hall i j (R i) (hR i) q
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.tensorPlaneRestore_bound m
  refine ⟨fun i j m => Dv m * Cv i j m, fun i j m => Dt m * Ct i j m,
    fun i j m => mul_nonneg (hDv m) (hCv i j m),
    fun i j m => mul_nonneg (hDt m) (hCt i j m), ?_⟩
  intro G hG B hB hBρ hnear τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hprefix target
  choose X hX hsp hb hr using fun i j => solve i j (A.jetChartMap i G)
    (A.jetChartMap_smooth i hG) (B i j) (hB i j) (hBρ i j)
    (by simpa only [A.jetChartMap_plane] using hnear i j) τ ε s hτ hs hτs hs1 hε hε1 ((hsmall i).trans hη1)
    (by simpa only [A.jetChartMap_plane] using hprefix i) (target i j)
  let Y : A.centers → RealModes.RField 4 := fun i x => ∑ j, X i j x
  have hY (i : A.centers) : ContDiff ℝ ∞ (Y i) :=
    ContDiff.sum (fun j _ => hX i j)
  have hYs (i : A.centers) : tsupport (Y i) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    apply closure_minimal _ (modeSupport (A.chartWeightCompact i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hxj => hn (hK i j (hsp i j hxj)))
  let T : A.centers → SmallModes.Base → Tensor := fun i x => ∑ j,
    QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x
  have hd (i : A.centers) (j : ι i) : ContDiff ℝ ∞
      (QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j)) :=
    contDiffOn_univ.mp (RealModes.contDiffOn_displacement
      ((hφ i j).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i : A.centers) : ContDiff ℝ ∞ (T i) := ContDiff.sum (fun j _ => hd i j)
  let v : A.centers → ℕ → ℝ := fun i m => ∑ j, Cv i j m *
    supportedWeightedSeminorm (modeSupport (K i j)) s
      (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j)
  let t : A.centers → ℕ → ℝ := fun i m => ∑ j, Ct i j m *
    supportedWeightedSeminorm (modeSupport (K i j)) s
      (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j)
  have hvn (i : A.centers) (m : ℕ) : 0 ≤ v i m :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hCv i j m) (apply_nonneg _ _))
  have htn (i : A.centers) (m : ℕ) : 0 ≤ t i m :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hCt i j m) (apply_nonneg _ _))
  have hsize (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m (v i m) (Y i) :=
    WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _ => (hX i j).contDiffOn) (fun j _ => hb i j m)
  have hlin (i : A.centers) :
      coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (Y i) =
        fun x => ∑ j, coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (X i j) x := by
    exact coordinateFullLinearized_sum (Q i) ε (A.jetChartMap i G)
        Finset.univ (X i) (hX i)
  have hres (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m
      (η ^ (q + 1) * t i m)
      (coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (Y i) + T i) := by
    have he : (coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (Y i) + T i) =
        fun x => ∑ j, (coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (X i j) x +
            QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x) := by
      funext x
      rw [Pi.add_apply, hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun j => η ^ (q + 1) * Ct i j m *
        supportedWeightedSeminorm (modeSupport (K i j)) s
          (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j))
      (fun j => coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (X i j) +
        QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j))
      (fun j _ => (coordinateFullLinearized_smooth isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.jetChartMap_smooth i hG) (fun _ _ => mem_univ _) (A.chartWeightCompact i)
        (subset_univ _) (hX i j) ((hsp i j).trans (hK i j)) ε).contDiffOn.add (hd i j).contDiffOn)
      (fun j _ => (hr i j m).mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _)))
          (hsmall i) (q+1)) (hCt i j m)) (apply_nonneg _ _)))
    simpa only [t, Finset.mul_sum, mul_assoc, Pi.add_apply] using hsum
  refine ⟨A.vectorPlaneRestore Y, A.vectorPlaneRestore_smooth Y hY, ?_, ?_⟩
  · intro m
    have hh := hv m Y τ (∑ i, v i m) hτ (hτs.trans hs1)
      (Finset.sum_nonneg (fun i _ => hvn i m)) hY
      (fun i => (hsize i m).mono_const
        (Finset.single_le_sum (fun k _ => hvn k m) (Finset.mem_univ i)))
    simpa only [v, Finset.mul_sum, mul_assoc] using hh
  · intro m
    have hηpow : 0 ≤ η ^ (q + 1) := pow_nonneg hη _
    rw [hrepr G hG Y hY hYs ε, ← A.tensorPlaneRestore_add]
    have hh := ht m (fun i => coordinateFullLinearized (Q i) ε (A.jetChartMap i G) (Y i)+T i)
      τ (η^(q+1) * ∑ i, t i m) hτ (hτs.trans hs1)
      (mul_nonneg hηpow (Finset.sum_nonneg (fun i _ => htn i m)))
      (fun i => (coordinateFullLinearized_smooth isOpen_univ isOpen_univ (Q i) (hQ i)
        (A.jetChartMap_smooth i hG) (fun _ _ => mem_univ _) (A.chartWeightCompact i)
        (subset_univ _) (hY i) (hYs i) ε).add (hT i))
      (fun i => (hres i m).mono_const (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => htn k m) (Finset.mem_univ i)) hηpow))
    have he : Dt m * (η^(q+1) * ∑ i, t i m) =
        η^(q+1) * ∑ i : A.centers, ∑ j, (Dt m * Ct i j m) *
          supportedWeightedSeminorm (modeSupport (K i j)) s
            (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j) := by
      calc
        _ = η^(q+1) * (Dt m * ∑ i, t i m) := by ring
        _ = _ := by simp only [t, Finset.mul_sum, mul_assoc]
    rw [he] at hh
    exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputPhasePolynomialFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputPhasePolynomialFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputPhasePolynomialDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputPhasePolynomialDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputPhasePolynomialSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputPhasePolynomialSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_input_cancellation_all_profiles
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (Q : A.centers → Fin 3 → Fin nq → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hrepr : A.PolynomialLinearRepresentation Pol Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : (i : A.centers) → ι i → JetPolynomial.Base → ℝ)
    (hφ : ∀ i j, ContDiff ℝ ∞ (φ i j))
    (K : (i : A.centers) → ι i → TopologicalSpace.Compacts JetPolynomial.Base)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (hImm : ∀ i j p, p ∈ (modeSupport (K i j) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) p))
    (hgood : ∀ i j p, p ∈ (modeSupport (K i j) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) p)
        (phaseDerivative (coordinatePhase (φ i j)) p))
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hUK : ∀ i, U i ⊆ KU i) (hKU : ∀ i j, (K i j : Set JetPolynomial.Base) ⊆ U i)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) → ∀ q : ℕ,
    ∃ C D : (i : A.centers) → ι i → ℕ → ℝ,
      (∀ i j m, 0 ≤ C i j m) ∧ (∀ i j m, 0 ≤ D i j m) ∧
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ ε η : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 →
        (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ η) →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (η^(q+1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := Q i) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.atlasPolynomialVariation Pol ε G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  choose E hE he using fun (i : A.centers) m => A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  choose E₀ hE₀ he₀ using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i 2
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  obtain ⟨r,hr,hall⟩ := A.atlas_polynomial_nearby_cancellation_all_profiles Pol Q hQ hrepr F hF φ hφ K hK
    hImm hgood U hU KU hUK hKU
  have hL₀ (i) : 0 ≤ L*E₀ i := mul_nonneg (norm_nonneg _) (hE₀ i)
  obtain ⟨ρ,hρ,_,hρr⟩ := finite_positive_threshold
    (fun a : (i : A.centers) × ι i => r a.1 a.2/(1+L*E₀ a.1))
    (fun a => div_pos (hr a.1 a.2) (by linarith [hL₀ a.1]))
  refine ⟨ρ,hρ,?_⟩
  intro P hP q
  let R := fun i m => L*E i m*P m
  have hR (i m) : 0 ≤ R i m := mul_nonneg (mul_nonneg (norm_nonneg _) (hE i m)) (hP m)
  obtain ⟨C,D,hC,hD,hsolve⟩ := hall R hR q
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hbnd (i j) : L*E₀ i*B < r i j := by
    have hh := (lt_div_iff₀ (show 0 < 1+L*E₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρr ⟨i,j⟩))
    nlinarith
  apply hsolve G hG (fun i _ => L*E₀ i*B)
    (fun i _ => mul_nonneg (hL₀ i) hB) hbnd _ τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall _ target
  · intro i _
    have hh := (he₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WeightedEstimates.WeightedBound univ 1 2 _
      (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hh
    have hsub : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
        (spaceCoordinates ∘ A.vectorPlaneRead i G) -
          (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
      rw [A.vectorPlaneRead_sub]
      funext x
      exact map_sub spaceCoordinates _ _
    rw [hsub] at hh
    simpa only [L,mul_assoc] using hh
  · intro i m j hj
    have hh := (he i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i hG).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    simpa only [R,L,mul_assoc,mul_div_assoc,ContinuousLinearEquiv.coe_coe] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialOverlapFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialOverlapFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialOverlapDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialOverlapDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialOverlapSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialOverlapSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma globalPolynomialQuadraticTarget_overlap {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
    (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    tsupport (A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ k l) ⊆
      (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) := by
  intro x hx
  let V := combinedQuadraticCoefficient (Q k) ε (A.jetChartMap k F)
    (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l
  have hw : x ∈ tsupport (fun y => (A.planeWeight k y)^2) :=
    tsupport_smul_subset_left (fun y => (A.planeWeight k y)^2) V hx
  have hw' : x ∈ tsupport (A.planeWeight k) := by
    have hs : tsupport (fun y => (A.planeWeight k y)^2) ⊆ tsupport (A.planeWeight k) := by
      simpa only [pow_two] using
        (tsupport_mul_subset_left (f := A.planeWeight k) (g := A.planeWeight k))
    exact hs hw
  have hkx := (A.supportedPlaneWeight k).tsupport_subset hw'
  have hv : x ∈ tsupport V := tsupport_smul_subset_right (fun y => (A.planeWeight k y)^2) V hx
  have hqq : x ∈ RealModes.quadraticSupport (fun a => tsupport (A.vectorPlaneRead k (Z a))) l := by
    have hadd := tsupport_add
      (RealModes.quadraticAmplitude τ (fun a => A.vectorPlaneRead k (φ a))
        (fun a => A.vectorPlaneRead k (Z a)) l)
      (coordinateQuadraticCoefficient (Q k) ε (A.jetChartMap k F)
        (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l) hv
    rcases hadd with hm | hp
    · exact RealModes.quadraticAmplitude_tsupport τ _ _ (fun _ => Subset.rfl) l hm
    · have hc := tsupport_comp_preimage
        (quadraticFamilyTensor (Q k) ε (A.jetChartMap k F)
          (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l)
        planeCoordinateIsometry.symm planeCoordinateIsometry.symm.continuous hp
      have hh := quadraticFamilyTensor_tsupport (Q k) ε (A.jetChartMap k F)
        (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0
        (fun a => isClosed_tsupport (A.vectorChartRead k (Z a))) (fun _ => Subset.rfl) l hc
      have hread (a) (ha : planeCoordinateIsometry.symm x ∈ tsupport (A.vectorChartRead k (Z a))) :
          x ∈ tsupport (A.vectorPlaneRead k (Z a)) := by
        have he : A.vectorPlaneRead k (Z a) ∘ planeCoordinateIsometry = A.vectorChartRead k (Z a) := by
          funext y
          simp only [vectorPlaneRead,Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
        rw [← he] at ha
        have hv := tsupport_comp_preimage (A.vectorPlaneRead k (Z a)) planeCoordinateIsometry
          planeCoordinateIsometry.continuous ha
        simpa only [Set.mem_preimage,planeCoordinateIsometry.apply_symm_apply] using hv
      rcases l with a | ⟨a,b,c⟩
      · exact hread a hh
      · exact ⟨hread a hh.1,hread b hh.2⟩
  have hpx : (chart (k : M)).symm (planeCoordinateIsometry.symm x) ∈ globalQuadraticSupport S l := by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.vectorPlaneRead_support_on_weight k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.vectorPlaneRead_support_on_weight k (Z a) hkx hqq.1),
        hSZ b (A.vectorPlaneRead_support_on_weight k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hkx
  have hpS : p ∈ globalQuadraticSupport S l := by
    simpa only [planeCoordinateIsometry.symm_apply_apply,
      (chart (k : M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k : M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def globalPolynomialQuadraticTargetRestricted {m : ℕ}
    (Q : A.centers → Fin 3 → Fin m → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F) (ε τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
    (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    SupportedField (F := ComplexTensor) (modeSupport (A.quadraticOverlapCompact S hS k l)) :=
  ContDiffMapSupportedIn.of_support_subset
    (A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans
      (A.globalPolynomialQuadraticTarget_overlap Q hQ F hF ε τ φ Z hφ hZ S hS hSZ k l))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance phaseChartReadBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseChartReadBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance phaseChartReadBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseChartReadBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseChartReadBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseChartReadBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_chart_gradient_bound {ι : Type*} [Fintype ι]
    (φ : ι → M → ℝ) (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a)) (m : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ k a (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ v : Fin 2,
      WeightedEstimates.WeightedBound univ s m P
        (fun x => fderiv ℝ (A.vectorChartRead k (φ a)) x (coordinateVector v)) := by
  classical
  choose C hC hc using fun (k : A.centers) (a : ι) => compact_smooth_bound
    (A.vectorChartRead_smooth k (hφ a))
    (localize_compact (k : M) (A.outer_support k) (φ a)) (m+1)
  let P := ∑ k : A.centers, ∑ a : ι, C k a
  have hP : 0 ≤ P := Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun a _ => hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v
  have hd := (hc k a).directional isOpen_univ (by norm_num : (0:ℝ)<1)
    (A.vectorChartRead_smooth k (hφ a)).contDiffOn (coordinateVector v)
  have hv : ‖coordinateVector v‖ = 1 := by simp only [coordinateVector,Pi.norm_single,norm_one]
  have hd' := hd.mono_const (show ‖coordinateVector v‖*(C k a/1) ≤ C k a by rw [hv]; simp)
  apply (hd'.shrink_scale hs hs1).mono_const
  exact (Finset.single_le_sum (fun b _ => hC k b) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun b _ => hC j b)) (Finset.mem_univ k))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates MixedExpression ModulatedJets
theorem quadraticPhaseCoefficient_bound {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ ψ : Base → ℝ)
      (H K : Base → Fin 4 → ℂ) (s τ ε C D : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C → 0 < D →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
      ContDiff ℝ ∞ H → ContDiff ℝ ∞ K →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      WeightedBound U s (m + order P) C H → WeightedBound U s (m + order P) D K →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ φ p (coordinateVector v))) →
      (∀ v, WeightedBound U s (m + order P) F (fun p => fderiv ℝ ψ p (coordinateVector v))) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C * D / τ ^ loss P)
          (quadraticPhaseCoefficient P ε G φ ψ H K τ t) := by
  obtain ⟨E, hE, he⟩ := compact_conjugated_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨E / 4, div_nonneg hE (by norm_num), ?_⟩
  intro G φ ψ H K s τ ε C D hτ hs hτs hs1 hε hε1 hC hD hG hφ hψ hH hK hGQ hGb hHb hKb hφb hψb t ht
  have hpb : ∀ j v, WeightedBound U s (m + order P) F
      (fun p => fderiv ℝ (pairPhases φ ψ j) p (coordinateVector v)) := by
    intro j v
    fin_cases j
    · exact hφb v
    · exact hψb v
    · change WeightedBound U s (m + order P) F
        (fun p => fderiv ℝ (fun _ : Base => (0 : ℝ)) p (coordinateVector v))
      simpa only [fderiv_fun_const, Pi.zero_apply, zero_apply] using
        (weightedBound_zero U s (m + order P)).mono_const hF
  have hhb : ∀ j, WeightedBound U s (m + order P) (![C, D, 1] j) (pairDirections H K j) := by
    intro j
    fin_cases j
    · exact hHb
    · exact hKb
    · exact (weightedBound_zero U s (m + order P)).mono_const zero_le_one
  have hh := he G (pairPhases φ ψ) (pairDirections H K) s τ ε ![C, D, 1]
    hτ hs hτs hs1 hε hε1 (fun j => by fin_cases j; exact hC; exact hD; norm_num)
    hG (pairPhases_smooth hφ hψ) (pairDirections_smooth hH hK) hGQ hGb hhb hpb t ht 1
  have hsm : ContDiffOn ℝ ∞ (fun p => conjugated P ε G
      (pairPhases φ ψ) (pairDirections H K) τ 1 (p,t)) U :=
    ContDiffOn.sum fun l _ =>
      (conjugatedVariation_smooth (hP l) hG (pairPhases_smooth hφ hψ)
        (pairDirections_smooth hH hK) hO (fun _ hp => hQO (hGQ hp)) τ 1 t).const_smul _
  have hf := hh.const_smul hU.uniqueDiffOn hsm (1 / 4 : ℝ)
  convert hf using 1
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show (1 : Fin 3) ≤ 1 by decide,
      show ¬ (2 : Fin 3) ≤ 1 by decide, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    ring
  · funext p
    simp only [quadraticPhaseCoefficient, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
theorem quadraticFamilyCoefficient_bound {n : ℕ} {ι : Type*}
    {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin n → Expression) (hP : ∀ l, (P l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : ι → Base → ℝ)
      (H : ι → Base → Fin 4 → ℂ) (s τ ε C : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C →
      ContDiff ℝ ∞ G → (∀ i, ContDiff ℝ ∞ (φ i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order P) B (lowJet G) →
      (∀ i, WeightedBound U s (m + order P) C (H i)) →
      (∀ i v, WeightedBound U s (m + order P) F
        (fun p => fderiv ℝ (φ i) p (coordinateVector v))) →
      ∀ (l : RealModes.QuadraticLabel ι), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C ^ 2 / τ ^ loss P)
          (quadraticFamilyCoefficient P ε G φ H τ t l) := by
  obtain ⟨E, hE, he⟩ := quadraticPhaseCoefficient_bound hU hO hQ hQO P hP m B F hB hF
  refine ⟨E, hE, ?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  have hneg (i : ι) (v : Fin 2) : WeightedBound U s (m + order P) F
      (fun p => fderiv ℝ (fun x => -φ i x) p (coordinateVector v)) := by
    have hh := (hφb i v).neg hU.uniqueDiffOn
      (((hφ i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffOn
    simpa only [fderiv_fun_neg, neg_apply] using hh
  rcases l with i | ⟨i,j,b⟩
  · simpa only [quadraticFamilyCoefficient, pow_two, mul_assoc] using
      he G (φ i) (φ i) (H i) (H i) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
        hG (hφ i) (hφ i) (hH i) (hH i) hGQ hGb (hHb i) (hHb i) (hφb i) (hφb i) t ht
  · cases b
    · simpa only [quadraticFamilyCoefficient, Bool.false_eq_true, ↓reduceIte, pow_two, mul_assoc] using
        he G (φ i) (φ j) (H i) (H j) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j) (hH i) (hH j) hGQ hGb (hHb i) (hHb j) (hφb i) (hφb j) t ht
    · simpa only [quadraticFamilyCoefficient, ↓reduceIte, pow_two, mul_assoc] using
        he G (φ i) (fun x => -φ j x) (H i) (starField (H j)) s τ ε C C hτ hs hτs hs1 hε hε1 hC hC
          hG (hφ i) (hφ j).neg (hH i) (starField_smooth (hH j)) hGQ hGb (hHb i)
          (weighted_starField hU.uniqueDiffOn hs hC.le (hH j) (hHb j)) (hφb i) (hneg j) t ht
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
theorem quadraticFamilyTensor_bound {n : ℕ} {ι : Type*}
    {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : ι → Base → ℝ)
      (H : ι → Base → Fin 4 → ℂ) (s τ ε C : ℝ),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < C →
      ContDiff ℝ ∞ G → (∀ i, ContDiff ℝ ∞ (φ i)) → (∀ i, ContDiff ℝ ∞ (H i)) →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      (∀ i, WeightedBound U s (m + tensorOrder P) C (H i)) →
      (∀ i v, WeightedBound U s (m + tensorOrder P) F
        (fun p => fderiv ℝ (φ i) p (coordinateVector v))) →
      ∀ (l : RealModes.QuadraticLabel ι), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (E * ε * C ^ 2 / τ ^ tensorLoss P)
          (quadraticFamilyTensor P ε G φ H τ t l) := by
  have hex (k : Fin 3) := quadraticFamilyCoefficient_bound (ι := ι)
    hU hO hQ hQO (P k) (hP k) m B F hB hF
  choose E hE he using hex
  let E₀ := ∑ k, E k
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun k _ => hE k)
  refine ⟨E₀, hE₀, ?_⟩
  intro G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ hGb hHb hφb l t ht
  apply WeightedBound.pi hU.uniqueDiffOn hs (by positivity)
  · intro k
    exact quadraticFamilyCoefficient_smooth hO (hP k) hG hφ hH
      (fun _ hp => hQO (hGQ hp)) ε τ t l
  · intro k
    have hord : order (P k) ≤ tensorOrder P :=
      Finset.le_sup (f := fun j => order (P j)) (Finset.mem_univ k)
    have hloss : loss (P k) ≤ tensorLoss P :=
      Finset.le_sup (f := fun j => loss (P j)) (Finset.mem_univ k)
    have hb := he k G φ H s τ ε C hτ hs hτs hs1 hε hε1 hC hG hφ hH hGQ
      (hGb.mono_order (Nat.add_le_add_left hord m))
      (fun i => (hHb i).mono_order (Nat.add_le_add_left hord m))
      (fun i v => (hφb i v).mono_order (Nat.add_le_add_left hord m)) l t ht
    apply hb.mono_const
    calc
      _ ≤ E k * ε * C ^ 2 / τ ^ tensorLoss P :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (hE k) hε) (sq_nonneg C)) (pow_pos hτ _)
          (pow_le_pow_of_le_one hτ.le (hτs.trans hs1) hloss)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hτ.le _)
        gcongr
        exact Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ k)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates
lemma quadratic_product_scale {δ τ s ε E A : ℝ} {r p : ℕ}
    (hδ : 0 < δ) (hτ : 0 < τ) (hs : 0 < s) (hτ1 : τ ≤ 1)
    (hε : 0 ≤ ε) (hE : 0 ≤ E) (hA : 0 ≤ A) (hp : r ≤ p) :
    E * ε * (A * (δ * τ)) ^ 2 / τ ^ r ≤
      δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2 := by
  have hh := normalized_product_scale hδ hτ hs hτ1 hε hE hA hA hp
  calc
    _ = δ ^ 2 * (δ⁻¹ ^ 2 * (E * ε * (A * (δ * τ)) * (A * (δ * τ)) / τ ^ r)) := by
      field_simp [hδ.ne']
    _ ≤ δ ^ 2 * ((τ / s + ε / τ ^ p) * E * A * A) :=
      mul_le_mul_of_nonneg_left hh (sq_nonneg δ)
    _ = _ := by ring
theorem scaled_quadraticFamilyTensor_bound {n : ℕ} {ι : Type*}
    {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (m : ℕ) (B F : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (φ : ι → Base → ℝ)
      (H : ι → Base → Fin 4 → ℂ) (s δ τ ε A : ℝ) (p : ℕ),
      0 < δ → 0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 → 0 < A →
      tensorLoss P ≤ p → ContDiff ℝ ∞ G → (∀ i, ContDiff ℝ ∞ (φ i)) →
      (∀ i, ContDiff ℝ ∞ (H i)) → Set.MapsTo (lowJet G) U Q →
      WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      (∀ i, WeightedBound U s (m + tensorOrder P) (A * (δ * τ)) (H i)) →
      (∀ i v, WeightedBound U s (m + tensorOrder P) F
        (fun x => fderiv ℝ (φ i) x (coordinateVector v))) →
      ∀ (l : RealModes.QuadraticLabel ι), ∀ t ∈ Set.Icc (0 : ℝ) 1,
        WeightedBound U s m (δ ^ 2 * (τ / s + ε / τ ^ p) * E * A ^ 2)
          (quadraticFamilyTensor P ε G φ H τ t l) := by
  obtain ⟨E, hE, he⟩ := quadraticFamilyTensor_bound (ι := ι) hU hO hQ hQO P hP m B F hB hF
  refine ⟨E, hE, ?_⟩
  intro G φ H s δ τ ε A p hδ hτ hs hτs hs1 hε hε1 hA hp hG hφ hH hGQ hGb hHb hφb l t ht
  exact (he G φ H s τ ε (A * (δ * τ)) hτ hs hτs hs1 hε hε1 (by positivity)
    hG hφ hH hGQ hGb hHb hφb l t ht).mono_const
      (quadratic_product_scale hδ hτ hs (hτs.trans hs1) hε hE hA.le hp)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialQuadraticBoundsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialQuadraticBoundsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialQuadraticBoundsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialQuadraticBoundsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialQuadraticBoundsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialQuadraticBoundsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem globalPolynomialQuadraticTarget_bound {n : ℕ}
    (Q : A.centers → Fin 3 → Fin n → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ) (k : A.centers)
    {U : Set Base} (hU : IsOpen U) (hKU : (A.chartWeightCompact k : Set Base) ⊆ U)
    {K : Set LowJet} (hK : IsCompact K) (m : ℕ)
    (B F₀ A₀ P₀ : ℝ) (hB : 1 ≤ B) (hF₀ : 0 ≤ F₀) (hA₀ : 0 < A₀) (hP₀ : 0 ≤ P₀) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
      (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
      (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
      (s δ τ ε : ℝ), 0 < δ → 0 < τ → 0 < s → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → τ/s+ε/τ^tensorLoss (Q k) ≤ 1 →
      MapsTo (lowJet (A.jetChartMap k F)) U K →
      WeightedEstimates.WeightedBound U s (m+tensorOrder (Q k)) B (lowJet (A.jetChartMap k F)) →
      (∀ a, WeightedEstimates.WeightedBound univ s (m+tensorOrder (Q k)+1)
        (A₀*(δ*τ)) (A.vectorChartRead k (Z a))) →
      (∀ a v, WeightedEstimates.WeightedBound U s (m+tensorOrder (Q k)) F₀
        (fun x => fderiv ℝ (A.vectorChartRead k (φ a)) x (coordinateVector v))) →
      (∀ a v, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m P₀
        (SmallModes.coordDeriv v (A.vectorPlaneRead k (φ a)))) →
      ∀ l : RealModes.QuadraticLabel ι, WeightedEstimates.WeightedBound univ s m (E*δ^2)
        (A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ k l) := by
  obtain ⟨M,hM,hm⟩ := A.globalQuadraticTarget_bound (ι := ι) k m A₀ P₀
  obtain ⟨D,hD,hd⟩ := A.planeWeight_square_bound k m
  obtain ⟨E,hE,he⟩ := scaled_quadraticFamilyTensor_bound (ι := ι)
    hU isOpen_univ hK (subset_univ _) (Q k) (hQ k) m B F₀ hB hF₀
  let C := 2^m*D*(E*A₀^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨M+C,add_nonneg hM hC,?_⟩
  intro F hF φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hjet hb hZb hφb hφm l
  have hpoly := he (A.jetChartMap k F) (fun a => A.vectorChartRead k (φ a))
    (fun a => A.vectorChartRead k (Z a)) s δ τ ε A₀ (tensorLoss (Q k))
    hδ hτ hs hτs hs1 hε hε1 hA₀ le_rfl (A.jetChartMap_smooth k hF)
    (fun a => A.vectorChartRead_smooth k (hφ a)) (fun a => A.vectorChartRead_smooth k (hZ a))
    hjet hb (fun a => ((hZb a).mono_order (by omega)).restrict_open hU) hφb l 0 (by simp)
  have hpoly' := hpoly.mono_const
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (sq_nonneg δ)) hE) (sq_nonneg A₀))
  simp only [mul_one] at hpoly'
  have hsm : ContDiff ℝ ∞ (quadraticFamilyTensor (Q k) ε (A.jetChartMap k F)
      (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l) := by
    apply contDiff_pi.mpr
    intro j
    exact contDiffOn_univ.mp (quadraticFamilyCoefficient_smooth isOpen_univ (hQ k j)
      (A.jetChartMap_smooth k hF) (fun a => A.vectorChartRead_smooth k (hφ a))
      (fun a => A.vectorChartRead_smooth k (hZ a)) (fun _ _ => mem_univ _) ε τ 0 l)
  let V := planeCoordinateIsometry.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage planeCoordinateIsometry.symm.continuous
  have hpc := weightedBound_comp_isometry_on planeCoordinateIsometry.symm hU hsm hpoly'
  have hcs : ContDiff ℝ ∞ (coordinateQuadraticCoefficient (Q k) ε (A.jetChartMap k F)
      (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l) :=
    hsm.comp planeCoordinateIsometry.symm.contDiff
  let T := fun x => (A.planeWeight k x)^2 •
    coordinateQuadraticCoefficient (Q k) ε (A.jetChartMap k F)
      (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l x
  have hT : ContDiff ℝ ∞ T := ((A.planeWeight_smooth k).pow 2).smul hcs
  have hprod := ((hd s hs hs1).restrict_open hV).smul_real hV.uniqueDiffOn hs.le hD
    (by positivity : 0 ≤ δ^2*E*A₀^2) ((A.planeWeight_smooth k).pow 2).contDiffOn hcs.contDiffOn hpc
  have hsp : tsupport T ⊆ V := by
    intro x hx
    have hw := tsupport_smul_subset_left (fun x => (A.planeWeight k x)^2) _ hx
    have hw' : x ∈ tsupport (A.planeWeight k) := by
      apply (show tsupport (fun x => (A.planeWeight k x)^2) ⊆ tsupport (A.planeWeight k) from ?_) hw
      simpa only [pow_two] using (tsupport_mul_subset_left (f := A.planeWeight k) (g := A.planeWeight k))
    obtain ⟨y,hy,heq⟩ := (A.supportedPlaneWeight k).tsupport_subset hw'
    change planeCoordinateIsometry.symm x ∈ U
    rw [← heq,planeCoordinateIsometry.symm_apply_apply]
    exact hKU hy
  have hpg : WeightedEstimates.WeightedBound univ s m (C*δ^2) T := by
    have hh := hprod.extend_support hV hsp (by positivity)
    convert hh using 1
    dsimp [C]
    ring
  have hmetric := hm τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ.le hA₀.le hP₀
    (fun a => weightedBound_comp_isometry planeCoordinateIsometry.symm
      (A.vectorChartRead_smooth k (hZ a)) ((hZb a).mono_order (by omega))) hφm l
  have hms := (A.globalQuadraticTarget τ φ Z hφ hZ k l).contDiff
  have hadd := hmetric.add uniqueDiffOn_univ hs.le hms.contDiffOn hT.contDiffOn hpg
  have heq : A.globalPolynomialQuadraticTarget Q hQ F hF ε τ φ Z hφ hZ k l =
      (fun x => A.globalQuadraticTarget τ φ Z hφ hZ k l x+T x) := by
    funext x
    exact smul_add ((A.planeWeight k x)^2)
      (RealModes.quadraticAmplitude τ (fun a => A.vectorPlaneRead k (φ a))
        (fun a => A.vectorPlaneRead k (Z a)) l x)
      (coordinateQuadraticCoefficient (Q k) ε (A.jetChartMap k F)
        (fun a => A.vectorChartRead k (φ a)) (fun a => A.vectorChartRead k (Z a)) τ 0 l x)
  rw [heq]
  convert hadd using 1
  ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology NNReal BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_polynomial_target_profiles {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : A.centers → Fin 3 → Fin n → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (φ : ι → M → ℝ) (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hUK : ∀ i, U i ⊆ KU i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U i)
    (R a : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (ha : ∀ m, 0 ≤ a m) :
    ∃ E : A.centers → ℕ → ℝ, (∀ i m, 0 ≤ E i m) ∧
      ∀ (G : M → Space) (hG : ContMDiff planeModel spaceModel ∞ G)
        (Z : ι → M → Fin 4 → ℂ) (hZ : ∀ b, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z b))
        (s : ℝ≥0) (δ τ ε : ℝ), 0 < δ → 0 < τ → 0 < (s:ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ 1) →
      (∀ m, A.ShiftedBound 2 m s (R m) G) →
      (∀ i b m, WeightedEstimates.WeightedBound univ s m (a m*(δ*τ)) (A.vectorPlaneRead i (Z b))) →
      ∀ i m l, WeightedEstimates.WeightedBound univ s m (E i m*δ^2)
        (A.globalPolynomialQuadraticTarget Q hQ G hG ε τ φ Z hφ hZ i l) := by
  classical
  obtain ⟨K,B,hK,hB,hjet⟩ := A.atlas_jet_profiles U hU KU hUK R hR
  choose Fp hFp hfp using fun m => A.phase_chart_gradient_bound φ hφ m
  choose Mp hMp hmp using fun m => A.phase_read_gradient_bound φ hφ m
  let Ap := fun i m => 1+a (m+tensorOrder (Q i)+1)
  have hAp (i m) : 0 < Ap i m := by dsimp [Ap]; linarith [ha (m+tensorOrder (Q i)+1)]
  choose E hE he using fun i m => A.globalPolynomialQuadraticTarget_bound Q hQ i
    (hU i) (hweight i) (hK i) m (B i (m+tensorOrder (Q i)))
    (Fp (m+tensorOrder (Q i))) (Ap i m) (Mp m)
    (hB i _) (hFp _) (hAp i m) (hMp m)
  refine ⟨E,hE,?_⟩
  intro G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 hsmall hr hz i m l
  obtain ⟨hmap,hbound⟩ := hjet G hG s hs hs1 hr
  apply he i m G hG φ Z hφ hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1 (hsmall i)
    (hmap i) (hbound i _) _ _ _ l
  · intro b
    have hh := weightedBound_comp_isometry planeCoordinateIsometry
      (A.vectorPlaneRead_smooth i (hZ b)) (hz i b (m+tensorOrder (Q i)+1))
    have heq : A.vectorPlaneRead i (Z b) ∘ planeCoordinateIsometry = A.vectorChartRead i (Z b) := by
      funext x
      simp only [vectorPlaneRead,Function.comp_apply,planeCoordinateIsometry.symm_apply_apply]
    rw [heq] at hh
    apply hh.mono_const
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ.le hτ.le)
  · intro b v
    exact (hfp (m+tensorOrder (Q i)) i b s s.coe_nonneg hs1 v).restrict_open (hU i)
  · intro b v hv
    exact hmp m i b s s.coe_nonneg hs1 v hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputPolynomialQuadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputPolynomialQuadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputPolynomialQuadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputPolynomialQuadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputPolynomialQuadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputPolynomialQuadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem input_global_polynomial_quadratic_cancellation_all_profiles
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (Q : A.centers → Fin 3 → Fin nq → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hquad : A.PolynomialQuadraticRepresentation Pol Q)
    (hlin : A.PolynomialLinearRepresentation Pol Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : ι → M → ℝ) (hφ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (φ i))
    (S : ι → Set M) (hS : ∀ i, IsClosed (S i))
    (hImm : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) x))
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hUK : ∀ i, U i ⊆ KU i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U i)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P a : ℕ → ℝ),
      (∀ m, 0 ≤ P m) → (∀ m, 0 ≤ a m) → ∀ q : ℕ,
    ∃ Cv Ct : ℕ → ℝ, (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ δ ε η : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 < δ →
        0 ≤ ε → ε ≤ 1 → 0 ≤ η → η ≤ 1 → (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ η) →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (Z : ι → M → Fin 4 → ℂ) (_hZ : ∀ i, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z i)),
        (∀ i, tsupport (Z i) ⊆ S i) →
        (∀ k i m, WeightedEstimates.WeightedBound univ s (m+1) (a m*(δ*τ)) (A.vectorPlaneRead k (Z i))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2*η^(q+1)*Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.atlasPolynomialVariation Pol ε G (spaceCoordinates.symm ∘ W) +
            (inducedTensor (spaceCoordinates.symm ∘ ∑ b, surfaceMode τ (φ b) (Z b))+
              A.atlasPolynomialQuadratic Pol ε G
                (spaceCoordinates.symm ∘ ∑ b, surfaceMode τ (φ b) (Z b)) -
              A.globalPolynomialQuadraticMean Q G ε τ φ Z))) := by
  classical
  obtain ⟨ρ,hρ,hall⟩ := A.atlas_polynomial_input_cancellation_all_profiles Pol Q hQ hlin F hF
    (A.globalQuadraticPhase φ) (A.globalQuadraticPhase_smooth φ hφ)
    (A.quadraticOverlapCompact S hS)
    (fun k l => Set.image_mono (A.quadraticOverlapCompact_subset S hS k l))
    hImm hgood U hU KU hUK
    (fun k l => (A.quadraticOverlapCompact_subset S hS k l).trans (hweight k))
  refine ⟨ρ,hρ,?_⟩
  intro P a hP ha q
  obtain ⟨T,hT,ht⟩ := A.atlas_polynomial_target_profiles Q hQ φ hφ U hU KU hUK hweight P a hP ha
  obtain ⟨C,D,hC,hD,hcancel⟩ := hall P hP q
  let N := fun k => PolynomialSolveData.inputOrder (P := Q k) q
  let Cv := fun m => ∑ k : A.centers, ∑ l, C k l m*T k (N k m)
  let Ct := fun m => ∑ k : A.centers, ∑ l, D k l m*T k (N k m)
  have hCv (m) : 0 ≤ Cv m := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hC k l m) (hT k (N k m))
  have hCt (m) : 0 ≤ Ct m := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hD k l m) (hT k (N k m))
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hp Z hZ hSZ hz
  let target := A.globalPolynomialQuadraticTargetRestricted Q hQ G hG ε τ φ Z hφ hZ S hS hSZ
  have htarget (k l m) : supportedWeightedSeminorm
      (modeSupport (A.quadraticOverlapCompact S hS k l)) s m (target k l) ≤ T k m*δ^2 := by
    apply supportedSeminorm_le_of_weightedBound hs (mul_nonneg (hT k m) (sq_nonneg δ))
    exact ht G hG Z hZ s δ τ ε hδ hτ hs hτs hs1 hε hε1
      (fun i => (hsmall i).trans hη1) hp (fun i b m => (hz i b m).mono_order (Nat.le_succ m)) k m l
  obtain ⟨W,hW,hsize,hres⟩ := hcancel G hG B hB hBρ hb τ ε η s hτ hs hτs hs1 hε hε1 hη hη1 hsmall hp target
  have hsum (E : (k : A.centers) → RealModes.QuadraticLabel ι → ℝ)
      (hE : ∀ k l, 0 ≤ E k l) (m : ℕ) :
      (∑ k : A.centers, ∑ l, E k l*supportedWeightedSeminorm
        (modeSupport (A.quadraticOverlapCompact S hS k l)) s (N k m) (target k l)) ≤
      δ^2*∑ k : A.centers, ∑ l, E k l*T k (N k m) := by
    calc
      _ ≤ ∑ k : A.centers, ∑ l, E k l*(T k (N k m)*δ^2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (htarget k l (N k m)) (hE k l)
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hsize m k).mono_const (hsum (fun k l => C k l m) (fun k l => hC k l m) m)
  · intro m k
    have hh := (hres m k).mono_const
      (mul_le_mul_of_nonneg_left (hsum (fun k l => D k l m) (fun k l => hD k l m) m)
        (pow_nonneg hη _))
    have he : η^(q+1)*(δ^2*Ct m) = δ^2*η^(q+1)*Ct m := by ring
    rw [he] at hh
    have hsplit : inducedTensor (spaceCoordinates.symm ∘ ∑ b, surfaceMode τ (φ b) (Z b))+
        A.atlasPolynomialQuadratic Pol ε G (spaceCoordinates.symm ∘ ∑ b, surfaceMode τ (φ b) (Z b)) -
        A.globalPolynomialQuadraticMean Q G ε τ φ Z =
        A.tensorPlaneRestore (fun k x => ∑ l : RealModes.QuadraticLabel ι,
          QuadraticMean.displacement τ (coordinatePhase (A.globalQuadraticPhase φ k l))
            (target k l) x) := by
      rw [A.global_modes_full_quadratic Pol Q hQ hquad G hG ε τ φ Z hφ hZ]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputPolynomialFreeQuadraticFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputPolynomialFreeQuadraticFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputPolynomialFreeQuadraticDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputPolynomialFreeQuadraticDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputPolynomialFreeQuadraticSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputPolynomialFreeQuadraticSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem input_polynomial_free_correction_fixed_phase
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (Q : A.centers → Fin 3 → Fin nq → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hquad : A.PolynomialQuadraticRepresentation Pol Q)
    (hlin : A.PolynomialLinearRepresentation Pol Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : A.centers × Fin 3 → M → ℝ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          φ k l)) x))
    (U : A.centers → Set JetPolynomial.Base) (hU : ∀ i, IsOpen (U i))
    (KU : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hUK : ∀ i, U i ⊆ KU i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U i)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ (p : ∀ i, Fin 3 → ChartedMeanProfile (Q i)) {ρ R : ℝ} (hρ : 0 < ρ),
      ∀ (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
      (D : ℕ → ℝ) (_hD : ∀ m, 0 ≤ D m)
    (C : ℕ → ℝ) (_hC : ∀ m, 0 ≤ C m) (q : ℕ),
    ∃ Cv Ct : ℕ → ℝ,
      (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
      ∀ {ε τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ a : A.centers × Fin 3, A.freeGlobalPhase d a.1 a.2 = φ a) →
      (∀ i, (d i).G = A.jetChartMap i G) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      (∀ i, τ/s+ε/τ^tensorLoss (Q i) ≤ η) →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 < δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2 * Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2 * η^(q+1) * Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.atlasPolynomialVariation Pol ε G (spaceCoordinates.symm ∘ W) +
            (inducedTensor (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u) +
              A.atlasPolynomialQuadratic Pol ε G (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u) -
              A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u))))) := by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_global_polynomial_quadratic_cancellation_all_profiles Pol Q hQ hquad hlin F hF φ hφ
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
    (fun a => isClosed_tsupport (A.weight a.1)) hImm hgood U hU KU hUK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C hC q
  let N := fun m => Finset.univ.sup
    (fun i : A.centers => PolynomialSolveData.inputOrder (P := Q i) q (m+1))
  choose a ha hamp using fun m =>
    A.uniform_polynomial_atlas_amplitude_reads p hρ r reference q (m+1) (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩ := hall D a hD
    (fun m => zero_le_one.trans (ha m)) q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1 η hη hη1 hsmall hd hK δ hδ u hu hball hbu
  let Z := fun a : A.centers × Fin 3 => A.freeGlobalAmplitude d hρ δ q u a.1 a.2
  have hZ (a) : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a) :=
    A.freeGlobalAmplitude_smooth d hρ δ q u a.1 a.2
  have hsp (a) : tsupport (Z a) ⊆ tsupport (A.weight a.1) :=
    A.freeGlobalAmplitude_tsupport d hρ δ q u hK a.1 a.2
  have hreads (k a₀ m) : WeightedEstimates.WeightedBound univ s (m+1)
      (a m*(δ*τ)) (A.vectorPlaneRead k (Z a₀)) :=
    hamp m d hfit hτ hs hτs hs1 hε (fun i => (hsmall i).trans hη1) δ hδ.le u hu hball (hbu (N m)) k a₀.1 a₀.2
  obtain ⟨W,hW,hsize,hres⟩ := hcorr G hG B hB hBρ hb τ δ ε η s hτ hs hτs hs1 hδ hε hε1 hη hη1 hsmall hd Z hZ hsp hreads
  have hph (i : A.centers) (j : Fin 3) : A.freeGlobalPhase d i j = φ (i,j) := hphase (i,j)
  have hmode : (∑ a : A.centers × Fin 3, surfaceMode τ (φ a) (Z a)) =
      A.atlasFreeOscillation d hρ δ q u := by
    rw [Fintype.sum_prod_type]
    simpa only [Z,hph] using (A.atlas_free_global_modes d hρ δ q u hK).symm
  have hmean : A.globalPolynomialQuadraticMean Q G ε τ φ Z =
      A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) := by
    have hh := A.atlas_global_polynomial_mean Pol Q hquad G hG d hdG hρ δ q u hK
    simpa only [hphase,Z] using hh
  refine ⟨W,hW,hsize,?_⟩
  intro m
  simpa only [hmode,hmean] using hres m
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance polynomialSmallAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialSmallAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialSmallAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialSmallAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialSmallAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialSmallAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem input_polynomial_small_increment_fixed_phase
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (Q : A.centers → Fin 3 → Fin nq → Expression)
    (hQ : ∀ i k l, (Q i k l).SmoothCoeffs univ)
    (hquad : A.PolynomialQuadraticRepresentation Pol Q)
    (hlin : A.PolynomialLinearRepresentation Pol Q)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : A.centers × Fin 3 → M → ℝ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          φ k l)) x))
    (Ω : A.centers → Set JetPolynomial.Base) (hΩ : ∀ i, IsOpen (Ω i))
    (KΩ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hΩK : ∀ i, Ω i ⊆ KΩ i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ Ω i)
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ Ω i)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ (p : ∀ i, Fin 3 → ChartedMeanProfile (Q i)) {ρ R : ℝ} (hρ : 0 < ρ),
      ∀ (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
      (D : ℕ → ℝ) (_hD : ∀ m, 0 ≤ D m)
    (C E : ℕ → ℝ) (_hC : ∀ m, 0 ≤ C m) (_hE : ∀ m, 0 ≤ E m) (q : ℕ),
    ∃ B T : ℕ → ℝ,
      (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ {ε τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (Q i) ε τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → (∀ a : A.centers × Fin 3, A.freeGlobalPhase d a.1 a.2 = φ a) →
      (∀ i, (d i).G = A.jetChartMap i G) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → ε ≤ 1 → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      τ/s+ε/τ^(max (Finset.univ.sup (fun i : A.centers => tensorLoss (Q i)))
        (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))) ≤ η →
      (∀ m, A.ShiftedBound 2 m s (D m) G) →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ τ → ∀ u H : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ m, A.TensorWeightedBound s m (C m) u) →
      (∀ m, A.TensorWeightedBound τ m (E m*δ^2*η^(q+1))
        (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H)) →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*η^(q+1)+δ^3/τ))
          (A.atlasPolynomialMetric Pol ε (G+X)-A.atlasPolynomialMetric Pol ε G-δ^2 • H)) := by
  classical
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_polynomial_free_correction_fixed_phase Pol Q hQ hquad hlin
    F hF φ hφ hImm hgood Ω hΩ KΩ hΩK hweight
  refine ⟨ρ₀,hρ₀,?_⟩
  intro p ρ R hρ r reference D hD C E hC hE q
  let N := fun m => Finset.univ.sup
    (fun i : A.centers => PolynomialSolveData.inputOrder (P := Q i) q m)
  choose Af hAf hfree using fun m => A.uniform_atlas_free_size p hρ r reference q m (C (N m)) (hC (N m))
  choose Ef hEf hfreeRes using fun m => A.uniform_atlas_polynomial_free_residual Pol Q hQ hlin
    p hρ r reference q m (C (N m)) (hC (N m))
  obtain ⟨Cv,Ct,hCv,hCt,hcorr⟩ := hall p hρ r reference D hD C hC q
  let L : ℝ := ‖spaceCoordinates.symm.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  let A₀ := fun m => L*Af m
  let B₀ := fun m => L*Cv m
  have hA₀ (m) : 0 ≤ A₀ m := mul_nonneg hL (zero_le_one.trans (hAf m))
  have hB₀ (m) : 0 ≤ B₀ m := mul_nonneg hL (hCv m)
  obtain ⟨E₁,E₂,hE₁,hE₂,hnonlinear⟩ := A.atlas_polynomial_nonlinear_profiles Pol hPol
    Ω hΩ KΩ hΩK houter D A₀ B₀ hD hA₀ hB₀
  choose Dm hDm hincrement using fun m => A.atlas_polynomial_increment_bound m
    (A₀ (m+1)) (B₀ (m+1)) (hA₀ (m+1)) (hB₀ (m+1))
  let B := fun m => A₀ m+B₀ m
  let T := fun m => Ef m+Ct m+E m+Dm m+E₁ m+E₂ m
  have hB (m) : 0 ≤ B m := add_nonneg (hA₀ m) (hB₀ m)
  have hT (m) : 0 ≤ T m := by
    dsimp [T]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)) (hDm m)) (hE₁ m)) (hE₂ m)
  refine ⟨B,T,hB,hT,?_⟩
  intro G hG b hb hbρ hclose ε τ s d hfit hphase hdG hτ hs hτs hs1 hε hε1
    η hη hη1 hsmall hd hK δ hδ hδτ u H hu hH hball hbu hmean
  have hτ1 : τ ≤ 1 := hτs.trans hs1
  let loss := max (Finset.univ.sup (fun i : A.centers => tensorLoss (Q i)))
    (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))
  have hle (k : ℕ) (hk : k ≤ loss) : τ/s+ε/τ^k ≤ η := by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le hτ1 hk
  have hQsmall (i) : τ/s+ε/τ^tensorLoss (Q i) ≤ η := hle _
    ((Finset.le_sup (f := fun i : A.centers => tensorLoss (Q i)) (Finset.mem_univ i)).trans (le_max_left _ _))
  have hPsmall (i) : ε/τ^tensorLoss (Pol i) ≤ 1 := by
    have hh := hle _ ((Finset.le_sup (f := fun i : A.centers => tensorLoss (Pol i))
      (Finset.mem_univ i)).trans (le_max_right _ _))
    linarith [div_nonneg hτ.le hs.le]
  have hfreeSmall : τ/s+ε/τ^(Finset.univ.sup (fun i : A.centers => tensorLoss (Q i))) ≤ 1 :=
    (hle _ (le_max_left _ _)).trans hη1
  obtain ⟨W,hW,hwsize,hwres⟩ := hcorr G hG b hb hbρ hclose d hfit hphase hdG hτ hs hτs hs1
    hε hε1 η hη hη1 hQsmall hd hK δ hδ u hu hball hbu
  let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
  let V := spaceCoordinates.symm ∘ W
  have hUr := A.atlasFreeOscillation_smooth d hρ δ q u
  have hU : ContMDiff planeModel spaceModel ∞ U := spaceCoordinates.symm.contDiff.contMDiff.comp hUr
  have hV : ContMDiff planeModel spaceModel ∞ V := spaceCoordinates.symm.contDiff.contMDiff.comp hW
  have hbU (m) : A.WeightedBound τ m (A₀ m*(δ*τ)) U := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap hUr hτ.le
      (hfree m d hfit hτ hs hτs hs1 hε hfreeSmall δ hδ.le u hu hball (hbu (N m)))
    convert hh using 1 <;> dsimp [U,A₀,L]
    all_goals ring
  have hbV (m) : A.WeightedBound τ m (B₀ m*δ^2) V := by
    have hh := A.weightedBound_clm spaceCoordinates.symm.toContinuousLinearMap hW hτ.le (hwsize m)
    convert hh using 1 <;> dsimp [V,B₀,L]
    all_goals ring
  have hfreeResidual (m) : A.TensorWeightedBound τ m (Ef m*(δ*τ)*η^(q+1))
      (linearMetricTensor G U+A.atlasPolynomialVariation Pol ε G U) :=
    hfreeRes m G hG d hdG hfit hτ hs hτs hs1 hε hη hη1 hQsmall hK δ hδ.le u hu hball (hbu (N m))
  obtain ⟨hinter,hremainder⟩ := hnonlinear G U V hG hU hV s τ ε δ hτ hs hτs hs1
    hε hε1 hδ hδτ hPsmall hd hbU hbV
  let H₀ := A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u))
  have hH₀ : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (H₀ x)) := by
    apply A.tensorPlaneRestore_smooth
    intro i
    exact combinedQuadraticMean_smooth_global (hQ i) (d i).smoothG
      (fun j => ((d i).solver j).smoothPhase)
      (fun j => ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u)).contDiff) ε τ
  refine ⟨U+V,hU.add hV,?_,?_⟩
  · intro m k
    apply ((A.weightedBound_add hU hV hτ.le (hbU m) (hbV m)) k).mono_const
    have hδ2 : δ^2 ≤ δ*τ := by nlinarith
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left hδ2 (hB₀ m)]
  · intro m k
    have hforced : A.TensorWeightedBound τ m (Ct m*δ^2*η^(q+1))
        (linearMetricTensor G V+A.atlasPolynomialVariation Pol ε G V+
          (inducedTensor U+A.atlasPolynomialQuadratic Pol ε G U)-H₀) := by
      have hh := hwres m
      have heq : linearMetricTensor G V+A.atlasPolynomialVariation Pol ε G V+
          (inducedTensor U+A.atlasPolynomialQuadratic Pol ε G U-H₀) =
          linearMetricTensor G V+A.atlasPolynomialVariation Pol ε G V+
          (inducedTensor U+A.atlasPolynomialQuadratic Pol ε G U)-H₀ := by abel
      change A.TensorWeightedBound τ m _ (linearMetricTensor G V+
        A.atlasPolynomialVariation Pol ε G V+(inducedTensor U+A.atlasPolynomialQuadratic Pol ε G U-H₀)) at hh
      rw [heq] at hh
      convert hh using 1
      ring
    have hh := hincrement m Pol hPol G U V hG hU hV (δ^2 • H) H₀
      (hH.const_smul_section (a := δ^2)) hH₀ τ ε δ
      (Ef m*(δ*τ)*η^(q+1)) (Ct m*δ^2*η^(q+1)) (E m*δ^2*η^(q+1)) (E₁ m) (E₂ m)
      hτ hτ1 hδ.le hδτ (hbU (m+1)) (hbV (m+1)) (hfreeResidual m) hforced (hmean m)
      (hinter m) (hremainder m)
    apply (hh k).mono_const
    have hδ1 : δ ≤ 1 := hδτ.trans hτ1
    have hδt : δ*τ ≤ δ := mul_le_of_le_one_right hδ.le hτ1
    have hδ2 : δ^2 ≤ δ := by nlinarith
    have hp : 0 ≤ η^(q+1) := pow_nonneg hη _
    have hx : 0 ≤ δ^3/τ := by positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδt (zero_le_one.trans (hEf m))) hp
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hCt m)) hp
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (hE m)) hp
    have h4 : 0 ≤ Ef m+Ct m+E m := add_nonneg (add_nonneg (zero_le_one.trans (hEf m)) (hCt m)) (hE m)
    have h5 : 0 ≤ Dm m+E₁ m+E₂ m := add_nonneg (add_nonneg (hDm m) (hE₁ m)) (hE₂ m)
    dsimp [T]
    nlinarith [mul_nonneg h4 hx,mul_nonneg h5 (mul_nonneg hδ.le hp)]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance profiledPolynomialSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance profiledPolynomialSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance profiledPolynomialSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance profiledPolynomialSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance profiledPolynomialSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance profiledPolynomialSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem profiled_polynomial_atlas_small_increment
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (P : A.centers → Fin 3 → Fin nq → Expression)
    (hP : ∀ i k l, (P i k l).SmoothCoeffs univ)
    (hquad : A.PolynomialQuadraticRepresentation Pol P)
    (hlin : A.PolynomialLinearRepresentation Pol P)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i))
    (d₀ : ∀ i, ChartedMeanFamilyData (P i) 0 1 1 r₁ ρ R (A.tensorPlaneRead i reference))
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hphase₀ : ∀ i j, coordinatePhase ((d₀ i).phase j) = phaseLinear (w i j • (Q i).ξ j))
    (hImm : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x))
    (Ω : A.centers → Set JetPolynomial.Base) (hΩ : ∀ i, IsOpen (Ω i))
    (KΩ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hΩK : ∀ i, Ω i ⊆ KΩ i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ Ω i)
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ Ω i)
    (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (q : ℕ) :
    ∃ r D₀ : ℝ, 0 < r ∧ 1 ≤ D₀ ∧ D₀*r ≤ r₁ ∧
      ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (D m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
      τ/s+ε/τ^(max (Finset.univ.sup (fun i : A.centers => tensorLoss (P i)))
        (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))) ≤ η₀ → 0 < δ → δ ≤ τ →
      ∀ d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (D₀*r) ρ R (A.tensorPlaneRead i reference),
        (∀ i, (d i).Fits (p i)) →
        (∀ i, (d i).phase = (d₀ i).phase) →
        (∀ i, (d i).G = A.jetChartMap i G) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j) →
        (∀ i j x, x ∈ ((d i).solver j).e.source →
          ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j) →
        (∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source) →
        (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
          (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i : A.centers => tensorLoss (P i)))
            (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))))^(q+1)+δ^3/τ))
          (A.atlasPolynomialMetric Pol ε (G+X)-A.atlasPolynomialMetric Pol ε G-δ^2 • H)) := by
  obtain ⟨r,D₀,hr,hD₀,hDr,β,κ,hmean⟩ := A.profiled_atlas_adjusted_mean
    p hr₁ hρ reference href Q w hw q
  refine ⟨r,D₀,hr,hD₀,hDr,?_⟩
  intro C hC
  let L := Finset.univ.sup (fun i : A.centers => tensorOrder (P i)+1+(q+1)*(tensorOrder (P i)+1))
  let Cu := fun m => max 1 (sizeBound L C β q m)
  let E := fun m => max 1 (differenceBound L C β κ q m)
  have hCu (m) : 0 ≤ Cu m := zero_le_one.trans (le_max_left _ _)
  have hE (m) : 0 ≤ E m := zero_le_one.trans (le_max_left _ _)
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.input_polynomial_small_increment_fixed_phase Pol hPol P hP hquad hlin F hF
    (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2)
    (fun a => A.freeGlobalPhase_smooth d₀ a.1 a.2) hImm hgood Ω hΩ KΩ hΩK hweight houter
  obtain ⟨B,T,hB,hT,hsmall⟩ := hall p hρ (fun _ => D₀*r)
    (fun i => A.tensorPlaneRead i reference) D hD Cu E hCu hE q
  obtain ⟨η₀,hη₀,hη₁,hmeanUniform⟩ := hmean C hC q
  refine ⟨ρ₀,η₀,B,T,hρ₀,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbρ hclose s hs hs1 hd H hH hsym hnear hbC τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hphase hmap hcut hform hsup hK
  have hbuild := hmeanUniform s hs hs1 H hH hsym hnear hbC
  have hphase' (i j) : coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j) := by
    rw [hphase i]
    exact hphase₀ i j
  let lossP := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
  let loss := max lossP (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))
  let η := τ/s+ε/τ^loss
  have hηP : τ/s+ε/τ^lossP ≤ η := by
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    exact pow_le_pow_of_le_one hτ.le (hτs.trans hs1) (le_max_left _ _)
  have hη0 : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hηP0 : 0 ≤ τ/s+ε/τ^lossP := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨u,hu,_,_,hball,hsize,herror⟩ := hbuild ε τ hτ hτs hε hε1 (hηP.trans hη)
    d hfit hphase' hcut hform hsup δ hδ q le_rfl
  have hbu (m) : A.TensorWeightedBound s m (Cu m) u :=
    fun k => (hsize m k).mono_const (le_max_right _ _)
  have hmu (m) : A.TensorWeightedBound τ m (E m*δ^2*η^(q+1))
      (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) := by
    intro k
    have hh := (herror m k).shrink_scale hτ.le hτs
    apply hh.mono_const
    have hp := pow_le_pow_left₀ hηP0 hηP (q+1)
    calc
      δ^2*(differenceBound L C β κ q m*(τ/s+ε/τ^lossP)^(q+1)) ≤
          δ^2*(E m*η^(q+1)) := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hηP0 _)).trans
              (mul_le_mul_of_nonneg_left hp (hE m))) (sq_nonneg δ)
      _ = _ := by ring
  apply hsmall G hG b hb hbρ hclose d hfit _ hmap hτ hs hτs hs1 hε hε1 η hη0 (hη.trans hη₁)
    le_rfl hd hK δ hδ hδτ u H hu hH hball hbu hmu
  intro a
  unfold freeGlobalPhase
  rw [hphase a.1]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates
namespace PolynomialSolveData
public def withPolynomial {n : ℕ} {G : Base → Space} {hG : ContDiff ℝ ∞ G}
    {φ : Base → ℝ} {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
    (c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {O : Set LowJet}
    (hO : IsOpen O) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    (hGO : Set.MapsTo (lowJet G) c₀.U O) (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (hpoly : ∀ m Z, supportedWeightedSeminorm
      (chartSupport c₀.e (modeSupport K) c₀.supportChart) s m
      (phaseChartPolynomialOperator hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (chartSupport c₀.e (modeSupport K) c₀.supportChart) s (m + tensorOrder P) Z) :
    PolynomialSolveData P ε G hG φ K τ s where
  U := c₀.U
  O := O
  openU := c₀.openU
  openO := hO
  smoothP := hP
  mapsG := hGO
  supportU := c₀.supportU
  smoothPhase := c₀.smoothPhase
  e := c₀.e
  smoothForward := c₀.smoothForward
  smoothInverse := c₀.smoothInverse
  supportChart := c₀.supportChart
  phase := c₀.phase
  smoothMap := c₀.smoothMap
  domain := c₀.domain
  C := c₀.C
  D := D
  J := c₀.J
  nonnegC := c₀.nonnegC
  nonnegD := hD
  oneLEJ := c₀.oneLEJ
  coordinates := c₀.coordinates
  coefficients := c₀.coefficients
  polynomial := hpoly
end PolynomialSolveData
theorem uniform_perturbed_solver_transfer {n : ℕ} {U : Set Base}
    {O Q : Set LowJet} (hU : IsOpen U) (hO : IsOpen O)
    (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (B F J I : ℕ → ℝ) (hB : ∀ m, 1 ≤ B m) (hF : ∀ m, 0 ≤ F m)
    (hJ : ∀ m, 1 ≤ J m) (hI : ∀ m, 1 ≤ I m)
    (hebound : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound : ∀ m j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (φ : Base → ℝ)
        (τ ε : ℝ) (s : ℝ≥0),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      Set.MapsTo (lowJet G) U Q →
      (∀ m, WeightedBound U s (m + tensorOrder P) (B m) (lowJet G)) →
      (∀ m v, WeightedBound U s (m + tensorOrder P) (F m)
        (fun x => fderiv ℝ φ x (coordinateVector v))) →
      ∀ (c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s),
      c₀.U = U → c₀.e = e →
      ∃ c : PolynomialSolveData P ε G hG φ K τ s,
        c.U = U ∧ c.O = O ∧ c.e = e ∧ c.C = c₀.C ∧ c.D = D ∧ c.J = c₀.J := by
  obtain ⟨D,hD,hd⟩ := phaseChartPolynomialOperator_bounds hU hO hQ hQO
    P hP K hKU e he hi hKe B F J I hB hF hJ hI hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 hGQ hGb hφb c₀ hU₀ he₀
  subst U
  subst e
  let c := c₀.withPolynomial P ε hO hP (fun _ hx => hQO (hGQ hx)) D hD
    (hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb)
  exact ⟨c,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates
private lemma empty_tensorOrder : tensorOrder emptyMetricPolynomial = 0 := by
  simp [tensorOrder,order,emptyMetricPolynomial]
public def ChartedMeanProfile.withPolynomial {n : ℕ}
    (p₀ : ChartedMeanProfile emptyMetricPolynomial)
    (P : Fin 3 → Fin n → Expression) {O : Set LowJet} (hO : IsOpen O)
    (hP : ∀ k j, (P k j).SmoothCoeffs O) (hQO : p₀.Q ⊆ O) (D : ℕ → ℝ) :
    ChartedMeanProfile P where
  U := p₀.U
  O := O
  Q := p₀.Q
  V := p₀.V
  openU := p₀.openU
  openO := hO
  openV := p₀.openV
  compact := p₀.compact
  subsetDomain := hQO
  smoothP := hP
  C := p₀.C
  D := D
  J := p₀.J
  inv := p₀.inv
  forms := p₀.forms
  psi := p₀.psi
  normal := p₀.normal
  B := fun m => p₀.B (m + tensorOrder P)
  F := fun m => p₀.F (m + tensorOrder P)
  nonnegC := p₀.nonnegC
  oneLEJ := p₀.oneLEJ
  oneLEInv := p₀.oneLEInv
  oneLEForms := p₀.oneLEForms
  oneLEPsi := p₀.oneLEPsi
  oneLENormal := p₀.oneLENormal
  oneLEB := fun m => p₀.oneLEB (m + tensorOrder P)
  nonnegF := fun m => p₀.nonnegF (m + tensorOrder P)
namespace ChartedMeanData
variable {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
    {c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public def withPolynomial {n : ℕ} (d₀ : ChartedMeanData c₀ r ρ R reference)
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {O : Set LowJet}
    (hO : IsOpen O) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    (hGO : Set.MapsTo (lowJet G) c₀.U O) (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (hpoly : ∀ m Z, supportedWeightedSeminorm
      (chartSupport c₀.e (modeSupport K) c₀.supportChart) s m
      (phaseChartPolynomialOperator hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (chartSupport c₀.e (modeSupport K) c₀.supportChart) s (m + tensorOrder P) Z)
    (hQO : d₀.compactJets ⊆ O) :
    ChartedMeanData (c₀.withPolynomial P ε hO hP hGO D hD hpoly) r ρ R reference where
  cutoff := d₀.cutoff
  form := d₀.form
  localBounds := d₀.localBounds
  budgets := d₀.budgets
  compactJets := d₀.compactJets
  compact := d₀.compact
  subsetDomain := hQO
  mapsJets := d₀.mapsJets
  B := fun m => d₀.B (m + tensorOrder P)
  F := fun m => d₀.F (m + tensorOrder P)
  oneLEB := fun m => d₀.oneLEB (m + tensorOrder P)
  nonnegF := fun m => d₀.nonnegF (m + tensorOrder P)
  jetsBound := by
    intro m
    change WeightedBound c₀.U s (m + tensorOrder P)
      (d₀.B (m + tensorOrder P)) (lowJet G)
    simpa only [empty_tensorOrder,Nat.add_zero] using d₀.jetsBound (m + tensorOrder P)
  phaseBound := by
    intro m v
    change WeightedBound c₀.U s (m + tensorOrder P)
      (d₀.F (m + tensorOrder P)) (fun x => fderiv ℝ φ x (coordinateVector v))
    simpa only [empty_tensorOrder,Nat.add_zero] using d₀.phaseBound (m + tensorOrder P) v
end ChartedMeanData
theorem ChartedMeanProfile.Fits.withPolynomial {n : ℕ}
    {p₀ : ChartedMeanProfile emptyMetricPolynomial}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
    {c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    {d₀ : ChartedMeanData c₀ r ρ R reference} (hf : p₀.Fits d₀)
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {O : Set LowJet}
    (hO : IsOpen O) (hP : ∀ k j, (P k j).SmoothCoeffs O)
    (hGO : Set.MapsTo (lowJet G) c₀.U O) (D : ℕ → ℝ) (hD : ∀ m, 0 ≤ D m)
    (hpoly : ∀ m Z, supportedWeightedSeminorm
      (chartSupport c₀.e (modeSupport K) c₀.supportChart) s m
      (phaseChartPolynomialOperator hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (chartSupport c₀.e (modeSupport K) c₀.supportChart) s (m + tensorOrder P) Z)
    (hQO : p₀.Q ⊆ O) :
    (p₀.withPolynomial P hO hP hQO D).Fits
      (d₀.withPolynomial P ε hO hP hGO D hD hpoly
        (fun _ hx => hQO (by simpa only [hf.range] using hx))) := by
  refine ⟨hf.domain,hf.coefficients,rfl,hf.coordinates,hf.target,
    hf.inverse,hf.forms,hf.cutoff,hf.normal,?_,?_,hf.range⟩
  · funext m
    exact congrFun hf.jets (m + tensorOrder P)
  · funext m
    exact congrFun hf.phase (m + tensorOrder P)
theorem uniform_perturbed_mean_transfer {n : ℕ}
    (p₀ : ChartedMeanProfile emptyMetricPolynomial)
    (P : Fin 3 → Fin n → Expression) {O : Set LowJet} (hO : IsOpen O)
    (hP : ∀ k j, (P k j).SmoothCoeffs O) (hQO : p₀.Q ⊆ O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ p₀.U)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hebound : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ p₀.J m)
    (hibound : ∀ m j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ p₀.inv (m + 1)) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (φ : Base → ℝ)
        (τ ε : ℝ) (s : ℝ≥0),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      ∀ (c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s),
      c₀.e = e → ∀ {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
        (d₀ : ChartedMeanData c₀ r ρ R reference), p₀.Fits d₀ →
      ∃ c : PolynomialSolveData P ε G hG φ K τ s,
      ∃ d : ChartedMeanData c r ρ R reference,
        (p₀.withPolynomial P hO hP hQO D).Fits d ∧ c.e = e ∧
        (∀ x, d.cutoff x = d₀.cutoff x) ∧ d.form = d₀.form := by
  obtain ⟨D,hD,hd⟩ := phaseChartPolynomialOperator_bounds
    p₀.openU hO p₀.compact hQO P hP K hKU e he hi hKe
    (fun m => p₀.B (m + tensorOrder P)) (fun m => p₀.F (m + tensorOrder P))
    p₀.J (fun m => p₀.inv (m + 1))
    (fun m => p₀.oneLEB (m + tensorOrder P))
    (fun m => p₀.nonnegF (m + tensorOrder P)) p₀.oneLEJ
    (fun m => p₀.oneLEInv (m + 1)) hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ he₀ r ρ R reference d₀ hf
  subst e
  have hGQ : Set.MapsTo (lowJet G) p₀.U p₀.Q := by
    simpa only [hf.domain,hf.range] using d₀.mapsJets
  have hGb (m : ℕ) : WeightedBound p₀.U s (m + tensorOrder P)
      (p₀.B (m + tensorOrder P)) (lowJet G) := by
    simpa only [empty_tensorOrder,Nat.add_zero,hf.domain,hf.jets] using
      d₀.jetsBound (m + tensorOrder P)
  have hφb (m : ℕ) (v : Fin 2) : WeightedBound p₀.U s (m + tensorOrder P)
      (p₀.F (m + tensorOrder P)) (fun x => fderiv ℝ φ x (coordinateVector v)) := by
    simpa only [empty_tensorOrder,Nat.add_zero,hf.domain,hf.phase] using
      d₀.phaseBound (m + tensorOrder P) v
  have hGO : Set.MapsTo (lowJet G) c₀.U O := by
    intro x hx
    exact hQO (hGQ (by simpa only [hf.domain] using hx))
  have hpoly : ∀ m Z, supportedWeightedSeminorm
      (chartSupport c₀.e (modeSupport K) c₀.supportChart) s m
      (phaseChartPolynomialOperator hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (chartSupport c₀.e (modeSupport K) c₀.supportChart) s (m + tensorOrder P) Z := by
    simpa only [← hf.domain] using
      hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  let c := c₀.withPolynomial P ε hO hP hGO D hD hpoly
  let d := d₀.withPolynomial P ε hO hP hGO D hD hpoly
    (fun _ hx => hQO (by simpa only [hf.range] using hx))
  exact ⟨c,d,hf.withPolynomial P ε hO hP hGO D hD hpoly hQO,rfl,
    (fun _ => rfl),rfl⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes PhaseMean PhaseGeometry
theorem uniform_perturbed_mean_transfer_with_chart_profiles {n : ℕ}
    (p₀ : ChartedMeanProfile emptyMetricPolynomial)
    (P : Fin 3 → Fin n → Expression) {O : Set LowJet} (hO : IsOpen O)
    (hP : ∀ k j, (P k j).SmoothCoeffs O) (hQO : p₀.Q ⊆ O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ p₀.U)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (J I : ℕ → ℝ) (hJ : ∀ m, 1 ≤ J m) (hI : ∀ m, 1 ≤ I m)
    (hebound : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m)
    (hibound : ∀ m j, 1 ≤ j → j ≤ m + 1 → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (φ : Base → ℝ)
        (τ ε : ℝ) (s : ℝ≥0),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      ∀ (c₀ : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s),
      c₀.e = e → ∀ {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
        (d₀ : ChartedMeanData c₀ r ρ R reference), p₀.Fits d₀ →
      ∃ c : PolynomialSolveData P ε G hG φ K τ s,
      ∃ d : ChartedMeanData c r ρ R reference,
        (p₀.withPolynomial P hO hP hQO D).Fits d ∧ c.e = e ∧
        (∀ x, d.cutoff x = d₀.cutoff x) ∧ d.form = d₀.form := by
  obtain ⟨D,hD,hd⟩ := phaseChartPolynomialOperator_bounds
    p₀.openU hO p₀.compact hQO P hP K hKU e he hi hKe
    (fun m => p₀.B (m + tensorOrder P)) (fun m => p₀.F (m + tensorOrder P))
    J I (fun m => p₀.oneLEB (m + tensorOrder P))
    (fun m => p₀.nonnegF (m + tensorOrder P)) hJ hI hebound hibound
  refine ⟨D,hD,?_⟩
  intro G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ he₀ r ρ R reference d₀ hf
  subst e
  have hGQ : Set.MapsTo (lowJet G) p₀.U p₀.Q := by
    simpa only [hf.domain,hf.range] using d₀.mapsJets
  have hGb (m : ℕ) : WeightedBound p₀.U s (m + tensorOrder P)
      (p₀.B (m + tensorOrder P)) (lowJet G) := by
    simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero,hf.domain,hf.jets] using
      d₀.jetsBound (m + tensorOrder P)
  have hφb (m : ℕ) (v : Fin 2) : WeightedBound p₀.U s (m + tensorOrder P)
      (p₀.F (m + tensorOrder P)) (fun x => fderiv ℝ φ x (coordinateVector v)) := by
    simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero,hf.domain,hf.phase] using
      d₀.phaseBound (m + tensorOrder P) v
  have hGO : Set.MapsTo (lowJet G) c₀.U O := by
    intro x hx
    exact hQO (hGQ (by simpa only [hf.domain] using hx))
  have hpoly : ∀ m Z, supportedWeightedSeminorm
      (chartSupport c₀.e (modeSupport K) c₀.supportChart) s m
      (phaseChartPolynomialOperator hO c₀.openU P hP hG hGO K c₀.supportU
        c₀.smoothPhase τ ε c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart Z) ≤
      ε / τ ^ tensorLoss P * D m * supportedWeightedSeminorm
        (chartSupport c₀.e (modeSupport K) c₀.supportChart) s (m + tensorOrder P) Z := by
    simpa only [← hf.domain] using
      hd G φ hG c₀.smoothPhase hGQ s τ ε hτ hs hτs hs1 hε hε1 hGb hφb
  let c := c₀.withPolynomial P ε hO hP hGO D hD hpoly
  let d := d₀.withPolynomial P ε hO hP hGO D hD hpoly
    (fun _ hx => hQO (by simpa only [hf.range] using hx))
  exact ⟨c,d,hf.withPolynomial P ε hO hP hGO D hD hpoly hQO,rfl,
    (fun _ => rfl),rfl⟩
theorem uniform_linear_perturbed_mean_data_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set SmallModes.Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω) {ξ : SmallModes.Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ Ω, Function.Injective
      (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) x))
    (hgood : ∀ x ∈ Ω, Good (realSecondTensor (F ∘ planeCoordinateIsometry.symm) x) ξ)
    (S : Compacts Base) (hS : (modeSupport S : Set SmallModes.Base) ⊆ U)
    {U₀ : Set Base} (hU₀ : IsOpen U₀) (K₀ : Compacts Base)
    (hU₀K : U₀ ⊆ K₀) (hSU₀ : (S : Set Base) ⊆ U₀)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hphase : coordinatePhase φ = phaseLinear ξ)
    (ψ : SupportedField (F := ℝ)
      (chartSupport (linearPhaseChart ξ hξ U hU) (modeSupport S) hS))
    (Q : Tensor →L[ℝ] ℝ) {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (hmargin : ∀ x ∈ U, ρ + ‖Q‖ * r ≤ Q (reference x) ∧
      Q (reference x) ≤ R - ‖Q‖ * r) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (H Pjet : ℕ → ℝ),
      (∀ m, 1 ≤ H m) → (∀ m, 0 ≤ Pjet m) →
      ∃ p : ChartedMeanProfile P,
      p.U = U₀ ∧ p.O = univ ∧ (∀ m, 0 ≤ p.D m) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
        0 ≤ C₀ → C₀ < ρ₀ →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
          ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (H m)
          (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
            (linearPhaseChart ξ hξ U hU).symm))) →
        (∀ m j, j ≤ m + 2 → WeightedBound U₀ 1 j
          (Pjet m / (s : ℝ) ^ (j - 2)) G) →
        ∀ τ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
        ∃ c : PolynomialSolveData P ε G hG φ S τ s,
        ∃ d : ChartedMeanData c r ρ R reference,
          p.Fits d ∧ c.e = linearPhaseChart ξ hξ U hU ∧
          (∀ x, d.cutoff x = ψ x) ∧ d.form = fun _ => Q := by
  classical
  obtain ⟨ρ₀,hρ₀,hbase⟩ := uniform_linear_charted_mean_data_all_profiles
    hF hΩ hU hK hUK hKΩ hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ hφ hphase ψ Q hmargin
  let e := linearPhaseChart ξ hξ U hU
  have hsm := linearPhaseChart_smooth ξ hξ U hU
  have hsource : e.source ⊆ K := hUK
  let KV := (phaseEquiv ξ hξ) '' K
  have hKV : IsCompact KV := hK.image (phaseEquiv ξ hξ).continuous
  have htarget : e.target ⊆ KV := image_mono hUK
  choose J hJ hj using fun m => compact_local_weighted_bound e.open_source isOpen_univ
    hK hsource (subset_univ K) hsm.1.contDiffOn m
  choose I hI hi using fun m => compact_local_weighted_bound e.open_target isOpen_univ
    hKV htarget (subset_univ KV) hsm.2.contDiffOn (m + 1)
  have hJb (m j : ℕ) (_ : 1 ≤ j) (hjm : j ≤ m)
      (x : SmallModes.Base) (hx : x ∈ e.source) :
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m := by
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  have hIb (m j : ℕ) (_ : 1 ≤ j) (hjm : j ≤ m + 1)
      (x : SmallModes.Base) (hx : x ∈ e.target) :
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ I m := by
    simpa only [one_pow,one_mul] using hi m 1 zero_le_one le_rfl j hjm x hx
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  obtain ⟨p₀,hpU,_hpO,_hpD,hdata⟩ := hbase H Pjet hH hPjet
  have hSp : (S : Set Base) ⊆ p₀.U := by simpa only [hpU] using hSU₀
  obtain ⟨D,hD,ht⟩ := uniform_perturbed_mean_transfer_with_chart_profiles
    p₀ P isOpen_univ hP (subset_univ _) S hSp e hsm.1.contDiffOn hsm.2.contDiffOn
    hS J I hJ hI hJb hIb
  let p := p₀.withPolynomial P isOpen_univ hP (subset_univ _) D
  refine ⟨p,hpU,rfl,hD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε hτ hτs hε hε1
  obtain ⟨c₀,d₀,hfit,hce,hcut,hform⟩ := hdata G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ
  obtain ⟨c,d,hfit',hce',hcut',hform'⟩ :=
    ht G hG φ τ ε s hτ hs hτs hs1 hε hε1 c₀ hce d₀ hfit
  exact ⟨c,d,hfit',hce',(fun x => (hcut' x).trans (hcut x)),hform'.trans hform⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes PhaseMean PhaseGeometry
theorem uniform_linear_perturbed_mean_family_all_profiles {n : ℕ}
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k j, (P k j).SmoothCoeffs univ)
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    (Ω U K : Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ j, IsOpen (Ω j)) (hU : ∀ j, IsOpen (U j))
    (hK : ∀ j, IsCompact (K j)) (hUK : ∀ j, U j ⊆ K j) (hKΩ : ∀ j, K j ⊆ Ω j)
    (ξ : Fin 3 → SmallModes.Base) (hξ : ∀ j, ξ j ≠ 0)
    (hImm : ∀ j x, x ∈ Ω j → Function.Injective
      (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) x))
    (hgood : ∀ j x, x ∈ Ω j →
      Good (realSecondTensor (F ∘ planeCoordinateIsometry.symm) x) (ξ j))
    (S : Fin 3 → Compacts Base)
    (hS : ∀ j, (modeSupport (S j) : Set SmallModes.Base) ⊆ U j)
    {U₀ : Set Base} (hU₀ : IsOpen U₀) (K₀ : Compacts Base)
    (hU₀K : U₀ ⊆ K₀) (hSU₀ : ∀ j, (S j : Set Base) ⊆ U₀)
    (φ : Fin 3 → Base → ℝ) (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hphase : ∀ j, coordinatePhase (φ j) = phaseLinear (ξ j))
    (ψ : ∀ j, SupportedField (F := ℝ)
      (chartSupport (linearPhaseChart (ξ j) (hξ j) (U j) (hU j))
        (modeSupport (S j)) (hS j)))
    (Q : Fin 3 → Tensor →L[ℝ] ℝ) {r ρ R : ℝ}
    {reference : SmallModes.Base → Tensor}
    (hmargin : ∀ j x, x ∈ U j → ρ + ‖Q j‖ * r ≤ Q j (reference x) ∧
      Q j (reference x) ≤ R - ‖Q j‖ * r) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (H : Fin 3 → ℕ → ℝ) (Pjet : ℕ → ℝ),
      (∀ j m, 1 ≤ H j m) → (∀ m, 0 ≤ Pjet m) →
      ∃ p : Fin 3 → ChartedMeanProfile P,
        (∀ j, (p j).U = U₀) ∧ (∀ j, (p j).O = univ) ∧
        (∀ j m, 0 ≤ (p j).D m) ∧
      ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
      0 ≤ C₀ → C₀ < ρ₀ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
      (∀ j m, WeightedBound (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).target
        s m (H j m) (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
          (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).symm))) →
      (∀ m j, j ≤ m + 2 → WeightedBound U₀ 1 j
        (Pjet m / (s : ℝ) ^ (j - 2)) G) →
      ∀ (τ ε r' : ℝ), r' ≤ r → 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
      ∃ d : ChartedMeanFamilyData P ε τ s r' ρ R reference,
        d.Fits p ∧ d.G = G ∧ d.phase = φ ∧ d.support = S ∧
        (∀ j, (d.solver j).e = linearPhaseChart (ξ j) (hξ j) (U j) (hU j)) ∧
        (∀ j x, (d.data j).cutoff x = ψ j x) ∧
        (∀ j, (d.data j).form = fun _ => Q j) := by
  classical
  choose a ha hall using fun j => uniform_linear_perturbed_mean_data_all_profiles
    P hP hF (hΩ j) (hU j) (hK j) (hUK j) (hKΩ j) (hξ j) (hImm j) (hgood j)
    (S j) (hS j) hU₀ K₀ hU₀K (hSU₀ j) (hφ j) (hphase j) (ψ j) (Q j) (hmargin j)
  let ρ₀ := min (a 0) (min (a 1) (a 2))
  have hρ₀ : 0 < ρ₀ := lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hρa (j : Fin 3) : ρ₀ ≤ a j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  choose p hpU hpO hpD hdata using fun j => hall j (H j) Pjet (hH j) hPjet
  refine ⟨p,hpU,hpO,hpD,?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ ε r' hr hτ hτs hε hε1
  choose c d hfit he hcut hform using fun j => hdata j G hG C₀ hC₀
    (hCρ.trans_le (hρa j)) hclose s hs hs1 (hjet j) hpref τ ε hτ hτs hε hε1
  refine ⟨{
    G := G
    smoothG := hG
    phase := φ
    support := S
    solver := c
    data := fun j => (d j).atRadius r' hr
  },?_,rfl,rfl,rfl,he,hcut,hform⟩
  exact fun j => (hfit j).atRadius r' hr
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_polynomial_input_atlas_mean_data_all_profiles {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k j, (P i k j).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Ω U K : A.centers → Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ i j, IsOpen (Ω i j)) (hU : ∀ i j, IsOpen (U i j))
    (hK : ∀ i j, IsCompact (K i j))
    (hUK : ∀ i j, U i j ⊆ K i j) (hKΩ : ∀ i j, K i j ⊆ Ω i j)
    (ξ : A.centers → Fin 3 → SmallModes.Base) (hξ : ∀ i j, ξ i j ≠ 0)
    (hImm : ∀ i j x, x ∈ Ω i j → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ Ω i j →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) (ξ i j))
    (S : A.centers → Fin 3 → Compacts JetPolynomial.Base)
    (hS : ∀ i j, (modeSupport (S i j) : Set SmallModes.Base) ⊆ U i j)
    (U₀ : A.centers → Set JetPolynomial.Base) (hU₀ : ∀ i, IsOpen (U₀ i))
    (K₀ : A.centers → Compacts JetPolynomial.Base)
    (hU₀K : ∀ i, U₀ i ⊆ K₀ i) (hSU₀ : ∀ i j, (S i j : Set JetPolynomial.Base) ⊆ U₀ i)
    (φ : A.centers → Fin 3 → JetPolynomial.Base → ℝ)
    (hφ : ∀ i j, ContDiff ℝ ∞ (φ i j))
    (hphase : ∀ i j, coordinatePhase (φ i j) = phaseLinear (ξ i j))
    (ψ : ∀ i j, SupportedField (F := ℝ)
      (JetPolynomial.chartSupport (linearPhaseChart (ξ i j) (hξ i j) (U i j) (hU i j))
        (modeSupport (S i j)) (hS i j)))
    (Q : A.centers → Fin 3 → Tensor →L[ℝ] ℝ) {r ρ R : ℝ}
    (reference : A.centers → SmallModes.Base → Tensor)
    (hmargin : ∀ i j x, x ∈ U i j → ρ + ‖Q i j‖*r ≤ Q i j (reference i x) ∧
      Q i j (reference i x) ≤ R - ‖Q i j‖*r)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Pinput : ℕ → ℝ), (∀ m, 0 ≤ Pinput m) →
    ∃ p : ∀ i : A.centers, Fin 3 → ChartedMeanProfile (P i),
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (Pinput m) G) →
        ∀ (τ ε r' : ℝ), r' ≤ r → 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
        ∃ d : ∀ i, ChartedMeanFamilyData (P i) ε τ s r' ρ R (reference i),
          (∀ i, (d i).Fits (p i)) ∧
          (∀ i, (d i).G = A.jetChartMap i G) ∧
          (∀ i, (d i).phase = φ i) ∧ (∀ i, (d i).support = S i) ∧
          (∀ i j, ((d i).solver j).e =
            linearPhaseChart (ξ i j) (hξ i j) (U i j) (hU i j)) ∧
          (∀ i j x, ((d i).data j).cutoff x = ψ i j x) ∧
          (∀ i j, ((d i).data j).form = fun _ => Q i j) := by
  classical
  let e := fun i j => linearPhaseChart (ξ i j) (hξ i j) (U i j) (hU i j)
  let KV : A.centers → Fin 3 → Compacts SmallModes.Base := fun i j =>
    ⟨(phaseEquiv (ξ i j) (hξ i j)) '' K i j,
      (hK i j).image (phaseEquiv (ξ i j) (hξ i j)).continuous⟩
  have htarget (i j) : (e i j).target ⊆ KV i j := image_mono (hUK i j)
  choose E hE he using fun (i : A.centers) (j : Fin 3) (m : ℕ) =>
    A.phaseChart_twoJet_bound i (linearPhaseChart_smooth (ξ i j) (hξ i j) (U i j) (hU i j)).2
      (KV i j) (e i j).open_target (htarget i j) m
  choose V hV hv using fun (i : A.centers) (m : ℕ) =>
    A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  choose V₀ hV₀ hv₀ using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i 2
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  choose a ha hall using fun i : A.centers => uniform_linear_perturbed_mean_family_all_profiles
    (P i) (hP i) (A.jetChartMap_smooth i hF) (Ω i) (U i) (K i) (hΩ i) (hU i) (hK i) (hUK i) (hKΩ i)
    (ξ i) (hξ i)
    (by simpa only [A.jetChartMap_plane] using hImm i)
    (by simpa only [A.jetChartMap_plane] using hgood i)
    (S i) (hS i) (hU₀ i) (K₀ i) (hU₀K i) (hSU₀ i) (φ i) (hφ i) (hphase i)
    (ψ i) (Q i) (hmargin i)
  have hL₀ (i) : 0 ≤ L * V₀ i := mul_nonneg (norm_nonneg _) (hV₀ i)
  obtain ⟨ρ₀,hρ₀,_,hρa⟩ := finite_positive_threshold
    (fun i : A.centers => a i / (1 + L * V₀ i))
    (fun i => div_pos (ha i) (by linarith [hL₀ i]))
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  let H : A.centers → Fin 3 → ℕ → ℝ := fun i j m => 1 + E i j m * Pinput m
  let Pjet : A.centers → ℕ → ℝ := fun i m => L * V i m * Pinput m
  have hH (i j m) : 1 ≤ H i j m :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hE i j m)) (hPinput m))
  have hPjet (i m) : 0 ≤ Pjet i m :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hV i m)) (hPinput m)
  choose p _ _ _ hdata using fun i => hall i (H i) (Pjet i) (hH i) (hPjet i)
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  have hsmall (i) : L * V₀ i * B < a i := by
    have hh := (lt_div_iff₀ (show 0 < 1 + L * V₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρa i))
    nlinarith
  have hlocalClose (i) : WeightedEstimates.WeightedBound univ 1 2 (L * V₀ i * B)
      ((A.jetChartMap i G ∘ planeCoordinateIsometry.symm) -
        (A.jetChartMap i F ∘ planeCoordinateIsometry.symm)) := by
    have hh := (hv₀ i (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hclose).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    simp only [ContinuousLinearEquiv.coe_coe] at hh
    change WeightedEstimates.WeightedBound univ 1 2 _
      (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hh
    have hsub : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
        (spaceCoordinates ∘ A.vectorPlaneRead i G) -
          (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
      rw [A.vectorPlaneRead_sub]
      funext x
      exact map_sub spaceCoordinates _ _
    rw [hsub] at hh
    simpa only [A.jetChartMap_plane,L,mul_assoc] using hh
  have hlocalJets (i j m) : WeightedEstimates.WeightedBound (e i j).target s m (H i j m)
      (realTwoJet ((A.jetChartMap i G ∘ planeCoordinateIsometry.symm) ∘ (e i j).symm)) := by
    have hh := he i j m G s (Pinput m) hs hs1 (hPinput m) hG (hp m)
    apply (show WeightedEstimates.WeightedBound (e i j).target s m (E i j m * Pinput m)
      (realTwoJet ((A.jetChartMap i G ∘ planeCoordinateIsometry.symm) ∘ (e i j).symm)) from
      by simpa only [A.jetChartMap_plane] using hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hprefix (i m j) (hj : j ≤ m+2) : WeightedEstimates.WeightedBound (U₀ i) 1 j
      (Pjet i m / (s : ℝ)^(j-2)) (A.jetChartMap i G) := by
    have hread := (hv i m G s (Pinput m) hs hs1 (hPinput m) hG (hp m) j (by omega)).linear
      uniqueDiffOn_univ zero_le_one (A.vectorPlaneRead_smooth i hG).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    have hcoordinate := weightedBound_comp_isometry planeCoordinateIsometry
      (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)) hread
    have heq : (spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ planeCoordinateIsometry =
        A.jetChartMap i G := by
      funext x
      have hx := congrFun (A.jetChartMap_plane i G) (planeCoordinateIsometry x)
      simpa only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hx.symm
    rw [heq] at hcoordinate
    have hjet : WeightedEstimates.WeightedBound univ 1 j
        (Pjet i m / (s : ℝ)^(j-2)) (A.jetChartMap i G) := by
      simpa only [Pjet,L,mul_div_assoc,mul_assoc] using hcoordinate
    exact hjet.restrict_open (hU₀ i)
  choose d hfit hmap hphase' hsupp he' hcut hform using fun i : A.centers =>
    hdata i (A.jetChartMap i G) (A.jetChartMap_smooth i hG) (L * V₀ i * B)
      (mul_nonneg (hL₀ i) hB) (hsmall i) (hlocalClose i) s hs hs1 (hlocalJets i)
      (hprefix i) τ ε r' hr hτ hτs hε hε1
  exact ⟨d,hfit,hmap,hphase',hsupp,he',hcut,hform⟩
theorem uniform_polynomial_atlas_phase_mean_data_all_profiles {n : A.centers → ℕ}
    (P : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hP : ∀ i k j, (P i k j).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (Ω U K : A.centers → Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ i j, IsOpen (Ω i j)) (hU : ∀ i j, IsOpen (U i j))
    (hK : ∀ i j, IsCompact (K i j))
    (hUK : ∀ i j, U i j ⊆ K i j) (hKΩ : ∀ i j, K i j ⊆ Ω i j)
    (hImm : ∀ i j x, x ∈ Ω i j → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ Ω i j →
      Good (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (hsupport : ∀ i j, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ U i j)
    (U₀ : A.centers → Set JetPolynomial.Base) (hU₀ : ∀ i, IsOpen (U₀ i))
    (K₀ : A.centers → Compacts JetPolynomial.Base)
    (hU₀K : ∀ i, U₀ i ⊆ K₀ i)
    (hSU₀ : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U₀ i)
    {r ρ R : ℝ} (reference : A.centers → SmallModes.Base → Tensor)
    (hmargin : ∀ i j x, x ∈ U i j →
      ρ + ‖(Q i).Q j‖*r ≤ (Q i).Q j (reference i x) ∧
      (Q i).Q j (reference i x) ≤ R - ‖(Q i).Q j‖*r)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Pinput : ℕ → ℝ), (∀ m, 0 ≤ Pinput m) →
    ∃ p : ∀ i : A.centers, Fin 3 → ChartedMeanProfile (P i),
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (Pinput m) G) →
        ∀ (τ ε r' : ℝ), r' ≤ r → 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
        ∃ d : ∀ i, ChartedMeanFamilyData (P i) ε τ s r' ρ R (reference i),
          (∀ i, (d i).Fits (p i)) ∧
          (∀ i, (d i).G = A.jetChartMap i G) ∧
          (∀ i, (d i).phase = fun j =>
            phaseLinear (w i j • (Q i).ξ j) ∘ planeCoordinateIsometry) ∧
          (∀ i, (d i).support = fun _ => A.chartWeightCompact i) ∧
          (∀ i j, coordinatePhase ((d i).phase j) = phaseLinear (w i j • (Q i).ξ j)) ∧
          (∀ i j x, x ∈ ((d i).solver j).e.source →
            ((d i).data j).cutoff (((d i).solver j).e x) = A.planeWeight i x / w i j) ∧
          (∀ i j x, x ∈ ((d i).solver j).e.source →
            ((d i).data j).form (((d i).solver j).e x) = (Q i).Q j) ∧
          (∀ i j, tsupport (A.planeWeight i) ⊆ ((d i).solver j).e.source) := by
  classical
  let ξ := fun i j => w i j • (Q i).ξ j
  have hξ (i j) : ξ i j ≠ 0 := smul_ne_zero (hw i j) ((Q i).nonzero j)
  let e := fun i j => linearPhaseChart (ξ i j) (hξ i j) (U i j) (hU i j)
  let φ : A.centers → Fin 3 → JetPolynomial.Base → ℝ :=
    fun i j => phaseLinear (ξ i j) ∘ planeCoordinateIsometry
  have hφ (i j) : ContDiff ℝ ∞ (φ i j) :=
    (phaseLinear (ξ i j)).contDiff.comp planeCoordinateIsometry.contDiff
  have hphase (i j) : coordinatePhase (φ i j) = phaseLinear (ξ i j) := by
    funext x
    change phaseLinear (ξ i j) (planeCoordinateIsometry (planeCoordinateIsometry.symm x)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  let ψ := fun i j => A.phaseWeightCutoff i (e i j)
    (linearPhaseChart_smooth (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
    (hsupport i j) (w i j)
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.uniform_polynomial_input_atlas_mean_data_all_profiles P hP F hF Ω U K hΩ hU hK hUK hKΩ
    ξ hξ hImm (fun i j x hx => good_smul (hw i j) (hgood i j x hx))
    (fun i _ => A.chartWeightCompact i) hsupport U₀ hU₀ K₀ hU₀K (fun i _ => hSU₀ i)
    φ hφ hphase ψ (fun i j => (Q i).Q j) reference hmargin
  refine ⟨ρ₀,hρ₀,?_⟩
  intro Pinput hPinput
  obtain ⟨p,hdata⟩ := hall Pinput hPinput
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  obtain ⟨d,hfit,hmap,hphases,hsupp,he,hcut,hform⟩ :=
    hdata G hG B hB hBρ hclose s hs hs1 hp τ ε r' hr hτ hτs hε hε1
  refine ⟨d,hfit,hmap,hphases,hsupp,?_,?_,?_,?_⟩
  · intro i j
    rw [hphases i]
    exact hphase i j
  · intro i j x hx
    have hx' : x ∈ (e i j).source := by simpa only [he i j] using hx
    calc
      ((d i).data j).cutoff (((d i).solver j).e x) = ψ i j (((d i).solver j).e x) :=
        hcut i j _
      _ = ψ i j (e i j x) := congrArg (ψ i j)
        (congrArg (fun e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base => e x) (he i j))
      _ = A.planeWeight i x / w i j := A.phaseWeightCutoff_apply i (e i j)
        (linearPhaseChart_smooth (ξ i j) (hξ i j) (U i j) (hU i j)).2.contDiffOn
        (hsupport i j) (w i j) hx'
  · intro i j x _
    rw [hform i j]
  · intro i j x hx
    have hx' : x ∈ (e i j).source :=
      A.planeWeight_support_chart i (e i j) (hsupport i j) hx
    simpa only [he i j] using hx'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance uniformPolynomialSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformPolynomialSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformPolynomialSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformPolynomialSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformPolynomialSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformPolynomialSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_polynomial_atlas_small_increment
    {n : A.centers → ℕ} {nq : ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (Ql : A.centers → Fin 3 → Fin nq → Expression)
    (hQl : ∀ i k l, (Ql i k l).SmoothCoeffs univ)
    (hquad : A.PolynomialQuadraticRepresentation Pol Ql)
    (hlin : A.PolynomialLinearRepresentation Pol Ql)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (Ω U K : A.centers → Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ i j, IsOpen (Ω i j)) (hU : ∀ i j, IsOpen (U i j))
    (hK : ∀ i j, IsCompact (K i j))
    (hUK : ∀ i j, U i j ⊆ K i j) (hKΩ : ∀ i j, K i j ⊆ Ω i j)
    (hImm : ∀ i j x, x ∈ Ω i j → Function.Injective
      (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ Ω i j →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (hsupport : ∀ i j, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ U i j)
    (U₀ : A.centers → Set JetPolynomial.Base) (hU₀ : ∀ i, IsOpen (U₀ i))
    (K₀ : A.centers → TopologicalSpace.Compacts JetPolynomial.Base)
    (hU₀K : ∀ i, U₀ i ⊆ K₀ i)
    (hSU₀ : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ U₀ i)
    {r₁ ρ R : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hmargin : ∀ i j x, x ∈ U i j →
      ρ + ‖(Q i).Q j‖*r₁ ≤ (Q i).Q j (A.tensorPlaneRead i reference x) ∧
      (Q i).Q j (A.tensorPlaneRead i reference x) ≤ R - ‖(Q i).Q j‖*r₁)
    (hImmQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    (Ωp : A.centers → Set JetPolynomial.Base) (hΩp : ∀ i, IsOpen (Ωp i))
    (KΩp : A.centers → TopologicalSpace.Compacts JetPolynomial.Base) (hΩpK : ∀ i, Ωp i ⊆ KΩp i)
    (hweight : ∀ i, (A.chartWeightCompact i : Set JetPolynomial.Base) ⊆ Ωp i)
    (houter : ∀ i : A.centers, (chart (i : M)) '' tsupport (A.outer i) ⊆ Ωp i)
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m)
    (hPF : ∀ m, A.ShiftedBound 2 m 1 (P m) F) (q : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 →
      τ/s+ε/τ^(max (Finset.univ.sup (fun i : A.centers => tensorLoss (Ql i)))
        (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))) ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s+ε/τ^(max (Finset.univ.sup (fun i : A.centers => tensorLoss (Ql i)))
            (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i)))))^(q+1)+δ^3/τ))
          (A.atlasPolynomialMetric Pol ε (G+X)-A.atlasPolynomialMetric Pol ε G-δ^2 • H)) := by
  classical
  obtain ⟨ρd,hρd,halldata⟩ := A.uniform_polynomial_atlas_phase_mean_data_all_profiles Ql hQl F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀
    (fun i => A.tensorPlaneRead i reference) hmargin
  obtain ⟨p,hdata⟩ := halldata P hP
  have hzero : A.WeightedBound 1 2 0 (F-F) := by
    simp only [sub_self]
    intro i
    have he : localize (i : M) (A.weight i) (0 : M → Space) =
        (fun _ : JetPolynomial.Base => (0 : Space)) := by
      funext x
      simp [localize]
    rw [he]
    exact weightedBound_zero (univ : Set JetPolynomial.Base) 1 2
  obtain ⟨d₀,_,_,hphase₀,_,hlinear₀,_,_,_⟩ := hdata F hF 0 le_rfl hρd hzero
    1 zero_lt_one le_rfl hPF 1 0 r₁ le_rfl zero_lt_one le_rfl le_rfl zero_le_one
  have hφ₀ : (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) =
      A.linearAtlasPhase Q w := by
    funext a
    unfold freeGlobalPhase linearAtlasPhase
    rw [hphase₀ a.1]
  have hgoodQ' : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase
          (fun a : A.centers × Fin 3 => A.freeGlobalPhase d₀ a.1 a.2) k l)) x) := by
    simpa only [hφ₀] using hgoodQ
  obtain ⟨r,D₀,hr,hD₀,hDr,hsmall⟩ := A.profiled_polynomial_atlas_small_increment Pol hPol Ql hQl hquad hlin
    F hF hr₁ hρ reference href p d₀ Q w hw hlinear₀ hImmQ hgoodQ' Ωp hΩp KΩp hΩpK hweight houter P hP q
  refine ⟨r,hr,?_⟩
  intro C hC
  obtain ⟨ρs,η₀,B,T,hρs,hη₀,hη₁,hB,hT,hstep⟩ := hsmall C hC
  refine ⟨min ρd ρs,η₀,B,T,lt_min hρd hρs,hη₀,hη₁,hB,hT,?_⟩
  intro G hG b hb hbr hclose s hs hs1 hp H hH hsym hnear hHC τ δ ε hτ hτs hε hε1 hη hδ hδτ
  have hrealize := hstep G hG b hb (hbr.trans_le (min_le_right _ _)) hclose
    s hs hs1 hp H hH hsym hnear hHC
  obtain ⟨d,hfit,hmap,hphase,hsupport',_,hcut,hform,hsup⟩ :=
    hdata G hG b hb (hbr.trans_le (min_le_left _ _)) hclose s hs hs1 hp τ ε (D₀*r) hDr hτ hτs hε hε1
  have hph (i) : (d i).phase = (d₀ i).phase := (hphase i).trans (hphase₀ i).symm
  have hK' (i j) : (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    rw [hsupport' i]
  exact hrealize τ δ ε hτ hτs hε hε1 hη hδ hδτ d hfit hph hmap hcut hform hsup hK'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance compactPolynomialSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance compactPolynomialSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance compactPolynomialSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance compactPolynomialSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance compactPolynomialSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance compactPolynomialSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem compact_geometry_polynomial_increment
    {n : A.centers → ℕ}
    (Pol : ∀ i : A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (Q : A.centers → PhaseBasis) (w : A.centers → Fin 3 → ℝ)
    (hw : ∀ i j, w i j ≠ 0)
    (hImm : ∀ i x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) x))
    (hgood : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) x) ((Q i).ξ j))
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (hpos : ∀ i j x, x ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) →
      0 < (Q i).Q j (A.tensorPlaneRead i reference x))
    (hgoodQ : ∀ k l x, x ∈ (modeSupport
      (A.quadraticOverlapCompact (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
        (fun a => isClosed_tsupport (A.weight a.1)) k l) : Set SmallModes.Base) →
      Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase (A.linearAtlasPhase Q w) k l)) x))
    : ∃ loss : ℕ, ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) →
    (∀ m, A.ShiftedBound 2 m 1 (P m) F) → ∀ q : ℕ,
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖A.tensorEncode H x - A.tensorEncode reference x‖ ≤ r/2) →
      (∀ m, A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 → τ/s+ε/τ^loss ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, A.TensorWeightedBound τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (A.atlasPolynomialMetric Pol ε (G+X)-A.atlasPolynomialMetric Pol ε G-δ^2 • H)) := by
  obtain ⟨Ql,hQl,hquad,hlin⟩ := A.full_linearized_representatives Pol hPol
  obtain ⟨Ωp,KΩp,hΩp,hΩpK,hweight,houter⟩ := A.exists_outer_domains
  refine ⟨max (Finset.univ.sup (fun i : A.centers => tensorLoss (Ql i)))
    (Finset.univ.sup (fun i : A.centers => tensorLoss (Pol i))),?_⟩
  intro P hP hPF q
  obtain ⟨d⟩ := A.exists_phaseMeanDomains F hF Q hImm hgood
    (fun i => A.tensorPlaneRead i reference)
    (fun i => (A.tensorPlaneRead_smooth i href).continuous) hpos
  apply A.uniform_polynomial_atlas_small_increment Pol hPol Ql hQl hquad hlin F hF Q w hw d.Ω d.U d.K
    d.openΩ d.openU d.compactK d.UK d.KΩ d.immersion d.good d.support
    d.U₀ d.openU₀ d.K₀ d.U₀K₀ d.supportU₀ d.r_pos d.ρ_pos reference href d.margin
    ?_ hgoodQ Ωp hΩp KΩp hΩpK hweight houter P hP hPF q
  intro k l x hx
  apply hImm k x
  exact Set.image_mono (A.quadraticOverlapCompact_subset
    (fun a : A.centers × Fin 3 => tsupport (A.weight a.1))
    (fun a => isClosed_tsupport (A.weight a.1)) k l) hx
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry WeightedEstimates FiniteMean
local instance metricPolynomialSmallFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance metricPolynomialSmallFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance metricPolynomialSmallDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance metricPolynomialSmallDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance metricPolynomialSmallSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance metricPolynomialSmallSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace MetricGoodPhaseData
variable {g : SmoothMetric M} {F : M → Space}
theorem polynomial_small_increment (d : MetricGoodPhaseData g F)
    {n : d.A.centers → ℕ}
    (Pol : ∀ i : d.A.centers, Fin 3 → Fin (n i) → Expression)
    (hPol : ∀ i k l, (Pol i k l).SmoothCoeffs univ)
    (hF : ContMDiff planeModel spaceModel ∞ F) :
    ∃ loss : ℕ, ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) →
    (∀ m, d.A.ShiftedBound 2 m 1 (P m) F) → ∀ q : ℕ,
    ∃ r : ℝ, 0 < r ∧ ∀ C : ℕ → ℝ, (∀ m, 1 ≤ C m) →
      ∃ (ρ₀ η₀ : ℝ) (B T : ℕ → ℝ), 0 < ρ₀ ∧ 0 < η₀ ∧ η₀ ≤ 1 ∧
        (∀ m, 0 ≤ B m) ∧ (∀ m, 0 ≤ T m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ b : ℝ,
        0 ≤ b → b < ρ₀ → d.A.WeightedBound 1 2 b (G-F) →
      ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, d.A.ShiftedBound 2 m s (P m) G) →
      ∀ (H : ∀ x : M, CovariantTwoTensor x),
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      (∀ x v v', H x v v' = H x v' v) →
      (∀ x, ‖d.A.tensorEncode H x - d.A.tensorEncode g.inner x‖ ≤ r/2) →
      (∀ m, d.A.TensorWeightedBound s m (C m) H) →
      ∀ τ δ ε : ℝ, 0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 → τ/s+ε/τ^loss ≤ η₀ → 0 < δ → δ ≤ τ →
      ∃ X : M → Space, ContMDiff planeModel spaceModel ∞ X ∧
        (∀ m, d.A.WeightedBound τ m (B m*(δ*τ)) X) ∧
        (∀ m, d.A.TensorWeightedBound τ m (T m*(δ*(τ/s+ε/τ^loss)^(q+1)+δ^3/τ))
          (d.A.atlasPolynomialMetric Pol ε (G+X)-d.A.atlasPolynomialMetric Pol ε G-δ^2 • H)) := by
  exact d.A.compact_geometry_polynomial_increment Pol hPol F hF d.Q d.w
    (fun i j => (d.weight_pos i j).ne') d.immersion d.pure_good g.inner
    g.contMDiff d.metric_positive d.quadratic_good
end MetricGoodPhaseData
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m14 : Prop := ∀ (e : OpenPartialHomeomorph OAI.ClosedSurfaceR4.SmallModes.Base OAI.ClosedSurfaceR4.SmallModes.Base), ContDiff ℝ ∞ (e : OAI.ClosedSurfaceR4.SmallModes.Base → OAI.ClosedSurfaceR4.SmallModes.Base) → ContDiff ℝ ∞ (e.symm : OAI.ClosedSurfaceR4.SmallModes.Base → OAI.ClosedSurfaceR4.SmallModes.Base) → ∀ {K : Set OAI.ClosedSurfaceR4.SmallModes.Base}, IsCompact K → K ⊆ e.source → ∃ D : ℝ, 0 < D ∧ ∀ (W V : OAI.ClosedSurfaceR4.RealModes.RField 4), ContDiff ℝ ∞ W → ContDiff ℝ ∞ V → (∀ x ∈ e.source, W x = V (e x)) → ∀ x ∈ K, Function.Injective ⇑(fderiv ℝ V (e x)) → ∀ c : ℝ, c < ‖OAI.ClosedSurfaceR4.RealModes.realSecondTensor V (e x)‖ → Function.Injective ⇑(fderiv ℝ W x) ∧ c / D < ‖OAI.ClosedSurfaceR4.RealModes.realSecondTensor W x‖
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m14
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → OAI.SM.m13 → OAI.SM.m14 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
