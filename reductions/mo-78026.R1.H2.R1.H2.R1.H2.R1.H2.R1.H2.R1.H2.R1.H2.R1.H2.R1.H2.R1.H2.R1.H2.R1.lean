import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set
namespace ClosedSurfaceR4.GeometryPreservation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace X]
theorem compact_crossing_normal_choice (sLo sHi K d T : ℝ)
    (hsLo : 0 < sLo) (hsHi : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ C : Set X, IsCompact C →
      ∀ A N₀ : X → ℝ, Continuous A → Continuous N₀ →
      (∀ x ∈ C, A x = 0 → H+2 < |N₀ x|) →
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x ∈ C,
      ∀ n m : E, ‖n‖ = 1 → ‖m‖ = 1 → inner ℝ m n = 0 →
      ∀ S D N L k t u : ℝ, sLo ≤ S → S ≤ sHi → -K ≤ k → |D| ≤ d →
      |t| ≤ T → |u| ≤ T → |N-N₀ x| < η → |z*L-A x| < η →
      let P := frameVector n m (slopePure S D N L k t)
      let Q := frameVector n m (slopePure S D N L k u)
      (0 < inner ℝ P n ∧ 0 < inner ℝ Q n) ∨
        (0 < inner ℝ P Q ∧ ∃ w : E,
          inner ℝ n w = 0 ∧ 0 < inner ℝ P w ∧ 0 < inner ℝ Q w) := by
  obtain ⟨H,hH,htransverse⟩ := uniform_crossing_threshold (E := E)
    sLo sHi K d T 0 hsLo hsHi hK hd hT le_rfl
  refine ⟨H,hH,?_⟩
  intro C hC A N₀ hA hN₀ hturn
  obtain ⟨B,hB⟩ := (hC.image hN₀.abs).bddAbove
  let B₀ := max 0 B+1
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hbound : ∀ x ∈ C, |N₀ x| ≤ max 0 B := fun x hx =>
    (hB (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  obtain ⟨J,hJ,hlong⟩ := longitudinal_normal_choice (E := E)
    sHi d B₀ T hsHi.le hd hB₀ hT
  obtain ⟨η₀,hη₀,halt⟩ := small_scale_turn_or_longitudinal hC hA hN₀ H J hJ.le hturn
  refine ⟨min 1 η₀,lt_min zero_lt_one hη₀,?_⟩
  intro z hz hzη x hx n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hN hL
  dsimp only
  have hNsmall : |N-N₀ x| < 1 := hN.trans_le (min_le_left _ _)
  have hNbound : |N| ≤ B₀ := by
    have hh := abs_sub_le N (N₀ x) 0
    simp only [sub_zero] at hh
    dsimp [B₀]
    linarith [hbound x hx]
  rcases halt z hz (hzη.trans_le (min_le_right _ _)) x hx N L hNsmall
      (hL.trans_le (min_le_right _ _)) with hlargeN | hlargeL
  · left
    rw [frameVector_inner_first hn hmn,frameVector_inner_first hn hmn]
    exact ⟨(htransverse n m hn hm hmn S D N L k t u hS hShi hk hD ht hu hlargeN).1,
      (htransverse n m hn hm hmn S D N L k u t hS hShi hk hD hu ht hlargeN).1⟩
  · right
    exact hlong n m hn hm hmn S D N L k t u (hsLo.trans_le hS) hShi hD hNbound ht hu hlargeL
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
theorem compact_actual_crossing_normal {F : RField 4} (hF : ContDiff ℝ ∞ F) (z : ℝ)
    {T V : Set Base} (hV : IsOpen V)
    (hreg : ∀ p ∈ T, realBoundaryProfile F z p ∈ regularBoundaryProfiles)
    (Y : κ → Base → Base) (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    (left right : ι → κ) (x : ι → Base) (hxinj : Function.Injective x)
    (hxT : ∀ i, x i ∈ T) (hxV : ∀ i, x i ∈ V)
    (C : κ → Set Base) (hC : ∀ k, IsClosed (C k))
    (honly : ∀ i k, x i ∈ C k → k = left i ∨ k = right i)
    (havoid : ∀ k p, p ∈ T → p ∈ C k →
      normalize (realSecondForm F (Y k p) (Y k p) p) ≠ -profilePreferred (realBoundaryProfile F z p))
    (hchoice : ∀ i,
      (0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          profilePreferred (realBoundaryProfile F z (x i)) ∧
       0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ
          profilePreferred (realBoundaryProfile F z (x i))) ∨
      (0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ
          realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ∧
        ∃ w : Vec, profilePreferred (realBoundaryProfile F z (x i)) ⬝ᵥ w = 0 ∧
          0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ w ∧
          0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ w)) :
    ∃ U : Set Base, IsOpen U ∧ T ⊆ U ∧ ∃ g : Base → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ p ∈ U, g p ⬝ᵥ g p = 1) ∧
      (∀ p ∈ U, ∀ v : Base, coordDeriv v F p ⬝ᵥ g p = 0) ∧
      (∀ p ∈ U, p ∉ V → g p = profilePreferred (realBoundaryProfile F z p)) ∧
      (∀ k p, p ∈ T → p ∈ C k → g p ≠ -normalize (realSecondForm F (Y k p) (Y k p) p)) ∧
      ∀ i, 0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i) ∧
        0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i) := by
  let U := realBoundaryProfile F z ⁻¹' regularBoundaryProfiles
  have hU : IsOpen U := isOpen_regularBoundaryProfiles.preimage (realBoundaryProfile_smooth hF z).continuous
  have hTU : T ⊆ U := hreg
  obtain ⟨g,hg,hunit,hnormal,hout,havoid',hpos⟩ := actual_finite_crossing_normal hF z hV
    (fun _ hp => hp) Y (fun k => (hY k).contDiffOn) left right x hxinj
    (fun i => hTU (hxT i)) hxV C hC honly hchoice hU
  refine ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,?_,hpos⟩
  intro k p hpT hpC
  apply havoid' k p (hTU hpT) hpC
  intro hbad
  apply havoid k p hpT hpC
  rw [hbad,neg_neg]
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
namespace SecondFormFrame
variable {F : RField 4} {p : Base} {k : ℝ} (d : SecondFormFrame F p k)
theorem actual_crossing_path (hF : ContDiff ℝ ∞ F) (t u : ℝ)
    (hchoice :
      (0 < inner ℝ (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopePure d.S d.D d.N d.L k t)) (spaceCoordinates.symm d.n) ∧
       0 < inner ℝ (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopePure d.S d.D d.N d.L k u)) (spaceCoordinates.symm d.n)) ∨
      (0 < inner ℝ (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopePure d.S d.D d.N d.L k t))
        (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
        (slopePure d.S d.D d.N d.L k u)) ∧
       ∃ w : Space, inner ℝ (spaceCoordinates.symm d.n) w = 0 ∧
        0 < inner ℝ (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
          (slopePure d.S d.D d.N d.L k t)) w ∧
        0 < inner ℝ (frameVector (spaceCoordinates.symm d.n) (spaceCoordinates.symm d.m)
          (slopePure d.S d.D d.N d.L k u)) w)) :
    ∃ γ : ℝ → Vec, ContDiffOn ℝ ∞ γ (Icc (0 : ℝ) 1) ∧ γ 0 = d.n ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        γ s ⬝ᵥ γ s = 1 ∧
        γ s ≠ -normalize (realSecondForm F (1,t) (1,t) p) ∧
        γ s ≠ -normalize (realSecondForm F (1,u) (1,u) p) ∧
        coordDeriv dx F p ⬝ᵥ γ s = 0 ∧ coordDeriv dy F p ⬝ᵥ γ s = 0) ∧
      0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ γ 1 ∧
      0 < realSecondForm F (1,u) (1,u) p ⬝ᵥ γ 1 := by
  rw [← d.slope_space_components hF t,← d.slope_space_components hF u] at hchoice
  have hraw :
      (0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ d.n ∧
       0 < realSecondForm F (1,u) (1,u) p ⬝ᵥ d.n) ∨
      (0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ realSecondForm F (1,u) (1,u) p ∧
       ∃ w : Vec, d.n ⬝ᵥ w = 0 ∧
        0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ w ∧
        0 < realSecondForm F (1,u) (1,u) p ⬝ᵥ w) := by
    rcases hchoice with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
    · left
      simpa only [spaceCoordinates_symm_inner] using hpos
    · right
      refine ⟨by simpa only [spaceCoordinates_symm_inner] using hpq,spaceCoordinates w,?_,?_,?_⟩
      · simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hnw
      · simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hpw
      · simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hqw
  obtain ⟨γ,hγ,hzero,hunit,hend⟩ := admissible_crossing_path d.unit_n hraw
  refine ⟨γ,hγ,hzero,?_,hend⟩
  intro s hs
  obtain ⟨hu,hp,hq,hperp⟩ := hunit s hs
  have htangent (v : Base) (hv : coordDeriv v F p ⬝ᵥ d.n = 0)
      (hvm : coordDeriv v F p ⬝ᵥ d.m = 0) : coordDeriv v F p ⬝ᵥ γ s = 0 := by
    apply hperp _ hv
    rw [d.pure_components hF]
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hv,hvm,mul_zero,add_zero]
  exact ⟨hu,hp,hq,htangent dx d.tangent_n.1 d.tangent_m.1,
    htangent dy d.tangent_n.2 d.tangent_m.2⟩
end SecondFormFrame
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
lemma profileCoefficient_sub_le (H J : BoundaryProfile) (i : Fin 4) :
    |profileCoefficients H i-profileCoefficients J i| ≤
      ‖profileGeometry H-profileGeometry J‖ := by
  have h := (norm_le_pi_norm ((profileGeometry H-profileGeometry J).2) i).trans
    (norm_snd_le (profileGeometry H-profileGeometry J))
  simpa only [profileGeometry,Prod.snd_sub,Pi.sub_apply,Real.norm_eq_abs] using h
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem compact_actual_profile_crossings (sLo sHi K d T : ℝ)
    (hsLo : 0 < sLo) (hsHi : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ J : X → BoundaryProfile, Continuous J →
      (∀ x, J x ∈ regularBoundaryProfiles) →
      (∀ x, sLo ≤ profileCoefficients (J x) 0) →
      (∀ x, profileCoefficients (J x) 0 ≤ sHi) →
      (∀ x, |profileCoefficients (J x) 1| ≤ d) →
      (∀ x, profileCoefficients (J x) 3 = 0 → H+2 < |profileCoefficients (J x) 2|) →
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x : X,
      ∀ F : RField 4, ContDiff ℝ ∞ F → ∀ p : Base,
      ‖realBoundaryProfile F z p-J x‖ < η →
      ∀ κ : ℝ,
      coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p =
        κ*gramDet (coordDeriv dx F p) (coordDeriv dy F p) →
      -K ≤ coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p →
      ∀ t u : ℝ, |t| ≤ T → |u| ≤ T →
        0 < orderedCrossing F (1,t) (1,u) p κ ∧
        0 < orderedCrossing F (1,u) (1,t) p κ := by
  obtain ⟨H,hH,hcross⟩ := compact_crossing_preservation (E := Space) (X := X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc : Continuous (fun x => profileCoefficients (J x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (contDiffAt_profileCoefficients (hreg x)).continuousAt.comp hJ.continuousAt
  let A : X → ℝ := fun x => profileCoefficients (J x) 3
  let N₀ : X → ℝ := fun x => profileCoefficients (J x) 2
  have hA : Continuous A := (continuous_apply 3).comp hc
  have hN₀ : Continuous N₀ := (continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩ := hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx => hturn x hx)
  let ε := min 1 (min (sLo/2) η₀)
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩ := compact_boundary_profile_stability
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror κ hk hcurv t u ht hu
  obtain ⟨hactual,hnear⟩ := hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (realBoundaryProfile F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩ := exists_profile_secondFormFrame hF z p hactual
  have hdiff (j : Fin 4) :
      |(![f.S,f.D,f.N,z*f.L] j)-profileCoefficients (J x) j| < ε := by
    rw [← hcoef]
    exact (profileCoefficient_sub_le _ _ j).trans_lt hnear
  have hS : |f.S-profileCoefficients (J x) 0| < ε := by simpa using hdiff 0
  have hD' : |f.D-profileCoefficients (J x) 1| < ε := by simpa using hdiff 1
  have hN : |f.N-N₀ x| < η₀ := by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL : |z*f.L-A x| < η₀ := by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone : ε ≤ 1 := min_le_left _ _
  have hεS : ε ≤ sLo/2 := (min_le_right 1 _).trans (min_le_left _ _)
  have hsmin : sLo/2 ≤ f.S := by
    have hh := (abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax : f.S ≤ sHi+1 := by
    have hh := (abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound : |f.D| ≤ d+1 := by
    have hh := abs_sub_le f.D (profileCoefficients (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn : inner ℝ (spaceCoordinates.symm f.m) (spaceCoordinates.symm f.n) = 0 := by
    rw [spaceCoordinates_symm_inner,dotProduct_comm]
    exact f.orthogonal
  have hh := hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (spaceCoordinates.symm f.n) (spaceCoordinates.symm f.m)
    (spaceCoordinates_norm_unit f.unit_n) (spaceCoordinates_norm_unit f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [f.orderedCrossing_eq hF κ t u hk,f.orderedCrossing_eq hF κ u t hk]
  exact hh
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
theorem compact_actual_profile_crossing_choice (sLo sHi K d T : ℝ)
    (hsLo : 0 < sLo) (hsHi : 0 < sHi) (hK : 0 ≤ K) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    ∃ H : ℝ, 0 < H ∧ ∀ J : X → BoundaryProfile, Continuous J →
      (∀ x, J x ∈ regularBoundaryProfiles) →
      (∀ x, sLo ≤ profileCoefficients (J x) 0) →
      (∀ x, profileCoefficients (J x) 0 ≤ sHi) →
      (∀ x, |profileCoefficients (J x) 1| ≤ d) →
      (∀ x, profileCoefficients (J x) 3 = 0 → H+2 < |profileCoefficients (J x) 2|) →
      ∃ η : ℝ, 0 < η ∧ ∀ z : ℝ, 0 < z → z < η → ∀ x : X,
      ∀ F : RField 4, ContDiff ℝ ∞ F → ∀ p : Base,
      ‖realBoundaryProfile F z p-J x‖ < η →
      -K ≤ coordinateGauss (realMetric F dx dx) (realMetric F dx dy) (realMetric F dy dy) p →
      ∀ t u : ℝ, |t| ≤ T → |u| ≤ T →
        (0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ profilePreferred (realBoundaryProfile F z p) ∧
         0 < realSecondForm F (1,u) (1,u) p ⬝ᵥ profilePreferred (realBoundaryProfile F z p)) ∨
        (0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ realSecondForm F (1,u) (1,u) p ∧
          ∃ w : Vec, profilePreferred (realBoundaryProfile F z p) ⬝ᵥ w = 0 ∧
            0 < realSecondForm F (1,t) (1,t) p ⬝ᵥ w ∧
            0 < realSecondForm F (1,u) (1,u) p ⬝ᵥ w) := by
  obtain ⟨H,hH,hcross⟩ := compact_crossing_normal_choice (E := Space) (X := X)
    (sLo/2) (sHi+1) K (d+1) T (half_pos hsLo) (by linarith) hK (by linarith) hT
  refine ⟨H,hH,?_⟩
  intro J hJ hreg hlo hhi hD hturn
  have hc : Continuous (fun x => profileCoefficients (J x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (contDiffAt_profileCoefficients (hreg x)).continuousAt.comp hJ.continuousAt
  let A : X → ℝ := fun x => profileCoefficients (J x) 3
  let N₀ : X → ℝ := fun x => profileCoefficients (J x) 2
  have hA : Continuous A := (continuous_apply 3).comp hc
  have hN₀ : Continuous N₀ := (continuous_apply 2).comp hc
  obtain ⟨η₀,hη₀,hpreserve⟩ := hcross univ isCompact_univ A N₀ hA hN₀
    (fun x _ hx => hturn x hx)
  let ε := min 1 (min (sLo/2) η₀)
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hsLo) hη₀)
  obtain ⟨δ,hδ,hprofile⟩ := compact_boundary_profile_stability
    (isCompact_univ.image hJ) (by rintro _ ⟨x,_,rfl⟩; exact hreg x) ε hε
  refine ⟨min δ η₀,lt_min hδ hη₀,?_⟩
  intro z hz hzη x F hF p herror hcurv t u ht hu
  obtain ⟨hactual,hnear⟩ := hprofile (J x) (mem_image_of_mem J (mem_univ x))
    (realBoundaryProfile F z p) (herror.trans_le (min_le_left _ _))
  obtain ⟨f,hn,hm,hcoef⟩ := exists_profile_secondFormFrame hF z p hactual
  have hdiff (j : Fin 4) :
      |(![f.S,f.D,f.N,z*f.L] j)-profileCoefficients (J x) j| < ε := by
    rw [← hcoef]
    exact (profileCoefficient_sub_le _ _ j).trans_lt hnear
  have hS : |f.S-profileCoefficients (J x) 0| < ε := by simpa using hdiff 0
  have hD' : |f.D-profileCoefficients (J x) 1| < ε := by simpa using hdiff 1
  have hN : |f.N-N₀ x| < η₀ := by
    exact (show |f.N-N₀ x| < ε by simpa [N₀] using hdiff 2).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hL : |z*f.L-A x| < η₀ := by
    exact (show |z*f.L-A x| < ε by simpa [A] using hdiff 3).trans_le
      ((min_le_right 1 _).trans (min_le_right _ _))
  have hεone : ε ≤ 1 := min_le_left _ _
  have hεS : ε ≤ sLo/2 := (min_le_right 1 _).trans (min_le_left _ _)
  have hsmin : sLo/2 ≤ f.S := by
    have hh := (abs_lt.mp hS).1
    linarith [hlo x]
  have hsmax : f.S ≤ sHi+1 := by
    have hh := (abs_lt.mp hS).2
    linarith [hhi x]
  have hdbound : |f.D| ≤ d+1 := by
    have hh := abs_sub_le f.D (profileCoefficients (J x) 1) 0
    simp only [sub_zero] at hh
    linarith [hD x]
  have hmn : inner ℝ (spaceCoordinates.symm f.m) (spaceCoordinates.symm f.n) = 0 := by
    rw [spaceCoordinates_symm_inner,dotProduct_comm]
    exact f.orthogonal
  have hh := hpreserve z hz (hzη.trans_le (min_le_right _ _)) x (mem_univ x)
    (spaceCoordinates.symm f.n) (spaceCoordinates.symm f.m)
    (spaceCoordinates_norm_unit f.unit_n) (spaceCoordinates_norm_unit f.unit_m) hmn
    f.S f.D f.N f.L _ t u hsmin hsmax hcurv hdbound ht hu hN hL
  rw [← f.slope_space_components hF t,← f.slope_space_components hF u] at hh
  rcases hh with hpos | ⟨hpq,w,hnw,hpw,hqw⟩
  · left
    simpa only [spaceCoordinates_symm_inner,hn] using hpos
  · right
    refine ⟨by simpa only [spaceCoordinates_symm_inner] using hpq,spaceCoordinates w,?_,?_,?_⟩
    · rw [← hn]
      simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hnw
    · simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hpw
    · simpa only [← spaceCoordinates_symm_inner,ContinuousLinearEquiv.symm_apply_apply] using hqw
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
lemma crossing_choice_scale {n p q : Vec} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hchoice : (0 < p ⬝ᵥ n ∧ 0 < q ⬝ᵥ n) ∨
      (0 < p ⬝ᵥ q ∧ ∃ w : Vec, n ⬝ᵥ w = 0 ∧ 0 < p ⬝ᵥ w ∧ 0 < q ⬝ᵥ w)) :
    (0 < (r • p) ⬝ᵥ n ∧ 0 < (s • q) ⬝ᵥ n) ∨
      (0 < (r • p) ⬝ᵥ (s • q) ∧ ∃ w : Vec, n ⬝ᵥ w = 0 ∧
        0 < (r • p) ⬝ᵥ w ∧ 0 < (s • q) ⬝ᵥ w) := by
  rcases hchoice with ⟨hp,hq⟩ | ⟨hpq,w,hnw,hpw,hqw⟩
  · left
    simpa only [smul_dotProduct,smul_eq_mul] using And.intro (mul_pos hr hp) (mul_pos hs hq)
  · right
    refine ⟨?_,w,hnw,?_,?_⟩
    · simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc] using mul_pos hs (mul_pos hr hpq)
    · simpa only [smul_dotProduct,smul_eq_mul] using mul_pos hr hpw
    · simpa only [smul_dotProduct,smul_eq_mul] using mul_pos hs hqw
lemma realSecondForm_smul_self {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (r : ℝ) (v p : Base) :
    realSecondForm F (r • v) (r • v) p = r^2 • realSecondForm F v v p := by
  rw [realSecondForm_quadratic hF,PhaseGeometry.secondQuadratic_smul,
    ← realSecondForm_quadratic hF]
lemma realSecondForm_firstSlope {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (b c : ℝ) (p : Base) (hb : b ≠ 0) :
    realSecondForm F (b,c) (b,c) p = b^2 • realSecondForm F (1,c/b) (1,c/b) p := by
  have hv : (b,c) = b • ((1,c/b) : Base) := by
    apply Prod.ext
    · simp
    · change c = b*(c/b)
      field_simp
  rw [hv,realSecondForm_smul_self hF]
lemma crossing_choice_firstSlope {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (p : Base) (n : Vec) (v w : Base) (hv : v.1 ≠ 0) (hw : w.1 ≠ 0)
    (hchoice :
      (0 < realSecondForm F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ n ∧
       0 < realSecondForm F (1,w.2/w.1) (1,w.2/w.1) p ⬝ᵥ n) ∨
      (0 < realSecondForm F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ
        realSecondForm F (1,w.2/w.1) (1,w.2/w.1) p ∧
       ∃ a : Vec, n ⬝ᵥ a = 0 ∧
        0 < realSecondForm F (1,v.2/v.1) (1,v.2/v.1) p ⬝ᵥ a ∧
        0 < realSecondForm F (1,w.2/w.1) (1,w.2/w.1) p ⬝ᵥ a)) :
    (0 < realSecondForm F v v p ⬝ᵥ n ∧ 0 < realSecondForm F w w p ⬝ᵥ n) ∨
      (0 < realSecondForm F v v p ⬝ᵥ realSecondForm F w w p ∧
       ∃ a : Vec, n ⬝ᵥ a = 0 ∧
        0 < realSecondForm F v v p ⬝ᵥ a ∧ 0 < realSecondForm F w w p ⬝ᵥ a) := by
  have h := crossing_choice_scale (sq_pos_of_ne_zero hv) (sq_pos_of_ne_zero hw) hchoice
  rw [← realSecondForm_firstSlope hF v.1 v.2 p hv,
    ← realSecondForm_firstSlope hF w.1 w.2 p hw] at h
  exact h
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
lemma normalize_pos_smul (v : Vec) {c : ℝ} (hc : 0 < c) :
    VelocityFrame.normalize (c • v) = VelocityFrame.normalize v := by
  have hs : Real.sqrt ((c • v) ⬝ᵥ (c • v)) = c*Real.sqrt (v ⬝ᵥ v) := by
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]
  simp only [VelocityFrame.normalize,hs,mul_inv_rev,smul_smul]
  congr 1
  field_simp
lemma realSecondForm_smul_directions {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (r s : ℝ) (v w p : Base) :
    realSecondForm F (r • v) (s • w) p = (r*s) • realSecondForm F v w p := by
  rw [realSecondForm_bilinear hF,realSecondForm_bilinear hF]
  ext j
  simp [realSecondTensor]
  ring
lemma gramDet_smul_directions (X Y : Vec) (r s : ℝ) :
    NormalFrame.gramDet (r • X) (s • Y) = r^2*s^2*NormalFrame.gramDet X Y := by
  simp only [NormalFrame.gramDet,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring
lemma orderedCrossing_smul_directions {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {r s : ℝ} (hr : r ≠ 0) (v w p : Base) (κ : ℝ) :
    orderedCrossing F (r • v) (s • w) p κ = r^2*s^2*orderedCrossing F v w p κ := by
  have hd (t : ℝ) (u : Base) : coordDeriv (t • u) F p = t • coordDeriv u F p := by
    simp [coordDeriv]
  simp only [orderedCrossing,realSecondForm_smul_directions hF,
    show r*r=r^2 by ring,normalize_pos_smul _ (sq_pos_of_ne_zero hr),
    hd,gramDet_smul_directions,smul_dotProduct,smul_eq_mul]
  ring
lemma orderedCrossing_firstSlope {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (v w p : Base) (κ : ℝ) (hv : v.1 ≠ 0) (hw : w.1 ≠ 0) :
    orderedCrossing F v w p κ = v.1^2*w.1^2*
      orderedCrossing F (1,v.2/v.1) (1,w.2/w.1) p κ := by
  have hh (u : Base) (hu : u.1 ≠ 0) : u.1 • ((1,u.2/u.1) : Base) = u := by
    apply Prod.ext
    · simp
    · change u.1*(u.2/u.1)=u.2
      field_simp
  convert orderedCrossing_smul_directions hF hv ((1,v.2/v.1) : Base)
    ((1,w.2/w.1) : Base) p κ (s := w.1) using 1
  rw [hh v hv,hh w hw]
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.GeometryPreservation
open SmallModes RealModes NormalFrame VelocityFrame
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
theorem compact_slope_crossing_normal {F : RField 4} (hF : ContDiff ℝ ∞ F) (z : ℝ)
    {T V : Set Base} (hV : IsOpen V)
    (hreg : ∀ p ∈ T, realBoundaryProfile F z p ∈ regularBoundaryProfiles)
    (Y : κ → Base → Base) (hY : ∀ k, ContDiff ℝ ∞ (Y k))
    (left right : ι → κ) (x : ι → Base) (hxinj : Function.Injective x)
    (hxT : ∀ i, x i ∈ T) (hxV : ∀ i, x i ∈ V)
    (C : κ → Set Base) (hC : ∀ k, IsClosed (C k))
    (honly : ∀ i k, x i ∈ C k → k = left i ∨ k = right i)
    (havoid : ∀ k p, p ∈ T → p ∈ C k →
      normalize (realSecondForm F (Y k p) (Y k p) p) ≠ -profilePreferred (realBoundaryProfile F z p))
    (hv : ∀ i, (Y (left i) (x i)).1 ≠ 0 ∧ (Y (right i) (x i)).1 ≠ 0)
    (d : ℝ) (hd : ∀ i, |(Y (left i) (x i)).2/(Y (left i) (x i)).1| ≤ d ∧
      |(Y (right i) (x i)).2/(Y (right i) (x i)).1| ≤ d)
    (curv : Base → ℝ)
    (hcross : ∀ i, ∀ r s : ℝ, |r| ≤ d → |s| ≤ d →
      0 < orderedCrossing F (1,r) (1,s) (x i) (curv (x i)) ∧
      0 < orderedCrossing F (1,s) (1,r) (x i) (curv (x i)) ∧
      ((0 < realSecondForm F (1,r) (1,r) (x i) ⬝ᵥ profilePreferred (realBoundaryProfile F z (x i)) ∧
        0 < realSecondForm F (1,s) (1,s) (x i) ⬝ᵥ profilePreferred (realBoundaryProfile F z (x i))) ∨
       (0 < realSecondForm F (1,r) (1,r) (x i) ⬝ᵥ realSecondForm F (1,s) (1,s) (x i) ∧
        ∃ w : Vec, profilePreferred (realBoundaryProfile F z (x i)) ⬝ᵥ w = 0 ∧
          0 < realSecondForm F (1,r) (1,r) (x i) ⬝ᵥ w ∧
          0 < realSecondForm F (1,s) (1,s) (x i) ⬝ᵥ w))) :
    ∃ U : Set Base, IsOpen U ∧ T ⊆ U ∧ ∃ g : Base → Vec, ContDiffOn ℝ ∞ g U ∧
      (∀ p ∈ U, g p ⬝ᵥ g p = 1) ∧
      (∀ p ∈ U, ∀ v : Base, coordDeriv v F p ⬝ᵥ g p = 0) ∧
      (∀ p ∈ U, p ∉ V → g p = profilePreferred (realBoundaryProfile F z p)) ∧
      (∀ k p, p ∈ T → p ∈ C k → g p ≠ -normalize (realSecondForm F (Y k p) (Y k p) p)) ∧
      ∀ i,
        0 < orderedCrossing F (Y (left i) (x i)) (Y (right i) (x i)) (x i) (curv (x i)) ∧
        0 < orderedCrossing F (Y (right i) (x i)) (Y (left i) (x i)) (x i) (curv (x i)) ∧
        0 < realSecondForm F (Y (left i) (x i)) (Y (left i) (x i)) (x i) ⬝ᵥ g (x i) ∧
        0 < realSecondForm F (Y (right i) (x i)) (Y (right i) (x i)) (x i) ⬝ᵥ g (x i) := by
  have hdata (i : ι) := hcross i _ _ (hd i).1 (hd i).2
  obtain ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,havoid',hpos⟩ := compact_actual_crossing_normal
    hF z hV hreg Y hY left right x hxinj hxT hxV C hC honly havoid
    (fun i => crossing_choice_firstSlope hF (x i) (profilePreferred (realBoundaryProfile F z (x i)))
      _ _ (hv i).1 (hv i).2 (hdata i).2.2)
  refine ⟨U,hU,hTU,g,hg,hunit,hnormal,hout,havoid',?_⟩
  intro i
  have hp := mul_pos (sq_pos_of_ne_zero (hv i).1) (sq_pos_of_ne_zero (hv i).2)
  refine ⟨?_,?_,(hpos i).1,(hpos i).2⟩
  · rw [orderedCrossing_firstSlope hF _ _ _ _ (hv i).1 (hv i).2]
    exact mul_pos hp (hdata i).1
  · rw [orderedCrossing_firstSlope hF _ _ _ _ (hv i).2 (hv i).1]
    exact mul_pos (by simpa [mul_comm] using hp) (hdata i).2.1
end ClosedSurfaceR4.GeometryPreservation
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.FiniteMean
open WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem finite_substitution_at {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} (hs : 0 ≤ s) {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1)
    {L : ℕ} {T : ℝ → (E → F) → E → F} {B K : ℕ → ℝ → ℝ}
    (hT : MeanBounds U s reference r1 L T B K)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiffOn ℝ ∞ H U)
    (hH0 : ∀ p ∈ U, ‖H p-reference p‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) (D : ℝ)
    (hbD : ∀ j ≤ n, B 0 (sizeBound L C B j L) ≤ D)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηD : r0+η*D < r1) :
    ∀ j ≤ n, ContDiffOn ℝ ∞ (trial H T η j) U ∧
      InTrialBall U reference r1 (trial H T η j) ∧
      (∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j)) ∧
      (∀ m, WeightedBound U s m (differenceBound L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)) := by
  have hstates : ∀ j ≤ n + 1,
      ContDiffOn ℝ ∞ (trial H T η j) U ∧ InTrialBall U reference r1 (trial H T η j) ∧
      ∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨hH, fun p hp => (hH0 p hp).trans_lt hgap, hbH⟩
    | succ j ih =>
      intro hj
      obtain ⟨hjS, hjBall, hjB⟩ := ih (by omega)
      have hTS := hT.smooth η hη hη1 _ hjS hjBall
      have hVal (m : ℕ) := hT.value η hη hη1 m (sizeBound L C B j (m + L))
        (trial H T η j) (sizeBound_ge_one hC hT.B_pos _ _) hjS hjBall (hjB (m + L))
      refine ⟨hH.sub hTS, ?_, ?_⟩
      · intro p hp
        calc
          ‖trial H T η (j + 1) p - reference p‖ =
              ‖(H p - reference p) - T η (trial H T η j) p‖ := by
            congr 1
            dsimp [trial]
            abel
          _ ≤ ‖H p - reference p‖ + ‖T η (trial H T η j) p‖ := norm_sub_le _ _
          _ ≤ r0 + η * D := by
            apply add_le_add (hH0 p hp)
            exact ((hVal 0).norm_le hp).trans (mul_le_mul_of_nonneg_left (by simpa using hbD j (by omega)) hη.le)
          _ < r1 := hηD
      · intro m
        have hh := (hbH m).sub hU hs hH hTS (hVal m)
        apply hh.mono_const
        dsimp only [sizeBound]
        have hp : 0 ≤ B m (sizeBound L C B j (m + L)) :=
          le_trans zero_le_one (hT.B_pos m _ (sizeBound_ge_one hC hT.B_pos j (m + L)))
        nlinarith
  have hdiff : ∀ j ≤ n, ∀ m,
      WeightedBound U s m (differenceBound L C B K j m * η ^ (j + 1))
        (trial H T η (j + 1) - trial H T η j) := by
    intro j
    induction j with
    | zero =>
      intro hj m
      have hBall : InTrialBall U reference r1 H := fun p hp => (hH0 p hp).trans_lt hgap
      have hTS := hT.smooth η hη hη1 H hH hBall
      have hh := (hT.value η hη hη1 m (C (m + L)) H (hC _) hH hBall (hbH _)).neg hU hTS
      have he : trial H T η (0 + 1) - trial H T η 0 = -(T η H) := by
        funext p; simp only [trial, Pi.sub_apply, Pi.neg_apply]; abel
      rw [he]
      have hh' : WeightedBound U s m (η * B m (C (m + L))) (-(T η H)) :=
        hh.congr (by intro p hp; rfl)
      convert hh' using 1
      try rfl
      dsimp only [differenceBound]
      simp only [Nat.zero_add, pow_one]
      ring
    | succ j ih =>
      intro hj m
      obtain ⟨hf, hfBall, hbf⟩ := hstates (j + 1) (by omega)
      obtain ⟨hg, hgBall, hbg⟩ := hstates j (by omega)
      let C' := max (sizeBound L C B (j + 1) (m + L)) (sizeBound L C B j (m + L))
      have hC' : 1 ≤ C' := (sizeBound_ge_one hC hT.B_pos _ _).trans (le_max_left _ _)
      have hD' : 0 ≤ differenceBound L C B K j (m + L) * η ^ (j + 1) :=
        mul_nonneg (differenceBound_nonneg hC hT.B_pos hT.K_pos _ _) (pow_nonneg hη.le _)
      have hh := hT.difference η hη hη1 m C' _ _ _ hC' hD' hf hg hfBall hgBall
        ((hbf (m + L)).mono_const (le_max_left _ _))
        ((hbg (m + L)).mono_const (le_max_right _ _)) (ih (by omega) (m + L))
      have hTF := hT.smooth η hη hη1 _ hf hfBall
      have hTG := hT.smooth η hη hη1 _ hg hgBall
      have hn := hh.neg hU (hTF.sub hTG)
      rw [show j + 1 + 1 = j + 2 by omega, trial_difference]
      have hn' : WeightedBound U s m
          (K m C' * η * (differenceBound L C B K j (m + L) * η ^ (j + 1)))
          (-(T η (trial H T η (j + 1)) - T η (trial H T η j))) :=
        hn.congr (fun _ _ => rfl)
      convert hn' using 1
      dsimp only [differenceBound, C']
      rw [pow_succ]
      ring
  intro j hj
  obtain ⟨hjS, hjBall, hjB⟩ := hstates j (by omega)
  refine ⟨hjS, hjBall, hjB, ?_⟩
  intro m
  rw [trial_residual]
  have hnext := (hstates (j + 1) (by omega)).1
  exact (hdiff j hj m).neg hU (hnext.sub hjS)
theorem finite_substitution_with_threshold {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} (hs : 0 ≤ s) {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1)
    {L : ℕ} {T : ℝ → (E → F) → E → F} {B K : ℕ → ℝ → ℝ}
    (hT : MeanBounds U s reference r1 L T B K)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiffOn ℝ ∞ H U)
    (hH0 : ∀ p ∈ U, ‖H p-reference p‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) {D : ℝ} (hD : 0 < D)
    (hbD : ∀ j ≤ n, B 0 (sizeBound L C B j L) ≤ D) :
    0 < min 1 ((r1-r0)/(2*D)) ∧
    ∀ η : ℝ, 0 < η → η ≤ min 1 ((r1-r0)/(2*D)) →
    ∀ j ≤ n, ContDiffOn ℝ ∞ (trial H T η j) U ∧
      InTrialBall U reference r1 (trial H T η j) ∧
      (∀ m, WeightedBound U s m (sizeBound L C B j m) (trial H T η j)) ∧
      (∀ m, WeightedBound U s m (differenceBound L C B K j m*η^(j+1))
        (trial H T η j+T η (trial H T η j)-H)) := by
  refine ⟨lt_min zero_lt_one (div_pos (sub_pos.mpr hgap) (by positivity)),?_⟩
  intro η hη hsmall
  have hη1 : η ≤ 1 := hsmall.trans (min_le_left _ _)
  have hηD : r0+η*D < r1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*D)).mp
      (hsmall.trans (min_le_right _ _))
    nlinarith
  exact finite_substitution_at hU hs hgap hT hC hH hH0 hbH n D hbD hη hη1 hηD
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open RealModes WeightedEstimates
theorem polynomial_reconstruction_bound {U : Set Base} {F : RField 4}
    (hF : ContDiff ℝ ∞ F) (hU : RealModeDomain F U) {s C K : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hb : WeightedBound U s m C (realTwoJet F))
    (hGD : ∀ x ∈ U, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ K)
    (hGN : ∀ x ∈ U, ‖(realSecond F x ⬝ᵥ realSecond F x)⁻¹‖ ≤ K) :
    ReconstructionCoefficientBound (fun p => complexify (F p)) U s m (reconstructionBudget m C K) := by
  let J := realTwoJet F
  have hJ : ContDiff ℝ ∞ J := contDiff_realTwoJet hF
  have hJn : ∀ x ∈ U, realJetNormal (J x) 4 ≠ 0 := hU.good
  obtain ⟨hscalar,hvector⟩ := weighted_realJet_coefficients hU.isOpen.uniqueDiffOn
    hJ hs hC hK hb hU.determinant hJn hGD hGN
  have hmap : MapsTo (complexifyJetCLM ∘ J) U admissibleComplexJets :=
    fun x hx => complexifyJet_mem (hU.determinant x hx) (hU.good x hx)
  have hcoeff := admissibleComplexJets_domain.smoothCoefficients.comp
    (complexifyJetCLM.contDiff.comp hJ).contDiffOn hmap
  have hsc (i : Fin 8) : ContDiffOn ℝ ∞ (fun x => realScalarCoefficients (J x) i) U := by
    have hh := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hcoeff (Sum.inl i))
    apply hh.congr
    intro x hx
    change realScalarCoefficients (J x) i = (LowJet.scalarCoefficients (complexifyJetCLM (J x)) i).re
    rw [scalarCoefficients_complexify,Complex.ofReal_re]
  have hvc (i : Fin 5) : ContDiffOn ℝ ∞ (fun x => realVectorCoefficients (J x) i) U := by
    apply contDiffOn_pi.mpr
    intro a
    have hh := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hcoeff (Sum.inr (i,a)))
    apply hh.congr
    intro x hx
    change realVectorCoefficients (J x) i a = (LowJet.vectorCoefficients (complexifyJetCLM (J x)) i a).re
    rw [vectorCoefficients_complexify,Complex.ofReal_re]
  have hcs (i : Fin 8) : WeightedBound U s m (reconstructionBudget m C K)
      (fun p => LowJet.scalarCoefficients (twoJet (fun p => complexify (F p)) p) i) := by
    have hh := weighted_linearIsometry hU.isOpen.uniqueDiffOn (hsc i) (hscalar i) Complex.ofRealLI
    apply hh.congr
    intro p hp
    change LowJet.scalarCoefficients (twoJet (fun p => complexify (F p)) p) i =
      (realScalarCoefficients (J p) i : ℂ)
    rw [show twoJet (fun p => complexify (F p)) p = complexifyJetCLM (J p) from
      congrFun (twoJet_complexify hF) p]
    exact scalarCoefficients_complexify (J p) i
  have hcv (i : Fin 5) : WeightedBound U s m (reconstructionBudget m C K)
      (fun p => LowJet.vectorCoefficients (twoJet (fun p => complexify (F p)) p) i) := by
    have hh := weighted_linearIsometry hU.isOpen.uniqueDiffOn (hvc i) (hvector i) (complexifyLI 4)
    apply hh.congr
    intro p hp
    change LowJet.vectorCoefficients (twoJet (fun p => complexify (F p)) p) i =
      complexify (realVectorCoefficients (J p) i)
    rw [show twoJet (fun p => complexify (F p)) p = complexifyJetCLM (J p) from
      congrFun (twoJet_complexify hF) p]
    ext a
    exact vectorCoefficients_complexify (J p) i a
  exact ⟨⟨⟨hcs 0,hcs 1,hcs 2,hcs 3,hcs 4,hcs 5,hcs 6,hcs 7⟩,hcv 0,hcv 1⟩,
    hcv 2,hcv 3,hcv 4⟩
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4
open WeightedEstimates
namespace SmallModes
lemma ReconstructionCoefficientBound.mono_const {n : ℕ} {F : Field n}
    {U : Set Base} {s C D : ℝ} {m : ℕ}
    (h : ReconstructionCoefficientBound F U s m C) (hCD : C ≤ D) :
    ReconstructionCoefficientBound F U s m D :=
  ⟨⟨⟨h.xxX.mono_const hCD,h.xxY.mono_const hCD,h.xyX.mono_const hCD,
      h.xyY.mono_const hCD,h.yyX.mono_const hCD,h.yyY.mono_const hCD,
      h.ratioxx.mono_const hCD,h.ratioxy.mono_const hCD⟩,
      h.secondxx.mono_const hCD,h.secondxy.mono_const hCD⟩,
      h.dualx.mono_const hCD,h.dualy.mono_const hCD,h.dualn.mono_const hCD⟩
end SmallModes
namespace RealModes
open SmallModes
theorem polynomial_frame_envelope (m : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧
      ∀ {U : Set Base} {F : RField 4}, ContDiff ℝ ∞ F → RealModeDomain F U →
      ∀ {s B : ℝ}, 0 < s → 1 ≤ B →
      WeightedBound U s m B (realTwoJet F) →
      (∀ x ∈ U, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B) →
      (∀ x ∈ U, ‖(realSecond F x ⬝ᵥ realSecond F x)⁻¹‖ ≤ B) →
      ReconstructionCoefficientBound (fun x => complexify (F x)) U s m (A*B^d) ∧
      WeightedBound U s m (A*B^d) (freeNormal F) := by
  obtain ⟨D,hD,hfree⟩ := polynomial_freeNormal_bound m
  obtain ⟨d,A,hA,hpoly⟩ :=
    (reconstructionBudget_polynomial m).add (freeNormalBudget_polynomial m (zero_le_one.trans hD))
  refine ⟨d,A,hA,?_⟩
  intro U F hF hU s B hs hB hb hG hN
  have hp := hpoly B hB
  have hfb : 0 ≤ freeNormalBudget m D B B := by
    unfold freeNormalBudget freeNormalInputBudget
    have hnormal := normalBudget_nonneg m (zero_le_one.trans hB) (zero_le_one.trans hB)
    unfold perpBudget minorTermBudget crossBudget dotBudget
    positivity
  have hrb := (reconstructionBudget_bounds m (zero_le_one.trans hB) (zero_le_one.trans hB)).1
  constructor
  · exact (polynomial_reconstruction_bound hF hU hs hB hB hb hG hN).mono_const
      ((le_add_of_nonneg_right hfb).trans hp.2)
  · exact (hfree hF hU hs hB hB hb hG
      (fun x hx => (le_abs_self _).trans (hN x hx))).mono_const
      ((le_add_of_nonneg_left (zero_le_one.trans hrb)).trans hp.2)
end RealModes
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RootMean
open WeightedEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def sqrtBudget (m : ℕ) (D B : ℝ) : ℝ :=
  2^m*B*((m.factorial : ℝ)*D*B^(m+1)*B^m)
public def rootDifferenceBudget (m : ℕ) (D B : ℝ) : ℝ :=
  2^m*((m.factorial : ℝ)^2*B^(m+1)*(1+2*sqrtBudget m D B)^m)
lemma sqrtBudget_nonneg (m : ℕ) {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    0 ≤ sqrtBudget m D B := by unfold sqrtBudget; positivity
lemma inverse_sqrt_le {x B : ℝ} (hx : 0 < x) (hB : 1 ≤ B) (hi : x⁻¹ ≤ B) :
    (Real.sqrt x)⁻¹ ≤ B := by
  have hh := inverse_half_power_bound hx hB hi (j := 0) (m := 0) (Nat.le_refl 0)
  have he : x^(-1/2 : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [Real.sqrt_eq_rpow,show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg hx.le]
  simpa only [Nat.cast_zero,Nat.zero_add,sub_zero,pow_one,he] using hh
theorem polynomial_sqrt_bound (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set E}, UniqueDiffOn ℝ U →
      ∀ {s B : ℝ} {f : E → ℝ}, 0 < s → 1 ≤ B →
      ContDiffOn ℝ ∞ f U → (∀ x ∈ U, 0 < f x) →
      (∀ x ∈ U, (f x)⁻¹ ≤ B) → WeightedBound U s m B f →
      WeightedBound U s m (sqrtBudget m D B) (fun x => Real.sqrt (f x)) := by
  obtain ⟨D,hD,hbound⟩ := weighted_inverse_sqrt (E := E) m
  refine ⟨D,hD,?_⟩
  intro U hU s B f hs hB hf hp hi hb
  have hr := hf.sqrt (fun x hx => (hp x hx).ne')
  have hi' := hr.inv (fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')
  have hh := hb.mul_real hU hs.le (zero_le_one.trans hB) (by positivity)
    hf hi' (hbound hU hs hB hB hf hp hi hb)
  apply hh.congr
  intro x hx
  change Real.sqrt (f x) = f x*(Real.sqrt (f x))⁻¹
  rw [← div_eq_mul_inv,eq_div_iff (Real.sqrt_pos.mpr (hp x hx)).ne']
  exact Real.mul_self_sqrt (hp x hx).le
theorem polynomial_root_bounds (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Set E}, UniqueDiffOn ℝ U →
      ∀ {s B A : ℝ} {f g : E → ℝ}, 0 < s → 1 ≤ B → 0 ≤ A →
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      (∀ x ∈ U, 0 < f x) → (∀ x ∈ U, 0 < g x) →
      (∀ x ∈ U, (f x)⁻¹ ≤ B) → (∀ x ∈ U, (g x)⁻¹ ≤ B) →
      WeightedBound U s m B f → WeightedBound U s m B g →
      WeightedBound U s m A (f-g) →
      WeightedBound U s m (sqrtBudget m D B) (fun x => Real.sqrt (f x)) ∧
      WeightedBound U s m (sqrtBudget m D B) (fun x => Real.sqrt (g x)) ∧
      WeightedBound U s m (rootDifferenceBudget m D B*A)
        (fun x => Real.sqrt (f x)-Real.sqrt (g x)) := by
  obtain ⟨D,hD,hr⟩ := polynomial_sqrt_bound (E := E) m
  refine ⟨D,hD,?_⟩
  intro U hU s B A f g hs hB hA hf hg hfp hgp hfi hgi hfb hgb hdiff
  have hrf := hf.sqrt (fun x hx => (hfp x hx).ne')
  have hrg := hg.sqrt (fun x hx => (hgp x hx).ne')
  have bF := hr hU hs hB hf hfp hfi hfb
  have bG := hr hU hs hB hg hgp hgi hgb
  have hS : 0 ≤ sqrtBudget m D B := sqrtBudget_nonneg m (zero_le_one.trans hD) (zero_le_one.trans hB)
  have hsum := bF.add hU hs.le hrf hrg bG
  have hsum' : WeightedBound U s m (1+2*sqrtBudget m D B)
      (fun x => Real.sqrt (f x)+Real.sqrt (g x)) := hsum.mono_const (by linarith)
  have hpos (x : E) (hx : x ∈ U) : 0 < Real.sqrt (f x)+Real.sqrt (g x) :=
    add_pos (Real.sqrt_pos.mpr (hfp x hx)) (Real.sqrt_pos.mpr (hgp x hx))
  have hinv (x : E) (hx : x ∈ U) :
      ‖(Real.sqrt (f x)+Real.sqrt (g x))⁻¹‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos x hx))]
    exact ((inv_le_inv₀ (hpos x hx) (Real.sqrt_pos.mpr (hfp x hx))).mpr
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans (inverse_sqrt_le (hfp x hx) hB (hfi x hx))
  have bInv := hsum'.inv_real hU hs (by linarith) hB (hrf.add hrg)
    (fun x hx => (hpos x hx).ne') hinv
  have hsmoothInv := (hrf.add hrg).inv (fun x hx => (hpos x hx).ne')
  have hh := hdiff.mul_real hU hs.le hA (by positivity) (hf.sub hg) hsmoothInv bInv
  refine ⟨bF,bG,?_⟩
  have hh' : WeightedBound U s m (rootDifferenceBudget m D B*A)
      (fun x => (f x-g x)*(Real.sqrt (f x)+Real.sqrt (g x))⁻¹) := by
    exact (hh.congr (fun _ _ => rfl)).mono_const (by unfold rootDifferenceBudget; linarith)
  apply hh'.congr
  intro x hx
  exact sqrt_difference (hfp x hx) (hgp x hx)
end ClosedSurfaceR4.RootMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RootMean
open WeightedEstimates RealModes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def phaseAmplitudeBudget (m : ℕ) (D B : ℝ) : ℝ :=
  1+2^m*B*sqrtBudget m D B+2^m*B*rootDifferenceBudget m D B
theorem polynomial_phaseAmplitude_bounds (m : ℕ) :
    ∃ d : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U : Set E}, UniqueDiffOn ℝ U → ∀ {s B A : ℝ} {ψ f g : E → ℝ},
      0 < s → 1 ≤ B → 0 ≤ A →
      ContDiffOn ℝ ∞ ψ U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      (∀ x ∈ U, 0 < f x) → (∀ x ∈ U, 0 < g x) →
      (∀ x ∈ U, (f x)⁻¹ ≤ B) → (∀ x ∈ U, (g x)⁻¹ ≤ B) →
      WeightedBound U s m B ψ → WeightedBound U s m B f → WeightedBound U s m B g →
      WeightedBound U s m A (f-g) →
      WeightedBound U s m (C*B^d) (phaseAmplitude ψ f) ∧
      WeightedBound U s m (C*B^d) (phaseAmplitude ψ g) ∧
      WeightedBound U s m (C*B^d*A) (fun x => phaseAmplitude ψ f x-phaseAmplitude ψ g x) := by
  obtain ⟨D,hD,hr⟩ := polynomial_root_bounds (E := E) m
  have hpoly : HasPolynomialBound (phaseAmplitudeBudget m D) := by
    unfold phaseAmplitudeBudget rootDifferenceBudget sqrtBudget
    repeat first
      | exact polynomialBound_id
      | apply HasPolynomialBound.add
      | apply HasPolynomialBound.mul
      | apply HasPolynomialBound.pow
      | (apply polynomialBound_const; positivity)
  obtain ⟨d,C,hC,hpoly⟩ := hpoly
  refine ⟨d,C,hC,?_⟩
  intro U hU s B A ψ f g hs hB hA hψ hf hg hfp hgp hfi hgi hbψ hbf hbg hdiff
  obtain ⟨bF,bG,bDiff⟩ := hr hU hs hB hA hf hg hfp hgp hfi hgi hbf hbg hdiff
  have hB0 := zero_le_one.trans hB
  have hS := sqrtBudget_nonneg m (zero_le_one.trans hD) hB0
  have hR : 0 ≤ rootDifferenceBudget m D B := by unfold rootDifferenceBudget; positivity
  have hleft : 2^m*B*sqrtBudget m D B ≤ phaseAmplitudeBudget m D B := by
    unfold phaseAmplitudeBudget
    have hn : 0 ≤ 2^m*B*rootDifferenceBudget m D B := by positivity
    linarith
  have hright : 2^m*B*rootDifferenceBudget m D B ≤ phaseAmplitudeBudget m D B := by
    unfold phaseAmplitudeBudget
    have hn : 0 ≤ 2^m*B*sqrtBudget m D B := by positivity
    linarith
  have hfroot := hf.sqrt (fun x hx => (hfp x hx).ne')
  have hgroot := hg.sqrt (fun x hx => (hgp x hx).ne')
  have hfa := hbψ.mul_real hU hs.le hB0 hS hψ hfroot bF
  have hga := hbψ.mul_real hU hs.le hB0 hS hψ hgroot bG
  refine ⟨hfa.mono_const (hleft.trans (hpoly B hB).2),
    hga.mono_const (hleft.trans (hpoly B hB).2),?_⟩
  have hda := hbψ.mul_real hU hs.le hB0 (mul_nonneg hR hA) hψ (hfroot.sub hgroot) bDiff
  have hsize : 2^m*B*(rootDifferenceBudget m D B*A) ≤ C*B^d*A := by
    calc
      _ = (2^m*B*rootDifferenceBudget m D B)*A := by ring
      _ ≤ C*B^d*A := mul_le_mul_of_nonneg_right (hright.trans (hpoly B hB).2) hA
  apply (hda.mono_const hsize).congr
  intro x hx
  dsimp only [phaseAmplitude]
  ring
end ClosedSurfaceR4.RootMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes RootMean WeightedEstimates FiniteMean
public def coefficientBudget (m : ℕ) (B : ℝ) : ℝ := 2^m*B*(m.factorial : ℝ)*B^m
lemma coefficientBudget_polynomial (m : ℕ) : HasPolynomialBound (coefficientBudget m) := by
  unfold coefficientBudget
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
variable {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
  {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
lemma inputFactor_le_coefficientBudget (d : Budgets U V s F ψ Q χ e)
    (m : ℕ) {B : ℝ} (hB : 1 ≤ B) (hi : d.inv m ≤ B) (hf : d.forms m ≤ B) :
    inputFactor d m ≤ coefficientBudget m B := by
  have hI := d.inv_pos m
  have hF := d.forms_pos m
  unfold inputFactor coefficientBudget
  gcongr
theorem polynomial_local_amplitude_bounds (m : ℕ) :
    ∃ p : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
      {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base},
      ∀ (_h : LocalBounds U V s r ρ R reference F ψ Q χ e)
        (d : Budgets U V s F ψ Q χ e),
      0 < s → s ≤ 1 → 0 < ρ → ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      d.inv m ≤ B → d.forms m ≤ B → d.psi m ≤ B →
    ∀ (A A' : Base → Tensor) (D : ℝ), 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ A' U →
      InTrialBall U reference r A → InTrialBall U reference r A' →
      WeightedBound U s m B A → WeightedBound U s m B A' →
      WeightedBound U s m D (A-A') →
      WeightedBound V s m (C*B^p) (phaseAmplitude ψ (coefficient Q e A)) ∧
      WeightedBound V s m (C*B^p) (phaseAmplitude ψ (coefficient Q e A')) ∧
      WeightedBound V s m (C*B^p*D)
        (fun x => phaseAmplitude ψ (coefficient Q e A) x-phaseAmplitude ψ (coefficient Q e A') x) := by
  obtain ⟨k,C₀,hC₀,hamp⟩ := polynomial_phaseAmplitude_bounds (E := Base) m
  let S := fun B : ℝ => 1+B+coefficientBudget m B*B
  have hSp : HasPolynomialBound S :=
    ((polynomialBound_const zero_le_one).add polynomialBound_id).add
      ((coefficientBudget_polynomial m).mul polynomialBound_id)
  have hpoly : HasPolynomialBound (fun B => C₀*(S B)^k*(1+coefficientBudget m B)) :=
    ((polynomialBound_const (zero_le_one.trans hC₀)).mul (hSp.pow k)).mul
      ((polynomialBound_const zero_le_one).add (coefficientBudget_polynomial m))
  obtain ⟨p,C,hC,hpoly⟩ := hpoly
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ B hB hρB hi hf hψ A A' D hD hA hA' hball hball' hbA hbA' hbD
  have hB0 := zero_le_one.trans hB
  have hJ : 0 ≤ coefficientBudget m B := by unfold coefficientBudget; positivity
  have hS : 1 ≤ S B ∧ B ≤ S B ∧ coefficientBudget m B*B ≤ S B := by
    dsimp [S]
    have hh : 0 ≤ coefficientBudget m B*B := mul_nonneg hJ hB0
    constructor
    · linarith
    constructor <;> linarith
  have hfactor := inputFactor_le_coefficientBudget d m hB hi hf
  have hcoeff (T : Base → Tensor) (hT : ContDiffOn ℝ ∞ T U)
      (hbT : WeightedBound U s m B T) : WeightedBound V s m (S B) (coefficient Q e T) := by
    have hh := weighted_coefficient h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
      (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hB0 h.smoothQ h.smoothInv
      h.invInto hT (d.inv_bound m) (d.forms_bound m) hbT
    exact hh.mono_const ((mul_le_mul_of_nonneg_right hfactor hB0).trans hS.2.2)
  have hdiff := weighted_coefficient_difference h.openU.uniqueDiffOn h.domain.isOpen.uniqueDiffOn hs hs1
    (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hD h.smoothQ h.smoothInv
    h.invInto hA hA' (d.inv_bound m) (d.forms_bound m) hbD
  have hdiff' : WeightedBound V s m (coefficientBudget m B*D)
      ((coefficient Q e A)-(coefficient Q e A')) :=
    hdiff.mono_const (mul_le_mul_of_nonneg_right hfactor hD)
  have hpos (T : Base → Tensor) (ht : InTrialBall U reference r T) :
      ∀ x ∈ V, 0 < coefficient Q e T x :=
    fun x hx => hρ.trans_le (coefficient_trial_range h.invInto h.margin ht hx).1
  have hinv (T : Base → Tensor) (ht : InTrialBall U reference r T) :
      ∀ x ∈ V, (coefficient Q e T x)⁻¹ ≤ S B := by
    intro x hx
    exact ((inv_le_inv₀ (hpos T ht x hx) hρ).mpr
      (coefficient_trial_range h.invInto h.margin ht hx).1).trans (hρB.trans hS.2.1)
  obtain ⟨ha,ha',hd⟩ := hamp h.domain.isOpen.uniqueDiffOn hs hS.1 (mul_nonneg hJ hD)
    h.smoothPsi (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hA)
    (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hA')
    (hpos A hball) (hpos A' hball') (hinv A hball) (hinv A' hball')
    ((d.psi_bound m).mono_const (hψ.trans hS.2.1)) (hcoeff A hA hbA) (hcoeff A' hA' hbA') hdiff'
  have hsize := (hpoly B hB).2
  have hbase : C₀*(S B)^k ≤ C*B^p := by
    calc
      _ ≤ C₀*(S B)^k*(1+coefficientBudget m B) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ _ := hsize
  have hdiffsize : C₀*(S B)^k*(coefficientBudget m B*D) ≤ C*B^p*D := by
    calc
      _ ≤ (C₀*(S B)^k*(1+coefficientBudget m B))*D := by
        have hz : 0 ≤ C₀*(S B)^k := by positivity
        nlinarith [mul_nonneg hz hD]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsize hD
  exact ⟨ha.mono_const hbase,ha'.mono_const hbase,hd.mono_const hdiffsize⟩
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
namespace ClosedSurfaceR4.SmallModes
open RealModes
theorem errorConstant_polynomial (m : ℕ) :
    HasPolynomialBound (errorConstant m) := by
  unfold errorConstant reducedConstant
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
theorem fullErrorConstant_polynomial (n m : ℕ) :
    HasPolynomialBound (fullErrorConstant n m) := by
  unfold fullErrorConstant reducedConstant targetConstant
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
theorem amplitudeConstant_polynomial (n m : ℕ) :
    HasPolynomialBound (amplitudeConstant n m) := by
  unfold amplitudeConstant targetConstant
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
theorem initialConstant_polynomial (n m : ℕ) :
    HasPolynomialBound (initialConstant n m) := by
  unfold initialConstant
  exact ((polynomialBound_const (by positivity)).add
    ((polynomialBound_const (by positivity)).mul polynomialBound_id)).add
      (amplitudeConstant_polynomial n m)
theorem freeModeConstant_polynomial (n m q : ℕ) :
    HasPolynomialBound (fun x => freeModeConstant n m x q) := by
  induction q with
  | zero => exact amplitudeConstant_polynomial n m
  | succ q ih =>
    exact ih.add ((initialConstant_polynomial n m).mul
      ((fullErrorConstant_polynomial n (m+1+q)).pow (q+1)))
theorem gradientErrorConstant_polynomial (n m q : ℕ) :
    HasPolynomialBound (fun x => gradientErrorConstant n m x q) :=
  ((polynomialBound_const zero_le_one).add (freeModeConstant_polynomial n (m+1) q)).add
    (freeModeConstant_polynomial n m q)
theorem meanErrorConstant_polynomial (n m q : ℕ) :
    HasPolynomialBound (fun x => meanErrorConstant n m x q) := by
  unfold meanErrorConstant
  exact (((polynomialBound_const (Nat.cast_nonneg n)).mul
    (polynomialBound_const (by positivity))).mul
      (gradientErrorConstant_polynomial n m q)).mul
        ((polynomialBound_const (by positivity)).add (gradientErrorConstant_polynomial n m q))
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.FiniteParametrix
open RealModes
theorem boundProfile_polynomial (L : ℕ) (K C : ℕ → ℝ → ℝ)
    (hK : ∀ m, HasPolynomialBound (K m)) (hC : ∀ m, HasPolynomialBound (C m))
    (q m : ℕ) : HasPolynomialBound (fun x => boundProfile L (fun r => K r x) (fun r => C r x) q m) := by
  induction q generalizing m with
  | zero => exact hC m
  | succ q ih => exact (hK m).mul (ih (m+L))
end ClosedSurfaceR4.FiniteParametrix
namespace ClosedSurfaceR4.SmallModes
open RealModes
theorem forcedModeBudget_polynomial (n L : ℕ) (B D : ℕ → ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q m : ℕ) :
    HasPolynomialBound (fun x => forcedModeBudget n L (fun r => B r x) (fun r => D r x) q m) := by
  let κ := fun r x => max (errorConstant r (B r x))
    (D r x * initialConstant n (r+L) (B (r+L) x))
  have hκ (r : ℕ) : HasPolynomialBound (κ r) :=
    ((errorConstant_polynomial r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((initialConstant_polynomial n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi := (initialConstant_polynomial n m).comp (hB m) (hB1 m)
  have hsum := HasPolynomialBound.sum (Finset.range q)
    (fun i x => initialConstant n m (B m x)*
      FiniteParametrix.boundProfile (L+1) (fun r => κ r x) (fun r => κ r x) i (m+(L+1)))
    (fun i _ => hi.mul (FiniteParametrix.boundProfile_polynomial (L+1) κ κ hκ hκ i (m+(L+1))))
  exact hi.add hsum
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes RootMean WeightedEstimates FiniteMean
variable {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
  {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
lemma outputFactor_le_coefficientBudget (d : Budgets U V s F ψ Q χ e)
    (m : ℕ) {B : ℝ} (hB : 1 ≤ B) (hc : d.chi m ≤ B) (hp : d.pull m ≤ B) :
    outputFactor d m ≤ coefficientBudget m B := by
  have hχ := d.chi_pos m
  have hP := d.pull_pos m
  unfold outputFactor coefficientBudget
  gcongr
theorem polynomial_local_mean_estimates (q m : ℕ) :
    ∃ p : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
      {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base},
      ∀ (_h : LocalBounds U V s r ρ R reference F ψ Q χ e)
        (d : Budgets U V s F ψ Q χ e),
      0 < s → s ≤ 1 → 0 < ρ → ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      d.inv (m+q+2) ≤ B → d.forms (m+q+2) ≤ B → d.psi (m+q+2) ≤ B →
      d.mode (m+q+2) ≤ B → d.normal (m+q+2) ≤ B → d.chi m ≤ B → d.pull m ≤ B →
    ∀ δ η : ℝ, 0 < δ → 0 < η → η ≤ 1 →
    ∀ (A A' : Base → Tensor) (D : ℝ), 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ A' U →
      InTrialBall U reference r A → InTrialBall U reference r A' →
      WeightedBound U s (m+q+2) B A → WeightedBound U s (m+q+2) B A' →
      WeightedBound U s (m+q+2) D (A-A') →
      WeightedBound U s m (η*(C*B^p)) (meanTerm δ s F ψ Q χ e q η A) ∧
      WeightedBound U s m ((C*B^p)*η*D)
        (meanTerm δ s F ψ Q χ e q η A-meanTerm δ s F ψ Q χ e q η A') := by
  obtain ⟨a,C₀,hC₀,hamp⟩ := polynomial_local_amplitude_bounds (m+q+2)
  let Z := fun B : ℝ => meanErrorConstant 4 m B q *
    (Real.sqrt 2 * 2^(m+q+2)*B)^2*(C₀*B^a)^2
  have hZ : HasPolynomialBound Z :=
    ((meanErrorConstant_polynomial 4 m q).mul
      ((((polynomialBound_const (by positivity)).mul (polynomialBound_const (by positivity))).mul
        polynomialBound_id).pow 2)).mul
      (((polynomialBound_const (zero_le_one.trans hC₀)).mul (polynomialBound_id.pow a)).pow 2)
  obtain ⟨p,C,hC,hpoly⟩ := (polynomialBound_const zero_le_one).add
    (((polynomialBound_const (show (0:ℝ) ≤ 2 by norm_num)).mul (coefficientBudget_polynomial m)).mul hZ)
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ B hB hρB hi hf hψ hm hn hχ hp δ η hδ hη hη1 A A' D hD hA hA' hball hball' hbA hbA' hbD
  obtain ⟨ha,ha',had⟩ := hamp h d hs hs1 hρ B hB hρB hi hf hψ A A' D hD hA hA' hball hball' hbA hbA' hbD
  have hB0 := zero_le_one.trans hB
  have hAB : 0 ≤ C₀*B^a := by positivity
  have hsa := h.amplitude_smooth hρ hA hball
  have hsb := h.amplitude_smooth hρ hA' hball'
  have hτs : η*s ≤ s := mul_le_of_le_one_left hs.le hη1
  have hcancel : η*s/s = η := mul_div_cancel_right₀ _ hs.ne'
  have hcoeff := (d.mode_bound (m+q+2)).mono_const hm
  have hnormal := (d.normal_bound (m+q+2)).mono_const hn
  have hval := weighted_meanTensor h.smoothF h.domain hsa hδ (mul_pos hη hs) hs hτs hs1
    hB0 hAB hB0 q m hcoeff ha hnormal
  have hval' : WeightedBound V s m (Z B*η)
      (meanTensor δ (η*s) F (phaseAmplitude ψ (coefficient Q e A)) q) := by
    convert hval using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hz : 0 ≤ Z B := by
    have hh := meanErrorConstant_nonneg 4 m q hB0
    dsimp [Z]
    positivity
  have hv := h.transport_bound d hs hs1 (mul_nonneg hz hη.le)
    (contDiffOn_meanTensor h.smoothF h.domain hsa δ (η*s) q) hval'
  have hdiff := weighted_meanTensor_difference h.smoothF h.domain hsa hsb hδ
    (mul_pos hη hs) hs hτs hs1 hB0 hAB (mul_nonneg hAB hD) hB0 q m hcoeff ha ha' had hnormal
  have hdiff' : WeightedBound V s m (2*Z B*D*η)
      (fun x => meanTensor δ (η*s) F (phaseAmplitude ψ (coefficient Q e A)) q x-
        meanTensor δ (η*s) F (phaseAmplitude ψ (coefficient Q e A')) q x) := by
    convert hdiff using 1
    rw [hcancel]
    dsimp [Z]
    ring
  have hd := h.transport_bound d hs hs1 (by positivity)
    ((contDiffOn_meanTensor h.smoothF h.domain hsa δ (η*s) q).sub
      (contDiffOn_meanTensor h.smoothF h.domain hsb δ (η*s) q)) hdiff'
  have hout := outputFactor_le_coefficientBudget d m hB hχ hp
  have hbudget : 1+2*coefficientBudget m B*Z B ≤ C*B^p := (hpoly B hB).2
  have hb0 : 0 ≤ coefficientBudget m B := by unfold coefficientBudget; positivity
  have hvalue : outputFactor d m*Z B ≤ C*B^p :=
    (mul_le_mul_of_nonneg_right hout hz).trans (by nlinarith [mul_nonneg hb0 hz])
  have hdifference : 2*outputFactor d m*Z B ≤ C*B^p := by
    have hh := mul_le_mul_of_nonneg_right hout (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz)
    nlinarith
  constructor
  · apply hv.mono_const
    calc
      _ = η*(outputFactor d m*Z B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvalue hη.le
  · apply (hd.mono_const (show outputFactor d m*(2*Z B*D*η) ≤ C*B^p*η*D from by
      calc
        _ = (2*outputFactor d m*Z B)*(η*D) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right hdifference (mul_nonneg hη.le hD))).congr
    intro x hx
    exact (map_sub (pullbackField χ x) _ _).symm
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes RootMean WeightedEstimates FiniteMean
public def polynomialMeanProfile (p : ℕ → ℕ) (C G : ℕ → ℝ) (m : ℕ) (A : ℝ) : ℝ :=
  C m*(G m+max 1 A)^(p m)
theorem polynomial_local_mean_majorants (q : ℕ) :
    ∃ (p : ℕ → ℕ) (C : ℕ → ℝ), (∀ m, 1 ≤ C m) ∧
    ∀ {U V : Set Base} {s r ρ R : ℝ} {reference : Base → Tensor}
      {F : RField 4} {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base},
      ∀ (_h : LocalBounds U V s r ρ R reference F ψ Q χ e)
        (d : Budgets U V s F ψ Q χ e),
      0 < s → s ≤ 1 → 0 < ρ → ∀ G : ℕ → ℝ, (∀ m, 1 ≤ G m) →
      (∀ m, ρ⁻¹ ≤ G m ∧ d.inv (m+q+2) ≤ G m ∧ d.forms (m+q+2) ≤ G m ∧
        d.psi (m+q+2) ≤ G m ∧ d.mode (m+q+2) ≤ G m ∧ d.normal (m+q+2) ≤ G m ∧
        d.chi m ≤ G m ∧ d.pull m ≤ G m) →
      ∀ δ : ℝ, 0 < δ → MeanBounds U s reference r (q+2)
        (meanTerm δ s F ψ Q χ e q) (polynomialMeanProfile p C G) (polynomialMeanProfile p C G) := by
  classical
  choose p C hC hmean using fun m => polynomial_local_mean_estimates q m
  refine ⟨p,C,hC,?_⟩
  intro U V s r ρ R reference F ψ Q χ e h d hs hs1 hρ G hG hbounds δ hδ
  have hmajor (m : ℕ) (A : ℝ) (_hA : 1 ≤ A) : 1 ≤ polynomialMeanProfile p C G m A := by
    apply one_le_mul_of_one_le_of_one_le (hC m)
    apply one_le_pow₀
    exact (hG m).trans (le_add_of_nonneg_right ((zero_le_one.trans (le_max_left 1 A))))
  have happly (m : ℕ) (A : ℝ) (hA : 1 ≤ A) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
      (f g : Base → Tensor) (D : ℝ) (hD : 0 ≤ D)
      (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
      (hfball : InTrialBall U reference r f) (hgball : InTrialBall U reference r g)
      (hfb : WeightedBound U s (m+(q+2)) A f) (hgb : WeightedBound U s (m+(q+2)) A g)
      (hdb : WeightedBound U s (m+(q+2)) D (f-g)) := by
    let B := G m+max 1 A
    have hBG : G m ≤ B := le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A))
    have hBA : A ≤ B := (le_max_right 1 A).trans
      (le_add_of_nonneg_left (zero_le_one.trans (hG m)))
    have hB : 1 ≤ B := (hG m).trans hBG
    obtain ⟨hρG,hi,hforms,hψ,hmode,hnormal,hχ,hpull⟩ := hbounds m
    have horders : m+(q+2) = m+q+2 := by omega
    rw [horders] at hfb hgb hdb
    exact hmean m h d hs hs1 hρ B hB (hρG.trans hBG) (hi.trans hBG) (hforms.trans hBG)
      (hψ.trans hBG) (hmode.trans hBG) (hnormal.trans hBG) (hχ.trans hBG) (hpull.trans hBG)
      δ η hδ hη hη1 f g D hD hf hg hfball hgball (hfb.mono_const hBA) (hgb.mono_const hBA) hdb
  refine ⟨hmajor,hmajor,?_,?_,?_⟩
  · intro η hη hη1 f hf hfball
    exact h.mean_smooth hρ hf hfball δ q η
  · intro η hη hη1 m A f hA hf hfball hb
    have hz : WeightedBound U s (m+(q+2)) 0 (f-f) := by
      apply (weightedBound_zero U s (m+(q+2)) (F := Tensor)).congr
      intro x hx
      simp
    exact (happly m A hA η hη hη1 f f 0 le_rfl hf hf hfball hfball hb hb hz).1
  · intro η hη hη1 m A D f g hA hD hf hg hfball hgball hfb hgb hdb
    exact (happly m A hA η hη hη1 f g D hD hf hg hfball hgball hfb hgb hdb).2
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
namespace ClosedSurfaceR4.RealModes
lemma HasPolynomialBound.nonneg {f : ℝ → ℝ} (hf : HasPolynomialBound f)
    {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f x := by
  obtain ⟨_,_,_,h⟩ := hf
  exact (h x hx).1
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.PhaseMean
open RealModes FiniteMean
theorem polynomialMeanProfile_growth (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m) (hG : ∀ m, HasPolynomialBound (G m))
    (m : ℕ) {H : ℝ → ℝ} (hH : HasPolynomialBound H) :
    HasPolynomialBound (fun x => polynomialMeanProfile p C (fun r => G r x) m (H x)) :=
  (polynomialBound_const (hC m)).mul
    (((hG m).add ((polynomialBound_const zero_le_one).max hH)).pow (p m))
public def polynomialMeanSize (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (j m : ℕ) (x : ℝ) : ℝ :=
  sizeBound L (fun r => H r x) (polynomialMeanProfile p C (fun r => G r x)) j m
public def polynomialMeanDifference (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (j m : ℕ) (x : ℝ) : ℝ :=
  differenceBound L (fun r => H r x)
    (polynomialMeanProfile p C (fun r => G r x)) (polynomialMeanProfile p C (fun r => G r x)) j m
theorem polynomialMeanSize_growth (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hG : ∀ m, HasPolynomialBound (G m)) (hH : ∀ m, HasPolynomialBound (H m))
    (j m : ℕ) : HasPolynomialBound (polynomialMeanSize L p C G H j m) := by
  induction j generalizing m with
  | zero => exact hH m
  | succ j ih =>
    exact (hH m).add (polynomialMeanProfile_growth p C G hC hG m (ih (m+L)))
theorem polynomialMeanDifference_growth (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hG : ∀ m, HasPolynomialBound (G m)) (hH : ∀ m, HasPolynomialBound (H m))
    (j m : ℕ) : HasPolynomialBound (polynomialMeanDifference L p C G H j m) := by
  induction j generalizing m with
  | zero => exact polynomialMeanProfile_growth p C G hC hG m (hH (m+L))
  | succ j ih =>
    exact (polynomialMeanProfile_growth p C G hC hG m
      ((polynomialMeanSize_growth L p C G H hC hG hH (j+1) (m+L)).max
        (polynomialMeanSize_growth L p C G H hC hG hH j (m+L)))).mul (ih (m+L))
theorem polynomialMean_threshold_budget (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hG : ∀ m, HasPolynomialBound (G m)) (hH : ∀ m, HasPolynomialBound (H m)) (n : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, 1 ≤ x → ∀ j ≤ n,
      polynomialMeanProfile p C (fun r => G r x) 0 (polynomialMeanSize L p C G H j L x) ≤ A*x^d := by
  let f := fun j x => polynomialMeanProfile p C (fun r => G r x) 0
    (polynomialMeanSize L p C G H j L x)
  have hf (j : ℕ) : HasPolynomialBound (f j) :=
    polynomialMeanProfile_growth p C G hC hG 0 (polynomialMeanSize_growth L p C G H hC hG hH j L)
  obtain ⟨d,A,hA,hsum⟩ := HasPolynomialBound.sum (Finset.range (n+1)) f (fun j _ => hf j)
  refine ⟨d,A,hA,?_⟩
  intro x hx j hj
  exact (Finset.single_le_sum (fun i _ => (hf i).nonneg hx)
    (Finset.mem_range.mpr (by omega : j < n+1))).trans (hsum x hx).2
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.ExactCorrection
open RealModes
theorem fixedOrderNumericalBudget_polynomial (k : ℕ) (D B K : ℝ → ℝ) (C : ℕ → ℝ → ℝ)
    (hD : HasPolynomialBound D) (hB : HasPolynomialBound B) (hK : HasPolynomialBound K)
    (hC : ∀ m, HasPolynomialBound (C m)) :
    HasPolynomialBound (fun x => fixedOrderNumericalBudget k (D x) (B x) (K x) (fun m => C m x)) := by
  have hp := (((polynomialBound_const (show (0 : ℝ) ≤ 2 by norm_num)).add (hD.mul hB)).add hK).add
    (HasPolynomialBound.sum (Finset.range (k/2+1)) C (fun m _ => hC m))
  apply HasPolynomialBound.of_le hp
  · intro x hx
    have hd := hD.nonneg hx
    have hb := hB.nonneg hx
    have hk := hK.nonneg hx
    unfold fixedOrderNumericalBudget
    positivity
  · intro x hx
    have habs : ∀ m, |C m x| = C m x := fun m => abs_of_nonneg ((hC m).nonneg hx)
    simp only [fixedOrderNumericalBudget, habs]
    exact le_rfl
lemma min_inverse_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (min x y)⁻¹ ≤ x⁻¹+y⁻¹ := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    linarith [inv_nonneg.mpr hy.le]
  · rw [min_eq_right h]
    linarith [inv_nonneg.mpr hx.le]
theorem fixedOrderThreshold_inverse_polynomial (k : ℕ)
    (ρ a η D B K : ℝ → ℝ) (C : ℕ → ℝ → ℝ) (R A H : ℝ → ℝ)
    (hD : HasPolynomialBound D) (hB : HasPolynomialBound B) (hK : HasPolynomialBound K)
    (hC : ∀ m, HasPolynomialBound (C m))
    (hR : HasPolynomialBound R) (hA : HasPolynomialBound A) (hH : HasPolynomialBound H)
    (hρ : ∀ x, 1 ≤ x → 0 < ρ x) (ha : ∀ x, 1 ≤ x → 0 < a x)
    (hη : ∀ x, 1 ≤ x → 0 < η x)
    (hρR : ∀ x, 1 ≤ x → (ρ x)⁻¹ ≤ R x)
    (haA : ∀ x, 1 ≤ x → (a x)⁻¹ ≤ A x)
    (hηH : ∀ x, 1 ≤ x → (η x)⁻¹ ≤ H x) :
    HasPolynomialBound (fun x => (fixedOrderThreshold k (ρ x) (a x) (η x)
      (D x) (B x) (K x) (fun m => C m x))⁻¹) := by
  let S := fun x => fixedOrderNumericalBudget k (D x) (B x) (K x) (fun m => C m x)
  have hS : HasPolynomialBound S := fixedOrderNumericalBudget_polynomial k D B K C hD hB hK hC
  let b := fun x => min (η x) (min (ρ x/4) (a x/8))
  let P := fun x => H x+4*R x+8*A x
  have hP : HasPolynomialBound P := (hH.add
    ((polynomialBound_const (show (0 : ℝ) ≤ 4 by norm_num)).mul hR)).add
      ((polynomialBound_const (show (0 : ℝ) ≤ 8 by norm_num)).mul hA)
  apply powerThreshold_inverse_polynomial 10 S b S P hS hP
    (fun x hx => hS.nonneg hx) (fun x hx => lt_min (hη x hx)
      (lt_min (div_pos (hρ x hx) (by norm_num)) (div_pos (ha x hx) (by norm_num))))
    (fun _ _ => le_rfl)
  intro x hx
  have hρp : 0 < ρ x/4 := div_pos (hρ x hx) (by norm_num)
  have hap : 0 < a x/8 := div_pos (ha x hx) (by norm_num)
  have hρi : (ρ x/4)⁻¹ ≤ 4*R x := by
    rw [inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (hρR x hx) (by norm_num)
  have hai : (a x/8)⁻¹ ≤ 8*A x := by
    rw [inv_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (haA x hx) (by norm_num)
  have hi := min_inverse_le_add (hη x hx) (lt_min hρp hap)
  have hj := min_inverse_le_add hρp hap
  change (min (η x) (min (ρ x/4) (a x/8)))⁻¹ ≤ H x+4*R x+8*A x
  linarith [hηH x hx]
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
namespace ClosedSurfaceR4.ExactCorrection
open RealModes
lemma polynomial_inverse_min {f g : ℝ → ℝ}
    (hf : HasPolynomialBound (fun x => (f x)⁻¹))
    (hg : HasPolynomialBound (fun x => (g x)⁻¹))
    (hfp : ∀ x, 1 ≤ x → 0 < f x) (hgp : ∀ x, 1 ≤ x → 0 < g x) :
    HasPolynomialBound (fun x => (min (f x) (g x))⁻¹) := by
  apply HasPolynomialBound.of_le (hf.add hg)
  · intro x hx
    exact inv_nonneg.mpr (lt_min (hfp x hx) (hgp x hx)).le
  · intro x hx
    exact min_inverse_le_add (hfp x hx) (hgp x hx)
theorem correctionBudgetThreshold_inverse_polynomial
    (A B N L : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hB : HasPolynomialBound B) (hN : HasPolynomialBound N) (hL : HasPolynomialBound L)
    (hgap : ∀ x, 1 ≤ x → 1 ≤ B x-A x) :
    HasPolynomialBound (fun x => (correctionBudgetThreshold (A x) (B x) a (N x) (L x))⁻¹) := by
  let C₁ := fun x => N x*(1+B x)
  let C₂ := fun x => L x*(1+2*B x)
  have hC₁ : HasPolynomialBound C₁ := hN.mul ((polynomialBound_const zero_le_one).add hB)
  have hC₂ : HasPolynomialBound C₂ := hL.mul ((polynomialBound_const zero_le_one).add
    ((polynomialBound_const (by norm_num : (0:ℝ) ≤ 2)).mul hB))
  have h₁ : HasPolynomialBound (fun x => (powerThreshold 5 |N x*(1+B x)| (B x-A x))⁻¹) := by
    apply powerThreshold_inverse_polynomial 5 _ _ C₁ (fun _ => 1) hC₁
      (polynomialBound_const zero_le_one) (fun _ _ => abs_nonneg _) (fun x hx => zero_lt_one.trans_le (hgap x hx))
    · intro x hx
      exact le_of_eq (abs_of_nonneg (hC₁.nonneg hx))
    · intro x hx
      simpa only [one_div,inv_one] using one_div_le_one_div_of_le zero_lt_one (hgap x hx)
  have h₂ : HasPolynomialBound (fun x => (powerThreshold 5 |L x*(1+2*B x)| (a/8))⁻¹) := by
    apply powerThreshold_inverse_polynomial 5 _ _ C₂ (fun _ => (a/8)⁻¹) hC₂
      (polynomialBound_const (by positivity)) (fun _ _ => abs_nonneg _)
      (fun _ _ => by positivity)
    · intro x hx
      exact le_of_eq (abs_of_nonneg (hC₂.nonneg hx))
    · intro _ _
      exact le_rfl
  apply polynomial_inverse_min h₁ h₂
  · intro x hx
    unfold powerThreshold
    exact pow_pos (lt_min zero_lt_one (div_pos (zero_lt_one.trans_le (hgap x hx)) (by positivity))) _
  · intro x _
    unfold powerThreshold
    exact pow_pos (lt_min zero_lt_one (div_pos (by positivity) (by positivity))) _
end ClosedSurfaceR4.ExactCorrection
end
end

section
noncomputable section
open scoped BigOperators ContDiff
namespace ClosedSurfaceR4.RealModes
public def quadraticPhaseCatalog (Γ : Finset (SmallModes.Base → ℝ)) :
    Finset (SmallModes.Base → ℝ) := by
  classical
  exact Γ.image (fun f x => 2*f x) ∪
    (Γ.product Γ).image (fun p x => p.1 x-p.2 x) ∪
    (Γ.product Γ).image (fun p x => p.1 x+p.2 x)
lemma quadraticPhase_mem_catalog {ι : Type*} (Γ : Finset (SmallModes.Base → ℝ))
    (φ : ι → SmallModes.Base → ℝ) (hφ : ∀ i, φ i ∈ Γ) (l : QuadraticLabel ι) :
    quadraticPhase φ l ∈ quadraticPhaseCatalog Γ := by
  classical
  rcases l with i | ⟨i,j,b⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨φ i,hφ i,rfl⟩))
  · cases b with
    | false =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩)
    | true =>
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(φ i,φ j),Finset.mem_product.mpr ⟨hφ i,hφ j⟩,rfl⟩))
lemma quadraticPhaseCatalog_smooth (Γ : Finset (SmallModes.Base → ℝ))
    (hΓ : ∀ f ∈ Γ, ContDiff ℝ ∞ f) :
    ∀ f ∈ quadraticPhaseCatalog Γ, ContDiff ℝ ∞ f := by
  classical
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
      exact contDiff_const.mul (hΓ g hg)
    · obtain ⟨⟨g,h⟩,hp,rfl⟩ := Finset.mem_image.mp hf
      exact (hΓ g (Finset.mem_product.mp hp).1).sub (hΓ h (Finset.mem_product.mp hp).2)
  · obtain ⟨⟨g,h⟩,hp,rfl⟩ := Finset.mem_image.mp hf
    exact (hΓ g (Finset.mem_product.mp hp).1).add (hΓ h (Finset.mem_product.mp hp).2)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance finiteAtlasFreeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance finiteAtlasFreeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance finiteAtlasFreeDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance finiteAtlasFreeDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance finiteAtlasFreeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance finiteAtlasFreeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
local instance finiteAtlasIndexDecidable : DecidableEq (Σ i, ι i) := Classical.decEq _
public def finiteGlobalPhase (i : A.centers) (j : ι i) : M → ℝ :=
  restore (i : M) (A.outer i) (φ i j)
public def finiteGlobalAmplitude
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : ι i) : M → Fin 4 → ℂ :=
  restore (i : M) (A.outer i) ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u))
public def finiteAtlasFreeOscillation
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    M → RealModes.RVec 4 :=
  ∑ a : Σ i, ι i, surfaceMode τ (A.finiteGlobalPhase (φ := φ) a.1 a.2)
    (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)
omit [CompactSpace M] in
lemma finiteAtlasFreeOscillation_smooth
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞
      (A.finiteAtlasFreeOscillation d hρ δ q u) := by
  have hh := ContMDiff.sum (t := Finset.univ) (fun (a : Σ i, ι i) _ => surfaceMode_smooth τ
    (restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1)
      (c a.1 a.2).smoothPhase)
    (restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1)
      ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff))
  have heq : A.finiteAtlasFreeOscillation d hρ δ q u =
      fun x => ∑ i : Σ i, ι i,
        surfaceMode τ (restore (↑i.fst) (A.outer i.fst) (φ i.fst i.snd))
          (restore (↑i.fst) (A.outer i.fst) ⇑((d i.fst i.snd).freeAmplitude hρ δ q (A.tensorPlaneRead i.fst u))) x := by
    funext x
    simp only [finiteAtlasFreeOscillation, finiteGlobalPhase, finiteGlobalAmplitude, Finset.sum_apply]
  rw [heq]; exact hh
theorem finite_atlas_zeroPhase
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 • RealModes.zeroPhaseSum τ
      (fun a : Σ i, ι i => A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) a.1 a.2))
      (fun a : Σ i, ι i => A.vectorPlaneRead k
        (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)) x) =
    A.tensorPlaneRestore (fun i => RealModes.zeroPhaseSum τ
      (fun j => coordinatePhase (φ i j))
      (fun j => coordinateAmplitude ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)))) := by
  classical
  let Z₀ := fun (a : Σ i, ι i) => RealModes.phaseZeroTensor τ
    (coordinatePhase (φ a.1 a.2))
    (coordinateAmplitude ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
  let T := fun (a : Σ i, ι i) (k : A.centers) (x : SmallModes.Base) =>
    (A.planeWeight k x)^2 • RealModes.phaseZeroTensor τ
      (A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) a.1 a.2))
      (A.vectorPlaneRead k (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)) x
  have ht (a : Σ i, ι i) : A.tensorPlaneRestore (T a) =
      A.bundleRestore A.tensorTriv a.1 (fun y => fiberFromThree (Z₀ a (planeCoordinateIsometry y))) := by
    have hs := (coordinateAmplitude_support
      ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u))).trans (hK a.1 a.2)
    have hh := A.restored_zeroPhase a.1 τ (coordinatePhase (φ a.1 a.2))
      (coordinateAmplitude ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
      ((c a.1 a.2).smoothPhase.comp planeCoordinateIsometry.symm.contDiff)
      (((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff.comp
        planeCoordinateIsometry.symm.contDiff) hs
    simpa only [T,Z₀,finiteGlobalPhase,finiteGlobalAmplitude,coordinatePhase,coordinateAmplitude,
      Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have he : (fun k x => (A.planeWeight k x)^2 • RealModes.zeroPhaseSum τ
      (fun a : Σ i, ι i => A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) a.1 a.2))
      (fun a : Σ i, ι i => A.vectorPlaneRead k
        (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)) x) = ∑ a : Σ i, ι i, T a := by
    funext k x
    simp only [T,RealModes.zeroPhaseSum,Finset.smul_sum,Finset.sum_apply]
  rw [he,A.tensorPlaneRestore_sum]
  simp_rw [ht]
  rw [Fintype.sum_sigma]
  funext p
  simp only [tensorPlaneRestore,RealModes.zeroPhaseSum,Z₀,Finset.sum_apply,
    bundleRestore,map_sum,Finset.smul_sum]
theorem finite_atlas_free_metric
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u) =
      δ^2 • A.tensorPlaneRestore (fun i =>
        chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) +
        chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u)) +
      A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 • RealModes.nonzeroPhaseSum τ
        (fun a : Σ i, ι i => A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) a.1 a.2))
        (fun a : Σ i, ι i => A.vectorPlaneRead k
          (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)) x) := by
  classical
  have hphase (a : Σ i, ι i) : ContMDiff planeModel 𝓘(ℝ) ∞
      (A.finiteGlobalPhase (φ := φ) a.1 a.2) :=
    restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1) (c a.1 a.2).smoothPhase
  have hamp (a : Σ i, ι i) : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞
      (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2) :=
    restore_smooth (a.1 : M) (A.outer_smooth a.1) (A.outer_support a.1)
      ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff
  have hm := A.global_modes_metric τ
    (fun a : Σ i, ι i => A.finiteGlobalPhase (φ := φ) a.1 a.2)
    (fun a : Σ i, ι i => A.finiteGlobalAmplitude d hρ δ q u a.1 a.2) hphase hamp
  rw [A.finite_atlas_zeroPhase d hρ δ q u hK] at hm
  have hlocal (i : A.centers) : RealModes.zeroPhaseSum τ
      (fun j => coordinatePhase (φ i j))
      (fun j => coordinateAmplitude ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u))) =
      δ^2 • (chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) +
        chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u)) := by
    have hz : combinedQuadraticMean (P i) 0 (G i) (φ i)
        (fun j => (d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)) τ 0 =
        RealModes.zeroPhaseSum τ (fun j => coordinatePhase (φ i j))
          (fun j => coordinateAmplitude ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u))) := by
      ext x k
      simp [combinedQuadraticMean,coordinateQuadraticMean,quadraticMeanCoefficient,conjugated]
    rw [← hz]
    exact charted_family_zero_phase_identity (d i) hρ hδ hτ q (A.tensorPlaneRead i u)
  have he : (fun i => RealModes.zeroPhaseSum τ (fun j => coordinatePhase (φ i j))
      (fun j => coordinateAmplitude ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)))) =
      δ^2 • (fun i => chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) +
        chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u)) := funext hlocal
  rw [he,A.tensorPlaneRestore_smul] at hm
  exact hm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
public def weightedCovectorCatalog (P : Finset PhaseBasis) (W : Finset ℝ) :
    Finset SmallModes.Base := by
  classical
  exact P.biUnion fun Q => W.biUnion fun w => Finset.univ.image (fun j : Fin 3 => w • Q.ξ j)
lemma mem_weightedCovectorCatalog (P : Finset PhaseBasis) (W : Finset ℝ)
    {Q : PhaseBasis} (hQ : Q ∈ P) {w : ℝ} (hw : w ∈ W) (j : Fin 3) :
    w • Q.ξ j ∈ weightedCovectorCatalog P W := by
  classical
  exact Finset.mem_biUnion.mpr ⟨Q,hQ,Finset.mem_biUnion.mpr
    ⟨w,hw,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
end ClosedSurfaceR4.PhaseGeometry
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseGeometry JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def linearPhaseCatalog (V : Finset SmallModes.Base) : Finset (M → ℝ) := by
  classical
  exact Finset.univ.biUnion fun i : A.centers => V.image fun v =>
    restore (i : M) (A.outer i) (phaseLinear v ∘ planeCoordinateIsometry)
lemma restored_linear_phase_mem_catalog (V : Finset SmallModes.Base)
    (i : A.centers) {v : SmallModes.Base} (hv : v ∈ V) :
    restore (i : M) (A.outer i) (phaseLinear v ∘ planeCoordinateIsometry) ∈
      A.linearPhaseCatalog V := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
lemma linearPhaseCatalog_smooth (V : Finset SmallModes.Base) :
    ∀ f ∈ A.linearPhaseCatalog V, ContMDiff planeModel 𝓘(ℝ) ∞ f := by
  classical
  intro f hf
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
  exact restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    ((phaseLinear v).contDiff.comp planeCoordinateIsometry.contDiff)
lemma finiteGlobalPhase_mem_catalog (V : Finset SmallModes.Base)
    {ι : A.centers → Type*} (φ : ∀ i, ι i → JetPolynomial.Base → ℝ)
    (i : A.centers) (j : ι i) {v : SmallModes.Base} (hv : v ∈ V)
    (hφ : coordinatePhase (φ i j) = phaseLinear v) :
    A.finiteGlobalPhase (φ := φ) i j ∈ A.linearPhaseCatalog V := by
  have he : φ i j = phaseLinear v ∘ planeCoordinateIsometry := by
    funext x
    have hh := congrFun hφ (planeCoordinateIsometry x)
    simpa only [coordinatePhase,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] using hh
  simpa only [finiteGlobalPhase,he] using A.restored_linear_phase_mem_catalog V i hv
public def localQuadraticPhaseCatalog (V : Finset SmallModes.Base) (k : A.centers) :
    Finset (SmallModes.Base → ℝ) := by
  classical
  exact RealModes.quadraticPhaseCatalog ((A.linearPhaseCatalog V).image (A.vectorPlaneRead k))
lemma globalQuadraticPhase_mem_catalog (V : Finset SmallModes.Base)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → M → ℝ)
    (hφ : ∀ a, φ a ∈ A.linearPhaseCatalog V) (k : A.centers)
    (l : RealModes.QuadraticLabel ι) :
    coordinatePhase (A.globalQuadraticPhase φ k l) ∈ A.localQuadraticPhaseCatalog V k := by
  classical
  have he : coordinatePhase (A.globalQuadraticPhase φ k l) =
      RealModes.quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l := by
    funext x
    simp only [coordinatePhase,globalQuadraticPhase,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  apply RealModes.quadraticPhase_mem_catalog
  intro a
  exact Finset.mem_image.mpr ⟨φ a,hφ a,rfl⟩
variable [CompactSpace M]
lemma localQuadraticPhaseCatalog_smooth (V : Finset SmallModes.Base) (k : A.centers) :
    ∀ f ∈ A.localQuadraticPhaseCatalog V k, ContDiff ℝ ∞ f := by
  classical
  apply RealModes.quadraticPhaseCatalog_smooth
  intro f hf
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
  exact A.vectorPlaneRead_smooth k (A.linearPhaseCatalog_smooth V g hg)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open WeightedEstimates
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem linearPhaseCatalog_derivative_bounds (V : Finset SmallModes.Base) :
    ∃ P : ℕ → ℝ, (∀ m, 1 ≤ P m) ∧
      ∀ φ ∈ A.linearPhaseCatalog V, ∀ k : A.centers,
      ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ m v, ‖v‖ ≤ 1 →
        WeightedEstimates.WeightedBound univ s m (P m) (SmallModes.coordDeriv v (A.vectorPlaneRead k φ)) := by
  classical
  choose C hC hc using fun (φ : A.linearPhaseCatalog V) m =>
    A.exists_shifted_bound 1 m (A.linearPhaseCatalog_smooth V φ.val φ.property)
  choose D hD hd using fun (k : A.centers) m =>
    A.vectorPlaneRead_directional_prefix_bound (V := ℝ) k m
  let C₀ := fun m => ∑ φ : A.linearPhaseCatalog V, C φ m
  let D₀ := fun m => ∑ k : A.centers, D k m
  have hC₀ (m : ℕ) : 0 ≤ C₀ m := Finset.sum_nonneg (fun φ _ => hC φ m)
  have hD₀ (m : ℕ) : 0 ≤ D₀ m := Finset.sum_nonneg (fun k _ => hD k m)
  refine ⟨fun m => 1+D₀ m*C₀ m,fun m => le_add_of_nonneg_right
    (mul_nonneg (hD₀ m) (hC₀ m)),?_⟩
  intro φ hφ k s hs hs1 m v hv
  let f : A.linearPhaseCatalog V := ⟨φ,hφ⟩
  have hscale : A.ShiftedBound 1 m s (C f m) φ := by
    intro i j hj x
    have hh := hc f m i j hj x
    simp only [one_pow,one_mul] at hh
    calc
      _ ≤ 1*‖iteratedFDeriv ℝ j (localize (i : M) (A.weight i) φ) x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs1) (norm_nonneg _)
      _ ≤ C f m := by simpa only [one_mul] using hh
  have hc' : C f m ≤ C₀ m :=
    Finset.single_le_sum (fun g _ => hC g m) (Finset.mem_univ f)
  have hd' : D k m ≤ D₀ m :=
    Finset.single_le_sum (fun i _ => hD i m) (Finset.mem_univ k)
  apply (hd k m φ s (C f m) hs hs1 (hC f m)
    (A.linearPhaseCatalog_smooth V φ hφ) hscale v hv).mono_const
  exact (mul_le_mul hd' hc' (hC f m) (hD₀ m)).trans
    (le_add_of_nonneg_left zero_le_one)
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
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
lemma finiteAtlasFreeOscillation_eq_restore
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.finiteAtlasFreeOscillation d hρ δ q u =
      A.vectorPlaneRestore (fun i => chartedFreeSum (d i) hρ δ q (A.tensorPlaneRead i u)) := by
  classical
  have hj (i : A.centers) (j : ι i) :
      restore (i : M) (A.outer i)
        ((d i j).displacement hρ δ q (A.tensorPlaneRead i u) ∘ planeCoordinateIsometry) =
      surfaceMode τ (A.finiteGlobalPhase (φ := φ) i j) (A.finiteGlobalAmplitude d hρ δ q u i j) := by
    have hh := A.restore_displacement i τ (coordinatePhase (φ i j))
      (coordinateAmplitude ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)))
      ((coordinateAmplitude_support _).trans (hK i j))
    simpa only [ChartedMeanData.displacement,PolynomialSolveData.freeDisplacement,
      ChartedMeanData.freeAmplitude,finiteGlobalPhase,finiteGlobalAmplitude,
      coordinatePhase,coordinateAmplitude,Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have hi (i : A.centers) :
      restore (i : M) (A.outer i)
        (chartedFreeSum (d i) hρ δ q (A.tensorPlaneRead i u) ∘ planeCoordinateIsometry) =
      ∑ j : ι i, surfaceMode τ (A.finiteGlobalPhase (φ := φ) i j)
        (A.finiteGlobalAmplitude d hρ δ q u i j) := by
    calc
      _ = ∑ j : ι i, restore (i : M) (A.outer i)
          ((d i j).displacement hρ δ q (A.tensorPlaneRead i u) ∘ planeCoordinateIsometry) := by
        funext p
        by_cases hp : p ∈ (chart (i : M)).source
        · simp only [restore,indicator_of_mem hp,Function.comp_apply,chartedFreeSum_eq,
            Finset.sum_apply,Finset.smul_sum]
        · simp only [restore,indicator_of_notMem hp,Finset.sum_apply,Finset.sum_const_zero]
      _ = _ := Finset.sum_congr rfl (fun j _ => hj i j)
  rw [finiteAtlasFreeOscillation,Fintype.sum_sigma]
  exact (Finset.sum_congr rfl (fun i _ => hi i)).symm
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance polynomialCubicFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialCubicFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialCubicDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialCubicDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialCubicSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialCubicSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem global_cubic_remainder_uniform_budget (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A₀ B₀ : ℝ, 0 ≤ A₀ → 0 ≤ B₀ → ∀ (τ δ : ℝ), 0 < τ → τ ≤ 1 → 0 ≤ δ → δ ≤ τ →
      ∀ (U V : M → Space), ContMDiff planeModel spaceModel ∞ U →
      ContMDiff planeModel spaceModel ∞ V →
      A.WeightedBound τ (m+1) (A₀*(δ*τ)) U →
      A.WeightedBound τ (m+1) (B₀*δ^2) V →
      A.TensorWeightedBound τ m (D*(2*A₀*B₀+B₀^2)*(δ^3/τ)) (linearMetricTensor U V + inducedTensor V) := by
  classical
  choose E hE he using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i (m+1)
  choose Q hQ hq using fun i : A.centers => A.planeWeight_square_bound i m
  obtain ⟨D,hD,hd⟩ := A.tensorPlaneRestore_bound m
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  let C := fun i : A.centers => L*E i
  let B := fun i : A.centers => 4*2^m*(C i)^2
  let K := fun i : A.centers => 2^m*Q i*B i
  have hC (i) : 0 ≤ C i := mul_nonneg (norm_nonneg _) (hE i)
  have hB' (i) : 0 ≤ B i := by
    have hc := hC i
    dsimp [B]
    positivity
  have hK (i) : 0 ≤ K i := by
    have hb := hB' i
    have hqi := hQ i
    dsimp [K]
    positivity
  have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
  refine ⟨D*∑ i, K i,mul_nonneg hD (Finset.sum_nonneg (fun i _ => hK i)),?_⟩
  intro A₀ B₀ hA hB τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV
  let S : ℝ := 2*A₀*B₀+B₀^2
  have hS : 0 ≤ S := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) hB) (sq_nonneg _)
  have hreadU (i) := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hU)
  have hreadV (i) := spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hV)
  have hbu (i) : WeightedEstimates.WeightedBound univ τ (m+1) ((C i*A₀)*δ*τ)
      (spaceCoordinates ∘ A.vectorPlaneRead i U) := by
    have hh := (he i U τ (A₀*(δ*τ)) hτ hτ1 (by positivity) hU hbU).linear
      uniqueDiffOn_univ hτ.le (A.vectorPlaneRead_smooth i hU).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  have hbv (i) : WeightedEstimates.WeightedBound univ τ (m+1) ((C i*B₀)*δ^2)
      (spaceCoordinates ∘ A.vectorPlaneRead i V) := by
    have hh := (he i V τ (B₀*δ^2) hτ hτ1 (by positivity) hV hbV).linear
      uniqueDiffOn_univ hτ.le (A.vectorPlaneRead_smooth i hV).contDiffOn
      spaceCoordinates.toContinuousLinearMap
    convert hh using 1 <;> dsimp [C,L]
    all_goals ring
  let T := fun i x => RealModes.realLinearizedTensor
      (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V) x +
      RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i V) x
  have hT (i) : ContDiff ℝ ∞ (T i) := contDiffOn_univ.mp
    ((RealModes.contDiffOn_realLinearizedTensor isOpen_univ (hreadU i).contDiffOn
      (hreadV i).contDiffOn).add (RealModes.contDiffOn_realMetricTensor isOpen_univ (hreadV i).contDiffOn))
  have hbT (i) : WeightedEstimates.WeightedBound univ τ m (B i*S*(δ^3/τ)) (T i) := by
    convert RealModes.weighted_cubic_remainder isOpen_univ hτ hδ hδτ
      (mul_nonneg (hC i) hA) (mul_nonneg (hC i) hB)
      (hreadU i).contDiffOn (hreadV i).contDiffOn (hbu i) (hbv i) using 1
    dsimp [B,S]
    ring
  have hprod (i) : WeightedEstimates.WeightedBound univ τ m
      ((∑ j, K j)*S*(δ^3/τ)) (fun x => (A.planeWeight i x)^2 • T i x) := by
    have hh := (hq i τ hτ hτ1).smul_real uniqueDiffOn_univ hτ.le (hQ i)
      (mul_nonneg (mul_nonneg (hB' i) hS) (by positivity))
      ((A.planeWeight_smooth i).pow 2).contDiffOn (hT i).contDiffOn (hbT i)
    apply hh.mono_const
    calc
      2^m*Q i*(B i*S*(δ^3/τ)) = K i*S*(δ^3/τ) := by dsimp [K]; ring
      _ ≤ (∑ j, K j)*S*(δ^3/τ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) hS) (by positivity)
  have hout := hd (fun i x => (A.planeWeight i x)^2 • T i x) τ
    ((∑ i, K i)*S*(δ^3/τ)) hτ hτ1 (by positivity)
    (fun i => ((A.planeWeight_smooth i).pow 2).smul (hT i)) hprod
  have heq : A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 • T i x) =
      linearMetricTensor U V + inducedTensor V := by
    have ht : (fun i x => (A.planeWeight i x)^2 • T i x) =
        (fun i x => (A.planeWeight i x)^2 • RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i U) (spaceCoordinates ∘ A.vectorPlaneRead i V) x) +
        (fun i x => (A.planeWeight i x)^2 •
          RealModes.realMetricTensor (spaceCoordinates ∘ A.vectorPlaneRead i V) x) := by
      funext i x
      exact smul_add _ _ _
    rw [ht,A.tensorPlaneRestore_add,A.linearMetric_from_chart_reads hU hV,A.metric_from_chart_reads hV]
  rw [heq] at hout
  convert hout using 1
  dsimp [S]
  ring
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
local instance finiteIncrementFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance finiteIncrementFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance finiteIncrementDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance finiteIncrementDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance finiteIncrementSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance finiteIncrementSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
local instance finiteIncrementIndexDecidable : DecidableEq (Σ i, ι i) := Classical.decEq _
public def finiteAtlasFreeMean
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ∀ x : M, CovariantTwoTensor x :=
  δ^2 • A.tensorPlaneRestore (fun i => chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) +
    chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u))
public noncomputable def finiteAtlasNonzero
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ∀ x : M, CovariantTwoTensor x := by
  classical
  exact A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 • RealModes.nonzeroPhaseSum τ
    (fun a : Σ i, ι i => A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) a.1 a.2))
    (fun a : Σ i, ι i => A.vectorPlaneRead k (A.finiteGlobalAmplitude d hρ δ q u a.1 a.2)) x)
lemma finiteAtlasNonzero_smooth
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (A.finiteAtlasNonzero d hρ δ q u x)) := by
  classical
  apply A.tensorPlaneRestore_smooth
  intro k
  apply ((A.planeWeight_smooth k).pow 2).smul
  apply RealModes.contDiff_nonzeroPhaseSum
  · intro a
    exact A.vectorPlaneRead_smooth k (restore_smooth (a.1 : M) (A.outer_smooth a.1)
      (A.outer_support a.1) (c a.1 a.2).smoothPhase)
  · intro a
    exact A.vectorPlaneRead_smooth k (restore_smooth (a.1 : M) (A.outer_smooth a.1)
      (A.outer_support a.1) ((d a.1 a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff)
lemma finite_atlas_metric_split
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u) =
      A.finiteAtlasFreeMean d hρ δ q u + A.finiteAtlasNonzero d hρ δ q u :=
by
  simpa only [finiteAtlasFreeMean,finiteAtlasNonzero] using
    A.finite_atlas_free_metric d hρ hδ hτ q u hK
end SmoothingAtlas
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem finite_atlas_increment_bound (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
      {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
      {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
      {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
      (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
      (_hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
      (F V : M → Space), ContMDiff planeModel spaceModel ∞ F → ContMDiff planeModel spaceModel ∞ V →
      ∀ H : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (H x)) →
      0 < τ → τ ≤ 1 → 0 < δ → δ ≤ τ → ∀ A₀ B₀ C₁ C₂ C₃ : ℝ,
      0 ≤ A₀ → 0 ≤ B₀ →
      let U := spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u
      A.WeightedBound τ (m+1) (A₀*(δ*τ)) U →
      A.WeightedBound τ (m+1) (B₀*δ^2) V →
      A.TensorWeightedBound τ m C₁ (linearMetricTensor F U) →
      A.TensorWeightedBound τ m C₂ (linearMetricTensor F V + A.finiteAtlasNonzero d hρ δ q u) →
      A.TensorWeightedBound τ m C₃ (A.finiteAtlasFreeMean d hρ δ q u - δ^2 • H) →
      A.TensorWeightedBound τ m (C₁+C₂+C₃+D*(2*A₀*B₀+B₀^2)*(δ^3/τ))
        (inducedTensor (F+(U+V)) - inducedTensor F - δ^2 • H) := by
  obtain ⟨D,hD,hd⟩ := A.global_cubic_remainder_uniform_budget m
  refine ⟨D,hD,?_⟩
  intro ι _ n P G hG φ K τ s c r ρ R reference d hρ δ q u hK F V hF hV H hH hτ hτ1 hδ hδτ A₀ B₀ C₁ C₂ C₃ hA hB
  dsimp only
  intro hbU hbV h₁ h₂ h₃
  let U := spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u
  let T := A.finiteAtlasFreeMean d hρ δ q u
  let O := A.finiteAtlasNonzero d hρ δ q u
  have hU : ContMDiff planeModel spaceModel ∞ U :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (A.finiteAtlasFreeOscillation_smooth d hρ δ q u)
  have hO := A.finiteAtlasNonzero_smooth d hρ δ q u
  have hm : inducedTensor U = T+O := A.finite_atlas_metric_split d hρ hδ.ne' hτ.ne' q u hK
  have hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (T x)) := by
    have he : T = inducedTensor U-O := eq_sub_of_add_eq hm.symm
    rw [he]
    exact (A.inducedTensor_smooth hU).sub_section hO
  have hs₁ := A.linearMetricTensor_smooth hF hU
  have hs₂ := (A.linearMetricTensor_smooth hF hV).add_section hO
  have hs₃ := hT.sub_section (hH.const_smul_section (a := δ^2))
  have hs₄ := (A.linearMetricTensor_smooth hU hV).add_section (A.inducedTensor_smooth hV)
  have hout := A.tensorWeightedBound_add ((hs₁.add_section hs₂).add_section hs₃) hs₄ hτ.le
    (A.tensorWeightedBound_add (hs₁.add_section hs₂) hs₃ hτ.le
      (A.tensorWeightedBound_add hs₁ hs₂ hτ.le h₁ h₂) h₃)
    (hd A₀ B₀ hA hB τ δ hτ hτ1 hδ.le hδτ U V hU hV hbU hbV)
  have he : inducedTensor (F+(U+V))-inducedTensor F-δ^2 • H =
      (linearMetricTensor F U+(linearMetricTensor F V+O)+(T-δ^2 • H))+
        (linearMetricTensor U V+inducedTensor V) := by
    funext x
    ext v w
    have hmean := congrArg (fun t : ∀ x : M, CovariantTwoTensor x => t x v w) hm
    have hid := inducedForm_free_forced ((hF x).mdifferentiableAt (by simp))
      ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp)) v w (δ^2*H x v w)
    change inducedForm (F+(U+V)) x v w-inducedForm F x v w-δ^2*H x v w =
      (linearMetricForm F U x v w+(linearMetricForm F V x v w+O x v w)+(T x v w-δ^2*H x v w))+
        (linearMetricForm U V x v w+inducedForm V x v w)
    change inducedForm U x v w=T x v w+O x v w at hmean
    linarith only [hid,hmean]
  rw [he]
  exact hout
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open RealModes
public def gridInteractionCount (n : ℝ) : ℝ := n+2*n^2
lemma gridInteractionCount_nonneg {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ gridInteractionCount n := by unfold gridInteractionCount; positivity
lemma gridInteractionCount_mono {n N : ℝ} (hn : 0 ≤ n) (h : n ≤ N) :
    gridInteractionCount n ≤ gridInteractionCount N := by
  unfold gridInteractionCount
  gcongr
public def gridIncrementSize (α β : ℕ → ℝ → ℝ) (H : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  α m x*H x+β m x*gridInteractionCount (H x)
public def gridIncrementError (α β γ ζ T : ℕ → ℝ → ℝ) (D : ℕ → ℝ) (H : ℝ → ℝ)
    (m : ℕ) (x : ℝ) : ℝ :=
  ζ m x*H x+γ m x*gridInteractionCount (H x)+T m x+
    D m*(2*(α (m+1) x*H x)*(β (m+1) x*gridInteractionCount (H x))+
      (β (m+1) x*gridInteractionCount (H x))^2)
lemma gridInteractionCount_polynomial {H : ℝ → ℝ} (hH : HasPolynomialBound H) :
    HasPolynomialBound (fun x => gridInteractionCount (H x)) :=
  hH.add ((polynomialBound_const (by norm_num : (0:ℝ) ≤ 2)).mul (hH.pow 2))
lemma gridIncrementSize_polynomial (α β : ℕ → ℝ → ℝ) (H : ℝ → ℝ)
    (hα : ∀ m, HasPolynomialBound (α m)) (hβ : ∀ m, HasPolynomialBound (β m))
    (hH : HasPolynomialBound H) (m : ℕ) :
    HasPolynomialBound (gridIncrementSize α β H m) :=
  ((hα m).mul hH).add ((hβ m).mul (gridInteractionCount_polynomial hH))
lemma gridIncrementError_polynomial (α β γ ζ T : ℕ → ℝ → ℝ) (D : ℕ → ℝ) (H : ℝ → ℝ)
    (hα : ∀ m, HasPolynomialBound (α m)) (hβ : ∀ m, HasPolynomialBound (β m))
    (hγ : ∀ m, HasPolynomialBound (γ m)) (hζ : ∀ m, HasPolynomialBound (ζ m))
    (hT : ∀ m, HasPolynomialBound (T m)) (hD : ∀ m, 0 ≤ D m)
    (hH : HasPolynomialBound H) (m : ℕ) :
    HasPolynomialBound (gridIncrementError α β γ ζ T D H m) := by
  have hN := gridInteractionCount_polynomial hH
  exact ((((hζ m).mul hH).add ((hγ m).mul hN)).add (hT m)).add
    ((polynomialBound_const (hD m)).mul
      ((((polynomialBound_const (by norm_num : (0:ℝ) ≤ 2)).mul ((hα (m+1)).mul hH)).mul
        ((hβ (m+1)).mul hN)).add (((hβ (m+1)).mul hN).pow 2)))
lemma gridIncrementSize_bound {a b n N δ τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ n) (hnN : n ≤ N)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ) :
    (a*n+b*gridInteractionCount n)*(δ*τ) ≤
      (a*N+b*gridInteractionCount N)*(δ*τ) := by
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ hτ)
  exact add_le_add (mul_le_mul_of_nonneg_left hnN ha)
    (mul_le_mul_of_nonneg_left (gridInteractionCount_mono hn hnN) hb)
lemma gridIncrementError_bound {a b c d t D n N δ τ η : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hD : 0 ≤ D) (hn : 0 ≤ n) (hnN : n ≤ N)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hδτ : δ ≤ τ) (hτ1 : τ ≤ 1) (hη : 0 ≤ η) :
    η*(d*n*(δ*τ)+c*gridInteractionCount n*δ^2)+δ^2*t*η+
      D*(2*(a*n)*(b*gridInteractionCount n)+(b*gridInteractionCount n)^2)*(δ^3/τ) ≤
    (d*N+c*gridInteractionCount N+t+
      D*(2*(a*N)*(b*gridInteractionCount N)+(b*gridInteractionCount N)^2)) *
      (δ*η+δ^3/τ) := by
  have hN : 0 ≤ N := hn.trans hnN
  have hnq := gridInteractionCount_nonneg hn
  have hNq := gridInteractionCount_nonneg hN
  have hq := gridInteractionCount_mono hn hnN
  have hδ1 : δ ≤ 1 := hδτ.trans hτ1
  have hdt : δ*τ ≤ δ := mul_le_of_le_one_right hδ hτ1
  have hdsq : δ^2 ≤ δ := by nlinarith
  have hdn : d*n ≤ d*N := mul_le_mul_of_nonneg_left hnN hd
  have hcq : c*gridInteractionCount n ≤ c*gridInteractionCount N :=
    mul_le_mul_of_nonneg_left hq hc
  have hfirst : d*n*(δ*τ)+c*gridInteractionCount n*δ^2+δ^2*t ≤
      (d*N+c*gridInteractionCount N+t)*δ := by
    calc
      _ ≤ (d*N)*δ+(c*gridInteractionCount N)*δ+δ*t := by
        apply add_le_add
        · exact add_le_add (mul_le_mul hdn hdt (mul_nonneg hδ hτ.le) (mul_nonneg hd hN))
            (mul_le_mul hcq hdsq (sq_nonneg δ) (mul_nonneg hc hNq))
        · exact mul_le_mul_of_nonneg_right hdsq ht
      _ = _ := by ring
  have han : a*n ≤ a*N := mul_le_mul_of_nonneg_left hnN ha
  have hbn : b*gridInteractionCount n ≤ b*gridInteractionCount N :=
    mul_le_mul_of_nonneg_left hq hb
  have hcubic : 2*(a*n)*(b*gridInteractionCount n)+(b*gridInteractionCount n)^2 ≤
      2*(a*N)*(b*gridInteractionCount N)+(b*gridInteractionCount N)^2 := by
    gcongr
  let A := d*N+c*gridInteractionCount N+t
  let B := D*(2*(a*N)*(b*gridInteractionCount N)+(b*gridInteractionCount N)^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv : 0 ≤ δ^3/τ := div_nonneg (pow_nonneg hδ 3) hτ.le
  calc
    _ = η*(d*n*(δ*τ)+c*gridInteractionCount n*δ^2+δ^2*t)+
        D*(2*(a*n)*(b*gridInteractionCount n)+(b*gridInteractionCount n)^2)*(δ^3/τ) := by ring
    _ ≤ η*(A*δ)+B*(δ^3/τ) := add_le_add
      (mul_le_mul_of_nonneg_left hfirst hη)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcubic hD) hv)
    _ = A*(δ*η)+B*(δ^3/τ) := by ring
    _ ≤ A*(δ*η+δ^3/τ)+B*(δ*η+δ^3/τ) := add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) hA)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hδ hη)) hB)
    _ = _ := by dsimp [A,B]; ring
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.WeightedEstimates
lemma WeightedBound.to_unit_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {s C : ℝ} {m : ℕ}
    {f : E → F} (hb : WeightedBound U s m C f) (hs : 0 < s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C) : WeightedBound U 1 m (C/s^m) f := by
  intro j hj x hx
  simp only [one_pow,one_mul]
  exact (hb.deriv_le hs hj hx).trans (div_le_div_of_nonneg_left hC
    (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hj))
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.PhaseGrid
open WeightedEstimates JetPolynomial
public def supportedNormalizedCutoff {K : Compacts Base} (f : SupportedField (F := ℝ) K)
    {a : Finset Index} {h : ℝ} (hh : 0 < h) (hK : (K : Set Base) ⊆ coverRegion a h)
    (k : Index) : SupportedField (F := ℝ) K := by
  refine ⟨fun x => f x * normalizedCutoff a h k x,?_,?_⟩
  · apply contDiff_of_tsupport_subset (coverRegion_open a h)
      ((tsupport_mul_subset_left.trans f.tsupport_subset).trans hK)
    exact f.contDiff.contDiffOn.mul
      (normalizedCutoff_smooth hh (fun y hy => coverRegion_covers a h hy) k)
  · intro x hx
    change f x * normalizedCutoff a h k x = 0
    simp only [f.zero_on_compl hx,Pi.zero_apply,zero_mul]
@[simp] lemma supportedNormalizedCutoff_apply {K : Compacts Base}
    (f : SupportedField (F := ℝ) K) {a : Finset Index} {h : ℝ}
    (hh : 0 < h) (hK : (K : Set Base) ⊆ coverRegion a h) (k : Index) (x : Base) :
    supportedNormalizedCutoff f hh hK k x = f x * normalizedCutoff a h k x := rfl
theorem supported_normalized_cutoff_bounds :
    ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    ∀ {K : Compacts Base} (f : SupportedField (F := ℝ) K)
      {a : Finset Index} {h : ℝ} (hh : 0 < h) (_hh1 : h ≤ 1)
      (hK : (K : Set Base) ⊆ coverRegion a h) (P : ℕ → ℝ),
      (∀ m, 0 ≤ P m) → (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 m (P m) f) →
      ∀ k m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 m (C m*P m/h^m)
        (supportedNormalizedCutoff f hh hK k) := by
  obtain ⟨C,hC,hb⟩ := normalizedCutoff_weighted_bounds
  refine ⟨fun m => 2^m*C m,fun m => one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (hC m),?_⟩
  intro K f a h hh hh1 hK P hP hf k m
  let U := coverRegion a h
  have hU : IsOpen U := coverRegion_open a h
  have hnorm := hb h hh a U hU (fun x hx => coverRegion_covers a h hx) k m
  have hsm := normalizedCutoff_smooth hh (fun x hx => coverRegion_covers a h hx) k
  have hprod := ((hf m).shrink_scale hh.le hh1).restrict_open hU
  have hmul := hprod.real_mul hU.uniqueDiffOn hh.le (hP m)
    (zero_le_one.trans (hC m)) f.contDiff.contDiffOn hsm hnorm
  have hd : WeightedBound U h m (2^m*P m*C m) (supportedNormalizedCutoff f hh hK k) :=
    hmul
  have hprod : 0 ≤ 2^m*P m*C m :=
    mul_nonneg (mul_nonneg (by positivity) (hP m)) (zero_le_one.trans (hC m))
  have hall := hd.extend_support hU
    ((supportedNormalizedCutoff f hh hK k).tsupport_subset.trans hK) hprod
  convert hall.to_unit_scale hh hh1 hprod using 1
  ring
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4
open WeightedEstimates
namespace RealModes
open SmallModes
theorem realTwoJet_prefix_bound_on {U : Set Base} (hU : IsOpen U)
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {s C : ℝ} {m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ j ≤ m + 2, WeightedBound U 1 j (C / s ^ (j - 2)) F) :
    WeightedBound U s m C (realTwoJet F) := by
  have hfirst (v : Base) (hv : ‖v‖ = 1) (j : ℕ) (hj : j ≤ m + 1) :
      WeightedBound U 1 j (C / s ^ (j - 1)) (coordDeriv v F) := by
    have hh := (hb (j + 1) (by omega)).directional hU zero_lt_one hF.contDiffOn v
    change WeightedBound U 1 j (C / s ^ (j - 1)) (fun x => fderiv ℝ F x v)
    have he : j + 1 - 2 = j - 1 := by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hfirst' (v : Base) (hv : ‖v‖ = 1) :
      WeightedBound U s m C (coordDeriv v F) := by
    apply directional_of_prefix hU hF hs hC _ v hv.le
    intro j hj
    apply (hb j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hsecond (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      WeightedBound U s m C (coordDeriv v (coordDeriv w F)) :=
    directional_of_prefix hU (contDiff_real_coordDeriv hF w) hs hC (hfirst w hw) v hv.le
  have hx : ‖dx‖ = 1 := by simp [dx]
  have hy : ‖dy‖ = 1 := by simp [dy]
  change WeightedBound U s m C (fun x i => realTwoJet F x i)
  apply WeightedBound.pi hU.uniqueDiffOn hs hC
  · intro i
    fin_cases i <;> first
      | exact (contDiff_real_coordDeriv hF _).contDiffOn
      | exact (contDiff_real_coordDeriv (contDiff_real_coordDeriv hF _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hfirst' dx hx
    · exact hfirst' dy hy
    · exact hsecond dx dx hx hx
    · exact hsecond dx dy hx hy
    · exact hsecond dy dy hy hy
end RealModes
namespace JetPolynomial.Perturbation
open RealModes PhaseGeometry
theorem local_realTwoJet_comp_prefix_bound
    {T : SmallModes.Base → Base} (hT : ContDiff ℝ ∞ T)
    (K : Compacts SmallModes.Base) {V : Set SmallModes.Base} (hV : IsOpen V)
    (hVK : V ⊆ K) {U₀ : Set Base} (hU₀ : IsOpen U₀)
    (hTU : MapsTo T V U₀) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (G : Base → Space), ContDiff ℝ ∞ G → ∀ s C : ℝ,
      0 < s → s ≤ 1 → 0 ≤ C →
      (∀ j ≤ m + 2, WeightedBound U₀ 1 j (C / s ^ (j - 2)) G) →
      WeightedBound V s m (D * C) (realTwoJet (G ∘ T)) := by
  obtain ⟨B,hB,hb⟩ := compact_local_weighted_bound hV isOpen_univ K.isCompact hVK
    (subset_univ _) hT.contDiffOn (m + 2)
  let D : ℝ := ((m + 2).factorial : ℝ) * B ^ (m + 2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 2))) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro G hG s C hs hs1 hC hp
  apply realTwoJet_prefix_bound_on hV (hG.comp hT) hs hs1
    (mul_nonneg (zero_le_one.trans hD) hC)
  intro j hj
  have hc (k : ℕ) (_ : 1 ≤ k) (hkj : k ≤ j) (x : SmallModes.Base) (hx : x ∈ V) :
      ‖iteratedFDerivWithin ℝ k T V x‖ ≤ B := by
    simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl k (hkj.trans hj) x hx
  have hh := (hp j hj).comp_coordinates hV.uniqueDiffOn hU₀.uniqueDiffOn zero_lt_one le_rfl
    hB (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hG.contDiffOn hTU hc
  apply hh.mono_const
  calc
    (j.factorial : ℝ) * (C / s ^ (j - 2)) * B ^ j =
        ((j.factorial : ℝ) * B ^ j) * C / s ^ (j - 2) := by ring
    _ ≤ D * C / s ^ (j - 2) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_right _ hC
      dsimp [D]
      gcongr
theorem linear_phase_twoJet_profiles {ι : Type*}
    (ξ : ι → SmallModes.Base) (hξ : ∀ i, ξ i ≠ 0)
    (U : ι → Set SmallModes.Base) (hU : ∀ i, IsOpen (U i))
    (K : ι → Compacts SmallModes.Base) (hUK : ∀ i, U i ⊆ K i)
    {U₀ : Set Base} (hU₀ : IsOpen U₀)
    (hinto : ∀ i x, x ∈ U i → planeCoordinateIsometry.symm x ∈ U₀)
    (Pjet : ℕ → ℝ) (hPjet : ∀ m, 0 ≤ Pjet m) :
    ∃ H : ι → ℕ → ℝ, (∀ i m, 1 ≤ H i m) ∧
      ∀ (G : Base → Space), ContDiff ℝ ∞ G → ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∀ m j, j ≤ m + 2 → WeightedBound U₀ 1 j (Pjet m / s ^ (j - 2)) G) →
      ∀ i m, WeightedBound (linearPhaseChart (ξ i) (hξ i) (U i) (hU i)).target
        s m (H i m) (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
          (linearPhaseChart (ξ i) (hξ i) (U i) (hU i)).symm)) := by
  classical
  let e := fun i => linearPhaseChart (ξ i) (hξ i) (U i) (hU i)
  let T := fun i => planeCoordinateIsometry.symm ∘ (e i).symm
  let KV := fun i => (K i).map (e i) (linearPhaseChart_smooth (ξ i) (hξ i) (U i) (hU i)).1.continuous
  have hT (i : ι) : ContDiff ℝ ∞ (T i) :=
    planeCoordinateIsometry.symm.contDiff.comp
      (linearPhaseChart_smooth (ξ i) (hξ i) (U i) (hU i)).2
  have hVK (i : ι) : (e i).target ⊆ KV i := by
    exact image_mono (hUK i)
  have hTU (i : ι) : MapsTo (T i) (e i).target U₀ := by
    intro x hx
    exact hinto i ((e i).symm x) ((e i).map_target hx)
  choose D hD hd using fun i m => local_realTwoJet_comp_prefix_bound (hT i)
    (KV i) (e i).open_target (hVK i) hU₀ (hTU i) m
  let H := fun i m => 1 + D i m * Pjet m
  refine ⟨H,?_,?_⟩
  · intro i m
    exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hD i m)) (hPjet m))
  · intro G hG s hs hs1 hp i m
    have hh := hd i m G hG s (Pjet m) hs hs1 (hPjet m) (hp m)
    apply (show WeightedBound (e i).target s m (D i m * Pjet m)
      (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘ (e i).symm)) from hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
end JetPolynomial.Perturbation
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
lemma norm_le_sqrt_dot_self (V : RVec 4) : ‖V‖ ≤ Real.sqrt (V ⬝ᵥ V) := by
  have hd : 0 ≤ V ⬝ᵥ V := Finset.sum_nonneg fun i _ => mul_self_nonneg (V i)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hd,Real.norm_eq_abs,sq_abs]
  simpa only [pow_two,dotProduct] using
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (V j)) (Finset.mem_univ i))
lemma norm_inv_dot_self_le {V : RVec 4} {b : ℝ} (hb : 0 < b) (hV : b ≤ ‖V‖) :
    ‖(V ⬝ᵥ V)⁻¹‖ ≤ (b^2)⁻¹ := by
  have hd : 0 ≤ V ⬝ᵥ V := Finset.sum_nonneg fun i _ => mul_self_nonneg (V i)
  have hs : b ≤ Real.sqrt (V ⬝ᵥ V) := hV.trans (norm_le_sqrt_dot_self V)
  have hsq : b^2 ≤ V ⬝ᵥ V := by
    nlinarith [Real.sq_sqrt hd]
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hd)]
  exact (inv_le_inv₀ ((sq_pos_of_pos hb).trans_le hsq) (sq_pos_of_pos hb)).mpr hsq
theorem frame_bounds_of_geometric_margins (m : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧
      ∀ {U : Set Base} {F : RField 4}, ContDiff ℝ ∞ F → RealModeDomain F U →
      ∀ {s B c b : ℝ}, 0 < s → 1 ≤ B → 0 < c → 0 < b →
      c⁻¹ ≤ B → (b^2)⁻¹ ≤ B → WeightedBound U s m B (realTwoJet F) →
      (∀ x ∈ U, c ≤ NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x)) →
      (∀ x ∈ U, b ≤ ‖realSecond F x‖) →
      ReconstructionCoefficientBound (fun x => complexify (F x)) U s m (A*B^d) ∧
      WeightedBound U s m (A*B^d) (freeNormal F) := by
  obtain ⟨d,A,hA,hbound⟩ := polynomial_frame_envelope m
  refine ⟨d,A,hA,?_⟩
  intro U F hF hU s B c b hs hB hc hb hcB hbB hjet hG hN
  apply hbound hF hU hs hB hjet
  · intro x hx
    have hg := hc.trans_le (hG x hx)
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg)]
    exact ((inv_le_inv₀ hg hc).mpr (hG x hx)).trans hcB
  · intro x hx
    exact (norm_inv_dot_self_le hb (hN x hx)).trans hbB
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry
lemma phase_length_sq_le {ξ : Base} {C : ℝ} (hC : 0 ≤ C) (hξ : ‖ξ‖ ≤ C) :
    ξ.1^2+ξ.2^2 ≤ 2*C^2 := by
  have h1 : |ξ.1| ≤ C := by
    exact (show |ξ.1| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_fst_le ξ).trans hξ
  have h2 : |ξ.2| ≤ C := by
    exact (show |ξ.2| ≤ ‖ξ‖ by simpa only [Real.norm_eq_abs] using norm_snd_le ξ).trans hξ
  have hs1 := (sq_le_sq₀ (abs_nonneg ξ.1) hC).mpr h1
  have hs2 := (sq_le_sq₀ (abs_nonneg ξ.2) hC).mpr h2
  rw [sq_abs] at hs1 hs2
  linarith
lemma gramDet_phase {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {ξ : Base} (hξ : ξ ≠ 0) (p : Base) :
    NormalFrame.gramDet (coordDeriv dx (F ∘ (phaseEquiv ξ hξ).symm) p)
      (coordDeriv dy (F ∘ (phaseEquiv ξ hξ).symm) p) =
      ((ξ.1^2+ξ.2^2)⁻¹)^2 * NormalFrame.gramDet
        (coordDeriv dx F ((phaseEquiv ξ hξ).symm p))
        (coordDeriv dy F ((phaseEquiv ξ hξ).symm p)) := by
  have hdet : ((phaseEquiv ξ hξ).symm dx).1 * ((phaseEquiv ξ hξ).symm dy).2 -
      ((phaseEquiv ξ hξ).symm dx).2 * ((phaseEquiv ξ hξ).symm dy).1 =
      (ξ.1^2+ξ.2^2)⁻¹ := by
    have hn := (covector_length_sq_pos hξ).ne'
    simp only [phaseEquiv_symm_apply,dx,dy]
    field_simp
    ring
  have hh := gramDet_comp_linear hF (phaseEquiv ξ hξ).symm.toContinuousLinearMap p
  simp only [ContinuousLinearEquiv.coe_coe] at hh
  exact hh.trans (by rw [hdet])
theorem inverse_gram_phase_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {ξ : Base} (hξ : ξ ≠ 0) {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hξC : ‖ξ‖ ≤ C) (p : Base)
    (hG : ‖(NormalFrame.gramDet (coordDeriv dx F ((phaseEquiv ξ hξ).symm p))
      (coordDeriv dy F ((phaseEquiv ξ hξ).symm p)))⁻¹‖ ≤ K) :
    ‖(NormalFrame.gramDet (coordDeriv dx (F ∘ (phaseEquiv ξ hξ).symm) p)
      (coordDeriv dy (F ∘ (phaseEquiv ξ hξ).symm) p))⁻¹‖ ≤ 4*C^4*K := by
  rw [gramDet_phase hF hξ,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ K*(2*C^2)^2 := mul_le_mul hG
      (pow_le_pow_left₀ (by positivity) (phase_length_sq_le hC hξC) 2) (sq_nonneg _) hK
    _ = _ := by ring
theorem inverse_normal_phase_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {ξ : Base} (hξ : ξ ≠ 0) {C K : ℝ} (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (hξC : ‖ξ‖ ≤ C) (p : Base)
    (hImm : Function.Injective (fderiv ℝ F ((phaseEquiv ξ hξ).symm p)))
    (hS : secondQuadratic (realSecondTensor F ((phaseEquiv ξ hξ).symm p)) (-ξ.2,ξ.1) ≠ 0)
    (hN : ‖secondQuadratic (realSecondTensor F ((phaseEquiv ξ hξ).symm p)) (-ξ.2,ξ.1)‖⁻¹ ≤ K) :
    ‖(realSecond (F ∘ (phaseEquiv ξ hξ).symm) p ⬝ᵥ
      realSecond (F ∘ (phaseEquiv ξ hξ).symm) p)⁻¹‖ ≤ 16*C^8*K^2 := by
  let S := secondQuadratic (realSecondTensor F ((phaseEquiv ξ hξ).symm p)) (-ξ.2,ξ.1)
  have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hS
  have hSi : ‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2 := by
    have hh := norm_inv_dot_self_le hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [realSecond_phase hF hξ p hImm,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,inv_pow,inv_inv,norm_mul,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ K^2*((2*C^2)^2)*((2*C^2)^2) := by
      gcongr
      · exact phase_length_sq_le hC hξC
      · exact phase_length_sq_le hC hξC
    _ = _ := by ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4
namespace WeightedEstimates
open SmallModes
theorem WeightedBound.comp_linear_equiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {f : Base → E} {s C D : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (L : Base ≃L[ℝ] Base) (hD : 1 ≤ D) (hL : ‖L.toContinuousLinearMap‖ ≤ D)
    (hb : WeightedBound U s m C f) :
    WeightedBound (L ⁻¹' U) s m (C*D^m) (f ∘ L) := by
  intro j hj x hx
  rw [L.iteratedFDerivWithin_comp_right f hU hx j]
  have hn := (iteratedFDerivWithin ℝ j f U (L x)).norm_compContinuousLinearMap_le
    (fun _ => L.toContinuousLinearMap)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hn
  calc
    _ ≤ s^j*(‖iteratedFDerivWithin ℝ j f U (L x)‖*‖L.toContinuousLinearMap‖^j) :=
      mul_le_mul_of_nonneg_left hn (pow_nonneg hs _)
    _ = (s^j*‖iteratedFDerivWithin ℝ j f U (L x)‖)*‖L.toContinuousLinearMap‖^j := by ring
    _ ≤ C*D^m := mul_le_mul (hb j hj (L x) hx)
      ((pow_le_pow_left₀ (norm_nonneg _) hL j).trans (pow_le_pow_right₀ hD hj))
      (pow_nonneg (norm_nonneg _) _) hC
end WeightedEstimates
namespace RealModes
open SmallModes WeightedEstimates
theorem realTwoJet_linear_prefix_bound {U : Set Base} (hU : IsOpen U)
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {s C D : ℝ} {m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (L : Base ≃L[ℝ] Base) (hD : 1 ≤ D) (hL : ‖L.toContinuousLinearMap‖ ≤ D)
    (hb : ∀ j ≤ m+2, WeightedBound U 1 j (C/s^(j-2)) F) :
    WeightedBound (L ⁻¹' U) s m (C*D^(m+2)) (realTwoJet (F ∘ L)) := by
  apply realTwoJet_prefix_bound_on (hU.preimage L.continuous) (hF.comp L.contDiff) hs hs1
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) _))
  intro j hj
  have hh := (hb j hj).comp_linear_equiv hU.uniqueDiffOn zero_le_one
    (div_nonneg hC (pow_nonneg hs.le _)) L hD hL
  apply hh.mono_const
  calc
    C/s^(j-2)*D^j = (C*D^j)/s^(j-2) := by ring
    _ ≤ (C*D^(m+2))/s^(j-2) := by
      gcongr
end RealModes
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry WeightedEstimates
public def phaseFrameInputBudget (m : ℕ) (B : ℝ) : ℝ :=
  1+B*B^(m+2)+4*B^5+16*B^10
lemma phaseFrameInputBudget_polynomial (m : ℕ) :
    HasPolynomialBound (phaseFrameInputBudget m) := by
  unfold phaseFrameInputBudget
  repeat first
    | exact polynomialBound_id
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
theorem polynomial_phase_frame_bound (m : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ {F : RField 4} {U : Set Base}, ContDiff ℝ ∞ F → IsOpen U →
    ∀ {ξ : Base} (hξ : ξ ≠ 0) {s B : ℝ}, 0 < s → s ≤ 1 → 1 ≤ B →
      ‖ξ‖ ≤ B → ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ B →
      (∀ j ≤ m+2, WeightedBound U 1 j (B/s^(j-2)) F) →
      (∀ x ∈ U, Function.Injective (fderiv ℝ F x)) →
      (∀ x ∈ U, Good (realSecondTensor F x) ξ) →
      (∀ x ∈ U, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B) →
      (∀ x ∈ U, ‖secondQuadratic (realSecondTensor F x) (-ξ.2,ξ.1)‖⁻¹ ≤ B) →
      ReconstructionCoefficientBound
        (fun x => complexify ((F ∘ (phaseEquiv ξ hξ).symm) x))
        ((phaseEquiv ξ hξ).symm ⁻¹' U) s m (A*B^d) ∧
      WeightedBound ((phaseEquiv ξ hξ).symm ⁻¹' U) s m (A*B^d)
        (freeNormal (F ∘ (phaseEquiv ξ hξ).symm)) := by
  obtain ⟨q,C,hC,hframe⟩ := polynomial_frame_envelope m
  obtain ⟨d,A,hA,hpoly⟩ := (polynomialBound_const (zero_le_one.trans hC)).mul
    ((phaseFrameInputBudget_polynomial m).pow q)
  refine ⟨d,A,hA,?_⟩
  intro F U hF hU ξ hξ s B hs hs1 hB hξB heB hprefix hImm hgood hG hN
  have hB0 := zero_le_one.trans hB
  let S := phaseFrameInputBudget m B
  have hterms : 1 ≤ S ∧ B*B^(m+2) ≤ S ∧ 4*B^5 ≤ S ∧ 16*B^10 ≤ S := by
    have h1 : 0 ≤ B*B^(m+2) := by positivity
    have h2 : 0 ≤ 4*B^5 := by positivity
    have h3 : 0 ≤ 16*B^10 := by positivity
    dsimp [S,phaseFrameInputBudget]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hjet := (realTwoJet_linear_prefix_bound hU hF hs hs1 hB0
    (phaseEquiv ξ hξ).symm hB heB hprefix).mono_const hterms.2.1
  have hset : (phaseEquiv ξ hξ) '' U = (phaseEquiv ξ hξ).symm ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply] using hy
    · intro hx
      exact ⟨(phaseEquiv ξ hξ).symm x,hx,(phaseEquiv ξ hξ).apply_symm_apply x⟩
  have hdomain := realModeDomain_phase hF hU hξ hImm hgood
  rw [hset] at hdomain
  obtain ⟨hcoeff,hfree⟩ := hframe (hF.comp (phaseEquiv ξ hξ).symm.contDiff)
    hdomain hs hterms.1 hjet
    (fun x hx => (inverse_gram_phase_bound hF hξ hB0 hB0 hξB x (hG _ hx)).trans
      (by linarith [hterms.2.2.1]))
    (fun x hx => (inverse_normal_phase_bound hF hξ hB0 hB0 hξB x (hImm _ hx)
      (hgood _ hx).2 (hN _ hx)).trans
      (by linarith [hterms.2.2.2]))
  have hout : C*S^q ≤ A*B^d := (hpoly B hB).2
  exact ⟨hcoeff.mono_const hout,hfree.mono_const hout⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
lemma phaseEquiv_norm_le (ξ : Base) (hξ : ξ ≠ 0) :
    ‖(phaseEquiv ξ hξ).toContinuousLinearMap‖ ≤ 2*‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖phaseEquiv ξ hξ v‖ ≤ 2*‖ξ‖*‖v‖
  rw [phaseEquiv_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  have hξ1 : |ξ.1| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le ξ
  have hξ2 : |ξ.2| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le ξ
  have hv1 : |v.1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le v
  have hv2 : |v.2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le v
  constructor
  · calc
      _ ≤ |ξ.1*v.1|+|ξ.2*v.2| := abs_add_le _ _
      _ ≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ := by rw [abs_mul, abs_mul]; gcongr
      _ = _ := by ring
  · calc
      _ ≤ |(-ξ.2)*v.1|+|ξ.1*v.2| := abs_add_le _ _
      _ ≤ ‖ξ‖*‖v‖+‖ξ‖*‖v‖ := by rw [abs_mul, abs_neg, abs_mul]; gcongr
      _ = _ := by ring
lemma positive_order_linear_derivative_le (L : Base →L[ℝ] Base)
    {U : Set Base} (hU : IsOpen U) {j : ℕ} (hj : 1 ≤ j) {x : Base} (hx : x ∈ U) :
    ‖iteratedFDerivWithin ℝ j L U x‖ ≤ ‖L‖ := by
  rw [iteratedFDerivWithin_of_isOpen j hU hx]
  cases j with
  | zero => omega
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
    rw [he]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ j =>
      rw [iteratedFDeriv_succ_const]
      simpa only [Pi.zero_apply, norm_zero] using norm_nonneg L
lemma linearPhaseChart_derivative_bound {ξ : Base} (hξ : ξ ≠ 0)
    {U : Set Base} (hU : IsOpen U) {j : ℕ} (hj : 1 ≤ j) {x : Base} (hx : x ∈ U) :
    ‖iteratedFDerivWithin ℝ j (linearPhaseChart ξ hξ U hU) U x‖ ≤ 2*‖ξ‖ :=
  (positive_order_linear_derivative_le (phaseEquiv ξ hξ).toContinuousLinearMap hU hj hx).trans
    (phaseEquiv_norm_le ξ hξ)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates PhaseGeometry RealModes
public def phaseCutoffBudget (m : ℕ) (C J W : ℝ) : ℝ := W*((m.factorial : ℝ)*C*J^m)
lemma phaseCutoffBudget_polynomial (m : ℕ) {C J W : ℝ → ℝ}
    (hC : HasPolynomialBound C) (hJ : HasPolynomialBound J) (hW : HasPolynomialBound W) :
    HasPolynomialBound (fun x => phaseCutoffBudget m (C x) (J x) (W x)) :=
  hW.mul (((polynomialBound_const (Nat.cast_nonneg m.factorial)).mul hC).mul (hJ.pow m))
theorem linear_phase_cutoff_bound {U : Set SmallModes.Base} (hU : IsOpen U)
    {ξ : SmallModes.Base} (hξ : ξ ≠ 0) (K : Compacts SmallModes.Base)
    (hK : (K : Set SmallModes.Base) ⊆ U) {s : ℝ≥0} {C J W w : ℝ} {m : ℕ}
    (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) (hC : 0 ≤ C) (hJ : 1 ≤ J)
    (hi : ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ J) (hw : |w⁻¹| ≤ W)
    (f : SupportedField (F := ℝ) K) (hf : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (phaseCutoffBudget m C J W)
      (w⁻¹ • chartPush (linearPhaseChart ξ hξ U hU)
        (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn K hK f) := by
  let e := linearPhaseChart ξ hξ U hU
  let g := chartPush e (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn K hK f
  have hj (j : ℕ) (hj : 1 ≤ j) (_hjm : j ≤ m) (y : SmallModes.Base) (hy : y ∈ e.target) :
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ J :=
    (positive_order_linear_derivative_le (phaseEquiv ξ hξ).symm.toContinuousLinearMap
      e.open_target hj hy).trans hi
  have hseminorm := chartPush_bound e
    (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn K hK hs hs1 hJ hj f
  have hpush : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m ((m.factorial : ℝ)*C*J^m) g := by
    apply (weightedBound_of_supportedSeminorm s m g).mono_const
    exact hseminorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (supportedSeminorm_le_of_weightedBound hs hC f hf)
        (Nat.cast_nonneg _)) (pow_nonneg (zero_le_one.trans hJ) _))
  have hscale := hpush.const_smul uniqueDiffOn_univ g.contDiff.contDiffOn (w⁻¹)
  apply hscale.mono_const
  exact mul_le_mul_of_nonneg_right hw
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) (pow_nonneg (zero_le_one.trans hJ) _))
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseGrid
open WeightedEstimates JetPolynomial PhaseGeometry
public def gridCutoffCompact (K : Compacts Base) (h : ℝ) (k : Index) : Compacts Base :=
  ⟨(K : Set Base) ∩ tsupport (cutoff h k),
    K.isCompact.of_isClosed_subset (K.isCompact.isClosed.inter (isClosed_tsupport _))
      inter_subset_left⟩
public def supportedCellCutoff {K : Compacts Base} (f : SupportedField (F := ℝ) K)
    {a : Finset Index} {h : ℝ} (hh : 0 < h) (hK : (K : Set Base) ⊆ coverRegion a h)
    (k : Index) : SupportedField (F := ℝ) (gridCutoffCompact K h k) :=
  ContDiffMapSupportedIn.of_support_subset (supportedNormalizedCutoff f hh hK k).contDiff
    (fun x hx => by
      have ht : x ∈ tsupport (fun y => f y * normalizedCutoff a h k y) :=
        subset_tsupport _ hx
      exact ⟨f.tsupport_subset (tsupport_mul_subset_left ht),
        normalizedCutoff_tsupport a h k (tsupport_mul_subset_right ht)⟩)
@[simp] lemma supportedCellCutoff_apply {K : Compacts Base}
    (f : SupportedField (F := ℝ) K) {a : Finset Index} {h : ℝ}
    (hh : 0 < h) (hK : (K : Set Base) ⊆ coverRegion a h) (k : Index) (x : Base) :
    supportedCellCutoff f hh hK k x = f x * normalizedCutoff a h k x := rfl
theorem grid_phase_cutoff_bounds :
    ∃ C : ℕ → ℝ, (∀ m, 1 ≤ C m) ∧
    ∀ {K : Compacts Base} (f : SupportedField (F := ℝ) K)
      {a : Finset Index} {z : ℝ} (hz : 0 < z), z ≤ 1 →
      ∀ hK : (K : Set Base) ⊆ coverRegion a (z^6),
      ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) →
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 m (P m) f) →
      ∀ (k : Index) {U : Set Base} (hU : IsOpen U) {ξ : Base} (hξ : ξ ≠ 0)
        (hKU : (gridCutoffCompact K (z^6) k : Set Base) ⊆ U)
        {s : ℝ≥0}, 0 < (s : ℝ) → s ≤ 1 →
      ∀ {J w : ℝ}, 1 ≤ J → ‖(phaseEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ J →
        1 ≤ w → ∀ m,
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m*P m*J^m/z^(6*m))
        (w⁻¹ • chartPush (linearPhaseChart ξ hξ U hU)
          (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn
          (gridCutoffCompact K (z^6) k) hKU
          (supportedCellCutoff f (pow_pos hz 6) hK k)) := by
  obtain ⟨C,hC,hb⟩ := supported_normalized_cutoff_bounds
  refine ⟨fun m => (m.factorial : ℝ)*C m,fun m =>
    one_le_mul_of_one_le_of_one_le (by
      exact_mod_cast (show 1 ≤ m.factorial from Nat.factorial_pos m)) (hC m),?_⟩
  intro K f a z hz hz1 hK P hP hf k U hU ξ hξ hKU s hs hs1 J w hJ hi hw m
  have hb' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m*P m/z^(6*m))
      (supportedCellCutoff f (pow_pos hz 6) hK k) := by
    have hh := (hb f (pow_pos hz 6) (pow_le_one₀ hz.le hz1) hK P hP hf k m).shrink_scale
      s.coe_nonneg hs1
    have hh' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (C m*P m/z^(6*m))
        (supportedNormalizedCutoff f (pow_pos hz 6) hK k) := by
      simpa only [pow_mul] using hh
    exact hh'.congr (fun _ _ => rfl)
  have hw' : |w⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
    exact inv_le_one_of_one_le₀ hw
  have hp := linear_phase_cutoff_bound hU hξ (gridCutoffCompact K (z^6) k) hKU
    hs hs1 (div_nonneg (mul_nonneg (zero_le_one.trans (hC m)) (hP m))
      (pow_nonneg hz.le _)) hJ hi hw' (supportedCellCutoff f (pow_pos hz 6) hK k) hb'
  convert hp using 1
  unfold phaseCutoffBudget
  ring
end ClosedSurfaceR4.PhaseGrid
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma cellCutoff_eq_vectorPlaneRead (i : A.centers) (a : Finset Index) (h : ℝ) (k : Index) :
    A.vectorPlaneRead i (refinedCutoff (i : M) (A.weight i) a h k) =
      fun y => A.planeWeight i y * normalizedCutoff a h k y := by
  funext y
  change (chart (i : M)).target.indicator (fun x =>
      (A.outer i ((chart (i : M)).symm x))^2 *
        refinedCutoff (i : M) (A.weight i) a h k ((chart (i : M)).symm x))
      (planeCoordinateIsometry.symm y) = _
  by_cases hy : planeCoordinateIsometry.symm y ∈ (chart (i : M)).target
  · have he : chartCoordinates (i : M)
        ((chart (i : M)).symm (planeCoordinateIsometry.symm y)) = y := by
      change planeCoordinateIsometry ((chart (i : M))
        ((chart (i : M)).symm (planeCoordinateIsometry.symm y))) = y
      rw [(chart (i : M)).right_inv hy,LinearIsometryEquiv.apply_symm_apply]
    simp only [refinedCutoff,he,planeWeight,Function.comp_apply,
      chartWeight,indicator_of_mem hy]
    by_cases hw : A.weight i ((chart (i : M)).symm (planeCoordinateIsometry.symm y)) = 0
    · simp only [hw,zero_mul,mul_zero]
    · rw [A.outer_one i _ (subset_tsupport _ hw),one_pow,one_mul]
  · simp only [planeWeight,Function.comp_apply,chartWeight,
      indicator_of_notMem hy,zero_mul]
public def cellChartCompact (i : A.centers) (a : Finset Index) (h : ℝ) (k : Index) :
    TopologicalSpace.Compacts JetPolynomial.Base :=
  ⟨(chart (i : M)) '' tsupport (refinedCutoff (i : M) (A.weight i) a h k),
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((chart (i : M)).continuousOn.mono ((refinedCutoff_tsupport_outer
        (i : M) (A.weight i) a h k).trans (A.weight_support i)))⟩
lemma cellChartCompact_subset (i : A.centers) (a : Finset Index) (h : ℝ) (k : Index) :
    (A.cellChartCompact i a h k : Set JetPolynomial.Base) ⊆ A.chartWeightCompact i :=
  Set.image_mono (refinedCutoff_tsupport_outer (i : M) (A.weight i) a h k)
lemma cellCutoff_tsupport (i : A.centers) {a : Finset Index} {h : ℝ}
    (hh : 0 < h)
    (hcover : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion a h)
    (k : Index) :
    tsupport (supportedCellCutoff (A.supportedPlaneWeight i) hh hcover k) ⊆
      (modeSupport (A.cellChartCompact i a h k) : Set SmallModes.Base) := by
  let f := supportedCellCutoff (A.supportedPlaneWeight i) hh hcover k
  have he : (f : SmallModes.Base → ℝ) =
      A.vectorPlaneRead i (refinedCutoff (i : M) (A.weight i) a h k) := by
    rw [A.cellCutoff_eq_vectorPlaneRead]
    rfl
  intro y hy
  have hK : y ∈ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    (f.tsupport_subset hy).1
  have hr := A.vectorPlaneRead_support_on_weight i
    (refinedCutoff (i : M) (A.weight i) a h k) hK (by simpa only [← he] using hy)
  obtain ⟨x,⟨p,hp,rfl⟩,rfl⟩ := hK
  refine ⟨chart (i : M) p,⟨p,?_,rfl⟩,rfl⟩
  simpa only [LinearIsometryEquiv.symm_apply_apply,
    (chart (i : M)).left_inv (A.weight_support i hp)] using hr
public def exactCellCutoff (i : A.centers) {a : Finset Index} {h : ℝ}
    (hh : 0 < h)
    (hcover : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion a h)
    (k : Index) : SupportedField (F := ℝ) (modeSupport (A.cellChartCompact i a h k)) :=
  ContDiffMapSupportedIn.of_support_subset
    (supportedCellCutoff (A.supportedPlaneWeight i) hh hcover k).contDiff
    ((subset_tsupport _).trans (A.cellCutoff_tsupport i hh hcover k))
@[simp] lemma exactCellCutoff_apply (i : A.centers) {a : Finset Index} {h : ℝ}
    (hh : 0 < h)
    (hcover : (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆ coverRegion a h)
    (k : Index) (x : SmallModes.Base) :
    A.exactCellCutoff i hh hcover k x = A.planeWeight i x * normalizedCutoff a h k x := rfl
lemma restore_cell_tsupport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : A.centers) (a : Finset Index) (h : ℝ) (k : Index)
    (f : JetPolynomial.Base → V)
    (hf : tsupport f ⊆ (A.cellChartCompact i a h k : Set JetPolynomial.Base)) :
    tsupport (restore (i : M) (A.outer i) f) ⊆
      tsupport (refinedCutoff (i : M) (A.weight i) a h k) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p hp
  by_cases hs : p ∈ (chart (i : M)).source
  · have hn : f (chart (i : M) p) ≠ 0 := by
      intro hz
      apply hp
      simp only [restore,indicator_of_mem hs,hz,smul_zero]
    obtain ⟨q,hq,he⟩ := hf (subset_tsupport f hn)
    have hqs := A.weight_support i
      (refinedCutoff_tsupport_outer (i : M) (A.weight i) a h k hq)
    have hqp : q = p := (chart (i : M)).injOn hqs hs he
    simpa only [hqp] using hq
  · exfalso
    apply hp
    simp only [restore,indicator_of_notMem hs]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4
open SmallModes RealModes PhaseGeometry PhaseGrid
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] {ι : Type*} [Fintype ι]
theorem finite_atlas_pure_margin (p : ι → M) (ψ : ι → M → ℝ)
    (hsource : ∀ i, tsupport (ψ i) ⊆ (chartAt Plane (p i)).source)
    (hcompact : ∀ i, HasCompactSupport (ψ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ (h : ℝ) (s : ι → Finset Index)
      (ξ : AtlasCellPhase (ι := ι) → SmallModes.Base)
      (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      (∀ a q, atlasActive p ψ s h a q →
        atlasGram G (p a.1) q ≠ 0 ∧ atlasSecondTensor G (p a.1) q ≠ 0 ∧
        ε*‖atlasSecondTensor G (p a.1) q‖ ≤
          ‖secondQuadratic (atlasSecondTensor G (p a.1) q) (-(ξ a).2,(ξ a).1)‖) →
      ∀ a j q, atlasActive p ψ s h a q → q ∈ tsupport (ψ j) →
        e*‖atlasSecondTensor G (p j) q‖ ≤
          ‖secondQuadratic (atlasSecondTensor G (p j) q)
            (-(atlasPhaseCovector (p a.1) (p j) (ξ a) q).2,
              (atlasPhaseCovector (p a.1) (p j) (ξ a) q).1)‖ := by
  obtain ⟨d,L,hd,hL,hbound⟩ := finite_atlas_transition_bounds p ψ hsource hcompact
  let e := d^2*ε/(4*L^2)
  have he : 0 < e := div_pos (mul_pos (sq_pos_of_pos hd) hε)
    (mul_pos (by norm_num) (sq_pos_of_pos hL))
  refine ⟨e,he,?_⟩
  intro h s ξ G hG hlocal a j q ha hq
  have hqa : q ∈ tsupport (ψ a.1) :=
    refinedCutoff_tsupport_outer (p a.1) (ψ a.1) (s a.1) h a.2.1 ha.2
  have hap : q ∈ (coordinateChart (p a.1)).source := by
    rw [coordinateChart_source]
    exact hsource a.1 hqa
  have hjp : q ∈ (coordinateChart (p j)).source := by
    rw [coordinateChart_source]
    exact hsource j hq
  have hc := hbound j a.1 (coordinateChart (p j) q) ⟨q,⟨hq,hqa⟩,rfl⟩
  have hl := hlocal a q ha
  exact (actual_phase_margin_at hG (p a.1) (p j) hjp hap (ξ a)
    hd hL hε hl.1 hc.1 hc.2 hl.2.1 hl.2.2).2.1
lemma atlasPhaseCovector_smul (q p : M) (ξ : SmallModes.Base) (w : ℝ) {a : M}
    (hap : a ∈ (coordinateChart p).source) (haq : a ∈ (coordinateChart q).source) :
    atlasPhaseCovector q p (w • ξ) a = w • atlasPhaseCovector q p ξ a := by
  have he : atlasPhase q (w • ξ) = w • atlasPhase q ξ := by
    funext z
    simp only [atlasPhase,Function.comp_apply,phaseLinear_apply,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,Pi.smul_apply]
    ring
  unfold atlasPhaseCovector
  rw [he]
  change phaseDerivative (w • (atlasPhase q ξ ∘ (coordinateChart p).symm))
    (coordinateChart p a) = _
  exact phaseDerivative_const_smul (atlasPhase_in_chart_differentiable q p ξ hap haq) w
end ClosedSurfaceR4
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma restoredLinearPhase_read_phaseDerivative (i k : A.centers) (ξ : SmallModes.Base)
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    {p : M} (hpi : p ∈ tsupport (A.weight i)) (hpk : p ∈ tsupport (A.weight k)) :
    phaseDerivative (A.vectorPlaneRead k
      (restore (i : M) (A.outer i) (phaseLinear ξ ∘ planeCoordinateIsometry)))
      (coordinateChart (k : M) p) = atlasPhaseCovector (i : M) (k : M) ξ p := by
  have hi : restore (i : M) (A.outer i) (phaseLinear ξ ∘ planeCoordinateIsometry) =ᶠ[𝓝 p]
      atlasPhase (i : M) ξ := by
    filter_upwards [houter i p hpi,
      (chart (i : M)).open_source.mem_nhds (A.weight_support i hpi)] with x ho hx
    rw [restore,indicator_of_mem hx,ho,one_smul]
    rfl
  have hpK : p ∈ (coordinateChart (k : M)).source := by
    simpa only [coordinateChart_source,chart_source] using A.weight_support k hpk
  have hc := (coordinateChart (k : M)).continuousAt_symm
    ((coordinateChart (k : M)).map_source hpK)
  have ht : Tendsto (coordinateChart (k : M)).symm
      (𝓝 (coordinateChart (k : M) p)) (𝓝 p) := by
    simpa only [ContinuousAt,(coordinateChart (k : M)).left_inv hpK] using hc
  have he := (A.vectorPlaneRead_eventually_comp_coordinateInverse
    (restore (i : M) (A.outer i) (phaseLinear ξ ∘ planeCoordinateIsometry)) k
      (houter k) hpk).trans (hi.comp_tendsto ht)
  unfold phaseDerivative atlasPhaseCovector
  rw [he.fderiv_eq (𝕜 := ℝ)]
  rfl
variable [CompactSpace M]
theorem restored_quadratic_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι → A.centers) (ξ : ι → SmallModes.Base) (S : ι → Set M)
    (hS : ∀ a, IsClosed (S a)) (hSi : ∀ a, S a ⊆ tsupport (A.weight (i a)))
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    (F : M → Space) {ε : ℝ}
    (hpure : ∀ a k p, p ∈ S a → p ∈ tsupport (A.weight k) →
      ε*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p)‖ ≤
        ‖secondQuadratic
          (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p))
          (-(atlasPhaseCovector (i a : M) (k : M) (ξ a) p).2,
            (atlasPhaseCovector (i a : M) (k : M) (ξ a) p).1)‖)
    (hpairs : ∀ a b k p, a ≠ b → p ∈ S a → p ∈ S b → p ∈ tsupport (A.weight k) →
      let B := realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p)
      let u := atlasPhaseCovector (i a : M) (k : M) (ξ a) p
      let v := atlasPhaseCovector (i b : M) (k : M) (ξ b) p
      ε*‖B‖ ≤ ‖secondQuadratic B (-(u+v).2,(u+v).1)‖ ∧
      ε*‖B‖ ≤ ‖secondQuadratic B (-(u-v).2,(u-v).1)‖) :
    let φ := fun a => restore (i a : M) (A.outer (i a)) (phaseLinear (ξ a) ∘ planeCoordinateIsometry)
    ∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      ε*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖ ≤
        ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (-(phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) y).2,
            (phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) y).1)‖ := by
  intro φ k l y hy
  change y ∈ planeCoordinateIsometry '' ((chart (k : M)) ''
    (tsupport (A.weight k) ∩ globalQuadraticSupport S l)) at hy
  rcases hy with ⟨_,⟨p,⟨hpk,hpl⟩,rfl⟩,rfl⟩
  have he : coordinatePhase (A.globalQuadraticPhase φ k l) =
      quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l := by
    funext x
    simp only [coordinatePhase,globalQuadraticPhase,Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [he]
  change ε*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
    (coordinateChart (k : M) p)‖ ≤
    ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F)
      (coordinateChart (k : M) p))
      (-(phaseDerivative (quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l)
          (coordinateChart (k : M) p)).2,
        (phaseDerivative (quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l)
          (coordinateChart (k : M) p)).1)‖
  have hd (a : ι) : DifferentiableAt ℝ (A.vectorPlaneRead k (φ a))
      (coordinateChart (k : M) p) := by
    have hs := A.vectorPlaneRead_smooth k (restore_smooth (i a : M) (A.outer_smooth (i a))
      (A.outer_support (i a)) ((phaseLinear (ξ a)).contDiff.comp planeCoordinateIsometry.contDiff))
    exact hs.differentiable (by simp) _
  have hder (a : ι) (ha : p ∈ S a) :
      phaseDerivative (A.vectorPlaneRead k (φ a)) (coordinateChart (k : M) p) =
        atlasPhaseCovector (i a : M) (k : M) (ξ a) p :=
    A.restoredLinearPhase_read_phaseDerivative (i a) k (ξ a) houter (hSi a ha) hpk
  rcases l with a | ⟨a,b,c⟩
  · change ε*‖_‖ ≤ ‖secondQuadratic _
      (-(phaseDerivative ((2 : ℝ) • A.vectorPlaneRead k (φ a)) _).2,
        (phaseDerivative ((2 : ℝ) • A.vectorPlaneRead k (φ a)) _).1)‖
    rw [phaseDerivative_const_smul (hd a) 2,hder a hpl,norm_secondQuadratic_rotated_smul]
    have hh := hpure a k p hpl hpk
    nlinarith [norm_nonneg (secondQuadratic
      (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) (coordinateChart (k : M) p))
      (-(atlasPhaseCovector (i a : M) (k : M) (ξ a) p).2,
        (atlasPhaseCovector (i a : M) (k : M) (ξ a) p).1))]
  · have hh := hpairs a b.1 k p b.2.symm hpl.1 hpl.2 hpk
    cases c
    · change ε*‖_‖ ≤ ‖secondQuadratic _
        (-(phaseDerivative (A.vectorPlaneRead k (φ a)+A.vectorPlaneRead k (φ b.1)) _).2,
          (phaseDerivative (A.vectorPlaneRead k (φ a)+A.vectorPlaneRead k (φ b.1)) _).1)‖
      rw [phaseDerivative_add (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.1
    · change ε*‖_‖ ≤ ‖secondQuadratic _
        (-(phaseDerivative (A.vectorPlaneRead k (φ a)-A.vectorPlaneRead k (φ b.1)) _).2,
          (phaseDerivative (A.vectorPlaneRead k (φ a)-A.vectorPlaneRead k (φ b.1)) _).1)‖
      rw [phaseDerivative_sub (hd a) (hd b.1),hder a hpl.1,hder b.1 hpl.2]
      exact hh.2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open SmallModes RealModes PhaseGeometry PhaseGrid JetPolynomial JetPolynomial.Perturbation
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public abbrev GridPhaseIndex (s : A.centers → Finset Index) := Σ i : A.centers, (s i) × Fin 3
public def gridPhaseLabel {s : A.centers → Finset Index} (a : A.GridPhaseIndex s) :
    AtlasCellPhase (ι := A.centers) := (a.1,a.2.1.val,a.2.2)
omit [CompactSpace M] in
lemma gridPhaseLabel_injective (s : A.centers → Finset Index) :
    Function.Injective (A.gridPhaseLabel (s := s)) := by
  rintro ⟨i,a,j⟩ ⟨k,b,l⟩ h
  have hik : i = k := congrArg Prod.fst h
  subst k
  have hab : a = b := Subtype.ext (congrArg (fun x => x.2.1) h)
  have hjl : j = l := congrArg (fun x => x.2.2) h
  subst b
  subst l
  rfl
public def gridPhaseSupport (h : ℝ) {s : A.centers → Finset Index} (a : A.GridPhaseIndex s) : Set M :=
  tsupport (refinedCutoff (a.1 : M) (A.weight a.1) (s a.1) h a.2.1.val)
public def gridRestoredPhase {s : A.centers → Finset Index}
    (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
    (w : AtlasCellPhase (ι := A.centers) → ℝ) (a : A.GridPhaseIndex s) : M → ℝ :=
  restore (a.1 : M) (A.outer a.1)
    (phaseLinear (w (A.gridPhaseLabel a) • ξ (A.gridPhaseLabel a)) ∘ planeCoordinateIsometry)
theorem grid_restored_quadratic_margin
    (houter : ∀ j p, p ∈ tsupport (A.weight j) → A.outer j =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ e : ℝ, 0 < e ∧ ∀ (h : ℝ) (s : A.centers → Finset Index)
      (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
      (w : AtlasCellPhase (ι := A.centers) → ℝ), (∀ a, 1 ≤ w a) →
      ∀ G : M → Space, ContMDiff planeModel spaceModel ∞ G →
      (∀ a p, atlasActive (fun i : A.centers => (i : M)) A.weight s h a p →
        atlasGram G (a.1 : M) p ≠ 0 ∧ atlasSecondTensor G (a.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor G (a.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor G (a.1 : M) p) (-(ξ a).2,(ξ a).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight s h κ ξ w G →
      ∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact
        (A.gridPhaseSupport h (s := s)) (fun _ => isClosed_tsupport _) k l) : Set SmallModes.Base) →
        e*‖realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k G) y‖ ≤
          ‖secondQuadratic (realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k G) y)
            (-(phaseDerivative (coordinatePhase
              (A.globalQuadraticPhase (A.gridRestoredPhase ξ w (s := s)) k l)) y).2,
              (phaseDerivative (coordinatePhase
                (A.globalQuadraticPhase (A.gridRestoredPhase ξ w (s := s)) k l)) y).1)‖ := by
  classical
  have hsource (i : A.centers) : tsupport (A.weight i) ⊆ (chartAt Plane (i : M)).source :=
    by simpa only [chart_source] using A.weight_support i
  obtain ⟨e,he,htransfer⟩ := finite_atlas_pure_margin
    (fun i : A.centers => (i : M)) A.weight hsource
    (fun i => HasCompactSupport.of_compactSpace (A.weight i)) hε
  refine ⟨min e κ,lt_min he hκ,?_⟩
  intro h s ξ w hw G hG hlocal hpairs
  have hlocalw (a : AtlasCellPhase (ι := A.centers)) (p : M)
      (ha : atlasActive (fun i : A.centers => (i : M)) A.weight s h a p) :
      atlasGram G (a.1 : M) p ≠ 0 ∧ atlasSecondTensor G (a.1 : M) p ≠ 0 ∧
      ε*‖atlasSecondTensor G (a.1 : M) p‖ ≤
        ‖secondQuadratic (atlasSecondTensor G (a.1 : M) p)
          (-(w a • ξ a).2,(w a • ξ a).1)‖ := by
    obtain ⟨hg,hb,hm⟩ := hlocal a p ha
    refine ⟨hg,hb,?_⟩
    rw [norm_secondQuadratic_rotated_smul]
    have hw2 : 1 ≤ (w a)^2 := by nlinarith [hw a]
    have hn := norm_nonneg
      (secondQuadratic (atlasSecondTensor G (a.1 : M) p) (-(ξ a).2,(ξ a).1))
    nlinarith
  have hS (a : A.GridPhaseIndex s) : A.gridPhaseSupport h a ⊆ tsupport (A.weight a.1) :=
    refinedCutoff_tsupport_outer (a.1 : M) (A.weight a.1) (s a.1) h a.2.1.val
  have hactive (a : A.GridPhaseIndex s) (p : M) (ha : p ∈ A.gridPhaseSupport h a) :
      atlasActive (fun i : A.centers => (i : M)) A.weight s h (A.gridPhaseLabel a) p :=
    ⟨a.2.1.property,ha⟩
  have hB (k : A.centers) (p : M) (hp : p ∈ tsupport (A.weight k)) :
      realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k G) (coordinateChart (k : M) p) =
        atlasSecondTensor G (k : M) p :=
    (realSecondTensor_eventuallyEq
      (A.vectorPlaneRead_eventually_coordinateMap G k (houter k) hp)).eq_of_nhds
  apply A.restored_quadratic_margin (fun a : A.GridPhaseIndex s => a.1)
    (fun a => w (A.gridPhaseLabel a) • ξ (A.gridPhaseLabel a))
    (A.gridPhaseSupport h) (fun _ => isClosed_tsupport _) hS houter G
  · intro a k p ha hp
    rw [hB k p hp]
    exact (mul_le_mul_of_nonneg_right (min_le_left e κ) (norm_nonneg _)).trans
      (htransfer h s (fun a => w a • ξ a) G hG hlocalw (A.gridPhaseLabel a) k p
        (hactive a p ha) hp)
  · intro a b k p hab ha hb hp
    have has := hsource a.1 (hS a ha)
    have hbs := hsource b.1 (hS b hb)
    have hks := hsource k hp
    have has' : p ∈ (coordinateChart (a.1 : M)).source := by
      simpa only [coordinateChart_source] using has
    have hbs' : p ∈ (coordinateChart (b.1 : M)).source := by
      simpa only [coordinateChart_source] using hbs
    have hks' : p ∈ (coordinateChart (k : M)).source := by
      simpa only [coordinateChart_source] using hks
    dsimp only
    rw [hB k p hp,
      atlasPhaseCovector_smul (a.1 : M) (k : M) _ _ hks' has',
      atlasPhaseCovector_smul (b.1 : M) (k : M) _ _ hks' hbs']
    have hh := hpairs (A.gridPhaseLabel a) (A.gridPhaseLabel b) k p
      (fun heq => hab (A.gridPhaseLabel_injective s heq)) (hactive a p ha) (hactive b p hb) hp
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.1,
      (mul_le_mul_of_nonneg_right (min_le_right e κ) (norm_nonneg _)).trans hh.2.1⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGrid PhaseGeometry
local instance gridFreeSupportFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridFreeSupportFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridFreeSupportDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridFreeSupportDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridFreeSupportSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridFreeSupportSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma finiteGlobalAmplitude_grid_support
    {a : A.centers → Finset Index} {h : ℝ}
    {G : A.centers → JetPolynomial.Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ((a i) × Fin 3) → JetPolynomial.Base → ℝ} {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0 (G i) (hG i) (φ i j)
      (A.cellChartCompact i (a i) h j.1.val) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : (a i) × Fin 3) :
    tsupport (A.finiteGlobalAmplitude d hρ δ q u i j) ⊆
      A.gridPhaseSupport h ⟨i,j⟩ := by
  exact A.restore_cell_tsupport i (a i) h j.1.val
    ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u))
    ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)).tsupport_subset
omit [CompactSpace M] in
lemma finiteGlobalPhase_eq_gridRestoredPhase
    {a : A.centers → Finset Index}
    (φ : ∀ i, ((a i) × Fin 3) → JetPolynomial.Base → ℝ)
    (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
    (w : AtlasCellPhase (ι := A.centers) → ℝ)
    (hφ : ∀ i j, φ i j = phaseLinear (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
      planeCoordinateIsometry) (i : A.centers) (j : (a i) × Fin 3) :
    A.finiteGlobalPhase (ι := fun i => (a i) × Fin 3) (φ := φ) i j = A.gridRestoredPhase (s := a) ξ w ⟨i,j⟩ := by
  simp only [finiteGlobalPhase,hφ,gridRestoredPhase,gridPhaseLabel]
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
local instance localCorrectionAssemblyFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance localCorrectionAssemblyFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance localCorrectionAssemblyDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance localCorrectionAssemblyDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance localCorrectionAssemblySectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance localCorrectionAssemblySectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_local_correction_assembly :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)],
      ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : (i : A.centers) → ι i → SmallModes.Base → ℝ)
        (_hφ : ∀ i j, ContDiff ℝ ∞ (φ i j))
        (K : (i : A.centers) → ι i → TopologicalSpace.Compacts SmallModes.Base),
      (∀ i j, (K i j : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      ∀ (X : (i : A.centers) → ι i → RealModes.RField 4),
      (∀ i j, ContDiff ℝ ∞ (X i j)) → (∀ i j, tsupport (X i j) ⊆ K i j) →
      ∀ (target : ∀ i j, SupportedField (F := ComplexTensor) (K i j))
        (Cv Ct : (i : A.centers) → ι i → ℕ → ℝ),
      (∀ i j m, 0 ≤ Cv i j m) → (∀ i j m, 0 ≤ Ct i j m) →
      (∀ i j m, WeightedEstimates.WeightedBound univ τ m (Cv i j m) (X i j)) →
      (∀ i j m, WeightedEstimates.WeightedBound univ τ m (Ct i j m)
        (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (X i j) +
          QuadraticMean.displacement τ (φ i j) (target i j))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (Dv m*∑ i : A.centers, ∑ j, Cv i j m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (Dt m*∑ i : A.centers, ∑ j, Ct i j m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (φ i j) (target i j) x))) := by
  classical
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.global_linearized_residual_bound m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst F hF φ hφ K hK τ hτ hτ1 X hX hsp target Cv Ct hCv hCt hsize hres
  let Y : A.centers → RealModes.RField 4 := fun i x => ∑ j, X i j x
  have hY (i : A.centers) : ContDiff ℝ ∞ (Y i) := ContDiff.sum (fun j _ => hX i j)
  have hYs (i : A.centers) : tsupport (Y i) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    apply closure_minimal _ (modeSupport (A.chartWeightCompact i)).isCompact.isClosed
    intro x hx
    by_contra hn
    apply hx
    apply Finset.sum_eq_zero
    intro j _
    exact image_eq_zero_of_notMem_tsupport (fun hj => hn (hK i j (hsp i j hj)))
  let T : A.centers → SmallModes.Base → Tensor := fun i x => ∑ j,
    QuadraticMean.displacement τ (φ i j) (target i j) x
  have htarget (i : A.centers) (j : ι i) : ContDiff ℝ ∞
      (QuadraticMean.displacement τ (φ i j) (target i j)) :=
    contDiffOn_univ.mp (RealModes.contDiffOn_displacement (hφ i j).contDiffOn
      (target i j).contDiff.contDiffOn τ)
  have hT (i : A.centers) : ContDiff ℝ ∞ (T i) := ContDiff.sum (fun j _ => htarget i j)
  have hvn (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, Cv i j m :=
    Finset.sum_nonneg (fun j _ => hCv i j m)
  have htn (i : A.centers) (m : ℕ) : 0 ≤ ∑ j, Ct i j m :=
    Finset.sum_nonneg (fun j _ => hCt i j m)
  have hyv (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m
      (∑ j, Cv i j m) (Y i) :=
    WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _ => (hX i j).contDiffOn) (fun j _ => hsize i j m)
  have hlin (i : A.centers) :
      RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (Y i) =
        fun x => ∑ j, RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i F) (X i j) x := by
    simpa only [coordinateFullLinearized_unperturbed,A.jetChartMap_plane] using
      coordinateFullLinearized_sum emptyMetricPolynomial 0 (A.jetChartMap i F)
        Finset.univ (X i) (hX i)
  have hyr (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m
      (∑ j, Ct i j m)
      (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (Y i)+T i) := by
    have he : (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (Y i)+T i) =
        fun x => ∑ j, (RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i F) (X i j) x+
            QuadraticMean.displacement τ (φ i j) (target i j) x) := by
      funext x
      rw [Pi.add_apply,hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    exact WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _ => (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
        (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn
        (hX i j).contDiffOn).add (htarget i j).contDiffOn)
      (fun j _ => hres i j m)
  refine ⟨A.vectorPlaneRestore Y,A.vectorPlaneRestore_smooth Y hY,?_,?_⟩
  · intro m
    apply hv m Y τ (∑ i : A.centers, ∑ j, Cv i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _ => hvn i m)) hY
    intro i
    exact (hyv i m).mono_const
      (Finset.single_le_sum (fun k _ => hvn k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF Y hY hYs T hT τ (∑ i : A.centers, ∑ j, Ct i j m) hτ hτ1
      (Finset.sum_nonneg (fun i _ => htn i m))
    intro i
    exact (hyr i m).mono_const
      (Finset.single_le_sum (fun k _ => htn k m) (Finset.mem_univ i))
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.SmallModes
open RealModes
theorem freeModeBudget_polynomial (n L : ℕ) (B D : ℕ → ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q m : ℕ) :
    HasPolynomialBound (fun x => freeModeBudget n L (fun r => B r x) (fun r => D r x) q m) := by
  let κ := fun r x => max (errorConstant r (B r x))
    (D r x * initialConstant n (r+L) (B (r+L) x))
  let κ₀ := fun r x => max (fullErrorConstant n r (B r x))
    (D r x * initialConstant n (r+L) (B (r+L) x))
  have hκ (r : ℕ) : HasPolynomialBound (κ r) :=
    ((errorConstant_polynomial r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((initialConstant_polynomial n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hκ₀ (r : ℕ) : HasPolynomialBound (κ₀ r) :=
    ((fullErrorConstant_polynomial n r).comp (hB r) (hB1 r)).max
      ((hD r).mul ((initialConstant_polynomial n (r+L)).comp (hB (r+L)) (hB1 (r+L))))
  have hi := (initialConstant_polynomial n m).comp (hB m) (hB1 m)
  have hsum := HasPolynomialBound.sum (Finset.range q)
    (fun i x => initialConstant n m (B m x)*
      FiniteParametrix.boundProfile (L+1) (fun r => κ r x) (fun r => κ₀ r x) i (m+(L+1)))
    (fun i _ => hi.mul (FiniteParametrix.boundProfile_polynomial (L+1) κ κ₀ hκ hκ₀ i (m+(L+1))))
  exact hsum.add ((amplitudeConstant_polynomial n m).comp (hB m) (hB1 m))
theorem freeMeanBudget_polynomial (n L : ℕ) (B D : ℕ → ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q m : ℕ) :
    HasPolynomialBound (fun x => freeMeanBudget n L (fun r => B r x) (fun r => D r x) q m) := by
  have hA := freeModeBudget_polynomial n L B D hB hD hB1 q (m+1)
  have h2A := (polynomialBound_const (show (0 : ℝ) ≤ 2 by norm_num)).mul hA
  have h1 := (polynomialBound_const zero_le_one).add h2A
  have h2 := (polynomialBound_const (show (0 : ℝ) ≤ 2 by norm_num)).add h2A
  exact ((polynomialBound_const (Nat.cast_nonneg n)).mul
    (polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity))).mul ((h1.mul h2).add h1)
end ClosedSurfaceR4.SmallModes
namespace ClosedSurfaceR4.RealModes
open SmallModes
theorem correctedSeedBudget_polynomial (L : ℕ) (B D : ℕ → ℝ → ℝ) (N : ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hN : HasPolynomialBound N) (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q m : ℕ) :
    HasPolynomialBound (fun x => correctedSeedBudget L (fun r => B r x) (fun r => D r x) q m (N x)) := by
  exact ((polynomialBound_const zero_le_one).add
    (freeModeBudget_polynomial 4 L B D hB hD hB1 q m)).mul
      (((polynomialBound_const (Real.sqrt_nonneg 2)).mul
        (polynomialBound_const (show (0 : ℝ) ≤ 2^(m+(q+1)*(L+1)) by positivity))).mul hN)
theorem normalizedMeanBudget_polynomial (L : ℕ) (B D : ℕ → ℝ → ℝ) (N : ℝ → ℝ)
    (hB : ∀ m, HasPolynomialBound (B m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hN : HasPolynomialBound N) (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q m : ℕ) :
    HasPolynomialBound (fun x => normalizedMeanBudget L (fun r => B r x) (fun r => D r x) q m (N x)) := by
  exact (freeMeanBudget_polynomial 4 L B D hB hD hB1 q m).mul
    ((((polynomialBound_const (Real.sqrt_nonneg 2)).mul
      (polynomialBound_const (show (0 : ℝ) ≤ 2^(m+1+(q+1)*(L+1)) by positivity))).mul hN).pow 2)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open RealModes SmallModes
public def metricForcedSizeBudget (C J N : ℕ → ℝ) (q m : ℕ) : ℝ :=
  (m.factorial : ℝ)*(2^m*(forcedModeBudget 4 0 C (fun _ => 0) q m*N (m+q+1)))*J m^m
public def metricForcedResidualBudget (C J N : ℕ → ℝ) (q m : ℕ) : ℝ :=
  tensorChartBudget m (J m) (J (m+1)) * (2^m *
    FiniteParametrix.boundProfile 1 (fun r => errorConstant r (C r))
      (fun r => errorConstant r (C r)*N (r+1)) q m)
theorem metricForcedSizeBudget_polynomial (C J N : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (q m : ℕ) :
    HasPolynomialBound (fun x => metricForcedSizeBudget
      (fun r => C r x) (fun r => J r x) (fun r => N r x) q m) := by
  have hz : ∀ m : ℕ, HasPolynomialBound (fun _ : ℝ => (0 : ℝ)) :=
    fun _ => polynomialBound_const le_rfl
  exact ((polynomialBound_const (Nat.cast_nonneg m.factorial)).mul
    ((polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity)).mul
      ((forcedModeBudget_polynomial 4 0 C (fun _ _ => 0) hC hz hC1 q m).mul
        (hN (m+q+1))))).mul ((hJ m).pow m)
theorem metricForcedResidualBudget_polynomial (C J N : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (q m : ℕ) :
    HasPolynomialBound (fun x => metricForcedResidualBudget
      (fun r => C r x) (fun r => J r x) (fun r => N r x) q m) := by
  have he (r : ℕ) := (errorConstant_polynomial r).comp (hC r) (hC1 r)
  have hb := FiniteParametrix.boundProfile_polynomial 1
    (fun r x => errorConstant r (C r x))
    (fun r x => errorConstant r (C r x)*N (r+1) x) he
    (fun r => (he r).mul (hN (r+1))) q m
  have ht : HasPolynomialBound (fun x => tensorChartBudget m (J m x) (J (m+1) x)) := by
    unfold tensorChartBudget
    exact (polynomialBound_const (show (0 : ℝ) ≤ 4 by norm_num)).mul
      (((polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity)).mul
        (((polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity)).mul
          ((polynomialBound_const (Nat.cast_nonneg m.factorial)).mul ((hJ m).pow m))).mul
            (hJ (m+1)))).mul (hJ (m+1)))
  exact ht.mul ((polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity)).mul hb)
namespace PolynomialSolveData
variable {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
lemma metric_size_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0)
    (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ) :
    c.size f q m = metricForcedSizeBudget c.C c.J (c.norm f) q m := by
  have hD' : c.D = (fun _ => 0) := funext hD
  simp only [size,metricForcedSizeBudget,tensorOrder_emptyMetricPolynomial,hD',
    Nat.zero_add,mul_one]
  congr 2
lemma metric_residual_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0)
    (f : SupportedField (F := PhaseMean.ComplexTensor) (modeSupport K)) (q m : ℕ) :
    c.residual f q m = (τ/s)^(q+1)*metricForcedResidualBudget c.C c.J (c.norm f) q m := by
  have hκ : c.κ = fun r => errorConstant r (c.C r) := by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (errorConstant_nonneg r (c.nonnegC r))]
  simp only [residual,metricForcedResidualBudget,hκ,tensorOrder_emptyMetricPolynomial,
    Nat.zero_add,zero_div,add_zero]
  ring
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.RealModes
theorem card_quadraticLabel_le (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (QuadraticLabel ι) ≤ Fintype.card ι + 2*(Fintype.card ι)^2 := by
  change Fintype.card (ι ⊕ (Σ i : ι, {j : ι // j ≠ i} × Bool)) ≤ _
  rw [Fintype.card_sum,Fintype.card_sigma]
  apply Nat.add_le_add_left
  calc
    (∑ i : ι, Fintype.card ({j : ι // j ≠ i} × Bool)) ≤
        ∑ _i : ι, Fintype.card ι*2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.card_prod,Fintype.card_bool]
      exact Nat.mul_le_mul_right 2 (Fintype.card_subtype_le _)
    _ = 2*(Fintype.card ι)^2 := by simp; ring
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open SmallModes RealModes
variable {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : TopologicalSpace.Compacts Base} {τ : ℝ} {s : ℝ≥0}
lemma metric_sizeFactor_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0) (q m : ℕ) :
    c.sizeFactor q m = metricForcedSizeBudget c.C c.J (fun _ => 1) q m := by
  have hD' : c.D = (fun _ => 0) := funext hD
  simp only [sizeFactor,metricForcedSizeBudget,tensorOrder_emptyMetricPolynomial,hD',mul_one]
  ring
lemma metric_residualFactor_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0) (q m : ℕ) :
    c.residualFactor q m = metricForcedResidualBudget c.C c.J (fun _ => 1) q m := by
  have hκ : c.κ = fun r => errorConstant r (c.C r) := by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (errorConstant_nonneg r (c.nonnegC r))]
  simp only [residualFactor,metricForcedResidualBudget,hκ,tensorOrder_emptyMetricPolynomial,
    Nat.zero_add,mul_one]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
 public def splitInputBudget (q m : ℕ) (I S : ℕ → ℝ) : ℝ :=
  let k := PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m
  tensorChartBudget k (I k) (I (k+1))*S k
 public def splitSizeBudget (q m : ℕ) (C J I S : ℕ → ℝ) : ℝ :=
  max 1 (metricForcedSizeBudget C J (fun _ => 1) q m)*splitInputBudget q m I S
 public def splitResidualBudget (q m : ℕ) (C J I S : ℕ → ℝ) : ℝ :=
  max 1 (metricForcedResidualBudget C J (fun _ => 1) q m)*splitInputBudget q m I S
 theorem explicit_finite_split_cancellation {ι : Type*} [Fintype ι]
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (φ : JetPolynomial.Base → ℝ) (K : Compacts SmallModes.Base)
    (L : ι → Compacts JetPolynomial.Base)
    (T : (i : ι) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (modeSupport (L i)))
    {τ : ℝ} {s : ℝ≥0}
    (c : (i : ι) → PolynomialSolveData emptyMetricPolynomial 0 G hG φ (L i) τ s)
    (hτ : 0 < τ) (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hLK : ∀ i, (modeSupport (L i) : Set SmallModes.Base) ⊆ K)
    (C J I S : ℕ → ℝ) (hI : ∀ m, 1 ≤ I m) (hS : ∀ m, 1 ≤ S m)
    (hc : ∀ i, (c i).C = C ∧ (c i).D = (fun _ => 0) ∧ (c i).J = J)
    (hi : ∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (c i).e.target,
      ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I m)
    (hT : ∀ m i A, supportedWeightedSeminorm (modeSupport (L i)) s m (T i A) ≤
      S m * supportedWeightedSeminorm K s m A)
    (hsum : ∀ A x, ∑ i, T i A x = A x) (q : ℕ)
    (A : SupportedField (F := ComplexTensor) K) :
    ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        ((Fintype.card ι : ℝ)*splitSizeBudget q m C J I S *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder
            (P := emptyMetricPolynomial) q m) A) X) ∧
      (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        ((τ/s)^(q+1)*(Fintype.card ι : ℝ)*splitResidualBudget q m C J I S *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder
            (P := emptyMetricPolynomial) q m) A)
        (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
          QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  have hsmall : τ/s+(0:ℝ)/τ^tensorLoss emptyMetricPolynomial ≤ 1 := by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  obtain ⟨X,hX,hsp,hb,hr⟩ := finite_polynomial_cancellation emptyMetricPolynomial 0 hG
    (fun _ : ι => φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i => T i A) q
  have hn (i : ι) (m : ℕ) : (c i).norm (T i A) m ≤
      (tensorChartBudget m (I m) (I (m+1))*S m)*supportedWeightedSeminorm K s m A := by
    have hh := (c i).norm_le_of_weightedBound hs hs1 I hI (hi i) m
      (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
      ((weightedBound_of_supportedSeminorm s m (T i A)).mono_const (hT m i A))
    simpa only [mul_assoc] using hh
  have hsize (i : ι) (m : ℕ) : (c i).size (T i A) q m ≤
      splitSizeBudget q m C J I S * supportedWeightedSeminorm K s
        (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A := by
    rw [(c i).size_eq_factor]
    calc
      _ ≤ (c i).sizeFactor q m * (splitInputBudget q m I S *
          supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) :=
        mul_le_mul_of_nonneg_left (hn i _) ((c i).sizeFactor_nonneg q m)
      _ ≤ max 1 (metricForcedSizeBudget C J (fun _ => 1) q m) *
          (splitInputBudget q m I S * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) := by
        have hf : (c i).sizeFactor q m ≤
            max 1 (metricForcedSizeBudget C J (fun _ => 1) q m) := by
          rw [(c i).metric_sizeFactor_eq (fun r => congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        apply mul_le_mul_of_nonneg_right hf
        exact mul_nonneg (mul_nonneg (tensorChartBudget_nonneg _
          (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
            (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _ = _ := by unfold splitSizeBudget; ring
  have hres (i : ι) (m : ℕ) : (c i).residual (T i A) q m ≤
      (τ/s)^(q+1)*splitResidualBudget q m C J I S * supportedWeightedSeminorm K s
        (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A := by
    rw [(c i).residual_eq_factor]
    simp only [zero_div,add_zero]
    calc
      _ ≤ (τ/s)^(q+1)*(c i).residualFactor q m * (splitInputBudget q m I S *
          supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) :=
        mul_le_mul_of_nonneg_left (hn i _) (mul_nonneg
          (pow_nonneg (div_nonneg hτ.le hs.le) _) ((c i).residualFactor_nonneg q m))
      _ ≤ (τ/s)^(q+1)*max 1 (metricForcedResidualBudget C J (fun _ => 1) q m) *
          (splitInputBudget q m I S * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg hτ.le hs.le) _)
          rw [(c i).metric_residualFactor_eq (fun r => congrFun (hc i).2.1 r),
            (hc i).1,(hc i).2.2]
          exact le_max_right _ _
        · exact mul_nonneg (mul_nonneg (tensorChartBudget_nonneg _
            (zero_le_one.trans (hI _)) (zero_le_one.trans (hI _)))
              (zero_le_one.trans (hS _))) (apply_nonneg _ _)
      _ = _ := by unfold splitResidualBudget; ring
  have hdisp (x : SmallModes.Base) :
      ∑ i, QuadraticMean.displacement τ (coordinatePhase φ) (T i A) x =
        QuadraticMean.displacement τ (coordinatePhase φ) A x := by
    simp only [QuadraticMean.displacement]
    rw [← QuadraticMean.realMode_sum,hsum A x]
  refine ⟨X,hX,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hsp hx)
    exact hLK i hi
  · intro m
    apply (hb m).mono_const
    calc
      _ ≤ ∑ _i : ι, splitSizeBudget q m C J I S * supportedWeightedSeminorm K s
          (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A :=
        Finset.sum_le_sum (fun i _ => hsize i m)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  · intro m
    have hsumres : (∑ i, (c i).residual (T i A) q m) ≤
        (τ/s)^(q+1)*(Fintype.card ι : ℝ)*splitResidualBudget q m C J I S *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder
            (P := emptyMetricPolynomial) q m) A := by
      calc
        _ ≤ ∑ _i : ι, (τ/s)^(q+1)*splitResidualBudget q m C J I S *
            supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder
              (P := emptyMetricPolynomial) q m) A :=
          Finset.sum_le_sum (fun i _ => hres i m)
        _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
    simpa only [coordinateFullLinearized_unperturbed,hdisp,Pi.add_def] using
      (hr m).mono_const hsumres
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation RealModes
lemma tensorChartBudget_polynomial (m : ℕ) (I J : ℝ → ℝ)
    (hI : HasPolynomialBound I) (hJ : HasPolynomialBound J) :
    HasPolynomialBound (fun x => tensorChartBudget m (I x) (J x)) := by
  unfold tensorChartBudget
  repeat first
    | exact hI
    | exact hJ
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
lemma splitInputBudget_polynomial (q m : ℕ) (I S : ℕ → ℝ → ℝ)
    (hI : ∀ j, HasPolynomialBound (I j)) (hS : ∀ j, HasPolynomialBound (S j)) :
    HasPolynomialBound (fun x => splitInputBudget q m (fun j => I j x) (fun j => S j x)) := by
  unfold splitInputBudget
  exact (tensorChartBudget_polynomial _ _ _ (hI _) (hI _)).mul (hS _)
lemma splitSizeBudget_polynomial (q m : ℕ) (C J I S : ℕ → ℝ → ℝ)
    (hC : ∀ j, HasPolynomialBound (C j)) (hJ : ∀ j, HasPolynomialBound (J j))
    (hI : ∀ j, HasPolynomialBound (I j)) (hS : ∀ j, HasPolynomialBound (S j))
    (hC1 : ∀ j x, 1 ≤ x → 1 ≤ C j x) :
    HasPolynomialBound (fun x => splitSizeBudget q m
      (fun j => C j x) (fun j => J j x) (fun j => I j x) (fun j => S j x)) := by
  exact ((polynomialBound_const zero_le_one).max
    (metricForcedSizeBudget_polynomial C J (fun _ _ => 1) hC hJ
      (fun _ => polynomialBound_const zero_le_one) hC1 q m)).mul
        (splitInputBudget_polynomial q m I S hI hS)
lemma splitResidualBudget_polynomial (q m : ℕ) (C J I S : ℕ → ℝ → ℝ)
    (hC : ∀ j, HasPolynomialBound (C j)) (hJ : ∀ j, HasPolynomialBound (J j))
    (hI : ∀ j, HasPolynomialBound (I j)) (hS : ∀ j, HasPolynomialBound (S j))
    (hC1 : ∀ j x, 1 ≤ x → 1 ≤ C j x) :
    HasPolynomialBound (fun x => splitResidualBudget q m
      (fun j => C j x) (fun j => J j x) (fun j => I j x) (fun j => S j x)) := by
  exact ((polynomialBound_const zero_le_one).max
    (metricForcedResidualBudget_polynomial C J (fun _ _ => 1) hC hJ
      (fun _ => polynomialBound_const zero_le_one) hC1 q m)).mul
        (splitInputBudget_polynomial q m I S hI hS)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes
public structure NoncriticalPhaseChart (φ : Base → ℝ) where
  chart : OpenPartialHomeomorph Base Base
  phase : ∀ x, (chart x).1 = φ x
  smooth : ContDiff ℝ ∞ chart
  smoothInverse : ContDiff ℝ ∞ chart.symm
  sourceCompact : Compacts Base
  targetCompact : Compacts Base
  sourceBound : chart.source ⊆ sourceCompact
  targetBound : chart.target ⊆ targetCompact
 theorem exists_noncriticalPhaseChart {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {p : Base} (hp : phaseDerivative φ p ≠ 0) :
    ∃ c : NoncriticalPhaseChart φ, p ∈ c.chart.source := by
  obtain ⟨e,hep,hphase,he,hi⟩ := exists_extended_phase_chart hφ hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp e.open_source p hep
  let V := Metric.ball p (r/2)
  let KE := Metric.closedBall p (r/2)
  have hKE : IsCompact KE := isCompact_closedBall p (r/2)
  let KV := e '' KE
  have hKV : IsCompact KV := hKE.image he.continuous
  let d := e.restrOpen V Metric.isOpen_ball
  refine ⟨⟨d,hphase,he,hi,⟨KE,hKE⟩,⟨KV,hKV⟩,?_,?_⟩,?_⟩
  · intro x hx
    exact Metric.ball_subset_closedBall hx.2
  · intro y hy
    refine ⟨d.symm y,Metric.ball_subset_closedBall (d.map_target hy).2,?_⟩
    exact d.right_inv hy
  · exact ⟨hep,Metric.mem_ball_self (by linarith)⟩
 theorem finite_noncritical_phase_cover {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) (hφK : ∀ p ∈ (K : Set Base), phaseDerivative φ p ≠ 0) :
    ∃ (t : Finset K) (c : t → NoncriticalPhaseChart φ),
      (K : Set Base) ⊆ ⋃ i : t, (c i).chart.source := by
  classical
  choose c hc using fun p : K => exists_noncriticalPhaseChart hφ (hφK p p.property)
  have hcover : (K : Set Base) ⊆ ⋃ p : K, (c p).chart.source := by
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hc ⟨p,hp⟩⟩
  obtain ⟨t,ht⟩ := K.isCompact.elim_finite_subcover (fun p : K => (c p).chart.source)
    (fun p => (c p).chart.open_source) hcover
  refine ⟨t,fun i => c i.val,?_⟩
  intro p hp
  obtain ⟨i,hit,hi⟩ := mem_iUnion₂.mp (ht hp)
  exact mem_iUnion.mpr ⟨⟨i,hit⟩,hi⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes
public def planeAdjugate (A : Base →L[ℝ] Base) : Base →L[ℝ] Base :=
  (((A dy).2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (A dy).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(A dx).2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (A dx).1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
lemma planeAdjugate_apply (A : Base →L[ℝ] Base) (v : Base) :
    planeAdjugate A v = ((A dy).2*v.1-(A dy).1*v.2,
      -(A dx).2*v.1+(A dx).1*v.2) := rfl
lemma planeAdjugate_comp (A : Base →L[ℝ] Base) :
    (planeAdjugate A).comp A = coordDet A • ContinuousLinearMap.id ℝ Base := by
  apply ContinuousLinearMap.ext
  intro v
  change planeAdjugate A (A v) = coordDet A • v
  rw [planeAdjugate_apply,linear_apply_basis A v]
  apply Prod.ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,coordDet] <;> ring
lemma planeAdjugate_norm_le (A : Base →L[ℝ] Base) : ‖planeAdjugate A‖ ≤ 2*‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [planeAdjugate_apply,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
  have hdx : ‖A dx‖ ≤ ‖A‖ := by simpa [dx] using A.le_opNorm dx
  have hdy : ‖A dy‖ ≤ ‖A‖ := by simpa [dy] using A.le_opNorm dy
  have ha := (norm_fst_le (A dx)).trans hdx
  have hb := (norm_snd_le (A dx)).trans hdx
  have hc := (norm_fst_le (A dy)).trans hdy
  have hd := (norm_snd_le (A dy)).trans hdy
  have hv1 := norm_fst_le v
  have hv2 := norm_snd_le v
  simp only [Real.norm_eq_abs] at ha hb hc hd hv1 hv2
  constructor
  · calc
      _ ≤ |(A dy).2*v.1|+|(A dy).1*v.2| := abs_sub _ _
      _ ≤ ‖A‖*‖v‖+‖A‖*‖v‖ := by rw [abs_mul,abs_mul]; gcongr
      _ = _ := by ring
  · calc
      _ ≤ |-(A dx).2*v.1|+|(A dx).1*v.2| := abs_add_le _ _
      _ ≤ ‖A‖*‖v‖+‖A‖*‖v‖ := by rw [abs_mul,abs_neg,abs_mul]; gcongr
      _ = _ := by ring
public def planeAdjugateOperator : (Base →L[ℝ] Base) →L[ℝ] (Base →L[ℝ] Base) :=
  LinearMap.mkContinuous
    { toFun := planeAdjugate
      map_add' := by
        intro A B
        apply ContinuousLinearMap.ext
        intro v
        change planeAdjugate (A+B) v = planeAdjugate A v + planeAdjugate B v
        simp only [planeAdjugate_apply,add_apply,Prod.fst_add,Prod.snd_add]
        ext <;> dsimp <;> ring
      map_smul' := by
        intro c A
        apply ContinuousLinearMap.ext
        intro v
        change planeAdjugate (c • A) v = c • planeAdjugate A v
        simp only [planeAdjugate_apply,smul_apply,Prod.smul_fst,
          Prod.smul_snd,smul_eq_mul,Prod.smul_mk]
        ext <;> dsimp <;> ring }
    2 planeAdjugate_norm_le
lemma planeAdjugateOperator_norm_le : ‖planeAdjugateOperator‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) planeAdjugate_norm_le
lemma inverse_matrix_comp (A : Base →L[ℝ] Base) (hA : coordDet A ≠ 0) :
    ((coordDet A)⁻¹ • planeAdjugate A).comp A = ContinuousLinearMap.id ℝ Base := by
  rw [ContinuousLinearMap.smul_comp,planeAdjugate_comp,smul_smul,inv_mul_cancel₀ hA,one_smul]
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
public def inverseJacobianField (A : Base → Base →L[ℝ] Base) (x : Base) : Base →L[ℝ] Base :=
  (coordDet (A x))⁻¹ • planeAdjugate (A x)
lemma contDiffOn_coordDet {U : Set Base} {A : Base → Base →L[ℝ] Base}
    (hA : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun x => coordDet (A x)) U := by
  have hx : ContDiffOn ℝ ∞ (fun x => A x dx) U := hA.clm_apply contDiffOn_const
  have hy : ContDiffOn ℝ ∞ (fun x => A x dy) U := hA.clm_apply contDiffOn_const
  exact (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)
lemma contDiffOn_inverseJacobianField {U : Set Base} {A : Base → Base →L[ℝ] Base}
    (hA : ContDiffOn ℝ ∞ A U) (hne : ∀ x ∈ U, coordDet (A x) ≠ 0) :
    ContDiffOn ℝ ∞ (inverseJacobianField A) U :=
  ((contDiffOn_coordDet hA).inv hne).smul
    (planeAdjugateOperator.contDiff.comp_contDiffOn hA)
lemma weighted_coordDet {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {A : Base → Base →L[ℝ] Base} (hA : ContDiffOn ℝ ∞ A U)
    {s C : ℝ} {m : ℕ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hb : WeightedBound U s m C A) :
    WeightedBound U s m (2^(m+1)*C^2) (fun x => coordDet (A x)) := by
  have he (v : Base) (hv : ‖v‖ ≤ 1) (π : Base →L[ℝ] ℝ) (hπ : ‖π‖ ≤ 1) :
      WeightedBound U s m C (fun x => π (A x v)) := by
    have hh := (hb.clm_apply_const hU hs hA v).linear hU hs
      (hA.clm_apply contDiffOn_const) π
    apply hh.mono_const
    calc
      ‖π‖*(‖v‖*C) ≤ 1*(1*C) := by gcongr
      _ = C := by ring
  have hdx : ‖dx‖ ≤ (1 : ℝ) := by simp [dx]
  have hdy : ‖dy‖ ≤ (1 : ℝ) := by simp [dy]
  have ha := he dx hdx (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hb' := he dy hdy (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ..)
  have hc := he dx hdx (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hd := he dy hdy (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ..)
  have hx : ContDiffOn ℝ ∞ (fun x => A x dx) U := hA.clm_apply contDiffOn_const
  have hy : ContDiffOn ℝ ∞ (fun x => A x dy) U := hA.clm_apply contDiffOn_const
  have had := ha.mul_real hU hs hC hC hx.fst hy.snd hd
  have hcb := hc.mul_real hU hs hC hC hx.snd hy.fst hb'
  have hh := had.sub hU hs (hx.fst.mul hy.snd) (hx.snd.mul hy.fst) hcb
  exact (hh.congr (fun _ _ => rfl)).mono_const (by rw [pow_succ]; linarith)
public def inverseJacobianBudget (m : ℕ) (C K : ℝ) : ℝ :=
  2^m*((m.factorial : ℝ)^2*K^(m+1)*(1+2^(m+1)*C^2)^m)*(2*C)
theorem weighted_inverseJacobianField {U : Set Base} (hU : UniqueDiffOn ℝ U)
    {A : Base → Base →L[ℝ] Base} (hA : ContDiffOn ℝ ∞ A U)
    {s C K : ℝ} {m : ℕ} (hs : 0 < s) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hb : WeightedBound U s m C A)
    (hne : ∀ x ∈ U, coordDet (A x) ≠ 0)
    (hinv : ∀ x ∈ U, ‖(coordDet (A x))⁻¹‖ ≤ K) :
    WeightedBound U s m (inverseJacobianBudget m C K) (inverseJacobianField A) := by
  have hC0 := zero_le_one.trans hC
  have hd := weighted_coordDet hU hA hs.le hC0 hb
  have hD : 0 ≤ 2^(m+1)*C^2 := by positivity
  have hd' := hd.mono_const (le_add_of_nonneg_left zero_le_one)
  have hi := hd'.inv_real hU hs (by linarith : 1 ≤ 1+2^(m+1)*C^2) hK
    (contDiffOn_coordDet hA) hne hinv
  have ha := (hb.linear hU hs.le hA planeAdjugateOperator).mono_const
    (mul_le_mul_of_nonneg_right planeAdjugateOperator_norm_le hC0)
  exact hi.smul_real hU hs.le (by positivity) (by positivity)
    ((contDiffOn_coordDet hA).inv hne) (planeAdjugateOperator.contDiff.comp_contDiffOn hA) ha
lemma inverseJacobianBudget_polynomial (m : ℕ) (C K : ℝ → ℝ)
    (hC : HasPolynomialBound C) (hK : HasPolynomialBound K) :
    HasPolynomialBound (fun x => inverseJacobianBudget m (C x) (K x)) := by
  unfold inverseJacobianBudget
  repeat first
    | exact hC
    | exact hK
    | apply HasPolynomialBound.add
    | apply HasPolynomialBound.mul
    | apply HasPolynomialBound.pow
    | (apply polynomialBound_const; positivity)
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
public def inverseChartJetBudget : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, B => inverseChartJetBudget n B +
      (n.factorial : ℝ)*B*(inverseChartJetBudget n B)^n
lemma inverseChartJetBudget_one_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    1 ≤ inverseChartJetBudget n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpos : 0 ≤ (n.factorial : ℝ)*B*(inverseChartJetBudget n B)^n := by
      have hb := zero_le_one.trans ih
      positivity
    exact ih.trans (le_add_of_nonneg_right hpos)
lemma inverseChartJetBudget_le_succ (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    inverseChartJetBudget n B ≤ inverseChartJetBudget (n+1) B := by
  have hb := zero_le_one.trans (inverseChartJetBudget_one_le n hB)
  change _ ≤ _ + _
  exact le_add_of_nonneg_right (by positivity)
lemma inverseChartJetBudget_polynomial (n : ℕ) :
    HasPolynomialBound (inverseChartJetBudget n) := by
  induction n with
  | zero => exact polynomialBound_const zero_le_one
  | succ n ih =>
    exact ih.add (((polynomialBound_const (Nat.cast_nonneg n.factorial)).mul
      polynomialBound_id).mul (ih.pow n))
theorem inverse_chart_positive_jets
    (e : OpenPartialHomeomorph Base Base)
    (hi : ContDiff ℝ ∞ e.symm) (J : Base → Base →L[ℝ] Base)
    (hJ : ContDiffOn ℝ ∞ J e.source)
    (heq : ∀ y ∈ e.target, fderiv ℝ e.symm y = J (e.symm y))
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hjets : ∀ k ≤ m, ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ k J e.source x‖ ≤ B) :
    ∀ j, 1 ≤ j → j ≤ m+1 → ∀ y ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ inverseChartJetBudget (m+1) B := by
  have hstep : ∀ n ≤ m+1, ∀ j, 1 ≤ j → j ≤ n → ∀ y ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ inverseChartJetBudget n B := by
    intro n
    induction n with
    | zero => intro hn j hj hjn; omega
    | succ n ih =>
      intro hn j hj hjn y hy
      by_cases hjold : j ≤ n
      · exact (ih (by omega) j hj hjold y hy).trans (inverseChartJetBudget_le_succ n hB)
      have hjnew : j = n+1 := by omega
      subst j
      have hcomp := norm_iteratedFDerivWithin_comp_le hJ hi.contDiffOn
        (WithTop.coe_le_coe.mpr le_top) e.open_source.uniqueDiffOn
        e.open_target.uniqueDiffOn (fun x hx => e.map_target hx) hy
        (fun k hk => hjets k (by omega) _ (e.map_target hy))
        (fun k hk hkn => (ih (by omega) k hk hkn y hy).trans
          (by
            simpa only [pow_one] using
              pow_le_pow_right₀ (inverseChartJetBudget_one_le n hB) hk))
      have heq' : EqOn (fderivWithin ℝ e.symm e.target) (J ∘ e.symm) e.target := by
        intro x hx
        rw [fderivWithin_of_isOpen e.open_target hx]
        exact heq x hx
      rw [← norm_iteratedFDerivWithin_fderivWithin e.open_target.uniqueDiffOn hy,
        iteratedFDerivWithin_congr heq' hy]
      exact hcomp.trans (le_add_of_nonneg_left
        (zero_le_one.trans (inverseChartJetBudget_one_le n hB)))
  exact hstep (m+1) le_rfl
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates
lemma inverse_chart_derivative_eq_field
    (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) {y : Base} (hy : y ∈ e.target) :
    fderiv ℝ e.symm y = inverseJacobianField (fderiv ℝ e) (e.symm y) := by
  have hdet := coordDet_fderiv_ne_zero_of_local_inverse e.open_source e.open_target
    he.contDiffOn hi.contDiffOn (fun x hx => e.map_source hx)
    (fun x hx => e.left_inv hx) (e.map_target hy)
  have hleft := inverse_matrix_comp (fderiv ℝ e (e.symm y)) hdet
  have hright := inverse_chart_derivative e he hi hy
  change fderiv ℝ e.symm y =
    (coordDet (fderiv ℝ e (e.symm y)))⁻¹ • planeAdjugate (fderiv ℝ e (e.symm y))
  rw [← ContinuousLinearMap.id_comp (fderiv ℝ e.symm y),← hleft,
    ContinuousLinearMap.comp_assoc,hright,ContinuousLinearMap.comp_id]
theorem polynomial_inverse_chart_bound (m : ℕ) :
    ∃ d : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (e : OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm →
    ∀ B : ℝ, 1 ≤ B →
      (∀ j, 1 ≤ j → j ≤ m+1 → ∀ x ∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B) →
      (∀ x ∈ e.source, ‖(coordDet (fderiv ℝ e x))⁻¹‖ ≤ B) →
      ∀ j, 1 ≤ j → j ≤ m+1 → ∀ y ∈ e.target,
        ‖iteratedFDerivWithin ℝ j e.symm e.target y‖ ≤ C*B^d := by
  have hpoly := (inverseChartJetBudget_polynomial (m+1)).comp
    ((polynomialBound_const zero_le_one).add
      (inverseJacobianBudget_polynomial m (fun x => x) (fun x => x)
        polynomialBound_id polynomialBound_id))
    (fun B hB => le_add_of_nonneg_right (by
      dsimp [inverseJacobianBudget]
      have hB0 := zero_le_one.trans hB
      positivity))
  obtain ⟨d,C,hC,hpoly⟩ := hpoly
  refine ⟨d,C,hC,?_⟩
  intro e he hi B hB hfwd hdet j hj hjm y hy
  have hB0 := zero_le_one.trans hB
  have hA : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source :=
    (he.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hbA : WeightedBound e.source 1 m B (fderiv ℝ e) := by
    intro k hk x hx
    simp only [one_pow,one_mul]
    have hsame := iteratedFDerivWithin_congr
      (fun z hz => fderivWithin_of_isOpen e.open_source hz
        (𝕜 := ℝ) (f := (e : Base → Base))) hx (𝕜 := ℝ) (n := k)
    rw [← hsame,norm_iteratedFDerivWithin_fderivWithin e.open_source.uniqueDiffOn hx]
    exact hfwd (k+1) (by omega) (by omega) x hx
  have hne : ∀ x ∈ e.source, coordDet (fderiv ℝ e x) ≠ 0 := fun x hx =>
    coordDet_fderiv_ne_zero_of_local_inverse e.open_source e.open_target
      he.contDiffOn hi.contDiffOn (fun z hz => e.map_source hz) (fun z hz => e.left_inv hz) hx
  have hbJ := weighted_inverseJacobianField e.open_source.uniqueDiffOn hA
    zero_lt_one hB hB hbA hne hdet
  have hJ := contDiffOn_inverseJacobianField hA hne
  have hbound : ∀ k ≤ m, ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ k (inverseJacobianField (fderiv ℝ e)) e.source x‖ ≤
        1+inverseJacobianBudget m B B := by
    intro k hk x hx
    have hh := hbJ k hk x hx
    simp only [one_pow,one_mul] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hJB : 0 ≤ 1+inverseJacobianBudget m B B := by
    dsimp [inverseJacobianBudget]
    positivity
  exact (inverse_chart_positive_jets e hi (inverseJacobianField (fderiv ℝ e)) hJ
    (fun z hz => inverse_chart_derivative_eq_field e he hi hz) hJB hbound j hj hjm y hy).trans
      (hpoly B hB).2
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma inverse_chart_det_inv (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) {y : Base} (hy : y ∈ e.target) :
    (coordDet (fderiv ℝ e.symm y))⁻¹ = coordDet (fderiv ℝ e (e.symm y)) := by
  have hd := congrArg coordDet (inverse_chart_derivative e he hi hy)
  rw [coordDet_comp,coordDet_id] at hd
  have hn : coordDet (fderiv ℝ e.symm y) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact zero_ne_one hd
  have hh := congrArg (fun t => t*(coordDet (fderiv ℝ e.symm y))⁻¹) hd
  simpa only [mul_assoc,mul_inv_cancel₀ hn,mul_one,one_mul] using hh.symm
lemma realSecond_nonlinear_chart {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) (hphase : ∀ x, (e x).1 = φ x)
    {y : Base} (hy : y ∈ e.target)
    (hImm : Function.Injective (fderiv ℝ F (e.symm y))) :
    realSecond (F ∘ e.symm) y = (coordDet (fderiv ℝ e.symm y))^2 •
      secondQuadratic (realSecondTensor F (e.symm y))
        (-(phaseDerivative φ (e.symm y)).2,(phaseDerivative φ (e.symm y)).1) := by
  have hdet := coordDet_fderiv_ne_zero_of_local_inverse e.open_target e.open_source
    hi.contDiffOn he.contDiffOn (fun z hz => e.map_target hz) (fun z hz => e.right_inv hz) hy
  have hh := phase_length_comp_smooth hF hi (phaseDerivative φ (e.symm y)) y
    (gramDet_ne_zero_of_injective _ hImm) hdet
  rw [inverse_chart_phase_covector hφ e hi hphase hy] at hh
  have hdx : (-(dx : Base).2,(dx : Base).1) = dy := by simp [dx,dy]
  rw [hdx] at hh
  change secondQuadratic (realSecondTensor (F ∘ e.symm) y) dy = _ at hh
  change realSecondForm (F ∘ e.symm) dy dy y = _
  rw [realSecondForm_quadratic (hF.comp hi)]
  exact hh
theorem inverse_gram_nonlinear_chart_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) {y : Base} (hy : y ∈ e.target)
    {D K : ℝ} (_hD : 0 ≤ D) (hK : 0 ≤ K)
    (hdet : |coordDet (fderiv ℝ e (e.symm y))| ≤ D)
    (hG : ‖(NormalFrame.gramDet (coordDeriv dx F (e.symm y))
      (coordDeriv dy F (e.symm y)))⁻¹‖ ≤ K) :
    ‖(NormalFrame.gramDet (coordDeriv dx (F ∘ e.symm) y)
      (coordDeriv dy (F ∘ e.symm) y))⁻¹‖ ≤ K*D^2 := by
  have hg := gramDet_comp_smooth hF hi y
  change _ = (coordDet (fderiv ℝ e.symm y))^2 * _ at hg
  rw [hg,mul_inv_rev,← inv_pow,norm_mul,norm_pow,inverse_chart_det_inv e he hi hy,
    Real.norm_eq_abs]
  exact mul_le_mul hG (pow_le_pow_left₀ (abs_nonneg _) hdet 2) (by positivity) hK
theorem inverse_normal_nonlinear_chart_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph Base Base) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) (hphase : ∀ x, (e x).1 = φ x)
    {y : Base} (hy : y ∈ e.target) {D K : ℝ} (_hD : 0 ≤ D)
    (hdet : |coordDet (fderiv ℝ e (e.symm y))| ≤ D)
    (hImm : Function.Injective (fderiv ℝ F (e.symm y)))
    (hgood : Good (realSecondTensor F (e.symm y)) (phaseDerivative φ (e.symm y)))
    (hN : ‖secondQuadratic (realSecondTensor F (e.symm y))
      (-(phaseDerivative φ (e.symm y)).2,(phaseDerivative φ (e.symm y)).1)‖⁻¹ ≤ K) :
    ‖(realSecond (F ∘ e.symm) y ⬝ᵥ realSecond (F ∘ e.symm) y)⁻¹‖ ≤ K^2*D^4 := by
  let S := secondQuadratic (realSecondTensor F (e.symm y))
    (-(phaseDerivative φ (e.symm y)).2,(phaseDerivative φ (e.symm y)).1)
  have hSn : 0 < ‖S‖ := norm_pos_iff.mpr hgood.2
  have hSi : ‖(S ⬝ᵥ S)⁻¹‖ ≤ K^2 := by
    have hh := norm_inv_dot_self_le hSn le_rfl
    rw [← inv_pow] at hh
    exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr hSn.le) hN 2)
  rw [realSecond_nonlinear_chart hF hφ e he hi hphase hy hImm,
    smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,mul_inv_rev,← inv_pow,norm_mul,norm_pow,
    inverse_chart_det_inv e he hi hy]
  calc
    _ ≤ K^2*D^2*D^2 := by
      gcongr
      · simpa only [Real.norm_eq_abs] using hdet
      · simpa only [Real.norm_eq_abs] using hdet
    _ = K^2*D^4 := by ring
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma coordDet_abs_le_norm (A : Base →L[ℝ] Base) : |coordDet A| ≤ 2*‖A‖^2 := by
  have hx : ‖A dx‖ ≤ ‖A‖ := by simpa [dx] using A.le_opNorm dx
  have hy : ‖A dy‖ ≤ ‖A‖ := by simpa [dy] using A.le_opNorm dy
  have ha := (norm_fst_le (A dx)).trans hx
  have hb := (norm_snd_le (A dx)).trans hx
  have hc := (norm_fst_le (A dy)).trans hy
  have hd := (norm_snd_le (A dy)).trans hy
  simp only [Real.norm_eq_abs] at ha hb hc hd
  calc
    |coordDet A| ≤ |(A dx).1*(A dy).2|+|(A dx).2*(A dy).1| := abs_sub _ _
    _ ≤ ‖A‖*‖A‖+‖A‖*‖A‖ := by rw [abs_mul,abs_mul]; gcongr
    _ = 2*‖A‖^2 := by ring
lemma chart_jacobian_bounds (e : OpenPartialHomeomorph Base Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm) {J : ℝ}
    (_hJ : 0 ≤ J)
    (hf : ∀ x ∈ e.source, ‖fderiv ℝ e x‖ ≤ J)
    (hb : ∀ x ∈ e.target, ‖fderiv ℝ e.symm x‖ ≤ J) :
    ∀ x ∈ e.source, |coordDet (fderiv ℝ e x)| ≤ 2*J^2 ∧
      ‖(coordDet (fderiv ℝ e x))⁻¹‖ ≤ 2*J^2 := by
  intro x hx
  constructor
  · exact (coordDet_abs_le_norm _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2)
        (by norm_num))
  · have hh := inverse_chart_det_inv e.symm hi he hx
    change (coordDet (fderiv ℝ e x))⁻¹ = coordDet (fderiv ℝ e.symm (e x)) at hh
    rw [hh,Real.norm_eq_abs]
    exact (coordDet_abs_le_norm _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (hb (e x) (e.map_source hx)) 2) (by norm_num))
lemma restrict_chart_forward_jets (e : OpenPartialHomeomorph Base Base)
    (U : Set Base) (hU : IsOpen U) (J : ℕ → ℝ)
    (hb : ∀ m j, j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m) :
    ∀ m j, j ≤ m → ∀ x ∈ (e.restrOpen U hU).source,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU)
        (e.restrOpen U hU).source x‖ ≤ J m := by
  intro m j hj x hx
  have hh := hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_source hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_source hx] using hh
lemma restrict_chart_inverse_jets (e : OpenPartialHomeomorph Base Base)
    (U : Set Base) (hU : IsOpen U) (J : ℕ → ℝ)
    (hb : ∀ m j, j ≤ m → ∀ x ∈ e.target,
      ‖iteratedFDerivWithin ℝ j e.symm e.target x‖ ≤ J m) :
    ∀ m j, j ≤ m → ∀ x ∈ (e.restrOpen U hU).target,
      ‖iteratedFDerivWithin ℝ j (e.restrOpen U hU).symm
        (e.restrOpen U hU).target x‖ ≤ J m := by
  intro m j hj x hx
  have hh := hb m j hj x hx.1
  rw [iteratedFDerivWithin_of_isOpen j e.open_target hx.1] at hh
  simpa only [OpenPartialHomeomorph.coe_restrOpen_symm,
    iteratedFDerivWithin_of_isOpen j (e.restrOpen U hU).open_target hx] using hh
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
lemma continuousAt_phaseNormal {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Base)
    (hD : NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0) :
    ContinuousAt (fun y => secondQuadratic (realSecondTensor F y)
      (-(phaseDerivative φ y).2,(phaseDerivative φ y).1)) x := by
  have hb := (contDiffAt_realSecondTensor hF x hD).continuousAt
  have hp := (continuous_phaseDerivative hφ).continuousAt (x := x)
  have hh : ContinuousAt (fun y : Base => (realSecondTensor F y,
      (-(phaseDerivative φ y).2,(phaseDerivative φ y).1))) x :=
    hb.prodMk (hp.snd.neg.prodMk hp.fst)
  have hc : ContinuousAt (fun z : (Fin 3 → RVec 4) × Base => secondQuadratic z.1 z.2)
      (realSecondTensor F x, (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)) :=
    (continuous_secondQuadratic (n := 4)).continuousAt
  exact hc.comp (f := fun y : Base => (realSecondTensor F y,
    (-(phaseDerivative φ y).2,(phaseDerivative φ y).1))) hh
lemma eventually_gram_reciprocal_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (x : Base) {B : ℝ} (hB : 0 < B)
    (hD : NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    (h : ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B) :
    ∀ᶠ y in 𝓝 x,
      ‖(NormalFrame.gramDet (coordDeriv dx F y) (coordDeriv dy F y))⁻¹‖ < 2*B := by
  have hc := ((continuous_gramDet_field hF).continuousAt (x := x)).inv₀ hD
  exact hc.norm.eventually (Iio_mem_nhds (lt_of_le_of_lt h (by linarith)))
lemma eventually_normal_reciprocal_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Base) {B : ℝ} (hB : 0 < B)
    (hD : NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x) ≠ 0)
    (hn : secondQuadratic (realSecondTensor F x)
      (-(phaseDerivative φ x).2,(phaseDerivative φ x).1) ≠ 0)
    (h : ‖secondQuadratic (realSecondTensor F x)
      (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖⁻¹ ≤ B) :
    ∀ᶠ y in 𝓝 x, ‖secondQuadratic (realSecondTensor F y)
      (-(phaseDerivative φ y).2,(phaseDerivative φ y).1)‖⁻¹ < 2*B := by
  have hc := (continuousAt_phaseNormal hF hφ x hD).norm.inv₀ (norm_ne_zero_iff.mpr hn)
  exact hc.eventually (Iio_mem_nhds (lt_of_le_of_lt h (by linarith)))
theorem phase_denominator_neighborhood {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Set Base) {B : ℝ} (hB : 0 < B)
    (hImm : ∀ x ∈ K, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ K, Good (realSecondTensor F x) (phaseDerivative φ x))
    (hgram : ∀ x ∈ K, ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B)
    (hnormal : ∀ x ∈ K, ‖secondQuadratic (realSecondTensor F x)
      (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖⁻¹ ≤ B) :
    ∃ U : Set Base, IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U,
      Function.Injective (fderiv ℝ F x) ∧ Good (realSecondTensor F x) (phaseDerivative φ x) ∧
      ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ 2*B ∧
      ‖secondQuadratic (realSecondTensor F x)
        (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖⁻¹ ≤ 2*B := by
  let S : Set Base := {x | Function.Injective (fderiv ℝ F x) ∧
    Good (realSecondTensor F x) (phaseDerivative φ x) ∧
    ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ 2*B ∧
    ‖secondQuadratic (realSecondTensor F x)
      (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖⁻¹ ≤ 2*B}
  refine ⟨interior S,isOpen_interior,?_,fun x hx => (show x ∈ S from interior_subset hx)⟩
  intro x hx
  have hD := gramDet_ne_zero_of_injective (fderiv ℝ F x) (hImm x hx)
  have hge := eventually_gram_reciprocal_bound hF x hB hD (hgram x hx)
  have hne := eventually_normal_reciprocal_bound hF hφ x hB hD (hgood x hx).2
    (hnormal x hx)
  have hb := (contDiffAt_realSecondTensor hF x hD).continuousAt
  have hp := (continuous_phaseDerivative hφ).continuousAt (x := x)
  have hgood' := good_eventually hb hp (hgood x hx)
  have hD' := (continuous_gramDet_field hF).continuousAt.eventually_ne hD
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hD',hgood',hge,hne] with y hyD hyg hyG hyN
  exact ⟨injective_of_gramDet_ne_zero _ hyD,hyg,hyG.le,hyN.le⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates PhaseGeometry
theorem realTwoJet_coordinate_prefix_bound
    {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    {U V : Set Base} (hU : IsOpen U) (hV : IsOpen V) (hTU : MapsTo T V U)
    {m : ℕ} {s C D : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C) (hD : 1 ≤ D)
    (hTd : ∀ j, 1 ≤ j → j ≤ m+2 → ∀ x ∈ V,
      ‖iteratedFDerivWithin ℝ j T V x‖ ≤ D)
    {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (hb : ∀ j ≤ m+2, WeightedBound U 1 j (C/s^(j-2)) F) :
    WeightedBound V s m (((m+2).factorial : ℝ)*D^(m+2)*C) (realTwoJet (F ∘ T)) := by
  apply realTwoJet_prefix_bound_on hV (hF.comp hT) hs hs1 (by positivity)
  intro j hj
  have hc (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) (x : Base) (hx : x ∈ V) :
      ‖iteratedFDerivWithin ℝ k T V x‖ ≤ D := hTd k hk (hkj.trans hj) x hx
  have hh := (hb j hj).comp_coordinates hV.uniqueDiffOn hU.uniqueDiffOn zero_lt_one le_rfl
    hD (div_nonneg hC (pow_nonneg hs.le _)) hT.contDiffOn hF.contDiffOn hTU hc
  apply hh.mono_const
  calc
    (j.factorial : ℝ)*(C/s^(j-2))*D^j = ((j.factorial : ℝ)*D^j)*C/s^(j-2) := by ring
    _ ≤ (((m+2).factorial : ℝ)*D^(m+2)*C)/s^(j-2) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
      apply mul_le_mul_of_nonneg_right _ hC
      gcongr
theorem polynomial_inverse_chart_twoJet_bound (m : ℕ) :
    ∃ d : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : RField 4) (e : OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm →
    ∀ s B : ℝ, 0 < s → s ≤ 1 → 1 ≤ B →
      (∀ j ≤ m+2, WeightedBound e.source 1 j (B/s^(j-2)) F) →
      (∀ j, 1 ≤ j → j ≤ m+2 → ∀ x ∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B) →
      (∀ x ∈ e.source, ‖(coordDet (fderiv ℝ e x))⁻¹‖ ≤ B) →
      WeightedBound e.target s m (C*B^d) (realTwoJet (F ∘ e.symm)) := by
  obtain ⟨d₀,C₀,hC₀,hInv⟩ := polynomial_inverse_chart_bound (m+1)
  have hp := ((polynomialBound_const (Nat.cast_nonneg (m+2).factorial)).mul
    (((polynomialBound_const (zero_le_one.trans hC₀)).mul (polynomialBound_id.pow d₀)).pow
      (m+2))).mul polynomialBound_id
  obtain ⟨d,C,hC,hpoly⟩ := hp
  refine ⟨d,C,hC,?_⟩
  intro F e hF he hi s B hs hs1 hB hFjet hejet hdet
  have hD : 1 ≤ C₀*B^d₀ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hB)
  have hb := realTwoJet_coordinate_prefix_bound hi e.open_source e.open_target
    (fun x hx => e.map_target hx) hs hs1 (zero_le_one.trans hB) hD
    (fun j hj hjm x hx => hInv e he hi B hB hejet hdet j hj (by omega) x hx) hF hFjet
  exact hb.mono_const (hpoly B hB).2
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes PhaseGeometry WeightedEstimates
theorem polynomial_nonlinear_phase_frame_bound (m : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ (F : RField 4) (φ : Base → ℝ) (e : OpenPartialHomeomorph Base Base),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ φ → ContDiff ℝ ∞ e → ContDiff ℝ ∞ e.symm →
      (∀ x, (e x).1 = φ x) →
    ∀ s B : ℝ, 0 < s → s ≤ 1 → 1 ≤ B →
      (∀ j ≤ m+2, WeightedBound e.source 1 j (B/s^(j-2)) F) →
      (∀ j, 1 ≤ j → j ≤ m+2 → ∀ x ∈ e.source,
        ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B) →
      (∀ x ∈ e.source, ‖(coordDet (fderiv ℝ e x))⁻¹‖ ≤ B) →
      (∀ x ∈ e.source, |coordDet (fderiv ℝ e x)| ≤ B) →
      (∀ x ∈ e.source, Function.Injective (fderiv ℝ F x)) →
      (∀ x ∈ e.source, Good (realSecondTensor F x) (phaseDerivative φ x)) →
      (∀ x ∈ e.source,
        ‖(NormalFrame.gramDet (coordDeriv dx F x) (coordDeriv dy F x))⁻¹‖ ≤ B) →
      (∀ x ∈ e.source, ‖secondQuadratic (realSecondTensor F x)
        (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖⁻¹ ≤ B) →
      ReconstructionCoefficientBound (fun x => complexify ((F ∘ e.symm) x))
        e.target s m (A*B^d) ∧
      WeightedBound e.target s m (A*B^d) (freeNormal (F ∘ e.symm)) := by
  obtain ⟨d₀,A₀,hA₀,hjet⟩ := polynomial_inverse_chart_twoJet_bound m
  obtain ⟨q,C,hC,hframe⟩ := polynomial_frame_envelope m
  let S : ℝ → ℝ := fun B => 1+A₀*B^d₀+B^3+B^6
  have hp : HasPolynomialBound S := by
    dsimp [S]
    repeat first
      | exact polynomialBound_id
      | apply HasPolynomialBound.add
      | apply HasPolynomialBound.mul
      | apply HasPolynomialBound.pow
      | (apply polynomialBound_const; positivity)
  obtain ⟨d,A,hA,hpoly⟩ := (polynomialBound_const (zero_le_one.trans hC)).mul (hp.pow q)
  refine ⟨d,A,hA,?_⟩
  intro F φ e hF hφ he hi hphase s B hs hs1 hB hFj hej heinv hedet hImm hgood hG hN
  have hB0 := zero_le_one.trans hB
  have hterms : 1 ≤ S B ∧ A₀*B^d₀ ≤ S B ∧ B^3 ≤ S B ∧ B^6 ≤ S B := by
    have h0 : 0 ≤ A₀*B^d₀ := mul_nonneg (zero_le_one.trans hA₀) (pow_nonneg hB0 _)
    have h3 : 0 ≤ B^3 := pow_nonneg hB0 _
    have h6 : 0 ≤ B^6 := pow_nonneg hB0 _
    dsimp [S]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have hj := (hjet F e hF he hi s B hs hs1 hB hFj hej heinv).mono_const hterms.2.1
  have hdomain := realModeDomain_smooth_phase_chart hF hφ e he hi hphase hImm hgood
  obtain ⟨hc,hf⟩ := hframe (hF.comp hi) hdomain hs hterms.1 hj
    (fun y hy => (inverse_gram_nonlinear_chart_bound hF e he hi hy hB0 hB0
      (hedet _ (e.map_target hy)) (hG _ (e.map_target hy))).trans (by linarith [hterms.2.2.1]))
    (fun y hy => (inverse_normal_nonlinear_chart_bound hF hφ e he hi hphase hy hB0
      (hedet _ (e.map_target hy)) (hImm _ (e.map_target hy))
      (hgood _ (e.map_target hy)) (hN _ (e.map_target hy))).trans (by linarith [hterms.2.2.2]))
  exact ⟨hc.mono_const (hpoly B hB).2,hf.mono_const (hpoly B hB).2⟩
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes
public noncomputable def unperturbedSolverOfBounds
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    (hdom : RealModeDomain ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) e.target)
    (τ : ℝ) (s : ℝ≥0) (C J : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (hJ : ∀ m, 1 ≤ J m)
    (hc : ∀ m, SmallModes.ReconstructionCoefficientBound
      (fun p => complexify (G (planeCoordinateIsometry.symm (e.symm p)))) e.target s (m+1) (C m))
    (hj : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ e.source,
      ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ J m) :
    PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s where
  U := univ
  O := univ
  openU := isOpen_univ
  openO := isOpen_univ
  smoothP := fun _ l => Fin.elim0 l
  mapsG := mapsTo_univ _ _
  supportU := subset_univ _
  smoothPhase := hφ
  e := e
  smoothForward := he.contDiffOn
  smoothInverse := hi.contDiffOn
  supportChart := hKe
  phase := hphase
  smoothMap := (hG.comp planeCoordinateIsometry.symm.contDiff).comp hi
  domain := hdom.complexDomain ((hG.comp planeCoordinateIsometry.symm.contDiff).comp hi)
  C := C
  D := fun _ => 0
  J := J
  nonnegC := hC
  nonnegD := fun _ => le_rfl
  oneLEJ := hJ
  coordinates := hj
  coefficients := hc
  polynomial := by
    intro m Z
    rw [phaseChartPolynomialOperator_zero]
    simp
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes PhaseGeometry
theorem polynomial_nonlinear_unperturbed_solver :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ), (∀ m, 1 ≤ A m) ∧
    ∀ {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
      {φ : Base → ℝ} (_hφ : ContDiff ℝ ∞ φ)
      (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
      (_he : ContDiff ℝ ∞ e) (_hi : ContDiff ℝ ∞ e.symm),
      (∀ x, (e x).1 = coordinatePhase φ x) →
      (modeSupport K : Set SmallModes.Base) ⊆ e.source →
      (∀ x ∈ e.source, Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ e.source, Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
        (phaseDerivative (coordinatePhase φ) x)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m,
        (∀ j ≤ m+3, WeightedBound e.source 1 j (B m/(s : ℝ)^(j-2))
          (G ∘ planeCoordinateIsometry.symm)) ∧
        (∀ j, 1 ≤ j → j ≤ m+3 → ∀ x ∈ e.source,
          ‖iteratedFDerivWithin ℝ j e e.source x‖ ≤ B m) ∧
        (∀ x ∈ e.source, ‖(coordDet (fderiv ℝ e x))⁻¹‖ ≤ B m) ∧
        (∀ x ∈ e.source, |coordDet (fderiv ℝ e x)| ≤ B m) ∧
        (∀ x ∈ e.source, ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ B m) ∧
        (∀ x ∈ e.source, ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-(phaseDerivative (coordinatePhase φ) x).2,
            (phaseDerivative (coordinatePhase φ) x).1)‖⁻¹ ≤ B m)) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = e ∧ (∀ m, c.C m = A m*(B m)^(p m)) ∧
        (∀ m, c.D m = 0) ∧ (∀ m, c.J m = B m) := by
  classical
  choose p A hA hframe using fun m => polynomial_nonlinear_phase_frame_bound (m+1)
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e he hi hphase hKe hImm hgood τ s hs hs1 B hB hb
  have hF : ContDiff ℝ ∞ (G ∘ planeCoordinateIsometry.symm) :=
    hG.comp planeCoordinateIsometry.symm.contDiff
  have hφ' : ContDiff ℝ ∞ (coordinatePhase φ) := hφ.comp planeCoordinateIsometry.symm.contDiff
  have hdom := realModeDomain_smooth_phase_chart hF hφ' e he hi hphase hImm hgood
  have hc (m : ℕ) : SmallModes.ReconstructionCoefficientBound
      (fun x => complexify (G (planeCoordinateIsometry.symm (e.symm x))))
      e.target s (m+1) (A m*(B m)^(p m)) := by
    obtain ⟨hFj,hej,hei,hed,hgram,hnormal⟩ := hb m
    have hh := (hframe m _ _ e hF hφ' he hi hphase s (B m) hs hs1 (hB m)
      (fun j hj => hFj j (by omega))
      (fun j hj hjm x hx => hej j hj (by omega) x hx)
      hei hed hImm hgood hgram hnormal).1
    exact hh
  have hC (m : ℕ) : 0 ≤ A m*(B m)^(p m) :=
    mul_nonneg (zero_le_one.trans (hA m)) (pow_nonneg (zero_le_one.trans (hB m)) _)
  let c := unperturbedSolverOfBounds hG K hφ e he hi hKe (fun x _ => hphase x)
    hdom τ s (fun m => A m*(B m)^(p m)) B hC hB hc
      (fun m j hj hjm x hx => (hb m).2.1 j hj (by omega) x hx)
  exact ⟨c,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes PhaseGeometry
public def fixedChartSolverBudget (J B : ℕ → ℝ) (D : ℝ) (m : ℕ) : ℝ :=
  1+B m+J (m+3)+2*(J 1)^2+2*D
lemma fixedChartSolverBudget_polynomial (J : ℕ → ℝ) (B : ℕ → ℝ → ℝ)
    {D : ℝ} (hJ : ∀ m, 0 ≤ J m) (hD : 0 ≤ D)
    (hB : ∀ m, HasPolynomialBound (B m)) (m : ℕ) :
    HasPolynomialBound (fun x => fixedChartSolverBudget J (fun j => B j x) D m) := by
  exact ((((polynomialBound_const zero_le_one).add (hB m)).add
    (polynomialBound_const (hJ (m+3)))).add
      (polynomialBound_const (mul_nonneg (by norm_num) (sq_nonneg (J 1))))).add
        (polynomialBound_const (mul_nonneg (by norm_num) hD))
theorem fixed_chart_nonlinear_solver :
    ∃ (p : ℕ → ℕ) (A : ℕ → ℝ), (∀ m, 1 ≤ A m) ∧
    ∀ {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
      {φ : Base → ℝ} (_hφ : ContDiff ℝ ∞ φ)
      (e : NoncriticalPhaseChart (coordinatePhase φ)),
      (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source →
      ∀ J : ℕ → ℝ, (∀ m, 1 ≤ J m) →
      (∀ m j, j ≤ m → ∀ x ∈ e.chart.source,
        ‖iteratedFDerivWithin ℝ j e.chart e.chart.source x‖ ≤ J m) →
      (∀ m j, j ≤ m → ∀ x ∈ e.chart.target,
        ‖iteratedFDerivWithin ℝ j e.chart.symm e.chart.target x‖ ≤ J m) →
      ∀ D : ℝ, 1 ≤ D →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        Good (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (phaseDerivative (coordinatePhase φ) x)) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ D) →
      (∀ x ∈ (modeSupport K : Set SmallModes.Base),
        ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-(phaseDerivative (coordinatePhase φ) x).2,
            (phaseDerivative (coordinatePhase φ) x).1)‖⁻¹ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m j, j ≤ m+3 → WeightedBound e.chart.source 1 j
        (B m/(s : ℝ)^(j-2)) (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        (∀ m, c.C m = A m*(fixedChartSolverBudget J B D m)^(p m)) ∧
        (∀ m, c.D m = 0) ∧ (∀ m, c.J m = fixedChartSolverBudget J B D m) ∧
        (∀ m j, j ≤ m → ∀ x ∈ c.e.target,
          ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ J m) := by
  obtain ⟨p,A,hA,hsolve⟩ := polynomial_nonlinear_unperturbed_solver
  refine ⟨p,A,hA,?_⟩
  intro G hG K φ hφ e hKe J hJ hf hi D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  have hF := hG.comp planeCoordinateIsometry.symm.contDiff
  have hφ' := hφ.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨U,hU,hKU,hgeom⟩ := phase_denominator_neighborhood hF hφ' (modeSupport K)
    (zero_lt_one.trans_le hD) hImm hgood hgram hnormal
  let d := e.chart.restrOpen U hU
  have hd : ContDiff ℝ ∞ d := e.smooth
  have hdi : ContDiff ℝ ∞ d.symm := e.smoothInverse
  have hf' := restrict_chart_forward_jets e.chart U hU J hf
  have hi' := restrict_chart_inverse_jets e.chart U hU J hi
  have hdf (x : SmallModes.Base) (hx : x ∈ e.chart.source) :
      ‖fderiv ℝ e.chart x‖ ≤ J 1 := by
    have hh := hf 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_source hx,norm_iteratedFDeriv_one] at hh
  have hdb (x : SmallModes.Base) (hx : x ∈ e.chart.target) :
      ‖fderiv ℝ e.chart.symm x‖ ≤ J 1 := by
    have hh := hi 1 1 le_rfl x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 e.chart.open_target hx,norm_iteratedFDeriv_one] at hh
  have hjac := chart_jacobian_bounds e.chart e.smooth e.smoothInverse
    (zero_le_one.trans (hJ 1)) hdf hdb
  let E := fixedChartSolverBudget J B D
  have heach (m : ℕ) : 1 ≤ E m ∧ B m ≤ E m ∧ J (m+3) ≤ E m ∧
      2*(J 1)^2 ≤ E m ∧ 2*D ≤ E m := by
    have hb0 := zero_le_one.trans (hB m)
    have hj0 := zero_le_one.trans (hJ (m+3))
    have hd0 := zero_le_one.trans hD
    have hs0 := sq_nonneg (J 1)
    dsimp [E,fixedChartSolverBudget]
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨c,he,hC,hzero,hcj⟩ := hsolve hG K hφ d hd hdi e.phase
    (fun x hx => ⟨hKe hx,hKU hx⟩)
    (fun x hx => (hgeom x hx.2).1) (fun x hx => (hgeom x hx.2).2.1)
    τ s hs hs1 E (fun m => (heach m).1) (by
      intro m
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro j hj
        have hh : WeightedBound d.source 1 j (B m/(s : ℝ)^(j-2))
            (G ∘ planeCoordinateIsometry.symm) := by
          intro k hk x hx
          rw [iteratedFDerivWithin_of_isOpen k d.open_source hx]
          have hv := hFj m j hj k hk x hx.1
          rwa [iteratedFDerivWithin_of_isOpen k e.chart.open_source hx.1] at hv
        exact hh.mono_const (div_le_div_of_nonneg_right (heach m).2.1 (pow_nonneg hs.le _))
      · intro j _ hj x hx
        exact (hf' (m+3) j hj x hx).trans (heach m).2.2.1
      · intro x hx
        exact (hjac x hx.1).2.trans (heach m).2.2.2.1
      · intro x hx
        exact (hjac x hx.1).1.trans (heach m).2.2.2.1
      · intro x hx
        exact (hgeom x hx.2).2.2.1.trans (heach m).2.2.2.2
      · intro x hx
        exact (hgeom x hx.2).2.2.2.trans (heach m).2.2.2.2)
  refine ⟨c,hC,hzero,hcj,?_⟩
  intro m j hj x hx
  rw [he] at hx ⊢
  exact hi' m j hj x hx
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes WeightedEstimates
theorem noncritical_phase_cover_budgets {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) (hφK : ∀ x ∈ (K : Set Base), phaseDerivative φ x ≠ 0) :
    ∃ (t : Finset K) (c : t → NoncriticalPhaseChart φ) (J : ℕ → ℝ),
      (K : Set Base) ⊆ ⋃ i : t, (c i).chart.source ∧ (∀ m, 1 ≤ J m) ∧
      (∀ i m j, j ≤ m → ∀ x ∈ (c i).chart.source,
        ‖iteratedFDerivWithin ℝ j (c i).chart (c i).chart.source x‖ ≤ J m) ∧
      (∀ i m j, j ≤ m → ∀ x ∈ (c i).chart.target,
        ‖iteratedFDerivWithin ℝ j (c i).chart.symm (c i).chart.target x‖ ≤ J m) := by
  classical
  obtain ⟨t,c,hcover⟩ := finite_noncritical_phase_cover hφ K hφK
  choose D hD hd using fun (i : t) m => compact_local_weighted_bound
    (c i).chart.open_source isOpen_univ (c i).sourceCompact.isCompact (c i).sourceBound
    (subset_univ _) (c i).smooth.contDiffOn m
  choose E hE he using fun (i : t) m => compact_local_weighted_bound
    (c i).chart.open_target isOpen_univ (c i).targetCompact.isCompact (c i).targetBound
    (subset_univ _) (c i).smoothInverse.contDiffOn m
  let J := fun m => 1+∑ i : t, (D i m+E i m)
  have hJ (m) : 1 ≤ J m := by
    have hh : 0 ≤ ∑ i : t, (D i m+E i m) :=
      Finset.sum_nonneg (fun i _ => add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m)))
    exact le_add_of_nonneg_right hh
  have hDE (i : t) (m) : D i m ≤ J m ∧ E i m ≤ J m := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun i : t => D i m+E i m)
      (fun i _ => add_nonneg (zero_le_one.trans (hD i m)) (zero_le_one.trans (hE i m))) (Finset.mem_univ i)
    have hs : D i m+E i m ≤ J m := hh.trans (le_add_of_nonneg_left zero_le_one)
    exact ⟨(le_add_of_nonneg_right (zero_le_one.trans (hE i m))).trans hs,
      (le_add_of_nonneg_left (zero_le_one.trans (hD i m))).trans hs⟩
  refine ⟨t,c,J,hcover,hJ,?_,?_⟩
  · intro i m j hj x hx
    have hh := hd i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).1
  · intro i m j hj x hx
    have hh := he i m 1 zero_le_one le_rfl j hj x hx
    simpa only [one_pow,one_mul] using hh.trans (hDE i m).2
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.PhasePartitions.CompactPhasePartition
open SmallModes
variable {ι : Type*} [Fintype ι] {K : Compacts Base} {U : ι → Set Base}
public def restrictTarget (P : CompactPhasePartition ι (K : Set Base) U)
    (L : Compacts Base) (hL : (L : Set Base) ⊆ K) :
    CompactPhasePartition ι (L : Set Base) U where
  weight := P.weight
  smooth := P.smooth
  nonneg := P.nonneg
  le_one := P.le_one
  compact_support := P.compact_support
  subordinate := P.subordinate
  sum_eq_one := fun x hx => P.sum_eq_one x (hL hx)
lemma restrictTarget_splitConstant (P : CompactPhasePartition ι (K : Set Base) U)
    (L : Compacts Base) (hL : (L : Set Base) ⊆ K) (m : ℕ) :
    (P.restrictTarget L hL).splitConstant m = P.splitConstant m := rfl
end ClosedSurfaceR4.PhasePartitions.CompactPhasePartition
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Topology
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes
public def phaseMarginCompact {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) (ε : ℝ) : Compacts Base :=
  ⟨(K : Set Base) ∩ {x | ε ≤ 4*‖phaseDerivative φ x‖^2},
    K.isCompact.inter_right (isClosed_le continuous_const
      (continuous_const.mul ((continuous_phaseDerivative hφ).norm.pow 2)))⟩
lemma phaseMarginCompact_noncritical {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) {ε : ℝ} (hε : 0 < ε) {x : Base}
    (hx : x ∈ (phaseMarginCompact hφ K ε : Set Base)) : phaseDerivative φ x ≠ 0 := by
  intro hz
  have hh : ε ≤ 4*‖phaseDerivative φ x‖^2 := hx.2
  rw [hz,norm_zero] at hh
  norm_num at hh
  exact (not_le_of_gt hε) hh
lemma mem_phaseMarginCompact_of_relative_margin {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) {ε : ℝ} {x : Base} (hx : x ∈ (K : Set Base))
    (B : Fin 3 → RVec 4) (hB : B ≠ 0)
    (hm : ε*‖B‖ ≤ ‖secondQuadratic B (-(phaseDerivative φ x).2,(phaseDerivative φ x).1)‖) :
    x ∈ (phaseMarginCompact hφ K ε : Set Base) :=
  ⟨hx,relative_margin_covector_sq B (phaseDerivative φ x) hB hm⟩
theorem fixed_margin_phase_partition {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K : Compacts Base) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset (phaseMarginCompact hφ K ε)) (c : t → NoncriticalPhaseChart φ)
      (J : ℕ → ℝ),
      (∀ m, 1 ≤ J m) ∧
      (∀ i m j, j ≤ m → ∀ x ∈ (c i).chart.source,
        ‖iteratedFDerivWithin ℝ j (c i).chart (c i).chart.source x‖ ≤ J m) ∧
      (∀ i m j, j ≤ m → ∀ x ∈ (c i).chart.target,
        ‖iteratedFDerivWithin ℝ j (c i).chart.symm (c i).chart.target x‖ ≤ J m) ∧
      Nonempty (PhasePartitions.CompactPhasePartition t
        (phaseMarginCompact hφ K ε : Set Base) (fun i => (c i).chart.source)) := by
  obtain ⟨t,c,J,hcover,hJ,hf,hi⟩ := noncritical_phase_cover_budgets hφ
    (phaseMarginCompact hφ K ε) (fun _ hx => phaseMarginCompact_noncritical hφ K hε hx)
  exact ⟨t,c,J,hJ,hf,hi,PhasePartitions.exists_compact_phase_partition
    (phaseMarginCompact hφ K ε).isCompact _ (fun i => (c i).chart.open_source) hcover⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem fixed_compact_polynomial_solver_family
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K₀ : Compacts SmallModes.Base)
    (hnoncritical : ∀ x ∈ (K₀ : Set SmallModes.Base),
      phaseDerivative (coordinatePhase φ) x ≠ 0) :
    ∃ (t : Finset K₀) (J S : ℕ → ℝ) (p : ℕ → ℕ) (A : ℕ → ℝ),
      (∀ m, 1 ≤ J m) ∧ (∀ m, 1 ≤ S m) ∧ (∀ m, 1 ≤ A m) ∧
      ∀ {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
        (K : Compacts SmallModes.Base), (K : Set SmallModes.Base) ⊆ K₀ →
      ∀ D : ℝ, 1 ≤ D →
      (∀ x ∈ (K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ (K : Set SmallModes.Base),
        Good (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (phaseDerivative (coordinatePhase φ) x)) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ D) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ‖secondQuadratic (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-(phaseDerivative (coordinatePhase φ) x).2,
            (phaseDerivative (coordinatePhase φ) x).1)‖⁻¹ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m j, j ≤ m+3 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j
        (B m/(s : ℝ)^(j-2)) (G ∘ planeCoordinateIsometry.symm)) →
      ∃ (L : t → Compacts JetPolynomial.Base)
        (T : (i : t) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
          SupportedField (F := ComplexTensor) (modeSupport (L i)))
        (c : (i : t) → PolynomialSolveData emptyMetricPolynomial 0 G hG φ (L i) τ s),
        (∀ i, (modeSupport (L i) : Set SmallModes.Base) ⊆ K) ∧
        (∀ i m, (c i).C m = A m*(fixedChartSolverBudget J B D m)^(p m)) ∧
        (∀ i m, (c i).D m = 0) ∧
        (∀ i m, (c i).J m = fixedChartSolverBudget J B D m) ∧
        (∀ i m j, j ≤ m → ∀ x ∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ J m) ∧
        (∀ m i f, supportedWeightedSeminorm (modeSupport (L i)) s m (T i f) ≤
          S m * supportedWeightedSeminorm K s m f) ∧
        (∀ f x, ∑ i, T i f x = f x) := by
  classical
  have hφ' := hφ.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨t,e,J,hcover,hJ,hf,hi⟩ := noncritical_phase_cover_budgets hφ' K₀ hnoncritical
  obtain ⟨P⟩ := PhasePartitions.exists_compact_phase_partition K₀.isCompact
    (fun i : t => (e i).chart.source) (fun i => (e i).chart.open_source) hcover
  obtain ⟨p,A,hA,hsolver⟩ := fixed_chart_nonlinear_solver
  refine ⟨t,J,P.splitConstant,p,A,hJ,P.one_le_splitConstant,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  let Q : PhasePartitions.CompactPhasePartition t (K : Set SmallModes.Base)
      (fun i => (e i).chart.source) := P.restrictTarget K hK
  let L : t → Compacts JetPolynomial.Base := fun i => jetSupport (Q.pieceSupport i)
  let T : (i : t) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (modeSupport (L i)) :=
    fun i => (onModeSupportLM (Q.pieceSupport i)).comp (Q.splitSupportedLM i)
  have hLK (i : t) : (modeSupport (L i) : Set SmallModes.Base) ⊆ K := by
    simpa only [L,modeSupport_jetSupport] using Q.pieceSupport_subset_original i
  have hLe (i : t) : (modeSupport (L i) : Set SmallModes.Base) ⊆ (e i).chart.source := by
    simpa only [L,modeSupport_jetSupport] using Q.pieceSupport_subset_domain i
  have hc (i : t) := hsolver hG (L i) hφ (e i) (hLe i) J hJ (hf i) (hi i) D hD
    (fun x hx => hImm x (hLK i hx)) (fun x hx => hgood x (hLK i hx))
    (fun x hx => hgram x (hLK i hx)) (fun x hx => hnormal x (hLK i hx))
    τ s hs hs1 B hB (fun m j hj => (hFj m j hj).restrict_open_domain
      isOpen_univ (e i).chart.open_source (subset_univ _))
  choose c hC hzero hCJ hInv using hc
  refine ⟨L,T,c,hLK,hC,hzero,hCJ,hInv,?_,?_⟩
  · intro m i f
    change supportedWeightedSeminorm (modeSupport (jetSupport (Q.pieceSupport i))) s m
      (onModeSupport (Q.pieceSupport i) (Q.splitSupported f i)) ≤ _
    rw [onModeSupport_seminorm _ s hs]
    exact Q.splitSupported_uniform_bound m i s hs hs1 f
  · intro f x
    exact Q.sum_splitSupported_apply f x
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem fixed_compact_polynomial_cancellation
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K₀ : Compacts SmallModes.Base)
    (hnoncritical : ∀ x ∈ (K₀ : Set SmallModes.Base),
      phaseDerivative (coordinatePhase φ) x ≠ 0) :
    ∃ (N : ℕ) (J S : ℕ → ℝ) (p : ℕ → ℕ) (A : ℕ → ℝ),
      (∀ m, 1 ≤ J m) ∧ (∀ m, 1 ≤ S m) ∧ (∀ m, 1 ≤ A m) ∧
      ∀ {G : JetPolynomial.Base → JetPolynomial.Space} (_hG : ContDiff ℝ ∞ G)
        (K : Compacts SmallModes.Base), (K : Set SmallModes.Base) ⊆ K₀ →
      ∀ D : ℝ, 1 ≤ D →
      (∀ x ∈ (K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ (K : Set SmallModes.Base),
        Good (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (phaseDerivative (coordinatePhase φ) x)) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ D) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ‖secondQuadratic (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
          (-(phaseDerivative (coordinatePhase φ) x).2,
            (phaseDerivative (coordinatePhase φ) x).1)‖⁻¹ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m j, j ≤ m+3 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j
        (B m/(s : ℝ)^(j-2)) (G ∘ planeCoordinateIsometry.symm)) →
      ∀ q : ℕ, ∀ f : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((N : ℝ)*splitSizeBudget q m
            (fun r => A r*(fixedChartSolverBudget J B D r)^(p r))
            (fixedChartSolverBudget J B D) J S * supportedWeightedSeminorm K s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ/s)^(q+1)*(N : ℝ)*splitResidualBudget q m
            (fun r => A r*(fixedChartSolverBudget J B D r)^(p r))
            (fixedChartSolverBudget J B D) J S * supportedWeightedSeminorm K s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) f)) := by
  obtain ⟨t,J,S,p,A,hJ,hS,hA,hfamily⟩ :=
    fixed_compact_polynomial_solver_family hφ K₀ hnoncritical
  refine ⟨Fintype.card t,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hB hFj q f
  obtain ⟨L,T,c,hLK,hC,hzero,hCJ,hi,hT,hsum⟩ :=
    hfamily hG K hK D hD hImm hgood hgram hnormal τ s hs hs1 B hB hFj
  exact explicit_finite_split_cancellation hG φ K L T c hτ hs hτs hs1 hLK
    (fun r => A r*(fixedChartSolverBudget J B D r)^(p r))
    (fixedChartSolverBudget J B D) J S hJ hS
    (fun i => ⟨funext (hC i),funext (hzero i),funext (hCJ i)⟩)
    (fun i m j _ hj => hi i m j hj) hT hsum q f
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem relative_phase_polynomial_cancellation
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (K₀ : Compacts SmallModes.Base)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ (N : ℕ) (J S : ℕ → ℝ) (p : ℕ → ℕ) (A : ℕ → ℝ),
      (∀ m, 1 ≤ J m) ∧ (∀ m, 1 ≤ S m) ∧ (∀ m, 1 ≤ A m) ∧
      ∀ {G : JetPolynomial.Base → JetPolynomial.Space} (_hG : ContDiff ℝ ∞ G)
        (K : Compacts SmallModes.Base), (K : Set SmallModes.Base) ⊆ K₀ →
      ∀ D : ℝ, 1 ≤ D → (ε*b)⁻¹ ≤ D →
      (∀ x ∈ (K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) x)) →
      (∀ x ∈ (K : Set SmallModes.Base),
        b ≤ ‖RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x‖) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ε*‖RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x‖ ≤
          ‖secondQuadratic (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
            (-(phaseDerivative (coordinatePhase φ) x).2,
              (phaseDerivative (coordinatePhase φ) x).1)‖) →
      (∀ x ∈ (K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) x)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) x))⁻¹‖ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℕ → ℝ, (∀ m, 1 ≤ B m) →
      (∀ m j, j ≤ m+3 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j
        (B m/(s : ℝ)^(j-2)) (G ∘ planeCoordinateIsometry.symm)) →
      ∀ q : ℕ, ∀ f : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((N : ℝ)*splitSizeBudget q m
            (fun r => A r*(fixedChartSolverBudget J B D r)^(p r))
            (fixedChartSolverBudget J B D) J S * supportedWeightedSeminorm K s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ/s)^(q+1)*(N : ℝ)*splitResidualBudget q m
            (fun r => A r*(fixedChartSolverBudget J B D r)^(p r))
            (fixedChartSolverBudget J B D) J S * supportedWeightedSeminorm K s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) f)) := by
  have hφ' := hφ.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨N,J,S,p,A,hJ,hS,hA,hcancel⟩ := fixed_compact_polynomial_cancellation hφ
    (phaseMarginCompact hφ' K₀ ε)
    (fun x hx => phaseMarginCompact_noncritical hφ' K₀ hε hx)
  refine ⟨N,J,S,p,A,hJ,hS,hA,?_⟩
  intro G hG K hK D hD hDB hImm hB hrel hgram τ s hτ hs hτs hs1 B hBP hFj q f
  have hn (x : SmallModes.Base) (hx : x ∈ (K : Set SmallModes.Base)) :
      RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x ≠ 0 :=
    norm_pos_iff.mp (hb.trans_le (hB x hx))
  have hKK : (K : Set SmallModes.Base) ⊆ phaseMarginCompact hφ' K₀ ε := by
    intro x hx
    exact mem_phaseMarginCompact_of_relative_margin hφ' K₀ (hK hx) _ (hn x hx) (hrel x hx)
  have hgood (x : SmallModes.Base) (hx : x ∈ (K : Set SmallModes.Base)) :
      Good (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
        (phaseDerivative (coordinatePhase φ) x) :=
    good_of_direction_length_pos _ _ ((mul_pos hε (hb.trans_le (hB x hx))).trans_le (hrel x hx))
  have hnormal (x : SmallModes.Base) (hx : x ∈ (K : Set SmallModes.Base)) :
      ‖secondQuadratic (RealModes.realSecondTensor (G ∘ planeCoordinateIsometry.symm) x)
        (-(phaseDerivative (coordinatePhase φ) x).2,
          (phaseDerivative (coordinatePhase φ) x).1)‖⁻¹ ≤ D :=
    (reciprocal_second_length_bound _ _ hε hb (hB x hx) (hrel x hx)).trans hDB
  exact hcancel hG K hKK D hD hImm hgood hgram hnormal τ s hτ hs hτs hs1 B hBP hFj q f
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PhaseGeometry
open RealModes JetPolynomial JetPolynomial.Perturbation
lemma fixed_cancellation_budgets_polynomial (N q m : ℕ)
    (J S A : ℕ → ℝ) (p : ℕ → ℕ) (B : ℕ → ℝ → ℝ) {D : ℝ}
    (hJ : ∀ r, 1 ≤ J r) (hS : ∀ r, 1 ≤ S r) (hA : ∀ r, 1 ≤ A r) (hD : 1 ≤ D)
    (hB : ∀ r, HasPolynomialBound (B r)) (hB1 : ∀ r x, 1 ≤ x → 1 ≤ B r x) :
    HasPolynomialBound (fun x => (N : ℝ)*splitSizeBudget q m
      (fun r => A r*(fixedChartSolverBudget J (fun j => B j x) D r)^(p r))
      (fixedChartSolverBudget J (fun j => B j x) D) J S) ∧
    HasPolynomialBound (fun x => (N : ℝ)*splitResidualBudget q m
      (fun r => A r*(fixedChartSolverBudget J (fun j => B j x) D r)^(p r))
      (fixedChartSolverBudget J (fun j => B j x) D) J S) := by
  let E : ℕ → ℝ → ℝ := fun r x => fixedChartSolverBudget J (fun j => B j x) D r
  have hE (r : ℕ) : HasPolynomialBound (E r) :=
    fixedChartSolverBudget_polynomial J B (fun r => zero_le_one.trans (hJ r))
      (zero_le_one.trans hD) hB r
  have hE1 (r : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ E r x := by
    have hb0 := zero_le_one.trans (hB1 r x hx)
    have hj0 := zero_le_one.trans (hJ (r+3))
    have hd0 := zero_le_one.trans hD
    have hs0 := sq_nonneg (J 1)
    dsimp [E,fixedChartSolverBudget]
    linarith
  have hC (r : ℕ) : HasPolynomialBound (fun x => A r*(E r x)^(p r)) :=
    (polynomialBound_const (zero_le_one.trans (hA r))).mul ((hE r).pow (p r))
  have hC1 (r : ℕ) (x : ℝ) (hx : 1 ≤ x) : 1 ≤ A r*(E r x)^(p r) :=
    one_le_mul_of_one_le_of_one_le (hA r) (one_le_pow₀ (hE1 r x hx))
  have hJp (r : ℕ) : HasPolynomialBound (fun _ : ℝ => J r) :=
    polynomialBound_const (zero_le_one.trans (hJ r))
  have hSp (r : ℕ) : HasPolynomialBound (fun _ : ℝ => S r) :=
    polynomialBound_const (zero_le_one.trans (hS r))
  exact ⟨(polynomialBound_const (Nat.cast_nonneg N)).mul
    (splitSizeBudget_polynomial q m (fun r x => A r*(E r x)^(p r)) E
      (fun r _ => J r) (fun r _ => S r) hC hE hJp hSp hC1),
    (polynomialBound_const (Nat.cast_nonneg N)).mul
    (splitResidualBudget_polynomial q m (fun r x => A r*(E r x)^(p r)) E
      (fun r _ => J r) (fun r _ => S r) hC hE hJp hSp hC1)⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates RealModes
lemma coordinatePhase_lift (φ : SmallModes.Base → ℝ) :
    coordinatePhase (φ ∘ planeCoordinateIsometry) = φ := by
  funext x
  simp only [coordinatePhase,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
theorem finite_catalog_polynomial_cancellation
    (Γ : Finset (SmallModes.Base → ℝ)) (hΓ : ∀ φ ∈ Γ, ContDiff ℝ ∞ φ)
    (K₀ : Compacts SmallModes.Base) {ε b D : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hD : 1 ≤ D) (hDB : (ε*b)⁻¹ ≤ D)
    (B : ℕ → ℝ → ℝ) (hB : ∀ m, HasPolynomialBound (B m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q : ℕ) :
    ∃ (d : ℕ → ℕ) (E : ℕ → ℝ), (∀ m, 1 ≤ E m) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ φ ∈ Γ,
      ∀ {G : JetPolynomial.Base → JetPolynomial.Space} (_hG : ContDiff ℝ ∞ G)
        (K : Compacts SmallModes.Base), (K : Set SmallModes.Base) ⊆ K₀ →
      (∀ y ∈ (K : Set SmallModes.Base),
        Function.Injective (fderiv ℝ (G ∘ planeCoordinateIsometry.symm) y)) →
      (∀ y ∈ (K : Set SmallModes.Base), b ≤ ‖realSecondTensor (G ∘ planeCoordinateIsometry.symm) y‖) →
      (∀ y ∈ (K : Set SmallModes.Base),
        ε*‖realSecondTensor (G ∘ planeCoordinateIsometry.symm) y‖ ≤
          ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) y)
            (-(phaseDerivative φ y).2,(phaseDerivative φ y).1)‖) →
      (∀ y ∈ (K : Set SmallModes.Base),
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (G ∘ planeCoordinateIsometry.symm) y)
          (SmallModes.coordDeriv SmallModes.dy (G ∘ planeCoordinateIsometry.symm) y))⁻¹‖ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m j, j ≤ m+3 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j
        (B m x/(s : ℝ)^(j-2)) (G ∘ planeCoordinateIsometry.symm)) →
      ∀ f : SupportedField (F := ComplexTensor) K,
      ∃ X : RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (E m*x^(d m)*supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f)
          (realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ φ f)) := by
  classical
  have hsmooth (φ : Γ) : ContDiff ℝ ∞ (φ.val ∘ planeCoordinateIsometry) :=
    (hΓ φ.val φ.property).comp planeCoordinateIsometry.contDiff
  choose N J S p A hJ hS hA hc using fun φ : Γ =>
    relative_phase_polynomial_cancellation (hsmooth φ) K₀ hε hb
  let C := fun (φ : Γ) m x => (N φ : ℝ)*splitSizeBudget q m
    (fun r => A φ r*(fixedChartSolverBudget (J φ) (fun j => B j x) D r)^(p φ r))
    (fixedChartSolverBudget (J φ) (fun j => B j x) D) (J φ) (S φ)
  let R := fun (φ : Γ) m x => (N φ : ℝ)*splitResidualBudget q m
    (fun r => A φ r*(fixedChartSolverBudget (J φ) (fun j => B j x) D r)^(p φ r))
    (fixedChartSolverBudget (J φ) (fun j => B j x) D) (J φ) (S φ)
  have hpoly (φ : Γ) (m : ℕ) : HasPolynomialBound (C φ m) ∧ HasPolynomialBound (R φ m) :=
    fixed_cancellation_budgets_polynomial (N φ) q m (J φ) (S φ) (A φ) (p φ) B
      (hJ φ) (hS φ) (hA φ) hD hB hB1
  let H := fun m x => ∑ φ : Γ, (C φ m x+R φ m x)
  have hH (m : ℕ) : HasPolynomialBound (H m) :=
    HasPolynomialBound.sum Finset.univ (fun φ : Γ => fun x => C φ m x+R φ m x)
      (fun φ _ => (hpoly φ m).1.add (hpoly φ m).2)
  choose d E hE hbound using hH
  have hnonneg (φ : Γ) (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ C φ m x ∧ 0 ≤ R φ m x := by
    obtain ⟨_,_,_,h⟩ := (hpoly φ m).1
    obtain ⟨_,_,_,h'⟩ := (hpoly φ m).2
    exact ⟨(h x hx).1,(h' x hx).1⟩
  have hmajor (φ : Γ) (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
      C φ m x ≤ E m*x^(d m) ∧ R φ m x ≤ E m*x^(d m) := by
    have hh : C φ m x+R φ m x ≤ H m x :=
      Finset.single_le_sum (fun ψ _ => add_nonneg (hnonneg ψ m x hx).1 (hnonneg ψ m x hx).2)
        (Finset.mem_univ φ)
    exact ⟨((le_add_of_nonneg_right (hnonneg φ m x hx).2).trans hh).trans (hbound m x hx).2,
      ((le_add_of_nonneg_left (hnonneg φ m x hx).1).trans hh).trans (hbound m x hx).2⟩
  refine ⟨d,E,hE,?_⟩
  intro x hx φ hφ G hG K hK hImm hBnorm hrel hgram τ s hτ hs hτs hs1 hFj f
  let γ : Γ := ⟨φ,hφ⟩
  have hrel' : ∀ y ∈ (K : Set SmallModes.Base),
      ε*‖realSecondTensor (G ∘ planeCoordinateIsometry.symm) y‖ ≤
        ‖secondQuadratic (realSecondTensor (G ∘ planeCoordinateIsometry.symm) y)
          (-(phaseDerivative (coordinatePhase (γ.val ∘ planeCoordinateIsometry)) y).2,
            (phaseDerivative (coordinatePhase (γ.val ∘ planeCoordinateIsometry)) y).1)‖ := by
    simpa only [coordinatePhase_lift] using hrel
  obtain ⟨X,hX,hsp,hv,hr⟩ := hc γ hG K hK D hD hDB hImm hBnorm hrel' hgram
    τ s hτ hs hτs hs1 (fun j => B j x) (fun j => hB1 j x hx) hFj q f
  refine ⟨X,hX,hsp,?_,?_⟩
  · intro m
    exact (hv m).mono_const (mul_le_mul_of_nonneg_right (hmajor γ m x hx).1 (apply_nonneg _ _))
  · intro m
    have hh := hr m
    simp only [coordinatePhase_lift] at hh
    apply hh.mono_const
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmajor γ m x hx).2
        (pow_nonneg (div_nonneg hτ.le hs.le) (q+1)))
      (show 0 ≤ supportedWeightedSeminorm K s
        (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) f from apply_nonneg _ _)
    simpa only [R,mul_assoc] using hm
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance catalogAtlasCancellationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance catalogAtlasCancellationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance catalogAtlasCancellationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance catalogAtlasCancellationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance catalogAtlasCancellationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance catalogAtlasCancellationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem finite_catalog_atlas_cancellation
    (Γ : A.centers → Finset (SmallModes.Base → ℝ))
    (hΓ : ∀ i φ, φ ∈ Γ i → ContDiff ℝ ∞ φ)
    {ε b D : ℝ} (hε : 0 < ε) (hb : 0 < b) (hD : 1 ≤ D) (hDB : (ε*b)⁻¹ ≤ D)
    (B : ℕ → ℝ → ℝ) (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q : ℕ) :
    ∃ (d : ℕ → ℕ) (E : ℕ → ℝ), (∀ m, 1 ≤ E m) ∧
      ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)],
      ∀ x : ℝ, 1 ≤ x →
      ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : (i : A.centers) → ι i → SmallModes.Base → ℝ),
      (∀ i j, φ i j ∈ Γ i) →
      ∀ K : (i : A.centers) → ι i → TopologicalSpace.Compacts SmallModes.Base,
      (∀ i j, (K i j : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      (∀ i j y, y ∈ (K i j : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead i F) y)) →
      (∀ i j y, y ∈ (K i j : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y‖) →
      (∀ i j y, y ∈ (K i j : Set SmallModes.Base) →
        ε*‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y‖ ≤
          ‖PhaseGeometry.secondQuadratic
            (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) y)
            (-(phaseDerivative (φ i j) y).2,(phaseDerivative (φ i j) y).1)‖) →
      (∀ i j y, y ∈ (K i j : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead i F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead i F) y))⁻¹‖ ≤ D) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (B m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead i F)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (K i j),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (E m*x^(d m)*(∑ i : A.centers, ∑ j, supportedWeightedSeminorm (K i j) s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1)*(E m*x^(d m))*(∑ i : A.centers, ∑ j,
            supportedWeightedSeminorm (K i j) s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)))
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i y => ∑ j,
              QuadraticMean.displacement τ (φ i j) (target i j) y))) := by
  classical
  choose e C hC solve using fun i : A.centers =>
    PhaseGeometry.finite_catalog_polynomial_cancellation (Γ i) (hΓ i)
      (modeSupport (A.chartWeightCompact i)) hε hb hD hDB B hB hB1 q
  obtain ⟨Dv,Dt,hDv,hDt,assemble⟩ := A.uniform_local_correction_assembly
  let S := fun m x => ∑ i : A.centers, C i m*x^(e i m)
  have hS (m : ℕ) : RealModes.HasPolynomialBound (S m) :=
    RealModes.HasPolynomialBound.sum Finset.univ
      (fun i : A.centers => fun x => C i m*x^(e i m)) (fun i _ =>
        (RealModes.polynomialBound_const (zero_le_one.trans (hC i m))).mul
          (RealModes.polynomialBound_id.pow (e i m)))
  let H := fun m x => (Dv m+Dt m+1)*S m x
  have hH (m : ℕ) : RealModes.HasPolynomialBound (H m) :=
    (RealModes.polynomialBound_const (by linarith [hDv m,hDt m])).mul (hS m)
  choose d E hE hpoly using hH
  have hSn (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : 0 ≤ S m x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (zero_le_one.trans (hC i m))
      (pow_nonneg (zero_le_one.trans hx) _))
  have hlocal (i : A.centers) (m : ℕ) (x : ℝ) (hx : 1 ≤ x) : C i m*x^(e i m) ≤ S m x :=
    Finset.single_le_sum (fun j _ => mul_nonneg (zero_le_one.trans (hC j m))
      (pow_nonneg (zero_le_one.trans hx) (e j m))) (Finset.mem_univ i)
  have hrestore (m : ℕ) (x : ℝ) (hx : 1 ≤ x) :
      Dv m*S m x ≤ E m*x^(d m) ∧ Dt m*S m x ≤ E m*x^(d m) := by
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDt m] : Dv m ≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
    · exact (mul_le_mul_of_nonneg_right (by linarith [hDv m] : Dt m ≤ Dv m+Dt m+1)
        (hSn m x hx)).trans (hpoly m x hx).2
  refine ⟨d,E,hE,?_⟩
  intro ι inst x hx F hF φ hφ K hK hImm hnormal hrel hgram τ s hτ hs hτs hs1 hFj target
  have hsolve (i : A.centers) (j : ι i) := solve i x hx (φ i j) (hφ i j)
    (A.jetChartMap_smooth i hF) (K i j) (hK i j)
    (by simpa only [A.jetChartMap_plane] using hImm i j)
    (by simpa only [A.jetChartMap_plane] using hnormal i j)
    (by simpa only [A.jetChartMap_plane] using hrel i j)
    (by simpa only [A.jetChartMap_plane] using hgram i j)
    τ s hτ hs hτs hs1 (by simpa only [A.jetChartMap_plane] using hFj i) (target i j)
  choose X hX hsp hv hr using hsolve
  let N := fun i (j : ι i) m => supportedWeightedSeminorm (K i j) s
    (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)
  let Cv := fun i (j : ι i) m => S m x*N i j m
  let Ct := fun i (j : ι i) m => (τ/s)^(q+1)*S m x*N i j m
  have hη : 0 ≤ (τ/(s : ℝ))^(q+1) := pow_nonneg (div_nonneg hτ.le hs.le) _
  have hnv (i : A.centers) (j : ι i) (m : ℕ) : 0 ≤ Cv i j m :=
    mul_nonneg (hSn m x hx) (apply_nonneg _ _)
  have hnt (i : A.centers) (j : ι i) (m : ℕ) : 0 ≤ Ct i j m :=
    mul_nonneg (mul_nonneg hη (hSn m x hx)) (apply_nonneg _ _)
  obtain ⟨W,hW,hvW,hrW⟩ := assemble F hF φ (fun i j => hΓ i _ (hφ i j)) K hK
    τ hτ (hτs.trans hs1) X hX hsp target Cv Ct hnv hnt
    (fun i j m => (hv i j m).mono_const
      (mul_le_mul_of_nonneg_right (hlocal i m x hx) (apply_nonneg _ _)))
    (fun i j m => (by
      have hh := hr i j m
      simp only [A.jetChartMap_plane] at hh
      exact hh.mono_const (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlocal i m x hx) hη) (apply_nonneg _ _))))
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    apply (hvW m k).mono_const
    have he : (∑ i : A.centers, ∑ j, Cv i j m) = S m x*(∑ i : A.centers, ∑ j, N i j m) := by
      simp only [Cv,Finset.mul_sum]
    rw [he,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrestore m x hx).1
      (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => apply_nonneg _ _)))
  · intro m k
    apply (hrW m k).mono_const
    have he : (∑ i : A.centers, ∑ j, Ct i j m) =
        ((τ/s)^(q+1)*S m x)*(∑ i : A.centers, ∑ j, N i j m) := by
      simp only [Ct,Finset.mul_sum]
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (hrestore m x hx).2 hη
    have hnorm : 0 ≤ ∑ i : A.centers, ∑ j : ι i, N i j m :=
      Finset.sum_nonneg (fun (i : A.centers) _ =>
        Finset.sum_nonneg (fun (j : ι i) _ => (show 0 ≤ N i j m from apply_nonneg _ _)))
    linarith [mul_le_mul_of_nonneg_right hh hnorm]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
public def quadraticTargetBudget (m : ℕ) (D A P : ℝ) : ℝ :=
  2^m*D*(4*2^m*((1+2^m*P)*A)^2)
theorem cutoff_quadratic_bound_explicit {ι : Type*} {K : TopologicalSpace.Compacts SmallModes.Base}
    (χ : SupportedField (F := ℝ) K) (m : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m D (fun x => ((χ x * χ x : ℝ) : ℂ)))
    (A P : ℝ) :
    ∀ (τ s δ : ℝ)
      (φ : ι → SmallModes.Base → ℝ) (Z : ι → SmallModes.Field 4),
      (∀ a, ContDiff ℝ ∞ (φ a)) → (∀ a, ContDiff ℝ ∞ (Z a)) →
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ δ → 0 ≤ A → 0 ≤ P →
      (∀ a, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+1) (A*(δ*τ)) (Z a)) →
      (∀ a v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m P (SmallModes.coordDeriv v (φ a))) →
      ∀ l : RealModes.QuadraticLabel ι,
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (quadraticTargetBudget m D A P*δ^2)
        (fun x => (χ x)^2 • RealModes.quadraticAmplitude τ φ Z l x) := by
  let C := 4 * 2^m * ((1+2^m*P)*A)^2
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hb hp l
  have hquad : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (δ^2*C) (RealModes.quadraticAmplitude τ φ Z l) :=
    RealModes.scaled_quadraticAmplitude_bound isOpen_univ (fun a => (hφ a).contDiffOn)
      (fun a => (hZ a).contDiffOn) hτ hs hτs hδ hA hP m hb hp l
  have hcs : ContDiffOn ℝ ∞ (fun x => ((χ x * χ x : ℝ) : ℂ)) univ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (χ.contDiff.contDiffOn.mul χ.contDiff.contDiffOn)
  have hqs : ContDiffOn ℝ ∞ (RealModes.quadraticAmplitude τ φ Z l) univ :=
    (RealModes.quadraticAmplitude_smooth hφ hZ τ l).contDiffOn
  have hout : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (2^m*D*(δ^2*C))
      (fun x => ((χ x * χ x : ℝ) : ℂ) • RealModes.quadraticAmplitude τ φ Z l x) :=
    SmallModes.weighted_smul_field isOpen_univ.uniqueDiffOn hs hD
      (by dsimp [C]; positivity) hcs hqs (hd s hs hs1) hquad
  have he : (fun x => (χ x)^2 • RealModes.quadraticAmplitude τ φ Z l x) =
      (fun x => ((χ x * χ x : ℝ) : ℂ) • RealModes.quadraticAmplitude τ φ Z l x) := by
    funext x j
    rw [Pi.smul_apply,Pi.smul_apply,pow_two]
    rfl
  rw [he]
  convert hout using 1
  dsimp [quadraticTargetBudget,C]
  ring
lemma quadraticTargetBudget_polynomial (m : ℕ) (D A P : ℝ → ℝ)
    (hD : RealModes.HasPolynomialBound D) (hA : RealModes.HasPolynomialBound A)
    (hP : RealModes.HasPolynomialBound P) :
    RealModes.HasPolynomialBound (fun x => quadraticTargetBudget m (D x) (A x) (P x)) := by
  unfold quadraticTargetBudget
  repeat first
    | exact hD
    | exact hA
    | exact hP
    | apply RealModes.HasPolynomialBound.add
    | apply RealModes.HasPolynomialBound.mul
    | apply RealModes.HasPolynomialBound.pow
    | (apply RealModes.polynomialBound_const; positivity)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance uniformFiniteAtlasSolveFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformFiniteAtlasSolveFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformFiniteAtlasSolveDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformFiniteAtlasSolveDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformFiniteAtlasSolveSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformFiniteAtlasSolveSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_finite_atlas_cancellation
    {n : A.centers → ℕ}
    (P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression) :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)],
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : (i : A.centers) → ι i → JetPolynomial.Base → ℝ)
        (K : (i : A.centers) → ι i → TopologicalSpace.Compacts JetPolynomial.Base)
        {τ : ℝ} {s : ℝ≥0}
        (c : ∀ i j, PolynomialSolveData (P i) 0 (A.jetChartMap i F)
          (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)), ∀ q : ℕ,
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (Dv m * ∑ i : A.centers, ∑ j, (c i j).size (target i j) q m) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (Dt m * ∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.global_linearized_residual_bound m
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst F hF φ K τ s c hτ hs hτs hs1 hK target q
  have hsmall (i : A.centers) : τ/s + (0:ℝ)/τ^tensorLoss (P i) ≤ 1 := by
    simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs
  choose X hX hsupport hsize hres using fun i : A.centers =>
    finite_polynomial_cancellation (P i) 0 (A.jetChartMap_smooth i hF) (φ i) (K i) (c i)
      hτ hs hτs hs1 (le_refl 0) (hsmall i) (target i) q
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
      (by simpa only [zero_div,add_zero] using (div_nonneg hτ.le hs.le)) (target i j) q m)
  refine ⟨A.vectorPlaneRestore X,A.vectorPlaneRestore_smooth X hX,?_,?_⟩
  · intro m
    apply hv m X τ (∑ i : A.centers, ∑ j, (c i j).size (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hsz i m)) hX
    intro i
    exact (hsize i m).mono_const (Finset.single_le_sum (fun k _ => hsz k m) (Finset.mem_univ i))
  · intro m
    apply ht m F hF X hX hsp T hT τ (∑ i : A.centers, ∑ j, (c i j).residual (target i j) q m)
      hτ (hτs.trans hs1) (Finset.sum_nonneg (fun i _ => hrr i m))
    intro i
    have hr := hres i m
    simp_rw [coordinateFullLinearized_unperturbed, A.jetChartMap_plane] at hr
    exact hr.mono_const (Finset.single_le_sum (fun k _ => hrr k m) (Finset.mem_univ i))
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
local instance uniformLabelCancellationFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance uniformLabelCancellationFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance uniformLabelCancellationDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance uniformLabelCancellationDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance uniformLabelCancellationSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance uniformLabelCancellationSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_global_quadratic_cancellation_on
    {n : A.centers → ℕ}
    (P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression) :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
        (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
        (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
        (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
        {τ : ℝ} {s : ℝ≥0}
        (c : ∀ k l, PolynomialSolveData (P k) 0 (A.jetChartMap k F)
          (A.jetChartMap_smooth k hF) (A.globalQuadraticPhase φ k l)
          (A.quadraticOverlapCompact S hS k l) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → ∀ q : ℕ,
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (Dv m * ∑ k : A.centers, ∑ l, (c k l).size (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) q m) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (Dt m * ∑ k : A.centers, ∑ l, (c k l).residual (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) q m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
              RealModes.nonzeroPhaseSum τ (fun a => A.vectorPlaneRead k (φ a))
                (fun a => A.vectorPlaneRead k (Z a)) x))) := by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩ := A.uniform_finite_atlas_cancellation P
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst dec F hF φ Z hφ hZ S hS hSZ τ s c hτ hs hτs hs1 q
  obtain ⟨W,hW,hsize,hres⟩ := h (ι := fun _ => RealModes.QuadraticLabel ι) F hF (A.globalQuadraticPhase φ)
    (A.quadraticOverlapCompact S hS) c hτ hs hτs hs1
    (fun k l => Set.image_mono (A.quadraticOverlapCompact_subset S hS k l))
    (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ) q
  refine ⟨W,hW,hsize,?_⟩
  intro m
  rw [A.globalQuadraticTarget_expansion τ φ Z hφ hZ]
  exact hres m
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
local instance cardinalityQuadraticFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance cardinalityQuadraticFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance cardinalityQuadraticDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance cardinalityQuadraticDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance cardinalityQuadraticSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance cardinalityQuadraticSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma quadratic_family_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : Fintype.card ι ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (f : A.centers → RealModes.QuadraticLabel ι → ℝ) (hf : ∀ k l, f k l ≤ B) :
    (∑ k : A.centers, ∑ l, f k l) ≤
      (Fintype.card A.centers : ℝ)*((n : ℝ)+2*(n : ℝ)^2)*B := by
  have hc : Fintype.card (RealModes.QuadraticLabel ι) ≤ n+2*n^2 := by
    apply (RealModes.card_quadraticLabel_le ι).trans
    gcongr
  have hcr : (Fintype.card (RealModes.QuadraticLabel ι) : ℝ) ≤ (n : ℝ)+2*(n : ℝ)^2 := by
    exact_mod_cast hc
  calc
    (∑ k : A.centers, ∑ l, f k l) ≤ ∑ _k : A.centers, ∑ _l : RealModes.QuadraticLabel ι, B :=
      Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hf k l))
    _ = (Fintype.card A.centers : ℝ)*(Fintype.card (RealModes.QuadraticLabel ι) : ℝ)*B := by simp; ring
    _ ≤ _ := by gcongr
theorem cardinality_quadratic_cancellation :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], ∀ n : ℕ, Fintype.card ι ≤ n →
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
        (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
        (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
        (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
        {τ : ℝ} {s : ℝ≥0}
        (c : ∀ k l, PolynomialSolveData emptyMetricPolynomial 0 (A.jetChartMap k F)
          (A.jetChartMap_smooth k hF) (A.globalQuadraticPhase φ k l)
          (A.quadraticOverlapCompact S hS k l) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → ∀ δ : ℝ, ∀ q : ℕ,
      ∀ Sv St N : ℕ → ℝ, (∀ m, 0 ≤ Sv m) → (∀ m, 0 ≤ St m) → (∀ m, 0 ≤ N m) →
      (∀ k l m, (c k l).sizeFactor q m ≤ Sv m) →
      (∀ k l m, (c k l).residualFactor q m ≤ St m) →
      (∀ k l m, (c k l).norm (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) m
        ≤ δ^2*N m) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (δ^2*(Dv m*(Fintype.card A.centers : ℝ)*((n : ℝ)+2*(n : ℝ)^2)*Sv m*N (m+q+1))) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (δ^2*(τ/s)^(q+1)*(Dt m*(Fintype.card A.centers : ℝ)*((n : ℝ)+2*(n : ℝ)^2)*St m*N (m+q+1)))
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
              RealModes.nonzeroPhaseSum τ (fun a => A.vectorPlaneRead k (φ a))
                (fun a => A.vectorPlaneRead k (Z a)) x))) := by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩ := A.uniform_global_quadratic_cancellation_on (fun _ => emptyMetricPolynomial)
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro ι inst dec n hn F hF φ Z hφ hZ S hS hSZ τ s c hτ hs hτs hs1 δ q Sv St N hSv hSt hN hcv hct hcn
  obtain ⟨W,hW,hsize,hres⟩ := h F hF φ Z hφ hZ S hS hSZ c hτ hs hτs hs1 q
  have horder (m : ℕ) : PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m = m+q+1 := by
    simp only [PolynomialSolveData.inputOrder,tensorOrder_emptyMetricPolynomial]
    omega
  have hsz (m : ℕ) := A.quadratic_family_sum_le hn
    (mul_nonneg (sq_nonneg δ) (mul_nonneg (hSv m) (hN (m+q+1))))
    (fun k l => (c k l).size (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) q m)
    (fun k l => ((c k l).size_le_scaled (sq_nonneg δ) _ q m (hcn k l _)).trans (by
      rw [horder]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcv k l m) (hN _)) (sq_nonneg δ)))
  have hr (m : ℕ) := A.quadratic_family_sum_le hn
    (mul_nonneg (mul_nonneg (sq_nonneg δ) (pow_nonneg (div_nonneg hτ.le hs.le) _))
      (mul_nonneg (hSt m) (hN (m+q+1))))
    (fun k l => (c k l).residual (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) q m)
    (fun k l => ((c k l).residual_le_scaled
      (by simpa only [zero_div,add_zero] using div_nonneg hτ.le hs.le) _ q m (hcn k l _)).trans (by
      simp only [zero_div,add_zero,horder]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hct k l m) (hN _))
        (mul_nonneg (sq_nonneg δ) (pow_nonneg (div_nonneg hτ.le hs.le) _))))
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    apply (hsize m k).mono_const
    apply (mul_le_mul_of_nonneg_left (hsz m) (hDv m)).trans
    apply le_of_eq
    ring
  · intro m k
    apply (hres m k).mono_const
    apply (mul_le_mul_of_nonneg_left (hr m) (hDt m)).trans
    apply le_of_eq
    ring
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
local instance catalogGlobalQuadraticFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance catalogGlobalQuadraticFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance catalogGlobalQuadraticDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance catalogGlobalQuadraticDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance catalogGlobalQuadraticSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance catalogGlobalQuadraticSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem catalog_global_quadratic_correction
    (V : Finset SmallModes.Base) {ε b D : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hD : 1 ≤ D) (hDB : (ε*b)⁻¹ ≤ D)
    (B α β : ℕ → ℝ → ℝ)
    (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x)
    (hα : ∀ m, RealModes.HasPolynomialBound (α m))
    (hβ : ∀ m, RealModes.HasPolynomialBound (β m)) (q : ℕ) :
    ∃ (d : ℕ → ℕ) (E : ℕ → ℝ), (∀ m, 1 ≤ E m) ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], ∀ n : ℕ, Fintype.card ι ≤ n →
      ∀ x : ℝ, 1 ≤ x →
      ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
        (_hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
        (_hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
        (S : ι → Set M) (hS : ∀ a, IsClosed (S a)),
      (∀ a, φ a ∈ A.linearPhaseCatalog V) → (∀ a, tsupport (Z a) ⊆ S a) →
      (∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) y)) →
      (∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖) →
      (∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
        ε*‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖ ≤
          ‖PhaseGeometry.secondQuadratic
            (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
            (-(phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) y).2,
              (phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) y).1)‖) →
      (∀ k l y, y ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead k F) y))⁻¹‖ ≤ D) →
      ∀ (τ δ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ δ →
      (∀ k m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (B m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead k F)) →
      (∀ k a m, WeightedEstimates.WeightedBound univ s (m+1)
        (α m x*(δ*τ)) (A.vectorPlaneRead k (Z a))) →
      (∀ k a m v, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m
        (β m x) (SmallModes.coordDeriv v (A.vectorPlaneRead k (φ a)))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(d m))) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1)*(δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(d m))))
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k y => (A.planeWeight k y)^2 •
              RealModes.nonzeroPhaseSum τ (fun a => A.vectorPlaneRead k (φ a))
                (fun a => A.vectorPlaneRead k (Z a)) y))) := by
  classical
  obtain ⟨e,C,hC,hcancel⟩ := A.finite_catalog_atlas_cancellation
    (A.localQuadraticPhaseCatalog V) (A.localQuadraticPhaseCatalog_smooth V)
    hε hb hD hDB B hB hB1 q
  choose T hT ht using fun (k : A.centers) m =>
    cutoff_square_complex_bound (A.supportedPlaneWeight k) m
  let T₀ := fun m => ∑ k : A.centers, T k m
  have hT₀ (m : ℕ) : 0 ≤ T₀ m := Finset.sum_nonneg (fun k _ => hT k m)
  have hTT (k : A.centers) (m : ℕ) : T k m ≤ T₀ m :=
    Finset.single_le_sum (fun i _ => hT i m) (Finset.mem_univ k)
  let N := fun m => PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m
  let H := fun m x => (Fintype.card A.centers : ℝ)*(C m*x^(e m))*
    quadraticTargetBudget (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)
  have hH (m : ℕ) : RealModes.HasPolynomialBound (H m) :=
    ((RealModes.polynomialBound_const (Nat.cast_nonneg _)).mul
      ((RealModes.polynomialBound_const (zero_le_one.trans (hC m))).mul
        (RealModes.polynomialBound_id.pow (e m)))).mul
      (quadraticTargetBudget_polynomial (N m) _ _ _
        (RealModes.polynomialBound_const (hT₀ _)) (hα _) (hβ _))
  choose d E hE hbound using hH
  refine ⟨d,E,hE,?_⟩
  intro ι inst dec n hn x hx F hF φ Z hφ hZ S hS hcat hSZ hImm hnormal hrel hgram
    τ δ s hτ hs hτs hs1 hδ hFj hz hp
  let : DecidableEq ι := dec
  let K := fun k l => modeSupport (A.quadraticOverlapCompact S hS k l)
  let target := A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ
  have hα0 (m : ℕ) : 0 ≤ α m x := by
    obtain ⟨_,_,_,hh⟩ := hα m
    exact (hh x hx).1
  have hβ0 (m : ℕ) : 0 ≤ β m x := by
    obtain ⟨_,_,_,hh⟩ := hβ m
    exact (hh x hx).1
  have htarget (k : A.centers) (l : RealModes.QuadraticLabel ι) (m : ℕ) :
      supportedWeightedSeminorm (K k l) s m (target k l) ≤
        quadraticTargetBudget m (T₀ m) (α m x) (β m x)*δ^2 := by
    have hcut : ∀ t : ℝ, 0 < t → t ≤ 1 → WeightedEstimates.WeightedBound univ t m (T₀ m)
        (fun y => ((A.supportedPlaneWeight k y*A.supportedPlaneWeight k y : ℝ) : ℂ)) :=
      fun t htpos ht1 => (ht k m t htpos ht1).mono_const (hTT k m)
    apply supportedSeminorm_le_of_weightedBound hs (by
      have hTn := hT₀ m
      dsimp [quadraticTargetBudget]
      positivity)
    exact cutoff_quadratic_bound_explicit (A.supportedPlaneWeight k) m (hT₀ m) hcut
      (α m x) (β m x) τ s δ (fun a => A.vectorPlaneRead k (φ a))
      (fun a => A.vectorPlaneRead k (Z a))
      (fun a => A.vectorPlaneRead_smooth k (hφ a))
      (fun a => A.vectorPlaneRead_smooth k (hZ a)) hτ hs hτs hs1 hδ
      (hα0 m) (hβ0 m) (fun a => hz k a m) (fun a v hv => hp k a m v hv) l
  obtain ⟨W,hW,hv,hr⟩ := hcancel x hx F hF
    (fun k l => coordinatePhase (A.globalQuadraticPhase φ k l))
    (A.globalQuadraticPhase_mem_catalog V φ hcat) K
    (fun k l => Set.image_mono (A.quadraticOverlapCompact_subset S hS k l))
    hImm hnormal hrel hgram τ s hτ hs hτs hs1 hFj target
  have hsum (m : ℕ) :
      (∑ k : A.centers, ∑ l : RealModes.QuadraticLabel ι,
        supportedWeightedSeminorm (K k l) s (N m) (target k l)) ≤
      (Fintype.card A.centers : ℝ)*((n : ℝ)+2*(n : ℝ)^2)*
        (quadraticTargetBudget (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)*δ^2) := by
    apply A.quadratic_family_sum_le hn _ _ (fun k l => htarget k l (N m))
    have ht0 := hT₀ (N m)
    dsimp [quadraticTargetBudget]
    positivity
  have hcoefficient (m : ℕ) :
      (C m*x^(e m))*(∑ k : A.centers, ∑ l : RealModes.QuadraticLabel ι,
        supportedWeightedSeminorm (K k l) s (N m) (target k l)) ≤
      δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(d m)) := by
    have hc0 : 0 ≤ C m*x^(e m) :=
      mul_nonneg (zero_le_one.trans (hC m)) (pow_nonneg (zero_le_one.trans hx) _)
    calc
      _ ≤ (C m*x^(e m))*((Fintype.card A.centers : ℝ)*((n : ℝ)+2*(n : ℝ)^2)*
          (quadraticTargetBudget (N m) (T₀ (N m)) (α (N m) x) (β (N m) x)*δ^2)) :=
        mul_le_mul_of_nonneg_left (hsum m) hc0
      _ = δ^2*((n : ℝ)+2*(n : ℝ)^2)*H m x := by dsimp [H]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound m x hx).2 (by positivity)
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hv m k).mono_const (hcoefficient m)
  · intro m k
    have hh := (hr m k).mono_const (by
      have h := mul_le_mul_of_nonneg_left (hcoefficient m)
        (pow_nonneg (div_nonneg hτ.le hs.le) (q+1))
      simpa only [mul_assoc] using h)
    have he := A.globalQuadraticTarget_expansion τ φ Z hφ hZ
    have hrest : A.tensorPlaneRestore (fun i y =>
        ∑ j : RealModes.QuadraticLabel ι, QuadraticMean.displacement τ
          (coordinatePhase (A.globalQuadraticPhase φ i j)) (target i j) y) =
        A.tensorPlaneRestore (fun i y =>
        ∑ j : RealModes.QuadraticLabel ι, QuadraticMean.displacement τ
          (coordinatePhase (A.globalQuadraticPhase φ i j))
          (A.globalQuadraticTarget τ φ Z hφ hZ i j) y) := by
      congr 1
    rw [hrest] at hh
    rw [he]
    simpa only [mul_assoc] using hh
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
local instance gridGlobalQuadraticFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridGlobalQuadraticFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridGlobalQuadraticDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridGlobalQuadraticDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridGlobalQuadraticSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridGlobalQuadraticSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
open PhaseGeometry PhaseGrid
local instance {s : A.centers → Finset Index} : DecidableEq (A.GridPhaseIndex s) := Classical.decEq _
theorem grid_global_quadratic_correction (V : Finset SmallModes.Base)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ b D₀ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b)
    (B α β : ℕ → ℝ → ℝ)
    (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x)
    (hα : ∀ m, RealModes.HasPolynomialBound (α m))
    (hβ : ∀ m, RealModes.HasPolynomialBound (β m)) (q : ℕ) :
    ∃ (d : ℕ → ℕ) (E : ℕ → ℝ), (∀ m, 1 ≤ E m) ∧
      ∀ (h : ℝ) (s₀ : A.centers → Finset Index)
        (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
        (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ a, 1 ≤ w a) →
      (∀ a : A.GridPhaseIndex s₀, w (A.gridPhaseLabel a) • ξ (A.gridPhaseLabel a) ∈ V) →
      ∀ n : ℕ, Fintype.card (A.GridPhaseIndex s₀) ≤ n → ∀ x : ℝ, 1 ≤ x →
      ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F),
      (∀ a p, atlasActive (fun i : A.centers => (i : M)) A.weight s₀ h a p →
        atlasGram F (a.1 : M) p ≠ 0 ∧ atlasSecondTensor F (a.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor F (a.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor F (a.1 : M) p) (-(ξ a).2,(ξ a).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight s₀ h κ ξ w F →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) y)) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead k F) y))⁻¹‖ ≤ D₀) →
      ∀ (τ δ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ δ →
      (∀ k m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (B m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead k F)) →
      ∀ (Z : A.GridPhaseIndex s₀ → M → Fin 4 → ℂ)
        (_hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a)),
      (∀ a, tsupport (Z a) ⊆ A.gridPhaseSupport h a) →
      (∀ k a m, WeightedEstimates.WeightedBound univ s (m+1)
        (α m x*(δ*τ)) (A.vectorPlaneRead k (Z a))) →
      (∀ k a m v, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m
        (β m x) (SmallModes.coordDeriv v (A.vectorPlaneRead k (A.gridRestoredPhase (s := s₀) ξ w a)))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(d m))) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1)*(δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(d m))))
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k y => (A.planeWeight k y)^2 •
              RealModes.nonzeroPhaseSum τ
                (fun a => A.vectorPlaneRead k (A.gridRestoredPhase (s := s₀) ξ w a))
                (fun a => A.vectorPlaneRead k (Z a)) y))) := by
  classical
  obtain ⟨e,he,hmargin⟩ := A.grid_restored_quadratic_margin houter hε hκ
  let D := max 1 (max D₀ (e*b)⁻¹)
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : D₀ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDB : (e*b)⁻¹ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨d,E,hE,hcancel⟩ := A.catalog_global_quadratic_correction V he hb hD hDB
    B α β hB hB1 hα hβ q
  refine ⟨d,E,hE,?_⟩
  intro h s₀ ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    τ δ s hτ hs hτs hs1 hδ hFj Z hZ hSZ hz hp
  have hcat (a : A.GridPhaseIndex s₀) : A.gridRestoredPhase (s := s₀) ξ w a ∈ A.linearPhaseCatalog V :=
    A.restored_linear_phase_mem_catalog V a.1 (hV a)
  have hφ (a : A.GridPhaseIndex s₀) : ContMDiff planeModel 𝓘(ℝ) ∞ (A.gridRestoredPhase (s := s₀) ξ w a) :=
    A.linearPhaseCatalog_smooth V _ (hcat a)
  have hsub (k : A.centers) (l : RealModes.QuadraticLabel (A.GridPhaseIndex s₀)) :
      (modeSupport (A.quadraticOverlapCompact (A.gridPhaseSupport h)
        (fun _ => isClosed_tsupport _) k l) : Set SmallModes.Base) ⊆
        modeSupport (A.chartWeightCompact k) :=
    Set.image_mono (A.quadraticOverlapCompact_subset (A.gridPhaseSupport h)
      (fun _ => isClosed_tsupport _) k l)
  exact hcancel n hn x hx F hF (A.gridRestoredPhase (s := s₀) ξ w) Z hφ hZ
    (A.gridPhaseSupport h) (fun _ => isClosed_tsupport _) hcat hSZ
    (fun k l y hy => hImm k y (hsub k l hy))
    (fun k l y hy => hnormal k y (hsub k l hy))
    (hmargin h s₀ ξ w hw F hF hlocal hpairs)
    (fun k l y hy => (hgram k y (hsub k l hy)).trans hD₀)
    τ δ s hτ hs hτs hs1 hδ hFj hz hp
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open RealModes SmallModes
public def metricFreeSizeBudget (C J N : ℕ → ℝ) (q m : ℕ) : ℝ :=
  (m.factorial : ℝ)*2^m*correctedSeedBudget 0 C (fun _ => 0) q m (N (m+q+1))*J m^m
public def metricFreeResidualBudget (C J N : ℕ → ℝ) (q m : ℕ) : ℝ :=
  tensorChartBudget m (J m) (J (m+1))*2^m*
    (FiniteParametrix.boundProfile 1 (fun r => errorConstant r (C r))
      (fun r => fullErrorConstant 4 r (C r)) q m * (Real.sqrt 2*2^(m+q+1)*N (m+q+1)))
theorem metricFreeSizeBudget_polynomial (C J N : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (q m : ℕ) :
    HasPolynomialBound (fun x => metricFreeSizeBudget
      (fun r => C r x) (fun r => J r x) (fun r => N r x) q m) := by
  have hz : ∀ m : ℕ, HasPolynomialBound (fun _ : ℝ => (0 : ℝ)) :=
    fun _ => polynomialBound_const le_rfl
  exact (((polynomialBound_const (Nat.cast_nonneg m.factorial)).mul
    (polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity))).mul
      (correctedSeedBudget_polynomial 0 C (fun _ _ => 0) (N (m+q+1)) hC hz
        (hN (m+q+1)) hC1 q m)).mul ((hJ m).pow m)
theorem metricFreeResidualBudget_polynomial (C J N : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (q m : ℕ) :
    HasPolynomialBound (fun x => metricFreeResidualBudget
      (fun r => C r x) (fun r => J r x) (fun r => N r x) q m) := by
  have he (r : ℕ) := (errorConstant_polynomial r).comp (hC r) (hC1 r)
  have hf (r : ℕ) := (fullErrorConstant_polynomial 4 r).comp (hC r) (hC1 r)
  have hb := FiniteParametrix.boundProfile_polynomial 1
    (fun r x => errorConstant r (C r x)) (fun r x => fullErrorConstant 4 r (C r x)) he hf q m
  have ht : HasPolynomialBound (fun x => tensorChartBudget m (J m x) (J (m+1) x)) := by
    unfold tensorChartBudget
    repeat first
      | exact hJ _
      | apply HasPolynomialBound.mul
      | apply HasPolynomialBound.pow
      | (apply polynomialBound_const; positivity)
  exact (ht.mul (polynomialBound_const (show (0 : ℝ) ≤ 2^m by positivity))).mul
    (hb.mul (((polynomialBound_const (Real.sqrt_nonneg 2)).mul
      (polynomialBound_const (show (0 : ℝ) ≤ 2^(m+q+1) by positivity))).mul (hN (m+q+1))))
namespace PolynomialSolveData
variable {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {τ : ℝ} {s : ℝ≥0}
lemma metric_freeSizeFactor_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0) (N : ℕ → ℝ) (q m : ℕ) :
    c.freeSizeFactor q m (N (m+q+1)) = metricFreeSizeBudget c.C c.J N q m := by
  have hD' : c.D = fun _ => 0 := funext hD
  simp only [freeSizeFactor,metricFreeSizeBudget,tensorOrder_emptyMetricPolynomial,hD']
lemma metric_freeResidualFactor_eq (c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s)
    (hD : ∀ m, c.D m = 0) (N : ℕ → ℝ) (q m : ℕ) :
    c.freeResidualFactor q m (N (m+q+1)) = metricFreeResidualBudget c.C c.J N q m := by
  have hκ : c.κ = fun r => errorConstant r (c.C r) := by
    funext r
    simp only [κ,hD r,zero_mul,max_eq_left (errorConstant_nonneg r (c.nonnegC r))]
  have hγ : c.freeInitialFactor = fun r => fullErrorConstant 4 r (c.C r) := by
    funext r
    simp only [freeInitialFactor,hD r,zero_mul,
      max_eq_left (fullErrorConstant_nonneg 4 r (c.nonnegC r))]
  simp only [freeResidualFactor,freeChartResidualFactor,metricFreeResidualBudget,hκ,hγ,
    tensorOrder_emptyMetricPolynomial,inputOrder,Nat.zero_add,Nat.mul_one]
  congr 3
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes RootMean WeightedEstimates FiniteMean
 theorem polynomial_trial_amplitude_bounds (m : ℕ) :
    ∃ p : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
      {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {s : ℝ≥0}
      {c : PolynomialSolveData P ε G hG φ K τ s}
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference),
      ∀ hρ : 0 < ρ, 0 < (s : ℝ) → s ≤ 1 → ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      d.budgets.inv m ≤ B → d.budgets.forms m ≤ B → d.budgets.psi m ≤ B →
      ∀ (f g : SmallModes.Base → Tensor) (D : ℝ), 0 ≤ D →
      ContDiffOn ℝ ∞ f c.e.source → ContDiffOn ℝ ∞ g c.e.source →
      InTrialBall c.e.source reference r f → InTrialBall c.e.source reference r g →
      WeightedBound c.e.source s m B f → WeightedBound c.e.source s m B g →
      WeightedBound c.e.source s m D (f-g) →
      supportedWeightedSeminorm c.chartCompact s m (d.amplitude hρ f) ≤ C*B^p ∧
      supportedWeightedSeminorm c.chartCompact s m (d.amplitude hρ g) ≤ C*B^p ∧
      supportedWeightedSeminorm c.chartCompact s m
        (d.amplitude hρ f-d.amplitude hρ g) ≤ C*B^p*D := by
  obtain ⟨p,C,hC,hamp⟩ := polynomial_local_amplitude_bounds m
  refine ⟨p,C,hC,?_⟩
  intro n P ε τ G hG φ K s c r ρ R reference d hρ hs hs1 B hB hρB hi hf hp f g D hD
    hfs hgs hfb hgb hbf hbg hdiff
  obtain ⟨hu,hv,hd⟩ := hamp d.localBounds d.budgets hs hs1 hρ B hB hρB hi hf hp
    f g D hD hfs hgs hfb hgb hbf hbg hdiff
  have hef : (d.amplitude hρ f : SmallModes.Base → ℝ) =
      phaseAmplitude d.cutoff (coefficient d.form c.e.symm f) :=
    funext (c.trialAmplitude_apply d.cutoff d.form d.localBounds hρ hfs hfb)
  have heg : (d.amplitude hρ g : SmallModes.Base → ℝ) =
      phaseAmplitude d.cutoff (coefficient d.form c.e.symm g) :=
    funext (c.trialAmplitude_apply d.cutoff d.form d.localBounds hρ hgs hgb)
  have hC0 : 0 ≤ C*B^p := mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hB) _)
  have hsp := chartSupport_subset c.e (modeSupport K) c.supportChart
  have hb1 : WeightedBound c.e.target s m (C*B^p) (d.amplitude hρ f) := by
    simpa only [hef] using hu
  have hb2 : WeightedBound c.e.target s m (C*B^p) (d.amplitude hρ g) := by
    simpa only [heg] using hv
  have hb3 : WeightedBound c.e.target s m (C*B^p*D) (d.amplitude hρ f-d.amplitude hρ g) := by
    change WeightedBound c.e.target s m _ (fun x => d.amplitude hρ f x-d.amplitude hρ g x)
    simpa only [hef,heg] using hd
  exact ⟨supportedSeminorm_le_of_weightedBound hs hC0 _
      (hb1.extend_support c.e.open_target ((d.amplitude hρ f).tsupport_subset.trans hsp) hC0),
    supportedSeminorm_le_of_weightedBound hs hC0 _
      (hb2.extend_support c.e.open_target ((d.amplitude hρ g).tsupport_subset.trans hsp) hC0),
    supportedSeminorm_le_of_weightedBound hs (mul_nonneg hC0 hD) _
      (hb3.extend_support c.e.open_target
        ((d.amplitude hρ f-d.amplitude hρ g).tsupport_subset.trans hsp) (mul_nonneg hC0 hD))⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem polynomial_charted_seed_bounds (q m : ℕ) :
    ∃ p : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ {τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {s : ℝ≥0}
      {c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s}
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference),
      (∀ j, c.D j = 0) → ∀ hρ : 0 < ρ,
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      d.budgets.inv (m+q+1) ≤ B → d.budgets.forms (m+q+1) ≤ B →
      d.budgets.psi (m+q+1) ≤ B →
      ∀ N : ℕ → ℝ, (∀ j, 0 ≤ N j) → d.budgets.normal (m+q+1) ≤ N (m+q+1) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ f : SmallModes.Base → Tensor,
      ContDiff ℝ ∞ f → InTrialBall univ reference r f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+q+1) B f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m
        (metricFreeSizeBudget c.C c.J N q m*(A*B^p)*(δ*τ))
        (d.freeAmplitude hρ δ q f) := by
  obtain ⟨p,A,hA,hamp⟩ := polynomial_trial_amplitude_bounds (m+q+1)
  refine ⟨p,A,hA,?_⟩
  intro τ G hG φ K s c r ρ R reference d hD hρ hτ hs hτs hs1 B hB hρB hi hf hp N hN hn δ hδ f hfs hfb hbf
  have hz : WeightedBound c.e.source s (m+q+1) 0 (f-f) := by
    apply (weightedBound_zero c.e.source s (m+q+1) (F := Tensor)).congr
    intro x _
    exact sub_self (f x)
  have hball : InTrialBall c.e.source reference r f := fun x _ => hfb x (mem_univ x)
  have ha := (hamp d hρ hs hs1 B hB hρB hi hf hp f f 0 le_rfl hfs.contDiffOn hfs.contDiffOn
    hball hball (hbf.restrict_open c.e.open_source) (hbf.restrict_open c.e.open_source) hz).1
  have hj : PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m = m+q+1 := by
    simp only [PolynomialSolveData.inputOrder,tensorOrder_emptyMetricPolynomial,Nat.zero_add,Nat.mul_one]
    omega
  have ha' : supportedWeightedSeminorm c.chartCompact s
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (d.amplitude hρ f) ≤ A*B^p := by
    simpa only [hj] using ha
  have hn' : WeightedBound c.e.target s
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (N (m+q+1)) (freeNormal c.realMap) := by
    rw [hj]
    exact (d.budgets.normal_bound (m+q+1)).mono_const hn
  have hAp : 0 ≤ A*B^p := mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hB) _)
  have hsmall : τ/s + (0 : ℝ)/τ^tensorLoss emptyMetricPolynomial ≤ 1 := by
    simp only [zero_div,add_zero]
    exact (div_le_one₀ hs).mpr hτs
  have hb := c.originalFreeSeed_bound hδ hτ hs hτs hs1 le_rfl hsmall q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  have hbudget := correctedSeedBudget_nonneg (tensorOrder emptyMetricPolynomial)
    c.C c.D c.nonnegC q m (hN (m+q+1))
  have htwo : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  have hJ : 0 ≤ c.J m^m := pow_nonneg (zero_le_one.trans (c.oneLEJ m)) _
  have hcoeff : (m.factorial : ℝ) * c.J m^m *
      correctedSeedBudget (tensorOrder emptyMetricPolynomial) c.C c.D q m (N (m+q+1)) ≤
      c.freeSizeFactor q m (N (m+q+1)) := by
    calc
      _ = (m.factorial : ℝ) * 1 *
          correctedSeedBudget (tensorOrder emptyMetricPolynomial) c.C c.D q m (N (m+q+1)) *
          c.J m^m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg _)) hbudget) hJ
  rw [c.metric_freeSizeFactor_eq hD N q m] at hcoeff
  apply (weightedBound_of_supportedSeminorm s m (d.freeAmplitude hρ δ q f)).mono_const
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff hAp) (mul_nonneg hδ hτ.le))
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean RealModes
local instance polynomialAtlasSeedFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialAtlasSeedFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialAtlasSeedDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialAtlasSeedDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialAtlasSeedSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialAtlasSeedSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_finite_atlas_seed (q m : ℕ) :
    ∃ (p : ℕ) (E D : ℝ), 1 ≤ E ∧ 0 ≤ D ∧
    ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)],
    ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
        (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s}
      {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      ∀ C J : ℕ → ℝ,
      (∀ i j, (c i j).C = C ∧ (c i j).J = J ∧ ∀ k, (c i j).D k = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      (∀ i j, (d i j).budgets.inv (m+q+1) ≤ B ∧ (d i j).budgets.forms (m+q+1) ≤ B ∧
        (d i j).budgets.psi (m+q+1) ≤ B) →
      ∀ N : ℕ → ℝ, (∀ k, 0 ≤ N k) →
      (∀ i j, (d i j).budgets.normal (m+q+1) ≤ N (m+q+1)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i, WeightedEstimates.WeightedBound univ s (m+q+1) B (A.tensorPlaneRead i u)) →
      ∀ k i j, WeightedEstimates.WeightedBound univ s m
        (D*metricFreeSizeBudget C J N q m*(E*B^p)*(δ*τ))
        (A.vectorPlaneRead k (A.finiteGlobalAmplitude d hρ δ q u i j)) := by
  classical
  obtain ⟨p,E,hE,hseed⟩ := polynomial_charted_seed_bounds q m
  choose D hD hd using fun k i : A.centers =>
    A.localize_outer_restore_bound (V := Fin 4 → ℂ) k i m
  let D₀ := ∑ k : A.centers, ∑ i : A.centers, D k i
  have hD₀ : 0 ≤ D₀ := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => hD k i
  refine ⟨p,E,D₀,hE,hD₀,?_⟩
  intro ι _ F hF φ K τ s c r ρ R reference d C J hc hρ hτ hs hτs hs1 B hB hρB hb N hN hnormal δ hδ u hu hball hbu k i j
  have hh := hseed (d i j) (hc i j).2.2 hρ hτ hs hτs hs1 B hB hρB
    (hb i j).1 (hb i j).2.1 (hb i j).2.2 N hN (hnormal i j) δ hδ
    (A.tensorPlaneRead i u) (A.tensorPlaneRead_smooth i hu) (hball i) (hbu i)
  have hC : (c i j).C = C := (hc i j).1
  have hJ : (c i j).J = J := (hc i j).2.1
  rw [hC,hJ] at hh
  have hsize : 0 ≤ metricFreeSizeBudget C J N q m*(E*B^p)*(δ*τ) := by
    have hbgt := correctedSeedBudget_nonneg 0 (c i j).C (fun _ => 0)
      (c i j).nonnegC q m (hN (m+q+1))
    have hjgt := (c i j).oneLEJ m
    rw [hC] at hbgt
    rw [hJ] at hjgt
    unfold metricFreeSizeBudget
    positivity
  have hout := hd k i ((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)) s
    (metricFreeSizeBudget C J N q m*(E*B^p)*(δ*τ)) hs hs1 hsize
    (((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)).contDiff) hh
  have hsm := restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    (((d i j).freeAmplitude hρ δ q (A.tensorPlaneRead i u)).contDiff)
  have hplane := weightedBound_comp_isometry planeCoordinateIsometry.symm
    (A.vectorChartRead_smooth k hsm) hout
  change WeightedEstimates.WeightedBound univ s m
    (D k i*(metricFreeSizeBudget C J N q m*(E*B^p)*(δ*τ)))
    (A.vectorPlaneRead k (A.finiteGlobalAmplitude d hρ δ q u i j)) at hplane
  apply hplane.mono_const
  have hDi : D k i ≤ D₀ := (Finset.single_le_sum (fun j _ => hD k j)
    (Finset.mem_univ i)).trans (Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun j _ => hD k j) (Finset.mem_univ k))
  calc
    _ ≤ D₀*(metricFreeSizeBudget C J N q m*(E*B^p)*(δ*τ)) :=
      mul_le_mul_of_nonneg_right hDi hsize
    _ = _ := by ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean RealModes
local instance polynomialSeedProfileFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialSeedProfileFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialSeedProfileDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialSeedProfileDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialSeedProfileSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialSeedProfileSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_atlas_seed_profile (q : ℕ) (C J N B : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m)) (hB : ∀ m, HasPolynomialBound (B m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) :
    ∃ α : ℕ → ℝ → ℝ, (∀ m, HasPolynomialBound (α m)) ∧
    ∀ x : ℝ, 1 ≤ x → ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
      (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
        (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s}
      {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      (∀ i j, (c i j).C = (fun m => C m x) ∧
        (c i j).J = (fun m => J m x) ∧ ∀ m, (c i j).D m = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, ρ⁻¹ ≤ B m x) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.forms m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ N m x) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (u y)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i m, WeightedEstimates.WeightedBound univ s m (B m x) (A.tensorPlaneRead i u)) →
      ∀ k i j m, WeightedEstimates.WeightedBound univ s (m+1) (α m x*(δ*τ))
        (A.vectorPlaneRead k (A.finiteGlobalAmplitude d hρ δ q u i j)) := by
  classical
  choose p E D hE hD hseed using fun m => A.polynomial_finite_atlas_seed q (m+1)
  let α := fun m x => D m*metricFreeSizeBudget (fun j => C j x) (fun j => J j x)
    (fun j => N j x) q (m+1) * (E m*(B ((m+1)+q+1) x)^(p m))
  have hα (m : ℕ) : HasPolynomialBound (α m) :=
    ((polynomialBound_const (hD m)).mul
      (metricFreeSizeBudget_polynomial C J N hC hJ hN hC1 q (m+1))).mul
        ((polynomialBound_const (zero_le_one.trans (hE m))).mul
          ((hB ((m+1)+q+1)).pow (p m)))
  refine ⟨α,hα,?_⟩
  intro x hx ι _ F hF φ K τ s c r ρ R reference d hc hρ hτ hs hτs hs1 hρB hb
    δ hδ u hu hball hbu k i j m
  have hN0 (l : ℕ) : 0 ≤ N l x := by
    obtain ⟨_,_,_,hh⟩ := hN l
    exact (hh x hx).1
  exact hseed m F hF d (fun l => C l x) (fun l => J l x) hc hρ hτ hs hτs hs1
    (B ((m+1)+q+1) x) (hB1 _ x hx) (hρB _)
    (fun i j => ⟨(hb i j _).1,(hb i j _).2.1,(hb i j _).2.2.1⟩)
    (fun l => N l x) hN0 (fun i j => (hb i j _).2.2.2)
    δ hδ u hu hball (fun i => hbu i _) k i j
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
local instance gridFreeCorrectionFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridFreeCorrectionFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridFreeCorrectionDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridFreeCorrectionDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridFreeCorrectionSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridFreeCorrectionSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
open PhaseGeometry PhaseGrid
local instance {s : A.centers → Finset Index} : DecidableEq (A.GridPhaseIndex s) := Classical.decEq _
theorem grid_free_quadratic_correction (V : Finset SmallModes.Base)
    (houter : ∀ i p, p ∈ tsupport (A.weight i) → A.outer i =ᶠ[𝓝 p] (fun _ => 1))
    {ε κ b D₀ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hb : 0 < b)
    (FJ C J N B : ℕ → ℝ → ℝ)
    (hFJ : ∀ m, RealModes.HasPolynomialBound (FJ m))
    (hFJ1 : ∀ m x, 1 ≤ x → 1 ≤ FJ m x)
    (hC : ∀ m, RealModes.HasPolynomialBound (C m))
    (hJ : ∀ m, RealModes.HasPolynomialBound (J m))
    (hN : ∀ m, RealModes.HasPolynomialBound (N m))
    (hB : ∀ m, RealModes.HasPolynomialBound (B m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x)
    (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) (q : ℕ) :
    ∃ (e : ℕ → ℕ) (E : ℕ → ℝ), (∀ m, 1 ≤ E m) ∧
      ∀ (h : ℝ) (a : A.centers → Finset Index)
        (ξ : AtlasCellPhase (ι := A.centers) → SmallModes.Base)
        (w : AtlasCellPhase (ι := A.centers) → ℝ),
      (∀ l, 1 ≤ w l) →
      (∀ l : A.GridPhaseIndex a, w (A.gridPhaseLabel l) • ξ (A.gridPhaseLabel l) ∈ V) →
      ∀ n : ℕ, Fintype.card (A.GridPhaseIndex a) ≤ n → ∀ x : ℝ, 1 ≤ x →
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F),
      (∀ l p, atlasActive (fun i : A.centers => (i : M)) A.weight a h l p →
        atlasGram F (l.1 : M) p ≠ 0 ∧ atlasSecondTensor F (l.1 : M) p ≠ 0 ∧
        ε*‖atlasSecondTensor F (l.1 : M) p‖ ≤
          ‖secondQuadratic (atlasSecondTensor F (l.1 : M) p) (-(ξ l).2,(ξ l).1)‖) →
      AtlasPairMargins (fun i : A.centers => (i : M)) A.weight a h κ ξ w F →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) y)) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        b ≤ ‖RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) y‖) →
      (∀ k y, y ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) →
        ‖(NormalFrame.gramDet
          (SmallModes.coordDeriv SmallModes.dx (spaceCoordinates ∘ A.vectorPlaneRead k F) y)
          (SmallModes.coordDeriv SmallModes.dy (spaceCoordinates ∘ A.vectorPlaneRead k F) y))⁻¹‖ ≤ D₀) →
      ∀ {φ : ∀ i, ((a i) × Fin 3) → JetPolynomial.Base → ℝ}
        {τ : ℝ} {s : ℝ≥0}
        {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
          (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j)
          (A.cellChartCompact i (a i) h j.1.val) τ s}
        {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
        (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      (∀ i j, φ i j = phaseLinear (w (i,j.1.val,j.2) • ξ (i,j.1.val,j.2)) ∘
        planeCoordinateIsometry) →
      (∀ i j, (c i j).C = (fun m => C m x) ∧ (c i j).J = (fun m => J m x) ∧
        ∀ m, (c i j).D m = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m, ρ⁻¹ ≤ B m x) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.forms m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ N m x) →
      (∀ k m j, j ≤ m+3 → WeightedEstimates.WeightedBound univ 1 j
        (FJ m x/(s : ℝ)^(j-2)) (spaceCoordinates ∘ A.vectorPlaneRead k F)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (u y)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i m, WeightedEstimates.WeightedBound univ s m (B m x) (A.tensorPlaneRead i u)) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(e m))) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1)*(δ^2*((n : ℝ)+2*(n : ℝ)^2)*(E m*x^(e m))))
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) + A.finiteAtlasNonzero d hρ δ q u)) := by
  obtain ⟨α,hα,hamp⟩ := A.polynomial_atlas_seed_profile q C J N B hC hJ hN hB hC1 hB1
  obtain ⟨P,hP,hphase⟩ := A.linearPhaseCatalog_derivative_bounds V
  obtain ⟨e,E,hE,hquad⟩ := A.grid_global_quadratic_correction V houter hε hκ hb
    FJ α (fun m _ => P m) hFJ hFJ1 hα (fun m => RealModes.polynomialBound_const
      (zero_le_one.trans (hP m))) q
  refine ⟨e,E,hE,?_⟩
  intro h a ξ w hw hV n hn x hx F hF hlocal hpairs hImm hnormal hgram
    φ τ s c r ρ R reference d hφ hc hρ hτ hs hτs hs1 hρB hbud hFjets δ hδ u hu hball hbu
  let Z := fun l : A.GridPhaseIndex a => A.finiteGlobalAmplitude d hρ δ q u l.1 l.2
  have hZ (l : A.GridPhaseIndex a) : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z l) :=
    restore_smooth (l.1 : M) (A.outer_smooth l.1) (A.outer_support l.1)
      ((d l.1 l.2).freeAmplitude hρ δ q (A.tensorPlaneRead l.1 u)).contDiff
  have hSZ (l : A.GridPhaseIndex a) : tsupport (Z l) ⊆ A.gridPhaseSupport h l :=
    A.finiteGlobalAmplitude_grid_support d hρ δ q u l.1 l.2
  have hbound := hamp x hx F hF d hc hρ hτ hs hτs hs1 hρB hbud δ hδ u hu hball hbu
  have hder (k : A.centers) (l : A.GridPhaseIndex a) (m : ℕ) (v : SmallModes.Base) (hv : ‖v‖ ≤ 1) :=
    hphase (A.gridRestoredPhase (s := a) ξ w l)
      (A.restored_linear_phase_mem_catalog V l.1 (hV l)) k s hs hs1 m v hv
  obtain ⟨W,hW,hsize,hres⟩ := hquad h a ξ w hw hV n hn x hx F hF
    hlocal hpairs hImm hnormal hgram τ δ s hτ hs hτs hs1 hδ hFjets Z hZ hSZ
    (fun k l m => hbound k l.1 l.2 m) hder
  have hphases : A.gridRestoredPhase (s := a) ξ w =
      (fun l : A.GridPhaseIndex a => A.finiteGlobalPhase (ι := fun i => (a i) × Fin 3) (φ := φ) l.1 l.2) := by
    funext l
    exact (A.finiteGlobalPhase_eq_gridRestoredPhase φ ξ w hφ l.1 l.2).symm
  refine ⟨W,hW,hsize,?_⟩
  intro m
  simpa only [hphases,finiteAtlasNonzero,Z] using hres m
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.PhaseGrid
open JetPolynomial
lemma supportedCellCutoff_square_sum {K : Compacts Base}
    (f : SupportedField (F := ℝ) K) {a : Finset Index} {h : ℝ}
    (hh : 0 < h) (hK : (K : Set Base) ⊆ coverRegion a h) (x : Base) :
    (∑ k : a, (supportedCellCutoff f hh hK k.val x)^2) = (f x)^2 := by
  classical
  by_cases hf : f x = 0
  · simp [supportedCellCutoff_apply,hf]
  have hxK : x ∈ (K : Set Base) := by
    by_contra hx
    exact hf (by simpa only [Pi.zero_apply] using f.zero_on_compl hx)
  have hsum := normalizedCutoff_squares
    (zero_lt_one.trans_le (squareSum_ge_one hh (coverRegion_covers a h (hK hxK))))
  have hco : (∑ k : a, (normalizedCutoff a h k.val x)^2) =
      ∑ k ∈ a, (normalizedCutoff a h k x)^2 :=
    Finset.sum_coe_sort a (fun k => (normalizedCutoff a h k x)^2)
  simp only [supportedCellCutoff_apply,mul_pow]
  rw [← Finset.mul_sum,hco,hsum,mul_one]
end ClosedSurfaceR4.PhaseGrid
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean PhaseGeometry RealModes FiniteMean PhaseGrid
theorem charted_grid_partition_leading {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {ε τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G}
    {a : Finset Index} {h : ℝ} {K₀ : Compacts SmallModes.Base}
    (χ : SupportedField (F := ℝ) K₀) (hh : 0 < h)
    (hK₀ : (K₀ : Set SmallModes.Base) ⊆ coverRegion a h)
    {φ : a → Fin 3 → Base → ℝ} {K : a → Fin 3 → Compacts Base} {s : ℝ≥0}
    {c : ∀ k j, PolynomialSolveData P ε G hG (φ k j) (K k j) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ∀ k j, ChartedMeanData (c k j) r ρ R reference) (hρ : 0 < ρ)
    (Q : a → PhaseBasis) (w : a → Fin 3 → ℝ)
    (hw : ∀ k j, w k j ≠ 0)
    (hphase : ∀ k j, coordinatePhase (φ k j) = phaseLinear (w k j • (Q k).ξ j))
    (hcutoff : ∀ k j x, x ∈ (c k j).e.source →
      (d k j).cutoff ((c k j).e x) = supportedCellCutoff χ hh hK₀ k.val x / w k j)
    (hform : ∀ k j x, x ∈ (c k j).e.source → (d k j).form ((c k j).e x) = (Q k).Q j)
    (hsupport : ∀ k j, tsupport (supportedCellCutoff χ hh hK₀ k.val) ⊆ (c k j).e.source)
    {A : SmallModes.Base → Tensor} (hA : ContDiff ℝ ∞ A)
    (hball : InTrialBall univ reference r A) :
    chartedFamilyLeading (fun t : a × Fin 3 => d t.1 t.2) hρ A =
      fun x => (χ x)^2 • A x := by
  classical
  have hcell (k : a) := charted_partition_leading (d k) hρ
    (supportedCellCutoff χ hh hK₀ k.val) (Q k) (w k) (hw k) (hphase k)
    (hcutoff k) (hform k) (hsupport k) hA hball
  funext x
  change (∑ t : a × Fin 3, (d t.1 t.2).leading hρ A x) = _
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ k : a, (∑ j : Fin 3, (d k j).leading hρ A x) =
    (supportedCellCutoff χ hh hK₀ k.val x)^2 • A x from fun k => congrFun (hcell k) x]
  rw [← Finset.sum_smul,supportedCellCutoff_square_sum]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry
open PhaseGrid (Index coverRegion supportedCellCutoff)
local instance gridAtlasFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridAtlasFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridAtlasDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridAtlasDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridAtlasSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridAtlasSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
local instance {a : A.centers → Finset Index} : DecidableEq (Σ i, ((a i) × Fin 3)) :=
  Classical.decEq _
theorem grid_atlas_free_metric
    {a : A.centers → Finset Index} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
      coverRegion (a i) h)
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ((a i) × Fin 3) → Base → ℝ}
    {K : ∀ i, ((a i) × Fin 3) → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : ∀ i, (a i) → PhaseBasis) (w : ∀ i, (a i) → Fin 3 → ℝ)
    (hw : ∀ i k j, w i k j ≠ 0)
    (hphase : ∀ i k j, coordinatePhase (φ i (k,j)) = phaseLinear (w i k j • (Q i k).ξ j))
    (hcutoff : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).cutoff ((c i (k,j)).e x) =
        supportedCellCutoff (A.supportedPlaneWeight i) hh (hcover i) k.val x / w i k j)
    (hform : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).form ((c i (k,j)).e x) = (Q i k).Q j)
    (hsupport : ∀ i k j, tsupport (supportedCellCutoff
      (A.supportedPlaneWeight i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hsym : ∀ p v v', u p v v' = u p v' v)
    (hball : ∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) :
    inducedTensor (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u) =
      δ^2 • (u + A.tensorPlaneRestore (fun i =>
        chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u))) +
      A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 • RealModes.nonzeroPhaseSum τ
        (fun b : Σ i, ((a i) × Fin 3) => A.vectorPlaneRead k (A.finiteGlobalPhase (φ := φ) b.1 b.2))
        (fun b : Σ i, ((a i) × Fin 3) => A.vectorPlaneRead k
          (A.finiteGlobalAmplitude d hρ δ q u b.1 b.2)) x) := by
  classical
  have hleading (i : A.centers) :
      chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) = A.tensorPlaneEncode u i := by
    have hi := charted_grid_partition_leading (A.supportedPlaneWeight i) hh (hcover i)
      (fun k j => d i (k,j)) hρ (Q i) (w i) (hw i) (hphase i) (hcutoff i)
      (hform i) (hsupport i) (A.tensorPlaneRead_smooth i hu) (hball i)
    rw [hi]
    funext x
    exact (A.tensorPlaneEncode_weight i u x).symm
  have he : (fun i => chartedFamilyLeading (d i) hρ (A.tensorPlaneRead i u) +
      chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u)) =
      A.tensorPlaneEncode u + (fun i => chartedFamilyMean (d i) hρ δ q (A.tensorPlaneRead i u)) := by
    funext i
    rw [hleading]
    rfl
  rw [A.finite_atlas_free_metric d hρ hδ hτ q u hK,he,
    A.tensorPlaneRestore_add,A.tensorPlaneRestore_encode u hsym]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean PhaseGeometry
open PhaseGrid (Index coverRegion supportedCellCutoff)
local instance gridFreeMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance gridFreeMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance gridFreeMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance gridFreeMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance gridFreeMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance gridFreeMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
local instance {a : A.centers → Finset Index} : DecidableEq (Σ i, ((a i) × Fin 3)) :=
  Classical.decEq _
theorem grid_free_mean_identity
    {a : A.centers → Finset Index} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
      coverRegion (a i) h)
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ((a i) × Fin 3) → Base → ℝ}
    {K : ∀ i, ((a i) × Fin 3) → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : ∀ i, (a i) → PhaseBasis) (w : ∀ i, (a i) → Fin 3 → ℝ)
    (hw : ∀ i k j, w i k j ≠ 0)
    (hphase : ∀ i k j, coordinatePhase (φ i (k,j)) = phaseLinear (w i k j • (Q i k).ξ j))
    (hcutoff : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).cutoff ((c i (k,j)).e x) =
        supportedCellCutoff (A.supportedPlaneWeight i) hh (hcover i) k.val x / w i k j)
    (hform : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).form ((c i (k,j)).e x) = (Q i k).Q j)
    (hsupport : ∀ i k j, tsupport (supportedCellCutoff
      (A.supportedPlaneWeight i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hsym : ∀ p v v', u p v v' = u p v' v)
    (hball : ∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) :
    A.finiteAtlasFreeMean d hρ δ q u =
      δ^2 • (u+A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q) u) := by
  have hg := A.grid_atlas_free_metric hh hcover d hρ Q w hw hphase hcutoff hform
    hsupport hK u hu hsym hball hδ hτ q
  have hs := A.finite_atlas_metric_split d hρ hδ hτ q u hK
  change inducedTensor (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u) =
    δ^2 • (u+A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q) u) +
      A.finiteAtlasNonzero d hρ δ q u at hg
  exact add_right_cancel (hs.symm.trans hg)
theorem grid_free_mean_residual
    {a : A.centers → Finset Index} {h : ℝ} (hh : 0 < h)
    (hcover : ∀ i, (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) ⊆
      coverRegion (a i) h)
    {n : A.centers → ℕ} {P : ∀ i, Fin 3 → Fin (n i) → Expression}
    {G : A.centers → Base → JetPolynomial.Space} {hG : ∀ i, ContDiff ℝ ∞ (G i)}
    {φ : ∀ i, ((a i) × Fin 3) → Base → ℝ}
    {K : ∀ i, ((a i) × Fin 3) → TopologicalSpace.Compacts Base}
    {τ : ℝ} {s : ℝ≥0}
    {c : ∀ i j, PolynomialSolveData (P i) 0 (G i) (hG i) (φ i j) (K i j) τ s}
    {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)) (hρ : 0 < ρ)
    (Q : ∀ i, (a i) → PhaseBasis) (w : ∀ i, (a i) → Fin 3 → ℝ)
    (hw : ∀ i k j, w i k j ≠ 0)
    (hphase : ∀ i k j, coordinatePhase (φ i (k,j)) = phaseLinear (w i k j • (Q i k).ξ j))
    (hcutoff : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).cutoff ((c i (k,j)).e x) =
        supportedCellCutoff (A.supportedPlaneWeight i) hh (hcover i) k.val x / w i k j)
    (hform : ∀ i k j x, x ∈ (c i (k,j)).e.source →
      (d i (k,j)).form ((c i (k,j)).e x) = (Q i k).Q j)
    (hsupport : ∀ i k j, tsupport (supportedCellCutoff
      (A.supportedPlaneWeight i) hh (hcover i) k.val) ⊆ (c i (k,j)).e.source)
    (hK : ∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (u : ∀ x : M, CovariantTwoTensor x)
    (hu : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (u x)))
    (hsym : ∀ p v v', u p v v' = u p v' v)
    (hball : ∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u))
    {δ : ℝ} (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ)
    (f : ∀ x : M, CovariantTwoTensor x)
    (hf : ContMDiff planeModel (planeModel.prod 𝓘(ℝ,TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (f x)))
    {m : ℕ} {C : ℝ} (hτpos : 0 < τ) (hτs : τ ≤ s)
    (hres : A.TensorWeightedBound s m C
      (u+A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q) u-f)) :
    A.TensorWeightedBound τ m (δ^2*C) (A.finiteAtlasFreeMean d hρ δ q u-δ^2 • f) := by
  have hmean := A.grid_free_mean_identity hh hcover d hρ Q w hw hphase hcutoff hform
    hsupport hK u hu hsym hball hδ hτ q
  have hμ := A.tensorPlaneRestore_smooth
    (fun i => chartedFamilyMean_smooth (d i) hρ δ q (A.tensorPlaneRead i u))
  have hr := (hu.add_section hμ).sub_section hf
  have hb : A.TensorWeightedBound τ m C
      (u+A.atlasMean (fun i => chartedFamilyMean (d i) hρ δ q) u-f) :=
    fun i => (hres i).shrink_scale hτpos.le hτs
  have hh := A.tensorWeightedBound_const_smul hr hb (δ^2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  rw [hmean,← smul_sub]
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem polynomial_charted_free_bounds (q m : ℕ) :
    ∃ p : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ {τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {s : ℝ≥0}
      {c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s}
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference),
      (∀ j, c.D j = 0) → ∀ hρ : 0 < ρ,
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      d.budgets.inv (m+q+1) ≤ B → d.budgets.forms (m+q+1) ≤ B →
      d.budgets.psi (m+q+1) ≤ B →
      ∀ N : ℕ → ℝ, (∀ j, 0 ≤ N j) → d.budgets.normal (m+q+1) ≤ N (m+q+1) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ f : SmallModes.Base → Tensor,
      ContDiff ℝ ∞ f → InTrialBall univ reference r f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+q+1) B f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        (metricFreeSizeBudget c.C c.J N q m*(A*B^p)*(δ*τ))
        (d.displacement hρ δ q f) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        ((τ/s)^(q+1)*metricFreeResidualBudget c.C c.J N q m*(A*B^p)*(δ*τ))
        (coordinateFullLinearized emptyMetricPolynomial 0 G (d.displacement hρ δ q f)) := by
  obtain ⟨p,A,hA,hamp⟩ := polynomial_trial_amplitude_bounds (m+q+1)
  refine ⟨p,A,hA,?_⟩
  intro τ G hG φ K s c r ρ R reference d hD hρ hτ hs hτs hs1 B hB hρB hi hf hp N hN hn δ hδ f hfs hfb hbf
  have hz : WeightedBound c.e.source s (m+q+1) 0 (f-f) := by
    apply (weightedBound_zero c.e.source s (m+q+1) (F := Tensor)).congr
    intro x _
    exact sub_self (f x)
  have hball : InTrialBall c.e.source reference r f := fun x _ => hfb x (mem_univ x)
  have ha := (hamp d hρ hs hs1 B hB hρB hi hf hp f f 0 le_rfl hfs.contDiffOn hfs.contDiffOn
    hball hball (hbf.restrict_open c.e.open_source) (hbf.restrict_open c.e.open_source) hz).1
  have hj : PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m = m+q+1 := by
    simp only [PolynomialSolveData.inputOrder,tensorOrder_emptyMetricPolynomial,Nat.zero_add,Nat.mul_one]
    omega
  have ha' : supportedWeightedSeminorm c.chartCompact s
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (d.amplitude hρ f) ≤ A*B^p := by
    simpa only [hj] using ha
  have hn' : WeightedBound c.e.target s
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (N (m+q+1)) (freeNormal c.realMap) := by
    rw [hj]
    exact (d.budgets.normal_bound (m+q+1)).mono_const hn
  have hAp : 0 ≤ A*B^p := mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hB) _)
  have hsmall : τ/s + (0 : ℝ)/τ^tensorLoss emptyMetricPolynomial ≤ 1 := by
    simp only [zero_div,add_zero]
    exact (div_le_one₀ hs).mpr hτs
  have hsize := c.freeDisplacement_bound hδ hτ hs hτs hs1 le_rfl hsmall q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  have hres := c.freeDisplacement_residual_bound hδ hτ hs hτs hs1 le_rfl q m
    hAp (hN _) hn' (d.amplitude hρ f) ha'
  rw [c.metric_freeSizeFactor_eq hD N q m] at hsize
  rw [c.metric_freeResidualFactor_eq hD N q m] at hres
  exact ⟨hsize,by simpa only [zero_div,add_zero,ChartedMeanData.displacement] using hres⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem polynomial_charted_free_family (q m : ℕ) :
    ∃ p : ℕ, ∃ A : ℝ, 1 ≤ A ∧
    ∀ {ι : Type*} [Fintype ι] {τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : ι → Base → ℝ} {K : ι → Compacts Base} {s : ℝ≥0}
      {c : ∀ i, PolynomialSolveData emptyMetricPolynomial 0 G hG (φ i) (K i) τ s}
      {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference),
      ∀ C J : ℕ → ℝ, (∀ i, (c i).C = C ∧ (c i).J = J ∧ ∀ j, (c i).D j = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      (∀ i, (d i).budgets.inv (m+q+1) ≤ B ∧ (d i).budgets.forms (m+q+1) ≤ B ∧
        (d i).budgets.psi (m+q+1) ≤ B) →
      ∀ N : ℕ → ℝ, (∀ j, 0 ≤ N j) →
      (∀ i, (d i).budgets.normal (m+q+1) ≤ N (m+q+1)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ f : SmallModes.Base → Tensor,
      ContDiff ℝ ∞ f → InTrialBall univ reference r f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+q+1) B f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        ((Fintype.card ι : ℝ)*metricFreeSizeBudget C J N q m*(A*B^p)*(δ*τ))
        (chartedFreeSum d hρ δ q f) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
        ((Fintype.card ι : ℝ)*(τ/s)^(q+1)*metricFreeResidualBudget C J N q m*(A*B^p)*(δ*τ))
        (coordinateFullLinearized emptyMetricPolynomial 0 G (chartedFreeSum d hρ δ q f)) := by
  classical
  obtain ⟨p,A,hA,hfree⟩ := polynomial_charted_free_bounds q m
  refine ⟨p,A,hA,?_⟩
  intro ι _ τ G hG φ K s c r ρ R reference d C J hc hρ hτ hs hτs hs1 B hB hρB hb N hN hn δ hδ f hfs hfb hbf
  have hi (i : ι) := hfree (d i) (hc i).2.2 hρ hτ hs hτs hs1 B hB hρB
    (hb i).1 (hb i).2.1 (hb i).2.2 N hN (hn i) δ hδ f hfs hfb hbf
  have hsize (i : ι) : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
      (metricFreeSizeBudget C J N q m*(A*B^p)*(δ*τ)) ((d i).displacement hρ δ q f) := by
    simpa only [(hc i).1,(hc i).2.1] using (hi i).1
  have hres (i : ι) : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
      ((τ/s)^(q+1)*metricFreeResidualBudget C J N q m*(A*B^p)*(δ*τ))
      (coordinateFullLinearized emptyMetricPolynomial 0 G ((d i).displacement hρ δ q f)) := by
    simpa only [(hc i).1,(hc i).2.1] using (hi i).2
  rw [chartedFreeSum_eq]
  constructor
  · have hh := WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun _ : ι => metricFreeSizeBudget C J N q m*(A*B^p)*(δ*τ))
      (fun i => (d i).displacement hρ δ q f)
      (fun i _ => ((d i).displacement_smooth_support hρ δ q f).1.contDiffOn)
      (fun i _ => hsize i)
    convert hh using 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · rw [coordinateFullLinearized_sum emptyMetricPolynomial 0 G Finset.univ _
      (fun i => ((d i).displacement_smooth_support hρ δ q f).1)]
    have hh := WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun _ : ι => (τ/s)^(q+1)*metricFreeResidualBudget C J N q m*(A*B^p)*(δ*τ))
      (fun i => coordinateFullLinearized emptyMetricPolynomial 0 G ((d i).displacement hρ δ q f))
      (fun i _ => (coordinateFullLinearized_smooth (c i).openO (c i).openU emptyMetricPolynomial
        (c i).smoothP hG (c i).mapsG (K i) (c i).supportU
        ((d i).displacement_smooth_support hρ δ q f).1
        ((d i).displacement_smooth_support hρ δ q f).2 0).contDiffOn)
      (fun i _ => hres i)
    convert hh using 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance polynomialAtlasFreeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialAtlasFreeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialAtlasFreeDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialAtlasFreeDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialAtlasFreeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialAtlasFreeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_finite_atlas_free (q m : ℕ) :
    ∃ (p : ℕ) (E Dv Dt : ℝ), 1 ≤ E ∧ 0 ≤ Dv ∧ 0 ≤ Dt ∧
    ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)], ∀ n : ℕ,
      (∀ i, Fintype.card (ι i) ≤ n) →
    ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
        (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s}
      {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      ∀ C J : ℕ → ℝ,
      (∀ i j, (c i j).C = C ∧ (c i j).J = J ∧ ∀ k, (c i j).D k = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ B : ℝ, 1 ≤ B → ρ⁻¹ ≤ B →
      (∀ i j, (d i j).budgets.inv (m+q+1) ≤ B ∧ (d i j).budgets.forms (m+q+1) ≤ B ∧
        (d i j).budgets.psi (m+q+1) ≤ B) →
      ∀ N : ℕ → ℝ, (∀ k, 0 ≤ N k) →
      (∀ i j, (d i j).budgets.normal (m+q+1) ≤ N (m+q+1)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i, WeightedEstimates.WeightedBound univ s (m+q+1) B (A.tensorPlaneRead i u)) →
      A.WeightedBound τ m
        (Dv*(n : ℝ)*max 1 (metricFreeSizeBudget C J N q m)*(E*B^p)*(δ*τ))
        (A.finiteAtlasFreeOscillation d hρ δ q u) ∧
      A.TensorWeightedBound τ m
        (Dt*(n : ℝ)*(τ/s)^(q+1)*max 1 (metricFreeResidualBudget C J N q m)*(E*B^p)*(δ*τ))
        (linearMetricTensor F (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u)) := by
  classical
  obtain ⟨p,E,hE,hfree⟩ := polynomial_charted_free_family q m
  obtain ⟨Dv,hDv,hv⟩ := A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  obtain ⟨Dt,hDt,ht⟩ := A.tensorPlaneRestore_bound m
  refine ⟨p,E,Dv,Dt,hE,hDv,hDt,?_⟩
  intro ι _ n hn F hF φ K τ s c r ρ R reference d C J hc hρ hτ hs hτs hs1 hK B hB hρB hb N hN hnormal δ hδ u hu hball hbu
  let f := fun i => chartedFreeSum (d i) hρ δ q (A.tensorPlaneRead i u)
  have hf (i) : ContDiff ℝ ∞ (f i) := (chartedFreeSum_smooth_support (d i) hρ δ q _).1
  have hsp (i) : tsupport (f i) ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((chartedFreeSum_smooth_support (d i) hρ δ q _).2 hx)
    exact hK i j hj
  have hi (i) := hfree (d i) C J (hc i) hρ hτ hs hτs hs1 B hB hρB (hb i) N hN (hnormal i)
    δ hδ (A.tensorPlaneRead i u) (A.tensorPlaneRead_smooth i hu) (hball i) (hbu i)
  have hn' (i) : (Fintype.card (ι i) : ℝ) ≤ n := Nat.cast_le.mpr (hn i)
  have hEB : 0 ≤ E*B^p := mul_nonneg (zero_le_one.trans hE) (pow_nonneg (zero_le_one.trans hB) _)
  have hdt : 0 ≤ δ*τ := mul_nonneg hδ hτ.le
  have hη : 0 ≤ (τ/s)^(q+1) := pow_nonneg (div_nonneg hτ.le hs.le) _
  have hsize (i) : WeightedEstimates.WeightedBound univ τ m
      ((n : ℝ)*max 1 (metricFreeSizeBudget C J N q m)*(E*B^p)*(δ*τ)) (f i) := by
    apply (hi i).1.mono_const
    apply mul_le_mul_of_nonneg_right _ hdt
    apply mul_le_mul_of_nonneg_right _ hEB
    calc
      _ ≤ (Fintype.card (ι i) : ℝ)*max 1 (metricFreeSizeBudget C J N q m) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hn' i) (zero_le_one.trans (le_max_left _ _))
  have hres (i) : WeightedEstimates.WeightedBound univ τ m
      ((n : ℝ)*(τ/s)^(q+1)*max 1 (metricFreeResidualBudget C J N q m)*(E*B^p)*(δ*τ))
      (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (f i)) := by
    have hh := (hi i).2
    simp only [coordinateFullLinearized_unperturbed,A.jetChartMap_plane] at hh
    apply hh.mono_const
    apply mul_le_mul_of_nonneg_right _ hdt
    apply mul_le_mul_of_nonneg_right _ hEB
    calc
      _ ≤ (Fintype.card (ι i) : ℝ)*(τ/s)^(q+1)*max 1 (metricFreeResidualBudget C J N q m) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (Nat.cast_nonneg _) hη)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hn' i) hη)
        (zero_le_one.trans (le_max_left _ _))
  rw [A.finiteAtlasFreeOscillation_eq_restore d hρ δ q u hK]
  constructor
  · have hh := hv f τ ((n : ℝ)*max 1 (metricFreeSizeBudget C J N q m)*(E*B^p)*(δ*τ))
      hτ (hτs.trans hs1) (by positivity) hf hsize
    convert hh using 1
    ring
  · rw [A.euclidean_vectorPlaneRestore_linearized hF f hf hsp]
    have hh := ht _ τ ((n : ℝ)*(τ/s)^(q+1)*max 1 (metricFreeResidualBudget C J N q m)*(E*B^p)*(δ*τ))
      hτ (hτs.trans hs1) (by positivity)
      (fun i => contDiffOn_univ.mp (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
        (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn (hf i).contDiffOn)) hres
    convert hh using 1
    ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean RealModes
local instance polynomialFreeProfileFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance polynomialFreeProfileFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance polynomialFreeProfileDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance polynomialFreeProfileDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance polynomialFreeProfileSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance polynomialFreeProfileSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem polynomial_atlas_free_profile (q : ℕ) (C J N B : ℕ → ℝ → ℝ)
    (hC : ∀ m, HasPolynomialBound (C m)) (hJ : ∀ m, HasPolynomialBound (J m))
    (hN : ∀ m, HasPolynomialBound (N m)) (hB : ∀ m, HasPolynomialBound (B m))
    (hC1 : ∀ m x, 1 ≤ x → 1 ≤ C m x) (hB1 : ∀ m x, 1 ≤ x → 1 ≤ B m x) :
    ∃ α β : ℕ → ℝ → ℝ, (∀ m, HasPolynomialBound (α m)) ∧
      (∀ m, HasPolynomialBound (β m)) ∧
    ∀ x : ℝ, 1 ≤ x → ∀ {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
      (n : ℕ), (∀ i, Fintype.card (ι i) ≤ n) →
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
      {φ : ∀ i, ι i → Base → ℝ} {K : ∀ i, ι i → TopologicalSpace.Compacts Base}
      {τ : ℝ} {s : ℝ≥0}
      {c : ∀ i j, PolynomialSolveData emptyMetricPolynomial 0
        (A.jetChartMap i F) (A.jetChartMap_smooth i hF) (φ i j) (K i j) τ s}
      {r : A.centers → ℝ} {ρ R : ℝ} {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i j, ChartedMeanData (c i j) (r i) ρ R (reference i)),
      (∀ i j, (c i j).C = (fun m => C m x) ∧
        (c i j).J = (fun m => J m x) ∧ ∀ m, (c i j).D m = 0) →
      ∀ hρ : 0 < ρ, 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i j, (modeSupport (K i j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      (∀ m, ρ⁻¹ ≤ B m x) →
      (∀ i j m, (d i j).budgets.inv m ≤ B m x ∧ (d i j).budgets.forms m ≤ B m x ∧
        (d i j).budgets.psi m ≤ B m x ∧ (d i j).budgets.normal m ≤ N m x) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ y : M, CovariantTwoTensor y,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun y => TotalSpace.mk' TensorFiber y (u y)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      (∀ i m, WeightedEstimates.WeightedBound univ s m (B m x) (A.tensorPlaneRead i u)) →
      ∀ m, A.WeightedBound τ m (α m x*(n : ℝ)*(δ*τ))
          (A.finiteAtlasFreeOscillation d hρ δ q u) ∧
        A.TensorWeightedBound τ m ((τ/s)^(q+1)*(β m x*(n : ℝ)*(δ*τ)))
          (linearMetricTensor F (spaceCoordinates.symm ∘ A.finiteAtlasFreeOscillation d hρ δ q u)) := by
  classical
  choose p E Dv Dt hE hDv hDt hfree using fun m => A.polynomial_finite_atlas_free q m
  let α := fun m x => Dv m*max 1 (metricFreeSizeBudget (fun j => C j x) (fun j => J j x)
    (fun j => N j x) q m)*(E m*(B (m+q+1) x)^(p m))
  let β := fun m x => Dt m*max 1 (metricFreeResidualBudget (fun j => C j x) (fun j => J j x)
    (fun j => N j x) q m)*(E m*(B (m+q+1) x)^(p m))
  have hα (m : ℕ) : HasPolynomialBound (α m) :=
    ((polynomialBound_const (hDv m)).mul
      ((polynomialBound_const zero_le_one).max
        (metricFreeSizeBudget_polynomial C J N hC hJ hN hC1 q m))).mul
          ((polynomialBound_const (zero_le_one.trans (hE m))).mul ((hB (m+q+1)).pow (p m)))
  have hβ (m : ℕ) : HasPolynomialBound (β m) :=
    ((polynomialBound_const (hDt m)).mul
      ((polynomialBound_const zero_le_one).max
        (metricFreeResidualBudget_polynomial C J N hC hJ hN hC1 q m))).mul
          ((polynomialBound_const (zero_le_one.trans (hE m))).mul ((hB (m+q+1)).pow (p m)))
  refine ⟨α,β,hα,hβ,?_⟩
  intro x hx ι _ n hn F hF φ K τ s c r ρ R reference d hc hρ hτ hs hτs hs1 hK hρB hb
    δ hδ u hu hball hbu m
  have hN0 (l : ℕ) : 0 ≤ N l x := by
    obtain ⟨_,_,_,hh⟩ := hN l
    exact (hh x hx).1
  have hh := hfree m n hn F hF d (fun l => C l x) (fun l => J l x) hc hρ hτ hs hτs hs1
    hK (B (m+q+1) x) (hB1 _ x hx) (hρB _)
    (fun i j => ⟨(hb i j _).1,(hb i j _).2.1,(hb i j _).2.2.1⟩)
    (fun l => N l x) hN0 (fun i j => (hb i j _).2.2.2)
    δ hδ u hu hball (fun i => hbu i _)
  constructor
  · convert hh.1 using 1
    dsimp [α]
    ring
  · convert hh.2 using 1
    dsimp [β]
    ring
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open RealModes FiniteMean WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem finite_mean_polynomial_threshold (L : ℕ) (p : ℕ → ℕ) (C : ℕ → ℝ)
    (G H : ℕ → ℝ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (hG : ∀ m, HasPolynomialBound (G m)) (hH : ∀ m, HasPolynomialBound (H m)) (n : ℕ) :
    ∃ d : ℕ, ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, 1 ≤ x →
    ∀ {U : Set E}, UniqueDiffOn ℝ U → ∀ {s : ℝ}, 0 ≤ s →
    ∀ {reference f : E → F} {r0 r1 : ℝ}, r0 < r1 →
    ∀ {T : ℝ → (E → F) → E → F},
      MeanBounds U s reference r1 L T
        (polynomialMeanProfile p C (fun m => G m x))
        (polynomialMeanProfile p C (fun m => G m x)) →
      (∀ m, 1 ≤ H m x) → ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, ‖f y-reference y‖ ≤ r0) →
      (∀ m, WeightedBound U s m (H m x) f) →
      0 < min 1 ((r1-r0)/(2*(A*x^d))) ∧
      ∀ η : ℝ, 0 < η → η ≤ min 1 ((r1-r0)/(2*(A*x^d))) →
      ∀ j ≤ n, ContDiffOn ℝ ∞ (trial f T η j) U ∧
        InTrialBall U reference r1 (trial f T η j) ∧
        (∀ m, WeightedBound U s m (polynomialMeanSize L p C G H j m x) (trial f T η j)) ∧
        (∀ m, WeightedBound U s m (polynomialMeanDifference L p C G H j m x*η^(j+1))
          (trial f T η j+T η (trial f T η j)-f)) := by
  obtain ⟨d,A,hA,hvalue⟩ := polynomialMean_threshold_budget L p C G H hC hG hH n
  refine ⟨d,A,hA,?_⟩
  intro x hx U hU s hs reference f r0 r1 hgap T hT hH1 hf hnear hnorm
  exact finite_substitution_with_threshold hU hs hgap hT hH1 hf hnear hnorm n
    (mul_pos (zero_lt_one.trans_le hA) (pow_pos (zero_lt_one.trans_le hx) d)) (hvalue x hx)
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.FiniteMean
open WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma MeanBounds.mono_majorants {U : Set E} {s r : ℝ} {reference : E → F}
    {L : ℕ} {T : ℝ → (E → F) → E → F} {B K B' K' : ℕ → ℝ → ℝ}
    (h : MeanBounds U s reference r L T B K)
    (hB : ∀ m C, 1 ≤ C → B m C ≤ B' m C)
    (hK : ∀ m C, 1 ≤ C → K m C ≤ K' m C) :
    MeanBounds U s reference r L T B' K' := by
  refine ⟨fun m C hC => (h.B_pos m C hC).trans (hB m C hC),
    fun m C hC => (h.K_pos m C hC).trans (hK m C hC), h.smooth, ?_, ?_⟩
  · intro η hη hη1 m C f hC hf hb hnorm
    exact (h.value η hη hη1 m C f hC hf hb hnorm).mono_const
      (mul_le_mul_of_nonneg_left (hB m C hC) hη.le)
  · intro η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd
    exact (h.difference η hη hη1 m C D f g hC hD hf hg hbf hbg hnf hng hnd).mono_const
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hK m C hC) hη.le) hD)
end ClosedSurfaceR4.FiniteMean
namespace ClosedSurfaceR4.PhaseMean
open WeightedEstimates FiniteMean
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma polynomialMeanProfile_sum_bound {ι : Type*} (a : Finset ι)
    (p : ℕ → ℕ) (C G : ℕ → ℝ) (m : ℕ) (A : ℝ)
    (hC : 0 ≤ C m) (hG : 1 ≤ G m) (ha : (a.card : ℝ) ≤ G m) :
    1 + ∑ _i ∈ a, polynomialMeanProfile p C G m A ≤
      polynomialMeanProfile (fun m => p m+1) (fun m => 1+C m) G m A := by
  classical
  let u := G m+max 1 A
  have hu : 1 ≤ u := hG.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hau : (a.card : ℝ) ≤ u := ha.trans
    (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 A)))
  have hp : 0 ≤ C m*u^(p m) := mul_nonneg hC (pow_nonneg (zero_le_one.trans hu) _)
  have hone : 1 ≤ u^(p m+1) := one_le_pow₀ hu
  simp only [polynomialMeanProfile, Finset.sum_const, nsmul_eq_mul]
  change 1+(a.card : ℝ)*(C m*u^(p m)) ≤ (1+C m)*u^(p m+1)
  calc
    _ ≤ 1+u*(C m*u^(p m)) := by linarith [mul_le_mul_of_nonneg_right hau hp]
    _ = 1+C m*u^(p m+1) := by rw [pow_succ]; ring
    _ ≤ u^(p m+1)+C m*u^(p m+1) := by linarith
    _ = _ := by ring
theorem polynomial_finite_mean_family {ι : Type*} {U : Set E}
    (hU : UniqueDiffOn ℝ U) {s : ℝ} (hs : 0 ≤ s)
    {reference : E → F} {r : ℝ} {L : ℕ} (a : Finset ι)
    (T : ι → ℝ → (E → F) → E → F) (p : ℕ → ℕ) (C G : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (hG : ∀ m, 1 ≤ G m)
    (ha : ∀ m, (a.card : ℝ) ≤ G m)
    (hT : ∀ i ∈ a, MeanBounds U s reference r L (T i)
      (polynomialMeanProfile p C G) (polynomialMeanProfile p C G)) :
    MeanBounds U s reference r L (fun η f x => ∑ i ∈ a, T i η f x)
      (polynomialMeanProfile (fun m => p m+1) (fun m => 1+C m) G)
      (polynomialMeanProfile (fun m => p m+1) (fun m => 1+C m) G) := by
  apply (MeanBounds.finset_sum hU hs a T (fun _ => polynomialMeanProfile p C G)
    (fun _ => polynomialMeanProfile p C G) hT).mono_majorants
  · intro m A _
    exact polynomialMeanProfile_sum_bound a p C G m A (hC m) (hG m) (ha m)
  · intro m A _
    exact polynomialMeanProfile_sum_bound a p C G m A (hC m) (hG m) (ha m)
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
namespace ClosedSurfaceR4.PhaseMean
open RealModes
public def transportedMeanGeometry (L : ℕ) (G D E : ℕ → ℝ) (m : ℕ) : ℝ :=
  1+G m+D (m+L)+E m
lemma polynomialMeanProfile_transport_bound (p : ℕ) {C G D E A : ℝ}
    (hC : 0 ≤ C) (hG : 1 ≤ G) (hD : 1 ≤ D) (hE : 0 ≤ E) (hA : 1 ≤ A) :
    max 1 (E*(C*(G+max 1 (D*A))^p)*D) ≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2) := by
  let u := 1+G+D+E+max 1 A
  have hG0 : 0 ≤ G := zero_le_one.trans hG
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hDA : 1 ≤ D*A := one_le_mul_of_one_le_of_one_le hD hA
  have hu : 1 ≤ u := by dsimp [u]; rw [max_eq_right hA]; linarith
  have hGD : G+D ≤ u := by dsimp [u]; rw [max_eq_right hA]; linarith
  have hDu : D ≤ u := by dsimp [u]; rw [max_eq_right hA]; linarith
  have hEu : E ≤ u := by dsimp [u]; rw [max_eq_right hA]; linarith
  have hAu : A ≤ u := by dsimp [u]; rw [max_eq_right hA]; linarith
  have hbase : G+max 1 (D*A) ≤ u^2 := by
    rw [max_eq_right hDA]
    calc
      G+D*A ≤ (G+D)*A := by nlinarith
      _ ≤ u*u := mul_le_mul hGD hAu hA0 (zero_le_one.trans hu)
      _ = u^2 := by ring
  have hp : (G+max 1 (D*A))^p ≤ (u^2)^p :=
    pow_le_pow_left₀ (by positivity) hbase p
  have hED : E*D ≤ u^2 := by
    simpa only [pow_two] using mul_le_mul hEu hDu hD0 (zero_le_one.trans hu)
  have hb : E*(C*(G+max 1 (D*A))^p)*D ≤ C*u^(2*p+2) := by
    calc
      _ = C*(E*D)*(G+max 1 (D*A))^p := by ring
      _ ≤ C*(u^2)*(u^2)^p := mul_le_mul
        (mul_le_mul_of_nonneg_left hED hC) hp (by positivity) (by positivity)
      _ = C*u^(2*p+2) := by rw [← pow_mul, mul_assoc, ← pow_add, Nat.add_comm 2 (2*p)]
  have hone : 1 ≤ u^(2*p+2) := one_le_pow₀ hu
  apply max_le
  · nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)]
  · exact hb.trans (by nlinarith [pow_nonneg (zero_le_one.trans hu) (2*p+2)])
lemma polynomialMeanProfile_value_transport_bound (p : ℕ) {C G D E A : ℝ}
    (hC : 0 ≤ C) (hG : 1 ≤ G) (hD : 1 ≤ D) (hE : 0 ≤ E) (hA : 1 ≤ A) :
    max 1 (E*(C*(G+max 1 (D*A))^p)) ≤
      (1+C)*(1+G+D+E+max 1 A)^(2*p+2) := by
  have h : E*(C*(G+max 1 (D*A))^p) ≤ E*(C*(G+max 1 (D*A))^p)*D := by
    exact le_mul_of_one_le_right (by positivity) hD
  exact (max_le_max_left 1 h).trans
    (polynomialMeanProfile_transport_bound p hC hG hD hE hA)
lemma transportedMeanGeometry_growth (L : ℕ) (G D E : ℕ → ℝ → ℝ)
    (hG : ∀ m, HasPolynomialBound (G m)) (hD : ∀ m, HasPolynomialBound (D m))
    (hE : ∀ m, HasPolynomialBound (E m)) (m : ℕ) :
    HasPolynomialBound (fun x => transportedMeanGeometry L
      (fun r => G r x) (fun r => D r x) (fun r => E r x) m) :=
  (((polynomialBound_const zero_le_one).add (hG m)).add (hD (m+L))).add (hE m)
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
local instance explicitAtlasMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance explicitAtlasMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance explicitAtlasMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance explicitAtlasMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance explicitAtlasMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance explicitAtlasMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlasMean_majorants_explicit
    (reference : ∀ x : M, CovariantTwoTensor x)
    (href : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun x => TotalSpace.mk' TensorFiber x (reference x)))
    (L : ℕ) (B K : ℕ → ℝ → ℝ)
    (hB : ∀ m C, 1 ≤ C → 1 ≤ B m C) (hK : ∀ m C, 1 ≤ C → 1 ≤ K m C)
    (D E : ℕ → ℝ) (hD : ∀ m, 1 ≤ D m) (hE : ∀ m, 0 ≤ E m)
    (hd : ∀ m (i : A.centers) (f : Base → A.centers → TensorFiber) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContDiff ℝ ∞ f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C f →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (D m*C) (A.tensorPlaneRead i (A.tensorDecode f)))
    (he : ∀ m (f : A.centers → SmallModes.Base → Tensor) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (f i)) →
      A.TensorWeightedBound s m (E m*C) (A.tensorPlaneRestore f)) :
    ∀ r : ℝ, 0 ≤ r →
      (∀ f : Base → A.centers → TensorFiber, ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorEncode reference) r f → ∀ i : A.centers,
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r)
          (A.tensorPlaneRead i (A.tensorDecode f))) ∧ ∃ β κ : ℕ → ℝ → ℝ,
      β = (fun m C => max 1 (E m * B m (D (m+L)*C))) ∧
      κ = (fun m C => max 1 (E m * K m (D (m+L)*C) * D (m+L))) ∧
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ η : ℝ, 0 < η →
      ∀ μ : A.centers → (SmallModes.Base → Tensor) → SmallModes.Base → Tensor,
      (∀ i f, ContDiff ℝ ∞ f → InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ContDiff ℝ ∞ (μ i f)) →
      (∀ i m C f, 1 ≤ C → ContDiff ℝ ∞ f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (η * B m C) (μ i f)) →
      (∀ i m C D f g, 1 ≤ C → 0 ≤ D → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) f →
        InTrialBall univ (A.tensorPlaneRead i reference) (A.tensorReadBallConstant*r) g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C f → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) C g →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+L) D (f-g) →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (K m C * η * D) (μ i f - μ i g)) →
      MeanBounds univ s (A.tensorEncode reference) r L
        (rescaledMean η (A.tensorMeanOperator (A.atlasMean μ))) β κ := by
  classical
  have hball := A.tensorReadBallConstant_ball
  intro r hr
  let β : ℕ → ℝ → ℝ := fun m C => max 1 (E m * B m (D (m+L)*C))
  let κ : ℕ → ℝ → ℝ := fun m C => max 1 (E m * K m (D (m+L)*C) * D (m+L))
  refine ⟨(fun f hf hb i => hball reference href f r hr hf hb i),β,κ,rfl,rfl,?_⟩
  intro s hs hs1 η hη μ hsm hv hdiff
  have hb0 (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f)
      (hb : InTrialBall univ (A.tensorEncode reference) r f) (i : A.centers) :=
    hball reference href f r hr hf hb i
  have hf0 (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f) (i : A.centers) :=
    A.tensorPlaneRead_smooth i (A.tensorDecode_smooth hf)
  have hms (f : Base → A.centers → TensorFiber) (hf : ContDiff ℝ ∞ f)
      (hb : InTrialBall univ (A.tensorEncode reference) r f) :
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (A.atlasMean μ (A.tensorDecode f) x)) :=
    A.tensorPlaneRestore_smooth (fun i => hsm i _ (hf0 f hf i) (hb0 f hf hb i))
  apply rescaledMean_bounds uniqueDiffOn_univ hη
  · exact fun m C _ => le_max_left _ _
  · exact fun m C _ => le_max_left _ _
  · intro f hf hb
    exact (A.tensorEncode_smooth (hms f (contDiffOn_univ.mp hf) hb)).contDiffOn
  · intro m C f hC hf hb hbf
    have hfs := contDiffOn_univ.mp hf
    have hDC : 1 ≤ D (m+L)*C := one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i : A.centers) := hv i m (D (m+L)*C) _ hDC (hf0 f hfs i) (hb0 f hfs hb i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf)
    have hg := he m (fun i => μ i (A.tensorPlaneRead i (A.tensorDecode f))) s
      (η * B m (D (m+L)*C)) hs hs1 (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))
      (fun i => hsm i _ (hf0 f hfs i) (hb0 f hfs hb i)) hl
    have henc := A.tensorEncode_bound (hms f hfs hb) hs
      (mul_nonneg (hE m) (mul_nonneg hη.le (zero_le_one.trans (hB _ _ hDC)))) hg
    apply henc.mono_const
    calc
      _ = η * (E m * B m (D (m+L)*C)) := by ring
      _ ≤ η * β m C := mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le
  · intro m C D' f g hC hD' hf hg hbf hbg hbf' hbg' hfg
    have hfs := contDiffOn_univ.mp hf
    have hgs := contDiffOn_univ.mp hg
    have hDC : 1 ≤ D (m+L)*C := one_le_mul_of_one_le_of_one_le (hD _) hC
    have hl (i : A.centers) := hdiff i m (D (m+L)*C) (D (m+L)*D') _ _ hDC
      (mul_nonneg (zero_le_one.trans (hD _)) hD') (hf0 f hfs i) (hf0 g hgs i)
      (hb0 f hfs hbf i) (hb0 g hgs hbg i)
      (hd (m+L) i f s C hs hs1 (zero_le_one.trans hC) hfs hbf')
      (hd (m+L) i g s C hs hs1 (zero_le_one.trans hC) hgs hbg')
      (by rw [← A.tensorPlaneRead_decode_sub]; exact
        hd (m+L) i (f-g) s D' hs hs1 hD' (hfs.sub hgs) hfg)
    have hnon : 0 ≤ K m (D (m+L)*C) * η * (D (m+L)*D') :=
      mul_nonneg (mul_nonneg (zero_le_one.trans (hK _ _ hDC)) hη.le)
        (mul_nonneg (zero_le_one.trans (hD _)) hD')
    have hb := he m (fun i => μ i (A.tensorPlaneRead i (A.tensorDecode f)) -
      μ i (A.tensorPlaneRead i (A.tensorDecode g))) s _ hs hs1 hnon
      (fun i => (hsm i _ (hf0 f hfs i) (hb0 f hfs hbf i)).sub
        (hsm i _ (hf0 g hgs i) (hb0 g hgs hbg i))) hl
    rw [← A.atlasMean_sub μ] at hb
    have hsec := (hms f hfs hbf).sub_section (hms g hgs hbg)
    have henc := A.tensorEncode_bound hsec hs (mul_nonneg (hE m) hnon) hb
    rw [A.tensorEncode_sub] at henc
    apply henc.mono_const
    calc
      _ = (E m * K m (D (m+L)*C) * D (m+L)) * η * D' := by ring
      _ ≤ κ m C * η * D' := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη.le) hD'
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m12 : Prop := ∀ (m : ℕ), OAI.ClosedSurfaceR4.RealModes.HasPolynomialBound (OAI.ClosedSurfaceR4.SmallModes.errorConstant m)
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m12
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → OAI.SM.m6 → OAI.SM.m7 → OAI.SM.m8 → OAI.SM.m9 → OAI.SM.m10 → OAI.SM.m11 → OAI.SM.m12 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => h a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
