import OMAReductions.R_mo_78026_R1_H2_R1_H2_R1_H2_R1
/-! Apache-2.0; adapted from openai/math (25d68c07) & sphere-eversion (9c53f91e); see mo-78026.R1. -/
namespace OAI
section
noncomputable section
open Set
open scoped ContDiff Matrix
namespace ClosedSurfaceR4.SmallModes
open RealModes WeightedEstimates
public def admissibleComplexJets : Set (TwoJet 4) :=
  {J | gramDet (J 0) (J 1) ≠ 0 ∧
    normalPart (J 0) (J 1) (J 4) ⬝ᵥ normalPart (J 0) (J 1) (J 4) ≠ 0}
lemma admissibleComplexJets_domain : LowJet.Domain admissibleComplexJets := by
  refine ⟨?_,fun _ h => h.1,fun _ h => h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i : Fin 5) : ContDiffAt ℝ ∞ (fun K : TwoJet 4 => K i) J :=
    (ContinuousLinearMap.proj i : TwoJet 4 →L[ℝ] Ambient 4).contDiff.contDiffAt
  have hd := LowJet.contDiffAt_gramDet (hs 0) (hs 1)
  have hn := LowJet.contDiffAt_normalPart (hs 0) (hs 1) (hs 4) hJ.1
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((LowJet.contDiffAt_dot hn hn).continuousAt.eventually_ne hJ.2)
public def complexifyJetCLM : RealTwoJet →L[ℝ] TwoJet 4 :=
  ContinuousLinearMap.pi fun i => (complexifyCLM 4).comp (ContinuousLinearMap.proj i)
public def complexifyJetLI : RealTwoJet →ₗᵢ[ℝ] TwoJet 4 where
  toLinearMap := complexifyJetCLM.toLinearMap
  norm_map' J := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
      intro i
      exact (norm_complexify (J i)).trans_le (norm_le_pi_norm J i)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexifyJetCLM J))).mpr
      intro i
      exact (norm_complexify (J i)).symm.trans_le (norm_le_pi_norm (complexifyJetCLM J) i)
lemma complexifyJet_mem {J : RealTwoJet}
    (hD : NormalFrame.gramDet (J 0) (J 1) ≠ 0)
    (hB : realNormalPart (J 0) (J 1) (J 4) ≠ 0) :
    complexifyJetCLM J ∈ admissibleComplexJets := by
  constructor
  · change gramDet (complexify (J 0)) (complexify (J 1)) ≠ 0
    rw [complexify_gram]
    exact Complex.ofReal_ne_zero.mpr hD
  · change normalPart (complexify (J 0)) (complexify (J 1)) (complexify (J 4)) ⬝ᵥ
      normalPart (complexify (J 0)) (complexify (J 1)) (complexify (J 4)) ≠ 0
    rw [← complexify_normalPart,complexify_dot]
    exact Complex.ofReal_ne_zero.mpr ((dotProduct_self_eq_zero).not.mpr hB)
lemma twoJet_complexify {F : RField 4} (hF : ContDiff ℝ ∞ F) :
    twoJet (fun p => complexify (F p)) = complexifyJetCLM ∘ realTwoJet F := by
  have hfirst (v : Base) : coordDeriv v (fun p => complexify (F p)) =
      fun p => complexify (coordDeriv v F p) := by
    funext p
    exact coordDeriv_complexify (hF.differentiable (by simp) p) v
  have hsecond (v w : Base) : coordDeriv v (fun p => complexify (coordDeriv w F p)) =
      fun p => complexify (coordDeriv v (coordDeriv w F) p) := by
    funext p
    exact coordDeriv_complexify ((contDiff_real_coordDeriv hF w).differentiable (by simp) p) v
  funext p i
  fin_cases i
  · change coordDeriv dx (fun p => complexify (F p)) p = complexify (coordDeriv dx F p)
    exact congrFun (hfirst dx) p
  · change coordDeriv dy (fun p => complexify (F p)) p = complexify (coordDeriv dy F p)
    exact congrFun (hfirst dy) p
  · change coordDeriv dx (coordDeriv dx (fun p => complexify (F p))) p =
      complexify (coordDeriv dx (coordDeriv dx F) p)
    rw [hfirst dx]
    exact congrFun (hsecond dx dx) p
  · change coordDeriv dx (coordDeriv dy (fun p => complexify (F p))) p =
      complexify (coordDeriv dx (coordDeriv dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dx dy) p
  · change coordDeriv dy (coordDeriv dy (fun p => complexify (F p))) p =
      complexify (coordDeriv dy (coordDeriv dy F) p)
    rw [hfirst dy]
    exact congrFun (hsecond dy dy) p
theorem compact_real_reconstruction_bounds {U : Set Base} (hU : IsOpen U)
    {Ω K : Set RealTwoJet} (hΩ : RealJetDomain Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : RField 4) (s C : ℝ), 0 < s → 1 ≤ C →
      ContDiff ℝ ∞ F → MapsTo (realTwoJet F) U K →
      WeightedBound U s m C (realTwoJet F) →
      ReconstructionCoefficientBound (fun p => complexify (F p)) U s m
        ((m.factorial : ℝ) * D * C^m) := by
  have hKc : IsCompact (complexifyJetCLM '' K) := hK.image complexifyJetCLM.continuous
  have hKo : complexifyJetCLM '' K ⊆ admissibleComplexJets := by
    rintro _ ⟨J,hJ,rfl⟩
    exact complexifyJet_mem (hΩ.determinant J (hKΩ hJ)) (hΩ.good J (hKΩ hJ))
  obtain ⟨D,hD,hd⟩ := compact_reconstructionCoefficientBound hU
    admissibleComplexJets_domain hKc hKo m
  refine ⟨D,hD,?_⟩
  intro F s C hs hC hF hFK hb
  apply hd (fun p => complexify (F p)) s C hs hC (contDiff_complexify hF).contDiffOn
  · intro p hp
    rw [twoJet_complexify hF]
    exact mem_image_of_mem complexifyJetCLM (hFK hp)
  · rw [twoJet_complexify hF]
    exact weighted_linearIsometry hU.uniqueDiffOn (contDiff_realTwoJet hF).contDiffOn hb complexifyJetLI
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
public def admissibleRealJets : Set RealTwoJet :=
  {J | NormalFrame.gramDet (J 0) (J 1) ≠ 0 ∧ realNormalPart (J 0) (J 1) (J 4) ≠ 0}
lemma admissibleRealJets_domain : RealJetDomain admissibleRealJets := by
  refine ⟨?_,fun _ h => h.1,fun _ h => h.2⟩
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hs (i : Fin 5) : ContDiffAt ℝ ∞ (fun K : RealTwoJet => K i) J :=
    (ContinuousLinearMap.proj i : RealTwoJet →L[ℝ] RVec 4).contDiff.contDiffAt
  have hd : Continuous (fun K : RealTwoJet => NormalFrame.gramDet (K 0) (K 1)) := by
    unfold NormalFrame.gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((contDiffAt_realNormalPart (hs 0) (hs 1) (hs 4) hJ.1).continuousAt.eventually_ne hJ.2)
theorem compact_real_jet_neighborhood {F : RField 4} (hF : ContDiff ℝ ∞ F)
    (K : TopologicalSpace.Compacts Base)
    (hD : ∀ p ∈ (K : Set Base),
      NormalFrame.gramDet (coordDeriv dx F p) (coordDeriv dy F p) ≠ 0)
    (hB : ∀ p ∈ (K : Set Base), realSecond F p ≠ 0) :
    ∃ (ε : ℝ) (Q : Set RealTwoJet), 0 < ε ∧ IsCompact Q ∧ Q ⊆ admissibleRealJets ∧
      ∀ G : RField 4, (∀ p ∈ (K : Set Base), ‖realTwoJet G p - realTwoJet F p‖ < ε) →
        MapsTo (realTwoJet G) K Q := by
  let J := realTwoJet F '' (K : Set Base)
  have hJ : IsCompact J := K.isCompact.image (contDiff_realTwoJet hF).continuous
  have hJa : J ⊆ admissibleRealJets := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hD p hp,hB p hp⟩
  obtain ⟨ε,hε,he⟩ := hJ.exists_cthickening_subset_open admissibleRealJets_domain.isOpen hJa
  refine ⟨ε,Metric.cthickening ε J,hε,hJ.cthickening,he,?_⟩
  intro G hGF p hp
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  exact ⟨realTwoJet F p,mem_image_of_mem _ hp,by simpa only [dist_eq_norm] using hGF p hp⟩
theorem RealModeDomain.uniform_compact_reconstruction {F : RField 4}
    (hF : ContDiff ℝ ∞ F) {Ω U : Set Base} (h : RealModeDomain F Ω)
    (hU : IsOpen U) (K : TopologicalSpace.Compacts Base)
    (hUK : U ⊆ K) (hKΩ : (K : Set Base) ⊆ Ω) (m : ℕ) :
    ∃ ε D : ℝ, 0 < ε ∧ 1 ≤ D ∧ ∀ (G : RField 4) (s C : ℝ),
      ContDiff ℝ ∞ G →
      (∀ p ∈ (K : Set Base), ‖realTwoJet G p - realTwoJet F p‖ < ε) →
      0 < s → 1 ≤ C → WeightedBound U s m C (realTwoJet G) →
      ReconstructionCoefficientBound (fun p => complexify (G p)) U s m
        ((m.factorial : ℝ) * D * C^m) := by
  obtain ⟨ε,Q,hε,hQ,hQa,hclose⟩ := compact_real_jet_neighborhood hF K
    (fun p hp => h.determinant p (hKΩ hp)) (fun p hp => h.good p (hKΩ hp))
  obtain ⟨D,hD,hd⟩ := compact_real_reconstruction_bounds hU admissibleRealJets_domain hQ hQa m
  refine ⟨ε,D,hε,hD,?_⟩
  intro G s C hG hGF hs hC hb
  exact hd G s C hs hC hG (fun p hp => hclose G hGF (hUK hp)) hb
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
lemma norm_realTwoJet_le_on {U : Set Base} (hU : IsOpen U) {F : RField 4}
    (hF : ContDiff ℝ ∞ F) {C : ℝ} (hC : 0 ≤ C)
    (hb : WeightedBound U 1 2 C F) {p : Base} (hp : p ∈ U) :
    ‖realTwoJet F p‖ ≤ C := by
  have h1 (v : Base) (hv : ‖v‖ = 1) : WeightedBound U 1 1 C (coordDeriv v F) := by
    change WeightedBound U 1 1 C (fun x => fderiv ℝ F x v)
    simpa only [hv,div_one,one_mul] using hb.directional hU zero_lt_one hF.contDiffOn v
  have h2 (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ‖coordDeriv v (coordDeriv w F) p‖ ≤ C := by
    have hd := (h1 w hw).directional hU zero_lt_one (contDiff_real_coordDeriv hF w).contDiffOn v
    simpa only [coordDeriv,hv,div_one,one_mul] using hd.norm_le hp
  have hx : ‖dx‖ = 1 := by simp [dx]
  have hy : ‖dy‖ = 1 := by simp [dy]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  fin_cases i
  · exact (h1 dx hx).norm_le hp
  · exact (h1 dy hy).norm_le hp
  · exact h2 dx dx hx hx
  · exact h2 dx dy hx hy
  · exact h2 dy dy hy hy
theorem compact_twoJet_comp_bound {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (K : Compacts Base) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : RField 4), ContDiff ℝ ∞ F → ∀ C : ℝ,
      0 ≤ C → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C F →
      ∀ p ∈ (K : Set Base), ‖realTwoJet (F ∘ T) p‖ ≤ D*C := by
  obtain ⟨r,hr⟩ := K.isCompact.isBounded.subset_ball (0 : Base)
  obtain ⟨B,hB,hb⟩ := compact_local_weighted_bound Metric.isOpen_ball isOpen_univ
    (isCompact_closedBall (0 : Base) r) Metric.ball_subset_closedBall (subset_univ _)
    hT.contDiffOn 2
  let D : ℝ := ((2 : ℕ).factorial : ℝ)*B^2
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (B-1)]
  refine ⟨D,hD,?_⟩
  intro F hF C hC hFC p hp
  have hcoord (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ 2) (x : Base)
      (hx : x ∈ Metric.ball (0 : Base) r) :
      ‖iteratedFDerivWithin ℝ j T (Metric.ball (0 : Base) r) x‖ ≤ B := by
    simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl j hj x hx
  have hc := hFC.comp_coordinates Metric.isOpen_ball.uniqueDiffOn uniqueDiffOn_univ
    zero_lt_one le_rfl hB hC hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hcoord
  have hn := norm_realTwoJet_le_on Metric.isOpen_ball (hF.comp hT) (by positivity) hc (hr hp)
  simpa only [D,mul_assoc,mul_left_comm,mul_comm] using hn
end ClosedSurfaceR4.RealModes
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates
theorem GoodPhaseChart.uniform_jet_neighborhood {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (c : GoodPhaseChart F φ) :
    ∃ (ρ : ℝ) (Q : Set RealTwoJet), 0 < ρ ∧ IsCompact Q ∧ Q ⊆ admissibleRealJets ∧
      ∀ (G : RField 4), ContDiff ℝ ∞ G → ∀ C : ℝ, 0 ≤ C → C < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C (G-F) →
      MapsTo (realTwoJet (G ∘ c.chart.symm)) c.chart.target Q ∧
        RealModeDomain (G ∘ c.chart.symm) c.chart.target := by
  obtain ⟨ε,Q,hε,hQ,hQa,hclose⟩ := compact_real_jet_neighborhood (hF.comp c.smoothInverse)
    c.targetCompact (fun p hp => c.good.determinant p (c.targetInside hp))
    (fun p hp => c.good.good p (c.targetInside hp))
  obtain ⟨D,hD,hd⟩ := compact_twoJet_comp_bound c.smoothInverse c.targetCompact
  have hDp : 0 < D := zero_lt_one.trans_le hD
  refine ⟨ε/D,Q,div_pos hε hDp,hQ,hQa,?_⟩
  intro G hG C hC hCρ hb
  have hDC : D*C < ε := by
    simpa only [mul_comm] using (lt_div_iff₀ hDp).mp hCρ
  have hsmall (p : Base) (hp : p ∈ (c.targetCompact : Set Base)) :
      ‖realTwoJet (G ∘ c.chart.symm) p - realTwoJet (F ∘ c.chart.symm) p‖ < ε := by
    have hj := hd (G-F) (hG.sub hF) C hC hb p hp
    have he : (G-F) ∘ c.chart.symm = (G ∘ c.chart.symm) - (F ∘ c.chart.symm) := rfl
    rw [he,realTwoJet_sub (hG.comp c.smoothInverse) (hF.comp c.smoothInverse)] at hj
    exact hj.trans_lt hDC
  have hmaps : MapsTo (realTwoJet (G ∘ c.chart.symm)) c.chart.target Q :=
    fun p hp => hclose (G ∘ c.chart.symm) hsmall (c.targetBound hp)
  refine ⟨hmaps,c.chart.open_target,?_,?_⟩
  · intro p hp
    exact (hQa (hmaps hp)).1
  · intro p hp
    exact (hQa (hmaps hp)).2
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma prefix_directional_bound {f : SmallModes.Base → V} (hf : ContDiff ℝ ∞ f)
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hC : 0 ≤ C)
    (hb : ∀ j ≤ m+1, WeightedEstimates.WeightedBound univ 1 j (C/s^(j-1)) f)
    (v : SmallModes.Base) (hv : ‖v‖ ≤ 1) :
    WeightedEstimates.WeightedBound univ s m C (SmallModes.coordDeriv v f) := by
  intro j hj x _
  have hh := ((hb (j+1) (by omega)).directional isOpen_univ zero_lt_one hf.contDiffOn v) j le_rfl x (mem_univ x)
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _ ≤ s^j*(‖v‖*(C/s^j)) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _ = ‖v‖*C := by field_simp
    _ ≤ C := mul_le_of_le_one_left hC hv
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma shiftedBound_lower_prefix {q q' m m' : ℕ} {s C : ℝ} {F : M → V}
    (hb : A.ShiftedBound q m s C F) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hq : q' ≤ q) (hm : q'+m' ≤ q+m) : A.ShiftedBound q' m' s C F := by
  intro i j hj x
  apply le_trans _ (hb i j (hj.trans hm) x)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hs hs1 (Nat.sub_le_sub_left hq j)) (norm_nonneg _)
theorem vectorPlaneRead_prefix_bounds (i : A.centers) (q m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.ShiftedBound q m s C F → ∀ j ≤ q+m,
      WeightedEstimates.WeightedBound univ 1 j (D*C/s^(j-q)) (A.vectorPlaneRead i F) := by
  classical
  choose D hD hd using fun j => A.vectorPlaneRead_bound (V := V) i j
  let T := ∑ j ∈ Finset.range (q+m+1), D j
  have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => hD j)
  refine ⟨T,hT,?_⟩
  intro F s C hs hs1 hC hF hb j hj
  have hp : A.WeightedBound 1 j (C/s^(j-q)) F := fun k => (hb k).pfx hs hs1 hC hj
  have hh := hd j F 1 (C/s^(j-q)) zero_lt_one le_rfl (by positivity) hF hp
  apply hh.mono_const
  calc
    D j*(C/s^(j-q)) = D j*C/s^(j-q) := by ring
    _ ≤ T*C/s^(j-q) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_range.mpr (by omega))) hC)
      (pow_nonneg hs.le _)
theorem vectorPlaneRead_directional_prefix_bound (i : A.centers) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : M → V) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel 𝓘(ℝ,V) ∞ F →
      A.ShiftedBound 1 m s C F → ∀ v : SmallModes.Base, ‖v‖ ≤ 1 →
      WeightedEstimates.WeightedBound univ s m (D*C) (SmallModes.coordDeriv v (A.vectorPlaneRead i F)) := by
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_prefix_bounds (V := V) i 1 m
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hb v hv
  exact prefix_directional_bound (A.vectorPlaneRead_smooth i hF) hs (mul_nonneg hD hC)
    (fun j hj => hd F s C hs hs1 hC hF hb j (by omega)) v hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates FiniteOrderSmoothing
theorem realTwoJet_prefix_bound {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {s C : ℝ} {m : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ j ≤ m+2, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (C/s^(j-2)) F) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (realTwoJet F) := by
  have hfirst (v : Base) (hv : ‖v‖ = 1) (j : ℕ) (hj : j ≤ m+1) :
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (C/s^(j-1)) (coordDeriv v F) := by
    have hh := (hb (j+1) (by omega)).directional isOpen_univ zero_lt_one hF.contDiffOn v
    change ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (C/s^(j-1)) (fun x => fderiv ℝ F x v)
    have he : j+1-2 = j-1 := by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hfirst' (v : Base) (hv : ‖v‖ = 1) :
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (coordDeriv v F) := by
    apply prefix_directional_bound hF hs hC _ v hv.le
    intro j hj
    apply (hb j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hsecond (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (coordDeriv v (coordDeriv w F)) :=
    prefix_directional_bound (contDiff_real_coordDeriv hF w) hs hC (hfirst w hw) v hv.le
  have hx : ‖dx‖ = 1 := by simp [dx]
  have hy : ‖dy‖ = 1 := by simp [dy]
  change ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C (fun x i => realTwoJet F x i)
  apply WeightedBound.pi uniqueDiffOn_univ hs hC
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
theorem compact_realTwoJet_comp_prefix_bound {T : Base → Base} (hT : ContDiff ℝ ∞ T)
    (K : Compacts Base) {U : Set Base} (hU : IsOpen U) (hUK : U ⊆ K) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : RField 4), ContDiff ℝ ∞ F → ∀ s C : ℝ,
      0 < s → s ≤ 1 → 0 ≤ C →
      (∀ j ≤ m+2, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (C/s^(j-2)) F) →
      WeightedBound U s m (D*C) (realTwoJet (F ∘ T)) := by
  obtain ⟨B,hB,hb⟩ := compact_local_weighted_bound hU isOpen_univ K.isCompact hUK
    (subset_univ _) hT.contDiffOn (m+2)
  let D : ℝ := ((m+2).factorial : ℝ)*B^(m+2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m+2))) (one_le_pow₀ hB)
  refine ⟨D,hD,?_⟩
  intro F hF s C hs hs1 hC hp
  have hcomp (j : ℕ) (hj : j ≤ m+2) :
      WeightedBound U 1 j (D*C/s^(j-2)) (F ∘ T) := by
    have hc (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ j) (x : Base) (hx : x ∈ U) :
        ‖iteratedFDerivWithin ℝ k T U x‖ ≤ B := by
      simpa only [one_pow,one_mul] using hb 1 zero_le_one le_rfl k (hk.trans hj) x hx
    have hh := (hp j hj).comp_coordinates hU.uniqueDiffOn uniqueDiffOn_univ
      zero_lt_one le_rfl hB (div_nonneg hC (pow_nonneg hs.le _))
      hT.contDiffOn hF.contDiffOn (mapsTo_univ _ _) hc
    apply hh.mono_const
    calc
      (j.factorial : ℝ)*(C/s^(j-2))*B^j = ((j.factorial : ℝ)*B^j)*C/s^(j-2) := by ring
      _ ≤ D*C/s^(j-2) := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hs.le _)
        apply mul_le_mul_of_nonneg_right _ hC
        dsimp [D]
        gcongr
  have hfirst (v : Base) (hv : ‖v‖ = 1) (j : ℕ) (hj : j ≤ m+1) :
      WeightedBound U 1 j (D*C/s^(j-1)) (coordDeriv v (F ∘ T)) := by
    have hh := (hcomp (j+1) (by omega)).directional hU zero_lt_one (hF.comp hT).contDiffOn v
    change WeightedBound U 1 j (D*C/s^(j-1)) (fun x => fderiv ℝ (F ∘ T) x v)
    have he : j+1-2 = j-1 := by omega
    simpa only [hv,one_mul,div_one,he] using hh
  have hC' : 0 ≤ D*C := mul_nonneg (zero_le_one.trans hD) hC
  have hd (f : RField 4) (hf : ContDiff ℝ ∞ f)
      (hf' : ∀ j ≤ m+1, WeightedBound U 1 j (D*C/s^(j-1)) f)
      (v : Base) (hv : ‖v‖ = 1) : WeightedBound U s m (D*C) (coordDeriv v f) := by
    intro j hj x hx
    have hh := ((hf' (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
      j le_rfl x hx
    simp only [one_pow,one_mul,div_one,hv,Nat.add_sub_cancel] at hh
    calc
      _ ≤ s^j*(D*C/s^j) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _ = D*C := by field_simp
  have hf (v : Base) (hv : ‖v‖ = 1) :
      WeightedBound U s m (D*C) (coordDeriv v (F ∘ T)) := by
    apply hd (F ∘ T) (hF.comp hT) _ v hv
    intro j hj
    apply (hcomp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC' (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have hdd (v w : Base) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      WeightedBound U s m (D*C) (coordDeriv v (coordDeriv w (F ∘ T))) :=
    hd _ (contDiff_real_coordDeriv (hF.comp hT) w) (hfirst w hw) v hv
  have hx : ‖dx‖ = 1 := by simp [dx]
  have hy : ‖dy‖ = 1 := by simp [dy]
  change WeightedBound U s m (D*C) (fun x i => realTwoJet (F ∘ T) x i)
  apply WeightedBound.pi hU.uniqueDiffOn hs hC'
  · intro i
    fin_cases i <;> first
      | exact (contDiff_real_coordDeriv (hF.comp hT) _).contDiffOn
      | exact (contDiff_real_coordDeriv (contDiff_real_coordDeriv (hF.comp hT) _) _).contDiffOn
  · intro i
    fin_cases i
    · exact hf dx hx
    · exact hf dy hy
    · exact hdd dx dx hx hx
    · exact hdd dx dy hx hy
    · exact hdd dy dy hy hy
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phaseChart_twoJet_bound (i : A.centers)
    {T : SmallModes.Base → SmallModes.Base} (hT : ContDiff ℝ ∞ T)
    (K : Compacts SmallModes.Base) {U : Set SmallModes.Base}
    (hU : IsOpen U) (hUK : U ⊆ K) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (F : M → Space) (s C : ℝ),
      0 < s → s ≤ 1 → 0 ≤ C → ContMDiff planeModel spaceModel ∞ F →
      A.ShiftedBound 2 m s C F →
      WeightedEstimates.WeightedBound U s m (D*C)
        (realTwoJet ((spaceCoordinates ∘ A.vectorPlaneRead i F) ∘ T)) := by
  obtain ⟨B,hB,hb⟩ := A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  obtain ⟨E,hE,he⟩ := compact_realTwoJet_comp_prefix_bound hT K hU hUK m
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖*B
  let D : ℝ := 1+E*L
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hB
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hE) hL)
  refine ⟨D,hD,?_⟩
  intro F s C hs hs1 hC hF hp
  have hlocal := A.vectorPlaneRead_smooth i hF
  have hprefix (j : ℕ) (hj : j ≤ m+2) :
      WeightedEstimates.WeightedBound univ 1 j (L*C/s^(j-2))
        (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    have hh := (hb F s C hs hs1 hC hF hp j (by omega)).linear
      uniqueDiffOn_univ zero_le_one hlocal.contDiffOn spaceCoordinates.toContinuousLinearMap
    simpa only [L,mul_div_assoc,mul_assoc,ContinuousLinearEquiv.coe_coe] using hh
  have hh := he (spaceCoordinates ∘ A.vectorPlaneRead i F)
    (spaceCoordinates.contDiff.comp hlocal) s (L*C) hs hs1 (mul_nonneg hL hC) hprefix
  apply hh.mono_const
  calc
    E*(L*C) = (E*L)*C := (mul_assoc _ _ _).symm
    _ ≤ D*C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hC
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial PhaseGeometry WeightedEstimates RealModes
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
omit [CompactSpace M] in
lemma vectorPlaneRead_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : A.centers) (F G : M → V) :
    A.vectorPlaneRead i (F-G) = A.vectorPlaneRead i F - A.vectorPlaneRead i G := by
  funext x
  by_cases hx : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target <;>
    simp [vectorPlaneRead,vectorChartRead,localize,hx,smul_sub]
theorem phaseChart_global_C2_stability (i : A.centers)
    {F : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    {φ : SmallModes.Base → ℝ}
    (e : GoodPhaseChart (spaceCoordinates ∘ A.vectorPlaneRead i F) φ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G →
      ∀ B : ℝ, 0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      RealModeDomain ((spaceCoordinates ∘ A.vectorPlaneRead i G) ∘ e.chart.symm)
        e.chart.target := by
  obtain ⟨r,Q,hr,_,_,hnear⟩ := e.uniform_jet_neighborhood
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF))
  obtain ⟨D,hD,hd⟩ := A.vectorPlaneRead_bound (V := Space) i 2
  let L := ‖spaceCoordinates.toContinuousLinearMap‖*D
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hD
  have hLp : 0 < 1+L := by linarith
  refine ⟨r/(1+L),div_pos hr hLp,?_⟩
  intro G hG B hB hBr hb
  have hread := hd (G-F) 1 B zero_lt_one le_rfl hB (hG.sub hF) hb
  have hlocal := hread.linear uniqueDiffOn_univ zero_le_one
    (A.vectorPlaneRead_smooth i (hG.sub hF)).contDiffOn spaceCoordinates.toContinuousLinearMap
  simp only [ContinuousLinearEquiv.coe_coe] at hlocal
  change WeightedEstimates.WeightedBound univ 1 2 _
    (spaceCoordinates ∘ A.vectorPlaneRead i (G-F)) at hlocal
  have he : spaceCoordinates ∘ A.vectorPlaneRead i (G-F) =
      (spaceCoordinates ∘ A.vectorPlaneRead i G) -
        (spaceCoordinates ∘ A.vectorPlaneRead i F) := by
    rw [A.vectorPlaneRead_sub]
    funext x
    exact map_sub spaceCoordinates _ _
  rw [he] at hlocal
  have hsize : L*B < r := by
    have hh : B*(1+L) < r := (lt_div_iff₀ hLp).mp hBr
    nlinarith
  exact (hnear (spaceCoordinates ∘ A.vectorPlaneRead i G)
    (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG))
    (L*B) (mul_nonneg hL hB) hsize (by simpa only [L,mul_assoc] using hlocal)).2
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes RootMean WeightedEstimates FiniteMean
theorem uniform_local_amplitude_bounds {V : Set Base} (hV : IsOpen V)
    {ρ R : ℝ} (hρ : 0 < ρ) (m : ℕ) (C I Q Ψ : ℝ)
    (hI : 1 ≤ I) (hQ : 1 ≤ Q) (hΨ : 1 ≤ Ψ) :
    let J := 2 ^ m * Q * (m.factorial : ℝ) * I ^ m
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (U : Set Base) (s r : ℝ)
      (reference : Base → Tensor) (F : RField 4) (ψ : Base → ℝ)
      (forms : Base → Tensor →L[ℝ] ℝ) (χ e : Base → Base)
      (_h : LocalBounds U V s r ρ R reference F ψ forms χ e)
      (d : Budgets U V s F ψ forms χ e),
      d.inv m = I → d.forms m = Q → d.psi m = Ψ → 0 < s → s ≤ 1 →
      ∀ (A B : Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U →
      InTrialBall U reference r A → InTrialBall U reference r B →
      WeightedBound U s m C A → WeightedBound U s m C B →
      WeightedBound U s m D (A - B) →
      WeightedBound V s m A₀ (phaseAmplitude ψ (coefficient forms e A)) ∧
      WeightedBound V s m A₀ (phaseAmplitude ψ (coefficient forms e B)) ∧
      WeightedBound V s m (A₀ * J * D)
        (fun x => phaseAmplitude ψ (coefficient forms e A) x -
          phaseAmplitude ψ (coefficient forms e B) x) := by
  dsimp only
  let J := 2 ^ m * Q * (m.factorial : ℝ) * I ^ m
  let C' := max 1 (J * C)
  obtain ⟨A₀,hA₀,ha⟩ := compact_amplitude_bounds (R := R) hV.uniqueDiffOn hρ
    (show 1 ≤ C' from le_max_left _ _) (zero_le_one.trans hΨ) m
  refine ⟨A₀,hA₀,?_⟩
  intro U s r reference F ψ forms χ e h d hi hq hψ hs hs1 A B D hC hD hA hB hballA hballB hbA hbB hbD
  have heq : inputFactor d m = J := by simp only [inputFactor, hi, hq, J]
  have hcoeff (X : Base → Tensor) (hX : ContDiffOn ℝ ∞ X U)
      (hbX : WeightedBound U s m C X) : WeightedBound V s m C' (coefficient forms e X) := by
    have hh := weighted_coefficient h.openU.uniqueDiffOn hV.uniqueDiffOn hs hs1
      (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hC h.smoothQ h.smoothInv
      h.invInto hX (d.inv_bound m) (d.forms_bound m) hbX
    change WeightedBound V s m (inputFactor d m * C) _ at hh
    rw [heq] at hh
    exact hh.mono_const (le_max_right _ _)
  have hdiff := weighted_coefficient_difference h.openU.uniqueDiffOn hV.uniqueDiffOn
    hs hs1 (d.inv_pos m) (zero_le_one.trans (d.forms_pos m)) hD h.smoothQ h.smoothInv
    h.invInto hA hB (d.inv_bound m) (d.forms_bound m) hbD
  change WeightedBound V s m (inputFactor d m * D) _ at hdiff
  rw [heq] at hdiff
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hcut : WeightedBound V s m Ψ ψ := by simpa only [hψ] using d.psi_bound m
  have hh := ha s (J * D) ψ (coefficient forms e A) (coefficient forms e B) hs
    (mul_nonneg hJ hD) h.smoothPsi
    (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hA)
    (contDiffOn_coefficient h.smoothQ h.smoothInv h.invInto hB)
    (coefficient_trial_range h.invInto h.margin hballA)
    (coefficient_trial_range h.invInto h.margin hballB) hcut (hcoeff A hA hbA)
    (hcoeff B hB hbB) hdiff
  exact ⟨hh.1,hh.2.1,by simpa only [J, mul_assoc] using hh.2.2⟩
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem uniform_charted_trial_amplitude {V : Set SmallModes.Base} (hV : IsOpen V)
    {ρ R : ℝ} (hρ : 0 < ρ) (m : ℕ) (A I Q Ψ : ℝ)
    (hI : 1 ≤ I) (hQ : 1 ≤ Q) (hΨ : 1 ≤ Ψ) :
    let J := 2 ^ m * Q * (m.factorial : ℝ) * I ^ m
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ {n : ℕ} {P : Fin 3 → Fin n → Expression}
      {ε τ : ℝ} {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
      {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (ψ : SupportedField (F := ℝ) c.chartCompact)
      (Qf : SmallModes.Base → Tensor →L[ℝ] ℝ)
      (h : LocalBounds c.e.source c.e.target s r ρ R reference c.realMap ψ Qf c.e c.e.symm)
      (d : Budgets c.e.source c.e.target s c.realMap ψ Qf c.e c.e.symm),
      c.e.target = V → d.inv m = I → d.forms m = Q → d.psi m = Ψ →
      0 < (s : ℝ) → s ≤ 1 →
      ∀ (B C : SmallModes.Base → Tensor) (D : ℝ), 0 ≤ A → 0 ≤ D →
      ContDiffOn ℝ ∞ B c.e.source → ContDiffOn ℝ ∞ C c.e.source →
      InTrialBall c.e.source reference r B → InTrialBall c.e.source reference r C →
      WeightedBound c.e.source s m A B → WeightedBound c.e.source s m A C →
      WeightedBound c.e.source s m D (B - C) →
      supportedWeightedSeminorm c.chartCompact s m (c.trialAmplitude ψ Qf h hρ B) ≤ A₀ ∧
      supportedWeightedSeminorm c.chartCompact s m (c.trialAmplitude ψ Qf h hρ C) ≤ A₀ ∧
      supportedWeightedSeminorm c.chartCompact s m
        (c.trialAmplitude ψ Qf h hρ B - c.trialAmplitude ψ Qf h hρ C) ≤ A₀ * J * D := by
  obtain ⟨A₀,hA₀,ha⟩ := uniform_local_amplitude_bounds (R := R) hV hρ m A I Q Ψ hI hQ hΨ
  refine ⟨A₀,hA₀,?_⟩
  intro n P ε τ G hG φ K s c r reference ψ Qf h d hv hi hq hψ hs hs1 B C D hA hD hB hC
    hballB hballC hbB hbC hbD
  rw [← hv] at ha
  obtain ⟨hu,hv',hd⟩ := ha c.e.source s r reference c.realMap ψ Qf c.e c.e.symm h d
    hi hq hψ hs hs1 B C D hA hD hB hC hballB hballC hbB hbC hbD
  let b := c.trialAmplitude ψ Qf h hρ B
  let e := c.trialAmplitude ψ Qf h hρ C
  have heb : (b : SmallModes.Base → ℝ) = RootMean.phaseAmplitude ψ (coefficient Qf c.e.symm B) :=
    funext (c.trialAmplitude_apply ψ Qf h hρ hB hballB)
  have hec : (e : SmallModes.Base → ℝ) = RootMean.phaseAmplitude ψ (coefficient Qf c.e.symm C) :=
    funext (c.trialAmplitude_apply ψ Qf h hρ hC hballC)
  let J := 2 ^ m * Q * (m.factorial : ℝ) * I ^ m
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  have hD0 : 0 ≤ A₀ * J * D := mul_nonneg (mul_nonneg hA0 hJ) hD
  have hb : WeightedBound c.e.target s m A₀ b := by simpa only [heb] using hu
  have he : WeightedBound c.e.target s m A₀ e := by simpa only [hec] using hv'
  have hdiff : WeightedBound c.e.target s m (A₀ * J * D) (b - e) := by
    change WeightedBound c.e.target s m _ (fun x => b x - e x)
    simpa only [heb,hec] using hd
  have hsp := chartSupport_subset c.e (modeSupport K) c.supportChart
  exact ⟨supportedSeminorm_le_of_weightedBound hs hA0 b
      (hb.extend_support c.e.open_target (b.tsupport_subset.trans hsp) hA0),
    supportedSeminorm_le_of_weightedBound hs hA0 e
      (he.extend_support c.e.open_target (e.tsupport_subset.trans hsp) hA0),
    supportedSeminorm_le_of_weightedBound hs hD0 (b - e)
      (hdiff.extend_support c.e.open_target ((b - e).tsupport_subset.trans hsp) hD0)⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates
public structure ChartedMeanProfile {n : ℕ} (P : Fin 3 → Fin n → Expression) where
  U : Set Base
  O : Set LowJet
  Q : Set LowJet
  V : Set SmallModes.Base
  openU : IsOpen U
  openO : IsOpen O
  openV : IsOpen V
  compact : IsCompact Q
  subsetDomain : Q ⊆ O
  smoothP : ∀ k l, (P k l).SmoothCoeffs O
  C : ℕ → ℝ
  D : ℕ → ℝ
  J : ℕ → ℝ
  inv : ℕ → ℝ
  forms : ℕ → ℝ
  psi : ℕ → ℝ
  normal : ℕ → ℝ
  B : ℕ → ℝ
  F : ℕ → ℝ
  nonnegC : ∀ m, 0 ≤ C m
  oneLEJ : ∀ m, 1 ≤ J m
  oneLEInv : ∀ m, 1 ≤ inv m
  oneLEForms : ∀ m, 1 ≤ forms m
  oneLEPsi : ∀ m, 1 ≤ psi m
  oneLENormal : ∀ m, 1 ≤ normal m
  oneLEB : ∀ m, 1 ≤ B m
  nonnegF : ∀ m, 0 ≤ F m
namespace ChartedMeanProfile
variable {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : ChartedMeanProfile P) {ε τ : ℝ} {s : ℝ≥0}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ} {K : Compacts Base}
    {c : PolynomialSolveData P ε G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public structure Fits (d : ChartedMeanData c r ρ R reference) : Prop where
  domain : c.U = p.U
  coefficients : c.C = p.C
  perturbation : c.D = p.D
  coordinates : c.J = p.J
  target : c.e.target = p.V
  inverse : d.budgets.inv = p.inv
  forms : d.budgets.forms = p.forms
  cutoff : d.budgets.psi = p.psi
  normal : d.budgets.normal = p.normal
  jets : d.B = p.B
  phase : d.F = p.F
  range : d.compactJets = p.Q
end ChartedMeanProfile
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes
theorem uniform_charted_polynomial_mean {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (C D J : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hJ : ∀ m, 1 ≤ J m)
    (k : Fin 3) (q m : ℕ) (B F A N : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F)
    (hA : 0 ≤ A) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G)
      (φ : Base → ℝ) (K : Compacts Base) (ε τ : ℝ) (s : ℝ≥0)
      (c : PolynomialSolveData P ε G hG φ K τ s),
      c.U = U → c.C = C → c.D = D → c.J = J →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + order (P k)) B (lowJet G) →
      (∀ v, WeightedBound U s (m + order (P k)) F
        (fun x => fderiv ℝ φ x (coordinateVector v))) →
      WeightedBound c.e.target s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap) →
      ∀ δ : ℝ, 0 < δ → ∀ (b d : SupportedField (F := ℝ) c.chartCompact) (z : ℝ),
      0 ≤ z →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) b ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) d ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + order (P k) + (q + 1) * (tensorOrder P + 1)) (b - d) ≤ A * z →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * E)
        (normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * (2 * E) * z)
        (fun x => normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q b) τ 0 x -
          normalizedPolynomialMean (P k) δ ε G φ (c.originalFreeSeed δ q d) τ 0 x) := by
  obtain ⟨E₀,hE₀,he⟩ := normalizedPolynomialMean_bounds hU hO hQ hQO
    (P k) (hP k) m B F hB hF
  let r := m + order (P k)
  let S := (r.factorial : ℝ) * J r ^ r * correctedSeedBudget (tensorOrder P) C D q r N
  have hS : 0 ≤ S := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (zero_le_one.trans (hJ r)) _))
    (correctedSeedBudget_nonneg (tensorOrder P) C D hC q r hN)
  refine ⟨E₀ * (S * A) ^ 2, mul_nonneg hE₀ (sq_nonneg _), ?_⟩
  intro G hG φ K ε τ s c hUeq hCeq hDeq hJeq hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb hn
    δ hδ b d z hz hb hd hbd
  have hzb : supportedWeightedSeminorm K s r (c.originalFreeSeed δ q b) ≤ S * A * (δ * τ) := by
    simpa only [S, hCeq, hDeq, hJeq] using
      c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn b hb
  have hzd : supportedWeightedSeminorm K s r (c.originalFreeSeed δ q d) ≤ S * A * (δ * τ) := by
    simpa only [S, hCeq, hDeq, hJeq] using
      c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r hA hN hn d hd
  have hdiff : supportedWeightedSeminorm K s r
      (c.originalFreeSeed δ q b - c.originalFreeSeed δ q d) ≤ S * (A * z) * (δ * τ) := by
    simpa only [S, hCeq, hDeq, hJeq, c.originalFreeSeed_sub] using
      c.originalFreeSeed_bound hδ.le hτ hs hτs hs1 hε hsmall q r
        (mul_nonneg hA hz) hN hn (b - d) hbd
  have hp : loss (P k) ≤ tensorLoss P :=
    Finset.le_sup (f := fun i => loss (P i)) (Finset.mem_univ k)
  have hh := he G φ hG c.smoothPhase K (c.originalFreeSeed δ q b) (c.originalFreeSeed δ q d)
    s δ τ ε (S * A) (S * (A * z)) (tensorLoss P) hδ hτ hs hτs hs1 hε hε1
    (mul_nonneg hS hA) (mul_nonneg hS (mul_nonneg hA hz)) hp hGQ hGb hφb hzb hzd hdiff 0 (by simp)
  rw [← hUeq] at hh
  constructor
  · convert normalizedPolynomialMean_extend c.openU c.smoothPhase K c.supportU
      (c.originalFreeSeed δ q b) δ ε τ 0 (by positivity) hh.1 using 1
    ring
  · convert normalizedPolynomialMean_difference_extend c.openU c.smoothPhase K c.supportU
      (c.originalFreeSeed δ q b) (c.originalFreeSeed δ q d) δ ε τ 0 (by positivity) hh.2 using 1
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates
theorem uniform_charted_combined_mean {n : ℕ} {U : Set Base} {O Q : Set LowJet}
    (hU : IsOpen U) (hO : IsOpen O) (hQ : IsCompact Q) (hQO : Q ⊆ O)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (C D J : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) (hJ : ∀ m, 1 ≤ J m)
    (q m : ℕ) (B F A N : ℝ) (hB : 1 ≤ B) (hF : 0 ≤ F) (hA : 0 ≤ A) (hN : 0 ≤ N) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G)
      (φ : Base → ℝ) (K : Compacts Base) (ε τ : ℝ) (s : ℝ≥0)
      (c : PolynomialSolveData P ε G hG φ K τ s),
      c.U = U → c.C = C → c.D = D → c.J = J →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 →
      Set.MapsTo (lowJet G) U Q → WeightedBound U s (m + tensorOrder P) B (lowJet G) →
      (∀ v, WeightedBound U s (m + tensorOrder P) F
        (fun x => fderiv ℝ φ x (coordinateVector v))) →
      WeightedBound c.e.target s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) N (freeNormal c.realMap) →
      ∀ δ : ℝ, 0 < δ → ∀ (b d : SupportedField (F := ℝ) c.chartCompact) (z : ℝ),
      0 ≤ z →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) b ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) d ≤ A →
      supportedWeightedSeminorm c.chartCompact s
        (m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) (b - d) ≤ A * z →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * E)
        (c.combinedMeanField δ q b) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * (2 * E) * z)
        (fun x => c.combinedMeanField δ q b x - c.combinedMeanField δ q d x) := by
  have ho (k : Fin 3) : order (P k) ≤ tensorOrder P :=
    Finset.le_sup (f := fun i => order (P i)) (Finset.mem_univ k)
  have hi (k : Fin 3) : m + order (P k) + (q + 1) * (tensorOrder P + 1) ≤
      m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1) := by have := ho k; omega
  have hm : m + 1 + (q + 1) * (tensorOrder P + 1) ≤
      m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1) := by omega
  have hex (k : Fin 3) := uniform_charted_polynomial_mean hU hO hQ hQO
    P hP C D J hC hJ k q m B F A N hB hF hA hN
  choose E hE he using hex
  let T := tensorChartBudget m (J m) (J (m + 1))
  let M := normalizedMeanBudget (tensorOrder P) C D q m N
  have hT : 0 ≤ T := tensorChartBudget_nonneg m (zero_le_one.trans (hJ m))
    (zero_le_one.trans (hJ (m + 1)))
  have hM : 0 ≤ M := normalizedMeanBudget_nonneg (tensorOrder P) C D hC q m N
  have hsum : 0 ≤ ∑ k, E k := Finset.sum_nonneg (fun k _ => hE k)
  refine ⟨T * M * A ^ 2 + ∑ k, E k, by positivity, ?_⟩
  intro G hG φ K ε τ s c hUeq hCeq hDeq hJeq hτ hs hτs hs1 hε hε1 hsmall hGQ hGb hφb hn
    δ hδ b d z hz hb hd hbd
  let η := τ / s + ε / τ ^ tensorLoss P
  have hη : 0 ≤ η := add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  have hp (k : Fin 3) := he k G hG φ K ε τ s c hUeq hCeq hDeq hJeq
    hτ hs hτs hs1 hε hε1 hsmall hGQ (hGb.mono_order (Nat.add_le_add_left (ho k) m))
    (fun v => (hφb v).mono_order (Nat.add_le_add_left (ho k) m)) (hn.mono_order (hi k))
    δ hδ b d z hz
    ((supportedWeightedSeminorm_mono s (hi k) b).trans hb)
    ((supportedWeightedSeminorm_mono s (hi k) d).trans hd)
    ((supportedWeightedSeminorm_mono s (hi k) (b - d)).trans hbd)
  have hle (k : Fin 3) : E k ≤ ∑ j, E j :=
    Finset.single_le_sum (fun j _ => hE j) (Finset.mem_univ k)
  have hpv : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * ∑ k, E k) (c.polynomialMeanField δ q b) :=
    WeightedBound.pi isOpen_univ.uniqueDiffOn hs (mul_nonneg hη hsum)
      (contDiffOn_pi.mp (c.polynomialMeanField δ q b).contDiff.contDiffOn)
      (fun k => (hp k).1.mono_const (mul_le_mul_of_nonneg_left (hle k) hη))
  have hpd : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (η * (2 * ∑ k, E k) * z)
      ((c.polynomialMeanField δ q b) - (c.polynomialMeanField δ q d)) := by
    apply WeightedBound.pi isOpen_univ.uniqueDiffOn hs (by positivity)
      (contDiffOn_pi.mp ((c.polynomialMeanField δ q b).contDiff.sub
        (c.polynomialMeanField δ q d).contDiff).contDiffOn)
    intro k
    exact (hp k).2.mono_const (by gcongr; exact hle k)
  have hpvc := weightedBound_comp_isometry planeCoordinateIsometry.symm
    (c.polynomialMeanField δ q b).contDiff hpv
  have hpdc := weightedBound_comp_isometry planeCoordinateIsometry.symm
    ((c.polynomialMeanField δ q b).contDiff.sub (c.polynomialMeanField δ q d).contDiff) hpd
  have hmv := c.metricMeanField_bound hδ hτ hs hτs hs1 hε hsmall q m hA hN (hn.mono_order hm)
    b ((supportedWeightedSeminorm_mono s hm b).trans hb)
  have hmd := c.metricMeanField_difference_bound hδ hτ hs hτs hs1 hε hsmall q m hA hN
    (mul_nonneg hA hz) (hn.mono_order hm) b d
    ((supportedWeightedSeminorm_mono s hm b).trans hb)
    ((supportedWeightedSeminorm_mono s hm d).trans hd)
    ((supportedWeightedSeminorm_mono s hm (b - d)).trans hbd)
  simp only [hCeq, hDeq, hJeq] at hmv hmd
  constructor
  · have hh := hmv.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      (c.metricMeanField δ q b).contDiff.contDiffOn
      ((c.polynomialMeanField δ q b).contDiff.comp planeCoordinateIsometry.symm.contDiff).contDiffOn hpvc
    convert hh using 1 <;> first | rfl | (dsimp only [T, M, η]; ring)
  · have hh := hmd.add isOpen_univ.uniqueDiffOn s.coe_nonneg
      ((c.metricMeanField δ q b).contDiff.sub (c.metricMeanField δ q d).contDiff).contDiffOn
      (((c.polynomialMeanField δ q b).contDiff.sub (c.polynomialMeanField δ q d).contDiff).comp
        planeCoordinateIsometry.symm.contDiff).contDiffOn hpdc
    apply (hh.congr (fun x _ => show
      c.combinedMeanField δ q b x - c.combinedMeanField δ q d x = _ by
        change (c.metricMeanField δ q b x + c.polynomialMeanField δ q b (planeCoordinateIsometry.symm x)) -
          (c.metricMeanField δ q d x + c.polynomialMeanField δ q d (planeCoordinateIsometry.symm x)) =
          (c.metricMeanField δ q b x - c.metricMeanField δ q d x) +
          (c.polynomialMeanField δ q b (planeCoordinateIsometry.symm x) -
            c.polynomialMeanField δ q d (planeCoordinateIsometry.symm x))
        abel)).mono_const
    apply le_of_eq
    dsimp only [T, M, η]
    ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem uniform_charted_trial_mean {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : ChartedMeanProfile P) {ρ R : ℝ} (hρ : 0 < ρ) (q m : ℕ) (C : ℝ) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℝ, 1 ≤ β ∧ 1 ≤ κ ∧ ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : Base → ℝ} {K : Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : PolynomialSolveData P ε G hG φ K τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference), p.Fits d →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 →
      ∀ δ : ℝ, 0 < δ → ∀ (A B : SmallModes.Base → Tensor) (D : ℝ), 0 ≤ C → 0 ≤ D →
      ContDiffOn ℝ ∞ A c.e.source → ContDiffOn ℝ ∞ B c.e.source →
      InTrialBall c.e.source reference r A → InTrialBall c.e.source reference r B →
      WeightedBound c.e.source s (m + L) C A → WeightedBound c.e.source s (m + L) C B →
      WeightedBound c.e.source s (m + L) D (A - B) →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m ((τ / s + ε / τ ^ tensorLoss P) * β) (d.mean hρ δ q A) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (κ * (τ / s + ε / τ ^ tensorLoss P) * D)
        (d.mean hρ δ q A - d.mean hρ δ q B) := by
  let j := m + tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
  let I := 2 ^ j * p.forms j * (j.factorial : ℝ) * p.inv j ^ j
  have hI : 0 ≤ I := by
    have := p.oneLEForms j
    have := p.oneLEInv j
    dsimp [I]
    positivity
  obtain ⟨A₀,hA₀,ha⟩ := uniform_charted_trial_amplitude (R := R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  have hA0 : 0 ≤ A₀ := zero_le_one.trans hA₀
  obtain ⟨E,hE,he⟩ := uniform_charted_combined_mean p.openU p.openO p.compact p.subsetDomain
    P p.smoothP p.C p.D p.J p.nonnegC p.oneLEJ q m (p.B m) (p.F m) A₀ (p.normal j)
    (p.oneLEB m) (p.nonnegF m) hA0 (zero_le_one.trans (p.oneLENormal j))
  refine ⟨max 1 E,max 1 (2 * E * I),le_max_left _ _,le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A B D hC hD hA hB
    hballA hballB hbA hbB hbD
  have hj : m + (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) = j := by dsimp [j]; omega
  rw [hj] at hbA hbB hbD
  have hi : d.budgets.inv j = p.inv j := congrFun hd.inverse j
  have hq : d.budgets.forms j = p.forms j := congrFun hd.forms j
  have hp : d.budgets.psi j = p.psi j := congrFun hd.cutoff j
  obtain ⟨hu,hv,hbd⟩ := ha c d.cutoff d.form d.localBounds d.budgets hd.target hi hq hp hs hs1
    A B D hC hD hA hB hballA hballB hbA hbB hbD
  have hmaps : Set.MapsTo (lowJet G) p.U p.Q := by
    simpa only [hd.domain, hd.range] using d.mapsJets
  have hgb : WeightedBound p.U s (m + tensorOrder P) (p.B m) (lowJet G) := by
    simpa only [hd.domain, hd.jets] using d.jetsBound m
  have hfb : ∀ v, WeightedBound p.U s (m + tensorOrder P) (p.F m)
      (fun x => fderiv ℝ φ x (coordinateVector v)) := by
    intro v
    simpa only [hd.domain, hd.phase] using d.phaseBound m v
  have hn : WeightedBound c.e.target s j (p.normal j) (freeNormal c.realMap) := by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hdiff : supportedWeightedSeminorm c.chartCompact s j
      (d.amplitude hρ A - d.amplitude hρ B) ≤ A₀ * (I * D) := by
    simpa only [ChartedMeanData.amplitude, I, mul_assoc] using hbd
  have hh := he G hG φ K ε τ s c hd.domain hd.coefficients hd.perturbation hd.coordinates
    hτ hs hτs hs1 hε hε1 hsmall hmaps hgb hfb hn δ hδ (d.amplitude hρ A) (d.amplitude hρ B)
    (I * D) (mul_nonneg hI hD) hu hv hdiff
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  constructor
  · exact hh.1.mono_const (mul_le_mul_of_nonneg_left (le_max_right _ _) hη)
  · apply hh.2.mono_const
    calc
      _ = (2 * E * I) * (τ / s + ε / τ ^ tensorLoss P) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη) hD
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem uniform_charted_majorants {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : ChartedMeanProfile P) {ρ R : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : Base → ℝ} {K : Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : PolynomialSolveData P ε G hG φ K τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference), p.Fits d →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r L
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (d.mean hρ δ q)) β κ := by
  have hex (m : ℕ) (C : ℝ) := uniform_charted_trial_mean (R := R) p hρ q m C
  choose β κ hβ hκ he using hex
  refine ⟨β,κ,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  have hη : 0 < τ / s + ε / τ ^ tensorLoss P :=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  apply rescaledMean_bounds isOpen_univ.uniqueDiffOn hη _ β κ
    (fun m C _ => hβ m C) (fun m C _ => hκ m C)
  · intro A _ _
    exact (c.combinedMeanField δ q (d.amplitude hρ A)).contDiff.contDiffOn
  · intro m C A hC hA hball hb
    have hz : WeightedBound c.e.source s
        (m + (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))) 0 (A - A) := by
      apply (weightedBound_zero c.e.source s _ (F := Tensor)).congr
      intro x _
      exact sub_self (A x)
    exact (he m C d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A A 0
      (zero_le_one.trans hC) le_rfl
      (hA.mono (Set.subset_univ _)) (hA.mono (Set.subset_univ _))
      (fun x _ => hball x (Set.mem_univ x)) (fun x _ => hball x (Set.mem_univ x))
      (hb.restrict_open c.e.open_source) (hb.restrict_open c.e.open_source) hz).1
  · intro m C D A B hC hD hA hB hballA hballB hbA hbB hbD
    exact (he m C d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ A B D
      (zero_le_one.trans hC) hD (hA.mono (Set.subset_univ _)) (hB.mono (Set.subset_univ _))
      (fun x _ => hballA x (Set.mem_univ x)) (fun x _ => hballB x (Set.mem_univ x))
      (hbA.restrict_open c.e.open_source) (hbB.restrict_open c.e.open_source)
      (hbD.restrict_open c.e.open_source)).2
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.FiniteMean
open WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma MeanBounds.mono_loss {U : Set E} {s : ℝ} {reference : E → F} {r : ℝ}
    {L L' : ℕ} {T : ℝ → (E → F) → E → F} {B K : ℕ → ℝ → ℝ}
    (hT : MeanBounds U s reference r L T B K) (hL : L ≤ L') :
    MeanBounds U s reference r L' T B K := by
  refine ⟨hT.B_pos, hT.K_pos, hT.smooth, ?_, ?_⟩
  · intro η hη hη1 m C f hC hf hb hbf
    exact hT.value η hη hη1 m C f hC hf hb (hbf.mono_order (Nat.add_le_add_left hL m))
  · intro η hη hη1 m C D f g hC hD hf hg hbf hbg hF hG hFG
    exact hT.difference η hη hη1 m C D f g hC hD hf hg hbf hbg
      (hF.mono_order (Nat.add_le_add_left hL m)) (hG.mono_order (Nat.add_le_add_left hL m))
      (hFG.mono_order (Nat.add_le_add_left hL m))
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma rescaledMean_finset {ι : Type*} (a : Finset ι) (η : ℝ)
    (A : ι → (E → F) → E → F) :
    rescaledMean η (fun f x => ∑ i ∈ a, A i f x) =
      fun θ f x => ∑ i ∈ a, rescaledMean η (A i) θ f x := by
  funext θ f x
  simp only [rescaledMean, Pi.smul_apply, Finset.smul_sum]
lemma MeanBounds.finset_rescaled {ι : Type*} {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} (hs : 0 ≤ s) {reference : E → F} {r η : ℝ}
    (a : Finset ι) (A : ι → (E → F) → E → F) (L : ι → ℕ) (L' : ℕ)
    (B K : ι → ℕ → ℝ → ℝ)
    (hL : ∀ i ∈ a, L i ≤ L')
    (hA : ∀ i ∈ a, MeanBounds U s reference r (L i) (rescaledMean η (A i)) (B i) (K i)) :
    MeanBounds U s reference r L' (rescaledMean η (fun f x => ∑ i ∈ a, A i f x))
      (fun m C => 1 + ∑ i ∈ a, B i m C) (fun m C => 1 + ∑ i ∈ a, K i m C) := by
  rw [rescaledMean_finset]
  exact MeanBounds.finset_sum hU hs a (fun i => rescaledMean η (A i)) B K
    (fun i hi => (hA i hi).mono_loss (hL i hi))
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.FiniteMean
open WeightedEstimates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem finite_mean_family {ι : Type*} {U : Set E} (hU : UniqueDiffOn ℝ U)
    {s : ℝ} (hs : 0 ≤ s) {reference H : E → F} {r0 r1 : ℝ} (hgap : r0 < r1)
    (a : Finset ι) (L : ι → ℕ) (L' : ℕ) (hL : ∀ i ∈ a, L i ≤ L')
    (B K : ι → ℕ → ℝ → ℝ) {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m)
    (hH : ContDiffOn ℝ ∞ H U) (hH0 : ∀ x ∈ U, ‖H x - reference x‖ ≤ r0)
    (hbH : ∀ m, WeightedBound U s m (C m) H) (n : ℕ) :
    let B' := fun m C => 1 + ∑ i ∈ a, B i m C
    let K' := fun m C => 1 + ∑ i ∈ a, K i m C
    ∃ η0 : ℝ, 0 < η0 ∧ η0 ≤ 1 ∧ ∀ η, 0 < η → η ≤ η0 →
      ∀ A : ι → (E → F) → E → F,
      (∀ i ∈ a, MeanBounds U s reference r1 (L i) (rescaledMean η (A i)) (B i) (K i)) →
      let T := fun f x => ∑ i ∈ a, A i f x
      ∀ j ≤ n, ContDiffOn ℝ ∞ (fixedTrial H T j) U ∧
        InTrialBall U reference r1 (fixedTrial H T j) ∧
        (∀ m, WeightedBound U s m (sizeBound L' C B' j m) (fixedTrial H T j)) ∧
        (∀ m, WeightedBound U s m (differenceBound L' C B' K' j m * η ^ (j + 1))
          (fixedTrial H T j + T (fixedTrial H T j) - H)) := by
  obtain ⟨η0, h0, h1, hh⟩ := finite_substitution_uniform
    (B := fun m C => 1 + ∑ i ∈ a, B i m C)
    (K := fun m C => 1 + ∑ i ∈ a, K i m C) hU hs hgap hC hH hH0 hbH n
  refine ⟨η0, h0, h1, ?_⟩
  intro η hη hsmall A hA
  have hm := MeanBounds.finset_rescaled hU hs a A L L' B K hL hA
  dsimp only
  intro j hj
  simpa only [trial_rescaledMean hη.ne', rescaledMean_self hη.ne'] using
    hh _ hm η hη hsmall j hj
end ClosedSurfaceR4.FiniteMean
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
    {K : ι → Compacts Base} {s : ℝ≥0}
    {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
public def chartedFamilyMean (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    SmallModes.Base → Tensor := fun x => ∑ i, (d i).mean hρ δ q A x
public def chartedFamilyLeading (hρ : 0 < ρ) (A : SmallModes.Base → Tensor) :
    SmallModes.Base → Tensor := fun x => ∑ i, (d i).leading hρ A x
theorem charted_family_zero_phase_identity (hρ : 0 < ρ) {δ : ℝ}
    (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) (A : SmallModes.Base → Tensor) :
    combinedQuadraticMean P ε G φ (fun i => (d i).freeAmplitude hρ δ q A) τ 0 =
      δ ^ 2 • (chartedFamilyLeading d hρ A + chartedFamilyMean d hρ δ q A) := by
  funext x k
  simp only [combinedQuadraticMean, zeroPhaseSum, coordinateQuadraticMean, Pi.add_apply,
    Finset.sum_apply]
  change (∑ i, phaseZeroTensor τ (coordinatePhase (φ i))
      (coordinateAmplitude ((d i).freeAmplitude hρ δ q A)) x k) +
      (∑ i, quadraticMeanCoefficient (P k) ε G (φ i) ((d i).freeAmplitude hρ δ q A) τ 0
        (planeCoordinateIsometry.symm x)) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [show ∀ i, phaseZeroTensor τ (coordinatePhase (φ i))
      (coordinateAmplitude ((d i).freeAmplitude hρ δ q A)) x k +
      quadraticMeanCoefficient (P k) ε G (φ i) ((d i).freeAmplitude hρ δ q A) τ 0
        (planeCoordinateIsometry.symm x) =
      δ ^ 2 * ((d i).leading hρ A x k + (d i).mean hρ δ q A x k) from
    fun i => congrFun ((d i).zero_phase_identity hρ hδ hτ q A x) k]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, chartedFamilyLeading, chartedFamilyMean, Finset.sum_apply, mul_add]
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
    {K : ι → Compacts Base} {s : ℝ≥0}
    {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
theorem charted_family_majorants (hρ : 0 < ρ) (hτ : 0 < τ) (hs : 0 < (s : ℝ))
    (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q : ℕ) :
    ∃ β κ : ℕ → ℝ → ℝ, ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r
        (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (chartedFamilyMean d hρ δ q)) β κ := by
  classical
  choose β κ hm using fun i => (d i).majorants hρ hτ hs hτs hs1 hε hε1 hsmall q
  refine ⟨(fun m C => 1 + ∑ i, β i m C), (fun m C => 1 + ∑ i, κ i m C), ?_⟩
  intro δ hδ
  exact MeanBounds.finset_rescaled isOpen_univ.uniqueDiffOn s.coe_nonneg Finset.univ
    (fun i => (d i).mean hρ δ q) (fun _ => tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))
    (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) β κ (fun _ _ => le_rfl)
    (fun i _ => hm i δ hδ)
theorem finite_charted_mean_adjustment (hρ : 0 < ρ) (hτ : 0 < τ) (hs : 0 < (s : ℝ))
    (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q steps : ℕ)
    {H : SmallModes.Base → Tensor} {r₀ : ℝ} (hgap : r₀ < r)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, ‖H x - reference x‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (C m) H) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → τ / s + ε / τ ^ tensorLoss P ≤ η₀ →
      ∀ j ≤ steps,
        ContDiff ℝ ∞ (fixedTrial H (chartedFamilyMean d hρ δ q) j) ∧
        InTrialBall Set.univ reference r (fixedTrial H (chartedFamilyMean d hρ δ q) j) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (sizeBound L C β j m)
          (fixedTrial H (chartedFamilyMean d hρ δ q) j)) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
          (differenceBound L C β κ j m * (τ / s + ε / τ ^ tensorLoss P) ^ (j + 1))
          (fixedTrial H (chartedFamilyMean d hρ δ q) j +
            chartedFamilyMean d hρ δ q (fixedTrial H (chartedFamilyMean d hρ δ q) j) - H)) := by
  obtain ⟨β,κ,hm⟩ := charted_family_majorants d hρ hτ hs hτs hs1 hε hε1 hsmall q
  obtain ⟨η₀,hη₀,hη₁,ht⟩ := finite_substitution_uniform (B := β) (K := κ)
    isOpen_univ.uniqueDiffOn s.coe_nonneg hgap hC hH.contDiffOn (fun x _ => hH0 x) hbH steps
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro δ hδ hsmall' j hj
  have hη : 0 < τ / s + ε / τ ^ tensorLoss P :=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨ha,hb,hc,hd⟩ := ht _ (hm δ hδ) _ hη hsmall' j hj
  exact ⟨contDiffOn_univ.mp (by simpa only [trial_rescaledMean hη.ne'] using ha),
    by simpa only [trial_rescaledMean hη.ne'] using hb,
    by simpa only [trial_rescaledMean hη.ne'] using hc,
    by simpa only [trial_rescaledMean hη.ne', rescaledMean_self hη.ne'] using hd⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
    {K : ι → Compacts Base} {s : ℝ≥0}
    {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
lemma chartedFamilyMean_smooth (hρ : 0 < ρ) (δ : ℝ) (q : ℕ)
    (A : SmallModes.Base → Tensor) : ContDiff ℝ ∞ (chartedFamilyMean d hρ δ q A) :=
  ContDiff.sum (fun i _ => ((c i).combinedMeanField δ q ((d i).amplitude hρ A)).contDiff)
lemma charted_quadratic_mean_residual (hρ : 0 < ρ) {δ : ℝ}
    (hδ : δ ≠ 0) (hτ : τ ≠ 0) (q : ℕ) {A H : SmallModes.Base → Tensor}
    (hA : ContDiff ℝ ∞ A) (hH : ContDiff ℝ ∞ H)
    (hdecomp : chartedFamilyLeading d hρ A = A) {m : ℕ} {C : ℝ}
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C (A + chartedFamilyMean d hρ δ q A - H)) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (δ ^ 2 * C)
      (combinedQuadraticMean P ε G φ (fun i => (d i).freeAmplitude hρ δ q A) τ 0 - δ ^ 2 • H) := by
  have hh := hb.const_smul isOpen_univ.uniqueDiffOn
    ((hA.add (chartedFamilyMean_smooth d hρ δ q A)).sub hH).contDiffOn (δ ^ 2)
  rw [abs_of_nonneg (sq_nonneg δ)] at hh
  apply hh.congr
  intro x _
  rw [charted_family_zero_phase_identity d hρ hδ hτ q A, hdecomp]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_sub]
theorem finite_charted_adjusted_quadratic_mean (hρ : 0 < ρ) (hτ : 0 < τ)
    (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q steps : ℕ)
    {H : SmallModes.Base → Tensor} {r₀ : ℝ} (hgap : r₀ < r)
    {C : ℕ → ℝ} (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, ‖H x - reference x‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (C m) H)
    (hdecomp : ∀ A, ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
      chartedFamilyLeading d hρ A = A) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → τ / s + ε / τ ^ tensorLoss P ≤ η₀ →
      ∀ j ≤ steps, ∃ A : SmallModes.Base → Tensor, ContDiff ℝ ∞ A ∧
        InTrialBall Set.univ reference r A ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (sizeBound L C β j m) A) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
          (δ ^ 2 * (differenceBound L C β κ j m *
            (τ / s + ε / τ ^ tensorLoss P) ^ (j + 1)))
          (combinedQuadraticMean P ε G φ (fun i => (d i).freeAmplitude hρ δ q A) τ 0 - δ ^ 2 • H)) := by
  obtain ⟨β,κ,η₀,hη₀,hη₁,ht⟩ := finite_charted_mean_adjustment d hρ hτ hs hτs hs1
    hε hε1 hsmall q steps hgap hC hH hH0 hbH
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro δ hδ hη j hj
  obtain ⟨ha,hb,hc,hd⟩ := ht δ hδ hη j hj
  refine ⟨fixedTrial H (chartedFamilyMean d hρ δ q) j,ha,hb,hc,?_⟩
  intro m
  exact charted_quadratic_mean_residual d hρ hδ.ne' hτ.ne' q ha hH (hdecomp _ ha hb) (hd m)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem uniform_charted_family_majorants {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} (p : ι → ChartedMeanProfile P)
    {ρ R : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : ι → Base → ℝ} {K : ι → Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference), (∀ i, (p i).Fits (d i)) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r L
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (chartedFamilyMean d hρ δ q)) β κ := by
  classical
  choose β κ hm using fun i => uniform_charted_majorants (R := R) (p i) hρ q
  refine ⟨(fun m C => 1 + ∑ i, β i m C),(fun m C => 1 + ∑ i, κ i m C),?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  exact MeanBounds.finset_rescaled isOpen_univ.uniqueDiffOn s.coe_nonneg Finset.univ
    (fun i => (d i).mean hρ δ q) (fun _ => tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1))
    (tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)) β κ (fun _ _ => le_rfl)
    (fun i _ => hm i (d i) (hd i) hτ hs hτs hs1 hε hε1 hsmall δ hδ)
theorem uniform_finite_charted_quadratic_mean {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} (p : ι → ChartedMeanProfile P)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1) {ρ R r r₀ : ℝ}
    (hρ : 0 < ρ) (hgap : r₀ < r) (q steps : ℕ)
    {reference H : SmallModes.Base → Tensor} {C : ℕ → ℝ}
    (hC : ∀ m, 1 ≤ C m) (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, ‖H x - reference x‖ ≤ r₀)
    (hbH : ∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (C m) H) :
    let L := tensorOrder P + 1 + (q + 1) * (tensorOrder P + 1)
    ∃ β κ : ℕ → ℝ → ℝ, ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
      {K : ι → Compacts Base} {ε τ : ℝ}
      {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference), (∀ i, (p i).Fits (d i)) →
      0 < τ → τ ≤ s → 0 ≤ ε → ε ≤ 1 → τ / s + ε / τ ^ tensorLoss P ≤ η₀ →
      (∀ A, ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
        chartedFamilyLeading d hρ A = A) →
      ∀ δ : ℝ, 0 < δ → ∀ j ≤ steps, ∃ A : SmallModes.Base → Tensor,
        ContDiff ℝ ∞ A ∧ InTrialBall Set.univ reference r A ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (sizeBound L C β j m) A) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m
          (δ ^ 2 * (differenceBound L C β κ j m *
            (τ / s + ε / τ ^ tensorLoss P) ^ (j + 1)))
          (combinedQuadraticMean P ε G φ (fun i => (d i).freeAmplitude hρ δ q A) τ 0 - δ ^ 2 • H)) := by
  obtain ⟨β,κ,hm⟩ := uniform_charted_family_majorants (R := R) p hρ q
  obtain ⟨η₀,hη₀,hη₁,ht⟩ := finite_substitution_uniform (B := β) (K := κ)
    isOpen_univ.uniqueDiffOn s.coe_nonneg hgap hC hH.contDiffOn (fun x _ => hH0 x) hbH steps
  refine ⟨β,κ,η₀,hη₀,hη₁,?_⟩
  intro G hG φ K ε τ c d hd hτ hτs hε hε1 hsmall hdecomp δ hδ j hj
  have hη : 0 < τ / s + ε / τ ^ tensorLoss P :=
    add_pos_of_pos_of_nonneg (div_pos hτ hs) (div_nonneg hε (pow_nonneg hτ.le _))
  obtain ⟨ha,hb,hc,he⟩ := ht _
    (hm d hd hτ hs hτs hs1 hε hε1 (hsmall.trans hη₁) δ hδ) _ hη hsmall j hj
  have ha' : ContDiff ℝ ∞ (fixedTrial H (chartedFamilyMean d hρ δ q) j) :=
    contDiffOn_univ.mp (by simpa only [trial_rescaledMean hη.ne'] using ha)
  have hb' : InTrialBall Set.univ reference r (fixedTrial H (chartedFamilyMean d hρ δ q) j) := by
    simpa only [trial_rescaledMean hη.ne'] using hb
  refine ⟨fixedTrial H (chartedFamilyMean d hρ δ q) j,ha',hb',?_,?_⟩
  · simpa only [trial_rescaledMean hη.ne'] using hc
  · intro m
    apply charted_quadratic_mean_residual d hρ hδ.ne' hτ.ne' q ha' hH (hdecomp _ ha' hb')
    simpa only [trial_rescaledMean hη.ne', rescaledMean_self hη.ne'] using he m
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
public structure ChartedMeanFamilyData {n : ℕ} (P : Fin 3 → Fin n → Expression)
    (ε τ : ℝ) (s : ℝ≥0) (r ρ R : ℝ) (reference : SmallModes.Base → Tensor) where
  G : Base → Space
  smoothG : ContDiff ℝ ∞ G
  phase : Fin 3 → Base → ℝ
  support : Fin 3 → Compacts Base
  solver : ∀ j, PolynomialSolveData P ε G smoothG (phase j) (support j) τ s
  data : ∀ j, ChartedMeanData (solver j) r ρ R reference
namespace ChartedMeanFamilyData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ} {s : ℝ≥0}
  {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public def mean (d : ChartedMeanFamilyData P ε τ s r ρ R reference) (hρ : 0 < ρ)
    (δ : ℝ) (q : ℕ) : (SmallModes.Base → Tensor) → SmallModes.Base → Tensor :=
  chartedFamilyMean d.data hρ δ q
public def Fits (d : ChartedMeanFamilyData P ε τ s r ρ R reference)
    (p : Fin 3 → ChartedMeanProfile P) : Prop := ∀ j, (p j).Fits (d.data j)
lemma mean_smooth (d : ChartedMeanFamilyData P ε τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) :
    ContDiff ℝ ∞ (d.mean hρ δ q f) := chartedFamilyMean_smooth d.data hρ δ q f
public def quadraticMean (d : ChartedMeanFamilyData P ε τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) : SmallModes.Base → Tensor :=
  combinedQuadraticMean P ε d.G d.phase
    (fun j => (d.data j).freeAmplitude hρ δ q f) τ 0
end ChartedMeanFamilyData
theorem uniform_chartedFamilyData_majorants {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : Fin 3 → ChartedMeanProfile P) {ρ R : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    ∃ β κ : ℕ → ℝ → ℝ, ∀ {ε τ : ℝ} {s : ℝ≥0} {r : ℝ}
      {reference : SmallModes.Base → Tensor} (d : ChartedMeanFamilyData P ε τ s r ρ R reference),
      d.Fits p → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 < δ →
      MeanBounds Set.univ s reference r
        (tensorOrder P + 1 + (q+1)*(tensorOrder P+1))
        (rescaledMean (τ / s + ε / τ ^ tensorLoss P) (d.mean hρ δ q)) β κ := by
  obtain ⟨β,κ,h⟩ := uniform_charted_family_majorants (R := R) p hρ q
  refine ⟨β,κ,?_⟩
  intro ε τ s r reference d hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
  exact h d.data hd hτ hs hτs hs1 hε hε1 hsmall δ hδ
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.SmallModes
open WeightedEstimates
theorem ModeDomain.compact_reconstruction_bounds {G : Field 4} {Ω V K : Set Base}
    (h : ModeDomain G Ω) (hV : IsOpen V) (hK : IsCompact K)
    (hVK : V ⊆ K) (hKΩ : K ⊆ Ω) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ReconstructionCoefficientBound G V s m C := by
  let S : Base → Fin 8 → ℂ := fun x =>
    ![ClosedSurfaceR4.SmallModes.connectionX G dx dx x, ClosedSurfaceR4.SmallModes.connectionY G dx dx x,
      ClosedSurfaceR4.SmallModes.connectionX G dx dy x, ClosedSurfaceR4.SmallModes.connectionY G dx dy x,
      ClosedSurfaceR4.SmallModes.connectionX G dy dy x, ClosedSurfaceR4.SmallModes.connectionY G dy dy x,
      ClosedSurfaceR4.SmallModes.secondRatio G dx dx x, ClosedSurfaceR4.SmallModes.secondRatio G dx dy x]
  let T : Base → Fin 5 → Ambient 4 := fun x =>
    ![ClosedSurfaceR4.SmallModes.secondForm G dx dx x, ClosedSurfaceR4.SmallModes.secondForm G dx dy x,
      ClosedSurfaceR4.SmallModes.tangentDualX G x, ClosedSurfaceR4.SmallModes.tangentDualY G x, ClosedSurfaceR4.SmallModes.normalDual G x]
  have hS : ContDiffOn ℝ ∞ S Ω := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact h.connectionX dx dx
    · exact h.connectionY dx dx
    · exact h.connectionX dx dy
    · exact h.connectionY dx dy
    · exact h.connectionX dy dy
    · exact h.connectionY dy dy
    · exact h.secondRatio dx dx
    · exact h.secondRatio dx dy
  have hT : ContDiffOn ℝ ∞ T Ω := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact h.secondForm dx dx
    · exact h.secondForm dx dy
    · exact h.tangentDualX
    · exact h.tangentDualY
    · exact h.normalDual
  obtain ⟨B,hB,hb⟩ := compact_local_weighted_bound hV h.isOpen hK hVK hKΩ hS m
  obtain ⟨D,hD,hd⟩ := compact_local_weighted_bound hV h.isOpen hK hVK hKΩ hT m
  refine ⟨max B D, hB.trans (le_max_left _ _),?_⟩
  intro s hs hs1
  have hnonneg : 0 ≤ max B D := zero_le_one.trans (hB.trans (le_max_left _ _))
  have hb' := (hb s hs.le hs1).mono_const (le_max_left B D)
  have hd' := (hd s hs.le hs1).mono_const (le_max_right B D)
  have hscalar (i : Fin 8) := hb'.component hV.uniqueDiffOn hs.le hnonneg
    (hS.mono (hVK.trans hKΩ)) i
  have hvector (i : Fin 5) := hd'.component hV.uniqueDiffOn hs.le hnonneg
    (hT.mono (hVK.trans hKΩ)) i
  exact ⟨⟨⟨hscalar 0,hscalar 1,hscalar 2,hscalar 3,hscalar 4,hscalar 5,hscalar 6,hscalar 7⟩,
    hvector 0,hvector 1⟩,hvector 2,hvector 3,hvector 4⟩
end ClosedSurfaceR4.SmallModes
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes WeightedEstimates
lemma reconstruction_shrink_scale {G : Field 4} {U : Set SmallModes.Base}
    {s t C : ℝ} {m : ℕ} (h : ReconstructionCoefficientBound G U s m C)
    (ht : 0 ≤ t) (hts : t ≤ s) : ReconstructionCoefficientBound G U t m C :=
  ⟨⟨⟨h.xxX.shrink_scale ht hts,h.xxY.shrink_scale ht hts,
    h.xyX.shrink_scale ht hts,h.xyY.shrink_scale ht hts,
    h.yyX.shrink_scale ht hts,h.yyY.shrink_scale ht hts,
    h.ratioxx.shrink_scale ht hts,h.ratioxy.shrink_scale ht hts⟩,
    h.secondxx.shrink_scale ht hts,h.secondxy.shrink_scale ht hts⟩,
    h.dualx.shrink_scale ht hts,h.dualy.shrink_scale ht hts,h.dualn.shrink_scale ht hts⟩
public def Budgets.atScale {U V : Set SmallModes.Base} {F : RField 4}
    {ψ : SmallModes.Base → ℝ} {Q : SmallModes.Base → Tensor →L[ℝ] ℝ}
    {χ e : SmallModes.Base → SmallModes.Base}
    (d : Budgets U V 1 F ψ Q χ e) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Budgets U V s F ψ Q χ e where
  inv := d.inv
  chi := d.chi
  psi := d.psi
  forms := d.forms
  pull := d.pull
  normal := d.normal
  mode := d.mode
  inv_pos := d.inv_pos
  chi_pos := d.chi_pos
  psi_pos := d.psi_pos
  forms_pos := d.forms_pos
  pull_pos := d.pull_pos
  normal_pos := d.normal_pos
  mode_pos := d.mode_pos
  inv_bound := d.inv_bound
  chi_bound := d.chi_bound
  psi_bound := fun m => (d.psi_bound m).shrink_scale hs hs1
  forms_bound := fun m => (d.forms_bound m).shrink_scale hs hs1
  pull_bound := fun m => (d.pull_bound m).shrink_scale hs hs1
  normal_bound := fun m => (d.normal_bound m).shrink_scale hs hs1
  mode_bound := fun m => reconstruction_shrink_scale (d.mode_bound m) hs hs1
theorem compact_mean_budgets {U V ΩU ΩV KU KV : Set SmallModes.Base}
    (hU : IsOpen U) (hV : IsOpen V) (hΩU : IsOpen ΩU)
    (hKU : IsCompact KU) (hKV : IsCompact KV)
    (hUK : U ⊆ KU) (hVK : V ⊆ KV) (hKUΩ : KU ⊆ ΩU) (hKVΩ : KV ⊆ ΩV)
    {F : RField 4} (hF : ContDiff ℝ ∞ F) (hdom : RealModeDomain F ΩV)
    {ψ : SmallModes.Base → ℝ} {Q : SmallModes.Base → Tensor →L[ℝ] ℝ}
    {χ e : SmallModes.Base → SmallModes.Base}
    (hψ : ContDiffOn ℝ ∞ ψ ΩV) (hQ : ContDiffOn ℝ ∞ Q ΩV)
    (hχ : ContDiffOn ℝ ∞ χ ΩU) (he : ContDiffOn ℝ ∞ e ΩV)
    (hpull : ContDiffOn ℝ ∞ (pullbackField χ) ΩU) :
    Nonempty (Budgets U V 1 F ψ Q χ e) := by
  choose I hI hbI using fun m => compact_local_weighted_bound hV hdom.isOpen hKV hVK hKVΩ he m
  choose J hJ hbJ using fun m => compact_local_weighted_bound hU hΩU hKU hUK hKUΩ hχ m
  choose P hP hbP using fun m => compact_local_weighted_bound hV hdom.isOpen hKV hVK hKVΩ hψ m
  choose Qb hQb hbQ using fun m => compact_local_weighted_bound hV hdom.isOpen hKV hVK hKVΩ hQ m
  choose T hT hbT using fun m => compact_local_weighted_bound hU hΩU hKU hUK hKUΩ hpull m
  choose N hN hbN using fun m => compact_local_weighted_bound hV hdom.isOpen hKV hVK hKVΩ
    (contDiffOn_freeNormal hF hdom) m
  choose C hC hbC using fun m => (hdom.complexDomain hF).compact_reconstruction_bounds hV hKV hVK hKVΩ m
  refine ⟨{
    inv := I
    chi := J
    psi := P
    forms := Qb
    pull := T
    normal := N
    mode := C
    inv_pos := hI
    chi_pos := hJ
    psi_pos := hP
    forms_pos := hQb
    pull_pos := hT
    normal_pos := hN
    mode_pos := hC
    inv_bound := ?_
    chi_bound := ?_
    psi_bound := ?_
    forms_bound := ?_
    pull_bound := ?_
    normal_bound := ?_
    mode_bound := ?_
  }⟩
  · intro m j _ hj x hx
    simpa only [one_pow, one_mul] using hbI m 1 zero_le_one le_rfl j hj x hx
  · intro m j _ hj x hx
    simpa only [one_pow, one_mul] using hbJ m 1 zero_le_one le_rfl j hj x hx
  · exact fun m => hbP m 1 zero_le_one le_rfl
  · exact fun m => hbQ m 1 zero_le_one le_rfl
  · exact fun m => hbT m 1 zero_le_one le_rfl
  · exact fun m => hbN m 1 zero_le_one le_rfl
  · exact fun m => hbC m 1 zero_lt_one le_rfl
end ClosedSurfaceR4.PhaseMean
end
end

section
noncomputable section
open TopologicalSpace Set
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseMean
open RealModes
theorem LocalBounds.atScale {U V : Set SmallModes.Base} {s r ρ R : ℝ}
    {reference : SmallModes.Base → Tensor} {F : RField 4} {ψ : SmallModes.Base → ℝ}
    {Q : SmallModes.Base → Tensor →L[ℝ] ℝ} {χ e : SmallModes.Base → SmallModes.Base}
    (h : LocalBounds U V s r ρ R reference F ψ Q χ e) (t : ℝ) :
    LocalBounds U V t r ρ R reference F ψ Q χ e where
  openU := h.openU
  smoothF := h.smoothF
  domain := h.domain
  smoothPsi := h.smoothPsi
  smoothQ := h.smoothQ
  smoothChi := h.smoothChi
  smoothInv := h.smoothInv
  chiInto := h.chiInto
  invInto := h.invInto
  smoothPullback := h.smoothPullback
  margin := h.margin
theorem LocalBounds.atRadius {U V : Set SmallModes.Base} {s r r' ρ R : ℝ}
    {reference : SmallModes.Base → Tensor} {F : RField 4} {ψ : SmallModes.Base → ℝ}
    {Q : SmallModes.Base → Tensor →L[ℝ] ℝ} {χ e : SmallModes.Base → SmallModes.Base}
    (h : LocalBounds U V s r ρ R reference F ψ Q χ e) (hr : r' ≤ r) :
    LocalBounds U V s r' ρ R reference F ψ Q χ e := by
  refine { h with margin := ?_ }
  intro x hx
  have hm := h.margin x hx
  have hn : ‖Q x‖*r' ≤ ‖Q x‖*r := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
  constructor <;> linarith
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates
theorem unit_mean_data_uniform_family {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ} {K : Compacts Base}
    (c₀ : PolynomialSolveData P 0 G hG φ K 1 1)
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d₀ : ChartedMeanData c₀ r ρ R reference) :
    ∃ p : ChartedMeanProfile P, ∀ (ε τ : ℝ) (s : ℝ≥0) (r' : ℝ), r' ≤ r →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε → ε ≤ 1 →
      ∃ c : PolynomialSolveData P ε G hG φ K τ s,
      ∃ d : ChartedMeanData c r' ρ R reference,
        p.Fits d ∧ c.e = c₀.e ∧ (∀ x, d.cutoff x = d₀.cutoff x) ∧ d.form = d₀.form := by
  let I : ℕ → ℝ := fun m => d₀.budgets.inv (m+1)
  have hI (m : ℕ) : 1 ≤ I m := d₀.budgets.inv_pos (m+1)
  have hIb (m j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m+1) (x : SmallModes.Base) (hx : x ∈ c₀.e.target) :
      ‖iteratedFDerivWithin ℝ j c₀.e.symm c₀.e.target x‖ ≤ I m :=
    d₀.budgets.inv_bound (m+1) j hj hjm x hx
  obtain ⟨D,hD,hd⟩ := phaseChartPolynomialOperator_bounds c₀.openU c₀.openO d₀.compact d₀.subsetDomain
    P c₀.smoothP K c₀.supportU c₀.e c₀.smoothForward c₀.smoothInverse c₀.supportChart
    d₀.B d₀.F c₀.J I d₀.oneLEB d₀.nonnegF c₀.oneLEJ hI c₀.coordinates hIb
  let p : ChartedMeanProfile P := {
    U := c₀.U
    O := c₀.O
    Q := d₀.compactJets
    V := c₀.e.target
    openU := c₀.openU
    openO := c₀.openO
    openV := c₀.e.open_target
    compact := d₀.compact
    subsetDomain := d₀.subsetDomain
    smoothP := c₀.smoothP
    C := c₀.C
    D := D
    J := c₀.J
    inv := d₀.budgets.inv
    forms := d₀.budgets.forms
    psi := d₀.budgets.psi
    normal := d₀.budgets.normal
    B := d₀.B
    F := d₀.F
    nonnegC := c₀.nonnegC
    oneLEJ := c₀.oneLEJ
    oneLEInv := d₀.budgets.inv_pos
    oneLEForms := d₀.budgets.forms_pos
    oneLEPsi := d₀.budgets.psi_pos
    oneLENormal := d₀.budgets.normal_pos
    oneLEB := d₀.oneLEB
    nonnegF := d₀.nonnegF
  }
  refine ⟨p,?_⟩
  intro ε τ s r' hr hτ hs hτs hs1 hε hε1
  have hBj (m : ℕ) := (d₀.jetsBound m).shrink_scale s.coe_nonneg hs1
  have hFj (m : ℕ) (v : Fin 2) := (d₀.phaseBound m v).shrink_scale s.coe_nonneg hs1
  let c : PolynomialSolveData P ε G hG φ K τ s := {
    U := c₀.U
    O := c₀.O
    openU := c₀.openU
    openO := c₀.openO
    smoothP := c₀.smoothP
    mapsG := c₀.mapsG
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
    coefficients := fun m => reconstruction_shrink_scale (c₀.coefficients m) s.coe_nonneg hs1
    polynomial := hd G φ hG c₀.smoothPhase d₀.mapsJets s τ ε hτ hs hτs hs1 hε hε1 hBj hFj
  }
  let d : ChartedMeanData c r' ρ R reference := {
    cutoff := d₀.cutoff
    form := d₀.form
    localBounds := (d₀.localBounds.atScale s).atRadius hr
    budgets := d₀.budgets.atScale s s.coe_nonneg hs1
    compactJets := d₀.compactJets
    compact := d₀.compact
    subsetDomain := d₀.subsetDomain
    mapsJets := d₀.mapsJets
    B := d₀.B
    F := d₀.F
    oneLEB := d₀.oneLEB
    nonnegF := d₀.nonnegF
    jetsBound := hBj
    phaseBound := hFj
  }
  refine ⟨c,d,?_,rfl,(fun _ => rfl),rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean
lemma pullbackField_linearPhaseChart {ξ : Base} (hξ : ξ ≠ 0) {U : Set Base} (hU : IsOpen U)
    (x : Base) : pullbackField (linearPhaseChart ξ hξ U hU) x =
      pullback (phaseEquiv ξ hξ).toContinuousLinearMap := by
  change pullback (fderiv ℝ (phaseEquiv ξ hξ) x) = _
  rw [ContinuousLinearEquiv.fderiv]
theorem linear_phase_local_bounds {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {U : Set Base} (hU : IsOpen U) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ U, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ U, Good (realSecondTensor F x) ξ)
    {ψ : Base → ℝ} (hψ : ContDiff ℝ ∞ ψ) (Q : PhaseMean.Tensor →L[ℝ] ℝ)
    {s r ρ R : ℝ} {reference : Base → PhaseMean.Tensor}
    (hmargin : ∀ x ∈ U, ρ + ‖Q‖*r ≤ Q (reference x) ∧ Q (reference x) ≤ R - ‖Q‖*r) :
    LocalBounds U (linearPhaseChart ξ hξ U hU).target s r ρ R reference
      (F ∘ (linearPhaseChart ξ hξ U hU).symm) ψ (fun _ => Q)
      (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm := by
  have hsm := linearPhaseChart_smooth ξ hξ U hU
  refine {
    openU := hU
    smoothF := hF.comp hsm.2
    domain := linearPhaseChart_modeDomain hF hU hξ hImm hgood
    smoothPsi := hψ.contDiffOn
    smoothQ := contDiffOn_const
    smoothChi := hsm.1.contDiffOn
    smoothInv := hsm.2.contDiffOn
    chiInto := fun x hx => (linearPhaseChart ξ hξ U hU).map_source hx
    invInto := fun x hx => (linearPhaseChart ξ hξ U hU).map_target hx
    smoothPullback := ?_
    margin := ?_
  }
  · have he : pullbackField (linearPhaseChart ξ hξ U hU) =
        fun _ => pullback (phaseEquiv ξ hξ).toContinuousLinearMap :=
      funext (pullbackField_linearPhaseChart hξ hU)
    rw [he]
    exact contDiffOn_const
  · intro x hx
    exact hmargin _ ((linearPhaseChart ξ hξ U hU).map_target hx)
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean
theorem linear_phase_budgets {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ Ω, Good (realSecondTensor F x) ξ)
    {ψ : Base → ℝ} (hψ : ContDiff ℝ ∞ ψ) (Q : PhaseMean.Tensor →L[ℝ] ℝ) :
    Nonempty (Budgets U (linearPhaseChart ξ hξ U hU).target 1
      (F ∘ (linearPhaseChart ξ hξ U hU).symm) ψ (fun _ => Q)
      (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm) := by
  let L := phaseEquiv ξ hξ
  let V := L '' U
  let KV := L '' K
  let ΩV := L '' Ω
  have hV : IsOpen V := L.isOpenMap U hU
  have hKV : IsCompact KV := hK.image L.continuous
  have hVK : V ⊆ KV := image_mono hUK
  have hKVΩ : KV ⊆ ΩV := image_mono hKΩ
  have hmap : ContDiff ℝ ∞ (F ∘ L.symm) := hF.comp L.symm.contDiff
  have hdom : RealModeDomain (F ∘ L.symm) ΩV :=
    realModeDomain_phase hF hΩ hξ hImm hgood
  have hpull : ContDiffOn ℝ ∞ (pullbackField (linearPhaseChart ξ hξ U hU)) univ := by
    have hh : pullbackField (linearPhaseChart ξ hξ U hU) =
        fun _ => pullback (phaseEquiv ξ hξ).toContinuousLinearMap :=
      funext (pullbackField_linearPhaseChart hξ hU)
    rw [hh]
    exact contDiffOn_const
  exact compact_mean_budgets hU hV isOpen_univ hK hKV hUK hVK (subset_univ K) hKVΩ
    hmap hdom hψ.contDiffOn contDiffOn_const
    (linearPhaseChart_smooth ξ hξ U hU).1.contDiffOn
    (linearPhaseChart_smooth ξ hξ U hU).2.contDiffOn hpull
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes WeightedEstimates
theorem GoodPhaseChart.uniform_mode_bounds {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {φ : Base → ℝ} (c : GoodPhaseChart F φ) :
    ∃ (ρ : ℝ) (D E : ℕ → ℝ), 0 < ρ ∧ (∀ m, 1 ≤ D m) ∧ (∀ m, 1 ≤ E m) ∧
      ∀ (G : RField 4), ContDiff ℝ ∞ G → ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀ (G-F) →
      RealModeDomain (G ∘ c.chart.symm) c.chart.target ∧
      ∀ (m : ℕ) (s C : ℝ), 0 < s → 1 ≤ C →
        WeightedBound c.chart.target s m C (realTwoJet (G ∘ c.chart.symm)) →
        ReconstructionCoefficientBound (fun p => complexify ((G ∘ c.chart.symm) p))
          c.chart.target s m ((m.factorial : ℝ) * D m * C^m) ∧
        WeightedBound c.chart.target s m ((m.factorial : ℝ) * E m * C^m)
          (freeNormal (G ∘ c.chart.symm)) := by
  obtain ⟨ρ,Q,hρ,hQ,hQa,hnear⟩ := c.uniform_jet_neighborhood hF
  choose D hD hd using fun m => compact_real_reconstruction_bounds c.chart.open_target
    admissibleRealJets_domain hQ hQa m
  choose E hE he using fun m => compact_freeNormal_bound c.chart.open_target
    admissibleRealJets_domain hQ hQa m
  refine ⟨ρ,D,E,hρ,hD,hE,?_⟩
  intro G hG C₀ hC₀ hCρ hb
  obtain ⟨hmap,hdom⟩ := hnear G hG C₀ hC₀ hCρ hb
  refine ⟨hdom,?_⟩
  intro m s C hs hC hj
  exact ⟨hd m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj,
    he m (G ∘ c.chart.symm) s C hs hC (hG.comp c.smoothInverse) hmap hj⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set
open scoped ContDiff
namespace ClosedSurfaceR4.PhaseMean
open SmallModes RealModes
public structure BudgetProfiles where
  inv : ℕ → ℝ
  chi : ℕ → ℝ
  psi : ℕ → ℝ
  forms : ℕ → ℝ
  pull : ℕ → ℝ
  normal : ℕ → ℝ
  mode : ℕ → ℝ
  inv_pos : ∀ m, 1 ≤ inv m
  chi_pos : ∀ m, 1 ≤ chi m
  psi_pos : ∀ m, 1 ≤ psi m
  forms_pos : ∀ m, 1 ≤ forms m
  pull_pos : ∀ m, 1 ≤ pull m
  normal_pos : ∀ m, 1 ≤ normal m
  mode_pos : ∀ m, 1 ≤ mode m
public def Budgets.profiles {U V : Set Base} {s : ℝ} {F : RField 4}
    {ψ : Base → ℝ} {Q : Base → Tensor →L[ℝ] ℝ} {χ e : Base → Base}
    (d : Budgets U V s F ψ Q χ e) : BudgetProfiles where
  inv := d.inv
  chi := d.chi
  psi := d.psi
  forms := d.forms
  pull := d.pull
  normal := d.normal
  mode := d.mode
  inv_pos := d.inv_pos
  chi_pos := d.chi_pos
  psi_pos := d.psi_pos
  forms_pos := d.forms_pos
  pull_pos := d.pull_pos
  normal_pos := d.normal_pos
  mode_pos := d.mode_pos
end ClosedSurfaceR4.PhaseMean
namespace ClosedSurfaceR4.PhaseGeometry
open SmallModes RealModes PhaseMean WeightedEstimates
theorem uniform_linear_phase_budgets_all_profiles {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ Ω, Good (realSecondTensor F x) ξ)
    {ψ : Base → ℝ} (hψ : ContDiff ℝ ∞ ψ) (Q : PhaseMean.Tensor →L[ℝ] ℝ)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (H : ℕ → ℝ), (∀ m, 1 ≤ H m) →
    ∃ b : BudgetProfiles,
      ∀ (G : RField 4), ContDiff ℝ ∞ G → ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀ (G-F) →
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (H m)
        (realTwoJet (G ∘ (linearPhaseChart ξ hξ U hU).symm))) →
      RealModeDomain (G ∘ (linearPhaseChart ξ hξ U hU).symm)
        (linearPhaseChart ξ hξ U hU).target ∧
      ∃ d : Budgets U (linearPhaseChart ξ hξ U hU).target s
        (G ∘ (linearPhaseChart ξ hξ U hU).symm) ψ (fun _ => Q)
        (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm,
        d.profiles = b := by
  let L := phaseEquiv ξ hξ
  let V := (linearPhaseChart ξ hξ U hU).target
  let KV := L '' K
  let ΩV := L '' Ω
  have hV : IsOpen V := (linearPhaseChart ξ hξ U hU).open_target
  have hKV : IsCompact KV := hK.image L.continuous
  have hVK : V ⊆ KV := image_mono hUK
  have hsm := linearPhaseChart_smooth ξ hξ U hU
  let c : GoodPhaseChart F (phaseLinear ξ) := {
    chart := linearPhaseChart ξ hξ U hU
    phase := linearPhaseChart_phase ξ hξ U hU
    smooth := hsm.1
    smoothInverse := hsm.2
    sourceCompact := ⟨K,hK⟩
    targetCompact := ⟨KV,hKV⟩
    domain := ΩV
    sourceBound := hUK
    targetBound := hVK
    targetInside := image_mono hKΩ
    good := realModeDomain_phase hF hΩ hξ hImm hgood
  }
  obtain ⟨ρ,D,E,hρ,hD,hE,hnear⟩ := c.uniform_mode_bounds hF
  have hpull : ContDiffOn ℝ ∞ (pullbackField (linearPhaseChart ξ hξ U hU)) univ := by
    have hh : pullbackField (linearPhaseChart ξ hξ U hU) =
        fun _ => pullback (phaseEquiv ξ hξ).toContinuousLinearMap :=
      funext (pullbackField_linearPhaseChart hξ hU)
    rw [hh]
    exact contDiffOn_const
  choose I hI hbI using fun m => compact_local_weighted_bound hV isOpen_univ hKV
    hVK (subset_univ KV) hsm.2.contDiffOn m
  choose J hJ hbJ using fun m => compact_local_weighted_bound hU isOpen_univ hK
    hUK (subset_univ K) hsm.1.contDiffOn m
  choose P hP hbP using fun m => compact_local_weighted_bound hV isOpen_univ hKV
    hVK (subset_univ KV) hψ.contDiffOn m
  choose Qb hQb hbQ using fun m => compact_local_weighted_bound hV isOpen_univ hKV
    hVK (subset_univ KV) (show ContDiffOn ℝ ∞ (fun _ : Base => Q) univ from
      contDiffOn_const) m
  choose T hT hbT using fun m => compact_local_weighted_bound hU isOpen_univ hK
    hUK (subset_univ K) hpull m
  refine ⟨ρ,hρ,?_⟩
  intro H hH
  have hfactor (A : ℕ → ℝ) (hA : ∀ m, 1 ≤ A m) (m : ℕ) :
      1 ≤ (m.factorial : ℝ) * A m * H m ^ m := by
    have hf : (1 : ℝ) ≤ (m.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hf (hA m)) (one_le_pow₀ (hH m))
  let b : BudgetProfiles := {
    inv := I
    chi := J
    psi := P
    forms := Qb
    pull := T
    normal := fun m => (m.factorial : ℝ) * E m * H m ^ m
    mode := fun m => (m.factorial : ℝ) * D m * H m ^ m
    inv_pos := hI
    chi_pos := hJ
    psi_pos := hP
    forms_pos := hQb
    pull_pos := hT
    normal_pos := hfactor E hE
    mode_pos := hfactor D hD
  }
  refine ⟨b,?_⟩
  intro G hG C₀ hC₀ hCρ hb s hs hs1 hjet
  obtain ⟨hdom,hmodes⟩ := hnear G hG C₀ hC₀ hCρ hb
  refine ⟨hdom, {
    inv := b.inv
    chi := b.chi
    psi := b.psi
    forms := b.forms
    pull := b.pull
    normal := b.normal
    mode := b.mode
    inv_pos := b.inv_pos
    chi_pos := b.chi_pos
    psi_pos := b.psi_pos
    forms_pos := b.forms_pos
    pull_pos := b.pull_pos
    normal_pos := b.normal_pos
    mode_pos := b.mode_pos
    inv_bound := ?_
    chi_bound := ?_
    psi_bound := fun m => hbP m s hs.le hs1
    forms_bound := fun m => hbQ m s hs.le hs1
    pull_bound := fun m => hbT m s hs.le hs1
    normal_bound := fun m => (hmodes m s (H m) hs (hH m) (hjet m)).2
    mode_bound := fun m => (hmodes m s (H m) hs (hH m) (hjet m)).1
  }, rfl⟩
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbI m 1 zero_le_one le_rfl j hj x hx
  · intro m j _ hj x hx
    simpa only [one_pow,one_mul] using hbJ m 1 zero_le_one le_rfl j hj x hx
theorem uniform_linear_phase_budgets {F : RField 4} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω) {ξ : Base} (hξ : ξ ≠ 0)
    (hImm : ∀ x ∈ Ω, Function.Injective (fderiv ℝ F x))
    (hgood : ∀ x ∈ Ω, Good (realSecondTensor F x) ξ)
    {ψ : Base → ℝ} (hψ : ContDiff ℝ ∞ ψ) (Q : PhaseMean.Tensor →L[ℝ] ℝ)
    (H : ℕ → ℝ) (hH : ∀ m, 1 ≤ H m) :
    ∃ (ρ : ℝ) (b : BudgetProfiles), 0 < ρ ∧
      ∀ (G : RField 4), ContDiff ℝ ∞ G → ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀ (G-F) →
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (H m)
        (realTwoJet (G ∘ (linearPhaseChart ξ hξ U hU).symm))) →
      RealModeDomain (G ∘ (linearPhaseChart ξ hξ U hU).symm)
        (linearPhaseChart ξ hξ U hU).target ∧
      ∃ d : Budgets U (linearPhaseChart ξ hξ U hU).target s
        (G ∘ (linearPhaseChart ξ hξ U hU).symm) ψ (fun _ => Q)
        (linearPhaseChart ξ hξ U hU) (linearPhaseChart ξ hξ U hU).symm,
        d.profiles = b := by
  obtain ⟨ρ,hρ,hall⟩ := uniform_linear_phase_budgets_all_profiles hF hΩ hU hK hUK hKΩ
    hξ hImm hgood hψ Q
  obtain ⟨b,hb⟩ := hall H hH
  exact ⟨ρ,b,hρ,hb⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.WeightedEstimates
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem directional_of_prefix {U : Set E} (hU : IsOpen U)
    {f : E → V} (hf : ContDiff ℝ ∞ f) {s C : ℝ} {m : ℕ}
    (hs : 0 < s) (hC : 0 ≤ C)
    (hb : ∀ j ≤ m+1, WeightedBound U 1 j (C/s^(j-1)) f)
    (v : E) (hv : ‖v‖ ≤ 1) :
    WeightedBound U s m C (fun x => fderiv ℝ f x v) := by
  intro j hj x hx
  have hh := ((hb (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn v)
    j le_rfl x hx
  simp only [one_pow,one_mul,div_one,Nat.add_sub_cancel] at hh
  calc
    _ ≤ s^j*(‖v‖*(C/s^j)) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _ = ‖v‖*C := by field_simp
    _ ≤ C := mul_le_of_le_one_left hC hv
end ClosedSurfaceR4.WeightedEstimates
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
theorem jet_lowWord_bound {U : Set Base} (hU : IsOpen U)
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) {s C : ℝ} {m : ℕ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    (hb : ∀ j ≤ m+2, WeightedBound U 1 j (C/s^(j-2)) G)
    (w : Fin 7) (a : Fin 4) :
    WeightedBound U s m C (fun p => jet G (lowWord w) a p) := by
  let f : Base → ℝ := fun p => G p a
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mp hG a
  have hp (j : ℕ) (hj : j ≤ m+2) : WeightedBound U 1 j (C/s^(j-2)) f :=
    (hb j hj).component hU.uniqueDiffOn zero_le_one
      (div_nonneg hC (pow_nonneg hs.le _)) hG.contDiffOn a
  have hzero : WeightedBound U s m C f := by
    intro j hj x hx
    have hh := hp j (by omega) j le_rfl x hx
    simp only [one_pow,one_mul] at hh
    calc
      _ ≤ s^j*(C/s^(j-2)) := mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
      _ ≤ s^j*(C/s^j) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hC (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (Nat.sub_le _ _))) (pow_nonneg hs.le _)
      _ = C := by field_simp
  have hunit (v : Fin 2) : ‖coordinateVector v‖ = 1 := by
    simp only [coordinateVector,Pi.norm_single,norm_one]
  have hfirst (v : Fin 2) (j : ℕ) (hj : j ≤ m+1) :
      WeightedBound U 1 j (C/s^(j-1)) (fun x => fderiv ℝ f x (coordinateVector v)) := by
    have hh := (hp (j+1) (by omega)).directional hU zero_lt_one hf.contDiffOn (coordinateVector v)
    have he : j+1-2 = j-1 := by omega
    simpa only [hunit,one_mul,div_one,he] using hh
  have hone (v : Fin 2) :
      WeightedBound U s m C (fun x => fderiv ℝ f x (coordinateVector v)) := by
    apply directional_of_prefix hU hf hs hC _ (coordinateVector v) (hunit v).le
    intro j hj
    apply (hp j (by omega)).mono_const
    exact div_le_div_of_nonneg_left hC (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 (by omega))
  have htwo (v v' : Fin 2) : WeightedBound U s m C
      (fun x => fderiv ℝ (fun y => fderiv ℝ f y (coordinateVector v')) x (coordinateVector v)) :=
    directional_of_prefix hU
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      hs hC (hfirst v') (coordinateVector v) (hunit v).le
  fin_cases w
  · exact hzero
  · exact hone 0
  · exact hone 1
  · exact htwo 0 0
  · exact htwo 0 1
  · exact htwo 1 0
  · exact htwo 1 1
theorem bounded_lowJet_prefix {U : Set Base} (hU : IsOpen U)
    (K : Compacts Base) (hUK : U ⊆ K) (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (G : Base → Space), ContDiff ℝ ∞ G → ∀ s C : ℝ,
      0 < s → s ≤ 1 → 0 ≤ C →
      (∀ j ≤ m+2, WeightedBound U 1 j (C/s^(j-2)) G) →
      WeightedBound U s m (D+C) (lowJet G) := by
  obtain ⟨D,hD,hd⟩ := compact_local_weighted_bound hU isOpen_univ K.isCompact hUK
    (subset_univ _) (contDiff_id : ContDiff ℝ ∞ (id : Base → Base)).contDiffOn m
  refine ⟨D,hD,?_⟩
  intro G hG s C hs hs1 hC hb
  apply WeightedBound.pi hU.uniqueDiffOn hs (by linarith)
  · intro i
    exact (contDiff_pi.mp (lowJet_smooth hG) i).contDiffOn
  · intro i
    cases i with
    | inl i =>
      exact ((hd s hs.le hs1).component hU.uniqueDiffOn hs.le
        (zero_le_one.trans hD) contDiff_id.contDiffOn i).mono_const (by linarith)
    | inr i =>
      exact (jet_lowWord_bound hU hG hs hs1 hC hb i.1 i.2).mono_const (by linarith)
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
theorem bounded_lowJet_range {U : Set Base} (hU : IsOpen U)
    (K : Compacts Base) (hUK : U ⊆ K) {C : ℝ} (hC : 0 ≤ C) :
    ∃ Q : Set LowJet, IsCompact Q ∧ ∀ (G : Base → Space), ContDiff ℝ ∞ G →
      WeightedBound U 1 2 C G → MapsTo (lowJet G) U Q := by
  obtain ⟨D,_,hd⟩ := bounded_lowJet_prefix hU K hUK 0
  refine ⟨Metric.closedBall 0 (D+C),isCompact_closedBall _ _,?_⟩
  intro G hG hb p hp
  have hj := hd G hG 1 C zero_lt_one le_rfl hC (fun j hj => by
    simpa only [one_pow,div_one] using hb.mono_order (by omega : j ≤ 2))
  simpa only [Metric.mem_closedBall,dist_zero_right] using hj.norm_le hp
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean SmallModes
lemma phaseChartPolynomialOperator_zero {n : ℕ} {U : Set Base} {O : Set LowJet}
    {G : Base → Space} (hO : IsOpen O) (hU : IsOpen U)
    (P : Fin 3 → Fin n → Expression) (hP : ∀ k l, (P k l).SmoothCoeffs O)
    (hG : ContDiff ℝ ∞ G) (hQ : Set.MapsTo (lowJet G) U O)
    (K : Compacts Base) (hKU : (K : Set Base) ⊆ U)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (τ : ℝ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source) :
    phaseChartPolynomialOperator hO hU P hP hG hQ K hKU hφ τ 0 e he hi hKe = 0 := by
  have hz : tensorConjugatedLM hO hU P hP hG hQ K hKU hφ τ 0 0 = 0 := by
    ext Z x k
    simp [tensorConjugatedLM,tupleSupportedLM,conjugatedLM]
    rfl
  simp only [phaseChartPolynomialOperator,phaseCoordinatePolynomialOperator,hz,
    transportSupportedLM,chartTensorTransportLM,LinearMap.zero_comp,LinearMap.comp_zero]
namespace PolynomialSolveData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ} {K : Compacts Base}
public def atUnperturbedScale (c : PolynomialSolveData P 0 G hG φ K 1 1)
    (τ : ℝ) (s : ℝ≥0) (hs : s ≤ 1) : PolynomialSolveData P 0 G hG φ K τ s where
  U := c.U
  O := c.O
  openU := c.openU
  openO := c.openO
  smoothP := c.smoothP
  mapsG := c.mapsG
  supportU := c.supportU
  smoothPhase := c.smoothPhase
  e := c.e
  smoothForward := c.smoothForward
  smoothInverse := c.smoothInverse
  supportChart := c.supportChart
  phase := c.phase
  smoothMap := c.smoothMap
  domain := c.domain
  C := c.C
  D := fun _ => 0
  J := c.J
  nonnegC := c.nonnegC
  nonnegD := fun _ => le_rfl
  oneLEJ := c.oneLEJ
  coordinates := c.coordinates
  coefficients := fun m => reconstruction_shrink_scale (c.coefficients m) s.coe_nonneg hs
  polynomial := by
    intro m Z
    rw [phaseChartPolynomialOperator_zero]
    simp only [LinearMap.zero_apply,map_zero,zero_div,zero_mul,le_refl]
@[simp] lemma atUnperturbedScale_e (c : PolynomialSolveData P 0 G hG φ K 1 1)
    (τ : ℝ) (s : ℝ≥0) (hs : s ≤ 1) : (c.atUnperturbedScale τ s hs).e = c.e := rfl
@[simp] lemma atUnperturbedScale_C (c : PolynomialSolveData P 0 G hG φ K 1 1)
    (τ : ℝ) (s : ℝ≥0) (hs : s ≤ 1) : (c.atUnperturbedScale τ s hs).C = c.C := rfl
@[simp] lemma atUnperturbedScale_J (c : PolynomialSolveData P 0 G hG φ K 1 1)
    (τ : ℝ) (s : ℝ≥0) (hs : s ≤ 1) : (c.atUnperturbedScale τ s hs).J = c.J := rfl
end PolynomialSolveData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates PhaseMean RealModes
public def emptyMetricPolynomial : Fin 3 → Fin 0 → Expression := fun _ => Fin.elim0
theorem geometric_unperturbed_solver
    {G : Base → Space} (hG : ContDiff ℝ ∞ G) (K : Compacts Base)
    {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : OpenPartialHomeomorph SmallModes.Base SmallModes.Base)
    (he : ContDiff ℝ ∞ e) (hi : ContDiff ℝ ∞ e.symm)
    (hKe : (modeSupport K : Set SmallModes.Base) ⊆ e.source)
    (hphase : ∀ x ∈ e.source, (e x).1 = coordinatePhase φ x)
    {KE KV Ω : Set SmallModes.Base}
    (hKE : IsCompact KE) (hKV : IsCompact KV)
    (hEK : e.source ⊆ KE) (hVK : e.target ⊆ KV) (hKVΩ : KV ⊆ Ω)
    (hdom : RealModeDomain ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) Ω) :
    ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K 1 1,
      c.e = e ∧ (∀ m, c.D m = 0) := by
  have hmap : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) :=
    (hG.comp planeCoordinateIsometry.symm.contDiff).comp hi
  choose J hJ hj using fun m => compact_local_weighted_bound e.open_source isOpen_univ
    hKE hEK (subset_univ KE) he.contDiffOn m
  choose C hC hc using fun m => (hdom.complexDomain hmap).compact_reconstruction_bounds
    e.open_target hKV hVK hKVΩ (m+1)
  have hdomain : RealModeDomain ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) e.target :=
    ⟨e.open_target,fun x hx => hdom.determinant x (hKVΩ (hVK hx)),
      fun x hx => hdom.good x (hKVΩ (hVK hx))⟩
  have hP : ∀ k l, (emptyMetricPolynomial k l).SmoothCoeffs univ := fun _ l => Fin.elim0 l
  refine ⟨{
    U := univ
    O := univ
    openU := isOpen_univ
    openO := isOpen_univ
    smoothP := hP
    mapsG := mapsTo_univ _ _
    supportU := subset_univ _
    smoothPhase := hφ
    e := e
    smoothForward := he.contDiffOn
    smoothInverse := hi.contDiffOn
    supportChart := hKe
    phase := hphase
    smoothMap := hmap
    domain := hdomain.complexDomain hmap
    C := C
    D := fun _ => 0
    J := J
    nonnegC := fun m => zero_le_one.trans (hC m)
    nonnegD := fun _ => le_rfl
    oneLEJ := hJ
    coordinates := ?_
    coefficients := fun m => hc m 1 zero_lt_one le_rfl
    polynomial := ?_
  },rfl,fun _ => rfl⟩
  · intro m j _ hjm x hx
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  · intro m Z
    rw [phaseChartPolynomialOperator_zero]
    simp
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes PhaseMean PhaseGeometry
@[simp] lemma tensorOrder_emptyMetricPolynomial : tensorOrder emptyMetricPolynomial = 0 := by
  simp [tensorOrder,order,emptyMetricPolynomial]
theorem uniform_linear_charted_mean_data_all_profiles
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set SmallModes.Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω)
    {ξ : SmallModes.Base} (hξ : ξ ≠ 0)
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
    (hmargin : ∀ x ∈ U, ρ + ‖Q‖*r ≤ Q (reference x) ∧
      Q (reference x) ≤ R - ‖Q‖*r)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (H Pjet : ℕ → ℝ),
      (∀ m, 1 ≤ H m) → (∀ m, 0 ≤ Pjet m) →
      ∃ p : ChartedMeanProfile emptyMetricPolynomial,
      p.U = U₀ ∧ p.O = univ ∧ (∀ m, p.D m = 0) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
        0 ≤ C₀ → C₀ < ρ₀ →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
          ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (H m)
          (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
            (linearPhaseChart ξ hξ U hU).symm))) →
        (∀ m j, j ≤ m+2 → WeightedBound U₀ 1 j
          (Pjet m / (s : ℝ)^(j-2)) G) →
        ∀ τ : ℝ, ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ S τ s,
          ∃ d : ChartedMeanData c r ρ R reference,
            p.Fits d ∧ c.e = linearPhaseChart ξ hξ U hU ∧
              (∀ x, d.cutoff x = ψ x) ∧ d.form = fun _ => Q := by
  classical
  have hFc : ContDiff ℝ ∞ (F ∘ planeCoordinateIsometry.symm) :=
    hF.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨ρ₀,hρ₀,hall⟩ := uniform_linear_phase_budgets_all_profiles hFc hΩ hU hK hUK hKΩ
    hξ hImm hgood ψ.contDiff Q
  refine ⟨ρ₀,hρ₀,?_⟩
  intro H Pjet hH hPjet
  obtain ⟨b,hb⟩ := hall H hH
  choose D hD hd using fun m => bounded_lowJet_prefix hU₀ K₀ hU₀K m
  obtain ⟨Qjet,hQjet,hQrange⟩ := bounded_lowJet_range hU₀ K₀ hU₀K (hPjet 0)
  have hφderiv (v : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (coordinateVector v)) :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  choose A hA ha using fun (m : ℕ) (v : Fin 2) => compact_local_weighted_bound
    hU₀ isOpen_univ K₀.isCompact hU₀K (subset_univ _) (hφderiv v).contDiffOn m
  let B : ℕ → ℝ := fun m => D m + Pjet m
  let Ph : ℕ → ℝ := fun m => ∑ v : Fin 2, A m v
  have hB (m : ℕ) : 1 ≤ B m := (hD m).trans (le_add_of_nonneg_right (hPjet m))
  have hPh (m : ℕ) : 0 ≤ Ph m :=
    Finset.sum_nonneg (fun v _ => zero_le_one.trans (hA m v))
  have hP : ∀ k l, (emptyMetricPolynomial k l).SmoothCoeffs univ :=
    fun _ l => Fin.elim0 l
  let e := linearPhaseChart ξ hξ U hU
  have he := linearPhaseChart_smooth ξ hξ U hU
  let p : ChartedMeanProfile emptyMetricPolynomial := {
    U := U₀
    O := univ
    Q := Qjet
    V := e.target
    openU := hU₀
    openO := isOpen_univ
    openV := e.open_target
    compact := hQjet
    subsetDomain := subset_univ _
    smoothP := hP
    C := fun m => b.mode (m+1)
    D := fun _ => 0
    J := b.chi
    inv := b.inv
    forms := b.forms
    psi := b.psi
    normal := b.normal
    B := B
    F := Ph
    nonnegC := fun m => zero_le_one.trans (b.mode_pos (m+1))
    oneLEJ := b.chi_pos
    oneLEInv := b.inv_pos
    oneLEForms := b.forms_pos
    oneLEPsi := b.psi_pos
    oneLENormal := b.normal_pos
    oneLEB := hB
    nonnegF := hPh
  }
  refine ⟨p,rfl,rfl,(fun _ => rfl),?_⟩
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ
  have hGc : ContDiff ℝ ∞ (G ∘ planeCoordinateIsometry.symm) :=
    hG.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨hdom,d₀,hprofiles⟩ := hb (G ∘ planeCoordinateIsometry.symm) hGc C₀
    hC₀ hCρ hclose s hs hs1 hjet
  have hmode : d₀.mode = b.mode := congrArg BudgetProfiles.mode hprofiles
  have hchi : d₀.chi = b.chi := congrArg BudgetProfiles.chi hprofiles
  have hinv : d₀.inv = b.inv := congrArg BudgetProfiles.inv hprofiles
  have hforms : d₀.forms = b.forms := congrArg BudgetProfiles.forms hprofiles
  have hpsi : d₀.psi = b.psi := congrArg BudgetProfiles.psi hprofiles
  have hnormal : d₀.normal = b.normal := congrArg BudgetProfiles.normal hprofiles
  have hmap : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.symm) :=
    hGc.comp he.2
  let c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ S τ s := {
    U := U₀
    O := univ
    openU := hU₀
    openO := isOpen_univ
    smoothP := hP
    mapsG := mapsTo_univ _ _
    supportU := hSU₀
    smoothPhase := hφ
    e := e
    smoothForward := he.1.contDiffOn
    smoothInverse := he.2.contDiffOn
    supportChart := hS
    phase := by
      intro x _
      rw [hphase]
      exact linearPhaseChart_phase ξ hξ U hU x
    smoothMap := hmap
    domain := hdom.complexDomain hmap
    C := fun m => b.mode (m+1)
    D := fun _ => 0
    J := b.chi
    nonnegC := fun m => zero_le_one.trans (b.mode_pos (m+1))
    nonnegD := fun _ => le_rfl
    oneLEJ := b.chi_pos
    coordinates := by
      intro m j hj hjm x hx
      have hxU : x ∈ U := by simpa only [e,linearPhaseChart_source] using hx
      simpa only [e,linearPhaseChart_source,hchi] using d₀.chi_bound m j hj hjm x hxU
    coefficients := by
      intro m
      simpa only [e,hmode,Function.comp_def] using d₀.mode_bound (m+1)
    polynomial := by
      intro m Z
      have hsS : (modeSupport S : Set SmallModes.Base) ⊆ e.source := hS
      have hz := phaseChartPolynomialOperator_zero isOpen_univ hU₀ emptyMetricPolynomial hP hG
        (mapsTo_univ _ _) S hSU₀ hφ τ e he.1.contDiffOn he.2.contDiffOn hsS
      rw [hz]
      simp
  }
  have hpull : ContDiffOn ℝ ∞ (pullbackField e) U := by
    have hh : pullbackField e = fun _ => pullback (phaseEquiv ξ hξ).toContinuousLinearMap :=
      funext (pullbackField_linearPhaseChart hξ hU)
    rw [hh]
    exact contDiffOn_const
  let loc : LocalBounds U e.target s r ρ R reference c.realMap ψ (fun _ => Q) e e.symm := {
    openU := hU
    smoothF := hmap
    domain := hdom
    smoothPsi := ψ.contDiff.contDiffOn
    smoothQ := contDiffOn_const
    smoothChi := he.1.contDiffOn
    smoothInv := he.2.contDiffOn
    chiInto := fun x hx => e.map_source hx
    invInto := fun x hx => e.map_target hx
    smoothPullback := hpull
    margin := fun x hx => hmargin _ (e.map_target hx)
  }
  have hjetRange : MapsTo (lowJet G) U₀ Qjet := by
    apply hQrange G hG
    simpa only [Nat.sub_self,pow_zero,div_one] using hpref 0 2 (by omega)
  let d : ChartedMeanData c r ρ R reference := {
    cutoff := ψ
    form := fun _ => Q
    localBounds := loc
    budgets := d₀
    compactJets := Qjet
    compact := hQjet
    subsetDomain := subset_univ _
    mapsJets := hjetRange
    B := B
    F := Ph
    oneLEB := hB
    nonnegF := hPh
    jetsBound := by
      intro m
      simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero] using
        hd m G hG s (Pjet m) hs hs1 (hPjet m) (hpref m)
    phaseBound := by
      intro m v
      have hv : A m v ≤ Ph m := Finset.single_le_sum
        (fun w _ => zero_le_one.trans (hA m w)) (Finset.mem_univ v)
      simpa only [tensorOrder_emptyMetricPolynomial,Nat.add_zero] using
        (ha m v s s.coe_nonneg hs1).mono_const hv
  }
  refine ⟨c,d,?_,rfl,(fun _ => rfl),rfl⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,hinv,hforms,hpsi,hnormal,rfl,rfl,rfl⟩
theorem uniform_linear_charted_mean_data
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    {Ω U K : Set SmallModes.Base} (hΩ : IsOpen Ω) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) (hKΩ : K ⊆ Ω)
    {ξ : SmallModes.Base} (hξ : ξ ≠ 0)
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
    (hmargin : ∀ x ∈ U, ρ + ‖Q‖*r ≤ Q (reference x) ∧
      Q (reference x) ≤ R - ‖Q‖*r)
    (H Pjet : ℕ → ℝ) (hH : ∀ m, 1 ≤ H m) (hPjet : ∀ m, 0 ≤ Pjet m) :
    ∃ (ρ₀ : ℝ) (p : ChartedMeanProfile emptyMetricPolynomial),
      0 < ρ₀ ∧ p.U = U₀ ∧ p.O = univ ∧ (∀ m, p.D m = 0) ∧
      ∀ (G : Base → Space) (hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
        0 ≤ C₀ → C₀ < ρ₀ →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
          ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, WeightedBound (linearPhaseChart ξ hξ U hU).target s m (H m)
          (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
            (linearPhaseChart ξ hξ U hU).symm))) →
        (∀ m j, j ≤ m+2 → WeightedBound U₀ 1 j
          (Pjet m / (s : ℝ)^(j-2)) G) →
        ∀ τ : ℝ, ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ S τ s,
          ∃ d : ChartedMeanData c r ρ R reference,
            p.Fits d ∧ c.e = linearPhaseChart ξ hξ U hU ∧
              (∀ x, d.cutoff x = ψ x) ∧ d.form = fun _ => Q := by
  obtain ⟨ρ₀,hρ₀,hall⟩ := uniform_linear_charted_mean_data_all_profiles hF hΩ hU hK hUK hKΩ
    hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ hφ hphase ψ Q hmargin
  obtain ⟨p,hU,hO,hD,hdata⟩ := hall H Pjet hH hPjet
  exact ⟨ρ₀,p,hρ₀,hU,hO,hD,hdata⟩
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open WeightedEstimates RealModes PhaseMean PhaseGeometry
public def ChartedMeanData.atRadius {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {ε τ : ℝ} {s : ℝ≥0} {G : Base → Space} {hG : ContDiff ℝ ∞ G}
    {φ : Base → ℝ} {S : Compacts Base}
    {c : PolynomialSolveData P ε G hG φ S τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanData c r ρ R reference) (r' : ℝ) (hr : r' ≤ r) :
    ChartedMeanData c r' ρ R reference where
  cutoff := d.cutoff
  form := d.form
  localBounds := d.localBounds.atRadius hr
  budgets := d.budgets
  compactJets := d.compactJets
  compact := d.compact
  subsetDomain := d.subsetDomain
  mapsJets := d.mapsJets
  B := d.B
  F := d.F
  oneLEB := d.oneLEB
  nonnegF := d.nonnegF
  jetsBound := d.jetsBound
  phaseBound := d.phaseBound
theorem ChartedMeanProfile.Fits.atRadius {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {ε τ : ℝ} {s : ℝ≥0} {G : Base → Space} {hG : ContDiff ℝ ∞ G}
    {φ : Base → ℝ} {S : Compacts Base}
    {c : PolynomialSolveData P ε G hG φ S τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    {p : ChartedMeanProfile P} {d : ChartedMeanData c r ρ R reference}
    (h : p.Fits d) (r' : ℝ) (hr : r' ≤ r) : p.Fits (d.atRadius r' hr) := by
  exact ⟨h.domain,h.coefficients,h.perturbation,h.coordinates,h.target,h.inverse,
    h.forms,h.cutoff,h.normal,h.jets,h.phase,h.range⟩
theorem uniform_linear_charted_mean_family_all_profiles
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    (Ω U K : Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ j, IsOpen (Ω j)) (hU : ∀ j, IsOpen (U j))
    (hK : ∀ j, IsCompact (K j))
    (hUK : ∀ j, U j ⊆ K j) (hKΩ : ∀ j, K j ⊆ Ω j)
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
    (hmargin : ∀ j x, x ∈ U j → ρ + ‖Q j‖*r ≤ Q j (reference x) ∧
      Q j (reference x) ≤ R - ‖Q j‖*r)
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (H : Fin 3 → ℕ → ℝ) (Pjet : ℕ → ℝ),
      (∀ j m, 1 ≤ H j m) → (∀ m, 0 ≤ Pjet m) →
      ∃ p : Fin 3 → ChartedMeanProfile emptyMetricPolynomial,
      (∀ j, (p j).U = U₀) ∧ (∀ j, (p j).O = univ) ∧
      (∀ j m, (p j).D m = 0) ∧
      ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
        0 ≤ C₀ → C₀ < ρ₀ →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
          ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ j m, WeightedBound (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).target
          s m (H j m) (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
            (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).symm))) →
        (∀ m j, j ≤ m+2 → WeightedBound U₀ 1 j
          (Pjet m / (s : ℝ)^(j-2)) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R reference,
          d.Fits p ∧ d.G = G ∧ d.phase = φ ∧ d.support = S ∧
          (∀ j, (d.solver j).e = linearPhaseChart (ξ j) (hξ j) (U j) (hU j)) ∧
          (∀ j x, (d.data j).cutoff x = ψ j x) ∧
          (∀ j, (d.data j).form = fun _ => Q j) := by
  classical
  choose a ha hall using fun j => uniform_linear_charted_mean_data_all_profiles
    hF (hΩ j) (hU j) (hK j) (hUK j) (hKΩ j) (hξ j) (hImm j) (hgood j)
    (S j) (hS j) hU₀ K₀ hU₀K (hSU₀ j) (hφ j) (hphase j) (ψ j) (Q j)
    (hmargin j)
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
  intro G hG C₀ hC₀ hCρ hclose s hs hs1 hjet hpref τ r' hr
  choose c d hfit he hcut hform using fun j => hdata j G hG C₀ hC₀
    (hCρ.trans_le (hρa j)) hclose s hs hs1 (hjet j) hpref τ
  refine ⟨{
    G := G
    smoothG := hG
    phase := φ
    support := S
    solver := c
    data := fun j => (d j).atRadius r' hr
  },?_,rfl,rfl,rfl,he,hcut,hform⟩
  exact fun j => (hfit j).atRadius r' hr
theorem uniform_linear_charted_mean_family
    {F : Base → Space} (hF : ContDiff ℝ ∞ F)
    (Ω U K : Fin 3 → Set SmallModes.Base)
    (hΩ : ∀ j, IsOpen (Ω j)) (hU : ∀ j, IsOpen (U j))
    (hK : ∀ j, IsCompact (K j))
    (hUK : ∀ j, U j ⊆ K j) (hKΩ : ∀ j, K j ⊆ Ω j)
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
    (hmargin : ∀ j x, x ∈ U j → ρ + ‖Q j‖*r ≤ Q j (reference x) ∧
      Q j (reference x) ≤ R - ‖Q j‖*r)
    (H : Fin 3 → ℕ → ℝ) (Pjet : ℕ → ℝ)
    (hH : ∀ j m, 1 ≤ H j m) (hPjet : ∀ m, 0 ≤ Pjet m) :
    ∃ (ρ₀ : ℝ) (p : Fin 3 → ChartedMeanProfile emptyMetricPolynomial),
      0 < ρ₀ ∧ (∀ j, (p j).U = U₀) ∧ (∀ j, (p j).O = univ) ∧
      (∀ j m, (p j).D m = 0) ∧
      ∀ (G : Base → Space) (_hG : ContDiff ℝ ∞ G) (C₀ : ℝ),
        0 ≤ C₀ → C₀ < ρ₀ →
        ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 C₀
          ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ j m, WeightedBound (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).target
          s m (H j m) (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘
            (linearPhaseChart (ξ j) (hξ j) (U j) (hU j)).symm))) →
        (∀ m j, j ≤ m+2 → WeightedBound U₀ 1 j
          (Pjet m / (s : ℝ)^(j-2)) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R reference,
          d.Fits p ∧ d.G = G ∧ d.phase = φ ∧ d.support = S ∧
          (∀ j, (d.solver j).e = linearPhaseChart (ξ j) (hξ j) (U j) (hU j)) ∧
          (∀ j x, (d.data j).cutoff x = ψ j x) ∧
          (∀ j, (d.data j).form = fun _ => Q j) := by
  obtain ⟨ρ₀,hρ₀,hall⟩ := uniform_linear_charted_mean_family_all_profiles hF Ω U K hΩ hU hK
    hUK hKΩ ξ hξ hImm hgood S hS hU₀ K₀ hU₀K hSU₀ φ hφ hphase ψ Q hmargin
  obtain ⟨p,hU,hO,hD,hdata⟩ := hall H Pjet hH hPjet
  exact ⟨ρ₀,p,hρ₀,hU,hO,hD,hdata⟩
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
theorem uniform_input_atlas_mean_data_all_profiles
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
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) →
    ∃ p : A.centers → Fin 3 → ChartedMeanProfile emptyMetricPolynomial,
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ∀ i, ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R (reference i),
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
  choose a ha hall using fun i : A.centers => uniform_linear_charted_mean_family_all_profiles
    (A.jetChartMap_smooth i hF) (Ω i) (U i) (K i) (hΩ i) (hU i) (hK i) (hUK i) (hKΩ i)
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
  intro P hP
  let H : A.centers → Fin 3 → ℕ → ℝ := fun i j m => 1 + E i j m * P m
  let Pjet : A.centers → ℕ → ℝ := fun i m => L * V i m * P m
  have hH (i j m) : 1 ≤ H i j m :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hE i j m)) (hP m))
  have hPjet (i m) : 0 ≤ Pjet i m :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (hV i m)) (hP m)
  choose p _ _ _ hdata using fun i => hall i (H i) (Pjet i) (hH i) (hPjet i)
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ r' hr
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
    have hh := he i j m G s (P m) hs hs1 (hP m) hG (hp m)
    apply (show WeightedEstimates.WeightedBound (e i j).target s m (E i j m * P m)
      (realTwoJet ((A.jetChartMap i G ∘ planeCoordinateIsometry.symm) ∘ (e i j).symm)) from
      by simpa only [A.jetChartMap_plane] using hh).mono_const
    exact le_add_of_nonneg_left zero_le_one
  have hprefix (i m j) (hj : j ≤ m+2) : WeightedEstimates.WeightedBound (U₀ i) 1 j
      (Pjet i m / (s : ℝ)^(j-2)) (A.jetChartMap i G) := by
    have hread := (hv i m G s (P m) hs hs1 (hP m) hG (hp m) j (by omega)).linear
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
      (hprefix i) τ r' hr
  exact ⟨d,hfit,hmap,hphase',hsupp,he',hcut,hform⟩
theorem uniform_input_atlas_mean_data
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
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) :
    ∃ (ρ₀ : ℝ) (p : A.centers → Fin 3 → ChartedMeanProfile emptyMetricPolynomial),
      0 < ρ₀ ∧ ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ∀ i, ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R (reference i),
          (∀ i, (d i).Fits (p i)) ∧
          (∀ i, (d i).G = A.jetChartMap i G) ∧
          (∀ i, (d i).phase = φ i) ∧ (∀ i, (d i).support = S i) ∧
          (∀ i j, ((d i).solver j).e =
            linearPhaseChart (ξ i j) (hξ i j) (U i j) (hU i j)) ∧
          (∀ i j x, ((d i).data j).cutoff x = ψ i j x) ∧
          (∀ i j, ((d i).data j).form = fun _ => Q i j) := by
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.uniform_input_atlas_mean_data_all_profiles F hF Ω U K hΩ hU hK
    hUK hKΩ ξ hξ hImm hgood S hS U₀ hU₀ K₀ hU₀K hSU₀ φ hφ hphase ψ Q reference hmargin
  obtain ⟨p,hdata⟩ := hall P hP
  exact ⟨ρ₀,p,hρ₀,hdata⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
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
theorem uniform_atlas_phase_mean_data_all_profiles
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
    : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) →
    ∃ p : A.centers → Fin 3 → ChartedMeanProfile emptyMetricPolynomial,
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ∀ i, ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R (reference i),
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
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.uniform_input_atlas_mean_data_all_profiles F hF Ω U K hΩ hU hK hUK hKΩ
    ξ hξ hImm (fun i j x hx => good_smul (hw i j) (hgood i j x hx))
    (fun i _ => A.chartWeightCompact i) hsupport U₀ hU₀ K₀ hU₀K (fun i _ => hSU₀ i)
    φ hφ hphase ψ (fun i j => (Q i).Q j) reference hmargin
  refine ⟨ρ₀,hρ₀,?_⟩
  intro P hP
  obtain ⟨p,hdata⟩ := hall P hP
  refine ⟨p,?_⟩
  intro G hG B hB hBρ hclose s hs hs1 hp τ r' hr
  obtain ⟨d,hfit,hmap,hphases,hsupp,he,hcut,hform⟩ :=
    hdata G hG B hB hBρ hclose s hs hs1 hp τ r' hr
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
theorem uniform_atlas_phase_mean_data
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
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) :
    ∃ (ρ₀ : ℝ) (p : A.centers → Fin 3 → ChartedMeanProfile emptyMetricPolynomial),
      0 < ρ₀ ∧ ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ₀ → A.WeightedBound 1 2 B (G-F) →
        ∀ s : ℝ≥0, 0 < (s : ℝ) → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
        ∀ (τ r' : ℝ), r' ≤ r →
        ∃ d : ∀ i, ChartedMeanFamilyData emptyMetricPolynomial 0 τ s r' ρ R (reference i),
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
  obtain ⟨ρ₀,hρ₀,hall⟩ := A.uniform_atlas_phase_mean_data_all_profiles F hF Q w hw Ω U K
    hΩ hU hK hUK hKΩ hImm hgood hsupport U₀ hU₀ K₀ hU₀K hSU₀ reference hmargin
  obtain ⟨p,hdata⟩ := hall P hP
  exact ⟨ρ₀,p,hρ₀,hdata⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open ClosedSurfaceR4.RootMean Set Filter
lemma FreeBudget.slowSize_nonneg {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : 0 ≤ b.slowSize := by
  have hc := freeModeConstant_nonneg 4 m q b.nonnegK
  have hc' := b.nonnegC
  have hn := b.nonnegN
  have hj := zero_le_one.trans b.oneLEJ
  unfold FreeBudget.slowSize FreeBudget.seedConstant
  positivity
lemma FreeBudget.size_nonneg {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : 0 ≤ b.size := by
  have hc := freeModeConstant_nonneg 4 m q b.nonnegK
  have hc' := b.nonnegC
  have hn := b.nonnegN
  have hj := zero_le_one.trans b.oneLEJ
  unfold FreeBudget.size FreeBudget.seedConstant
  positivity
lemma weighted_quadraticAmplitude {n : ℕ} {ι : Type*} {φ : ι → Base → ℝ}
    {Z : ι → Field n} {τ s C P : ℝ} {m : ℕ}
    (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hZ : ∀ i, ContDiff ℝ ∞ (Z i))
    (hbZ : ∀ i, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1) C (Z i))
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m P (coordDeriv v (φ i))) :
    ∀ l, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m
      ((n : ℝ) * (2 ^ m * ((1 + 2 ^ m * P) * C / τ) * ((1 + 2 ^ m * P) * C / τ)))
      (quadraticAmplitude τ φ Z l) := by
  have hh (i j) := weighted_phaseCrossTensor isOpen_univ hτ hs hτs hC hC hP
    (hφ i).contDiffOn (hφ j).contDiffOn (hZ i).contDiffOn (hZ j).contDiffOn
    (hbZ i) (hbZ j) (hpφ i) (hpφ j)
  intro l
  rcases l with i | ⟨i,j,b⟩
  · exact (hh i i).1
  · cases b
    · exact (hh i j).1
    · exact (hh i j).2
theorem weighted_free_quadraticAmplitude {ι : Type*} [Fintype ι]
    {F : RField 4} {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    {δ τ s P : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hs1 : s ≤ 1) (hP : 0 ≤ P) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {q m : ℕ}
    (b : ∀ i, FreeBudget (c i) (u i) τ s q (m + 1))
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m P (coordDeriv v (φ i))) :
    let C := ∑ i, (b i).slowSize
    ∀ l, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m
      ((4 * 2 ^ m * ((1 + 2 ^ m * P) * C) ^ 2) * δ ^ 2)
      (quadraticAmplitude τ φ (fun i => (c i).amplitude (u i) δ τ q) l) := by
  classical
  dsimp only
  have hsum : 0 ≤ ∑ i, (b i).slowSize := Finset.sum_nonneg fun i _ => (b i).slowSize_nonneg
  have hb (i) := (c i).amplitude_bound hδ hτ hs hτs hs1 (b i)
  have hb' (i) : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1)
      ((∑ i, (b i).slowSize) * (δ * τ)) ((c i).amplitude (u i) δ τ q) := by
    exact (hb i).mono_const (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => (b j).slowSize_nonneg) (Finset.mem_univ i))
      (mul_nonneg hδ hτ.le))
  have hsm i := ((c i).amplitude_smooth (b i).smoothAmplitude δ τ q).1
  have hh := weighted_quadraticAmplitude hτ hs hτs (mul_nonneg hsum (mul_nonneg hδ hτ.le))
    hP hφ hsm hb' hpφ
  intro l
  convert hh l using 1
  field_simp
  ring
public structure ForcedGeometryBudget {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    (c : SupportedSolveChart F φ S) (τ s : ℝ) (q m : ℕ) where
  K : ℝ
  J : ℝ
  D : ℝ
  E : ℝ
  T : ℝ
  nonnegK : 0 ≤ K
  oneLEJ : 1 ≤ J
  nonnegD : 0 ≤ D
  oneLEE : 1 ≤ E
  nonnegT : 0 ≤ T
  coefficients : ReconstructionCoefficientBound (fun p => complexify (F (c.e p)))
    c.V s (m + q + 1) K
  coordinate : ∀ j, 1 ≤ j → j ≤ m → ∀ p ∈ c.U,
    ‖iteratedFDerivWithin ℝ j c.χ c.U p‖ ≤ J
  coordinateDerivative : ∀ v, ‖v‖ ≤ 1 → WeightedBound c.U τ m D (coordDeriv v c.χ)
  inverseCoordinate : ∀ j, 1 ≤ j → j ≤ m + q + 1 → ∀ p ∈ c.V,
    ‖iteratedFDerivWithin ℝ j c.e c.V p‖ ≤ E
  inverseDerivative : ∀ v, ‖v‖ ≤ 1 → WeightedBound c.V s (m + q + 1) T (coordDeriv v c.e)
public def ForcedGeometryBudget.forcingFactor {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : ℝ :=
  4 * (2 ^ (m + q + 1) * (2 ^ (m + q + 1) *
    ((m + q + 1).factorial : ℝ) * b.E ^ (m + q + 1) * b.T) * b.T)
lemma ForcedGeometryBudget.forcingFactor_nonneg {n : ℕ} {F : RField n}
    {φ : Base → ℝ} {S : Set Base} {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : 0 ≤ b.forcingFactor := by
  have he := zero_le_one.trans b.oneLEE
  have ht := b.nonnegT
  unfold ForcedGeometryBudget.forcingFactor
  positivity
public def ForcedGeometryBudget.toSolveBudget {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {τ s C : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    {A : Base → ComplexTensor} (hA : ContDiff ℝ ∞ A)
    (hbA : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + q + 1) C A) : SolveBudget c A τ s q m where
  K := b.K
  C := b.forcingFactor * C
  J := b.J
  D := b.D
  nonnegK := b.nonnegK
  nonnegC := mul_nonneg b.forcingFactor_nonneg hC
  oneLEJ := b.oneLEJ
  nonnegD := b.nonnegD
  smoothA := contDiffOn_coordinateTarget c.domain.isOpen hA.contDiffOn c.smoothe (mapsTo_univ _ _)
  coefficients := b.coefficients
  coordinate := b.coordinate
  coordinateDerivative := b.coordinateDerivative
  forcing := by
    have hc := hbA.comp_coordinates c.domain.isOpen.uniqueDiffOn isOpen_univ.uniqueDiffOn hs hs1
      b.oneLEE hC c.smoothe hA.contDiffOn (mapsTo_univ _ _) b.inverseCoordinate
    have hC' : 0 ≤ ((m + q + 1).factorial : ℝ) * C * b.E ^ (m + q + 1) := by
      have he := zero_le_one.trans b.oneLEE
      positivity
    have hh := weighted_complexPullbackField_apply c.domain.isOpen hs hC' b.nonnegT
      (hA.contDiffOn.comp c.smoothe (mapsTo_univ _ _)) c.smoothe hc b.inverseDerivative
    convert hh using 1 <;> first | rfl | unfold ForcedGeometryBudget.forcingFactor; ring
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open Set
public def FreeBudget.mono_order {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m r : ℕ}
    (b : FreeBudget c u τ s q m) (hr : r ≤ m) : FreeBudget c u τ s q r where
  K := b.K
  C := b.C
  N := b.N
  J := b.J
  D := b.D
  nonnegK := b.nonnegK
  nonnegC := b.nonnegC
  nonnegN := b.nonnegN
  oneLEJ := b.oneLEJ
  nonnegD := b.nonnegD
  smoothAmplitude := b.smoothAmplitude
  coefficients := b.coefficients.mono_order (by omega)
  amplitude := b.amplitude.mono_order (by omega)
  normal := b.normal.mono_order (by omega)
  coordinate := fun j hj hle => b.coordinate j hj (hle.trans hr)
  coordinateDerivative := fun v hv => (b.coordinateDerivative v hv).mono_order hr
public def ForcedGeometryBudget.sizeFactor {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : ℝ :=
  (m.factorial : ℝ) * (2 ^ m * (forcedModeConstant n m b.K q * b.forcingFactor)) * b.J ^ m
public def ForcedGeometryBudget.errorFactor {n : ℕ} {F : RField n} {φ : Base → ℝ} {S : Set Base}
    {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : ℝ :=
  4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) *
    (2 ^ m * (fullErrorConstant n (m + q) b.K ^ (q + 1) * b.forcingFactor)) *
    b.J ^ m) * b.D) * b.D)
lemma ForcedGeometryBudget.sizeFactor_nonneg {n : ℕ} {F : RField n}
    {φ : Base → ℝ} {S : Set Base} {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : 0 ≤ b.sizeFactor := by
  have hc := forcedModeConstant_nonneg n m q b.nonnegK
  have hj := zero_le_one.trans b.oneLEJ
  have hf := b.forcingFactor_nonneg
  unfold ForcedGeometryBudget.sizeFactor
  positivity
lemma ForcedGeometryBudget.errorFactor_nonneg {n : ℕ} {F : RField n}
    {φ : Base → ℝ} {S : Set Base} {c : SupportedSolveChart F φ S} {τ s : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) : 0 ≤ b.errorFactor := by
  have hc := fullErrorConstant_nonneg n (m + q) b.nonnegK
  have hj := zero_le_one.trans b.oneLEJ
  have hf := b.forcingFactor_nonneg
  have hd := b.nonnegD
  unfold ForcedGeometryBudget.errorFactor
  positivity
lemma ForcedGeometryBudget.toSolveBudget_size {n : ℕ} {F : RField n}
    {φ : Base → ℝ} {S : Set Base} {c : SupportedSolveChart F φ S} {τ s C : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    {A : Base → ComplexTensor} (hA : ContDiff ℝ ∞ A)
    (hbA : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + q + 1) C A) :
    (b.toSolveBudget hs hs1 hC hA hbA).size = b.sizeFactor * C := by
  dsimp [SolveBudget.size, ForcedGeometryBudget.toSolveBudget, ForcedGeometryBudget.sizeFactor]
  ring
lemma ForcedGeometryBudget.toSolveBudget_residual {n : ℕ} {F : RField n}
    {φ : Base → ℝ} {S : Set Base} {c : SupportedSolveChart F φ S} {τ s C : ℝ} {q m : ℕ}
    (b : ForcedGeometryBudget c τ s q m) (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C)
    {A : Base → ComplexTensor} (hA : ContDiff ℝ ∞ A)
    (hbA : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + q + 1) C A) :
    (b.toSolveBudget hs hs1 hC hA hbA).residual =
      b.errorFactor * (τ / s) ^ (q + 1) * C := by
  dsimp [SolveBudget.residual, ForcedGeometryBudget.toSolveBudget, ForcedGeometryBudget.errorFactor]
  ring
theorem constructed_quadratic_correction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (d : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {τ s P : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hP : 0 ≤ P) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q r m : ℕ)
    (b : ∀ i, FreeBudget (c i) (u i) τ s q (m + r + 1 + 1))
    (g : ∀ l, ForcedGeometryBudget (d l) τ s r m)
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + r + 1) P (coordDeriv v (φ i))) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ δ : ℝ, 0 ≤ δ →
      let Z := fun i => (c i).amplitude (u i) δ τ q
      let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) r p
      ContDiff ℝ ∞ V ∧ tsupport V ⊆ ⋃ i, S i ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (B * δ ^ 2) V ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (R * (τ / s) ^ (r + 1) * δ ^ 2)
        (fun p => realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) := by
  classical
  let Q : ℝ := 4 * 2 ^ (m + r + 1) * ((1 + 2 ^ (m + r + 1) * P) * ∑ i, (b i).slowSize) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨(∑ l, (g l).sizeFactor) * Q, (∑ l, (g l).errorFactor) * Q,
    mul_nonneg (Finset.sum_nonneg fun l _ => (g l).sizeFactor_nonneg) hQ,
    mul_nonneg (Finset.sum_nonneg fun l _ => (g l).errorFactor_nonneg) hQ, ?_⟩
  intro δ hδ
  dsimp only
  let Z := fun i => (c i).amplitude (u i) δ τ q
  have hZ (i) := (c i).amplitude_smooth (b i).smoothAmplitude δ τ q
  have hbA := weighted_free_quadraticAmplitude c hδ hτ hs hτs hs1 hP hφ b hpφ
  have hA := quadraticAmplitude_smooth hφ (fun i => (hZ i).1) τ
  let budget := fun l => (g l).toSolveBudget hs hs1 (mul_nonneg hQ (sq_nonneg δ)) (hA l) (hbA l)
  obtain ⟨hsm, hsp, hsize, hres⟩ := finite_quadratic_cancellation hF hφ
    (fun i => (hZ i).1) (fun i => (hZ i).2) d hτ hs hτs hs1 r m budget
  refine ⟨hsm, hsp, ?_, ?_⟩
  · have he : (∑ l, (budget l).size) = ((∑ l, (g l).sizeFactor) * Q) * δ ^ 2 := by
      simp only [budget, ForcedGeometryBudget.toSolveBudget_size, ← Finset.sum_mul]
      ring
    rwa [he] at hsize
  · have he : (∑ l, (budget l).residual) =
        ((∑ l, (g l).errorFactor) * Q) * (τ / s) ^ (r + 1) * δ ^ 2 := by
      simp only [budget, ForcedGeometryBudget.toSolveBudget_residual, ← Finset.sum_mul]
      ring
    rwa [he] at hres
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace ClosedSurfaceR4.RealModes
open ClosedSurfaceR4.SmallModes ClosedSurfaceR4.PhaseMean ClosedSurfaceR4.WeightedEstimates
open Set
open ClosedSurfaceR4.QuadraticMean (sumDisplacement displacement)
public def FreeBudget.errorFactor {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : ℝ :=
  4 * (2 ^ m * (2 ^ m * ((m.factorial : ℝ) *
    (2 ^ m * (fullErrorConstant 4 (m + q) b.K ^ (q + 1) * b.seedConstant)) *
    b.J ^ m) * b.D) * b.D)
lemma FreeBudget.errorFactor_nonneg {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : 0 ≤ b.errorFactor := by
  have hc := fullErrorConstant_nonneg 4 (m + q) b.nonnegK
  have hn := b.nonnegN
  have hC := b.nonnegC
  have hj := zero_le_one.trans b.oneLEJ
  have hd := b.nonnegD
  unfold FreeBudget.errorFactor FreeBudget.seedConstant
  positivity
lemma FreeBudget.residual_eq {F : RField 4} {φ ψ : Base → ℝ} {S : Set Base}
    {c : SupportedFreeChart F φ ψ S} {u : Base → ℝ} {τ s : ℝ} {q m : ℕ}
    (b : FreeBudget c u τ s q m) : b.residual = b.errorFactor * (τ / s) ^ (q + 1) := by
  unfold FreeBudget.residual FreeBudget.errorFactor
  ring
lemma contDiff_nonzeroPhaseSum {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → Base → ℝ} {Z : ι → Field n} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (τ : ℝ) : ContDiff ℝ ∞ (nonzeroPhaseSum τ φ Z) := by
  rw [nonzeroPhaseSum_eq_quadraticFamily]
  exact ContDiff.sum fun l _ =>
    contDiffOn_univ.mp (contDiffOn_displacement ((quadraticPhase_smooth hφ) l).contDiffOn
      ((quadraticAmplitude_smooth hφ hZ τ) l).contDiffOn τ)
lemma contDiff_zeroPhaseSum {n : ℕ} {ι : Type*} [Fintype ι]
    {φ : ι → Base → ℝ} {Z : ι → Field n} (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (τ : ℝ) : ContDiff ℝ ∞ (zeroPhaseSum τ φ Z) := by
  apply contDiffOn_univ.mp
  apply ContDiffOn.sum
  intro i hi
  apply contDiffOn_pi.mpr
  intro k
  exact QuadraticMean.contDiffOn_zeroPair
    (QuadraticMean.contDiffOn_derivativeAmplitude isOpen_univ (hφ i).contDiffOn (hZ i).contDiffOn τ _)
    (QuadraticMean.contDiffOn_derivativeAmplitude isOpen_univ (hφ i).contDiffOn (hZ i).contDiffOn τ _)
theorem constructed_finite_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : RField 4} (hF : ContDiff ℝ ∞ F) {φ ψ u : ι → Base → ℝ} {S : ι → Set Base}
    (c : ∀ i, SupportedFreeChart F (φ i) (ψ i) (S i))
    (d : ∀ l : QuadraticLabel ι, SupportedSolveChart F (quadraticPhase φ l) (quadraticSupport S l))
    {τ s P : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s) (hs1 : s ≤ 1)
    (hP : 0 ≤ P) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (q m : ℕ)
    (b : ∀ i, FreeBudget (c i) (u i) τ s q (m + 1 + q + 1 + 1))
    (g : ∀ l, ForcedGeometryBudget (d l) τ s q (m + 1))
    (hpφ : ∀ i v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m + 1 + q + 1) P (coordDeriv v (φ i))) :
    ∃ C E T : ℝ, 0 ≤ C ∧ 0 ≤ E ∧ 0 ≤ T ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ →
      let Z := fun i => (c i).amplitude (u i) δ τ q
      let X := sumDisplacement τ φ Z
      let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) q p
      let U := fun p => X p + V p
      ContDiff ℝ ∞ U ∧ tsupport U ⊆ ⋃ i, S i ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (C * (δ * τ)) U ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (E * δ * (τ / s) ^ (q + 1) + T * (δ ^ 3 / τ))
        (fun p => realMetricTensor (fun x => F x + U x) p - realMetricTensor F p - zeroPhaseSum τ φ Z p) := by
  classical
  let low := fun i => (b i).mono_order (r := m + 1) (by omega)
  let A : ℝ := ∑ i, (low i).size
  let L : ℝ := ∑ i, (low i).errorFactor
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (low i).size_nonneg
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (low i).errorFactor_nonneg
  obtain ⟨B, R, hB, hR, hv⟩ := constructed_quadratic_correction hF c d hτ hs hτs hs1
    hP hφ q q (m + 1) b g hpφ
  refine ⟨A + B, L + R, 4 * 2 ^ m * (2 * A * B + B ^ 2), add_nonneg hA hB,
    add_nonneg hL hR, by positivity, ?_⟩
  intro δ hδ hδτ
  dsimp only
  let Z := fun i => (c i).amplitude (u i) δ τ q
  let X := sumDisplacement τ φ Z
  let V := fun p => ∑ l, (d l).solve τ (quadraticAmplitude τ φ Z l) q p
  obtain ⟨hZ, hX, hXsp, hXb, hXr⟩ := finite_free_displacement hF c hδ hτ hs hτs hs1 q (m + 1) low
  obtain ⟨hV, hVsp, hVb, hVr⟩ := hv δ hδ
  have hXS : ContDiffOn ℝ ∞ X univ := hX.contDiffOn
  have hVS : ContDiffOn ℝ ∞ V univ := hV.contDiffOn
  have hXb' : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ (m + 1) (A * δ * τ) X := by
    convert hXb using 1
    first | rfl | ring
  have hc := weighted_cubic_remainder isOpen_univ hτ hδ hδτ hA hB hXS hVS hXb' hVb
  have hXS0 := contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn hXS
  have hVS0 := (contDiffOn_realLinearizedTensor isOpen_univ hF.contDiffOn hVS).add
    (contDiff_nonzeroPhaseSum hφ (fun i => (hZ i).1) τ).contDiffOn
  have hCS0 := (contDiffOn_realLinearizedTensor isOpen_univ hXS hVS).add
    (contDiffOn_realMetricTensor isOpen_univ hVS)
  have hη : 0 ≤ (τ / s) ^ (q + 1) := by positivity
  have hτ1 := hτs.trans hs1
  have hδ1 := hδτ.trans hτ1
  have hXR : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (L * δ * (τ / s) ^ (q + 1)) (realLinearizedTensor F X) := by
    apply (hXr.mono_order (Nat.le_succ m)).mono_const
    have he : (∑ i, (low i).residual) * (δ * τ) = L * δ * (τ / s) ^ (q + 1) * τ := by
      simp only [FreeBudget.residual_eq, ← Finset.sum_mul, L]
      ring
    rw [he]
    exact mul_le_of_le_one_right (by positivity) hτ1
  have hVR : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m (R * δ * (τ / s) ^ (q + 1))
      (fun p => realLinearizedTensor F V p + nonzeroPhaseSum τ φ Z p) := by
    apply (hVr.mono_order (Nat.le_succ m)).mono_const
    have hd2 : δ ^ 2 ≤ δ := by nlinarith
    calc
      R * (τ / s) ^ (q + 1) * δ ^ 2 ≤ R * (τ / s) ^ (q + 1) * δ :=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg hR hη)
      _ = _ := by ring
  refine ⟨hX.add hV, ?_, ?_, ?_⟩
  · intro p hp
    by_contra hn
    have hx : p ∉ tsupport X := fun hh => hn (hXsp hh)
    have hy : p ∉ tsupport V := fun hh => hn (hVsp hh)
    have he : (fun p => X p + V p) =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx,
        notMem_tsupport_iff_eventuallyEq.mp hy] with x hx hy
      simp [hx, hy]
    exact (notMem_tsupport_iff_eventuallyEq.mpr he) hp
  · have hb := (hXb.mono_order (Nat.le_succ m)).add isOpen_univ.uniqueDiffOn hτ.le hXS hVS
      (hVb.mono_order (Nat.le_succ m))
    apply hb.mono_const
    change A * (δ * τ) + B * δ ^ 2 ≤ (A + B) * (δ * τ)
    nlinarith [mul_le_mul_of_nonneg_left hδτ (mul_nonneg hB hδ)]
  · have hb := ((hXR.add isOpen_univ.uniqueDiffOn hτ.le hXS0 hVS0 hVR).add
      isOpen_univ.uniqueDiffOn hτ.le (hXS0.add hVS0) hCS0 hc)
    have he : L * δ * (τ / s) ^ (q + 1) + R * δ * (τ / s) ^ (q + 1) +
        (4 : ℝ) * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ) =
        (L + R) * δ * (τ / s) ^ (q + 1) +
        4 * 2 ^ m * (2 * A * B + B ^ 2) * (δ ^ 3 / τ) := by ring
    norm_num only [Nat.cast_ofNat] at hb
    rw [he] at hb
    apply hb.congr
    intro p hp
    have hh := finite_phase_metric_identity (hF.differentiable (by simp) p)
      (hV.differentiable (by simp) p) (fun i => (hφ i).differentiable (by simp) p)
      (fun i => (hZ i).1.differentiable (by simp) p) τ (zeroPhaseSum τ φ Z)
    simpa only [Z, X, V, sub_self, add_zero] using hh
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
lemma coordinate_originalFreeSeed (δ : ℝ) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) :
    coordinateAmplitude (c.originalFreeSeed δ q b) =
      (chartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.freeSeed δ q b) :
        SmallModes.Field 4) := by
  funext x
  change (chartPull c.e c.smoothForward (modeSupport K) c.supportChart (c.freeSeed δ q b))
    (planeCoordinateIsometry (planeCoordinateIsometry.symm x)) = _
  rw [planeCoordinateIsometry.apply_symm_apply]
public def freeDisplacement (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) : RField 4 :=
  QuadraticMean.displacement τ (coordinatePhase φ) (coordinateAmplitude (c.originalFreeSeed δ q b))
lemma freeDisplacement_smooth_support (δ : ℝ) (q : ℕ)
    (b : SupportedField (F := ℝ) c.chartCompact) :
    ContDiff ℝ ∞ (c.freeDisplacement δ q b) ∧
      tsupport (c.freeDisplacement δ q b) ⊆ (modeSupport K : Set SmallModes.Base) := by
  unfold freeDisplacement
  rw [c.coordinate_originalFreeSeed]
  exact chart_displacement_smooth_support c.e c.smoothForward (modeSupport K) c.supportChart
    (coordinatePhase φ) (c.smoothPhase.comp planeCoordinateIsometry.symm.contDiff) τ (c.freeSeed δ q b)
public def freeSizeFactor (q m : ℕ) (N : ℝ) : ℝ :=
  (m.factorial : ℝ) * 2 ^ m * correctedSeedBudget (tensorOrder P) c.C c.D q m N * c.J m ^ m
theorem freeDisplacement_bound {δ A N : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (hsmall : τ / s + ε / τ ^ tensorLoss P ≤ 1) (q m : ℕ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hn : WeightedBound c.e.target s (inputOrder (P := P) q m) N (freeNormal c.realMap))
    (b : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (inputOrder (P := P) q m) b ≤ A) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (c.freeSizeFactor q m N * A * (δ * τ)) (c.freeDisplacement δ q b) := by
  have hz := correctedNormalSeed_bound δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) hδ hτ hs hτs hs1 hε hsmall
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial q m A N hA hN hn b hb
  have hbudget := correctedSeedBudget_nonneg (tensorOrder P) c.C c.D c.nonnegC q m hN
  have hh := chart_displacement_bound c.e c.smoothForward (modeSupport K) c.supportChart
    (coordinatePhase φ) c.phase hs hτ hτs (hτs.trans (show (s : ℝ) ≤ 1 from hs1))
    (show 0 ≤ correctedSeedBudget (tensorOrder P) c.C c.D q m N * A * (δ * τ) by positivity)
    (c.oneLEJ m) (c.coordinates m) (c.freeSeed δ q b) hz
  unfold freeDisplacement
  rw [c.coordinate_originalFreeSeed]
  convert hh using 1
  unfold freeSizeFactor
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean RealModes WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
public def freeResidual (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact) :
    SupportedField (F := ComplexTensor) c.chartCompact :=
  ((SmallModes.conjugatedDLM τ (contDiff_complexify c.smoothMap) c.chartCompact).restrictScalars ℝ +
    c.operator) (c.freeSeed δ q b)
public def freeInitialFactor (m : ℕ) : ℝ := max (SmallModes.fullErrorConstant 4 m (c.C m))
  (c.D m * SmallModes.initialConstant 4 (m + tensorOrder P) (c.C (m + tensorOrder P)))
public def freeChartResidualFactor (q m : ℕ) (N : ℝ) : ℝ :=
  FiniteParametrix.boundProfile (tensorOrder P + 1) c.κ c.freeInitialFactor q m *
    (Real.sqrt 2 * 2 ^ (inputOrder (P := P) q m) * N)
public def freeResidualFactor (q m : ℕ) (N : ℝ) : ℝ :=
  tensorChartBudget m (c.J m) (c.J (m + 1)) * 2 ^ m * c.freeChartResidualFactor q m N
theorem freeResidual_bound {δ A N : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (q m : ℕ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hn : WeightedBound c.e.target s (inputOrder (P := P) q m) N (freeNormal c.realMap))
    (b : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (inputOrder (P := P) q m) b ≤ A) :
    supportedWeightedSeminorm c.chartCompact s m (c.freeResidual δ q b) ≤
      (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) * c.freeChartResidualFactor q m N * A * (δ * τ) := by
  let V := supportedFreeSeed δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) b
  have hv := supportedFreeSeed_isFree δ τ c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) b
  have hr := SmallModes.perturbedFreeMode_residual_bound τ (contDiff_complexify c.smoothMap)
    (c.realDomain.complexDomain c.smoothMap) c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) hτ hs hτs hs1 hε
    c.C c.D c.nonnegC c.nonnegD c.coefficients c.operator c.polynomial V
    hv.perpX hv.perpY hv.perpSecond q m
  rw [← SmallModes.perturbedFreeLM_apply] at hr
  change supportedWeightedSeminorm c.chartCompact s m (c.freeResidual δ q b) ≤
    (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
      FiniteParametrix.boundProfile (tensorOrder P + 1) c.κ
        (fun r => c.freeInitialFactor r * supportedWeightedSeminorm c.chartCompact s
          (r + (tensorOrder P + 1)) V) q m at hr
  rw [FiniteParametrix.boundProfile_terminal (tensorOrder P + 1) c.κ c.freeInitialFactor
    (fun r => supportedWeightedSeminorm c.chartCompact s r V) q m] at hr
  have hseed := supportedFreeSeed_bound c.smoothMap c.realDomain c.chartCompact
    (chartSupport_subset c.e (modeSupport K) c.supportChart) b hδ hτ.le hs hA hN
    (inputOrder (P := P) q m) hb hn
  have hγ (j : ℕ) : 0 ≤ c.freeInitialFactor j :=
    (SmallModes.fullErrorConstant_nonneg 4 j (c.nonnegC j)).trans (le_max_left _ _)
  have hp := FiniteParametrix.boundProfile_nonneg (L := tensorOrder P + 1) c.κ_nonneg hγ q m
  have hη : 0 ≤ τ / s + ε / τ ^ tensorLoss P :=
    add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))
  apply hr.trans
  calc
    _ ≤ (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) *
        (FiniteParametrix.boundProfile (tensorOrder P + 1) c.κ c.freeInitialFactor q m *
          ((Real.sqrt 2 * 2 ^ (inputOrder (P := P) q m) * A * N) * (δ * τ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hseed hp) (pow_nonneg hη _)
    _ = _ := by unfold freeChartResidualFactor; ring
lemma freeResidual_identity (δ : ℝ) (q : ℕ) (b : SupportedField (F := ℝ) c.chartCompact)
    {y : SmallModes.Base} (hy : y ∈ c.e.target) :
    pullbackField c.e.symm y (coordinateFullLinearized P ε G (c.freeDisplacement δ q b) (c.e.symm y)) =
      realOsc τ (c.freeResidual δ q b) y := by
  unfold freeDisplacement
  rw [c.coordinate_originalFreeSeed,
    phaseChartFullLinearization c.openO c.openU P c.smoothP hG c.mapsG K c.supportU
      c.smoothPhase τ ε c.e c.smoothForward c.smoothInverse c.supportChart c.phase (c.freeSeed δ q b) hy]
  rfl
theorem freeDisplacement_residual_bound {δ A N : ℝ} (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hs : 0 < (s : ℝ)) (hτs : τ ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε)
    (q m : ℕ) (hA : 0 ≤ A) (hN : 0 ≤ N)
    (hn : WeightedBound c.e.target s (inputOrder (P := P) q m) N (freeNormal c.realMap))
    (b : SupportedField (F := ℝ) c.chartCompact)
    (hb : supportedWeightedSeminorm c.chartCompact s (inputOrder (P := P) q m) b ≤ A) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m
      ((τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) * c.freeResidualFactor q m N * A * (δ * τ))
      (coordinateFullLinearized P ε G (c.freeDisplacement δ q b)) := by
  let E := (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) * c.freeChartResidualFactor q m N * A * (δ * τ)
  have hb' := c.freeResidual_bound hδ hτ hs hτs hs1 hε q m hA hN hn b hb
  have hE : 0 ≤ E := (apply_nonneg _ _).trans hb'
  have hw := RealModes.weighted_realOsc isOpen_univ hτ hτs hE (c.freeResidual δ q b).contDiff.contDiffOn
    ((weightedBound_of_supportedSeminorm s m (c.freeResidual δ q b)).mono_const hb')
  have hr : WeightedBound c.e.target τ m (2 ^ m * E)
      (fun y => pullbackField c.e.symm y
        (coordinateFullLinearized P ε G (c.freeDisplacement δ q b) (c.e.symm y))) :=
    (hw.restrict_open c.e.open_target).congr (fun y hy => c.freeResidual_identity δ q b hy)
  have hsm : ContDiffOn ℝ ∞ (fun y => pullbackField c.e.symm y
      (coordinateFullLinearized P ε G (c.freeDisplacement δ q b) (c.e.symm y))) c.e.target :=
    (RealModes.contDiffOn_realOsc (c.freeResidual δ q b).contDiff.contDiffOn τ).congr
      (fun y hy => c.freeResidual_identity δ q b hy)
  have hsupport := ((coordinateFullLinearized_tsupport P ε G (c.freeDisplacement δ q b)).trans
    (c.freeDisplacement_smooth_support δ q b).2).trans c.supportChart
  have hτ1 : τ ≤ 1 := hτs.trans (show (s : ℝ) ≤ 1 from hs1)
  have hfield := RealModes.weighted_coordDeriv_of_jets c.e.open_source c.smoothForward hτ.le hτ1
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates (m + 1))
  have hh := weighted_residual_from_chart c.e c.smoothForward c.smoothInverse hsupport hτ hτ1
    (show 0 ≤ 2 ^ m * E by positivity) (c.oneLEJ m)
    (zero_le_one.trans (c.oneLEJ (m + 1))) (c.coordinates m) hfield hsm hr
  convert hh using 1
  unfold freeResidualFactor E
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
namespace ChartedMeanData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} {c : PolynomialSolveData P ε G hG φ K τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public def displacement (d : ChartedMeanData c r ρ R reference) (hρ : 0 < ρ)
    (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) : RField 4 :=
  c.freeDisplacement δ q (d.amplitude hρ A)
lemma displacement_smooth_support (d : ChartedMeanData c r ρ R reference) (hρ : 0 < ρ)
    (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    ContDiff ℝ ∞ (d.displacement hρ δ q A) ∧
      tsupport (d.displacement hρ δ q A) ⊆ (modeSupport K : Set SmallModes.Base) :=
  c.freeDisplacement_smooth_support δ q (d.amplitude hρ A)
end ChartedMeanData
theorem uniform_charted_free_bounds {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : ChartedMeanProfile P) {ρ R : ℝ} (hρ : 0 < ρ) (q m : ℕ) (C : ℝ) :
    ∃ B E : ℝ, 1 ≤ B ∧ 1 ≤ E ∧ ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : Base → ℝ} {K : Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : PolynomialSolveData P ε G hG φ K τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference), p.Fits d →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∀ A : SmallModes.Base → Tensor, 0 ≤ C → ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (PolynomialSolveData.inputOrder (P := P) q m) C A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (B * (δ * τ)) (d.displacement hρ δ q A) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1))
        (coordinateFullLinearized P ε G (d.displacement hρ δ q A)) := by
  let j := PolynomialSolveData.inputOrder (P := P) q m
  obtain ⟨A₀,hA₀,ha⟩ := uniform_charted_trial_amplitude (R := R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀ := (m.factorial : ℝ) * 2 ^ m * correctedSeedBudget (tensorOrder P) p.C p.D q m (p.normal j) *
    p.J m ^ m
  let κ := fun k => max (SmallModes.errorConstant k (p.C k))
    (p.D k * SmallModes.initialConstant 4 (k + tensorOrder P) (p.C (k + tensorOrder P)))
  let γ := fun k => max (SmallModes.fullErrorConstant 4 k (p.C k))
    (p.D k * SmallModes.initialConstant 4 (k + tensorOrder P) (p.C (k + tensorOrder P)))
  let E₀ := tensorChartBudget m (p.J m) (p.J (m + 1)) * 2 ^ m *
    (FiniteParametrix.boundProfile (tensorOrder P + 1) κ γ q m * (Real.sqrt 2 * 2 ^ j * p.normal j))
  refine ⟨max 1 (B₀ * A₀),max 1 (E₀ * A₀),le_max_left _ _,le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hi : d.budgets.inv j = p.inv j := congrFun hd.inverse j
  have hq : d.budgets.forms j = p.forms j := congrFun hd.forms j
  have hp : d.budgets.psi j = p.psi j := congrFun hd.cutoff j
  have hz : WeightedBound c.e.source s j 0 (A - A) := by
    apply (weightedBound_zero c.e.source s j (F := Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩ := ha c d.cutoff d.form d.localBounds d.budgets hd.target hi hq hp hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _ => hball x (Set.mem_univ x)) (fun x _ => hball x (Set.mem_univ x))
    (hbA.restrict_open c.e.open_source) (hbA.restrict_open c.e.open_source) hz
  have hn : WeightedBound c.e.target s j (p.normal j) (freeNormal c.realMap) := by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hsize := c.freeDisplacement_bound hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hres := c.freeDisplacement_residual_bound hδ hτ hs hτs hs1 hε q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have heqB : c.freeSizeFactor q m (p.normal j) = B₀ := by
    simp only [PolynomialSolveData.freeSizeFactor,hd.coefficients,hd.perturbation,hd.coordinates,B₀]
  have heqE : c.freeResidualFactor q m (p.normal j) = E₀ := by
    have hk : c.κ = κ := by
      funext k
      simp only [PolynomialSolveData.κ,hd.coefficients,hd.perturbation,κ]
    have hg : c.freeInitialFactor = γ := by
      funext k
      simp only [PolynomialSolveData.freeInitialFactor,hd.coefficients,hd.perturbation,γ]
    simp only [PolynomialSolveData.freeResidualFactor,PolynomialSolveData.freeChartResidualFactor,
      hk,hg,hd.coordinates,E₀,j]
  rw [heqB] at hsize
  rw [heqE] at hres
  constructor
  · apply hsize.mono_const
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right 1 (B₀ * A₀))
      (mul_nonneg hδ hτ.le)
  · apply hres.mono_const
    have hη : 0 ≤ (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) :=
      pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _
    calc
      _ = (E₀ * A₀) * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)) hη
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
variable {n : ℕ} {ι : Type*} [Fintype ι]
    {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : ι → Base → ℝ}
    {K : ι → Compacts Base} {s : ℝ≥0}
    {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
    {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public def chartedFreeSum (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) : RField 4 :=
  QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
    (fun i => coordinateAmplitude ((d i).freeAmplitude hρ δ q A))
lemma chartedFreeSum_eq (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    chartedFreeSum d hρ δ q A = fun x => ∑ i, (d i).displacement hρ δ q A x := rfl
lemma chartedFreeSum_smooth_support (d : ∀ i, ChartedMeanData (c i) r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (A : SmallModes.Base → Tensor) :
    ContDiff ℝ ∞ (chartedFreeSum d hρ δ q A) ∧
      tsupport (chartedFreeSum d hρ δ q A) ⊆ ⋃ i, (modeSupport (K i) : Set SmallModes.Base) := by
  rw [chartedFreeSum_eq]
  refine ⟨ContDiff.sum (fun i _ => ((d i).displacement_smooth_support hρ δ q A).1),?_⟩
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i => (modeSupport (K i)).isCompact.isClosed)
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  exact image_eq_zero_of_notMem_tsupport (fun hz => hn (Set.mem_iUnion.mpr
    ⟨i,((d i).displacement_smooth_support hρ δ q A).2 hz⟩))
theorem uniform_charted_free_family (p : ι → ChartedMeanProfile P)
    (hρ : 0 < ρ) (q m : ℕ) (C : ℝ) :
    ∃ B E : ℝ, 1 ≤ B ∧ 1 ≤ E ∧ ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : ι → Base → ℝ} {K : ι → Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference), (∀ i, (p i).Fits (d i)) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∀ A : SmallModes.Base → Tensor, 0 ≤ C → ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (PolynomialSolveData.inputOrder (P := P) q m) C A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (B * (δ * τ)) (chartedFreeSum d hρ δ q A) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1))
        (coordinateFullLinearized P ε G (chartedFreeSum d hρ δ q A)) := by
  classical
  choose B E hB hE he using fun i => uniform_charted_free_bounds (R := R) (p i) hρ q m C
  refine ⟨1 + ∑ i, B i,1 + ∑ i, E i,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hB i))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hE i))
  intro G hG φ K ε τ s c d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hm (i : ι) := he i (d i) (hd i) hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  rw [chartedFreeSum_eq]
  constructor
  · have hh := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i => B i * (δ * τ)) (fun i => (d i).displacement hρ δ q A)
      (fun i _ => ((d i).displacement_smooth_support hρ δ q A).1.contDiffOn)
      (fun i _ => (hm i).1)
    apply hh.mono_const
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le)
  · rw [coordinateFullLinearized_sum P ε G Finset.univ _
      (fun i => ((d i).displacement_smooth_support hρ δ q A).1)]
    have hh := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i => E i * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1))
      (fun i => coordinateFullLinearized P ε G ((d i).displacement hρ δ q A))
      (fun i _ => (coordinateFullLinearized_smooth (c i).openO (c i).openU P (c i).smoothP hG
        (c i).mapsG (K i) (c i).supportU ((d i).displacement_smooth_support hρ δ q A).1
        ((d i).displacement_smooth_support hρ δ q A).2 ε).contDiffOn)
      (fun i _ => (hm i).2)
    apply hh.mono_const
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le))
      (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _)
theorem uniform_charted_free_family_all_inputs (p : ι → ChartedMeanProfile P)
    (hρ : 0 < ρ) (q m : ℕ) (C : ℝ) :
    ∃ B E : ℝ, 1 ≤ B ∧ 1 ≤ E ∧ ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : ι → Base → ℝ} {K : ι → Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : ∀ i, PolynomialSolveData P ε G hG (φ i) (K i) τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanData (c i) r ρ R reference), (∀ i, (p i).Fits (d i)) →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∀ A : SmallModes.Base → Tensor, 0 ≤ C → ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (PolynomialSolveData.inputOrder (P := P) q m) C A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (B * (δ * τ)) (chartedFreeSum d hρ δ q A) ∧
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ τ m (E * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1))
        (coordinateFullLinearized P ε G (chartedFreeSum d hρ δ q A)) := by
  classical
  choose B E hB hE he using fun i => uniform_charted_free_bounds (R := R) (p i) hρ q m C
  refine ⟨1 + ∑ i, B i,1 + ∑ i, E i,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hB i))
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hE i))
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hm (i : ι) := he i (d i) (hd i) hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  rw [chartedFreeSum_eq]
  constructor
  · have hh := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i => B i * (δ * τ)) (fun i => (d i).displacement hρ δ q A)
      (fun i _ => ((d i).displacement_smooth_support hρ δ q A).1.contDiffOn)
      (fun i _ => (hm i).1)
    apply hh.mono_const
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le)
  · rw [coordinateFullLinearized_sum P ε G Finset.univ _
      (fun i => ((d i).displacement_smooth_support hρ δ q A).1)]
    have hh := WeightedBound.finset_sum isOpen_univ.uniqueDiffOn hτ.le Finset.univ
      (fun i => E i * (δ * τ) * (τ / s + ε / τ ^ tensorLoss P) ^ (q + 1))
      (fun i => coordinateFullLinearized P ε G ((d i).displacement hρ δ q A))
      (fun i _ => (coordinateFullLinearized_smooth (c i).openO (c i).openU P (c i).smoothP hG
        (c i).mapsG (K i) (c i).supportU ((d i).displacement_smooth_support hρ δ q A).1
        ((d i).displacement_smooth_support hρ δ q A).2 ε).contDiffOn)
      (fun i _ => (hm i).2)
    apply hh.mono_const
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hδ hτ.le))
      (pow_nonneg (add_nonneg (div_nonneg hτ.le hs.le) (div_nonneg hε (pow_nonneg hτ.le _))) _)
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open Set Manifold Bundle PhaseMean WeightedEstimates FiniteMean
open JetPolynomial (Base)
open JetPolynomial.Perturbation
local instance atlasFreeFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasFreeFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasFreeDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasFreeDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasFreeSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasFreeSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def atlasFreeOscillation
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) : M → RealModes.RVec 4 :=
  A.vectorPlaneRestore (fun i => chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u))
omit [CompactSpace M] in
lemma atlasFreeOscillation_smooth
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ (A.atlasFreeOscillation d hρ δ q u) :=
  A.vectorPlaneRestore_smooth _ (fun i => (chartedFreeSum_smooth_support
    (d i).data hρ δ q (A.tensorPlaneRead i u)).1)
theorem uniform_atlas_free_size
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (q m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
    let loss := Finset.univ.sup (fun i : A.centers => tensorLoss (P i))
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ε τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      0 ≤ ε → τ/s + ε/τ^loss ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      A.TensorWeightedBound s N C u →
      A.WeightedBound τ m (B*(δ*τ)) (A.atlasFreeOscillation d hρ δ q u) := by
  classical
  dsimp only
  let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
  choose D hD hread using fun i : A.centers => A.tensorPlaneRead_bound i
    (PolynomialSolveData.inputOrder (P := P i) q m)
  let C' := fun i => max 1 (D i*C)
  choose B E hB hE hfree using fun i : A.centers =>
    uniform_charted_free_family (R := R) (r := r i) (reference := reference i) (p i) hρ q m (C' i)
  let S := 1 + ∑ i : A.centers, B i
  have hS (i : A.centers) : B i ≤ S := by
    have hh := Finset.single_le_sum (s := (Finset.univ : Finset A.centers))
      (f := B) (fun i _ => zero_le_one.trans (hB i)) (Finset.mem_univ i)
    change B i ≤ 1 + ∑ i : A.centers, B i
    linarith
  have hS0 : 0 ≤ S := by
    have hh : 0 ≤ ∑ i : A.centers, B i := Finset.sum_nonneg (fun i _ => zero_le_one.trans (hB i))
    change 0 ≤ 1 + ∑ i : A.centers, B i
    linarith
  obtain ⟨D₀,hD₀,hrestore⟩ := A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  refine ⟨max 1 (D₀*S),le_max_left _ _,?_⟩
  intro ε τ s d hd hτ hs hτs hs1 hε hsmall δ hδ u hu hball hbu
  have hη (i : A.centers) : τ/s + ε/τ^tensorLoss (P i) ≤ 1 := by
    apply le_trans _ hsmall
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_left hε (pow_pos hτ _)
    apply pow_le_pow_of_le_one hτ.le (hτs.trans hs1)
    exact Finset.le_sup (f := fun i : A.centers => tensorLoss (P i)) (Finset.mem_univ i)
  have hlocal (i : A.centers) : WeightedEstimates.WeightedBound univ s
      (PolynomialSolveData.inputOrder (P := P i) q m) (C' i) (A.tensorPlaneRead i u) := by
    have horder : PolynomialSolveData.inputOrder (P := P i) q m ≤ N := Finset.le_sup
      (f := fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
      (Finset.mem_univ i)
    have hbu' : A.TensorWeightedBound s (PolynomialSolveData.inputOrder (P := P i) q m) C u :=
      fun k => (hbu k).mono_order horder
    exact (hread i u s C hs hs1 hC hu hbu').mono_const (le_max_right _ _)
  have hsize (i : A.centers) : WeightedEstimates.WeightedBound univ τ m (S*(δ*τ))
      (chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u)) := by
    have hh := (hfree i (d i).data (hd i) hτ hs hτs hs1 hε (hη i) δ hδ
      (A.tensorPlaneRead i u) (zero_le_one.trans (le_max_left _ _))
      (A.tensorPlaneRead_smooth i hu) (hball i) (hlocal i)).1
    exact hh.mono_const (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
  have hh := hrestore _ τ (S*(δ*τ)) hτ (hτs.trans hs1)
    (mul_nonneg hS0 (mul_nonneg hδ hτ.le))
    (fun i => (chartedFreeSum_smooth_support (d i).data hρ δ q (A.tensorPlaneRead i u)).1) hsize
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ)) = (D₀*S)*(δ*τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def combinedNonzeroQuadratic {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) (G : Base → Space)
    (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ) (τ : ℝ) :
    SmallModes.Base → PhaseMean.Tensor :=
  fun p => ∑ l : RealModes.QuadraticLabel ι,
    QuadraticMean.displacement τ
      (RealModes.quadraticPhase (fun i => coordinatePhase (φ i)) l)
      (combinedQuadraticCoefficient P ε G φ H τ 0 l) p
theorem free_forced_metric_increment_identity {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (P : Fin 3 → Fin n → Expression) (ε : ℝ) {G : Base → Space}
    (hG : ContDiff ℝ ∞ G) (φ : ι → Base → ℝ) (H : ι → Base → Fin 4 → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hH : ∀ i, ContDiff ℝ ∞ (H i)) (τ : ℝ)
    {V : RealModes.RField 4} (hV : ContDiff ℝ ∞ V) (T : SmallModes.Base → PhaseMean.Tensor) :
    let U := QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
      (fun i => coordinateAmplitude (H i))
    coordinateMetricMap P ε (fun x => G x + (U + V) (planeCoordinateIsometry x)) -
      coordinateMetricMap P ε G - T =
      coordinateFullLinearized P ε G U +
      (coordinateFullLinearized P ε G V + combinedNonzeroQuadratic P ε G φ H τ) +
      (combinedQuadraticMean P ε G φ H τ 0 - T) +
      coordinateQuadraticInteraction P ε G U V + coordinateTaylorRemainder P ε G (U + V) := by
  let U := QuadraticMean.sumDisplacement τ (fun i => coordinatePhase (φ i))
    (fun i => coordinateAmplitude (H i))
  have hU : ContDiff ℝ ∞ U := by
    apply ContDiff.sum
    intro i hi
    exact contDiffOn_univ.mp (RealModes.contDiffOn_displacement
      ((hφ i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn
      ((hH i).comp planeCoordinateIsometry.symm.contDiff).contDiffOn τ)
  have hquad : coordinateFullQuadratic P ε G U =
      combinedQuadraticMean P ε G φ H τ 0 + combinedNonzeroQuadratic P ε G φ H τ :=
    combined_quadratic_expansion P ε G φ H hφ hH τ 0
  have hUV : ContDiff ℝ ∞ (U + V) := hU.add hV
  dsimp only
  rw [coordinate_metric_taylor_identity P ε hG hUV,
    coordinateFullLinearized_add P ε G hU hV,
    coordinateFullQuadratic_add P ε G hU hV, hquad]
  funext p k
  simp only [Pi.add_apply, Pi.sub_apply]
  ring
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes
namespace ChartedMeanFamilyData
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ} {s : ℝ≥0}
  {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
public def quadraticOscillation (d : ChartedMeanFamilyData P ε τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) : SmallModes.Base → Tensor :=
  combinedNonzeroQuadratic P ε d.G d.phase
    (fun j => (d.data j).freeAmplitude hρ δ q f) τ
lemma free_metric_split (d : ChartedMeanFamilyData P 0 τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) :
    realMetricTensor (chartedFreeSum d.data hρ δ q f) =
      d.quadraticMean hρ δ q f + d.quadraticOscillation hρ δ q f := by
  have he := combined_quadratic_expansion P 0 d.G d.phase
    (fun j => (d.data j).freeAmplitude hρ δ q f)
    (fun j => (d.solver j).smoothPhase)
    (fun j => ((d.data j).freeAmplitude hρ δ q f).contDiff) τ 0
  dsimp only at he
  have hz : coordinateQuadraticPolynomial P 0 d.G
      (chartedFreeSum d.data hρ δ q f) 0 = 0 := by
    ext x k
    simp [coordinateQuadraticPolynomial]
  change realMetricTensor (chartedFreeSum d.data hρ δ q f) +
    coordinateQuadraticPolynomial P 0 d.G (chartedFreeSum d.data hρ δ q f) 0 = _ at he
  rw [hz,add_zero] at he
  exact he
end ChartedMeanFamilyData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean JetPolynomial.Perturbation
local instance freeMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance freeMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance freeMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance freeMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance freeMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance freeMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {n : A.centers → ℕ}
  {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
  {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
  {reference : A.centers → SmallModes.Base → Tensor}
public def atlasFreeQuadraticOscillation
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ∀ x : M, CovariantTwoTensor x :=
  A.tensorPlaneRestore (fun i => (d i).quadraticOscillation hρ δ q (A.tensorPlaneRead i u)) +
    A.atlasMetricCross (fun i => spaceCoordinates.symm ∘
      chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u))
theorem atlas_free_metric_split
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u) =
      A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) +
        A.atlasFreeQuadraticOscillation d hρ δ q u := by
  have hsp (i : A.centers) :
      tsupport (chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u)) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp
      ((chartedFreeSum_smooth_support (d i).data hρ δ q (A.tensorPlaneRead i u)).2 hx)
    exact hK i j hj
  rw [atlasFreeOscillation, A.euclidean_vectorPlaneRestore_metric _
    (fun i => (chartedFreeSum_smooth_support (d i).data hρ δ q (A.tensorPlaneRead i u)).1) hsp]
  have he : (fun i => RealModes.realMetricTensor
      (chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u))) =
      (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) +
        (fun i => (d i).quadraticOscillation hρ δ q (A.tensorPlaneRead i u)) := by
    funext i
    exact (d i).free_metric_split hρ δ q (A.tensorPlaneRead i u)
  rw [he,A.tensorPlaneRestore_add]
  change (_ + _) + _ = _ + (_ + _)
  exact add_assoc _ _ _
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open PhaseMean JetPolynomial.Perturbation
local instance incrementMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance incrementMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance incrementMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance incrementMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance incrementMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance incrementMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {n : A.centers → ℕ}
  {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
  {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
  {reference : A.centers → SmallModes.Base → Tensor}
theorem atlas_free_forced_increment
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    {F V : M → Space} (hF : ContMDiff planeModel spaceModel ∞ F)
    (hV : ContMDiff planeModel spaceModel ∞ V) (H : ∀ x : M, CovariantTwoTensor x) :
    let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
    inducedTensor (F+(U+V)) - inducedTensor F - δ^2 • H =
      linearMetricTensor F U +
        (linearMetricTensor F V + A.atlasFreeQuadraticOscillation d hρ δ q u) +
        (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) +
        linearMetricTensor U V + inducedTensor V := by
  let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
  have hU : ContMDiff planeModel spaceModel ∞ U :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (A.atlasFreeOscillation_smooth d hρ δ q u)
  have hm := A.atlas_free_metric_split d hρ δ q u hK
  dsimp only
  funext p
  ext v w
  have hmean := congrArg (fun t : ∀ x : M, CovariantTwoTensor x => t p v w) hm
  have he := inducedForm_free_forced ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) ((hV p).mdifferentiableAt (by simp)) v w (δ^2 * H p v w)
  change inducedForm U p v w =
    A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) p v w +
      A.atlasFreeQuadraticOscillation d hρ δ q u p v w at hmean
  change inducedForm (F+(U+V)) p v w - inducedForm F p v w - δ^2 * H p v w =
    linearMetricForm F U p v w +
      (linearMetricForm F V p v w + A.atlasFreeQuadraticOscillation d hρ δ q u p v w) +
      (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) p v w - δ^2 * H p v w) +
      linearMetricForm U V p v w + inducedForm V p v w
  linarith only [he,hmean]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean
namespace ChartedMeanFamilyData
lemma quadraticMean_unperturbed {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {τ : ℝ} {s : ℝ≥0} {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanFamilyData P 0 τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) :
    d.quadraticMean hρ δ q f = RealModes.zeroPhaseSum τ
      (fun j => coordinatePhase (d.phase j))
      (fun j => coordinateAmplitude ((d.data j).freeAmplitude hρ δ q f)) := by
  ext x k
  simp [quadraticMean,combinedQuadraticMean,coordinateQuadraticMean,
    quadraticMeanCoefficient,conjugated]
end ChartedMeanFamilyData
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.ChartedMeanFamilyData
open PhaseMean
lemma unperturbed_quadraticMean_smooth {n : ℕ} {P : Fin 3 → Fin n → Expression}
    {τ : ℝ} {s : ℝ≥0} {r ρ R : ℝ} {reference : SmallModes.Base → Tensor}
    (d : ChartedMeanFamilyData P 0 τ s r ρ R reference)
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (f : SmallModes.Base → Tensor) :
    ContDiff ℝ ∞ (d.quadraticMean hρ δ q f) := by
  rw [d.quadraticMean_unperturbed]
  exact RealModes.contDiff_zeroPhaseSum
    (fun j => (d.solver j).smoothPhase.comp planeCoordinateIsometry.symm.contDiff)
    (fun j => ((d.data j).freeAmplitude hρ δ q f).contDiff.comp planeCoordinateIsometry.symm.contDiff) τ
end ClosedSurfaceR4.JetPolynomial.Perturbation.ChartedMeanFamilyData
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance incrementBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance incrementBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance incrementBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance incrementBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance incrementBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance incrementBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_free_forced_increment_bound (m : ℕ) (A₀ B₀ : ℝ) (hA : 0 ≤ A₀) (hB : 0 ≤ B₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : A.centers → ℕ}
      {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
      {τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
      {reference : A.centers → SmallModes.Base → Tensor}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
      (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
      (_hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
      (F V : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
      (_hV : ContMDiff planeModel spaceModel ∞ V) (H : ∀ x : M, CovariantTwoTensor x)
      (_hH : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun p => TotalSpace.mk' TensorFiber p (H p))),
      0 < τ → τ ≤ 1 → 0 ≤ δ → δ ≤ τ → ∀ C₁ C₂ C₃ : ℝ,
      let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
      A.WeightedBound τ (m+1) (A₀*(δ*τ)) U →
      A.WeightedBound τ (m+1) (B₀*δ^2) V →
      A.TensorWeightedBound τ m C₁ (linearMetricTensor F U) →
      A.TensorWeightedBound τ m C₂ (linearMetricTensor F V + A.atlasFreeQuadraticOscillation d hρ δ q u) →
      A.TensorWeightedBound τ m C₃
        (A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) - δ^2 • H) →
      A.TensorWeightedBound τ m (C₁+C₂+C₃+D*(δ^3/τ))
        (inducedTensor (F+(U+V)) - inducedTensor F - δ^2 • H) := by
  obtain ⟨D,hD,hd⟩ := A.global_cubic_remainder_bound m A₀ B₀ hA hB
  refine ⟨D,hD,?_⟩
  intro n P τ s r ρ R reference d hρ δ q u hK F V hF hV H hH hτ hτ1 hδ hδτ C₁ C₂ C₃
  dsimp only
  intro hbU hbV h₁ h₂ h₃
  let U := spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u
  have hU : ContMDiff planeModel spaceModel ∞ U :=
    spaceCoordinates.symm.contDiff.contMDiff.comp (A.atlasFreeOscillation_smooth d hρ δ q u)
  let T := A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u))
  have hT : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (T p)) :=
    A.tensorPlaneRestore_smooth (fun i => (d i).unperturbed_quadraticMean_smooth hρ δ q _)
  have hosceq : A.atlasFreeQuadraticOscillation d hρ δ q u = inducedTensor U - T := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (A.atlas_free_metric_split d hρ δ q u hK).symm
  have hosc : ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
      (fun p => TotalSpace.mk' TensorFiber p (A.atlasFreeQuadraticOscillation d hρ δ q u p)) := by
    rw [hosceq]
    exact (A.inducedTensor_smooth hU).sub_section hT
  have hs₁ := A.linearMetricTensor_smooth hF hU
  have hs₂ := (A.linearMetricTensor_smooth hF hV).add_section hosc
  have hs₃ := hT.sub_section (hH.const_smul_section (a := δ^2))
  have hs₄ := (A.linearMetricTensor_smooth hU hV).add_section (A.inducedTensor_smooth hV)
  have hh := A.tensorWeightedBound_add ((hs₁.add_section hs₂).add_section hs₃) hs₄ hτ.le
    (A.tensorWeightedBound_add (hs₁.add_section hs₂) hs₃ hτ.le
      (A.tensorWeightedBound_add hs₁ hs₂ hτ.le h₁ h₂) h₃)
    (hd τ δ hτ hτ1 hδ hδτ U V hU hV hbU hbV)
  have herr : inducedTensor (F+(U+V)) - inducedTensor F - δ^2 • H =
      (linearMetricTensor F U +
        (linearMetricTensor F V + A.atlasFreeQuadraticOscillation d hρ δ q u) +
        (T - δ^2 • H)) + (linearMetricTensor U V + inducedTensor V) := by
    calc
      _ = linearMetricTensor F U +
          (linearMetricTensor F V + A.atlasFreeQuadraticOscillation d hρ δ q u) +
          (T - δ^2 • H) + linearMetricTensor U V + inducedTensor V :=
        A.atlas_free_forced_increment d hρ δ q u hK hF hV H
      _ = _ := by rw [add_assoc]
  change A.TensorWeightedBound τ m _ (inducedTensor (F+(U+V)) - inducedTensor F - δ^2 • H)
  rw [herr]
  exact hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial WeightedEstimates
variable {M V W : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
omit [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma localize_clm (p : M) (χ : M → ℝ) (L : V →L[ℝ] W) (F : M → V) :
    localize p χ (L ∘ F) = L ∘ localize p χ F := by
  funext x
  by_cases hx : x ∈ (chart p).target <;> simp [localize,hx,map_smul]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma weightedBound_clm (L : V →L[ℝ] W) {F : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) {s C : ℝ} {m : ℕ}
    (hs : 0 ≤ s) (hb : A.WeightedBound s m C F) :
    A.WeightedBound s m (‖L‖*C) (L ∘ F) := by
  intro i
  rw [localize_clm]
  exact (hb i).linear uniqueDiffOn_univ hs
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn L
lemma weightedBound_add {F G : M → V}
    (hF : ContMDiff planeModel 𝓘(ℝ,V) ∞ F) (hG : ContMDiff planeModel 𝓘(ℝ,V) ∞ G)
    {s C D : ℝ} {m : ℕ} (hs : 0 ≤ s)
    (hbF : A.WeightedBound s m C F) (hbG : A.WeightedBound s m D G) :
    A.WeightedBound s m (C+D) (F+G) := by
  intro i
  have he : localize (i : M) (A.weight i) (F+G) =
      localize (i : M) (A.weight i) F + localize (i : M) (A.weight i) G := by
    funext x
    by_cases hx : x ∈ (chart (i : M)).target <;> simp [localize,hx,smul_add]
  change WeightedEstimates.WeightedBound univ s m (C+D) (localize (i : M) (A.weight i) (F+G))
  rw [he]
  exact (hbF i).add uniqueDiffOn_univ hs
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hF).contDiffOn
    (localize_smooth (i : M) (A.weight_smooth i) (A.weight_support i) hG).contDiffOn (hbG i)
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
local instance freeResidualFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance freeResidualFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance freeResidualDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance freeResidualDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance freeResidualSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance freeResidualSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_atlas_free_residual
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (q m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : M → Space) (_hF : ContMDiff planeModel spaceModel ∞ F)
      {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).G = A.jetChartMap i F) →
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
        (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) →
      ∀ δ : ℝ, 0 ≤ δ → ∀ u : ∀ x : M, CovariantTwoTensor x,
      ContMDiff planeModel (planeModel.prod 𝓘(ℝ, TensorFiber)) ∞
        (fun x => TotalSpace.mk' TensorFiber x (u x)) →
      (∀ i, FiniteMean.InTrialBall univ (reference i) (r i) (A.tensorPlaneRead i u)) →
      A.TensorWeightedBound s N C u →
      A.TensorWeightedBound τ m (B*(δ*τ)*(τ/s)^(q+1))
        (linearMetricTensor F (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u)) := by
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
  intro F hF τ s d hG hd hτ hs hτs hs1 hK δ hδ u hu hball hbu
  have hη : τ/s ≤ 1 := (div_le_one₀ hs).mpr hτs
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
      (S*(δ*τ)*(τ/s)^(q+1))
      (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i F) (f i)) := by
    have hh := (hfree i (d i).data (hd i) hτ hs hτs hs1 (le_refl 0)
      (by simpa only [zero_div,add_zero] using hη) δ hδ
      (A.tensorPlaneRead i u) (zero_le_one.trans (le_max_left _ _))
      (A.tensorPlaneRead_smooth i hu) (hball i) (hlocal i)).2
    simp only [coordinateFullLinearized_unperturbed,zero_div,add_zero,hG i,A.jetChartMap_plane] at hh
    exact hh.mono_const (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hS i) (mul_nonneg hδ hτ.le))
      (pow_nonneg (div_nonneg hτ.le hs.le) _))
  change A.TensorWeightedBound τ m _
    (linearMetricTensor F (spaceCoordinates.symm ∘ A.vectorPlaneRestore f))
  rw [A.euclidean_vectorPlaneRestore_linearized hF f hf hsp]
  have hh := hrestore _ τ (S*(δ*τ)*(τ/s)^(q+1)) hτ (hτs.trans hs1)
    (by positivity) (fun i => contDiffOn_univ.mp
      (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
        (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hF)).contDiffOn
        (hf i).contDiffOn)) hres
  intro i
  apply (hh i).mono_const
  calc
    D₀*(S*(δ*τ)*(τ/s)^(q+1)) = (D₀*S)*(δ*τ)*(τ/s)^(q+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
      (pow_nonneg (div_nonneg hτ.le hs.le) _)
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
open PhaseMean RealModes WeightedEstimates FiniteMean
theorem uniform_charted_seed_bound {n : ℕ} {P : Fin 3 → Fin n → Expression}
    (p : ChartedMeanProfile P) {ρ R : ℝ} (hρ : 0 < ρ) (q m : ℕ) (C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {G : Base → Space} {hG : ContDiff ℝ ∞ G}
      {φ : Base → ℝ} {K : Compacts Base} {ε τ : ℝ} {s : ℝ≥0}
      {c : PolynomialSolveData P ε G hG φ K τ s}
      {r : ℝ} {reference : SmallModes.Base → Tensor}
      (d : ChartedMeanData c r ρ R reference), p.Fits d →
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ ε →
      τ / s + ε / τ ^ tensorLoss P ≤ 1 → ∀ δ : ℝ, 0 ≤ δ →
      ∀ A : SmallModes.Base → Tensor, 0 ≤ C → ContDiff ℝ ∞ A → InTrialBall Set.univ reference r A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s (PolynomialSolveData.inputOrder (P := P) q m) C A →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m (B * (δ * τ)) (d.freeAmplitude hρ δ q A) := by
  let j := PolynomialSolveData.inputOrder (P := P) q m
  obtain ⟨A₀,hA₀,ha⟩ := uniform_charted_trial_amplitude (R := R) p.openV hρ j C
    (p.inv j) (p.forms j) (p.psi j) (p.oneLEInv j) (p.oneLEForms j) (p.oneLEPsi j)
  let B₀ := (m.factorial : ℝ) * p.J m ^ m *
    correctedSeedBudget (tensorOrder P) p.C p.D q m (p.normal j)
  refine ⟨max 1 (B₀ * A₀),le_max_left _ _,?_⟩
  intro G hG φ K ε τ s c r reference d hd hτ hs hτs hs1 hε hsmall δ hδ A hC hA hball hbA
  have hz : WeightedBound c.e.source s j 0 (A - A) := by
    apply (weightedBound_zero c.e.source s j (F := Tensor)).congr
    intro x _
    exact sub_self (A x)
  obtain ⟨hu,_,_⟩ := ha c d.cutoff d.form d.localBounds d.budgets hd.target
    (congrFun hd.inverse j) (congrFun hd.forms j) (congrFun hd.cutoff j) hs hs1
    A A 0 hC le_rfl hA.contDiffOn hA.contDiffOn
    (fun x _ => hball x (Set.mem_univ x)) (fun x _ => hball x (Set.mem_univ x))
    (hbA.restrict_open c.e.open_source) (hbA.restrict_open c.e.open_source) hz
  have hn : WeightedBound c.e.target s j (p.normal j) (freeNormal c.realMap) := by
    simpa only [hd.normal] using d.budgets.normal_bound j
  have hb := c.originalFreeSeed_bound hδ hτ hs hτs hs1 hε hsmall q m
    (zero_le_one.trans hA₀) (zero_le_one.trans (p.oneLENormal j)) hn (d.amplitude hρ A) hu
  have hb' : supportedWeightedSeminorm K s m (d.freeAmplitude hρ δ q A) ≤
      B₀ * A₀ * (δ * τ) := by
    simpa only [ChartedMeanData.freeAmplitude,hd.coefficients,hd.perturbation,hd.coordinates,B₀] using hb
  exact ((weightedBound_of_supportedSeminorm s m (d.freeAmplitude hρ δ q A)).mono_const hb').mono_const
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hδ hτ.le))
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (planeCoordinateIsometry)
open QuadraticMean (realMode realPartCLM)
lemma realMode_smul {n : ℕ} (θ a : ℝ) (Z : Fin n → ℂ) :
    realMode θ (a • Z) = a • realMode θ Z := by
  change realPartCLM n (QuadraticMean.phase θ • (a • Z)) =
    a • realPartCLM n (QuadraticMean.phase θ • Z)
  rw [smul_comm, map_smul]
lemma realMode_zero {n : ℕ} (θ : ℝ) : realMode θ (0 : Fin n → ℂ) = 0 := by
  change realPartCLM n (QuadraticMean.phase θ • (0 : Fin n → ℂ)) = 0
  rw [smul_zero,map_zero]
lemma realMode_contDiff {n : ℕ} (τ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℂ) => realMode (p.1/τ) p.2) := by
  change ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℂ) =>
    realPartCLM n (QuadraticMean.phase (p.1/τ) • p.2))
  apply (realPartCLM n).contDiff.comp
  apply ContDiff.smul (f := fun p : ℝ × (Fin n → ℂ) => QuadraticMean.phase (p.1/τ))
    (g := fun p : ℝ × (Fin n → ℂ) => p.2)
  · have ha : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℂ) => ((p.1/τ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const τ)
    exact Complex.contDiff_exp.comp (ha.mul contDiff_const)
  · exact contDiff_snd
public def surfaceMode {X : Type*} {n : ℕ} (τ : ℝ) (φ : X → ℝ) (Z : X → Fin n → ℂ) :
    X → Fin n → ℝ := fun p => realMode (φ p/τ) (Z p)
lemma surfaceMode_tsupport {X : Type*} [TopologicalSpace X] {n : ℕ}
    (τ : ℝ) (φ : X → ℝ) (Z : X → Fin n → ℂ) :
    tsupport (surfaceMode τ φ Z) ⊆ tsupport Z := by
  apply closure_mono
  intro x hx
  change Z x ≠ 0
  intro hz
  exact hx (by simp only [surfaceMode,hz,realMode_zero])
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M]
omit [IsManifold planeModel ∞ M] in
lemma surfaceMode_smooth {n : ℕ} (τ : ℝ) {φ : M → ℝ} {Z : M → Fin n → ℂ}
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin n → ℂ) ∞ Z) :
    ContMDiff planeModel 𝓘(ℝ,Fin n → ℝ) ∞ (surfaceMode τ φ Z) :=
  (realMode_contDiff τ).contMDiff.comp (hφ.prodMk_space hZ)
variable [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma restore_displacement {n : ℕ} (i : A.centers) (τ : ℝ)
    (φ : SmallModes.Base → ℝ) (Z : SmallModes.Base → Fin n → ℂ)
    (hZ : tsupport Z ⊆ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    restore (i : M) (A.outer i) (QuadraticMean.displacement τ φ Z ∘ planeCoordinateIsometry) =
      surfaceMode τ (restore (i : M) (A.outer i) (φ ∘ planeCoordinateIsometry))
        (restore (i : M) (A.outer i) (Z ∘ planeCoordinateIsometry)) := by
  funext p
  by_cases hp : p ∈ (chart (i : M)).source
  · simp only [restore,indicator_of_mem hp,Function.comp_apply,surfaceMode,
      QuadraticMean.displacement]
    by_cases hz : Z (planeCoordinateIsometry (chart (i : M) p)) = 0
    · simp only [hz,realMode_zero,smul_zero]
    · rw [A.outer_one i p (A.mem_weight_support_of_plane i hp (hZ (subset_tsupport Z hz))),
        one_smul,one_smul,one_smul]
  · simp only [restore,indicator_of_notMem hp,surfaceMode,realMode_zero]
lemma vectorChartRead_mode_on_support {n : ℕ} (i : A.centers) (τ : ℝ)
    (φ : M → ℝ) (Z : M → Fin n → ℂ) {x : JetPolynomial.Base}
    (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    A.vectorChartRead i (surfaceMode τ φ Z) x =
      realMode (A.vectorChartRead i φ x/τ) (A.vectorChartRead i Z x) := by
  rw [A.vectorChartRead_on_support i _ hx,A.vectorChartRead_on_support i _ hx,
    A.vectorChartRead_on_support i _ hx]
  rfl
lemma vectorChartRead_mode_jets {n : ℕ} (i : A.centers) (τ : ℝ)
    {φ : M → ℝ} {Z : M → Fin n → ℂ}
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin n → ℂ) ∞ Z) (m : ℕ)
    {x : JetPolynomial.Base} (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    iteratedFDeriv ℝ m (A.vectorChartRead i (surfaceMode τ φ Z)) x =
      iteratedFDeriv ℝ m (fun y =>
        realMode (A.vectorChartRead i φ y/τ) (A.vectorChartRead i Z y)) x := by
  apply iteratedFDeriv_eq_on_tsupport (A.chartWeight_smooth i).continuous
    isOpen_univ (subset_univ _) (A.vectorChartRead_smooth i (surfaceMode_smooth τ hφ hZ)).contDiffOn
    ((realMode_contDiff τ).comp ((A.vectorChartRead_smooth i hφ).prodMk
      (A.vectorChartRead_smooth i hZ))).contDiffOn
    (fun y hy => A.vectorChartRead_mode_on_support i τ φ Z (A.chartWeight_tsupport i ▸ hy)) m
  rwa [A.chartWeight_tsupport]
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma coordinateAmplitude_support {K : TopologicalSpace.Compacts JetPolynomial.Base}
    (Z : SupportedField (F := Fin 4 → ℂ) K) :
    tsupport (coordinateAmplitude Z) ⊆ (modeSupport K : Set SmallModes.Base) :=
  (pushSupported planeCoordinateIsometry K Z).tsupport_subset
variable {n : A.centers → ℕ}
  {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
  {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
  {reference : A.centers → SmallModes.Base → Tensor}
public def freeGlobalPhase
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (i : A.centers) (j : Fin 3) : M → ℝ :=
  restore (i : M) (A.outer i) ((d i).phase j)
public def freeGlobalAmplitude
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : Fin 3) : M → Fin 4 → ℂ :=
  restore (i : M) (A.outer i) ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u))
omit [CompactSpace M] in
lemma freeGlobalPhase_smooth
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (i : A.centers) (j : Fin 3) : ContMDiff planeModel 𝓘(ℝ) ∞ (A.freeGlobalPhase d i j) :=
  restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i) ((d i).solver j).smoothPhase
omit [CompactSpace M] in
lemma freeGlobalAmplitude_smooth
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (i : A.centers) (j : Fin 3) :
    ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (A.freeGlobalAmplitude d hρ δ q u i j) :=
  restore_smooth (i : M) (A.outer_smooth i) (A.outer_support i)
    ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u)).contDiff
theorem atlas_free_global_modes
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.atlasFreeOscillation d hρ δ q u = ∑ i : A.centers, ∑ j : Fin 3,
      surfaceMode τ (A.freeGlobalPhase d i j) (A.freeGlobalAmplitude d hρ δ q u i j) := by
  classical
  unfold atlasFreeOscillation vectorPlaneRestore
  apply Finset.sum_congr rfl
  intro i _
  have he : (chartedFreeSum (d i).data hρ δ q (A.tensorPlaneRead i u)) ∘ planeCoordinateIsometry =
      ∑ j : Fin 3, (QuadraticMean.displacement τ (coordinatePhase ((d i).phase j))
        (coordinateAmplitude ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u)))) ∘
          planeCoordinateIsometry := by
    funext x
    simp only [chartedFreeSum,QuadraticMean.sumDisplacement,Function.comp_apply,Finset.sum_apply]
  rw [he]
  have hsum (f : Fin 3 → JetPolynomial.Base → RealModes.RVec 4) :
      restore (i : M) (A.outer i) (∑ j, f j) = ∑ j, restore (i : M) (A.outer i) (f j) := by
    funext p
    by_cases hp : p ∈ (chart (i : M)).source <;>
      simp [restore,hp,Finset.smul_sum]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j _
  have hs := (coordinateAmplitude_support
    ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u))).trans (hK i j)
  simpa only [freeGlobalPhase,freeGlobalAmplitude,coordinatePhase,coordinateAmplitude,
    Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using A.restore_displacement i τ (coordinatePhase ((d i).phase j))
      (coordinateAmplitude ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u))) hs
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
local instance ampReadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance ampReadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance ampReadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance ampReadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance ampReadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance ampReadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem uniform_atlas_amplitude_reads
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    (p : ∀ i, Fin 3 → ChartedMeanProfile (P i)) {ρ R : ℝ} (hρ : 0 < ρ)
    (r : A.centers → ℝ) (reference : A.centers → SmallModes.Base → Tensor)
    (q m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    let N := Finset.univ.sup (fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m)
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {τ : ℝ} {s : ℝ≥0}
      (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i)),
      (∀ i, (d i).Fits (p i)) → 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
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
  intro τ s d hd hτ hs hτs hs1 δ hδ u hu hball hbu k i j
  have horder : PolynomialSolveData.inputOrder (P := P i) q m ≤ N := Finset.le_sup
    (f := fun i : A.centers => PolynomialSolveData.inputOrder (P := P i) q m) (Finset.mem_univ i)
  have hlocal := (hread i u s C hs hs1 hC hu (fun k => (hbu k).mono_order horder)).mono_const
    (le_max_right 1 (D i*C))
  have hseed := hb i j ((d i).data j) (hd i j) hτ hs hτs hs1 (le_refl 0)
    (by simpa only [zero_div,add_zero] using (div_le_one₀ hs).mpr hτs) δ hδ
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
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma freeGlobalAmplitude_tsupport
    {n : A.centers → ℕ} {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
    {ε τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
    {reference : A.centers → SmallModes.Base → Tensor}
    (d : ∀ i, ChartedMeanFamilyData (P i) ε τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base))
    (i : A.centers) (j : Fin 3) :
    tsupport (A.freeGlobalAmplitude d hρ δ q u i j) ⊆ tsupport (A.weight i) := by
  have hs := (coordinateAmplitude_support
    ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u))).trans (hK i j)
  have hh := A.restore_plane_tsupport i
    (coordinateAmplitude ((d i).data j |>.freeAmplitude hρ δ q (A.tensorPlaneRead i u))) hs
  simpa only [freeGlobalAmplitude,coordinateAmplitude,Function.comp_def,
    LinearIsometryEquiv.symm_apply_apply] using hh
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation
public def jetSupport (K : Compacts SmallModes.Base) : Compacts Base :=
  K.map planeCoordinateIsometry.symm planeCoordinateIsometry.symm.continuous
@[simp] lemma modeSupport_jetSupport (K : Compacts SmallModes.Base) :
    modeSupport (jetSupport K) = K := by
  apply SetLike.coe_injective
  change planeCoordinateIsometry '' (planeCoordinateIsometry.symm '' (K : Set SmallModes.Base)) = K
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    simpa only [planeCoordinateIsometry.apply_symm_apply] using hz
  · intro hx
    exact ⟨planeCoordinateIsometry.symm x,⟨x,hx,rfl⟩,
      planeCoordinateIsometry.apply_symm_apply x⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def onModeSupport (K : Compacts SmallModes.Base) (f : SupportedField (F := E) K) :
    SupportedField (F := E) (modeSupport (jetSupport K)) :=
  ⟨f, f.contDiff, fun x hx => f.zero_on_compl (by simpa only [modeSupport_jetSupport] using hx)⟩
@[simp] lemma onModeSupport_apply (K : Compacts SmallModes.Base)
    (f : SupportedField (F := E) K) (x : SmallModes.Base) : onModeSupport K f x = f x := rfl
public def onModeSupportLM (K : Compacts SmallModes.Base) :
    SupportedField (F := E) K →ₗ[ℝ] SupportedField (F := E) (modeSupport (jetSupport K)) where
  toFun := onModeSupport K
  map_add' _ _ := by apply DFunLike.ext; intro x; rfl
  map_smul' _ _ := by apply DFunLike.ext; intro x; rfl
lemma onModeSupport_seminorm (K : Compacts SmallModes.Base) (s : ℝ≥0)
    (hs : 0 < (s : ℝ)) (m : ℕ) (f : SupportedField (F := E) K) :
    supportedWeightedSeminorm (modeSupport (jetSupport K)) s m (onModeSupport K f) =
      supportedWeightedSeminorm K s m f := by
  apply le_antisymm
  · exact supportedSeminorm_le_of_weightedBound hs (apply_nonneg _ _)
      (onModeSupport K f) (weightedBound_of_supportedSeminorm s m f)
  · exact supportedSeminorm_le_of_weightedBound hs (apply_nonneg _ _)
      f (weightedBound_of_supportedSeminorm s m (onModeSupport K f))
end ClosedSurfaceR4.JetPolynomial.Perturbation
end
end

section
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.PhasePartitions
open SmallModes (Base)
public structure CompactPhasePartition (ι : Type*) [Fintype ι]
    (K : Set Base) (U : ι → Set Base) where
  weight : ι → Base → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  le_one : ∀ i x, weight i x ≤ 1
  compact_support : ∀ i, HasCompactSupport (weight i)
  subordinate : ∀ i, tsupport (weight i) ⊆ U i
  sum_eq_one : ∀ x ∈ K, ∑ i, weight i x = 1
namespace CompactPhasePartition
variable {ι : Type*} [Fintype ι] {K : Set Base} {U : ι → Set Base}
public def supportCompact (P : CompactPhasePartition ι K U) (i : ι) : Compacts Base :=
  ⟨tsupport (P.weight i), P.compact_support i⟩
@[simp] theorem coe_supportCompact (P : CompactPhasePartition ι K U) (i : ι) :
    (P.supportCompact i : Set Base) = tsupport (P.weight i) := rfl
theorem supportCompact_subset (P : CompactPhasePartition ι K U) (i : ι) :
    (P.supportCompact i : Set Base) ⊆ U i := P.subordinate i
end CompactPhasePartition
theorem exists_compact_phase_partition {ι : Type*} [Fintype ι]
    {K : Set Base} (hK : IsCompact K) (U : ι → Set Base)
    (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    Nonempty (CompactPhasePartition ι K U) := by
  classical
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Base)
  let V : ι → Set Base := fun i => U i ∩ Metric.ball 0 r
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).inter Metric.isOpen_ball
  have hcoverV : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨i, hi, hr hx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Base))
    hK.isClosed V hV hcoverV
  refine ⟨{
    weight := fun i => ρ i
    smooth := fun i => (ρ i).contMDiff.contDiff
    nonneg := ρ.nonneg
    le_one := ρ.le_one
    compact_support := ?_
    subordinate := fun i x hx => (hρ i hx).1
    sum_eq_one := ?_ }⟩
  · intro i
    apply (isCompact_closedBall (0 : Base) r).of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    exact Metric.ball_subset_closedBall ((hρ i hx).2)
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
theorem exists_finite_compact_phase_partition {ι : Type*}
    {K : Set Base} (hK : IsCompact K) (U : ι → Set Base)
    (hU : ∀ i, IsOpen (U i)) (hcover : K ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, Nonempty (CompactPhasePartition s K (fun i => U i)) := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨s, exists_compact_phase_partition hK (fun i : s => U i)
    (fun i => hU i) ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
end ClosedSurfaceR4.PhasePartitions
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff Topology BigOperators
namespace ClosedSurfaceR4.PhasePartitions
open SmallModes (Base)
open JetPolynomial (SupportedField)
open PhaseMean (ComplexTensor)
namespace CompactPhasePartition
variable {ι : Type*} [Fintype ι] {K : Compacts Base} {U : ι → Set Base}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
public def pieceSupport (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    Compacts Base :=
  ⟨(K : Set Base) ∩ tsupport (P.weight i),
    K.isCompact.inter_right (isClosed_tsupport _)⟩
@[simp] theorem coe_pieceSupport (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    (P.pieceSupport i : Set Base) = (K : Set Base) ∩ tsupport (P.weight i) := rfl
theorem pieceSupport_subset_original (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    (P.pieceSupport i : Set Base) ⊆ K := fun _ hx => hx.1
theorem pieceSupport_subset_domain (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    (P.pieceSupport i : Set Base) ⊆ U i := fun _ hx => P.subordinate i hx.2
public def splitSupported (P : CompactPhasePartition ι (K : Set Base) U)
    (A : SupportedField (F := F) K) (i : ι) : SupportedField (F := F) (P.pieceSupport i) :=
  ContDiffMapSupportedIn.of_support_subset ((P.smooth i).smul A.contDiff)
    (subset_closure.trans (fun _x hx =>
      ⟨A.tsupport_subset (tsupport_smul_subset_right (P.weight i) A hx),
        tsupport_smul_subset_left (P.weight i) A hx⟩))
@[simp] theorem splitSupported_apply (P : CompactPhasePartition ι (K : Set Base) U)
    (A : SupportedField (F := F) K) (i : ι) (x : Base) :
    P.splitSupported A i x = P.weight i x • A x := rfl
public def splitSupportedLM (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    SupportedField (F := F) K →ₗ[ℝ] SupportedField (F := F) (P.pieceSupport i) where
  toFun := fun A => P.splitSupported A i
  map_add' A B := by
    apply DFunLike.ext
    intro x
    change P.weight i x • (A x + B x) = P.weight i x • A x + P.weight i x • B x
    exact smul_add _ _ _
  map_smul' c A := by
    apply DFunLike.ext
    intro x
    change P.weight i x • (c • A x) = c • (P.weight i x • A x)
    exact smul_comm _ _ _
theorem splitSupported_tsupport_subset (P : CompactPhasePartition ι (K : Set Base) U)
    (A : SupportedField (F := F) K) (i : ι) :
    tsupport (P.splitSupported A i) ⊆ U i :=
  (P.splitSupported A i).tsupport_subset.trans (P.pieceSupport_subset_domain i)
theorem sum_splitSupported_apply (P : CompactPhasePartition ι (K : Set Base) U)
    (A : SupportedField (F := F) K) (x : Base) :
    ∑ i, P.splitSupported A i x = A x := by
  classical
  simp only [splitSupported_apply, ← Finset.sum_smul]
  by_cases hx : x ∈ (K : Set Base)
  · rw [P.sum_eq_one x hx, one_smul]
  · simp only [A.zero_on_compl hx, Pi.zero_apply, smul_zero]
theorem sum_splitSupported (P : CompactPhasePartition ι (K : Set Base) U)
    (A : SupportedField (F := F) K) :
    (fun x => ∑ i, P.splitSupported A i x) = A := by
  funext x
  exact P.sum_splitSupported_apply A x
end CompactPhasePartition
theorem exists_split_supported_complex_target {ι : Type*} [Fintype ι]
    (K : Compacts Base) (U : ι → Set Base) (hU : ∀ i, IsOpen (U i))
    (hcover : (K : Set Base) ⊆ ⋃ i, U i)
    (A : SupportedField (F := ComplexTensor) K) :
    ∃ (L : ι → Compacts Base) (B : (i : ι) → SupportedField (F := ComplexTensor) (L i)),
      (∀ i, (L i : Set Base) ⊆ K) ∧ (∀ i, (L i : Set Base) ⊆ U i) ∧
      (∀ x, ∑ i, B i x = A x) := by
  obtain ⟨P⟩ := exists_compact_phase_partition K.isCompact U hU hcover
  exact ⟨P.pieceSupport, P.splitSupported A, P.pieceSupport_subset_original,
    P.pieceSupport_subset_domain, P.sum_splitSupported_apply A⟩
end ClosedSurfaceR4.PhasePartitions
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal BigOperators
namespace ClosedSurfaceR4.PhasePartitions.CompactPhasePartition
open SmallModes (Base)
open JetPolynomial (SupportedField supportedWeightedSeminorm
  weightedBound_of_supportedSeminorm supportedSeminorm_le_of_weightedBound)
open WeightedEstimates
variable {ι : Type*} [Fintype ι] {K : Compacts Base} {U : ι → Set Base}
public def supportedWeight (P : CompactPhasePartition ι (K : Set Base) U) (i : ι) :
    SupportedField (F := ℝ) (P.supportCompact i) :=
  ContDiffMapSupportedIn.of_support_subset (P.smooth i) subset_closure
@[simp] theorem supportedWeight_apply (P : CompactPhasePartition ι (K : Set Base) U)
    (i : ι) (x : Base) : P.supportedWeight i x = P.weight i x := rfl
public def weightSize (P : CompactPhasePartition ι (K : Set Base) U) (m : ℕ) (i : ι) : ℝ :=
  supportedWeightedSeminorm (P.supportCompact i) 1 m (P.supportedWeight i)
theorem weightSize_nonneg (P : CompactPhasePartition ι (K : Set Base) U) (m : ℕ) (i : ι) :
    0 ≤ P.weightSize m i := apply_nonneg _ _
theorem weight_weightedBound (P : CompactPhasePartition ι (K : Set Base) U)
    (m : ℕ) (i : ι) (s : ℝ≥0) (hs : (s : ℝ) ≤ 1) :
    ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (P.weightSize m i) (P.weight i) := by
  exact (weightedBound_of_supportedSeminorm (1 : ℝ≥0) m
    (P.supportedWeight i)).shrink_scale s.coe_nonneg hs
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem splitSupported_bound (P : CompactPhasePartition ι (K : Set Base) U)
    (m : ℕ) (i : ι) (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (A : SupportedField (F := F) K) :
    supportedWeightedSeminorm (P.pieceSupport i) s m (P.splitSupported A i) ≤
      (2 ^ m * P.weightSize m i) * supportedWeightedSeminorm K s m A := by
  have hA := weightedBound_of_supportedSeminorm s m A
  have hprod := (P.weight_weightedBound m i s hs1).smul_real uniqueDiffOn_univ
    s.coe_nonneg (P.weightSize_nonneg m i) (apply_nonneg _ _)
    (P.smooth i).contDiffOn A.contDiff.contDiffOn hA
  exact supportedSeminorm_le_of_weightedBound hs
    (mul_nonneg (mul_nonneg (by positivity) (P.weightSize_nonneg m i))
      (apply_nonneg _ _)) (P.splitSupported A i) hprod
public def splitConstant (P : CompactPhasePartition ι (K : Set Base) U) (m : ℕ) : ℝ :=
  1 + ∑ i, 2 ^ m * P.weightSize m i
theorem one_le_splitConstant (P : CompactPhasePartition ι (K : Set Base) U) (m : ℕ) :
    1 ≤ P.splitConstant m := by
  have hsum : 0 ≤ ∑ i, 2 ^ m * P.weightSize m i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (P.weightSize_nonneg m i))
  change 1 ≤ 1 + ∑ i, 2 ^ m * P.weightSize m i
  linarith
theorem coefficient_le_splitConstant (P : CompactPhasePartition ι (K : Set Base) U)
    (m : ℕ) (i : ι) : 2 ^ m * P.weightSize m i ≤ P.splitConstant m := by
  classical
  have hi : 2 ^ m * P.weightSize m i ≤ ∑ j, 2 ^ m * P.weightSize m j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (P.weightSize_nonneg m j))
      (Finset.mem_univ i)
  change 2 ^ m * P.weightSize m i ≤ 1 + ∑ j, 2 ^ m * P.weightSize m j
  linarith
theorem splitSupported_uniform_bound (P : CompactPhasePartition ι (K : Set Base) U)
    (m : ℕ) (i : ι) (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (A : SupportedField (F := F) K) :
    supportedWeightedSeminorm (P.pieceSupport i) s m (P.splitSupported A i) ≤
      P.splitConstant m * supportedWeightedSeminorm K s m A :=
  (P.splitSupported_bound m i s hs hs1 A).trans
    (mul_le_mul_of_nonneg_right (P.coefficient_le_splitConstant m i) (apply_nonneg _ _))
end ClosedSurfaceR4.PhasePartitions.CompactPhasePartition
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
public structure CompactPhaseFamily (F : JetPolynomial.Base → JetPolynomial.Space)
    (φ : JetPolynomial.Base → ℝ) (K : Compacts SmallModes.Base) where
  centers : Finset K
  charts : centers → GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ)
  partition : PhasePartitions.CompactPhasePartition centers K (fun i => (charts i).chart.source)
theorem exists_compactPhaseFamily
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Compacts SmallModes.Base)
    (hImm : ∀ p ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) p))
    (hgood : ∀ p ∈ (K : Set SmallModes.Base),
      Good (RealModes.realSecondTensor (F ∘ planeCoordinateIsometry.symm) p)
        (phaseDerivative (coordinatePhase φ) p)) : Nonempty (CompactPhaseFamily F φ K) := by
  obtain ⟨t,e,hcover⟩ := finite_good_phase_cover
    (hF.comp planeCoordinateIsometry.symm.contDiff)
    (hφ.comp planeCoordinateIsometry.symm.contDiff) K hImm hgood
  obtain ⟨P⟩ := PhasePartitions.exists_compact_phase_partition K.isCompact
    (fun i : t => (e i).chart.source) (fun i => (e i).chart.open_source) hcover
  exact ⟨⟨t,e,P⟩⟩
namespace CompactPhaseFamily
variable {F : JetPolynomial.Base → JetPolynomial.Space} {φ : JetPolynomial.Base → ℝ}
  {K : Compacts SmallModes.Base} (a : CompactPhaseFamily F φ K)
public def support (i : a.centers) : Compacts JetPolynomial.Base :=
  jetSupport (a.partition.pieceSupport i)
public def split (i : a.centers) : SupportedField (F := ComplexTensor) K →ₗ[ℝ]
    SupportedField (F := ComplexTensor) (modeSupport (a.support i)) :=
  (onModeSupportLM (a.partition.pieceSupport i)).comp (a.partition.splitSupportedLM i)
lemma support_subset (i : a.centers) : (modeSupport (a.support i) : Set SmallModes.Base) ⊆ K := by
  simpa only [support,modeSupport_jetSupport] using a.partition.pieceSupport_subset_original i
lemma support_chart (i : a.centers) :
    (modeSupport (a.support i) : Set SmallModes.Base) ⊆ (a.charts i).chart.source := by
  simpa only [support,modeSupport_jetSupport] using a.partition.pieceSupport_subset_domain i
lemma split_sum (f : SupportedField (F := ComplexTensor) K) (x : SmallModes.Base) :
    ∑ i, a.split i f x = f x := a.partition.sum_splitSupported_apply f x
lemma split_bound (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (m : ℕ) (i : a.centers) (f : SupportedField (F := ComplexTensor) K) :
    supportedWeightedSeminorm (modeSupport (a.support i)) s m (a.split i f) ≤
      a.partition.splitConstant m * supportedWeightedSeminorm K s m f := by
  change supportedWeightedSeminorm (modeSupport (jetSupport (a.partition.pieceSupport i))) s m
    (onModeSupport (a.partition.pieceSupport i) (a.partition.splitSupported f i)) ≤ _
  rw [onModeSupport_seminorm _ s hs]
  exact a.partition.splitSupported_uniform_bound m i s hs hs1 f
end CompactPhaseFamily
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates RealModes
theorem GoodPhaseChart.uniform_unperturbed_solvers_all_profiles
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (K : Compacts JetPolynomial.Base)
    (hK : (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (A : ℕ → ℝ), (∀ m, 1 ≤ A m) →
    ∃ C J : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ (∀ m, 1 ≤ J m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m, WeightedBound e.chart.target s (m+1) (A (m+1))
        (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘ e.chart.symm))) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = e.chart ∧ c.C = C ∧ (∀ m, c.D m = 0) ∧ c.J = J := by
  obtain ⟨ρ,D,E,hρ,hD,_,hnear⟩ := e.uniform_mode_bounds (hF.comp planeCoordinateIsometry.symm.contDiff)
  refine ⟨ρ,hρ,?_⟩
  intro A hA
  choose J hJ hj using fun m => compact_local_weighted_bound e.chart.open_source isOpen_univ
    e.sourceCompact.isCompact e.sourceBound (subset_univ _) e.smooth.contDiffOn m
  let C := fun m => ((m+1).factorial : ℝ) * D (m+1) * A (m+1)^(m+1)
  have hC (m : ℕ) : 0 ≤ C m := mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hD _)))
    (pow_nonneg (zero_le_one.trans (hA _)) _)
  refine ⟨C,J,hC,hJ,?_⟩
  intro G hG B hB hBρ hb τ s hs hs1 hjet
  have hGp := hG.comp planeCoordinateIsometry.symm.contDiff
  obtain ⟨hdom,hbounds⟩ := hnear (G ∘ planeCoordinateIsometry.symm) hGp B hB hBρ hb
  have hmap : ContDiff ℝ ∞ ((G ∘ planeCoordinateIsometry.symm) ∘ e.chart.symm) :=
    hGp.comp e.smoothInverse
  have hP : ∀ k l, (emptyMetricPolynomial k l).SmoothCoeffs univ := fun _ l => Fin.elim0 l
  refine ⟨{
    U := univ
    O := univ
    openU := isOpen_univ
    openO := isOpen_univ
    smoothP := hP
    mapsG := mapsTo_univ _ _
    supportU := subset_univ _
    smoothPhase := hφ
    e := e.chart
    smoothForward := e.smooth.contDiffOn
    smoothInverse := e.smoothInverse.contDiffOn
    supportChart := hK
    phase := fun x _ => e.phase x
    smoothMap := hmap
    domain := hdom.complexDomain hmap
    C := C
    D := fun _ => 0
    J := J
    nonnegC := hC
    nonnegD := fun _ => le_rfl
    oneLEJ := hJ
    coordinates := ?_
    coefficients := fun m => (hbounds (m+1) s (A (m+1)) hs (hA _) (hjet m)).1
    polynomial := ?_
  },rfl,rfl,fun _ => rfl,rfl⟩
  · intro m j _ hjm x hx
    simpa only [one_pow,one_mul] using hj m 1 zero_le_one le_rfl j hjm x hx
  · intro m Z
    rw [phaseChartPolynomialOperator_zero]
    simp
theorem GoodPhaseChart.uniform_unperturbed_solvers
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (K : Compacts JetPolynomial.Base)
    (hK : (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source)
    (A : ℕ → ℝ) (hA : ∀ m, 1 ≤ A m) :
    ∃ (ρ : ℝ) (C J : ℕ → ℝ), 0 < ρ ∧ (∀ m, 0 ≤ C m) ∧ (∀ m, 1 ≤ J m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m, WeightedBound e.chart.target s (m+1) (A (m+1))
        (realTwoJet ((G ∘ planeCoordinateIsometry.symm) ∘ e.chart.symm))) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = e.chart ∧ c.C = C ∧ (∀ m, c.D m = 0) ∧ c.J = J := by
  obtain ⟨ρ,hρ,hall⟩ := e.uniform_unperturbed_solvers_all_profiles hF hφ K hK
  obtain ⟨C,J,hC,hJ,hsolve⟩ := hall A hA
  exact ⟨ρ,C,J,hρ,hC,hJ,hsolve⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates RealModes
theorem GoodPhaseChart.uniform_solvers_of_prefix_all_profiles
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (K : Compacts JetPolynomial.Base)
    (hK : (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℕ → ℝ), (∀ m, 0 ≤ R m) →
    ∃ C J : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ (∀ m, 1 ≤ J m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = e.chart ∧ c.C = C ∧ (∀ m, c.D m = 0) ∧ c.J = J := by
  obtain ⟨ρ,hρ,hall⟩ := e.uniform_unperturbed_solvers_all_profiles hF hφ K hK
  refine ⟨ρ,hρ,?_⟩
  intro R hR
  choose D hD hd using fun m => compact_realTwoJet_comp_prefix_bound e.smoothInverse
    e.targetCompact e.chart.open_target e.targetBound m
  let A := fun m => 1+D m*R m
  have hA (m : ℕ) : 1 ≤ A m :=
    le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (hD m)) (hR m))
  obtain ⟨C,J,hC,hJ,hsolve⟩ := hall A hA
  refine ⟨C,J,hC,hJ,?_⟩
  intro G hG B hB hBρ hb τ s hs hs1 hp
  apply hsolve G hG B hB hBρ hb τ s hs hs1
  intro m
  apply (hd (m+1) (G ∘ planeCoordinateIsometry.symm)
    (hG.comp planeCoordinateIsometry.symm.contDiff) s (R (m+1)) hs hs1 (hR _)
    (hp (m+1))).mono_const
  exact le_add_of_nonneg_left zero_le_one
theorem GoodPhaseChart.uniform_solvers_of_prefix
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (e : GoodPhaseChart (F ∘ planeCoordinateIsometry.symm) (coordinatePhase φ))
    (K : Compacts JetPolynomial.Base)
    (hK : (modeSupport K : Set SmallModes.Base) ⊆ e.chart.source)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) :
    ∃ (ρ : ℝ) (C J : ℕ → ℝ), 0 < ρ ∧ (∀ m, 0 ≤ C m) ∧ (∀ m, 1 ≤ J m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : PolynomialSolveData emptyMetricPolynomial 0 G hG φ K τ s,
        c.e = e.chart ∧ c.C = C ∧ (∀ m, c.D m = 0) ∧ c.J = J := by
  obtain ⟨ρ,hρ,hall⟩ := e.uniform_solvers_of_prefix_all_profiles hF hφ K hK
  obtain ⟨C,J,hC,hJ,hsolve⟩ := hall R hR
  exact ⟨ρ,C,J,hρ,hC,hJ,hsolve⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem CompactPhaseFamily.uniform_solvers_all_profiles
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : Compacts SmallModes.Base} (a : CompactPhaseFamily F φ K)
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℕ → ℝ), (∀ m, 0 ≤ R m) →
    ∃ C J I : a.centers → ℕ → ℝ,
      (∀ i m, 0 ≤ C i m) ∧ (∀ i m, 1 ≤ J i m) ∧ (∀ i m, 1 ≤ I i m) ∧
      (∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (a.charts i).chart.target,
        ‖iteratedFDerivWithin ℝ j (a.charts i).chart.symm (a.charts i).chart.target x‖ ≤ I i m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : (i : a.centers) → PolynomialSolveData emptyMetricPolynomial 0 G hG φ
          (a.support i) τ s,
        (∀ i, (c i).e = (a.charts i).chart) ∧ (∀ i, (c i).C = C i) ∧
        (∀ i m, (c i).D m = 0) ∧ (∀ i, (c i).J = J i) := by
  classical
  choose ρ hρ hall using fun i =>
    (a.charts i).uniform_solvers_of_prefix_all_profiles hF hφ (a.support i) (a.support_chart i)
  obtain ⟨r,hr,_,hrρ⟩ := finite_positive_threshold ρ hρ
  refine ⟨r,hr,?_⟩
  intro R hR
  choose C J hC hJ hsolve using fun i => hall i R hR
  choose I hI hi using fun (i : a.centers) m => compact_local_weighted_bound
    (a.charts i).chart.open_target isOpen_univ (a.charts i).targetCompact.isCompact
    (a.charts i).targetBound (subset_univ _) (a.charts i).smoothInverse.contDiffOn m
  refine ⟨C,J,I,hC,hJ,hI,?_,?_⟩
  · intro i m j _ hj x hx
    simpa only [one_pow,one_mul] using hi i m 1 zero_le_one le_rfl j hj x hx
  · intro G hG B hB hBr hb τ s hs hs1 hp
    choose c he hc hd hj using fun i => hsolve i G hG B hB (hBr.trans_le (hrρ i))
      hb τ s hs hs1 hp
    exact ⟨c,he,hc,hd,hj⟩
theorem CompactPhaseFamily.uniform_solvers
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : Compacts SmallModes.Base} (a : CompactPhaseFamily F φ K)
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) :
    ∃ (ρ : ℝ) (C J I : a.centers → ℕ → ℝ), 0 < ρ ∧
      (∀ i m, 0 ≤ C i m) ∧ (∀ i m, 1 ≤ J i m) ∧ (∀ i m, 1 ≤ I i m) ∧
      (∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (a.charts i).chart.target,
        ‖iteratedFDerivWithin ℝ j (a.charts i).chart.symm (a.charts i).chart.target x‖ ≤ I i m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∃ c : (i : a.centers) → PolynomialSolveData emptyMetricPolynomial 0 G hG φ
          (a.support i) τ s,
        (∀ i, (c i).e = (a.charts i).chart) ∧ (∀ i, (c i).C = C i) ∧
        (∀ i m, (c i).D m = 0) ∧ (∀ i, (c i).J = J i) := by
  obtain ⟨ρ,hρ,hall⟩ := a.uniform_solvers_all_profiles hF hφ
  obtain ⟨C,J,I,hC,hJ,hI,hi,hsolve⟩ := hall R hR
  exact ⟨ρ,C,J,I,hρ,hC,hJ,hI,hi,hsolve⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
variable {n : ℕ}
public def κProfile (P : Fin 3 → Fin n → Expression) (C D : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (SmallModes.errorConstant m (C m))
    (D m * SmallModes.initialConstant 4 (m + tensorOrder P) (C (m + tensorOrder P)))
public def sizeProfile (P : Fin 3 → Fin n → Expression) (C D J : ℕ → ℝ) (q m : ℕ) : ℝ :=
  (m.factorial : ℝ) * 2 ^ m *
    SmallModes.forcedModeBudget 4 (tensorOrder P) C D q m * J m ^ m
public def residualProfile (P : Fin 3 → Fin n → Expression) (C D J : ℕ → ℝ) (q m : ℕ) : ℝ :=
  tensorChartBudget m (J m) (J (m + 1)) * 2 ^ m *
    FiniteParametrix.boundProfile (tensorOrder P + 1)
      (κProfile P C D) (κProfile P C D) q m
theorem κProfile_nonneg (P : Fin 3 → Fin n → Expression) (C D : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (m : ℕ) : 0 ≤ κProfile P C D m :=
  (SmallModes.errorConstant_nonneg m (hC m)).trans (le_max_left _ _)
theorem sizeProfile_nonneg (P : Fin 3 → Fin n → Expression) (C D J : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (hJ : ∀ m, 0 ≤ J m) (q m : ℕ) :
    0 ≤ sizeProfile P C D J q m :=
  mul_nonneg (mul_nonneg (by positivity)
    (SmallModes.forcedModeBudget_nonneg 4 (tensorOrder P) C D hC q m))
    (pow_nonneg (hJ m) _)
theorem residualProfile_nonneg (P : Fin 3 → Fin n → Expression) (C D J : ℕ → ℝ)
    (hC : ∀ m, 0 ≤ C m) (hJ : ∀ m, 0 ≤ J m) (q m : ℕ) :
    0 ≤ residualProfile P C D J q m :=
  mul_nonneg (mul_nonneg (tensorChartBudget_nonneg m (hJ m) (hJ (m + 1))) (by positivity))
    (FiniteParametrix.boundProfile_nonneg (κProfile_nonneg P C D hC)
      (κProfile_nonneg P C D hC) q m)
variable {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : TopologicalSpace.Compacts Base} {s : ℝ≥0}
    (c : PolynomialSolveData P ε G hG φ K τ s)
theorem κ_eq_κProfile {C D : ℕ → ℝ} (hC : c.C = C) (hD : c.D = D) :
    c.κ = κProfile P C D := by
  funext m
  simp only [κ, κProfile, hC, hD]
theorem sizeFactor_eq_sizeProfile {C D J : ℕ → ℝ}
    (hC : c.C = C) (hD : c.D = D) (hJ : c.J = J) (q m : ℕ) :
    c.sizeFactor q m = sizeProfile P C D J q m := by
  simp only [sizeFactor, sizeProfile, hC, hD, hJ]
theorem residualFactor_eq_residualProfile {C D J : ℕ → ℝ}
    (hC : c.C = C) (hD : c.D = D) (hJ : c.J = J) (q m : ℕ) :
    c.residualFactor q m = residualProfile P C D J q m := by
  simp only [residualFactor, residualProfile, hJ, c.κ_eq_κProfile hC hD]
theorem factors_eq_of_profiles
    {ε' τ' : ℝ} {H : Base → Space} {hH : ContDiff ℝ ∞ H} {ψ : Base → ℝ}
    {L : TopologicalSpace.Compacts Base} {s' : ℝ≥0}
    (d : PolynomialSolveData P ε' H hH ψ L τ' s')
    (hC : c.C = d.C) (hD : c.D = d.D) (hJ : c.J = d.J) (q m : ℕ) :
    c.sizeFactor q m = d.sizeFactor q m ∧
      c.residualFactor q m = d.residualFactor q m := by
  constructor
  · exact (c.sizeFactor_eq_sizeProfile hC hD hJ q m).trans
      (d.sizeFactor_eq_sizeProfile rfl rfl rfl q m).symm
  · exact (c.residualFactor_eq_residualProfile hC hD hJ q m).trans
      (d.residualFactor_eq_residualProfile rfl rfl rfl q m).symm
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open TopologicalSpace
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
open PhaseMean WeightedEstimates
variable {n : ℕ} {P : Fin 3 → Fin n → Expression} {ε τ : ℝ}
    {G : Base → Space} {hG : ContDiff ℝ ∞ G} {φ : Base → ℝ}
    {K : Compacts Base} {s : ℝ≥0} (c : PolynomialSolveData P ε G hG φ K τ s)
theorem norm_le_of_weightedBound (hs : 0 < (s : ℝ)) (hs1 : s ≤ 1)
    (I : ℕ → ℝ) (hI : ∀ m, 1 ≤ I m)
    (hcoords : ∀ m j, 1 ≤ j → j ≤ m → ∀ x ∈ c.e.target,
      ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I m)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (f : SupportedField (F := ComplexTensor) (modeSupport K))
    (hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound Set.univ s m C f) :
    c.norm f m ≤ tensorChartBudget m (I m) (I (m + 1)) * C := by
  have hn := supportedSeminorm_le_of_weightedBound hs hC f hb
  have hfield := RealModes.weighted_coordDeriv_of_jets c.e.open_target c.smoothInverse s.coe_nonneg hs1
    (zero_le_one.trans (hI (m + 1))) (hcoords (m + 1))
  have hh := tensorChartPush_bound c.e (modeSupport K) c.supportChart c.smoothInverse hs hs1
    (hI m) (zero_le_one.trans (hI (m + 1))) (hcoords m) hfield f
  exact hh.trans (mul_le_mul_of_nonneg_left hn
    (tensorChartBudget_nonneg m (zero_le_one.trans (hI m)) (zero_le_one.trans (hI (m + 1)))))
end ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData
end
end

section
noncomputable section
open scoped BigOperators
namespace ClosedSurfaceR4.QuadraticMean
lemma realMode_sum {n : ℕ} {ι : Type*} [Fintype ι] (θ : ℝ) (A : ι → CVec n) :
    realMode θ (∑ i, A i) = ∑ i, realMode θ (A i) := by
  funext k
  simp [realMode,realPart,Finset.mul_sum]
lemma displacement_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : ℝ) (φ : Base → ℝ) (A : ι → Base → CVec n) :
    displacement τ φ (fun x => ∑ i, A i x) = fun x => ∑ i, displacement τ φ (A i) x := by
  funext x
  exact realMode_sum (φ x / τ) (fun i => A i x)
end ClosedSurfaceR4.QuadraticMean
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem finite_split_cancellation {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression)
    {G : JetPolynomial.Base → JetPolynomial.Space} (hG : ContDiff ℝ ∞ G)
    (φ : JetPolynomial.Base → ℝ) (K : Compacts SmallModes.Base)
    (L : ι → Compacts JetPolynomial.Base)
    (T : (i : ι) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (modeSupport (L i)))
    (c₀ : (i : ι) → PolynomialSolveData P 0 G hG φ (L i) 1 1)
    (hLK : ∀ i, (modeSupport (L i) : Set SmallModes.Base) ⊆ K)
    (I : ι → ℕ → ℝ) (hI : ∀ i m, 1 ≤ I i m)
    (hi : ∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (c₀ i).e.target,
      ‖iteratedFDerivWithin ℝ j (c₀ i).e.symm (c₀ i).e.target x‖ ≤ I i m)
    (S : ℕ → ℝ) (hS : ∀ m, 1 ≤ S m)
    (hT : ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 → ∀ m i A,
      supportedWeightedSeminorm (modeSupport (L i)) s m (T i A) ≤
        S m * supportedWeightedSeminorm K s m A)
    (hsum : ∀ A x, ∑ i, T i A x = A x) (q : ℕ) :
    ∃ C D : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ (∀ m, 0 ≤ D m) ∧
      ∀ (A : SupportedField (F := ComplexTensor) K) (τ : ℝ) (s : ℝ≥0),
        0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (C m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ / s) ^ (q + 1) * D m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  let b : ι → ℕ → ℝ := fun i m =>
    tensorChartBudget m (I i m) (I i (m + 1)) * S m
  have hbn (i : ι) (m : ℕ) : 0 ≤ b i m :=
    mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let cbase := fun i => (c₀ i).atUnperturbedScale 1 1 le_rfl
  let C := fun m => ∑ i, (cbase i).sizeFactor q m *
    b i (PolynomialSolveData.inputOrder (P := P) q m)
  let D := fun m => ∑ i, (cbase i).residualFactor q m *
    b i (PolynomialSolveData.inputOrder (P := P) q m)
  refine ⟨C, D, ?_, ?_, ?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg ((cbase i).sizeFactor_nonneg q m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg ((cbase i).residualFactor_nonneg q m) (hbn i _))
  · intro A τ s hτ hs hτs hs1
    let c := fun i => (c₀ i).atUnperturbedScale τ s hs1
    have hsmall : τ / s + (0 : ℝ) / τ ^ tensorLoss P ≤ 1 := by
      simpa only [zero_div, add_zero] using (div_le_one₀ hs).mpr hτs
    obtain ⟨X, hX, hsp, hb, hr⟩ := finite_polynomial_cancellation P 0 hG
      (fun _ : ι => φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i => T i A) q
    have hn (i : ι) (m : ℕ) : (c i).norm (T i A) m ≤
        b i m * supportedWeightedSeminorm K s m A := by
      have hbound := (c i).norm_le_of_weightedBound hs hs1 (I i) (hI i) (hi i) m
        (mul_nonneg (zero_le_one.trans (hS m)) (apply_nonneg _ _)) (T i A)
        ((weightedBound_of_supportedSeminorm s m (T i A)).mono_const
          (hT s hs hs1 m i A))
      simpa only [b, mul_assoc] using hbound
    have hsz (i : ι) (m : ℕ) : (c i).size (T i A) q m ≤
        ((cbase i).sizeFactor q m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
      rw [(c i).size_eq_factor]
      exact (mul_le_mul_of_nonneg_left (hn i _) ((cbase i).sizeFactor_nonneg q m)).trans_eq
        (mul_assoc _ _ _).symm
    have hres (i : ι) (m : ℕ) : (c i).residual (T i A) q m ≤
        (τ / s) ^ (q + 1) *
          ((cbase i).residualFactor q m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
      rw [(c i).residual_eq_factor]
      simp only [zero_div, add_zero]
      calc
        _ ≤ ((τ / s) ^ (q + 1) * (cbase i).residualFactor q m) *
            (b i (PolynomialSolveData.inputOrder (P := P) q m) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A) :=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (div_nonneg hτ.le hs.le) _)
              ((cbase i).residualFactor_nonneg q m))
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
        _ ≤ ∑ i, ((cbase i).sizeFactor q m *
            b i (PolynomialSolveData.inputOrder (P := P) q m)) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A :=
          Finset.sum_le_sum (fun i _ => hsz i m)
        _ = _ := (Finset.sum_mul _ _ _).symm
    · intro m
      have hbound : (∑ i, (c i).residual (T i A) q m) ≤
          (τ / s) ^ (q + 1) * D m *
            supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
        calc
          _ ≤ ∑ i, (τ / s) ^ (q + 1) *
              ((cbase i).residualFactor q m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A :=
            Finset.sum_le_sum (fun i _ => hres i m)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      simpa only [coordinateFullLinearized_unperturbed, hdisp, Pi.add_def] using
        (hr m).mono_const hbound
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem profiled_split_cancellation {n : ℕ} {ι : Type*} [Fintype ι]
    (P : Fin 3 → Fin n → Expression) (K : Compacts SmallModes.Base)
    (L : ι → Compacts JetPolynomial.Base)
    (T : (i : ι) → SupportedField (F := ComplexTensor) K →ₗ[ℝ]
      SupportedField (F := ComplexTensor) (modeSupport (L i)))
    (hLK : ∀ i, (modeSupport (L i) : Set SmallModes.Base) ⊆ K)
    (C J I : ι → ℕ → ℝ) (hC : ∀ i m, 0 ≤ C i m)
    (hJ : ∀ i m, 1 ≤ J i m) (hI : ∀ i m, 1 ≤ I i m)
    (S : ℕ → ℝ) (hS : ∀ m, 1 ≤ S m)
    (hT : ∀ (s : ℝ≥0), 0 < (s : ℝ) → s ≤ 1 → ∀ m i A,
      supportedWeightedSeminorm (modeSupport (L i)) s m (T i A) ≤
        S m * supportedWeightedSeminorm K s m A)
    (hsum : ∀ A x, ∑ i, T i A x = A x) (q : ℕ) :
    ∃ Cv Ct : ℕ → ℝ, (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (hG : ContDiff ℝ ∞ G)
        (φ : JetPolynomial.Base → ℝ) (τ : ℝ) (s : ℝ≥0),
        0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      ∀ (c : (i : ι) → PolynomialSolveData P 0 G hG φ (L i) τ s),
        (∀ i, (c i).C = C i) → (∀ i, (c i).D = 0) → (∀ i, (c i).J = J i) →
        (∀ i m j, 1 ≤ j → j ≤ m → ∀ x ∈ (c i).e.target,
          ‖iteratedFDerivWithin ℝ j (c i).e.symm (c i).e.target x‖ ≤ I i m) →
      ∀ A : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (Cv m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ / s) ^ (q + 1) * Ct m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := P) q m) A)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  let b : ι → ℕ → ℝ := fun i m =>
    tensorChartBudget m (I i m) (I i (m + 1)) * S m
  have hbn (i : ι) (m : ℕ) : 0 ≤ b i m :=
    mul_nonneg (tensorChartBudget_nonneg m (zero_le_one.trans (hI i m))
      (zero_le_one.trans (hI i (m + 1)))) (zero_le_one.trans (hS m))
  let V : ι → ℕ → ℝ := fun i m =>
    PolynomialSolveData.sizeProfile P (C i) 0 (J i) q m
  let R : ι → ℕ → ℝ := fun i m =>
    PolynomialSolveData.residualProfile P (C i) 0 (J i) q m
  have hV (i : ι) (m : ℕ) : 0 ≤ V i m :=
    PolynomialSolveData.sizeProfile_nonneg P (C i) 0 (J i) (hC i)
      (fun m => zero_le_one.trans (hJ i m)) q m
  have hR (i : ι) (m : ℕ) : 0 ≤ R i m :=
    PolynomialSolveData.residualProfile_nonneg P (C i) 0 (J i) (hC i)
      (fun m => zero_le_one.trans (hJ i m)) q m
  let Cv := fun m => ∑ i, V i m * b i (PolynomialSolveData.inputOrder (P := P) q m)
  let Ct := fun m => ∑ i, R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)
  refine ⟨Cv, Ct, ?_, ?_, ?_⟩
  · intro m
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hV i m) (hbn i _))
  · intro m
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hR i m) (hbn i _))
  · intro G hG φ τ s hτ hs hτs hs1 c hc hd hj hi A
    have hsmall : τ / s + (0 : ℝ) / τ ^ tensorLoss P ≤ 1 := by
      simpa only [zero_div, add_zero] using (div_le_one₀ hs).mpr hτs
    obtain ⟨X, hX, hsp, hb, hr⟩ := finite_polynomial_cancellation P 0 hG
      (fun _ : ι => φ) L c hτ hs hτs hs1 le_rfl hsmall (fun i => T i A) q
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
        (τ / s) ^ (q + 1) * (R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
          supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
      rw [(c i).residual_eq_factor, (c i).residualFactor_eq_residualProfile (hc i) (hd i) (hj i)]
      simp only [zero_div, add_zero]
      calc
        _ ≤ ((τ / s) ^ (q + 1) * R i m) *
            (b i (PolynomialSolveData.inputOrder (P := P) q m) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A) :=
          mul_le_mul_of_nonneg_left (hn i _)
            (mul_nonneg (pow_nonneg (div_nonneg hτ.le hs.le) _) (hR i m))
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
          (τ / s) ^ (q + 1) * Ct m *
            supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A := by
        calc
          _ ≤ ∑ i, (τ / s) ^ (q + 1) *
              (R i m * b i (PolynomialSolveData.inputOrder (P := P) q m)) *
              supportedWeightedSeminorm K s (PolynomialSolveData.inputOrder (P := P) q m) A :=
            Finset.sum_le_sum (fun i _ => hres i m)
          _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      simpa only [coordinateFullLinearized_unperturbed, hdisp, Pi.add_def] using
        (hr m).mono_const hbound
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set TopologicalSpace
open scoped ContDiff BigOperators NNReal
namespace ClosedSurfaceR4.PhaseGeometry
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
theorem uniform_nearby_good_phase_cancellation_all_profiles
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Compacts SmallModes.Base)
    (hImm : ∀ p ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) p))
    (hgood : ∀ p ∈ (K : Set SmallModes.Base),
      Good (RealModes.realSecondTensor (F ∘ planeCoordinateIsometry.symm) p)
        (phaseDerivative (coordinatePhase φ) p))
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (R : ℕ → ℝ), (∀ m, 0 ≤ R m) → ∀ q : ℕ,
    ∃ Cv Ct : ℕ → ℝ,
      (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∀ A : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (Cv m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ/s)^(q+1) * Ct m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  classical
  obtain ⟨a⟩ := exists_compactPhaseFamily hF hφ K hImm hgood
  obtain ⟨ρ,hρ,hall⟩ := a.uniform_solvers_all_profiles hF hφ
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  obtain ⟨C,J,I,hC,hJ,hI,hi,hsol⟩ := hall R hR
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩ := profiled_split_cancellation emptyMetricPolynomial K
    a.support a.split a.support_subset C J I hC hJ hI a.partition.splitConstant
    a.partition.one_le_splitConstant a.split_bound a.split_sum q
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ s hτ hs hτs hs1 hp A
  obtain ⟨c,he,hc,hd,hj⟩ := hsol G hG B hB hBρ hb τ s hs hs1 hp
  apply hcancel G hG φ τ s hτ hs hτs hs1 c hc _ hj _ A
  · intro i
    funext m
    exact hd i m
  · intro i m j hj₁ hjm x hx
    rw [he i] at hx ⊢
    exact hi i m j hj₁ hjm x hx
theorem uniform_nearby_good_phase_cancellation
    {F : JetPolynomial.Base → JetPolynomial.Space} (hF : ContDiff ℝ ∞ F)
    {φ : JetPolynomial.Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (K : Compacts SmallModes.Base)
    (hImm : ∀ p ∈ (K : Set SmallModes.Base),
      Function.Injective (fderiv ℝ (F ∘ planeCoordinateIsometry.symm) p))
    (hgood : ∀ p ∈ (K : Set SmallModes.Base),
      Good (RealModes.realSecondTensor (F ∘ planeCoordinateIsometry.symm) p)
        (phaseDerivative (coordinatePhase φ) p))
    (R : ℕ → ℝ) (hR : ∀ m, 0 ≤ R m) (q : ℕ) :
    ∃ (ρ : ℝ) (Cv Ct : ℕ → ℝ), 0 < ρ ∧
      (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : JetPolynomial.Base → JetPolynomial.Space) (_hG : ContDiff ℝ ∞ G)
        (B : ℝ), 0 ≤ B → B < ρ →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 2 B
        ((G ∘ planeCoordinateIsometry.symm) - (F ∘ planeCoordinateIsometry.symm)) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
      (∀ m j, j ≤ m+2 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ 1 j (R m/(s:ℝ)^(j-2))
        (G ∘ planeCoordinateIsometry.symm)) →
      ∀ A : SupportedField (F := ComplexTensor) K,
      ∃ X : RealModes.RField 4, ContDiff ℝ ∞ X ∧ tsupport X ⊆ K ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          (Cv m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A) X) ∧
        (∀ m, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ τ m
          ((τ/s)^(q+1) * Ct m * supportedWeightedSeminorm K s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) A)
          (RealModes.realLinearizedTensor (G ∘ planeCoordinateIsometry.symm) X +
            QuadraticMean.displacement τ (coordinatePhase φ) A)) := by
  obtain ⟨ρ,hρ,hall⟩ := uniform_nearby_good_phase_cancellation_all_profiles hF hφ K hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩ := hall R hR q
  exact ⟨ρ,Cv,Ct,hρ,hCv,hCt,hcancel⟩
end ClosedSurfaceR4.PhaseGeometry
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance nearbyPhaseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance nearbyPhaseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance nearbyPhaseDualAdd : ∀ p : M,
    ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance nearbyPhaseDualSmul : ∀ p : M,
    ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance nearbyPhaseSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance nearbyPhaseSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_nearby_phase_cancellation_all_profiles
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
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
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        (∀ i m l, l ≤ m + 2 → WeightedEstimates.WeightedBound univ 1 l
          (R i m / (s : ℝ) ^ (l - 2)) (spaceCoordinates ∘ A.vectorPlaneRead i G)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ / s) ^ (q + 1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  have hlocal (i : A.centers) (j : ι i) :=
    PhaseGeometry.uniform_nearby_good_phase_cancellation_all_profiles (A.jetChartMap_smooth i hF)
      (hφ i j) (modeSupport (K i j))
      (by simpa only [A.jetChartMap_plane] using hImm i j)
      (by simpa only [A.jetChartMap_plane] using hgood i j)
  choose ρ hρ hall using hlocal
  refine ⟨ρ,hρ,?_⟩
  intro R hR q
  choose Cv Ct hCv hCt solve using fun i j => hall i j (R i) (hR i) q
  choose Dv hDv hv using fun m => A.vectorPlaneRestore_bound (V := RealModes.RVec 4) m
  choose Dt hDt ht using fun m => A.global_linearized_residual_bound m
  refine ⟨fun i j m => Dv m * Cv i j m, fun i j m => Dt m * Ct i j m,
    fun i j m => mul_nonneg (hDv m) (hCv i j m),
    fun i j m => mul_nonneg (hDt m) (hCt i j m), ?_⟩
  intro G hG B hB hBρ hnear τ s hτ hs hτs hs1 hprefix target
  choose X hX hsp hb hr using fun i j => solve i j (A.jetChartMap i G)
    (A.jetChartMap_smooth i hG) (B i j) (hB i j) (hBρ i j)
    (by simpa only [A.jetChartMap_plane] using hnear i j) τ s hτ hs hτs hs1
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
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)
  let t : A.centers → ℕ → ℝ := fun i m => ∑ j, Ct i j m *
    supportedWeightedSeminorm (modeSupport (K i j)) s
      (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)
  have hvn (i : A.centers) (m : ℕ) : 0 ≤ v i m :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hCv i j m) (apply_nonneg _ _))
  have htn (i : A.centers) (m : ℕ) : 0 ≤ t i m :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hCt i j m) (apply_nonneg _ _))
  have hsize (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m (v i m) (Y i) :=
    WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ _ _
      (fun j _ => (hX i j).contDiffOn) (fun j _ => hb i j m)
  have hlin (i : A.centers) :
      RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) (Y i) =
        fun x => ∑ j, RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i G) (X i j) x := by
    simpa only [coordinateFullLinearized_unperturbed, A.jetChartMap_plane] using
      coordinateFullLinearized_sum emptyMetricPolynomial 0 (A.jetChartMap i G)
        Finset.univ (X i) (hX i)
  have hres (i : A.centers) (m : ℕ) : WeightedEstimates.WeightedBound univ τ m
      ((τ / s) ^ (q + 1) * t i m)
      (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) (Y i) + T i) := by
    have he : (RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) (Y i) + T i) =
        fun x => ∑ j, (RealModes.realLinearizedTensor
          (spaceCoordinates ∘ A.vectorPlaneRead i G) (X i j) x +
            QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x) := by
      funext x
      rw [Pi.add_apply, hlin]
      exact Finset.sum_add_distrib.symm
    rw [he]
    have hsum := WeightedEstimates.WeightedBound.finset_sum uniqueDiffOn_univ hτ.le Finset.univ
      (fun j => (τ / s) ^ (q + 1) * Ct i j m *
        supportedWeightedSeminorm (modeSupport (K i j)) s
          (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))
      (fun j => RealModes.realLinearizedTensor (spaceCoordinates ∘ A.vectorPlaneRead i G) (X i j) +
        QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j))
      (fun j _ => (RealModes.contDiffOn_realLinearizedTensor isOpen_univ
        (spaceCoordinates.contDiff.comp (A.vectorPlaneRead_smooth i hG)).contDiffOn
        (hX i j).contDiffOn).add (hd i j).contDiffOn)
      (fun j _ => by simpa only [A.jetChartMap_plane] using hr i j m)
    simpa only [t, Finset.mul_sum, mul_assoc, Pi.add_apply] using hsum
  refine ⟨A.vectorPlaneRestore Y, A.vectorPlaneRestore_smooth Y hY, ?_, ?_⟩
  · intro m
    have hh := hv m Y τ (∑ i, v i m) hτ (hτs.trans hs1)
      (Finset.sum_nonneg (fun i _ => hvn i m)) hY
      (fun i => (hsize i m).mono_const
        (Finset.single_le_sum (fun k _ => hvn k m) (Finset.mem_univ i)))
    simpa only [v, Finset.mul_sum, mul_assoc] using hh
  · intro m
    have hη : 0 ≤ (τ / s) ^ (q + 1) := pow_nonneg (div_nonneg hτ.le hs.le) _
    have hh := ht m G hG Y hY hYs T hT τ ((τ / s) ^ (q + 1) * ∑ i, t i m)
      hτ (hτs.trans hs1) (mul_nonneg hη (Finset.sum_nonneg (fun i _ => htn i m)))
      (fun i => (hres i m).mono_const (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun k _ => htn k m) (Finset.mem_univ i)) hη))
    have he : Dt m * ((τ / s) ^ (q + 1) * ∑ i, t i m) =
        (τ / s) ^ (q + 1) * ∑ i : A.centers, ∑ j, (Dt m * Ct i j m) *
          supportedWeightedSeminorm (modeSupport (K i j)) s
            (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j) := by
      calc
        _ = (τ / s) ^ (q + 1) * (Dt m * ∑ i, t i m) := by ring
        _ = _ := by simp only [t, Finset.mul_sum, mul_assoc]
    rw [he] at hh
    exact hh
theorem atlas_nearby_phase_cancellation
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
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
    (R : A.centers → ℕ → ℝ) (hR : ∀ i m, 0 ≤ R i m) (q : ℕ) :
    ∃ (ρ : (i : A.centers) → ι i → ℝ)
      (C D : (i : A.centers) → ι i → ℕ → ℝ),
      (∀ i j, 0 < ρ i j) ∧ (∀ i j m, 0 ≤ C i j m) ∧ (∀ i j m, 0 ≤ D i j m) ∧
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G)
        (B : (i : A.centers) → ι i → ℝ),
        (∀ i j, 0 ≤ B i j) → (∀ i j, B i j < ρ i j) →
        (∀ i j, WeightedEstimates.WeightedBound univ 1 2 (B i j)
          ((spaceCoordinates ∘ A.vectorPlaneRead i G) -
            (spaceCoordinates ∘ A.vectorPlaneRead i F))) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        (∀ i m l, l ≤ m + 2 → WeightedEstimates.WeightedBound univ 1 l
          (R i m / (s : ℝ) ^ (l - 2)) (spaceCoordinates ∘ A.vectorPlaneRead i G)) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ / s) ^ (q + 1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  obtain ⟨ρ,hρ,hall⟩ := A.atlas_nearby_phase_cancellation_all_profiles F hF φ hφ K hK hImm hgood
  obtain ⟨C,D,hC,hD,hcancel⟩ := hall R hR q
  exact ⟨ρ,C,D,hρ,hC,hD,hcancel⟩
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
local instance inputPhaseFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputPhaseFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputPhaseDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputPhaseDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputPhaseSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputPhaseSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem atlas_input_phase_cancellation_all_profiles
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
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
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P : ℕ → ℝ), (∀ m, 0 ≤ P m) → ∀ q : ℕ,
    ∃ C D : (i : A.centers) → ι i → ℕ → ℝ,
      (∀ i j m, 0 ≤ C i j m) ∧ (∀ i j m, 0 ≤ D i j m) ∧
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  classical
  choose E hE he using fun (i : A.centers) m => A.vectorPlaneRead_prefix_bounds (V := Space) i 2 m
  choose E₀ hE₀ he₀ using fun i : A.centers => A.vectorPlaneRead_bound (V := Space) i 2
  let L : ℝ := ‖spaceCoordinates.toContinuousLinearMap‖
  obtain ⟨r,hr,hall⟩ := A.atlas_nearby_phase_cancellation_all_profiles F hF φ hφ K hK
    hImm hgood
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
  intro G hG B hB hBρ hb τ s hτ hs hτs hs1 hp target
  have hbnd (i j) : L*E₀ i*B < r i j := by
    have hh := (lt_div_iff₀ (show 0 < 1+L*E₀ i by linarith [hL₀ i])).mp
      (hBρ.trans_le (hρr ⟨i,j⟩))
    nlinarith
  apply hsolve G hG (fun i _ => L*E₀ i*B)
    (fun i _ => mul_nonneg (hL₀ i) hB) hbnd _ τ s hτ hs hτs hs1 _ target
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
theorem atlas_input_phase_cancellation
    {ι : A.centers → Type*} [∀ i, Fintype (ι i)]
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
    (P : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) (q : ℕ) :
    ∃ (ρ : ℝ) (C D : (i : A.centers) → ι i → ℕ → ℝ),
      0 < ρ ∧ (∀ i j m, 0 ≤ C i j m) ∧ (∀ i j m, 0 ≤ D i j m) ∧
      ∀ (G : M → Space) (_hG : ContMDiff planeModel spaceModel ∞ G) (B : ℝ),
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ target : ∀ i j, SupportedField (F := ComplexTensor) (modeSupport (K i j)),
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ, RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (∑ i : A.centers, ∑ j, C i j m * supportedWeightedSeminorm (modeSupport (K i j))
            s (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j)) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          ((τ/s)^(q+1) * ∑ i : A.centers, ∑ j, D i j m *
            supportedWeightedSeminorm (modeSupport (K i j)) s
              (PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q m) (target i j))
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun i x => ∑ j,
              QuadraticMean.displacement τ (coordinatePhase (φ i j)) (target i j) x))) := by
  obtain ⟨ρ,hρ,hall⟩ := A.atlas_input_phase_cancellation_all_profiles F hF φ hφ K hK hImm hgood
  obtain ⟨C,D,hC,hD,hcancel⟩ := hall P hP q
  exact ⟨ρ,C,D,hρ,hC,hD,hcancel⟩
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
local instance phaseReadBoundFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance phaseReadBoundFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance phaseReadBoundDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance phaseReadBoundDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance phaseReadBoundSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance phaseReadBoundSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem phase_read_gradient_bound {ι : Type*} [Fintype ι]
    (φ : ι → M → ℝ) (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a)) (m : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ k a (s : ℝ), 0 ≤ s → s ≤ 1 →
      ∀ v : SmallModes.Base, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m P
        (SmallModes.coordDeriv v (A.vectorPlaneRead k (φ a))) := by
  classical
  choose C hC hc using fun (k : A.centers) (a : ι) => compact_smooth_bound
    (A.vectorChartRead_smooth k (hφ a))
    (localize_compact (k : M) (A.outer_support k) (φ a)) (m+1)
  let P := ∑ k : A.centers, ∑ a : ι, C k a
  have hP : 0 ≤ P := Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun a _ => hC k a))
  refine ⟨P,hP,?_⟩
  intro k a s hs hs1 v hv
  have hb := weightedBound_comp_isometry planeCoordinateIsometry.symm
    (A.vectorChartRead_smooth k (hφ a)) (hc k a)
  change WeightedEstimates.WeightedBound univ 1 (m+1) (C k a) (A.vectorPlaneRead k (φ a)) at hb
  have hd := hb.directional isOpen_univ (by norm_num : (0:ℝ)<1)
    (A.vectorPlaneRead_smooth k (hφ a)).contDiffOn v
  have hsize : ‖v‖*(C k a/1) ≤ C k a := by
    simpa only [div_one] using mul_le_of_le_one_left (hC k a) hv
  have hd' := (hd.mono_const hsize).shrink_scale hs hs1
  apply hd'.mono_const
  have h₁ : C k a ≤ ∑ b : ι, C k b := Finset.single_le_sum
    (fun b _ => hC k b) (Finset.mem_univ a)
  have h₂ : (∑ b : ι, C k b) ≤ P := Finset.single_le_sum
    (fun j _ => Finset.sum_nonneg (fun b _ => hC j b)) (Finset.mem_univ k)
  exact h₁.trans h₂
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial (planeCoordinateIsometry)
open QuadraticMean (realMode realPartCLM)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma vectorChartRead_mode_fderiv {n : ℕ} (i : A.centers) (τ : ℝ)
    {φ : M → ℝ} {Z : M → Fin n → ℂ}
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin n → ℂ) ∞ Z)
    {x : JetPolynomial.Base} (hx : x ∈ (A.chartWeightCompact i : Set JetPolynomial.Base)) :
    fderiv ℝ (A.vectorChartRead i (surfaceMode τ φ Z)) x =
      fderiv ℝ (fun y => realMode (A.vectorChartRead i φ y/τ) (A.vectorChartRead i Z y)) x := by
  ext v : 1
  have hh := congrArg (fun T => T (fun _ : Fin 1 => v)) (A.vectorChartRead_mode_jets i τ hφ hZ 1 hx)
  simpa only [iteratedFDeriv_one_apply] using hh
lemma vectorPlaneRead_mode_fderiv {n : ℕ} (i : A.centers) (τ : ℝ)
    {φ : M → ℝ} {Z : M → Fin n → ℂ}
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin n → ℂ) ∞ Z)
    {x : SmallModes.Base}
    (hx : x ∈ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    fderiv ℝ (A.vectorPlaneRead i (surfaceMode τ φ Z)) x =
      fderiv ℝ (QuadraticMean.displacement τ (A.vectorPlaneRead i φ) (A.vectorPlaneRead i Z)) x := by
  obtain ⟨y,hy,rfl⟩ := hx
  let f := fun y => realMode (A.vectorChartRead i φ y/τ) (A.vectorChartRead i Z y)
  have hf : ContDiff ℝ ∞ f := (realMode_contDiff τ).comp
    ((A.vectorChartRead_smooth i hφ).prodMk (A.vectorChartRead_smooth i hZ))
  change fderiv ℝ (A.vectorChartRead i (surfaceMode τ φ Z) ∘ planeCoordinateIsometry.symm) _ =
    fderiv ℝ (f ∘ planeCoordinateIsometry.symm) _
  rw [fderiv_comp _ ((A.vectorChartRead_smooth i (surfaceMode_smooth τ hφ hZ)).differentiable
      (by simp) _) (planeCoordinateIsometry.symm.differentiableAt),
    fderiv_comp _ (hf.differentiable (by simp) _) (planeCoordinateIsometry.symm.differentiableAt),
    LinearIsometryEquiv.symm_apply_apply,A.vectorChartRead_mode_fderiv i τ hφ hZ hy]
omit [CompactSpace M] in
lemma vectorPlaneRead_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (i : A.centers)
    (L : V →L[ℝ] W) (F : M → V) :
    A.vectorPlaneRead i (L ∘ F) = L ∘ A.vectorPlaneRead i F := by
  funext x
  change localize (i : M) (A.outer i) (L ∘ F) (planeCoordinateIsometry.symm x) =
    L (localize (i : M) (A.outer i) F (planeCoordinateIsometry.symm x))
  by_cases hx : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target <;>
    simp [localize,hx,map_smul]
omit [CompactSpace M] in
lemma vectorPlaneRead_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (i : A.centers) (F : ι → M → V) :
    A.vectorPlaneRead i (∑ j, F j) = ∑ j, A.vectorPlaneRead i (F j) := by
  funext x
  simpa only [vectorPlaneRead,vectorChartRead,Function.comp_apply,Finset.sum_apply] using
    congrFun (localize_sum Finset.univ (i : M) (A.outer i) F) (planeCoordinateIsometry.symm x)
omit [CompactSpace M] in
lemma vectorPlaneRead_const_smul {n : ℕ} (i : A.centers) (c : ℂ) (Z : M → Fin n → ℂ) :
    A.vectorPlaneRead i (fun p => c • Z p) = fun x => c • A.vectorPlaneRead i Z x := by
  funext x
  by_cases hx : planeCoordinateIsometry.symm x ∈ (chart (i : M)).target
  · simp only [vectorPlaneRead,vectorChartRead,localize,Function.comp_apply,indicator_of_mem hx]
    exact smul_comm _ _ _
  · simp only [vectorPlaneRead,vectorChartRead,localize,Function.comp_apply,indicator_of_notMem hx,
      smul_zero]
lemma vectorPlaneRead_modes_fderiv {ι : Type*} [Fintype ι] (i : A.centers) (τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j))
    {x : SmallModes.Base}
    (hx : x ∈ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    fderiv ℝ (A.vectorPlaneRead i (∑ j, surfaceMode τ (φ j) (Z j))) x =
      fderiv ℝ (QuadraticMean.sumDisplacement τ
        (fun j => A.vectorPlaneRead i (φ j)) (fun j => A.vectorPlaneRead i (Z j))) x := by
  classical
  rw [A.vectorPlaneRead_sum]
  change fderiv ℝ (∑ j, A.vectorPlaneRead i (surfaceMode τ (φ j) (Z j))) x =
    fderiv ℝ (fun y => ∑ j, QuadraticMean.displacement τ (A.vectorPlaneRead i (φ j))
      (A.vectorPlaneRead i (Z j)) y) x
  have he : (∑ j, A.vectorPlaneRead i (surfaceMode τ (φ j) (Z j))) =
      fun y => ∑ j, A.vectorPlaneRead i (surfaceMode τ (φ j) (Z j)) y := by
    funext y
    exact Finset.sum_apply _ _ _
  have hloc (j : ι) : DifferentiableAt ℝ (QuadraticMean.displacement τ
      (A.vectorPlaneRead i (φ j)) (A.vectorPlaneRead i (Z j))) x :=
    ((realMode_contDiff τ).comp ((A.vectorPlaneRead_smooth i (hφ j)).prodMk
      (A.vectorPlaneRead_smooth i (hZ j)))).differentiable (by simp) x
  rw [he,fderiv_fun_sum (fun j _ =>
    (A.vectorPlaneRead_smooth i (surfaceMode_smooth τ (hφ j) (hZ j))).differentiable (by simp) x),
    fderiv_fun_sum (fun j _ => hloc j)]
  apply Finset.sum_congr rfl
  intro j _
  exact A.vectorPlaneRead_mode_fderiv i τ (hφ j) (hZ j) hx
lemma vectorPlaneRead_modes_metric {ι : Type*} [Fintype ι] [DecidableEq ι] (i : A.centers) (τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j))
    {x : SmallModes.Base}
    (hx : x ∈ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    RealModes.realMetricTensor (A.vectorPlaneRead i (∑ j, surfaceMode τ (φ j) (Z j))) x =
      RealModes.zeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
        (fun j => A.vectorPlaneRead i (Z j)) x +
      RealModes.nonzeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
        (fun j => A.vectorPlaneRead i (Z j)) x := by
  classical
  have hd := A.vectorPlaneRead_modes_fderiv i τ φ Z hφ hZ hx
  have he : RealModes.realMetricTensor (A.vectorPlaneRead i (∑ j, surfaceMode τ (φ j) (Z j))) x =
      RealModes.realMetricTensor (QuadraticMean.sumDisplacement τ
        (fun j => A.vectorPlaneRead i (φ j)) (fun j => A.vectorPlaneRead i (Z j))) x := by
    ext k
    simp only [RealModes.realMetricTensor_apply, RealModes.realMetric,SmallModes.coordDeriv,hd]
  rw [he]
  exact RealModes.realMetric_sumDisplacement
    (fun j => (A.vectorPlaneRead_smooth i (hφ j)).differentiable (by simp) x)
    (fun j => (A.vectorPlaneRead_smooth i (hZ j)).differentiable (by simp) x) τ
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Complex
open scoped ContDiff BigOperators
namespace ClosedSurfaceR4.QuadraticMean
lemma conjugate_I_smul {n : ℕ} (B : CVec n) :
    conjugate (Complex.I • B) = (-Complex.I) • conjugate B := by
  ext k
  simp [conjugate,Pi.smul_apply,smul_eq_mul]
lemma zeroPair_quadrature {n : ℕ} (θ : ℝ) (A B : CVec n) :
    2 * zeroPair A B = realMode θ A ⬝ᵥ realMode θ B +
      realMode θ (Complex.I • A) ⬝ᵥ realMode θ (Complex.I • B) := by
  have hc : (Complex.I • A) ⬝ᵥ conjugate (Complex.I • B) = A ⬝ᵥ conjugate B := by
    rw [conjugate_I_smul,smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  have hd : (Complex.I • A) ⬝ᵥ (Complex.I • B) = -(A ⬝ᵥ B) := by
    rw [smul_dotProduct,dotProduct_smul]
    simp [smul_eq_mul,← mul_assoc]
  rw [realMode_self_phase,realMode_self_phase,hc,hd]
  simp only [zeroPair,mul_neg,neg_re]
  ring
lemma derivativeAmplitude_const_smul {n : ℕ} {φ : Base → ℝ} {Z : Base → CVec n}
    {p : Base} (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) (c : ℂ) (v : Base) :
    derivativeAmplitude τ φ (fun x => c • Z x) v p = c • derivativeAmplitude τ φ Z v p := by
  unfold derivativeAmplitude
  have hd : fderiv ℝ (fun x => c • Z x) p = c • fderiv ℝ Z p :=
    (hZ.hasFDerivAt.const_smul c).fderiv
  rw [hd]
  simp only [smul_apply,smul_add,smul_smul]
  congr 1
  rw [mul_comm]
end ClosedSurfaceR4.QuadraticMean
namespace ClosedSurfaceR4.RealModes
open QuadraticMean PhaseMean
lemma phaseZeroTensor_quadrature {n : ℕ} {φ : SmallModes.Base → ℝ}
    {Z : SmallModes.Base → QuadraticMean.CVec n} {p : SmallModes.Base}
    (hφ : DifferentiableAt ℝ φ p) (hZ : DifferentiableAt ℝ Z p) (τ : ℝ) :
    (2 : ℝ) • phaseZeroTensor τ φ Z p =
      realMetricTensor (displacement τ φ Z) p +
      realMetricTensor (displacement τ φ (fun x => Complex.I • Z x)) p := by
  ext k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,phaseZeroTensor,realMetricTensor_apply,
    realMetric,SmallModes.coordDeriv]
  have hi : DifferentiableAt ℝ (fun x => Complex.I • Z x) p := hZ.const_smul Complex.I
  rw [derivative_displacement hφ hZ,derivative_displacement hφ hZ,
    derivative_displacement hφ hi,
    derivative_displacement hφ hi,
    derivativeAmplitude_const_smul hZ,derivativeAmplitude_const_smul hZ]
  exact zeroPair_quadrature _ _ _
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance globalModeMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance globalModeMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance globalModeMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance globalModeMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance globalModeMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance globalModeMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem global_mode_metric (τ : ℝ) (φ : M → ℝ) (Z : M → Fin 4 → ℂ)
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ Z) :
    inducedTensor (spaceCoordinates.symm ∘ surfaceMode τ φ Z) =
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        RealModes.realMetricTensor (QuadraticMean.displacement τ
          (A.vectorPlaneRead i φ) (A.vectorPlaneRead i Z)) x) := by
  have he (i : A.centers) :
      spaceCoordinates ∘ A.vectorPlaneRead i (spaceCoordinates.symm ∘ surfaceMode τ φ Z) =
        A.vectorPlaneRead i (surfaceMode τ φ Z) := by
    have hr : A.vectorPlaneRead i (spaceCoordinates.symm ∘ surfaceMode τ φ Z) =
        spaceCoordinates.symm ∘ A.vectorPlaneRead i (surfaceMode τ φ Z) :=
      A.vectorPlaneRead_clm i spaceCoordinates.symm.toContinuousLinearMap (surfaceMode τ φ Z)
    rw [hr]
    funext x
    exact spaceCoordinates.apply_symm_apply _
  rw [← A.metric_from_chart_reads
    (spaceCoordinates.symm.contDiff.contMDiff.comp (surfaceMode_smooth τ hφ hZ))]
  simp_rw [he]
  congr 1
  funext i x
  by_cases hw : A.planeWeight i x = 0
  · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul]
  · have hx : x ∈ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
      (A.supportedPlaneWeight i).tsupport_subset (subset_tsupport (A.planeWeight i) hw)
    have hd := A.vectorPlaneRead_mode_fderiv i τ hφ hZ hx
    congr 1
    ext k
    simp only [RealModes.realMetricTensor_apply,RealModes.realMetric,SmallModes.coordDeriv,hd]
theorem global_zeroPhase_quadrature (τ : ℝ) (φ : M → ℝ) (Z : M → Fin 4 → ℂ)
    (hφ : ContMDiff planeModel 𝓘(ℝ) ∞ φ)
    (hZ : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ Z) :
    (2 : ℝ) • A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
      RealModes.phaseZeroTensor τ (A.vectorPlaneRead i φ) (A.vectorPlaneRead i Z) x) =
      inducedTensor (spaceCoordinates.symm ∘ surfaceMode τ φ Z) +
      inducedTensor (spaceCoordinates.symm ∘ surfaceMode τ φ (fun p => Complex.I • Z p)) := by
  have hIc : ContDiff ℝ ∞ (fun z : Fin 4 → ℂ => Complex.I • z) :=
    (contDiff_const (c := Complex.I)).smul contDiff_id
  have hi : ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (fun p => Complex.I • Z p) :=
    hIc.contMDiff.comp hZ
  rw [A.global_mode_metric τ φ Z hφ hZ,A.global_mode_metric τ φ _ hφ hi,
    ← A.tensorPlaneRestore_add,← A.tensorPlaneRestore_smul]
  congr 1
  funext i x
  simp only [Pi.smul_apply,Pi.add_apply,A.vectorPlaneRead_const_smul]
  rw [smul_comm (2 : ℝ) ((A.planeWeight i x)^2),
    RealModes.phaseZeroTensor_quadrature
      ((A.vectorPlaneRead_smooth i hφ).differentiable (by simp) x)
      ((A.vectorPlaneRead_smooth i hZ).differentiable (by simp) x),smul_add]
theorem global_modes_metric {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ℝ)
    (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ j, ContMDiff planeModel 𝓘(ℝ) ∞ (φ j))
    (hZ : ∀ j, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z j)) :
    inducedTensor (spaceCoordinates.symm ∘ ∑ j, surfaceMode τ (φ j) (Z j)) =
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        RealModes.zeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
          (fun j => A.vectorPlaneRead i (Z j)) x) +
      A.tensorPlaneRestore (fun i x => (A.planeWeight i x)^2 •
        RealModes.nonzeroPhaseSum τ (fun j => A.vectorPlaneRead i (φ j))
          (fun j => A.vectorPlaneRead i (Z j)) x) := by
  classical
  let U : M → RealModes.RVec 4 := ∑ j, surfaceMode τ (φ j) (Z j)
  have hU : ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ U := by
    have hh := ContMDiff.sum (t := Finset.univ) (fun j _ => surfaceMode_smooth τ (hφ j) (hZ j))
    have heq : U = fun x => ∑ i, surfaceMode τ (φ i) (Z i) x := by
      funext x
      simp only [U, Finset.sum_apply]
    rw [heq]
    exact hh
  have he (i : A.centers) :
      spaceCoordinates ∘ A.vectorPlaneRead i (spaceCoordinates.symm ∘ U) = A.vectorPlaneRead i U := by
    have hr : A.vectorPlaneRead i (spaceCoordinates.symm ∘ U) =
        spaceCoordinates.symm ∘ A.vectorPlaneRead i U :=
      A.vectorPlaneRead_clm i spaceCoordinates.symm.toContinuousLinearMap U
    rw [hr]
    funext x
    exact spaceCoordinates.apply_symm_apply _
  rw [← A.metric_from_chart_reads (spaceCoordinates.symm.contDiff.contMDiff.comp hU)]
  simp_rw [he]
  rw [← A.tensorPlaneRestore_add]
  congr 1
  funext i x
  by_cases hw : A.planeWeight i x = 0
  · simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul,Pi.add_apply,zero_add]
  · have hx : x ∈ (JetPolynomial.Perturbation.modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
      (A.supportedPlaneWeight i).tsupport_subset (subset_tsupport (A.planeWeight i) hw)
    rw [A.vectorPlaneRead_modes_metric i τ φ Z hφ hZ hx,smul_add]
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
open JetPolynomial JetPolynomial.Perturbation
local instance realRestoredMetricFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance realRestoredMetricFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance realRestoredMetricDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance realRestoredMetricDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance realRestoredMetricSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance realRestoredMetricSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma real_restored_metric (i : A.centers) (f : SmallModes.Base → RealModes.RVec 4)
    (hf : ContDiff ℝ ∞ f)
    (hsp : tsupport f ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry)) =
      A.bundleRestore A.tensorTriv i (fun y =>
        fiberFromThree (RealModes.realMetricTensor f (planeCoordinateIsometry y))) := by
  have hrest := A.restored_metric_tensor i (spaceCoordinates.symm ∘ f)
    (spaceCoordinates.symm.contDiff.comp hf)
    ((tsupport_comp_subset (g := spaceCoordinates.symm) (map_zero _) f).trans hsp)
  have he : restore (i : M) (A.outer i) ((spaceCoordinates.symm ∘ f) ∘ planeCoordinateIsometry) =
      spaceCoordinates.symm ∘ restore (i : M) (A.outer i) (f ∘ planeCoordinateIsometry) := by
    funext p
    by_cases hp : p ∈ (chart (i : M)).source <;>
      simp [restore,hp,Function.comp_apply,map_smul]
  have hcoord : spaceCoordinates ∘ (spaceCoordinates.symm ∘ f) = f := by
    funext x
    exact spaceCoordinates.apply_symm_apply _
  rw [he,hcoord] at hrest
  exact hrest
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
local instance restoredMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance restoredMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance restoredMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance restoredMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance restoredMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance restoredMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
theorem restored_zeroPhase (i : A.centers) (τ : ℝ)
    (φ : SmallModes.Base → ℝ) (Z : SmallModes.Base → Fin 4 → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hZ : ContDiff ℝ ∞ Z)
    (hs : tsupport Z ⊆ (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    let Φ := restore (i : M) (A.outer i) (φ ∘ planeCoordinateIsometry)
    let W := restore (i : M) (A.outer i) (Z ∘ planeCoordinateIsometry)
    A.tensorPlaneRestore (fun j x => (A.planeWeight j x)^2 •
      RealModes.phaseZeroTensor τ (A.vectorPlaneRead j Φ) (A.vectorPlaneRead j W) x) =
    A.bundleRestore A.tensorTriv i (fun y =>
      fiberFromThree (RealModes.phaseZeroTensor τ φ Z (planeCoordinateIsometry y))) := by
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
  have hsdisp : tsupport (QuadraticMean.displacement τ φ Z) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    (surfaceMode_tsupport τ φ Z).trans hs
  have hsdispI : tsupport (QuadraticMean.displacement τ φ ZI) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base) :=
    (surfaceMode_tsupport τ φ ZI).trans hsI
  have he := A.global_zeroPhase_quadrature τ Φ W hΦ hW
  rw [hWI,← A.restore_displacement i τ φ Z hs,← A.restore_displacement i τ φ ZI hsI,
    A.real_restored_metric i _ hdisp hsdisp,A.real_restored_metric i _ hdispI hsdispI] at he
  have hc :
      (fun y => fiberFromThree (RealModes.realMetricTensor (QuadraticMean.displacement τ φ Z)
        (planeCoordinateIsometry y))) +
      (fun y => fiberFromThree (RealModes.realMetricTensor (QuadraticMean.displacement τ φ ZI)
        (planeCoordinateIsometry y))) =
      (2 : ℝ) • (fun y => fiberFromThree (RealModes.phaseZeroTensor τ φ Z (planeCoordinateIsometry y))) := by
    funext y
    change fiberFromThree _ + fiberFromThree _ = (2 : ℝ) • fiberFromThree _
    rw [← map_add,← RealModes.phaseZeroTensor_quadrature
      (hφ.differentiable (by simp) _) (hZ.differentiable (by simp) _) τ,map_smul]
  rw [← A.bundleRestore_add,hc,A.bundleRestore_smul] at he
  funext p
  ext v w
  have hv := congrArg (fun T => T p v w) he
  change (2 : ℝ) * _ = 2 * _ at hv
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hv
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial
local instance tensorRestoreFiniteFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance tensorRestoreFiniteFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance tensorRestoreFiniteDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance tensorRestoreFiniteDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance tensorRestoreFiniteSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance tensorRestoreFiniteSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
public def tensorPlaneRestoreLM : (A.centers → SmallModes.Base → PhaseMean.Tensor) →ₗ[ℝ]
    ((p : M) → CovariantTwoTensor p) where
  toFun := A.tensorPlaneRestore
  map_add' := A.tensorPlaneRestore_add
  map_smul' := A.tensorPlaneRestore_smul
omit [CompactSpace M] in
lemma tensorPlaneRestore_sum {ι : Type*} [Fintype ι]
    (f : ι → A.centers → SmallModes.Base → PhaseMean.Tensor) :
    A.tensorPlaneRestore (∑ j, f j) = ∑ j, A.tensorPlaneRestore (f j) :=
  map_sum A.tensorPlaneRestoreLM f Finset.univ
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
local instance globalFreeMeanFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance globalFreeMeanFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance globalFreeMeanDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance globalFreeMeanDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance globalFreeMeanSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance globalFreeMeanSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {n : A.centers → ℕ}
  {P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression}
  {τ : ℝ} {s : ℝ≥0} {r : A.centers → ℝ} {ρ R : ℝ}
  {reference : A.centers → SmallModes.Base → Tensor}
theorem atlas_global_zeroPhase
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
      RealModes.zeroPhaseSum τ
        (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
        (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x) =
      A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) := by
  classical
  let Z₀ := fun (a : A.centers × Fin 3) => RealModes.phaseZeroTensor τ
    (coordinatePhase ((d a.1).phase a.2))
    (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
  let T := fun (a : A.centers × Fin 3) (k : A.centers) (x : SmallModes.Base) =>
    (A.planeWeight k x)^2 • RealModes.phaseZeroTensor τ
      (A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
      (A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x
  have ht (a : A.centers × Fin 3) : A.tensorPlaneRestore (T a) =
      A.bundleRestore A.tensorTriv a.1 (fun y => fiberFromThree (Z₀ a (planeCoordinateIsometry y))) := by
    have hs := (coordinateAmplitude_support
      ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u))).trans (hK a.1 a.2)
    have hh := A.restored_zeroPhase a.1 τ (coordinatePhase ((d a.1).phase a.2))
      (coordinateAmplitude ((d a.1).data a.2 |>.freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)))
      (((d a.1).solver a.2).smoothPhase.comp planeCoordinateIsometry.symm.contDiff)
      ((((d a.1).data a.2).freeAmplitude hρ δ q (A.tensorPlaneRead a.1 u)).contDiff.comp
        planeCoordinateIsometry.symm.contDiff) hs
    simpa only [T,Z₀,freeGlobalPhase,freeGlobalAmplitude,coordinatePhase,coordinateAmplitude,
      Function.comp_def,LinearIsometryEquiv.symm_apply_apply] using hh
  have he : (fun k x => (A.planeWeight k x)^2 •
      RealModes.zeroPhaseSum τ
        (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
        (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x) =
      ∑ a : A.centers × Fin 3, T a := by
    funext k x
    simp only [T,RealModes.zeroPhaseSum,Finset.smul_sum,Finset.sum_apply]
  rw [he,A.tensorPlaneRestore_sum]
  simp_rw [ht]
  rw [Fintype.sum_prod_type]
  funext p
  simp only [tensorPlaneRestore,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ChartedMeanFamilyData.quadraticMean_unperturbed,RealModes.zeroPhaseSum,Z₀,
    bundleRestore,map_sum,Finset.smul_sum]
public def atlasGlobalNonzero
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x) :
    ∀ x : M, CovariantTwoTensor x := by
  classical
  exact A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
    RealModes.nonzeroPhaseSum τ
      (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalPhase d a.1 a.2))
      (fun a : A.centers × Fin 3 => A.vectorPlaneRead k (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) x)
theorem atlas_free_global_metric
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    inducedTensor (spaceCoordinates.symm ∘ A.atlasFreeOscillation d hρ δ q u) =
      A.tensorPlaneRestore (fun i => (d i).quadraticMean hρ δ q (A.tensorPlaneRead i u)) +
        A.atlasGlobalNonzero d hρ δ q u := by
  classical
  have hh := A.global_modes_metric τ
    (fun a : A.centers × Fin 3 => A.freeGlobalPhase d a.1 a.2)
    (fun a : A.centers × Fin 3 => A.freeGlobalAmplitude d hρ δ q u a.1 a.2)
    (fun a => A.freeGlobalPhase_smooth d a.1 a.2)
    (fun a => A.freeGlobalAmplitude_smooth d hρ δ q u a.1 a.2)
  have he : (∑ a : A.centers × Fin 3,
      surfaceMode τ (A.freeGlobalPhase d a.1 a.2) (A.freeGlobalAmplitude d hρ δ q u a.1 a.2)) =
      A.atlasFreeOscillation d hρ δ q u := by
    rw [Fintype.sum_prod_type]
    exact (A.atlas_free_global_modes d hρ δ q u hK).symm
  rw [he,A.atlas_global_zeroPhase d hρ δ q u hK] at hh
  exact hh
theorem atlas_quadratic_oscillation_eq_global
    (d : ∀ i, ChartedMeanFamilyData (P i) 0 τ s (r i) ρ R (reference i))
    (hρ : 0 < ρ) (δ : ℝ) (q : ℕ) (u : ∀ x : M, CovariantTwoTensor x)
    (hK : ∀ i j, (modeSupport ((d i).support j) : Set SmallModes.Base) ⊆
      (modeSupport (A.chartWeightCompact i) : Set SmallModes.Base)) :
    A.atlasFreeQuadraticOscillation d hρ δ q u = A.atlasGlobalNonzero d hρ δ q u := by
  exact add_left_cancel ((A.atlas_free_metric_split d hρ δ q u hK).symm.trans
    (A.atlas_free_global_metric d hρ δ q u hK))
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
local instance atlasQuadraticTargetsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasQuadraticTargetsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasQuadraticTargetsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasQuadraticTargetsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasQuadraticTargetsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasQuadraticTargetsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def globalQuadraticPhase (φ : ι → M → ℝ) (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    JetPolynomial.Base → ℝ :=
  RealModes.quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l ∘ planeCoordinateIsometry
omit [Fintype ι] [DecidableEq ι] in
lemma globalQuadraticPhase_smooth (φ : ι → M → ℝ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    ContDiff ℝ ∞ (A.globalQuadraticPhase φ k l) :=
  (RealModes.quadraticPhase_smooth (fun a => A.vectorPlaneRead_smooth k (hφ a)) l).comp
    planeCoordinateIsometry.contDiff
public def globalQuadraticTarget (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    SupportedField (F := ComplexTensor) (modeSupport (A.chartWeightCompact k)) where
  toFun := fun x => (A.planeWeight k x)^2 • RealModes.quadraticAmplitude τ
    (fun a => A.vectorPlaneRead k (φ a)) (fun a => A.vectorPlaneRead k (Z a)) l x
  contDiff' := ((A.planeWeight_smooth k).pow 2).smul
    (RealModes.quadraticAmplitude_smooth (fun a => A.vectorPlaneRead_smooth k (hφ a))
      (fun a => A.vectorPlaneRead_smooth k (hZ a)) τ l)
  zero_on_compl' := by
    intro x hx
    have hw := (A.supportedPlaneWeight k).zero_on_compl hx
    change A.planeWeight k x = 0 at hw
    simp only [hw,zero_pow (by decide : 2 ≠ 0),zero_smul,Pi.zero_apply]
theorem globalQuadraticTarget_expansion (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a)) :
    A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 • RealModes.nonzeroPhaseSum τ
      (fun a => A.vectorPlaneRead k (φ a)) (fun a => A.vectorPlaneRead k (Z a)) x) =
    A.tensorPlaneRestore (fun k x => ∑ l : RealModes.QuadraticLabel ι,
      QuadraticMean.displacement τ (coordinatePhase (A.globalQuadraticPhase φ k l))
        (A.globalQuadraticTarget τ φ Z hφ hZ k l) x) := by
  congr 1
  funext k x
  rw [RealModes.nonzeroPhaseSum_eq_quadraticFamily]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (A.planeWeight k x)^2 • QuadraticMean.realMode
    (RealModes.quadraticPhase (fun a => A.vectorPlaneRead k (φ a)) l x / τ)
    (RealModes.quadraticAmplitude τ (fun a => A.vectorPlaneRead k (φ a))
      (fun a => A.vectorPlaneRead k (Z a)) l x) = _
  simp only [QuadraticMean.displacement,coordinatePhase,globalQuadraticPhase,
    Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,globalQuadraticTarget]
  exact (realMode_smul _ _ _).symm
theorem global_quadratic_cancellation
    {n : A.centers → ℕ}
    (P : (i : A.centers) → Fin 3 → Fin (n i) → JetPolynomial.Expression) :
    ∃ Dv Dt : ℕ → ℝ, (∀ m, 0 ≤ Dv m) ∧ (∀ m, 0 ≤ Dt m) ∧
      ∀ (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
        (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
        (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
        (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
        {τ : ℝ} {s : ℝ≥0}
        (c : ∀ k l, PolynomialSolveData (P k) 0 (A.jetChartMap k F)
          (A.jetChartMap_smooth k hF) (A.globalQuadraticPhase φ k l)
          (A.chartWeightCompact k) τ s),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → ∀ q : ℕ,
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m
          (Dv m * ∑ k : A.centers, ∑ l, (c k l).size (A.globalQuadraticTarget τ φ Z hφ hZ k l) q m) W) ∧
        (∀ m, A.TensorWeightedBound τ m
          (Dt m * ∑ k : A.centers, ∑ l, (c k l).residual (A.globalQuadraticTarget τ φ Z hφ hZ k l) q m)
          (linearMetricTensor F (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
              RealModes.nonzeroPhaseSum τ (fun a => A.vectorPlaneRead k (φ a))
                (fun a => A.vectorPlaneRead k (Z a)) x))) := by
  classical
  obtain ⟨Dv,Dt,hDv,hDt,h⟩ := A.atlas_finite_cancellation
    (ι := fun _ => RealModes.QuadraticLabel ι) P
  refine ⟨Dv,Dt,hDv,hDt,?_⟩
  intro F hF φ Z hφ hZ τ s c hτ hs hτs hs1 q
  obtain ⟨W,hW,hsize,hres⟩ := h F hF (A.globalQuadraticPhase φ)
    (fun k _ => A.chartWeightCompact k) c hτ hs hτs hs1 (fun _ _ => Subset.rfl)
    (A.globalQuadraticTarget τ φ Z hφ hZ) q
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
open scoped ContDiff
namespace ClosedSurfaceR4.RealModes
open SmallModes WeightedEstimates
theorem scaled_quadraticAmplitude_bound {n : ℕ} {ι : Type*} {U : Set Base}
    (hU : IsOpen U) {φ : ι → Base → ℝ} {Z : ι → Field n}
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) U) (hZ : ∀ i, ContDiffOn ℝ ∞ (Z i) U)
    {s τ δ A P : ℝ} (hτ : 0 < τ) (hs : 0 < s) (hτs : τ ≤ s)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hP : 0 ≤ P) (m : ℕ)
    (hb : ∀ i, WeightedBound U s (m + 1) (A * (δ * τ)) (Z i))
    (hp : ∀ i v, ‖v‖ ≤ 1 → WeightedBound U s m P (coordDeriv v (φ i)))
    (l : QuadraticLabel ι) :
    WeightedBound U s m (δ ^ 2 * ((n : ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2))
      (quadraticAmplitude τ φ Z l) := by
  have hh (i j : ι) := weighted_phaseCrossTensor hU hτ hs hτs
    (show 0 ≤ A * (δ * τ) by positivity) (show 0 ≤ A * (δ * τ) by positivity) hP
    (hφ i) (hφ j) (hZ i) (hZ j) (hb i) (hb j) (hp i) (hp j)
  have he : (n : ℝ) * (2 ^ m * ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ) *
      ((1 + 2 ^ m * P) * (A * (δ * τ)) / τ)) =
      δ ^ 2 * ((n : ℝ) * 2 ^ m * ((1 + 2 ^ m * P) * A) ^ 2) := by
    field_simp [hτ.ne']
  rcases l with i | ⟨i,j,b⟩
  · change WeightedBound U s m _ (phasePlusTensor τ (φ i) (φ i) (Z i) (Z i))
    simpa only [he] using (hh i i).1
  · cases b
    · simpa only [quadraticAmplitude, Bool.false_eq_true, ↓reduceIte, he] using (hh i j).1
    · simpa only [quadraticAmplitude, ↓reduceIte, he] using (hh i j).2
end ClosedSurfaceR4.RealModes
end
end

section
noncomputable section
open Set
open scoped ContDiff NNReal
namespace ClosedSurfaceR4.JetPolynomial
open WeightedEstimates
lemma cutoff_square_complex_bound {K : TopologicalSpace.Compacts SmallModes.Base}
    (χ : SupportedField (F := ℝ) K) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m D (fun x => ((χ x * χ x : ℝ) : ℂ)) := by
  let C := supportedWeightedSeminorm K 1 m χ
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨2^m*C*C,by positivity,?_⟩
  intro s hs hs1
  have hb : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m C χ :=
    (weightedBound_of_supportedSeminorm 1 m χ).shrink_scale hs.le hs1
  have hχc : ContDiffOn ℝ ∞ (fun x => (χ x : ℂ)) univ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn χ.contDiff.contDiffOn
  have hbc := QuadraticMean.weighted_real_complex isOpen_univ.uniqueDiffOn hs.le hC χ.contDiff.contDiffOn hb
  have hm : ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (2^m*C*C) (fun x => (χ x : ℂ)*(χ x : ℂ)) :=
    WeightedBound.mul isOpen_univ.uniqueDiffOn hs.le hC hC hχc hχc hbc hbc
  simpa only [Complex.ofReal_mul] using hm
theorem cutoff_quadratic_bound {ι : Type*} {K : TopologicalSpace.Compacts SmallModes.Base}
    (χ : SupportedField (F := ℝ) K) (m : ℕ) (A P : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ s δ : ℝ)
      (φ : ι → SmallModes.Base → ℝ) (Z : ι → SmallModes.Field 4),
      (∀ a, ContDiff ℝ ∞ (φ a)) → (∀ a, ContDiff ℝ ∞ (Z a)) →
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ δ → 0 ≤ A → 0 ≤ P →
      (∀ a, ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s (m+1) (A*(δ*τ)) (Z a)) →
      (∀ a v, ‖v‖ ≤ 1 → ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m P (SmallModes.coordDeriv v (φ a))) →
      ∀ l : RealModes.QuadraticLabel ι,
      ClosedSurfaceR4.WeightedEstimates.WeightedBound univ s m (B*δ^2)
        (fun x => (χ x)^2 • RealModes.quadraticAmplitude τ φ Z l x) := by
  obtain ⟨D,hD,hd⟩ := cutoff_square_complex_bound χ m
  let C := 4 * 2^m * ((1+2^m*P)*A)^2
  refine ⟨2^m*D*C,by dsimp [C]; positivity,?_⟩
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
  ring
end ClosedSurfaceR4.JetPolynomial
end
end

section
noncomputable section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators NNReal
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation PhaseMean
local instance atlasQuadraticBoundsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance atlasQuadraticBoundsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance atlasQuadraticBoundsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance atlasQuadraticBoundsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance atlasQuadraticBoundsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance atlasQuadraticBoundsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem globalQuadraticTarget_bound (k : A.centers) (m : ℕ) (A₀ P₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ s δ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
      (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
      (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a)),
      0 < τ → 0 < s → τ ≤ s → s ≤ 1 → 0 ≤ δ → 0 ≤ A₀ → 0 ≤ P₀ →
      (∀ a, WeightedEstimates.WeightedBound univ s (m+1) (A₀*(δ*τ)) (A.vectorPlaneRead k (Z a))) →
      (∀ a v, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m P₀
        (SmallModes.coordDeriv v (A.vectorPlaneRead k (φ a)))) →
      ∀ l : RealModes.QuadraticLabel ι, WeightedEstimates.WeightedBound univ s m (B*δ^2)
        (A.globalQuadraticTarget τ φ Z hφ hZ k l) := by
  obtain ⟨B,hB,hb⟩ := cutoff_quadratic_bound (ι := ι) (A.supportedPlaneWeight k) m A₀ P₀
  refine ⟨B,hB,?_⟩
  intro τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hz hp l
  exact hb τ s δ (fun a => A.vectorPlaneRead k (φ a)) (fun a => A.vectorPlaneRead k (Z a))
    (fun a => A.vectorPlaneRead_smooth k (hφ a)) (fun a => A.vectorPlaneRead_smooth k (hZ a))
    hτ hs hτs hs1 hδ hA hP hz hp l
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end

section
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace ClosedSurfaceR4.FiniteOrderSmoothing
open JetPolynomial JetPolynomial.Perturbation
lemma tsupport_comp_preimage {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero V]
    (f : X → V) (g : Y → X) (hg : Continuous g) : tsupport (f ∘ g) ⊆ g ⁻¹' tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport f).preimage hg)
  intro y hy
  exact subset_tsupport f hy
variable {M V : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
lemma vectorPlaneRead_support_on_weight (k : A.centers) (F : M → V)
    {x : SmallModes.Base} (hx : x ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base))
    (hF : x ∈ tsupport (A.vectorPlaneRead k F)) :
    (chart (k : M)).symm (planeCoordinateIsometry.symm x) ∈ tsupport F := by
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hx
  have hr := tsupport_comp_preimage (A.vectorChartRead k F) planeCoordinateIsometry.symm
    planeCoordinateIsometry.symm.continuous hF
  change planeCoordinateIsometry.symm (planeCoordinateIsometry (chart (k : M) p)) ∈
    tsupport (localize (k : M) (A.outer k) F) at hr
  rw [LinearIsometryEquiv.symm_apply_apply] at hr
  obtain ⟨q,⟨hq,hqF⟩,he⟩ := localize_tsupport_inter (k : M) (A.outer_support k) F hr
  have hqp : q = p := (chart (k : M)).injOn (A.outer_support k hq) (A.weight_support k hp) he
  subst q
  simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k : M)).left_inv (A.weight_support k hp)]
    using hqF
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
local instance overlapTargetsFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance overlapTargetsFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance overlapTargetsDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance overlapTargetsDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance overlapTargetsSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance overlapTargetsSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
public def globalQuadraticSupport {ι : Type*} (S : ι → Set M) : RealModes.QuadraticLabel ι → Set M
  | .inl a => S a
  | .inr ⟨a,b,_⟩ => S a ∩ S b
omit [ChartedSpace Plane M] [IsManifold planeModel ∞ M] [CompactSpace M] in
lemma globalQuadraticSupport_closed {ι : Type*} (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) :
    ∀ l : RealModes.QuadraticLabel ι, IsClosed (globalQuadraticSupport S l) := by
  intro l
  rcases l with a | ⟨a,b,c⟩
  · exact hS a
  · exact (hS a).inter (hS b)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public def quadraticOverlapCompact (S : ι → Set M) (hS : ∀ a, IsClosed (S a))
    (k : A.centers) (l : RealModes.QuadraticLabel ι) : TopologicalSpace.Compacts JetPolynomial.Base :=
  ⟨(chart (k : M)) '' (tsupport (A.weight k) ∩ globalQuadraticSupport S l),
    ((isClosed_tsupport _).inter (globalQuadraticSupport_closed S hS l)).isCompact.image_of_continuousOn
      ((chart (k : M)).continuousOn.mono (fun _ h => A.weight_support k h.1))⟩
omit [Fintype ι] [DecidableEq ι] in
lemma quadraticOverlapCompact_subset (S : ι → Set M) (hS : ∀ a, IsClosed (S a))
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    (A.quadraticOverlapCompact S hS k l : Set JetPolynomial.Base) ⊆ A.chartWeightCompact k := by
  rintro x ⟨p,hp,rfl⟩
  exact ⟨p,hp.1,rfl⟩
omit [Fintype ι] [DecidableEq ι] in
lemma globalQuadraticTarget_overlap (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
    (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    tsupport (A.globalQuadraticTarget τ φ Z hφ hZ k l) ⊆
      (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) := by
  intro x hx
  let Q := RealModes.quadraticAmplitude τ (fun a => A.vectorPlaneRead k (φ a))
    (fun a => A.vectorPlaneRead k (Z a)) l
  have hw : x ∈ tsupport (fun y => (A.planeWeight k y)^2) :=
    tsupport_smul_subset_left (fun y => (A.planeWeight k y)^2) Q hx
  have hw' : x ∈ tsupport (A.planeWeight k) := by
    have hs : tsupport (fun y => (A.planeWeight k y)^2) ⊆ tsupport (A.planeWeight k) := by
      simpa only [pow_two] using (tsupport_mul_subset_left (f := A.planeWeight k) (g := A.planeWeight k))
    exact hs hw
  have hkx : x ∈ (modeSupport (A.chartWeightCompact k) : Set SmallModes.Base) :=
    (A.supportedPlaneWeight k).tsupport_subset hw'
  have hq : x ∈ tsupport Q := tsupport_smul_subset_right (fun y => (A.planeWeight k y)^2) Q hx
  have hqq := RealModes.quadraticAmplitude_tsupport τ (fun a => A.vectorPlaneRead k (φ a))
    (fun a => A.vectorPlaneRead k (Z a)) (fun _ => Subset.rfl) l hq
  have hpx : (chart (k : M)).symm (planeCoordinateIsometry.symm x) ∈ globalQuadraticSupport S l := by
    rcases l with a | ⟨a,b,c⟩
    · exact hSZ a (A.vectorPlaneRead_support_on_weight k (Z a) hkx hqq)
    · exact ⟨hSZ a (A.vectorPlaneRead_support_on_weight k (Z a) hkx hqq.1),
        hSZ b (A.vectorPlaneRead_support_on_weight k (Z b) hkx hqq.2)⟩
  obtain ⟨y,⟨p,hp,rfl⟩,rfl⟩ := hkx
  have hpS : p ∈ globalQuadraticSupport S l := by
    simpa only [LinearIsometryEquiv.symm_apply_apply,(chart (k : M)).left_inv (A.weight_support k hp)] using hpx
  exact ⟨chart (k : M) p,⟨p,⟨hp,hpS⟩,rfl⟩,rfl⟩
public def globalQuadraticTargetRestricted (τ : ℝ) (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
    (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
    (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
    (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a)
    (k : A.centers) (l : RealModes.QuadraticLabel ι) :
    SupportedField (F := ComplexTensor) (modeSupport (A.quadraticOverlapCompact S hS k l)) :=
  ContDiffMapSupportedIn.of_support_subset (A.globalQuadraticTarget τ φ Z hφ hZ k l).contDiff
    (subset_closure.trans (A.globalQuadraticTarget_overlap τ φ Z hφ hZ S hS hSZ k l))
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
local instance solverInputFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance solverInputFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance solverInputDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance solverInputDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance solverInputSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance solverInputSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) {ι : Type*}
theorem global_quadratic_solver_input_bound (k : A.centers) (m : ℕ) (A₀ P₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (τ δ : ℝ) (s : ℝ≥0)
      (φ : ι → M → ℝ) (Z : ι → M → Fin 4 → ℂ)
      (hφ : ∀ a, ContMDiff planeModel 𝓘(ℝ) ∞ (φ a))
      (hZ : ∀ a, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z a))
      (S : ι → Set M) (hS : ∀ a, IsClosed (S a)) (hSZ : ∀ a, tsupport (Z a) ⊆ S a),
      0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ δ → 0 ≤ A₀ → 0 ≤ P₀ →
      (∀ a, WeightedEstimates.WeightedBound univ s (m+1) (A₀*(δ*τ)) (A.vectorPlaneRead k (Z a))) →
      (∀ a v, ‖v‖ ≤ 1 → WeightedEstimates.WeightedBound univ s m P₀
        (SmallModes.coordDeriv v (A.vectorPlaneRead k (φ a)))) →
      ∀ (l : RealModes.QuadraticLabel ι) {n : ℕ} {P : Fin 3 → Fin n → JetPolynomial.Expression}
        {G : JetPolynomial.Base → JetPolynomial.Space} {hG : ContDiff ℝ ∞ G}
        (c : PolynomialSolveData P 0 G hG (A.globalQuadraticPhase φ k l)
          (A.quadraticOverlapCompact S hS k l) τ s)
        (I : ℕ → ℝ), (∀ j, 1 ≤ I j) →
      (∀ a j, 1 ≤ j → j ≤ a → ∀ x ∈ c.e.target,
        ‖iteratedFDerivWithin ℝ j c.e.symm c.e.target x‖ ≤ I a) →
      c.norm (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) m ≤
        δ^2 * (tensorChartBudget m (I m) (I (m+1)) * B) := by
  obtain ⟨B,hB,hb⟩ := A.globalQuadraticTarget_bound (ι := ι) k m A₀ P₀
  refine ⟨B,hB,?_⟩
  intro τ δ s φ Z hφ hZ S hS hSZ hτ hs hτs hs1 hδ hA hP hz hp l n P G hG c I hI hi
  have ht : WeightedEstimates.WeightedBound univ s m (B*δ^2)
      (A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ k l) :=
    hb τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ hA hP hz hp l
  have hh := c.norm_le_of_weightedBound hs hs1 I hI hi m
    (mul_nonneg hB (sq_nonneg δ)) _ ht
  calc
    _ ≤ tensorChartBudget m (I m) (I (m+1)) * (B*δ^2) := hh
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
open JetPolynomial JetPolynomial.Perturbation PhaseMean WeightedEstimates
local instance inputQuadFiberNormed : NormedAddCommGroup TensorFiber := inferInstance
local instance inputQuadFiberSpace : NormedSpace ℝ TensorFiber := inferInstance
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold planeModel ∞ M] [CompactSpace M]
local instance inputQuadDualAdd : ∀ p : M, ContinuousAdd (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousAdd (Plane →L[ℝ] ℝ))
local instance inputQuadDualSmul : ∀ p : M, ContinuousSMul ℝ (TangentSpace planeModel p →L[ℝ] ℝ) :=
  fun _ => inferInstanceAs (ContinuousSMul ℝ (Plane →L[ℝ] ℝ))
local instance inputQuadSectionNormed (p : M) : NormedAddCommGroup (CovariantTwoTensor p) :=
  inferInstanceAs (NormedAddCommGroup TensorFiber)
local instance inputQuadSectionSpace (p : M) : NormedSpace ℝ (CovariantTwoTensor p) :=
  inferInstanceAs (NormedSpace ℝ TensorFiber)
namespace SmoothingAtlas
variable (A : SmoothingAtlas M) {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem input_global_quadratic_cancellation_all_profiles
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : ι → M → ℝ) (hφ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (φ i))
    (S : ι → Set M) (hS : ∀ i, IsClosed (S i))
    (hImm : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) x))
    : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (P a : ℕ → ℝ),
      (∀ m, 0 ≤ P m) → (∀ m, 0 ≤ a m) → ∀ q : ℕ,
    ∃ Cv Ct : ℕ → ℝ, (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ δ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ δ →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (Z : ι → M → Fin 4 → ℂ) (_hZ : ∀ i, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z i)),
        (∀ i, tsupport (Z i) ⊆ S i) →
        (∀ k i m, WeightedEstimates.WeightedBound univ s (m+1) (a m*(δ*τ)) (A.vectorPlaneRead k (Z i))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2*(τ/s)^(q+1)*Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
              RealModes.nonzeroPhaseSum τ (fun i => A.vectorPlaneRead k (φ i))
                (fun i => A.vectorPlaneRead k (Z i)) x))) := by
  classical
  choose R hR hr using fun m => A.phase_read_gradient_bound φ hφ m
  obtain ⟨ρ,hρ,hall⟩ := A.atlas_input_phase_cancellation_all_profiles F hF
    (A.globalQuadraticPhase φ) (A.globalQuadraticPhase_smooth φ hφ)
    (A.quadraticOverlapCompact S hS)
    (fun k l => Set.image_mono (A.quadraticOverlapCompact_subset S hS k l))
    hImm hgood
  refine ⟨ρ,hρ,?_⟩
  intro P a hP ha q
  choose T hT ht using fun k m => A.globalQuadraticTarget_bound (ι := ι) k m (a m) (R m)
  obtain ⟨C,D,hC,hD,hcancel⟩ := hall P hP q
  let N := PolynomialSolveData.inputOrder (P := emptyMetricPolynomial) q
  let Cv := fun m => ∑ k : A.centers, ∑ l, C k l m*T k (N m)
  let Ct := fun m => ∑ k : A.centers, ∑ l, D k l m*T k (N m)
  have hCv (m) : 0 ≤ Cv m := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hC k l m) (hT k (N m))
  have hCt (m) : 0 ≤ Ct m := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hD k l m) (hT k (N m))
  refine ⟨Cv,Ct,hCv,hCt,?_⟩
  intro G hG B hB hBρ hb τ δ s hτ hs hτs hs1 hδ hp Z hZ hSZ hz
  let target := A.globalQuadraticTargetRestricted τ φ Z hφ hZ S hS hSZ
  have htarget (k l m) : supportedWeightedSeminorm
      (modeSupport (A.quadraticOverlapCompact S hS k l)) s m (target k l) ≤ T k m*δ^2 := by
    apply supportedSeminorm_le_of_weightedBound hs (mul_nonneg (hT k m) (sq_nonneg δ))
    exact ht k m τ s δ φ Z hφ hZ hτ hs hτs hs1 hδ (ha m) (hR m)
      (fun i => hz k i m) (fun i v hv => hr m k i s hs.le hs1 v hv) l
  obtain ⟨W,hW,hsize,hres⟩ := hcancel G hG B hB hBρ hb τ s hτ hs hτs hs1 hp target
  have hsum (E : (k : A.centers) → RealModes.QuadraticLabel ι → ℝ)
      (hE : ∀ k l, 0 ≤ E k l) (m : ℕ) :
      (∑ k : A.centers, ∑ l, E k l*supportedWeightedSeminorm
        (modeSupport (A.quadraticOverlapCompact S hS k l)) s m (target k l)) ≤
      δ^2*∑ k : A.centers, ∑ l, E k l*T k m := by
    calc
      _ ≤ ∑ k : A.centers, ∑ l, E k l*(T k m*δ^2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
          mul_le_mul_of_nonneg_left (htarget k l m) (hE k l)
      _ = _ := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  refine ⟨W,hW,?_,?_⟩
  · intro m k
    exact (hsize m k).mono_const (hsum (fun k l => C k l m) (fun k l => hC k l m) (N m))
  · intro m k
    have hh := (hres m k).mono_const
      (mul_le_mul_of_nonneg_left (hsum (fun k l => D k l m) (fun k l => hD k l m) (N m))
        (pow_nonneg (div_nonneg hτ.le hs.le) _))
    have he : (τ/s)^(q+1)*(δ^2*Ct m) = δ^2*(τ/s)^(q+1)*Ct m := by ring
    rw [he] at hh
    rw [A.globalQuadraticTarget_expansion τ φ Z hφ hZ]
    exact hh
theorem input_global_quadratic_cancellation
    (F : M → Space) (hF : ContMDiff planeModel spaceModel ∞ F)
    (φ : ι → M → ℝ) (hφ : ∀ i, ContMDiff planeModel 𝓘(ℝ) ∞ (φ i))
    (S : ι → Set M) (hS : ∀ i, IsClosed (S i))
    (hImm : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      Function.Injective (fderiv ℝ (spaceCoordinates ∘ A.vectorPlaneRead k F) x))
    (hgood : ∀ k l x, x ∈ (modeSupport (A.quadraticOverlapCompact S hS k l) : Set SmallModes.Base) →
      PhaseGeometry.Good (RealModes.realSecondTensor (spaceCoordinates ∘ A.vectorPlaneRead k F) x)
        (phaseDerivative (coordinatePhase (A.globalQuadraticPhase φ k l)) x))
    (P a : ℕ → ℝ) (hP : ∀ m, 0 ≤ P m) (ha : ∀ m, 0 ≤ a m) (q : ℕ) :
    ∃ (ρ : ℝ) (Cv Ct : ℕ → ℝ), 0 < ρ ∧ (∀ m, 0 ≤ Cv m) ∧ (∀ m, 0 ≤ Ct m) ∧
      ∀ (G : M → Space), ContMDiff planeModel spaceModel ∞ G → ∀ B : ℝ,
        0 ≤ B → B < ρ → A.WeightedBound 1 2 B (G-F) →
      ∀ (τ δ : ℝ) (s : ℝ≥0), 0 < τ → 0 < (s : ℝ) → τ ≤ s → s ≤ 1 → 0 ≤ δ →
        (∀ m, A.ShiftedBound 2 m s (P m) G) →
      ∀ (Z : ι → M → Fin 4 → ℂ) (_hZ : ∀ i, ContMDiff planeModel 𝓘(ℝ,Fin 4 → ℂ) ∞ (Z i)),
        (∀ i, tsupport (Z i) ⊆ S i) →
        (∀ k i m, WeightedEstimates.WeightedBound univ s (m+1) (a m*(δ*τ)) (A.vectorPlaneRead k (Z i))) →
      ∃ W : M → RealModes.RVec 4, ContMDiff planeModel 𝓘(ℝ,RealModes.RVec 4) ∞ W ∧
        (∀ m, A.WeightedBound τ m (δ^2*Cv m) W) ∧
        (∀ m, A.TensorWeightedBound τ m (δ^2*(τ/s)^(q+1)*Ct m)
          (linearMetricTensor G (spaceCoordinates.symm ∘ W) +
            A.tensorPlaneRestore (fun k x => (A.planeWeight k x)^2 •
              RealModes.nonzeroPhaseSum τ (fun i => A.vectorPlaneRead k (φ i))
                (fun i => A.vectorPlaneRead k (Z i)) x))) := by
  obtain ⟨ρ,hρ,hall⟩ := A.input_global_quadratic_cancellation_all_profiles F hF φ hφ S hS hImm hgood
  obtain ⟨Cv,Ct,hCv,hCt,hcancel⟩ := hall P a hP ha q
  exact ⟨ρ,Cv,Ct,hρ,hCv,hCt,hcancel⟩
end SmoothingAtlas
end ClosedSurfaceR4.FiniteOrderSmoothing
end
end
end OAI

namespace OAI.SM
open scoped Classical ContDiff Topology
open Bundle Manifold
public def m5 : Prop := ∀ {n : ℕ} {P : Fin 3 → Fin n → OAI.ClosedSurfaceR4.JetPolynomial.Expression} {ε τ : ℝ} {G : OAI.ClosedSurfaceR4.JetPolynomial.Base → OAI.ClosedSurfaceR4.JetPolynomial.Space} {hG : ContDiff ℝ ∞ G} {φ : OAI.ClosedSurfaceR4.JetPolynomial.Base → ℝ} {K : TopologicalSpace.Compacts OAI.ClosedSurfaceR4.JetPolynomial.Base} {s : NNReal} (c : OAI.ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData P ε G hG φ K τ s) {C D J : ℕ → ℝ}, c.C = C → c.D = D → c.J = J → ∀ (q m : ℕ), c.residualFactor q m = OAI.ClosedSurfaceR4.JetPolynomial.Perturbation.PolynomialSolveData.residualProfile P C D J q m
end OAI.SM

section
open Bundle Manifold
open scoped ContDiff
namespace OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1
def H1 : Prop := OAI.SM.m5
def H2 : Prop := OAI.SM.m1 → OAI.SM.m2 → OAI.SM.m3 → OAI.SM.m4 → OAI.SM.m5 → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace OMA.S_mo_78026.Plane M] [IsManifold OMA.S_mo_78026.I₂ ∞ M] [CompactSpace M] (g : Bundle.ContMDiffRiemannianMetric OMA.S_mo_78026.I₂ ∞ OMA.S_mo_78026.Plane (fun p : M ↦ TangentSpace OMA.S_mo_78026.I₂ p)), ∃ F : M → OMA.S_mo_78026.Space, ContMDiff OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ ∞ F ∧ (∀ p, Function.Injective (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p)) ∧ ∀ p (v w : TangentSpace OMA.S_mo_78026.I₂ p), @inner ℝ OMA.S_mo_78026.Space _ (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p v) (mfderiv OMA.S_mo_78026.I₂ OMA.S_mo_78026.I₄ F p w) = g.inner p v w
theorem main : H1 → H2 → OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun hk h a0 a1 a2 a3 => h a0 a1 a2 a3 hk
end OMA.R_mo_78026_R1_H2_R1_H2_R1_H2_R1_H2_R1
end
