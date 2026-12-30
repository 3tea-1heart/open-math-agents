import OMAReductions.R_mo_320319_R1_H2_R1_H1_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_320319_R1_H2_R1_H1

open Manifold WithLp
open scoped Manifold ContDiff

private abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev I := (𝓡∂ 4)
private abbrev M4 := EuclideanHalfSpace 4
private noncomputable abbrev l0 : R 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0

private theorem halfRange : Set.range I = {y : R 4 | 0 ≤ l0 y} :=
  range_modelWithCornersEuclideanHalfSpace 4

private theorem l0_const : l0 (toLp 2 (fun _ : Fin 4 => (1 : ℝ))) = 1 := rfl

end OMA.P_mo_320319_R1_H2_R1_H1

namespace OMA.P_mo_320319_R1_H2_R1_H1

open Set Filter Function Topology Manifold WithLp
open scoped Manifold ContDiff Topology NNReal

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace M4 X] [IsManifold I ∞ X]

private theorem boundary_coord {x y : X} (hy : y ∈ (chartAt M4 x).source) :
    I.IsBoundaryPoint y ↔ l0 (extChartAt I x y) = 0 := by
  rw [I.isBoundaryPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp) (chart_mem_atlas M4 x) hy]
  change extChartAt I x y ∈ frontier (extChartAt I x).target ↔ _
  have hq : (extChartAt I x).target =ᶠ[𝓝 (extChartAt I x y)] range I :=
    (chartAt M4 x).extend_target_eventuallyEq (I := I) hy
  have ht : extChartAt I x y ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source (by rwa [extChartAt_source])
  have hr : extChartAt I x y ∈ range I := extChartAt_target_subset_range x ht
  rw [mem_frontier_iff_notMem_interior ht, hq.mem_interior_iff,
    ← mem_frontier_iff_notMem_interior hr, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

private theorem nonzero_derivative_of_lower_bound {ρ : X → ℝ} {q x : X}
    (hq : x ∈ (chartAt M4 q).source)
    (hx : I.IsBoundaryPoint x) (hρx : ρ x = 0)
    (hρ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ y in 𝓝 x, c * l0 (extChartAt I q y) ≤ ρ y) :
    mfderiv I 𝓘(ℝ, ℝ) ρ x ≠ 0 := by
  intro hzero
  let a := extChartAt I q
  let ξ := a x
  let v : R 4 := toLp 2 (fun _ : Fin 4 => (1 : ℝ))
  let line : ℝ → R 4 := fun t => ξ + t • v
  have hξ : l0 ξ = 0 := (boundary_coord hq).mp hx
  have hxa : x ∈ a.source := by rwa [extChartAt_source]
  have hξa : ξ ∈ a.target := a.map_source hxa
  have hax : a.symm ξ = x := a.left_inv hxa
  have hline (t : ℝ) : l0 (line t) = t := by
    simp only [line, map_add, map_smul, hξ, show l0 v = 1 from l0_const, smul_eq_mul, mul_one, zero_add]
  have hline0 : line 0 = ξ := by simp [line]
  have hl : HasDerivAt line v 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hm : MapsTo line (Ici 0) (range I) := by
    intro t ht
    rwa [halfRange, mem_setOf_eq, hline]
  have hD : HasFDerivWithinAt (ρ ∘ a.symm) (0 : R 4 →L[ℝ] ℝ) (range I) ξ := by
    have hρ' : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ (a.symm ξ) := by
      rw [hax]
      exact hρ.mdifferentiableAt (by simp)
    have hh := mdifferentiableWithinAt_extChartAt_symm (I := I) hξa
    have hcomp := mfderiv_comp_mfderivWithin ξ hρ' hh
      (I.uniqueDiffOn _ (extChartAt_target_subset_range q hξa)).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin, hax, hzero] at hcomp
    have hd := ((hρ'.comp_mdifferentiableWithinAt ξ hh).differentiableWithinAt).hasFDerivWithinAt
    have hD0 : fderivWithin ℝ (ρ ∘ a.symm) (range I) ξ = 0 := hcomp.trans (by ext; rfl)
    rwa [hD0] at hd
  have hd : HasDerivWithinAt ((ρ ∘ a.symm) ∘ line) 0 (Ici 0) 0 := by
    rw [← hline0] at hD
    simpa using hD.comp_hasDerivWithinAt 0 hl.hasDerivWithinAt hm
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope ((ρ ∘ a.symm) ∘ line) 0 t < c / 2 :=
    hd.Ioi_of_Ici.limsup_slope_le' (by simp) (by linarith)
  have hcon : ContinuousAt (a.symm ∘ line) 0 := by
    apply ContinuousAt.comp _ hl.continuousAt
    rw [hline0]
    exact continuousAt_extChartAt_symm'' hξa
  have he : Tendsto (a.symm ∘ line) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have ht : Tendsto (a.symm ∘ line) (𝓝[>] (0 : ℝ)) (𝓝 (a.symm (line 0))) :=
      hcon.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hline0, hax] at ht
  have hself : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have htarg : ∀ᶠ t in 𝓝[>] (0 : ℝ), line t ∈ a.target := by
    have ht : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝[range I] ξ) := by
      change Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 ξ ⊓ 𝓟 (range I))
      rw [tendsto_inf]
      refine ⟨?_, tendsto_principal.mpr ?_⟩
      · have h' : Tendsto line (𝓝[>] (0 : ℝ)) (𝓝 (line 0)) :=
          hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [hline0] at h'
      · exact hself.mono
          (fun t ht => hm (mem_Ici.mpr ht.le))
    exact ht.eventually (extChartAt_target_mem_nhdsWithin_of_mem hξa)
  have hbad : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hu, he.eventually hbound, htarg, hself] with t ha hb ht ht0
    have ht' : 0 < t := ht0
    change c * l0 (a (a.symm (line t))) ≤ ρ (a.symm (line t)) at hb
    rw [a.right_inv ht, hline] at hb
    rw [slope_def_field] at ha
    change (ρ (a.symm (line t)) - ρ (a.symm (line 0))) / (t - 0) < c / 2 at ha
    rw [hline0, hax, hρx, sub_zero, sub_zero] at ha
    have hle := (div_lt_iff₀ ht').mp ha
    nlinarith
  exact hbad.exists.choose_spec

theorem exists_defining_scalar [T2Space X] [SecondCountableTopology X] :
    ∃ ρ : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ I.boundary X, ρ x = 0) ∧
      (∀ x ∈ I.boundary X, mfderiv I 𝓘(ℝ, ℝ) ρ x ≠ 0) ∧
      ∀ x ∈ I.boundary X, ∀ᶠ y in 𝓝 x, ρ y = 0 ↔ I.IsBoundaryPoint y := by
  classical
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (M := X) I (I.isClosed_boundary (M := X) (n := (∞ : ℕ∞ω)) (by simp))
  let t (i : I.boundary X) (x : X) : ℝ := l0 (extChartAt I i.val x)
  let ρ (x : X) := ∑ᶠ i, f i x • t i x
  have ht (i : I.boundary X) (x : X) : 0 ≤ t i x := (chartAt M4 i.val x).property
  have hrs : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ :=
    hf.contMDiff_finsum_smul (fun _ => (chartAt M4 _).open_source) fun i =>
      l0.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (x := i.val))
  have hn (x : X) : 0 ≤ ρ x := finsum_nonneg fun i => mul_nonneg (f.nonneg i x) (ht i x)
  have hzero (x : X) (hx : I.IsBoundaryPoint x) : ρ x = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : f i x = 0
    · simp [hi]
    · have hxi : x ∈ (chartAt M4 i.val).source := hf i (subset_closure hi)
      have he : t i x = 0 := (boundary_coord hxi).mp hx
      simp [he]
  have hle (i : I.boundary X) (x : X) : f i x * t i x ≤ ρ x := by
    exact single_le_finsum i ((f.locallyFinite.point_finite x).subset (fun j hj h =>
      hj (by simp [h]))) (fun j => mul_nonneg (f.nonneg j x) (ht j x))
  refine ⟨ρ, hrs, hn, hzero, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := f.exists_pos_of_mem hx
    have hxi : x ∈ (chartAt M4 i.val).source := hf i (subset_closure hi.ne')
    have hnear : ∀ᶠ y in 𝓝 x, f i x / 2 < f i y :=
      (f i).contMDiff.continuous.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (half_lt_self hi))
    exact nonzero_derivative_of_lower_bound hxi hx (hzero x hx) (hrs x) (c := f i x / 2) (half_pos hi)
      (hnear.mono fun y hy => (mul_le_mul_of_nonneg_right hy.le (ht i y)).trans (hle i y))
  · intro x hx
    obtain ⟨i, hi⟩ := f.exists_pos_of_mem hx
    have hnear : ∀ᶠ y in 𝓝 x, 0 < f i y :=
      (f i).contMDiff.continuous.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hi)
    filter_upwards [hnear] with y hy
    refine ⟨?_, hzero y⟩
    intro h
    have hyc : y ∈ (chartAt M4 i.val).source := hf i (subset_closure hy.ne')
    apply (boundary_coord hyc).mpr
    have h' := hle i y
    rw [h] at h'
    exact le_antisymm (nonpos_of_mul_nonpos_right h' hy) (ht i y)

end

end OMA.P_mo_320319_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_320319_R1_H2_R1_H1_R1.H2 := by
  intro X _ _ _ _ _
  exact OMA.P_mo_320319_R1_H2_R1_H1.exists_defining_scalar
