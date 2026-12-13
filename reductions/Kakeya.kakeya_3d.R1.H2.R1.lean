import OMAReductions.R_Kakeya_kakeya_3d_R1

/-!
# Reduction of `Kakeya.kakeya_3d.R1.H2` to Bounded Unit-Ball Basepoint Sets (`S ⊆ closedBall 0 2`)

Proves unconditionally:
1. Compactness of `closedBall (0 : EuclideanSpace ℝ (Fin 3)) R` covers it by finitely many
   translated unit balls `closedBall c 1`.
2. By finite subadditivity of `hausdorffMeasure 2` and translation invariance of `dimH`
   (`Isometry.dimH_image`), the arbitrary-radius `R : ℕ` hypothesis reduces to `R = 1`.
3. Every unit segment starting in `closedBall 0 1` stays inside `closedBall 0 2`, so by
   monotonicity of `dimH` it suffices to bound sets `S ⊆ closedBall 0 2`.
4. Splits the bounded `R = 1` Kakeya dimension bound into Wolff's `5 / 2` bound (`H1`) and the
   upgrade from `5 / 2` to `3` (`H2`).
-/

open MeasureTheory Metric

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1

private lemma segment_subset_closedBall_two {a v : EuclideanSpace ℝ (Fin 3)}
    (ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (hv : ‖v‖ = 1) :
    affineSegment ℝ a (a + v) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  rintro x ⟨t, ⟨ht0, ht1⟩, rfl⟩
  rw [AffineMap.lineMap_apply_module, mem_closedBall_zero_iff]
  have hha : ‖a‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using ha
  have heq : (1 - t) • a + t • (a + v) = a + t • v := by
    rw [smul_add, ← add_assoc, ← add_smul]
    simp
  rw [heq]
  calc ‖a + t • v‖ ≤ ‖a‖ + ‖t • v‖ := norm_add_le _ _
    _ = ‖a‖ + |t| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 + 1 * 1 := by rw [hv, abs_of_nonneg ht0]; linarith
    _ = 2 := by norm_num

private lemma reduce_to_bounded_unit_ball {R : ℕ} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hpos : 0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
          affineSegment ℝ a (a + v) ⊆ S}) :
    ∃ (c : EuclideanSpace ℝ (Fin 3)),
      let T : Set (EuclideanSpace ℝ (Fin 3)) :=
        ((fun x => x - c) '' S) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2
      dimH T ≤ dimH S ∧
      0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
        {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
          ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
            affineSegment ℝ a (a + v) ⊆ T} := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ)) :=
    isCompact_closedBall 0 (R : ℝ)
  have hcov : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ) ⊆
      ⋃ c ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ball c 1 := by
    intro a ha
    exact Set.mem_biUnion ha (mem_ball_self zero_lt_one)
  obtain ⟨F, _, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image
    (fun c _ => isOpen_ball (x := c) (ε := 1)) hcov
  set Ffin : Finset (EuclideanSpace ℝ (Fin 3)) := hFfin.toFinset
  set E : Set (EuclideanSpace ℝ (Fin 3)) :=
    {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
      ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        affineSegment ℝ a (a + v) ⊆ S}
  set piece : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := fun c =>
    {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
      ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        affineSegment ℝ a (a + v) ⊆
          ((fun x => x - c) '' S) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2}
  have hEsub : E ⊆ ⋃ c ∈ Ffin, piece c := by
    rintro v ⟨hv, a, haR, hseg⟩
    have haF := hFcov haR
    rw [Set.mem_iUnion₂] at haF
    obtain ⟨c, hcF, hac⟩ := haF
    rw [Set.mem_iUnion₂]
    refine ⟨c, hFfin.mem_toFinset.mpr hcF, hv, a - c, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have : dist a c < 1 := mem_ball.mp hac
      rw [dist_eq_norm] at this
      exact this.le
    · intro x hx
      refine ⟨?_, segment_subset_closedBall_two (by
        rw [mem_closedBall_zero_iff]
        exact (mem_ball.mp hac |> fun h => by rw [dist_eq_norm] at h; exact h.le)) hv hx⟩
      rcases hx with ⟨t, ht, rfl⟩
      refine ⟨AffineMap.lineMap a (a + v) t, hseg ⟨t, ht, rfl⟩, ?_⟩
      simp only [AffineMap.lineMap_apply_module]
      module
  have hle_sum : MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) E ≤
      ∑ c ∈ Ffin, MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) (piece c) :=
    (measure_mono hEsub).trans (measure_biUnion_finset_le Ffin piece)
  have hsum_pos : 0 < ∑ c ∈ Ffin, MeasureTheory.Measure.hausdorffMeasure (2 : ℝ) (piece c) :=
    lt_of_lt_of_le hpos hle_sum
  obtain ⟨c, _, hcpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  refine ⟨c, ?_, pos_iff_ne_zero.mpr hcpos⟩
  have hiso : Isometry (fun x : EuclideanSpace ℝ (Fin 3) => x - c) := by
    intro x y
    simp [edist_eq_enorm_sub, sub_sub_sub_cancel_right]
  calc dimH (((fun x => x - c) '' S) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
      ≤ dimH ((fun x => x - c) '' S) := dimH_mono Set.inter_subset_left
    _ = dimH S := hiso.dimH_image S

/-- Wolff `5 / 2` Hausdorff-dimension bound for bounded `R = 1` Kakeya sets (`S ⊆ closedBall 0 2`). -/
def H1 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 →
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          affineSegment ℝ a (a + v) ⊆ S} →
    (5 / 2 : ENNReal) ≤ dimH S

/-- Upgrade from `5 / 2` to `3` for bounded `R = 1` Kakeya sets (`S ⊆ closedBall 0 2`). -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 →
    0 < MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧
        ∃ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          affineSegment ℝ a (a + v) ⊆ S} →
    (5 / 2 : ENNReal) ≤ dimH S →
    (3 : ENNReal) ≤ dimH S

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1.H2 := by
  intro h1 h2 R S hpos
  obtain ⟨c, hdim, hcpos⟩ := reduce_to_bounded_unit_ball hpos
  set T : Set (EuclideanSpace ℝ (Fin 3)) :=
    ((fun x => x - c) '' S) ∩ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2
  have hTsub : T ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := Set.inter_subset_right
  have h52 : (5 / 2 : ENNReal) ≤ dimH T := h1 T hTsub hcpos
  have h3 : (3 : ENNReal) ≤ dimH T := h2 T hTsub hcpos h52
  exact h3.trans hdim

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1
