import OMAReductions.R_parallel_tetrahedra_densest_packing_18_49_R1
import Mathlib

/-!
# Volume of the reference regular tetrahedron

Credit: @remuonageru

Split the unit cube into six order regions with null overlaps. A linear
map of determinant 16 followed by translation sends the vertices of
one region to the four specified vertices. Convexity gives the desired
containment and hence the upper bound 16/6.
-/

open OMA.S_parallel_tetrahedra_densest_packing_18_49 MeasureTheory
open scoped ENNReal Classical

namespace TetraVolume

/-- The points with repeated coordinates lie in a finite union of proper
linear subspaces. -/
lemma coordinate_ties_null :
    volume {x : Fin 3 → ℝ | ¬ Function.Injective x} = 0 := by
  let I := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let ties := fun p : I => {x : Fin 3 → ℝ | x p.val.1 = x p.val.2}
  have hnull (p : I) : volume (ties p) = 0 := by
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) p.val.1 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) p.val.2
    have proper : L.ker ≠ ⊤ := by
      intro h
      let v := fun k => if k = p.val.1 then (1 : ℝ) else 0
      have hv : v ∈ L.ker := by rw [h]; exact Submodule.mem_top
      have hz := LinearMap.mem_ker.mp hv
      change v p.val.1 - v p.val.2 = 0 at hz
      simp [v, p.property.symm] at hz
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume L.ker proper)
    intro x hx
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hx)
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro x hx
  obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp hx
  exact Set.mem_iUnion.mpr ⟨⟨(i,j), hn⟩, he⟩

/-- Permutations of the coordinate order give six chambers of equal
volume in the unit cube. Their overlaps have measure zero. -/
lemma order_chamber : volume {x : Fin 3 → ℝ |
    x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧ Monotone x} ≤ ENNReal.ofReal (1 / 6) := by
  let U := Set.Icc (0 : Fin 3 → ℝ) 1
  let S := {x : Fin 3 → ℝ | x ∈ U ∧ Monotone x}
  let C := fun σ : Equiv.Perm (Fin 3) =>
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) ⁻¹' S
  have ms : MeasurableSet S := by
    have eq : {x : Fin 3 → ℝ | Monotone x} =
        ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i ≤ j, {x : Fin 3 → ℝ | x i ≤ x j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij => h hij, fun h _ _ hij => h _ _ hij⟩
    apply measurableSet_Icc.inter
    change MeasurableSet {x : Fin 3 → ℝ | Monotone x}
    rw [eq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have vol (σ) : volume (C σ) = volume S :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm).measure_preimage_equiv S
  have reorder {σ} {x} (hx : x ∈ C σ) : x ∘ σ ∈ S := by
    have he : MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm x = x ∘ σ := by
      funext i
      simpa using MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) x (σ i)
    rw [← he]
    exact hx
  have cover : (⋃ σ, C σ) ⊆ U := by
    intro x hx
    obtain ⟨σ,hσ⟩ := Set.mem_iUnion.mp hx
    have h := (reorder hσ).1
    exact ⟨fun i => by simpa using h.1 (σ.symm i), fun i => by simpa using h.2 (σ.symm i)⟩
  have disj : Pairwise (fun σ τ => AEDisjoint volume (C σ) (C τ)) := by
    intro σ τ hne
    refine measure_mono_null ?_ coordinate_ties_null
    intro x hx hinj
    have hs := (reorder hx.1).2.strictMono_of_injective (hinj.comp σ.injective)
    have ht := (reorder hx.2).2.strictMono_of_injective (hinj.comp τ.injective)
    have inc : StrictMono (σ.symm ∘ τ) := by
      intro i j hij
      apply hs.lt_iff_lt.mp
      simpa using ht hij
    apply hne
    apply Equiv.ext
    intro i
    have h := congrFun inc.eq_id i
    simpa using (congrArg σ h).symm
  have bound : volume (⋃ σ, C σ) ≤ 1 := by
    apply (measure_mono cover).trans
    simp [U, Real.volume_Icc_pi]
  rw [measure_iUnion₀ disj (fun σ => (ms.preimage
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm).measurable).nullMeasurableSet),
    tsum_fintype] at bound
  have six : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  simp only [vol, Finset.sum_const, Finset.card_univ, six, nsmul_eq_mul] at bound
  change volume S ≤ _
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6), ENNReal.ofReal_one,
    ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
  simpa using bound

lemma tetra_bound
    (chamber : volume {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧ Monotone x} ≤
      ENNReal.ofReal (1 / 6)) : volume tetrahedron ≤ ENNReal.ofReal (8 / 3) := by
  let Q := {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧ Monotone x}
  let L := Matrix.toLin' (!![0,-2,0; -2,2,-2; 2,0,-2] : Matrix (Fin 3) (Fin 3) ℝ)
  have det : LinearMap.det L = 16 := by
    unfold L
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    change (0:ℝ)*2*(-2) - 0*(-2)*0 - (-2)*(-2)*(-2) + (-2)*(-2)*2 +
      0*(-2)*0 - 0*2*2 = _
    norm_num
  let V := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ))
  have hc : Convex ℝ Q := by
    intro x hx y hy a b ha hb h
    refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb h, ?_⟩
    intro i j hij
    exact add_le_add (mul_le_mul_of_nonneg_left (hx.2 hij) ha)
      (mul_le_mul_of_nonneg_left (hy.2 hij) hb)
  have sub : tetrahedron ⊆ V ⁻¹' ((fun x => 1 + x) '' (L '' Q)) := by
    apply convexHull_min _ (((hc.linear_image L).translate 1).linear_preimage V.toLinearMap)
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    have seed (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y)
        (hyz : y ≤ z) (hz : z ≤ 1) : ![x,y,z] ∈ Q := by
      have hm : Monotone ![x,y,z] := by
        rw [Fin.monotone_iff_le_succ]
        intro i
        fin_cases i
        · exact hxy
        · exact hyz
      exact ⟨⟨fun i => hx.trans (hm (Fin.zero_le i)),
        fun i => (hm (Fin.le_last i)).trans hz⟩, hm⟩
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨_, ⟨![0,0,0], ?_, rfl⟩, ?_⟩
      · apply seed <;> norm_num
      · ext i
        fin_cases i <;> norm_num [V, L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          WithLp.linearEquiv]
    · refine ⟨_, ⟨![0,0,1], ?_, rfl⟩, ?_⟩
      · apply seed <;> norm_num
      · ext i
        fin_cases i <;> norm_num [V, L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          WithLp.linearEquiv]
    · refine ⟨_, ⟨![0,1,1], ?_, rfl⟩, ?_⟩
      · apply seed <;> norm_num
      · ext i
        fin_cases i <;> norm_num [V, L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          WithLp.linearEquiv]
    · refine ⟨_, ⟨![1,1,1], ?_, rfl⟩, ?_⟩
      · apply seed <;> norm_num
      · ext i
        fin_cases i <;> norm_num [V, L, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          WithLp.linearEquiv]
  have cv : volume tetrahedron ≤ volume (L '' Q) := by
    refine (measure_mono sub).trans_eq ?_
    change volume (WithLp.ofLp ⁻¹' _) = _
    rw [(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding]
    rw [Set.image_add_left, measure_preimage_add]
  apply cv.trans
  rw [Measure.addHaar_image_linearMap, det]
  apply (mul_le_mul_right chamber _).trans
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  norm_num

end TetraVolume

theorem OMA.solution : OMA.R_parallel_tetrahedra_densest_packing_18_49_R1.H1 :=
  TetraVolume.tetra_bound TetraVolume.order_chamber
