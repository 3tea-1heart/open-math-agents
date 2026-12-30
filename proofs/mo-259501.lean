import OMAStatements.S_mo_259501
import Mathlib

/-! Same strategy as the previous proof: compare with a box `a` of positive probability, so that any better box has all half-lengths at least `δ i > 0`
(the marginals have no atoms), hence lies in a compact set, on which `b ↦ μ (box b)` attains its maximum.
What changes: upper semicontinuity of `b ↦ μ (box b)` (continuity of `μ` along `box (a + r)`, `r → 0⁺`) is fed directly to
`UpperSemicontinuousOn.exists_isMaxOn`, instead of building a maximizer from finite grids; the upper bound comes from
`2 b i / δ i ≤ ∏ j, 2 b j / δ j = 1 / ∏ j, δ j`; and arguing by contradiction, starting from the cube, removes the case split on boxes of measure zero. -/

open MeasureTheory Set Filter Topology OMA.S_mo_259501
theorem OMA.solution : type_of% @OMA.S_mo_259501.main := fun n μ _ _ e ↦ by
  have N i : NullSingletonClass (μ.map (· i)) := e i ▸ ⟨by simp [standardNormal]⟩
  by_contra! h
  have ⟨a, A, p⟩ := h 2⁻¹ ⟨by simp, by simp⟩
  choose δ d k using fun i ↦ ((tendsto_measure_Icc (μ.map (· i)) 0).eventually_lt_const (pos_of_gt p)).exists_gt
  have F b (B : UnitVolume b) (h : μ (box a) ≤ μ (box b)) : b ∈ Icc δ (fun i ↦ 1 / (∏ i, δ i) * δ i) ∩ {b | ∏ i, 2 * b i = 1} := by
    have D i : δ i ≤ b i := not_lt.1 fun g ↦ (k i).not_ge (h.trans ((measure_mono fun x y ↦ by grind [abs_le, y i]).trans (Measure.le_map_apply (by exact aemeasurable_id.eval i) _)))
    exact ⟨⟨D, fun i ↦ by linarith [B.1 i, (div_le_iff₀ (d i)).1 ((Multiset.mem_le_prod_of_one_le (fun j ↦ (one_le_div (d j)).2 (by grind [B.1 j])) (Finset.mem_univ_val i)).trans_eq ((Finset.prod_div_distrib (2 * b ·) δ).trans (by rw [B.2])))]⟩, B.2⟩
  have Z := F a A le_rfl
  have ⟨m, M, k⟩ := UpperSemicontinuousOn.exists_isMaxOn (f := (μ <| box ·)) ⟨a, Z⟩ (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) (by fun_prop))) fun a _ c h ↦ by
    have ⟨r, k, l⟩ := (((tendsto_measure_biInter_gt (s := fun r : ℝ ↦ box (a · + r)) (a := 0) (fun r _ ↦ by rw [box]; measurability) (fun _ _ _ h _ x i ↦ by grind [x i]) ⟨1, by simp⟩).eventually_lt_const (h.trans_le' (measure_mono fun x y i ↦ le_of_forall_pos_le_add (by simp_all [box])))).and self_mem_nhdsWithin).exists
    exact nhdsWithin_le_nhds (mem_of_superset (pi_Iic_mem_nhds (by simp_all)) fun b g ↦ (measure_mono fun _ x i ↦ (x i).trans (g i)).trans_lt k)
  have ⟨b, B, l⟩ := h m ⟨fun i ↦ by grind [M.1.1 i], M.2⟩
  exact l.not_ge (k (F b B ((k Z).trans l.le)))
