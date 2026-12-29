import OMAReductions.R_wp_more_than_seven_faces_R3

-- Credit: @qixingyiguan
namespace OMA.R_wp_more_than_seven_faces_R3_H1_R1
open OMA.S_wp_more_than_seven_faces

/-- Realize the faces, checking pairs once and charts on incident faces only. -/
def H1 : Prop :=
  ∃ f : ℕ, f % 2 = 0 ∧ 7 < f ∧ ∃ D : Fin f → Set E3,
    (∀ i, IsPolygonalDisk (D i)) ∧
    (∀ i j, i < j → ¬ Coplanar ℝ (D i ∪ D j) ∧ SharesExactlyOneEdge (D i) (D j)) ∧
    ∀ x ∈ ⋃ i, D i, ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
      Nonempty (↥((⋃ i : {j // x ∈ D j}, D i.val) ∩ U) ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- Shrink a plane chart inside an arbitrary ambient open neighborhood. -/
def H2 : Prop :=
  ∀ (S : Set E3) (x : E3), x ∈ S → ∀ U V : Set E3,
    IsOpen U → x ∈ U → Nonempty (↥(S ∩ U) ≃ₜ EuclideanSpace ℝ (Fin 2)) →
    IsOpen V → x ∈ V →
    ∃ W : Set E3, IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      Nonempty (↥(S ∩ W) ≃ₜ EuclideanSpace ℝ (Fin 2))

theorem main : H1 → H2 → OMA.R_wp_more_than_seven_faces_R3.H1 := by
  rintro ⟨f, he, hf, D, hd, hp, hc⟩ shrink
  refine ⟨f, he, hf, D, hd, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hp i j h).1
    · rw [Set.union_comm]
      exact (hp j i h).1
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hp i j h).2
    · obtain ⟨ha, hb⟩ := (hp j i h).2
      unfold SharesExactlyOneEdge
      rw [Set.inter_comm]
      exact ⟨hb, ha⟩
  · intro x hx
    have closedFace (i : Fin f) : IsClosed (D i) := by
      obtain ⟨e⟩ := (hd i).2.2
      exact (isCompact_iff_compactSpace.mpr e.symm.compactSpace).isClosed
    let S := ⋃ i : {j // x ∈ D j}, D i.val
    let B := ⋃ i : {j // x ∉ D j}, D i.val
    have hs : x ∈ S := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hi⟩
    have hb : IsClosed B := isClosed_iUnion_of_finite fun i => closedFace i.val
    have hxB : x ∈ Bᶜ := by
      intro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact i.property hi
    obtain ⟨U, hu, xu, chart⟩ := hc x hx
    obtain ⟨W, hw, xw, avoid, small⟩ := shrink S x hs U Bᶜ hu xu chart hb.isOpen_compl hxB
    refine ⟨W, hw, xw, ?_⟩
    have agree : (⋃ i, D i) ∩ W = S ∩ W := by
      ext y
      constructor
      · rintro ⟨hy, yw⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        by_cases h : x ∈ D i
        · exact ⟨Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩, yw⟩
        · exact False.elim (avoid yw (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩))
      · rintro ⟨hy, yw⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact ⟨Set.mem_iUnion.mpr ⟨i.val, hi⟩, yw⟩
    rw [agree]
    exact small

end OMA.R_wp_more_than_seven_faces_R3_H1_R1
