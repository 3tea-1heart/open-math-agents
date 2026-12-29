import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extend the two colors across an independent set when each vertex touches at most one side. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B T U hA hB hT hcover hnot
  by_contra h
  let color (x : V) : Fin 2 :=
    if x ∈ A then 0 else if x ∈ B ∨ (G.neighborSet x ∩ A).Nonempty then 1 else 0
  have colA {x : V} (hx : x ∈ A) : color x = 0 := if_pos hx
  have colB {x : V} (hna : x ∉ A) (hx : x ∈ B) : color x = 1 := by simp [color,hna,hx]
  have outside {x : V} (hx : x ∈ U) (ha : x ∉ A) (hb : x ∉ B) : x ∈ T :=
    (hcover hx).resolve_left (fun H => H.elim ha hb)
  have mixed {x y : V} (hx : x ∈ U) (ha : x ∉ A) (hb : x ∉ B)
      (hy : y ∈ A ∨ y ∈ B) (hadj : G.Adj x y) : color x ≠ color y := by
    have hxt := outside hx ha hb
    by_cases hya : y ∈ A
    · have hna : (G.neighborSet x ∩ A).Nonempty := ⟨y,hadj,hya⟩
      rw [colA hya]
      simp [color,ha,hb,hna]
    · have hyb := hy.resolve_left hya
      have hna : ¬ (G.neighborSet x ∩ A).Nonempty :=
        fun H => h ⟨x,hxt,H,⟨y,hadj,hyb⟩⟩
      rw [colB hya hyb]
      simp [color,ha,hb,hna]
  apply hnot
  refine ⟨SimpleGraph.Coloring.mk (fun x : U => color x) ?_⟩
  intro x y hadj
  change G.Adj x.1 y.1 at hadj
  by_cases hx : x.1 ∈ A ∪ B
  · by_cases hy : y.1 ∈ A ∪ B
    · by_cases hxa : x.1 ∈ A <;> by_cases hya : y.1 ∈ A
      · exact (hA hxa hya hadj.ne hadj).elim
      · rw [colA hxa, colB hya (hy.resolve_left hya)]
        decide
      · rw [colB hxa (hx.resolve_left hxa), colA hya]
        decide
      · exact (hB (hx.resolve_left hxa) (hy.resolve_left hya) hadj.ne hadj).elim
    · exact (mixed y.property (fun H => hy (Or.inl H)) (fun H => hy (Or.inr H))
        hx hadj.symm).symm
  · by_cases hy : y.1 ∈ A ∪ B
    · exact mixed x.property (fun H => hx (Or.inl H)) (fun H => hx (Or.inr H)) hy hadj
    · exact (hT (outside x.property (fun H => hx (Or.inl H)) (fun H => hx (Or.inr H)))
        (outside y.property (fun H => hy (Or.inl H)) (fun H => hy (Or.inr H))) hadj.ne hadj).elim
