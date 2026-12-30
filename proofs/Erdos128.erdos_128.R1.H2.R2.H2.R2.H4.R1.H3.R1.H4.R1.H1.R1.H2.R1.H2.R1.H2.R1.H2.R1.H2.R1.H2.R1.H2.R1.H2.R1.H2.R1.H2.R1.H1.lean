import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Recolor the isolated vertices into one full class. This preserves every edge count. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G Z q T
  dsimp only
  intro hedge quota f hf F p hp hF hpos hsum hr hq
  obtain ⟨i₀, hi₀⟩ := hF
  let f' (x : V) := if x ∈ Z then i₀ else f x
  let B (i : Fin 4) := Finset.univ.filter (fun x => x ∉ Z ∧ f x = i)
  let C (i : Fin 4) := Finset.univ.filter (f' · = i)
  have hf' (x y : V) (h : G.Adj x y) : f' x ≠ f' y := by
    obtain ⟨hx, hy⟩ := hedge x y h
    simpa only [f', if_neg hx, if_neg hy] using hf x y h
  have hZi : p ≠ i₀ := fun h => hp (h.symm ▸ hi₀)
  have hC (i : Fin 4) : C i = B i ∪ (if i = i₀ then Z.toFinset else ∅) := by
    ext x
    by_cases hx : x ∈ Z <;> by_cases hi : i = i₀
    · subst i
      simp [C, B, f', hx]
    · simp [C, B, f', hx, hi, Ne.symm hi]
    · subst i
      simp [C, B, f', hx]
    · simp [C, B, f', hx, hi]
  have hCp : C p = B p := by simp [hC, hZi]
  have hBC (i : Fin 4) : B i ⊆ C i := by rw [hC]; exact Finset.subset_union_left
  have hcard (i : Fin 4) : (C i).card = (B i).card + if i = i₀ then Z.ncard else 0 := by
    rw [hC, Finset.card_union_of_disjoint]
    · split_ifs <;> simp [Set.ncard_eq_toFinset_card Z]
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      have hnot := (Finset.mem_filter.mp hx).2.1
      split_ifs at hy with hi
      · exact hnot (Set.mem_toFinset.mp hy)
      · exact Finset.notMem_empty x hy
  have htotal : (∑ i ∈ F, (C i).card) = (∑ i ∈ F, (B i).card) + Z.ncard := by
    simp_rw [hcard, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', if_pos hi₀]
  have hremaining : q - (∑ i ∈ F, (C i).card) = q - Z.ncard - (∑ i ∈ F, (B i).card) := by
    rw [htotal]
    omega
  have hfull (i : Fin 4) (hi : i ∈ F) : 0 < (C i).card :=
    (hpos i hi).trans_le (Finset.card_le_card (hBC i))
  have hsum' : (∑ i ∈ F, (C i).card) ≤ q := by
    change (∑ i ∈ F, (B i).card) ≤ q - Z.ncard at hsum
    omega
  have hr' : q - (∑ i ∈ F, (C i).card) ≤ (C p).card := by
    rw [hremaining, hCp]
    exact hr
  have hfilter (j : Fin 4) (x : V) : (C j).filter (G.Adj x) = (B j).filter (G.Adj x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hy
      have hny := (hedge x y hxy).2
      have hfy : f' y = j := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hny, by simpa [f', hny] using hfy⟩, hxy⟩
    · intro hy
      exact Finset.mem_filter.mpr ⟨hBC j (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  have hcross (i j : Fin 4) :
      (∑ x ∈ C i, ((C j).filter (G.Adj x)).card) =
        ∑ x ∈ B i, ((B j).filter (G.Adj x)).card := by
    simp_rw [hfilter j]
    symm
    apply Finset.sum_subset (hBC i)
    intro x hx hnx
    have hxZ : x ∈ Z := by
      by_contra hxZ
      have hfx : f' x = i := (Finset.mem_filter.mp hx).2
      exact hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxZ, by simpa [f', hxZ] using hfx⟩)
    have hempty : (B j).filter (G.Adj x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (hedge x y (Finset.mem_filter.mp hy).2).1 hxZ
    rw [hempty, Finset.card_empty]
  have bound := quota f' hf' F p hp hfull hsum' hr'
  change T * max 1 (C p).card ≤ ∑ i ∈ insert p F, ∑ j ∈ insert p F,
    (∑ x ∈ C i, ((C j).filter (G.Adj x)).card) *
      (if i = p ∨ j = p then q - (∑ t ∈ F, (C t).card) else max 1 (C p).card) at bound
  simpa only [hcross, hremaining, hCp] using bound
