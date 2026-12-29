import OMAReductions.R_opg_3_flow_conjecture_R2_H2_R2

/-!
# Integral circulation with capacities [1, 2]

Proof of `OMA.R_opg_3_flow_conjecture_R2_H2_R2.H2` by Hall's marriage theorem. Each edge gives a
compulsory unit `(e, false)` and an optional unit `(e, true)`. A matching sends every unit to a
unit leaving its head, or leaves an optional unit fixed. The cut condition is Hall's condition.
-/

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H2_R2.H2 :=
  fun V E _ _ _ src dst hcut => by
  classical
  let t : E × Bool → Finset (E × Bool) := fun x =>
    Finset.univ.filter fun y => dst x.1 = src y.1 ∨ x.2 ∧ x = y
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    obtain ⟨T, hT⟩ : ∃ T, T = s.image fun x => dst x.1 := ⟨_, rfl⟩
    have hd : ∀ y ∈ s, dst y.1 ∈ T := fun y hy => hT ▸ Finset.mem_image_of_mem _ hy
    have hN : ∀ y : E × Bool, src y.1 ∈ T ∨ y ∈ s ∧ y.2 → y ∈ s.biUnion t := by
      rintro y (h | ⟨h, hy⟩)
      · obtain ⟨x, hx, h⟩ := Finset.mem_image.1 (hT ▸ h)
        exact Finset.mem_biUnion.2 ⟨x, hx, by simp [t, h]⟩
      · exact Finset.mem_biUnion.2 ⟨y, h, by simp [t, hy]⟩
    have hc := hcut T
    set A := Finset.univ.filter fun e => src e ∈ T ∧ dst e ∉ T with hA
    set B := Finset.univ.filter fun e => src e ∉ T ∧ dst e ∈ T with hB
    have hsA : Disjoint s (A ×ˢ Finset.univ) := Finset.disjoint_left.2 fun y hy h => by
      simp [hA] at h
      exact h.2 (hd y hy)
    have hsub : s ∪ A ×ˢ Finset.univ ⊆ s.biUnion t ∪ B ×ˢ {false} := fun y hy => by
      rcases Finset.mem_union.1 hy with hy | hy
      · by_cases h : src y.1 ∈ T ∨ y.2
        · exact Finset.mem_union_left _ (hN y (h.imp_right (.intro hy)))
        · have := hd y hy
          exact Finset.mem_union_right _ (by simp_all [Prod.ext_iff])
      · simp [hA] at hy
        exact Finset.mem_union_left _ (hN y (.inl hy.1))
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hsA] at this
    simp at this
    omega
  refine ⟨fun e => if f (e, true) = (e, true) then 1 else 2,
    fun e => by dsimp only; split_ifs <;> decide, fun v => ?_⟩
  have key := Fintype.sum_bijective f (Finite.injective_iff_bijective.1 hf)
    (fun x => if src (f x).1 = v then (1 : ℤ) else 0) (fun x => if src x.1 = v then 1 else 0)
    fun _ => rfl
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Fintype.sum_prod_type] at key
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun e _ => ?_).trans key
  have h0 : dst e = src (f (e, false)).1 := by simpa [t] using ht (e, false)
  have h1 : dst e = src (f (e, true)).1 ∨ (e, true) = f (e, true) := by
    simpa [t] using ht (e, true)
  simp only [Fintype.sum_bool, ← h0]
  rcases h1 with h | h
  · rw [← h]
    split_ifs <;> simp_all
  · simp [← h]
