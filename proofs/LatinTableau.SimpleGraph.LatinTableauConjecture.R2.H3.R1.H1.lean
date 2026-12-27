import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H3_R1

open Finset

private lemma card_ge_21_of_six_pos (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) (hc : 6 ≤ s.card) :
    21 ≤ ∑ x ∈ s, x := by
  have hsum_tri : ∀ (t : Finset ℕ), (∀ x ∈ t, 1 ≤ x) → t.card * (t.card + 1) ≤ 2 * ∑ x ∈ t, x := by
    intro t ht
    induction hcard : t.card generalizing t with
    | zero => simp
    | succ k ih =>
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      let M := t.max' hne
      have hM : M ∈ t := Finset.max'_mem t hne
      have hM_ge : k + 1 ≤ M := by
        have hsub : t ⊆ Finset.Icc 1 M := fun x hx =>
          Finset.mem_Icc.mpr ⟨ht x hx, Finset.le_max' t x hx⟩
        have hcc := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcc
        omega
      have her : (t.erase M).card = k := by rw [Finset.card_erase_of_mem hM, hcard]; simp
      have ih' := ih (t.erase M) (fun x hx => ht x (Finset.mem_of_mem_erase hx)) her
      have hs' : ∑ x ∈ t, x = (∑ x ∈ t.erase M, x) + M := by
        exact (Finset.sum_erase_add t (fun x => x) hM).symm
      rw [hs']
      nlinarith
  have h := hsum_tri s hs
  nlinarith

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R2_H3_R1.H1 := by
  intro μ hcard h6
  exfalso
  let R := ((Finset.range (μ.colLen 0)).image μ.rowLen).filter (0 < ·)
  have hsum_ge : 21 ≤ ∑ x ∈ R, x := card_ge_21_of_six_pos R (fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega) h6
  -- Each distinct positive row length r in R is attained by some row i < μ.colLen 0
  have hex : ∀ r ∈ R, ∃ i ∈ Finset.range (μ.colLen 0), μ.rowLen i = r := by
    intro r hr
    exact Finset.mem_image.mp (Finset.mem_filter.mp hr).1
  choose f hf_mem hf_eq using hex
  have hfinj : ∀ r₁ h₁ r₂ h₂, f r₁ h₁ = f r₂ h₂ → r₁ = r₂ := by
    intro r₁ h₁ r₂ h₂ heq
    rw [← hf_eq r₁ h₁, ← hf_eq r₂ h₂, heq]
  -- Sum over R is bounded by sum of rowLens over range (μ.colLen 0)
  have hsum_le_rows : ∑ r ∈ R, r ≤ ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i := by
    let T := R.attach.image (fun r => f r.1 r.2)
    have hT_sub : T ⊆ Finset.range (μ.colLen 0) := by
      intro i hi
      obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hi
      exact hf_mem r hr
    have hsum1 : ∑ r ∈ R, r = ∑ r ∈ R.attach, μ.rowLen (f r.1 r.2) := by
      rw [← Finset.sum_attach R (fun x => x)]
      exact Finset.sum_congr rfl fun r _ => (hf_eq r.1 r.2).symm
    have hinj : Set.InjOn (fun r : {x // x ∈ R} => f r.1 r.2) (R.attach : Set _) := by
      intro a _ b _ hab
      exact Subtype.ext (hfinj a.1 a.2 b.1 b.2 hab)
    have hsum2 : ∑ r ∈ R.attach, μ.rowLen (f r.1 r.2) = ∑ i ∈ T, μ.rowLen i :=
      (Finset.sum_image hinj).symm
    rw [hsum1, hsum2]
    exact Finset.sum_le_sum_of_subset hT_sub
  have hrows_eq : ∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i = μ.card := by
    have hsub : μ.cells = (Finset.range (μ.colLen 0)).biUnion
        (fun i => (Finset.range (μ.rowLen i)).image (fun j => (i, j))) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨i, ?_, j, ?_, rfl, rfl⟩
        · exact YoungDiagram.mem_iff_lt_colLen.mp (μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) h)
        · exact YoungDiagram.mem_iff_lt_rowLen.mp h
      · rintro ⟨i', _, j', hj', rfl, rfl⟩
        exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
    change (∑ i ∈ Finset.range (μ.colLen 0), μ.rowLen i) = μ.cells.card
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  omega
