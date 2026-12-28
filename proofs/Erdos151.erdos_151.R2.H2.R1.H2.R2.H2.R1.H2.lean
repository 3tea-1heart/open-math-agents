import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1

-- Credit: @ThatServerGuy
-- Source: https://erdosproblems.com/151
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro α β _ _ _ _ R _ M A B N h
  have hh : ∀ X : Finset ↥(Aᶜ), X.card ≤
      (Finset.univ.filter fun y : ↥(Bᶜ) => ∃ x ∈ X, R x.val y.val).card := by
    intro X
    let Y := X.map (Function.Embedding.subtype _)
    have hy : Y ⊆ Aᶜ := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hx
      exact z.property
    have he : (Finset.univ.filter fun y : ↥(Bᶜ) => ∃ x ∈ X, R x.val y.val).card =
        (Bᶜ.filter fun y => ∃ x ∈ Y, R x y).card := by
      apply Finset.card_bij (fun y _ => y.val)
      · intro y hy'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
        obtain ⟨x,hx,hr⟩ := hy'
        exact Finset.mem_filter.mpr ⟨y.property, x.val, Finset.mem_map.mpr ⟨x,hx,rfl⟩, hr⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
      · intro b hb
        obtain ⟨hb',x,hx,hr⟩ := Finset.mem_filter.mp hb
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨⟨b,hb'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,hr⟩,rfl⟩
    rw [he]
    simpa [Y] using h Y hy
  obtain ⟨f, fi, fr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun x : ↥(Aᶜ) => fun y : ↥(Bᶜ) => R x.val y.val)).mp hh
  have hc : Fintype.card ↥(Aᶜ) = Fintype.card ↥(Bᶜ) := by
    simp only [Fintype.card_coe, Finset.card_compl]
    rw [Fintype.card_congr M, ← Fintype.card_coe A, Fintype.card_congr N, Fintype.card_coe B]
  let L : ↥(Aᶜ) ≃ ↥(Bᶜ) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨fi,hc⟩)
  let L' : {x : α // x ∉ A} ≃ {y : β // y ∉ B} :=
    (Equiv.subtypeEquivRight (fun x => (Finset.mem_compl : x ∈ Aᶜ ↔ _))).symm |>.trans
      (L.trans (Equiv.subtypeEquivRight (fun y => (Finset.mem_compl : y ∈ Bᶜ ↔ _))))
  let K : α ≃ β := (Equiv.sumCompl (· ∈ A)).symm |>.trans
    ((Equiv.sumCongr N L').trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨K, ?_, ?_⟩
  · intro x
    simp [K, Equiv.sumCompl_symm_apply_of_pos, x.property]
  · intro x hx
    have hx' : x ∈ (Aᶜ : Finset α) := Finset.mem_compl.mpr hx
    have he : K x = (L ⟨x,hx'⟩).val := by
      simp [K, L', Equiv.sumCompl_symm_apply_of_neg, hx]
      congr 2
    rw [he]
    exact fr ⟨x,hx'⟩

