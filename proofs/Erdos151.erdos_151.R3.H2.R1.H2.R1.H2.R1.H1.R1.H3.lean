import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Color the chosen representatives in an order in which each has a
witness of the opposite color outside the remaining representatives. -/

open Finset

private theorem extendColors {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : β → Finset α) (T : Finset β) (f : β → α)
    (inj : Set.InjOn f (↑T)) (rep : ∀ t ∈ T, f t ∈ E t)
    (surplus : ∀ M ⊆ T, M.Nonempty → M.card < (M.biUnion E).card) (M : Finset β) :
    M ⊆ T → ∀ b : α → Bool, ∃ c : α → Bool,
      (∀ e, e ∉ M.image f → c e = b e) ∧
      ∀ t ∈ M, ∃ u ∈ E t, ∃ v ∈ E t, c u ≠ c v := by
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    intro sub b
    by_cases empty : M = ∅
    · subst M
      exact ⟨b,fun _ _ => rfl,by simp⟩
    have size := surplus M sub (nonempty_iff_ne_empty.mpr empty)
    have exit : ¬ M.biUnion E ⊆ M.image f :=
      fun h => size.not_ge ((card_le_card h).trans card_image_le)
    obtain ⟨v,hv,out⟩ := not_subset.mp exit
    obtain ⟨t,ht,he⟩ := mem_biUnion.mp hv
    let d : α → Bool := fun x => if x = f t then !(b v) else b x
    obtain ⟨c,fixed,done⟩ := ih (M.erase t) (erase_ssubset ht)
      ((erase_subset _ _).trans sub) d
    have avoid (x : α) (hx : x ∉ M.image f) : c x = b x := by
      have ne : x ≠ f t := fun e => hx (mem_image.mpr ⟨t,ht,e.symm⟩)
      rw [fixed x (fun h => hx (image_mono f (erase_subset _ _) h))]
      exact if_neg ne
    refine ⟨c,avoid,?_⟩
    intro j hj
    by_cases eq : j = t
    · subst j
      have fresh : f t ∉ (M.erase t).image f := by
        intro h
        obtain ⟨s,hs,hs'⟩ := mem_image.mp h
        obtain ⟨ne,sm⟩ := mem_erase.mp hs
        exact ne (inj (sub sm) (sub ht) hs')
      refine ⟨f t,rep t (sub ht),v,he,?_⟩
      rw [fixed _ fresh,avoid _ out]
      simp [d]
    exact done j (mem_erase.mpr ⟨eq,hj⟩)

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n T E hit W tight matchings a ha e he
  obtain ⟨f,inj,rep⟩ := matchings a ha e he
  have hsub (M : Finset (Finset (Fin n))) (h : M ⊆ T.erase a) (hne : M.Nonempty) :
      M.card < (M.biUnion E).card :=
    tight M (Finset.ssubset_of_subset_of_ssubset h (erase_ssubset ha)) hne
  obtain ⟨c,fixed,done⟩ := extendColors E (T.erase a) f inj
    (fun t ht => (mem_erase.mp (rep t ht)).2) hsub (T.erase a) Subset.rfl (fun _ => true)
  have free : e ∉ (T.erase a).image f := by
    intro h
    obtain ⟨s,hs,eq⟩ := mem_image.mp h
    exact (mem_erase.mp (rep s hs)).1 eq
  let P := W.filter fun x => c x = true
  refine ⟨P,filter_subset _ _,mem_filter.mpr ⟨he,fixed e free⟩,?_⟩
  intro t ht
  have sub : E t ⊆ W := fun _ h => mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,h⟩
  obtain ⟨u,hu,v,hv,diff⟩ := done t ht
  have finish (x y : Sym2 (Fin n)) (hx : x ∈ E t) (hy : y ∈ E t)
      (tx : c x = true) (fy : c y = false) : hit P t ∧ hit (W \ P) t := by
    exact ⟨⟨x,mem_filter.mpr ⟨sub hx,tx⟩,hx⟩,
      ⟨y,mem_sdiff.mpr ⟨sub hy,by simp [P,fy]⟩,hy⟩⟩
  cases h : c u
  · exact finish v u hv hu (by cases k : c v <;> first | rfl | exact (diff (h.trans k.symm)).elim) h
  · exact finish u v hu hv h (by cases k : c v <;> first | rfl | exact (diff (h.trans k.symm)).elim)
