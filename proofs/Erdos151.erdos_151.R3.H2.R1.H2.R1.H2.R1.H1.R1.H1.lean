import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @Falcury
-- Minimal tight family as proposed by @ThatServerGuy in #390864.
-- We prove the incidence lemma for arbitrary finite families, using
-- Mathlib's finite Hall theorem after deleting any row and column.

namespace TightFamily
open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {U T : Finset α} {E : α → Finset β}

/-- Hall on the columns implies Hall on the rows by complementing the
neighbourhood. -/
lemma reverseHall (sq : (U.biUnion E).card = U.card)
    (col : ∀ X ⊆ U.biUnion E, X.card ≤ (U.filter fun t => ∃ e ∈ X, e ∈ E t).card)
    (A : Finset α) (h : A ⊆ U) : A.card ≤ (A.biUnion E).card := by
  let X := U.biUnion E \ A.biUnion E
  have sub : (U.filter fun t => ∃ e ∈ X, e ∈ E t) ⊆ U \ A := by
    intro t ht
    obtain ⟨tu,e,ex,et⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨tu,fun ta => (mem_sdiff.mp ex).2 (mem_biUnion.mpr ⟨t,ta,et⟩)⟩
  have le := (col X sdiff_subset).trans (card_le_card sub)
  unfold X at le
  rw [card_sdiff_of_subset (biUnion_subset_biUnion_of_subset_left E h),
    card_sdiff_of_subset h,sq] at le
  have := card_le_card h
  omega

/-- Turn the finite marriage theorem into a choice on the ambient type. -/
lemma representatives (fallback : β)
    (hall : ∀ A ⊆ U, A.card ≤ (A.biUnion E).card) :
    ∃ f : α → β, Set.InjOn f ↑U ∧ ∀ t ∈ U, f t ∈ E t := by
  have aux (B : Finset U) : B.card ≤ (B.biUnion fun i => E i.val).card := by
    have le := hall (B.image Subtype.val) (by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property)
    rwa [card_image_of_injective _ Subtype.val_injective,image_biUnion] at le
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i : U => E i.val)).mp aux
  let f (i : α) := if h : i ∈ U then g ⟨i,h⟩ else fallback
  have eq (i : α) (hi : i ∈ U) : f i = g ⟨i,hi⟩ := dif_pos hi
  refine ⟨f,?_,fun i hi => (eq i hi).symm ▸ mem ⟨i,hi⟩⟩
  intro i hi j hj h
  rw [eq i hi,eq j hj] at h
  exact congrArg Subtype.val (inj h)

/-- Strict surplus of one representative suffices after arbitrary deletions. -/
lemma deleteMatch (strict : ∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card)
    {a : α} (ha : a ∈ T) (e : β) :
    ∃ f : α → β, Set.InjOn f ↑(T.erase a) ∧ ∀ t ∈ T.erase a, f t ∈ (E t).erase e := by
  apply representatives (E := fun t => (E t).erase e) e
  intro A h
  rcases A.eq_empty_or_nonempty with rfl|ne
  · simp
  have lt := strict A ((ssubset_iff_of_subset (h.trans (erase_subset _ _))).mpr
    ⟨a,ha,fun x => notMem_erase _ _ (h x)⟩) ne
  have sub : A.biUnion E ⊆ insert e (A.biUnion fun t => (E t).erase e) := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp hx
    by_cases he : x = e
    · exact mem_insert.mpr (.inl he)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨t,ht,mem_erase.mpr ⟨he,xt⟩⟩))
  exact Nat.le_of_lt_succ (lt.trans_le ((card_le_card sub).trans (card_insert_le _ _)))

theorem minimalTight (ne : U.Nonempty) (sq : (U.biUnion E).card = U.card)
    (col : ∀ X ⊆ U.biUnion E, X.card ≤ (U.filter fun t => ∃ e ∈ X, e ∈ E t).card) :
    ∃ T ⊆ U, T.Nonempty ∧ (T.biUnion E).card = T.card ∧
      (∀ A ⊂ T, A.Nonempty → A.card < (A.biUnion E).card) ∧
      (∀ t ∈ U, E t ⊆ T.biUnion E → t ∈ T) ∧
      (∀ a ∈ T, ∀ e : β, ∃ f : α → β, Set.InjOn f ↑(T.erase a) ∧
        ∀ t ∈ T.erase a, f t ∈ (E t).erase e) := by
  let F := U.powerset.filter fun A => A.Nonempty ∧ (A.biUnion E).card = A.card
  have u : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,sq⟩
  obtain ⟨T,ht,small⟩ := exists_min_image F card ⟨U,u⟩
  obtain ⟨sub,tn,te⟩ := mem_filter.mp ht
  have tu := mem_powerset.mp sub
  have hall := reverseHall sq col
  have strict (A : Finset α) (h : A ⊂ T) (an : A.Nonempty) : A.card < (A.biUnion E).card := by
    have au := h.1.trans tu
    apply lt_of_le_of_ne (hall _ au)
    intro e
    exact (card_lt_card h).not_ge (small A (mem_filter.mpr ⟨mem_powerset.mpr au,an,e.symm⟩))
  refine ⟨T,tu,tn,te,strict,?_,fun _ ha e => deleteMatch strict ha e⟩
  intro t ht cover
  by_contra miss
  have le := hall (insert t T) (insert_subset ht tu)
  rw [card_insert_of_notMem miss,biUnion_insert,union_eq_right.mpr cover,te] at le
  omega

end TightFamily

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n U
  dsimp only
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  intro ne sq col
  obtain ⟨T,sub,tn,te,strict,closed,matchAll⟩ :=
    TightFamily.minimalTight (E := E) ne sq col
  exact ⟨T,sub,tn,te,strict,closed,fun a ha e _ => matchAll a ha e⟩
