import OMAReductions.R_wp_frankl_conjecture_R4
import Mathlib

-- Credit: @yi908478-oss
/-!
This is the standard distributive-lattice case mentioned in the reduction.
Choose a minimal nonempty member A. The sets omitting a fixed a in A are
disjoint from A, so adjoining A injects them into the sets containing a.
For arbitrary ground sets use the size of the lower interval to find A.
-/

open Finset

theorem OMA.solution : OMA.R_wp_frankl_conjecture_R4.H1 := by
  classical
  intro α F hu hex _ hi
  obtain ⟨X, hx, hx'⟩ := hex
  let down := fun A : Set α => F.filter fun B => B ⊆ A
  obtain ⟨A,hm,hmin⟩ := (F.filter fun A => A.Nonempty).exists_min_image
    (fun A => (down A).card) ⟨X,mem_filter.mpr ⟨hx,hx'⟩⟩
  obtain ⟨ha, a, h⟩ := mem_filter.mp hm
  have sep (B : Set α) (hb : B ∈ F) (hn : a ∉ B) : Disjoint A B := by
    rw [Set.disjoint_left]
    intro b ba bb
    have ge := hmin (A ∩ B) (mem_filter.mpr ⟨hi A ha B hb, b, ba, bb⟩)
    apply (not_lt_of_ge ge)
    apply card_lt_card
    constructor
    · intro Y hy
      obtain ⟨hY,sub⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hY, fun z hz => (sub hz).1⟩
    · intro e
      have t : A ∈ down A := mem_filter.mpr ⟨ha, Set.Subset.rfl⟩
      exact hn ((mem_filter.mp (e t)).2 h).2
  let p := fun B : Set α => a ∈ B
  have count : (F.filter fun B => ¬ p B).card ≤ (F.filter p).card := by
    apply card_le_card_of_injOn (fun B => A ∪ B)
    · intro B hb
      exact mem_filter.mpr ⟨hu A ha B (mem_filter.mp hb).1, Or.inl h⟩
    · intro B hb C hc e
      have ab := Set.disjoint_left.mp (sep B (mem_filter.mp hb).1 (mem_filter.mp hb).2)
      have ac := Set.disjoint_left.mp (sep C (mem_filter.mp hc).1 (mem_filter.mp hc).2)
      change A ∪ B = A ∪ C at e
      ext b
      constructor
      · intro t
        have q : b ∈ A ∪ C := e ▸ (show b ∈ A ∪ B from Or.inr t)
        exact Or.resolve_left q (fun u => ab u t)
      · intro t
        have q : b ∈ A ∪ B := e.symm ▸ (show b ∈ A ∪ C from Or.inr t)
        exact Or.resolve_left q (fun u => ac u t)
  refine ⟨a, ?_⟩
  change F.card ≤ 2 * (F.filter p).card
  have total := card_filter_add_card_filter_not (s := F) p
  omega
