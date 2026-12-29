import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R3
import Mathlib

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R3.H4 := by
  intro E hE b
  have hinj : ∀ (k : ℕ) (_hk : k ≤ 47) (c : ZMod 142),
      Set.InjOn (fun i : ℕ => c + (i : ZMod 142)) (Finset.range k) := by
    intro k hk c i hi j hj hij
    have hi' : i < 142 := lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
    have hj' : j < 142 := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
    have hcast : (i : ZMod 142) = (j : ZMod 142) := add_left_cancel hij
    have hmod : i % 142 = j % 142 := (ZMod.natCast_eq_natCast_iff' i j 142).mp hcast
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod
  cases b
  · refine ⟨fun y => ((E.filter fun e => e.1 = false).filter fun e => e.2.2 = y).card, ?_, ?_⟩
    · intro k hk1 hk47
      obtain ⟨x, y, hsub⟩ := hE k hk1 hk47
      have hbound : ∀ (y' : ZMod 142),
          (Finset.range k).image (fun i : ℕ => (false, x + (i : ZMod 142), y')) ⊆ E →
          k ≤ ((E.filter fun e => e.1 = false).filter fun e => e.2.2 = y').card := by
        intro y' hside
        have hfilt : (Finset.range k).image (fun i : ℕ => (false, x + (i : ZMod 142), y')) ⊆
            (E.filter fun e => e.1 = false).filter fun e => e.2.2 = y' := by
          intro e he
          have heE : e ∈ E := hside he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          simp [heE]
        have hcard :
            ((Finset.range k).image (fun i : ℕ => (false, x + (i : ZMod 142), y'))).card = k := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro i hi j hj hij
          exact hinj k hk47 x hi hj (by simpa using congrArg (fun e => e.2.1) hij)
        exact hcard ▸ Finset.card_le_card hfilt
      refine ⟨y, hbound y ?_, hbound (y + k) ?_⟩
      · exact fun e he => hsub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ he)))
      · exact fun e he => hsub (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ he)))
    · exact le_of_eq (Finset.card_eq_sum_card_fiberwise
        (f := fun e : Bool × ZMod 142 × ZMod 142 => e.2.2)
        (fun _ _ => Finset.mem_univ _)).symm
  · refine ⟨fun x => ((E.filter fun e => e.1 = true).filter fun e => e.2.1 = x).card, ?_, ?_⟩
    · intro k hk1 hk47
      obtain ⟨x, y, hsub⟩ := hE k hk1 hk47
      have hbound : ∀ (x' : ZMod 142),
          (Finset.range k).image (fun i : ℕ => (true, x', y + (i : ZMod 142))) ⊆ E →
          k ≤ ((E.filter fun e => e.1 = true).filter fun e => e.2.1 = x').card := by
        intro x' hside
        have hfilt : (Finset.range k).image (fun i : ℕ => (true, x', y + (i : ZMod 142))) ⊆
            (E.filter fun e => e.1 = true).filter fun e => e.2.1 = x' := by
          intro e he
          have heE : e ∈ E := hside he
          rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
          simp [heE]
        have hcard :
            ((Finset.range k).image (fun i : ℕ => (true, x', y + (i : ZMod 142)))).card = k := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro i hi j hj hij
          exact hinj k hk47 y hi hj (by simpa using congrArg (fun e => e.2.2) hij)
        exact hcard ▸ Finset.card_le_card hfilt
      refine ⟨x, hbound x ?_, hbound (x + k) ?_⟩
      · exact fun e he => hsub (Finset.mem_union_left _ (Finset.mem_union_right _ he))
      · exact fun e he => hsub (Finset.mem_union_right _ he)
    · exact le_of_eq (Finset.card_eq_sum_card_fiberwise
        (f := fun e : Bool × ZMod 142 × ZMod 142 => e.2.1)
        (fun _ _ => Finset.mem_univ _)).symm
