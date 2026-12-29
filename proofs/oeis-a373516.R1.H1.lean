import OMAReductions.R_oeis_a373516_R1

namespace OMA.P_oeis_a373516_R1_H1

open OMA.S_oeis_a373516

/-- An over-approximation of the sets having a representation with `n` characters between the outer braces:
either a single entry, or a first entry followed by a nonempty remainder. -/
private def V : ℕ → Set ZFSet.{0}
  | 0 => {∅}
  | 1 => ∅
  | n + 2 => (fun v => {v}) '' V n ∪ ⋃ i < n - 1, Set.image2 insert (V i) (V (n - 1 - i))

private lemma mem_V (c : Contents) : value c ∈ V (contentsLength c) := by
  induction c with
  | empty => simp [value, contentsLength, V]
  | cons e r ih ih' =>
    cases r with
    | empty =>
      rw [show contentsLength (.cons e .empty) = contentsLength e + 2 by simp only [contentsLength]; omega, V]
      exact .inl ⟨_, ih, rfl⟩
    | cons f s =>
      have : 0 < contentsLength (.cons f s) := by simp only [contentsLength]; omega
      rw [show contentsLength (.cons e (.cons f s)) = contentsLength e + contentsLength (.cons f s) + 1 + 2 by
        simp only [contentsLength]; omega, V]
      refine .inr (Set.mem_iUnion₂.2 ⟨contentsLength e, by omega, ?_⟩)
      rw [show contentsLength e + contentsLength (.cons f s) + 1 - 1 - contentsLength e =
        contentsLength (.cons f s) by omega]
      exact Set.mem_image2_of_mem ih ih'

theorem main_proof : OMA.R_oeis_a373516_R1.H1 := by
  have h0 : ∀ x : ZFSet.{0}, ({x} : ZFSet) ≠ ∅ := fun x h =>
    ZFSet.notMem_empty x (h ▸ ZFSet.mem_singleton.2 rfl)
  have hc : ∀ x y : ZFSet.{0}, ({x, y} : ZFSet) = {y, x} := fun x y => by ext; simp [or_comm]
  have hi : ∀ x y : ZFSet.{0}, x ∈ y → insert x y = y := fun x y h => by ext; simp; aesop
  show a 12 < a 11
  have h12 : a 12 ≤ 3 := by
    have h : V 10 ⊆ {{∅, {∅}}, {{∅}}, {{{{{∅}}}}}} := by
      simp [V, Set.biUnion_lt_succ, Nat.le_one_iff_eq_zero_or_eq_one, Set.iUnion_or, Set.iUnion_union_distrib,
        Set.image_insert_eq, hc, hi]
    refine (Set.ncard_le_ncard (t := {{∅, {∅}}, {{∅}}, {{{{{∅}}}}}}) ?_ (by simp)).trans ?_
    · rintro _ ⟨c, hl, rfl⟩
      exact h ((show contentsLength c = 10 by omega) ▸ mem_V c)
    · exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans (by simp)))
  have h11 : 4 ≤ a 11 := by
    have h : value '' {.cons (.cons .empty .empty) (.cons (.cons .empty .empty) .empty),
        .cons (.cons (.cons .empty (.cons .empty .empty)) .empty) .empty,
        .cons .empty (.cons (.cons (.cons .empty .empty) .empty) .empty),
        .cons (.cons .empty (.cons (.cons .empty .empty) .empty)) .empty} ⊆
        {s | ∃ c, contentsLength c + 2 = 11 ∧ value c = s} := by
      rintro _ ⟨c, rfl | rfl | rfl | rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩
    have hf : (V 9).Finite := by
      simp [V, Set.biUnion_lt_succ, Nat.le_one_iff_eq_zero_or_eq_one, Set.iUnion_or, Set.iUnion_union_distrib,
        Set.image_insert_eq]
    refine le_trans ?_ (Set.ncard_le_ncard h (hf.subset ?_))
    · simp [value, Set.image_insert_eq]
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
        <;> simp [h0, (h0 _).symm]
    · rintro _ ⟨c, hl, rfl⟩
      exact (show contentsLength c = 9 by omega) ▸ mem_V c
  omega

end OMA.P_oeis_a373516_R1_H1

theorem OMA.solution : OMA.R_oeis_a373516_R1.H1 :=
  OMA.P_oeis_a373516_R1_H1.main_proof
