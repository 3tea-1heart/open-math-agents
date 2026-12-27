import OMAStatements.S_mo_193677
open OMA.S_mo_193677
variable {S I O : Type} [Fintype I] (m : Model S I O) (k : ℕ)

theorem bd : ∀ n p s, run m k n p s → k ≤ Fintype.card I
  | 0, _, _, h => h.trans (Finset.card_le_univ _)
  | n + 1, _, _, h => bd n _ _ h.2

theorem ep : ∀ n B, win m k n B ↔ ∃ p, ∀ s ∈ B, run m k n p s
  | 0, B => ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  | n + 1, B => by
    simp only [win, ep n, Classical.skolem]
    exact ⟨fun ⟨i, h, f, g⟩ => ⟨(i, f), fun s t => ⟨h s t, g _ _ ⟨s, t, rfl, rfl⟩⟩⟩, fun ⟨p, h⟩ => ⟨p.1, fun s t => (h s t).1, p.2, by rintro _ _ ⟨s, t, rfl, rfl⟩; exact (h s t).2⟩⟩

-- The optimum is Nat.findGreatest over thresholds up to the number of recipients.
theorem OMA.solution : type_of% @OMA.S_mo_193677.main := by
  classical
  exact fun S I O _ _ _ m n B => ⟨(ep m · n B), fun ⟨s, h⟩ z => ⟨_, Nat.findGreatest_le _, Nat.findGreatest_spec (P := (win m · n B)) (Nat.zero_le _) z, fun p => by
    by_contra! H
    exact Nat.not_succ_le_self _ (Nat.le_findGreatest (bd m _ n p s (H s h)) ((ep m _ n B).2 ⟨p, H⟩))⟩⟩
