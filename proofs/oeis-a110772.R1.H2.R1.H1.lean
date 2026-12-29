import OMAReductions.R_oeis_a110772_R1_H2_R1
import Mathlib

section

open OMA.S_oeis_a110772

private lemma step {k c m : ℕ} {L : List ℕ} (hs : state k = some (L, c))
    (h : ∀ x ≤ m, 0 < x ∧ x ∉ L ∧ (concat c x).Prime ↔ x = m) :
    state (k + 1) = some (L ++ [m], concat c m) := by
  have hm := (h m le_rfl).2 rfl
  rw [OMA.R_oeis_a110772_R1.state_succ_of_candidate hs ⟨m, hm⟩,
    (Nat.find_eq_iff _).2 ⟨hm, fun x hx hp => hx.ne ((h x hx.le).1 hp)⟩]

theorem OMA.solution : OMA.R_oeis_a110772_R1_H2_R1.H1 := by
  intro m hm _ _ hav
  obtain ⟨L, c, hs, hn⟩ := hav 3
  rw [step (m := 11) (step (m := 9) (step (m := 3) state.eq_1 ?_) ?_) ?_] at hs
  cases hs
  simp_all
  all_goals
    intro x hx
    interval_cases x <;> norm_num [concat]

end
