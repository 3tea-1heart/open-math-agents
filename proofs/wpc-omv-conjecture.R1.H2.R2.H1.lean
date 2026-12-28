import OMAReductions.R_wpc_omv_conjecture_R1_H2_R2

-- Step wpc-omv-conjecture.R1.H2.R2.H1: hypothesis H1 of reduction wpc-omv-conjecture.R1.H2.R2
-- Credit: @chrisneeley

namespace OMA.OmvPhase

open OMA.S_wpc_omv_conjecture

private def Inv {R : ℕ} (w : ℕ) (s : State R) (U : Finset ℕ) : Prop :=
  (∀ i, s.reg i < 2 ^ w) ∧ (∀ x, s.mem x < 2 ^ w) ∧ ∀ x ∉ U, s.mem x = 0

private lemma upd_lt {α : Type} [DecidableEq α] {f : α → ℕ} {m : ℕ} (hm : 0 < m)
    (hf : ∀ i, f i < m) (d : α) (v : ℕ) : ∀ i, Function.update f d (v % m) i < m := by
  intro i
  rw [Function.update_apply]
  split
  · exact Nat.mod_lt _ hm
  · exact hf i

private lemma step_inv (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (v : Option (Fin n → Bool)) (r : ℕ → Bool) (s : State a.numRegs) (U : Finset ℕ)
    (h : Inv w s U) :
    ∃ V : Finset ℕ, V.card ≤ U.card + 1 ∧ Inv w (step a w n M v r s) V := by
  have hm : 0 < 2 ^ w := by positivity
  obtain ⟨hr, hmem, hu⟩ := h
  have keep : ∀ t : State a.numRegs, t.reg = s.reg → t.mem = s.mem →
      ∃ V : Finset ℕ, V.card ≤ U.card + 1 ∧ Inv w t V := by
    intro t e1 e2
    exact ⟨U, Nat.le_succ _, by unfold Inv; rw [e1, e2]; exact ⟨hr, hmem, hu⟩⟩
  have setr : ∀ (t : State a.numRegs) (d : Fin a.numRegs) (x : ℕ),
      t.reg = Function.update s.reg d (x % 2 ^ w) → t.mem = s.mem →
      ∃ V : Finset ℕ, V.card ≤ U.card + 1 ∧ Inv w t V := by
    intro t d x e1 e2
    exact ⟨U, Nat.le_succ _, by unfold Inv; rw [e1, e2]; exact ⟨upd_lt hm hr d x, hmem, hu⟩⟩
  unfold step
  by_cases hh : s.halted = true
  · rw [if_pos hh]
    exact keep _ rfl rfl
  rw [if_neg hh]
  by_cases hpc : s.pc < a.progLen
  · rw [dif_pos hpc]
    generalize a.prog ⟨s.pc, hpc⟩ = ins
    cases ins
    case store addr src =>
      refine ⟨insert (s.reg addr) U, Finset.card_insert_le _ _, hr, upd_lt hm hmem _ _, ?_⟩
      intro x hx
      rw [Finset.mem_insert, not_or] at hx
      show Function.update s.mem (s.reg addr) _ x = 0
      rw [Function.update_of_ne hx.1]
      exact hu x hx.2
    all_goals first
      | exact keep _ rfl rfl
      | exact setr _ _ _ rfl rfl
  · rw [dif_neg hpc]
    exact keep _ rfl rfl

private lemma phase_inv (a : OnlineWordRAM) (w n : ℕ) (M : Matrix (Fin n) (Fin n) Bool)
    (v : Option (Fin n → Bool)) (r : ℕ → Bool) :
    ∀ (b : ℕ) (s : State a.numRegs) (U : Finset ℕ), Inv w s U →
      (runPhase a w n M v r b s).2 ≤ b ∧
      ∃ V : Finset ℕ, V.card + (runPhase a w n M v r b s).2 ≤ U.card + b ∧
        Inv w (runPhase a w n M v r b s).1 V
  | 0, s, U, h => ⟨le_rfl, U, le_rfl, h⟩
  | b + 1, s, U, h => by
    rw [runPhase]
    split
    · exact ⟨le_rfl, U, le_rfl, h⟩
    · obtain ⟨W, hW, hW'⟩ := step_inv a w n M v r s U h
      obtain ⟨hb, V, hV, hV'⟩ := phase_inv a w n M v r b _ W hW'
      exact ⟨Nat.le_succ_of_le hb, V, by omega, hV'⟩

end OMA.OmvPhase

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1_H2_R2.H1 := by
  intro a w n M v r b s U hr hm hu
  obtain ⟨hb, V, hV, hr', hm', hu'⟩ := OMA.OmvPhase.phase_inv a w n M v r b s U ⟨hr, hm, hu⟩
  exact ⟨hb, hr', hm', V, hV, hu'⟩
