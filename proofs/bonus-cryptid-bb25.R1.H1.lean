import OMAReductions.R_bonus_cryptid_bb25_R1

/-!
# Proof of `bonus-cryptid-bb25.R1.H1`

The ten-step prefix is a small evaluation, closed by `rfl`. For the stopping criterion, `E` says
that one rule application either stops (`a % 3 ≠ 1` and `b = 0`) or agrees with the total map `w`.
Induction on `t`, over all starting pairs, then gives the result.
-/

open OMA.S_bonus_cryptid_bb25 in
theorem OMA.solution : OMA.R_bonus_cryptid_bb25_R1.H1 :=
  by
  delta OMA.R_bonus_cryptid_bb25_R1.H1
  intro w
  have E : ∀ p, advanceWalk (some p) = if p.1 % 3 ≠ 1 ∧ p.2 = 0 then none else some (w p) :=
    fun ⟨a, b⟩ => by unfold advanceWalk w; aesop
  refine ⟨rfl, fun s t hb ha => ?_⟩
  induction t generalizing s with
  | zero => simp_all
  | succ n ih =>
    rw [Function.iterate_succ_apply, E]
    split_ifs
    exacts [Function.iterate_fixed rfl _, ih _ hb ha]
