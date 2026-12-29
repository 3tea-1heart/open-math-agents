import OMAStatements.S_mo_162186

import Mathlib
open OMA.S_mo_162186 RegularExpression

lemma clause : ∀ {n} (c : Fin n → Bool), regexNodes (clauseRegex c) ≤ 4 * n + 1 ∧
    ∀ w, w ∈ (clauseRegex c).matches' ↔ ∃ a, w = .ofFn a ∧ ∀ i, c i = true → a i = true
  | 0, c => by simp [clauseRegex, regexNodes, ← one_def]
  | n+1, c => by
    have e (a w) : a ∈ ({w} : Language Bool) ↔ a = w := .rfl
    have := clause fun i => c i.succ
    cases d : c 0 <;> simp [clauseRegex, symbolRegex, regexNodes, d, ← plus_def, ← comp_def, this, Language.mem_mul, Language.mem_add, Fin.exists_fin_succ_pi, Fin.forall_fin_succ, List.ofFn_succ, e]
    <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n l
  induction l with
  | nil => simp [dnfRegex, regexNodes, ← zero_def]
  | cons c l h =>
    have := clause c
    simp [dnfRegex, regexNodes, ← plus_def, this, Language.mem_add, ExistsUnique] at h ⊢
    grind [List.ofFn_injective, Function.Injective]
