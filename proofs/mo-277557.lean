import OMAStatements.S_mo_277557

open OMA.S_mo_277557

namespace OMA_mo_277557_helpers

theorem addClosed_pos_mul (S : Nat → Prop) (hS : AddClosed S) (m k : Nat)
    (hk : 0 < k) (hm : S m) : S (k * m) := by
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ n ih =>
    cases n with
    | zero =>
      rw [Nat.one_mul]
      exact hm
    | succ r =>
      rw [Nat.succ_mul]
      exact hS ((r + 1) * m) m (ih (Nat.succ_pos r)) hm

theorem semiAmple_mul (S : Nat → Prop) (hS : AddClosed S) (hSA : SemiAmple S)
    (k : Nat) (hk : 0 < k) : ∃ m : Nat, 0 < m ∧ S (k * m) := by
  obtain ⟨m, hmpos, hm⟩ := hSA
  exact ⟨m, hmpos, addClosed_pos_mul S hS m k hk hm⟩

end OMA_mo_277557_helpers

theorem OMA.solution : type_of% @OMA.S_mo_277557.main :=
  ⟨OMA_mo_277557_helpers.addClosed_pos_mul,
   OMA_mo_277557_helpers.semiAmple_mul⟩
