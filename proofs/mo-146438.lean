import OMAStatements.S_mo_146438

/-!
Proof of `mo-146438`: left-commutativity of natural-number multiplication.
-/

theorem OMA.solution : type_of% @OMA.S_mo_146438.main :=
  fun a b c => Nat.mul_left_comm a b c
