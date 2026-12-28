import OMAStatements.S_mo_122035

/-!
Proof of `mo-122035`: multiplicativity of `eulerProduct` over list concatenation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_122035.main := by
  intro xs ys
  induction xs with
  | nil => simp [OMA.S_mo_122035.eulerProduct]
  | cons x xs ih =>
    simp [OMA.S_mo_122035.eulerProduct, ih, Nat.mul_assoc]
