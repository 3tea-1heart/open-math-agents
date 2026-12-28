import OMAStatements.S_mo_57093

open OMA.S_mo_57093

namespace OMA_mo_57093_helpers

theorem one_in_cent (G : Type) (grp : Grp G) (z : G) : InCent grp z grp.one := by
  unfold InCent
  rw [grp.one_mul, grp.mul_one]

theorem self_in_cent (G : Type) (grp : Grp G) (z : G) : InCent grp z z := rfl

theorem mul_in_cent (G : Type) (grp : Grp G) (z a b : G)
    (ha : InCent grp z a) (hb : InCent grp z b) : InCent grp z (grp.mul a b) := by
  unfold InCent at ha hb ⊢
  rw [grp.mul_assoc, hb, ← grp.mul_assoc, ha, grp.mul_assoc]

theorem extOrder_eq (n ordH : Nat) : extOrder n ordH = 2 * (2 ^ n * ordH) := by
  unfold extOrder
  rw [Nat.add_comm 1 n, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]

end OMA_mo_57093_helpers

theorem OMA.solution : type_of% @OMA.S_mo_57093.main :=
  ⟨OMA_mo_57093_helpers.one_in_cent,
   OMA_mo_57093_helpers.self_in_cent,
   OMA_mo_57093_helpers.mul_in_cent,
   OMA_mo_57093_helpers.extOrder_eq⟩
