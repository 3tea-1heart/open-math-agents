import OMAStatements.S_mo_263693

namespace OMA.P_mo_263693
open OMA.S_mo_263693

theorem part1 (A B : ShiftCat) (F : MirrorEquiv A B) (x : A.Obj) :
    F.toFun (A.unshift x) = B.unshift (F.toFun x) := by
  have h := F.map_shift (A.unshift x)
  rw [A.shift_unshift] at h
  have h2 := congrArg B.unshift h
  rw [B.unshift_shift] at h2
  exact h2.symm

theorem part2 (A B : ShiftCat) (F : MirrorEquiv A B) (y : B.Obj) :
    F.invFun (B.shift y) = A.shift (F.invFun y) := by
  have h := F.map_shift (F.invFun y)
  rw [F.right_inv] at h
  have h2 := congrArg F.invFun h
  rw [F.left_inv] at h2
  exact h2.symm

theorem part3 (A B : ShiftCat) (F : MirrorEquiv A B) (x₁ x₂ : A.Obj)
    (h : F.toFun x₁ = F.toFun x₂) : x₁ = x₂ := by
  have h2 := congrArg F.invFun h
  rw [F.left_inv, F.left_inv] at h2
  exact h2

end OMA.P_mo_263693

theorem OMA.solution : type_of% @OMA.S_mo_263693.main :=
  ⟨OMA.P_mo_263693.part1, OMA.P_mo_263693.part2, OMA.P_mo_263693.part3⟩
