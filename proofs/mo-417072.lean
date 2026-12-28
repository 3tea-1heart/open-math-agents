import OMAStatements.S_mo_417072

open OMA.S_mo_417072

namespace OMA_mo_417072_helpers

theorem desc_le (G : Type) (g : Grp G) (F : DescNormalFilt g) (n m : Nat)
    (hnm : n ≤ m) (x : G) (hx : F.step m x) : F.step n x := by
  induction hnm with
  | refl => exact hx
  | step _ ih => exact ih (F.desc _ x hx)

theorem inter_normal (G : Type) (g : Grp G) (F : DescNormalFilt g) :
    IsNormalSubgroup g (fun x => ∀ n, F.step n x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n; exact (F.is_normal n).1
  · intro a b ha hb n; exact (F.is_normal n).2.1 a b (ha n) (hb n)
  · intro a ha n; exact (F.is_normal n).2.2.1 a (ha n)
  · intro x a ha n; exact (F.is_normal n).2.2.2 x a (ha n)

end OMA_mo_417072_helpers

theorem OMA.solution : type_of% @OMA.S_mo_417072.main :=
  ⟨OMA_mo_417072_helpers.desc_le,
   OMA_mo_417072_helpers.inter_normal⟩
