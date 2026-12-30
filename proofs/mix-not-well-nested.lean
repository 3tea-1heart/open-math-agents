import OMAStatements.S_mix_not_well_nested

open OMA.S_mix_not_well_nested

namespace MixProof

theorem countSym_append (s : Sym) (u v : List Sym) :
    countSym s (u ++ v) = countSym s u + countSym s v := by
  induction u with
  | nil => simp [countSym]
  | cons x xs ih => simp only [List.cons_append, countSym, ih, Nat.add_assoc]

theorem length_eq (w : List Sym) :
    w.length = countSym .a w + countSym .b w + countSym .c w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [countSym, ih] <;> omega

end MixProof

open MixProof in
theorem OMA.solution : type_of% @OMA.S_mix_not_well_nested.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    simp only [inMIX, parikhDelta, Prod.mk.injEq]
    omega
  · intro u v hu hv
    simp only [inMIX, countSym_append] at hu hv ⊢
    omega
  · intro w hw
    simp only [inMIX] at hw
    rw [length_eq]
    omega
  · intro u₁ v₁ u₂ v₂ u₃ h
    simp only [inMIX, parikhDelta, countSym_append] at h ⊢
    omega
