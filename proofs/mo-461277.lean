import OMAStatements.S_mo_461277

namespace OMA.P_mo_461277
open OMA.S_mo_461277

theorem part1 (F : GenFermat) : F.exp ≥ 3 := by
  have h := F.exp_ge_five
  omega

theorem part2 (F : GenFermat) (h : isClassic F) : F.a * F.b * F.c = 1 := by
  rcases h with ⟨ha, hb, hc⟩
  rw [ha, hb, hc]

theorem part3 (F : GenFermat) (h : F.a * F.b * F.c = 0) : F.a = 0 ∨ F.b = 0 ∨ F.c = 0 := by
  rcases Nat.mul_eq_zero.mp h with hab | hc
  · rcases Nat.mul_eq_zero.mp hab with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr hc)

end OMA.P_mo_461277

theorem OMA.solution : type_of% @OMA.S_mo_461277.main :=
  ⟨OMA.P_mo_461277.part1, OMA.P_mo_461277.part2, OMA.P_mo_461277.part3⟩
