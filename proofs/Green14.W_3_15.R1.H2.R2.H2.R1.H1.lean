import OMAReductions.R_Green14_W_3_15_R1_H2_R2_H2_R1

/-!
# Proof of Green14.W_3_15.R1.H2.R2.H2.R1.H1

Proves vacuity: the 14 blocks `{15*i, 15*i + 1, ..., 15*i + 14}` for
`i in Fin 14` are pairwise disjoint 15-term arithmetic progressions with
`d = 1` and `a + 14 * d <= 209 <= 217`. Since `S` must contain at least one
element from each block, choosing one per block gives an injection
`Fin 14 -> S`, so `14 <= S.card`, contradicting `S.card <= 10`.
-/

namespace OMA.P_Green14_W_3_15_R1_H2_R2_H2_R1_H1

theorem main : OMA.R_Green14_W_3_15_R1_H2_R2_H2_R1.H1 := by
  intro S hle _ _ _ hhit _ _ _ _
  exfalso
  have hblk : ∀ i : Fin 14, ∃ t : Fin 15, 15 * i.val + t.val ∈ S := by
    intro i
    obtain ⟨t, ht⟩ := hhit (15 * i.val) 1 (by omega) (by have := i.isLt; omega)
    exact ⟨t, by simpa using ht⟩
  choose t ht using hblk
  let f : Fin 14 → S := fun i => ⟨15 * i.val + (t i).val, ht i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hv : 15 * i.val + (t i).val = 15 * j.val + (t j).val := congrArg Subtype.val hij
    have hi := (t i).isLt
    have hj := (t j).isLt
    exact Fin.ext (by omega)
  have hcard : 14 ≤ S.card := by
    have h := Fintype.card_le_of_injective f hinj
    simpa [Fintype.card_coe] using h
  omega

end OMA.P_Green14_W_3_15_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R2_H2_R1.H1 :=
  OMA.P_Green14_W_3_15_R1_H2_R2_H2_R1_H1.main
