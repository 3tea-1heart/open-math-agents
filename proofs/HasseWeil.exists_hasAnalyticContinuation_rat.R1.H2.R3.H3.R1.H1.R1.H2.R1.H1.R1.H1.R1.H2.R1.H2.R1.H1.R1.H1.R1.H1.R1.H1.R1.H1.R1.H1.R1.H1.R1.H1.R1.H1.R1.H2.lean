import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# A faithful cyclotomic coordinate on the kernel of the norm projection

The image of the kernel already contains an element with order at least
the kernel size. Hence the second coordinate is injective on that kernel.
-/

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro X T C _ _ _ _ _ _ π z c n ht hx hs hc x hπ k hz
  have hcard : Nat.card π.ker ≤ orderOf (z c) := by
    have hindex : π.ker.index = Nat.card T := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card T from Nat.card_pos)
    calc
      Nat.card T * Nat.card π.ker = Nat.card X := by
        rw [mul_comm, ← hindex, Subgroup.card_mul_index]
      _ ≤ n * orderOf (z c) := hx
      _ ≤ Nat.card T * orderOf (z c) := Nat.mul_le_mul_right _ ht
  let f := z.comp π.ker.subtype
  let u : π.ker := ⟨c, hc⟩
  let v : π.ker := ⟨x, hπ⟩
  have hsize : Nat.card π.ker ≤ Nat.card f.range := by
    apply hcard.trans
    rw [show orderOf (z c) = orderOf (f.rangeRestrict u) from Subgroup.orderOf_coe (f.rangeRestrict u)]
    exact Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)
  have hi := (f.rangeRestrict_surjective.bijective_of_nat_card_le hsize).injective
  have heq : v = u ^ k := by
    apply hi
    rw [map_pow]
    exact Subtype.ext (by change z x = (z c) ^ k; exact hz)
  exact congrArg π.ker.subtype heq
