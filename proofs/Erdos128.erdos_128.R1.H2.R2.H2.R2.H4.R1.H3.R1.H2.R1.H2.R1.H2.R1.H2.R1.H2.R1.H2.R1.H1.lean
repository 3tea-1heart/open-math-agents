import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum three pointwise bounds over a block. -/

open scoped BigOperators Finset
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ A B T p
  dsimp only
  intro hpair
  let m (U : Finset V) (z : V) := #(U.filter fun x => G.Adj x z)
  have hcard (U : Finset V) (z : V) : m U z ≤ #U :=
    Finset.card_filter_le _ _
  apply le_min
  · calc
      (∑ z ∈ T, m A z * m B z) ≤ ∑ _z ∈ T, (#A * #B - p) :=
        Finset.sum_le_sum (fun z hz => Nat.le_sub_of_add_le (hpair z hz))
      _ = #T * (#A * #B - p) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  · apply le_min
    · rw [Nat.mul_comm #B, Finset.sum_mul]
      exact Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (hcard B z))
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_right _ (hcard A z))
