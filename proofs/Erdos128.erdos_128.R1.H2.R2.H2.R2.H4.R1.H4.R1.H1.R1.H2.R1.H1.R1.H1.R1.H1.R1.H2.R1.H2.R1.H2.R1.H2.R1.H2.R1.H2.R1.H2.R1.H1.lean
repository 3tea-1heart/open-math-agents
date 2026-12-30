import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! At the larger mass, the fractional contribution either increases or
starts from a full subset that already passes the cut bound. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α h H m q hh hq whole frac I k hk hm hlo hhi
  have he : 0 ≤ ∑ i ∈ I,q i k := Finset.sum_nonneg (fun i _ => hq i k)
  have addNonneg : 0 ≤ 2*(H-∑ j ∈ I,m j)*(∑ i ∈ I,q i k) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hlo)) he
  by_cases hs : (∑ j ∈ I,m j) ≤ h
  · have hf := frac I k hk hm hs (hh.trans hhi)
    have hd : 0 ≤ 2*(H-h)*(∑ i ∈ I,q i k) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh)) he
    linarith only [hf, hd]
  · have hf := whole I (le_of_lt (lt_of_not_ge hs))
    have prod := mul_lt_mul_of_pos_left hf hm
    linarith only [prod, addNonneg]
