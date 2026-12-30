import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

open Finset Filter
open scoped Topology

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

open OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  let arctanTerm (k j : ℕ) : ℚ := (-1)^j * (1/(k : ℚ))^(2*j+1) / (2*j+1 : ℕ)
  let arctanPartial (k : ℕ) : ℕ → ℚ := Nat.rec 0 (fun j v => v + arctanTerm k j)
  have hreal (k j : ℕ) :
      Rat.cast (K := ℝ) (arctanPartial k j) = ∑ i ∈ Finset.range j,
        (-1)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
    induction j with
    | zero => simp [arctanPartial]
    | succ j ih =>
      change ((arctanPartial k j + arctanTerm k j : ℚ) : ℝ) = _
      rw [Rat.cast_add, ih, Finset.sum_range_succ]
      congr 1; simp [arctanTerm, mul_div_assoc]
  have h5 := ArctanDeepPhase.arctan_series_bounds 5 34 (by decide)
  have h239 := ArctanDeepPhase.arctan_series_bounds 239 11 (by decide)
  rw [← hreal, ← hreal] at h5 h239
  have hlo : (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℚ) / 10^88 ≤
      4 * (4 * arctanPartial 5 68 - arctanPartial 239 23) := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hhi : 4 * (4 * arctanPartial 5 69 - arctanPartial 239 22) ≤
      (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℚ) / 10^88 := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hloR := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hloR hhiR
  have hm := ArctanDeepPhase.machin_identity
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hloR, hhiR, hm]
