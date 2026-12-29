import OMAReductions.R_Erdos68_erdos_68_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1

open Finset

private def corr (j : ℕ) : ℚ :=
  1 / (((j + 2).factorial : ℚ) * ((j + 2).factorial - 1 : ℚ))

private lemma corr_le {m j : ℕ} (hmj : m ≤ j) :
    corr j ≤ 2 / ((m + 2).factorial : ℚ) ^ 2 := by
  unfold corr
  have ha_nat : 2 ≤ (m + 2).factorial := by
    simpa using Nat.factorial_le (show 2 ≤ m + 2 by omega)
  have hab_nat : (m + 2).factorial ≤ (j + 2).factorial :=
    Nat.factorial_le (by omega)
  have ha : (2 : ℚ) ≤ ((m + 2).factorial : ℚ) := by exact_mod_cast ha_nat
  have hab : ((m + 2).factorial : ℚ) ≤ ((j + 2).factorial : ℚ) := by exact_mod_cast hab_nat
  have hden1 : (0 : ℚ) < ((j + 2).factorial : ℚ) * ((j + 2).factorial - 1 : ℚ) := by
    nlinarith
  have hden2 : (0 : ℚ) < ((m + 2).factorial : ℚ) ^ 2 := by
    positivity
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

end OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos68_erdos_68_R1_H1_R1_H2_R1.H1 := by
  intro n m hmn hbound
  change (n + 1 : ℚ) *
      ((n.factorial : ℚ) * (∑ j ∈ Finset.range n,
          OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j) -
        (n.factorial : ℚ) * (∑ j ∈ Finset.range m,
          OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j)) ≤ 1
  have hsplit :
      (∑ j ∈ Finset.range n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j) -
        (∑ j ∈ Finset.range m, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j) =
      ∑ j ∈ Finset.Ico m n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j := by
    have h := Finset.sum_range_add_sum_Ico
      OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr hmn.le
    linarith
  have hlhs :
      (n + 1 : ℚ) *
        ((n.factorial : ℚ) * (∑ j ∈ Finset.range n,
            OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j) -
          (n.factorial : ℚ) * (∑ j ∈ Finset.range m,
            OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j)) =
      ((n + 1).factorial : ℚ) *
        ∑ j ∈ Finset.Ico m n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j := by
    rw [← mul_sub, hsplit, ← mul_assoc, Nat.factorial_succ]
    push_cast
    ring
  rw [hlhs]
  have hsum :
      ∑ j ∈ Finset.Ico m n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j ≤
        (n : ℚ) * (2 / ((m + 2).factorial : ℚ) ^ 2) := by
    calc
      ∑ j ∈ Finset.Ico m n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j
          ≤ ∑ _j ∈ Finset.Ico m n, (2 / ((m + 2).factorial : ℚ) ^ 2) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            exact OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr_le (Finset.mem_Ico.mp hj).1
      _ = ((n - m : ℕ) : ℚ) * (2 / ((m + 2).factorial : ℚ) ^ 2) := by
            simp
      _ ≤ (n : ℚ) * (2 / ((m + 2).factorial : ℚ) ^ 2) := by
            have hle : ((n - m : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.sub_le n m
            exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hbound_q :
      (2 : ℚ) * (n : ℚ) * ((n + 1).factorial : ℚ) ≤ ((m + 2).factorial : ℚ) ^ 2 := by
    exact_mod_cast hbound
  have hden : (0 : ℚ) < ((m + 2).factorial : ℚ) ^ 2 := by positivity
  calc
    ((n + 1).factorial : ℚ) *
        ∑ j ∈ Finset.Ico m n, OMA.P_Erdos68_erdos_68_R1_H1_R1_H2_R1_H1.corr j
        ≤ ((n + 1).factorial : ℚ) * ((n : ℚ) * (2 / ((m + 2).factorial : ℚ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((2 : ℚ) * (n : ℚ) * ((n + 1).factorial : ℚ)) / ((m + 2).factorial : ℚ) ^ 2 := by
          ring
    _ ≤ 1 := (div_le_one hden).mpr hbound_q
