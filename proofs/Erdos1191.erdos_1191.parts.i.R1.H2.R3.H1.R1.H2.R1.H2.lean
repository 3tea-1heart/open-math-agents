import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
At rank i put t = 1 + floor of log base two of i. A dyadic cutoff
with exponent m + 2t + 1 + floor of log base two of t suffices to
capture more than 4i points. The offset m absorbs both C and N.
-/

namespace OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2

open OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1 Finset

private lemma square (m : ℕ) (h : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

private lemma scale (C N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 16*C*(m+3) ≤ 2^m := by
  let m := 4 + N + 32*C
  have h : 4 ≤ m := by unfold m; omega
  have hc : 32*C ≤ m := by unfold m; omega
  refine ⟨m, by unfold m; omega, le_trans ?_ (square m h)⟩
  calc
    16*C*(m+3) ≤ 16*C*(m+m) := Nat.mul_le_mul_left _ (by omega)
    _ = 32*C*m := by ring
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hc

private lemma bracket (i : ℕ) (hi : 0 < i) :
    i ≤ 2^(Nat.log 2 i + 1) ∧ 2^(Nat.log 2 i + 1) ≤ 2*i := by
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hi.ne')

end OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2

open OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro A C N _ h
  obtain ⟨m, hm, hm'⟩ := scale C N
  refine ⟨2^m * 8, ?_⟩
  intro i hi
  let t := Nat.log 2 i + 1
  let r := Nat.log 2 t + 1
  let n := m + (t+t) + r
  have ht : 0 < t := Nat.succ_pos _
  have hr : r ≤ t := Nat.log_lt_self 2 ht.ne'
  have hn : n ≤ (m+3)*t := by
    have : m ≤ m*t := Nat.le_mul_of_pos_right m ht
    unfold n
    rw [Nat.add_mul]
    omega
  obtain ⟨hli,hui⟩ := bracket i hi
  obtain ⟨hlt,hut⟩ := bracket t ht
  have he : 2^n = 2^m * (2^t)^2 * 2^r := by
    unfold n
    rw [pow_add, pow_add, pow_add, sq]
  have hlo : C * (4*i)^2 * n ≤ 2^n := by
    calc
      _ ≤ C * (4*i)^2 * ((m+3)*t) := Nat.mul_le_mul_left _ hn
      _ = 16*C*(m+3) * i^2 * t := by ring
      _ ≤ 2^m * (2^t)^2 * 2^r :=
        Nat.mul_le_mul (Nat.mul_le_mul hm' (Nat.pow_le_pow_left hli _)) hlt
      _ = _ := he.symm
  have hhi : 2^n ≤ 2^m * 8 * i^2 * t := by
    calc
      _ = _ := he
      _ ≤ 2^m * (2*i)^2 * (2*t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hui _)) hut
      _ = _ := by ring
  by_contra! hsmall
  have hsub : A ∩ Set.Iic (2^n) ⊆ A ∩ Set.Iic (2^m * 8 * i^2 * t) :=
    Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hhi)
  have hcard := (Set.ncard_le_ncard hsub ((Set.finite_Iic _).inter_of_right A)).trans hsmall
  exact (h n (by unfold n; omega)).not_ge
    ((Nat.mul_le_mul_right n (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hcard 2))).trans hlo)
