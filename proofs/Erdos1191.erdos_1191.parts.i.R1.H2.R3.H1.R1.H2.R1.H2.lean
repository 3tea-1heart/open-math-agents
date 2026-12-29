import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1

-- Proof Erdos1191.erdos_1191.parts.i.R1.H2.R3.H1.R1.H2.R1.H2:
-- Let M = max N (256 * C + 16) and K = 2 ^ M. For every i ≥ 1, let
-- T = K * i^2 * (Nat.log 2 i + 1) and m = Nat.log 2 T. Then N ≤ m, 2^m ≤ T,
-- and 16 * C * i^2 * m ≤ 2^m (since m ≤ M + 3 * (Nat.log 2 i + 1) and 256 * C * M ≤ 2^M).
-- The dyadic hypothesis at m yields 4 * i < |A ∩ Iic (2^m)| ≤ |A ∩ Iic T|.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2

private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left hstep _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma log_bound {C i N : ℕ} (hC : 0 < C) (hi : 0 < i) :
    let M := max N (256 * C + 16)
    let K := 2 ^ M
    let T := K * i ^ 2 * (Nat.log 2 i + 1)
    let m := Nat.log 2 T
    N ≤ m ∧ 2 ^ m ≤ T ∧ 16 * C * i ^ 2 * m ≤ 2 ^ m := by
  intro M K T m
  have hM_N : N ≤ M := le_max_left _ _
  have hM_C : 256 * C + 16 ≤ M := le_max_right _ _
  have hM_4 : 4 ≤ M := by omega
  have hli1 : 1 ≤ Nat.log 2 i + 1 := Nat.succ_pos _
  have hT_ge_K : K ≤ T := by
    calc K = K * 1 * 1 := by ring
      _ ≤ K * i ^ 2 * (Nat.log 2 i + 1) := by
          gcongr
          exact Nat.one_le_pow 2 i hi
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity : 0 < K) hT_ge_K
  have hm_ge_N : N ≤ m := Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_right (by decide : 0 < 2) hM_N).trans hT_ge_K)
  have h2m_le : 2 ^ m ≤ T := Nat.pow_log_le_self 2 hT_pos.ne'
  have hT_lt : T < 2 * 2 ^ m := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
    rwa [pow_succ'] at this
  have hi_lt : i < 2 ^ (Nat.log 2 i + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) i
  have hli_le : Nat.log 2 i + 1 ≤ 2 ^ (Nat.log 2 i + 1) := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hT_ub : T < 2 ^ (M + 3 * (Nat.log 2 i + 1)) := by
    have h1 : i ^ 2 < (2 ^ (Nat.log 2 i + 1)) ^ 2 := Nat.pow_lt_pow_left hi_lt (by decide)
    have h2 : i ^ 2 * (Nat.log 2 i + 1) < (2 ^ (Nat.log 2 i + 1)) ^ 2 * 2 ^ (Nat.log 2 i + 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hli_le) (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
    calc T = 2 ^ M * (i ^ 2 * (Nat.log 2 i + 1)) := by ring
      _ < 2 ^ M * ((2 ^ (Nat.log 2 i + 1)) ^ 2 * 2 ^ (Nat.log 2 i + 1)) :=
          Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 2 ^ (M + 3 * (Nat.log 2 i + 1)) := by
          rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hm_le : m ≤ M + 3 * (Nat.log 2 i + 1) := (Nat.log_lt_of_lt_pow hT_pos.ne' hT_ub).le
  have h32 : 32 * C * m ≤ K * (Nat.log 2 i + 1) := by
    have hsq : M ^ 2 ≤ K := sq_le_two_pow M hM_4
    have hcm : 32 * C * (M + 3) ≤ M ^ 2 := by nlinarith
    calc 32 * C * m
        ≤ 32 * C * (M + 3 * (Nat.log 2 i + 1)) := Nat.mul_le_mul_left _ hm_le
      _ ≤ 32 * C * ((M + 3) * (Nat.log 2 i + 1)) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = 32 * C * (M + 3) * (Nat.log 2 i + 1) := by ring
      _ ≤ M ^ 2 * (Nat.log 2 i + 1) := Nat.mul_le_mul_right _ hcm
      _ ≤ K * (Nat.log 2 i + 1) := Nat.mul_le_mul_right _ hsq
  have hmain : 16 * C * i ^ 2 * m ≤ 2 ^ m := by
    have h1 : 32 * C * i ^ 2 * m ≤ T := by
      calc 32 * C * i ^ 2 * m = i ^ 2 * (32 * C * m) := by ring
        _ ≤ i ^ 2 * (K * (Nat.log 2 i + 1)) := Nat.mul_le_mul_left _ h32
        _ = T := by ring
    nlinarith
  exact ⟨hm_ge_N, h2m_le, hmain⟩

end OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2

open Set OMA.P_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro A C N hC hdyad
  let M := max N (256 * C + 16)
  let K := 2 ^ M
  refine ⟨K, fun i hi => ?_⟩
  let T := K * i ^ 2 * (Nat.log 2 i + 1)
  let m := Nat.log 2 T
  obtain ⟨hm_N, h2m_T, hbound⟩ := log_bound (C := C) (i := i) (N := N) hC hi
  have hlt := hdyad m hm_N
  have hcmp : C * (4 * i) ^ 2 * m < C * (A ∩ Iic (2 ^ m)).ncard ^ 2 * m := by
    have : C * (4 * i) ^ 2 * m = 16 * C * i ^ 2 * m := by ring
    rw [this]
    exact lt_of_le_of_lt hbound hlt
  have hsq : (4 * i) ^ 2 < (A ∩ Iic (2 ^ m)).ncard ^ 2 := by
    have h1 : C * (4 * i) ^ 2 < C * (A ∩ Iic (2 ^ m)).ncard ^ 2 :=
      Nat.lt_of_mul_lt_mul_right hcmp
    exact Nat.lt_of_mul_lt_mul_left h1
  have h4i : 4 * i < (A ∩ Iic (2 ^ m)).ncard := by nlinarith
  have hmono : (A ∩ Iic (2 ^ m)).ncard ≤ (A ∩ Iic T).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Iic_subset_Iic.mpr h2m_T))
      ((Set.finite_Iic T).subset Set.inter_subset_right)
  exact lt_of_lt_of_le h4i hmono
