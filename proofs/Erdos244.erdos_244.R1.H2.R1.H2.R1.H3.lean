import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H3

open OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
open Finset Real Filter
open scoped Classical

noncomputable def collision (a b : ℕ) : ℝ := if a = b then 1 else 0

theorem log_bounds : H3 := by
  intro C hC
  have hC0 : 0 < C := by linarith
  have hlogC := log_pos hC
  have hlog2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hC).eventually_ge_atTop (1 / (C - 1)))
  have hsep : ∀ i j : ℕ, i < j → L < j → ⌊C ^ i⌋₊ < ⌊C ^ j⌋₊ := by
    intro i j hij hLj
    have hgrow : 1 ≤ C ^ (j - 1) * (C - 1) :=
      (div_le_iff₀ (by linarith : 0 < C - 1)).mp (hL _ (by omega))
    have hnext : C ^ j = C ^ (j - 1) * C := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hmono : C ^ i ≤ C ^ (j - 1) := pow_le_pow_right₀ hC.le (by omega)
    have hfloor : (⌊C ^ i⌋₊ : ℝ) ≤ C ^ i := Nat.floor_le (by positivity)
    have hstep : ⌊C ^ i⌋₊ + 1 ≤ ⌊C ^ j⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  let Q : ℝ := 1 / log C + 1 / log 2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let E : ℝ := ((L : ℝ) + 2) * Q
  refine ⟨E, by dsimp [E]; positivity, 2, le_rfl, ?_⟩
  intro N hN
  let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < log (N : ℝ) := hlog2.trans_le (log_le_log (by norm_num) hn)
  let K := ⌊log (N : ℝ) / log C⌋₊ + 1
  have hIK : I ⊆ range K := by
    intro k hk
    have hsmall := (mem_filter.mp hk).2
    have hfloor : ⌊C ^ k⌋₊ < N := by omega
    have hpow : C ^ k < (N : ℝ) := Nat.lt_of_floor_lt hfloor
    have hlogpow := log_le_log (pow_pos hC0 k) hpow.le
    rw [log_pow] at hlogpow
    have hkfloor : k ≤ ⌊log (N : ℝ) / log C⌋₊ :=
      Nat.le_floor ((le_div_iff₀ hlogC).mpr hlogpow)
    exact mem_range.mpr (by dsimp [K]; omega)
  have hK : (K : ℝ) ≤ Q * log N := by
    have hfloor : (⌊log (N : ℝ) / log C⌋₊ : ℝ) ≤ log N / log C :=
      Nat.floor_le (by positivity)
    have htwo : 1 ≤ 1 / log 2 * log (N : ℝ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2, one_mul]
      exact log_le_log (by norm_num) hn
    dsimp [Q, K]
    push_cast
    linarith only [hfloor, htwo, show
      (1 / log C + 1 / log 2) * log N = log N / log C + 1 / log 2 * log N by ring]
  have hcard : (I.card : ℝ) ≤ K := by
    exact_mod_cast (show I.card ≤ K from (card_le_card hIK).trans_eq (card_range _))
  have hrow (i : ℕ) : (∑ j ∈ I, collision ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) ≤ (L : ℝ) + 2 := by
    have hsub : (I.filter fun j => ⌊C ^ i⌋₊ = ⌊C ^ j⌋₊) ⊆ insert i (range (L + 1)) := by
      intro j hj
      have he := (mem_filter.mp hj).2
      by_cases h : j ≤ L
      · exact mem_insert_of_mem (mem_range.mpr (by omega))
      · have hij : j = i := by
          rcases lt_trichotomy i j with hlt | heq | hgt
          · exact (ne_of_lt (hsep i j hlt (by omega)) he).elim
          · exact heq.symm
          · exact (ne_of_lt (hsep j i hgt (by omega)) he.symm).elim
        simp [hij]
    have hbound : (I.filter fun j => ⌊C ^ i⌋₊ = ⌊C ^ j⌋₊).card ≤ L + 2 := by
      apply (card_le_card hsub).trans
      simpa [card_range, Nat.add_assoc] using (card_insert_le i (range (L + 1)))
    simp only [collision, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hbound
  refine ⟨K, hIK, hK.trans ?_, ?_⟩
  · dsimp [E]
    have hlarge : (1 : ℝ) ≤ L + 2 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    calc
      _ ≤ ((L : ℝ) + 2) * (Q * log N) :=
        le_mul_of_one_le_left (by positivity) hlarge
      _ = _ := by ring
  · calc
      _ ≤ ∑ _i ∈ I, ((L : ℝ) + 2) := sum_le_sum fun i _ => hrow i
      _ = (I.card : ℝ) * ((L : ℝ) + 2) := by simp [mul_add]
      _ ≤ (Q * log N) * ((L : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right (hcard.trans hK) (by positivity)
      _ = _ := by dsimp [E]; ring

end OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos244_erdos_244_R1_H2_R1_H2_R1_H3.log_bounds
