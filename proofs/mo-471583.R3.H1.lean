import OMAReductions.R_mo_471583_R3

-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/feaf3d580e89cb5886a794424c88b1393f6ea95e
-- Credit: OpenAI, @laurilehtinen (Lean 4.33.1 port), Apache-2.0
-- 此版本改用乘积假设和双重间隙条件，并重新划分各步的依赖和结论。

open OAI.NumberTheory.ABC.Rational
open OMA.S_mo_471583 (IsABCTriple radical)
open Real (log)

theorem OMA.solution : OMA.R_mo_471583_R3.H1 := by
  intro prod η hη
  obtain ⟨K, hk, bound⟩ := prod (η / 3) (by positivity)
  let M := max (log 2) (log K + 2 * log 2)
  refine ⟨2 * M / η, ?_⟩
  intro t ht hR
  have hsize : 2 * M ≤ t.H * η := (div_le_iff₀ hη).mp ht
  have h₁ : log 2 ≤ M := le_max_left _ _
  have h₂ : log K + 2 * log 2 ≤ M := le_max_right _ _
  have hb : t.H ≤ log t.b + log 2 := by
    have h : t.c ≤ t.b * 2 := by rw [← t.add, mul_two]; gcongr; exact t.ab
    rw [← Real.log_mul (Nat.cast_ne_zero.mpr t.bpos.ne') (by norm_num)]
    exact Real.log_le_log (Nat.cast_pos.mpr t.cpos) (by exact_mod_cast h)
  have habc : IsABCTriple t.a t.b t.c := by
    refine ⟨t.apos, t.bpos, t.cpos, t.add, t.cop, ?_, ?_⟩
    · rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
    · rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  have ha' : (0 : ℝ) < t.a := Nat.cast_pos.mpr t.apos
  have hb' : (0 : ℝ) < t.b := Nat.cast_pos.mpr t.bpos
  have hc' : (0 : ℝ) < t.c := Nat.cast_pos.mpr t.cpos
  have hr' : (0 : ℝ) < radical (t.a * t.b * t.c) :=
    Nat.cast_pos.mpr (Probes.radical_pos _)
  have hprod := bound t.a t.b t.c habc
  rw [Nat.cast_mul, Nat.cast_mul] at hprod
  have hl := Real.log_lt_log (mul_pos (mul_pos ha' hb') hc') hprod
  rw [Real.log_mul (mul_pos ha' hb').ne' hc'.ne', Real.log_mul ha'.ne' hb'.ne',
    Real.log_mul hk.ne' (Real.rpow_pos_of_pos hr' _).ne', Real.log_rpow hr'] at hl
  change log t.a + log t.b + t.H < log K + 3 * (1 + η / 3) * t.R at hl
  have hgap := mul_pos hη t.H_pos
  have hmul : η * t.R ≤ η * t.H :=
    mul_le_mul_of_nonneg_left (by linarith only [hgap, hR]) hη.le
  apply max_le
  · linarith only [hR, hb, hsize, h₁]
  · linarith only [hR, hb, hsize, h₂, hl, hmul, hgap]
