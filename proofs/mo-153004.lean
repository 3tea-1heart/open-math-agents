import OMAStatements.S_mo_153004
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Problem: Is Poisson's kernel integrable?
-- Upstream: formal-conjectures statements/mo-153004.lean:0 (declaration OMA.S_mo_153004.main)

open Set MeasureTheory OMA.S_mo_153004
open scoped ENNReal

lemma poisson_deriv (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (green x y) (y / (Real.pi * (x^2 + y^2))) 0 := by
  have h₀ : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hp := (((hasDerivAt_id (0 : ℝ)).const_add y).pow 2).const_add (x ^ 2)
  have hm := (((hasDerivAt_id (0 : ℝ)).const_sub y).pow 2).const_add (x ^ 2)
  have hp' := hp.log (by simpa using h₀)
  have hm' := hm.log (by simpa using h₀)
  unfold green
  convert (hp'.sub hm').div_const (4 * Real.pi) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp [h₀, Real.pi_ne_zero] <;> ring

lemma poisson_slice (a : ℝ) (ha : 0 < a) :
    ENNReal.ofReal (1 / (2 * Real.pi)) ≤
      ∫⁻ b : ℝ, ENNReal.ofReal (a / (Real.pi * (b^2 + a^2))) := by
  calc
    _ = ∫⁻ _ : ℝ in Icc 0 a, ENNReal.ofReal (1 / (2 * Real.pi * a)) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero, ha.ne']
    _ ≤ ∫⁻ b : ℝ in Icc 0 a, ENNReal.ofReal (a / (Real.pi * (b^2 + a^2))) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro b ⟨hb₀, hba⟩
      apply ENNReal.ofReal_le_ofReal
      have hb : b ^ 2 ≤ a ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a + b by positivity)]
      have hd : 0 < Real.pi * (b ^ 2 + a ^ 2) := by positivity
      apply (le_div_iff₀ hd).2
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < 2 * Real.pi * a by positivity)).2
      have h := mul_le_mul_of_nonneg_left hb Real.pi_pos.le
      nlinarith only [h]
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma poisson_infty :
    (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
      ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) = ∞ := by
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2)))) := by
    fun_prop
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
  simp only [setLIntegral_univ]
  apply top_unique
  have hc : ENNReal.ofReal (1 / (2 * Real.pi)) ≠ 0 := by positivity
  calc
    ∞ = ∫⁻ _ : ℝ in Ioi 0, ENNReal.ofReal (1 / (2 * Real.pi)) := by
      rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top hc]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioi (fun a ha => poisson_slice a ha)

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  exact ⟨poisson_deriv, poisson_infty⟩
