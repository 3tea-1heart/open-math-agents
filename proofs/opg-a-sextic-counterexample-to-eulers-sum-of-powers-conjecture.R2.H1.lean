import OMAReductions.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R2
import Mathlib

theorem OMA.solution : OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R2.H1 := by
  intro x₁ x₂ x₃ x₄ x₅ hx₁ hx₂ hx₃ hx₄ hx₅
  have hd₁ : 0 < x₁.den := x₁.den_pos
  have hd₂ : 0 < x₂.den := x₂.den_pos
  have hd₃ : 0 < x₃.den := x₃.den_pos
  have hd₄ : 0 < x₄.den := x₄.den_pos
  have hd₅ : 0 < x₅.den := x₅.den_pos
  have hna : ∀ {x : ℚ}, 0 < x → 0 < x.num.natAbs := fun hx =>
    Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr hx))
  have hn₁ : 0 < x₁.num.natAbs := hna hx₁
  have hn₂ : 0 < x₂.num.natAbs := hna hx₂
  have hn₃ : 0 < x₃.num.natAbs := hna hx₃
  have hn₄ : 0 < x₄.num.natAbs := hna hx₄
  have hn₅ : 0 < x₅.num.natAbs := hna hx₅
  have hdiv : ∀ {x : ℚ} {m f : ℕ}, 0 < x → 0 < m → f = x.den * m →
      ((x.num.natAbs * m : ℕ) : ℚ) / (f : ℚ) = x := by
    intro x m f hx hm hf
    subst hf
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
    have hnum : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
      calc (x.num.natAbs : ℚ)
          = ((x.num.natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
        _ = (x.num : ℚ) := by rw [Int.natAbs_of_nonneg (le_of_lt (Rat.num_pos.mpr hx))]
    push_cast
    rw [hnum, mul_div_mul_right _ _ hm0, Rat.num_div_den]
  let f : ℕ := x₁.den * x₂.den * x₃.den * x₄.den * x₅.den
  refine ⟨x₁.num.natAbs * (x₂.den * x₃.den * x₄.den * x₅.den),
    x₂.num.natAbs * (x₁.den * x₃.den * x₄.den * x₅.den),
    x₃.num.natAbs * (x₁.den * x₂.den * x₄.den * x₅.den),
    x₄.num.natAbs * (x₁.den * x₂.den * x₃.den * x₅.den),
    x₅.num.natAbs * (x₁.den * x₂.den * x₃.den * x₄.den),
    f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · exact hdiv hx₁ (by positivity) (by dsimp [f]; ring)
  · exact hdiv hx₂ (by positivity) (by dsimp [f]; ring)
  · exact hdiv hx₃ (by positivity) (by dsimp [f]; ring)
  · exact hdiv hx₄ (by positivity) (by dsimp [f]; ring)
  · exact hdiv hx₅ (by positivity) (by dsimp [f]; ring)
