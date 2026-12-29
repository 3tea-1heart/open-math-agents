import OMAStatements.S_helium_natural_occupation_numbers_never_zero

-- Reduction of helium-natural-occupation-numbers-never-zero
-- Credit: @PythonProgrammer77

namespace OMA.R_helium_natural_occupation_numbers_never_zero_R1

open MeasureTheory OMA.S_helium_natural_occupation_numbers_never_zero

/-- Angular step. The nonconstant spherical harmonics vanish. -/
def H1 : Prop :=
  ∀ ψ : (Fin 2 → E3) → ℂ, IsGroundState ψ → ∀ f : E3 → ℂ, MemLp f 2 →
    (∀ᵐ x, ∫ y, ψ ![x, y] * f y = 0) →
    ∃ g : ℝ → ℂ, Measurable g ∧ f =ᵐ[volume] fun y => g ‖y‖

/-- Excited hydrogen tests. Row n gives the coefficients in increasing degree
of a radial polynomial with the first and third coefficient constraints from
the radial Coulomb equation. Row one can be zero. -/
def H2 : Prop :=
  ∀ ψ : (Fin 2 → E3) → ℂ, IsGroundState ψ →
    ∃ c : ℕ → ℕ → ℂ, c 0 0 ≠ 0 ∧ (∀ n, 2 ≤ n → c n (n + 1) ≠ 0) ∧
      (∀ n, c n 1 = -c n 0 ∧ c n 2 = -3 * c n 3) ∧
      ∀ f : E3 → ℂ, MemLp f 2 → (∀ᵐ x, ∫ y, ψ ![x, y] * f y = 0) →
      ∀ n, ∑ j ∈ Finset.range (n + 2), c n j *
        (∫ y, f y * (Real.exp (-‖y‖) : ℂ) * (‖y‖ : ℂ) ^ j) = 0

/-- Moment uniqueness for any radial square-integrable function. -/
def H3 : Prop :=
  ∀ f : E3 → ℂ, MemLp f 2 → (∃ g : ℝ → ℂ, Measurable g ∧ f =ᵐ[volume] fun y => g ‖y‖) →
    (∀ k : ℕ, (∫ y, f y * (Real.exp (-‖y‖) : ℂ) * (‖y‖ : ℂ) ^ (k + 4)) = 0) →
    f =ᵐ[volume] 0

lemma moment_tail (c : ℕ → ℕ → ℂ) (M : ℕ → ℂ)
    (h0 : c 0 0 ≠ 0) (htop : ∀ n, 2 ≤ n → c n (n + 1) ≠ 0)
    (hc : ∀ n, c n 1 = -c n 0 ∧ c n 2 = -3 * c n 3)
    (ht : ∀ n, ∑ j ∈ Finset.range (n + 2), c n j * M j = 0) :
    ∀ k, M (k + 4) = 0 := by
  have first : M 0 - M 1 = 0 := by
    apply (mul_eq_zero.mp (show c 0 0 * (M 0 - M 1) = 0 from ?_)).resolve_left h0
    have h := ht 0
    norm_num [Finset.sum_range_succ, (hc 0).1] at h
    rw [mul_sub]
    linear_combination h
  have third : M 3 - 3 * M 2 = 0 := by
    apply (mul_eq_zero.mp (show c 2 3 * (M 3 - 3 * M 2) = 0 from ?_)).resolve_left
      (htop 2 le_rfl)
    have h := ht 2
    norm_num [Finset.sum_range_succ, (hc 2).1, (hc 2).2] at h
    linear_combination h - c 2 0 * first
  have low (n : ℕ) : ∑ j ∈ Finset.range 4, c n j * M j = 0 := by
    norm_num [Finset.sum_range_succ, (hc n).1, (hc n).2]
    linear_combination c n 0 * first + c n 3 * third
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have h := ht (k + 3)
    rw [show k + 3 + 2 = (k + 4) + 1 by omega, Finset.sum_range_succ,
        show k + 4 = 4 + k by omega, Finset.sum_range_add, low] at h
    have mid : ∑ i ∈ Finset.range k, c (k + 3) (4 + i) * M (4 + i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Nat.add_comm 4 i, ih i (Finset.mem_range.mp hi), mul_zero]
    rw [mid, zero_add, zero_add, Nat.add_comm 4 k] at h
    exact (mul_eq_zero.mp h).resolve_left (htop (k + 3) (by omega))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_helium_natural_occupation_numbers_never_zero.main := by
  intro h1 h2 h3 ψ hψ f hf h
  obtain ⟨c, h0, htop, hc, ht⟩ := h2 ψ hψ
  exact h3 f hf (h1 ψ hψ f hf h) (moment_tail c
    (fun j => ∫ y, f y * (Real.exp (-‖y‖) : ℂ) * (‖y‖ : ℂ) ^ j)
    h0 htop hc (ht f hf h))

end OMA.R_helium_natural_occupation_numbers_never_zero_R1
