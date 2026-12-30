import OMAStatements.S_oeis_a144264

/-!
# Exclusion of `k = 0`, Certified Run `k ∈ {1, 2}`, and Unboundedness Reduction for oeis-a144264

Evaluates `a014085 0 = 0` and `a014085 1 = a014085 2 = a014085 3 = 2`, ruling out `k = 0`,
certifying `1 ∈ a144264Set` and `2 ∈ a144264Set`, and reducing `a144264Set.Infinite` strictly
to set-free unboundedness `∀ M ≥ 2, ∃ k > M, a014085 k = a014085 (k + 1)`.
-/

namespace OMA.R_oeis_a144264_R1

open OMA.S_oeis_a144264

/-- Exclusion `0 ∉ a144264Set`, certified witnesses `1, 2 ∈ a144264Set`, and unboundedness reduction. -/
def H1 : Prop :=
  (0 ∉ a144264Set ∧ 1 ∈ a144264Set ∧ 2 ∈ a144264Set) ∧
  ((∀ M : ℕ, 2 ≤ M → ∃ k : ℕ, M < k ∧ a014085 k = a014085 (k + 1)) → a144264Set.Infinite)

/-- Existence of arbitrarily large `k > 2` with `a014085 k = a014085 (k + 1)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ k : ℕ, M < k ∧ a014085 k = a014085 (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144264.main := by
  rintro ⟨_, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a144264_R1
