import OMAReductions.R_erdos_589_R1

/-!
# Lower/Upper Decoupling and Unit-Fraction Exponent Discretization for Erdős Problem 589 (`R1.H2`)

Unconditionally proves monotonicity of `O(n ^ (5/6 + ε))` in `ε > 0`, discretizing arbitrary
`ε > 0` to unit fractions `ε = 1 / (k + 1)` (`k : ℕ`), and decouples `erdos-589.R1.H2` into:
- `H1`: the lower bound `∃ c > 0, ∀ᶠ n, c * √n * log n ≤ g(n)`;
- `H2`: the discretized power upper bound `∀ k : ℕ, g(n) =O[atTop] n ^ (5/6 + 1 / (k + 1))`.
-/

open OMA.S_erdos_589 Filter Asymptotics

namespace OMA.R_erdos_589_R1_H2_R2

private lemma rpow_isBigO_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun n : ℕ => (n : ℝ) ^ a) =O[atTop] (fun n : ℕ => (n : ℝ) ^ b) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn0 a),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 b), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hab

/-- Komlós–Pintz–Szemerédi-type lower bound `c * √n * log n ≤ g(n)`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * Real.sqrt n * Real.log n ≤ (g n : ℝ)

/-- Unit-fraction discretized power upper bound `g(n) = O(n ^ (5/6 + 1/(k+1)))`. -/
def H2 : Prop :=
  ∀ k : ℕ,
    (fun n : ℕ => (g n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 6 + 1 / ((k : ℝ) + 1)))

theorem main : H1 → H2 → OMA.R_erdos_589_R1.H2 := by
  intro h1 h2
  refine ⟨h1, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : 1 / ((k : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ hkpos]
    have h1' : 1 < (k : ℝ) * ε := by
      rwa [div_lt_iff₀ hε] at hk
    nlinarith
  exact (h2 k).trans (rpow_isBigO_of_le (by linarith))

end OMA.R_erdos_589_R1_H2_R2
