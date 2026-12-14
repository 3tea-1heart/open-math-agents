import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1

/-!
# Exponent Monotonicity and Parity Split (`Even t` vs. `Odd t`) for `Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H2`

Since `1 ≤ 2 + Real.log t` for every `t ≥ 1`, the upper bound `(2 + Real.log t) ^ b` is monotone
in `b : ℕ` (`max b₁ b₂`). This splits the unitary-preimage counting step
`Erdos1060.erdos_1060.parts.ii.R1.H2.R1.H2` cleanly by the parity of `t`:
- `H1`: even targets `Even t`;
- `H2`: odd targets `Odd t`.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R1

open scoped ArithmeticFunction.sigma

/-- Unitary-preimage polylog bound on even positive targets `Even t`. -/
def H1 : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, 0 < t → Even t →
    (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t / r) ∧ m ∣ t / r ∧ Odd r ∧ σ 1 r = r * m ^ 2}) →
    (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ)
      ≤ (2 + Real.log t) ^ b)

/-- Unitary-preimage polylog bound on odd positive targets `Odd t`. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, 0 < t → Odd t →
    (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t / r) ∧ m ∣ t / r ∧ Odd r ∧ σ 1 r = r * m ^ 2}) →
    (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ)
      ≤ (2 + Real.log t) ^ b)

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1.H2 := by
  rintro ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
  refine ⟨max b₁ b₂, fun t ht hnt => ?_⟩
  have h1le : (1 : ℝ) ≤ 2 + Real.log (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith [Real.log_nonneg ht1]
  rcases Nat.even_or_odd t with hev | hodd
  · exact le_trans (h₁ t ht hev hnt) (pow_le_pow_right₀ h1le (le_max_left b₁ b₂))
  · exact le_trans (h₂ t ht hodd hnt) (pow_le_pow_right₀ h1le (le_max_right b₁ b₂))

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1_H2_R1
