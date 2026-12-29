import OMAReductions.R_wp_erdos_conjecture_on_arithmetic_progressions_R2

/-!
# Dyadic Length Reduction (`k = 2^m`) and 3-AP vs. Longer-AP Split for `wp-erdos-conjecture-on-arithmetic-progressions.R2.H2`

Unconditionally proves that any arithmetic progression of length `k₂` in `A` restricts (via
`Fin.castLE`) to an arithmetic progression of any smaller length `k₁ ≤ k₂`. Consequently, all
progression lengths `k ≥ 4` follow from the dyadic lengths `2 ^ m` (`2 ≤ m`, since `k ≤ 2 ^ k`).

Splits `wp-erdos-conjecture-on-arithmetic-progressions.R2.H2` cleanly into:
- `H1`: 3-term arithmetic progressions (`k = 3`, explicitly `a, a + d, a + 2 * d ∈ A`);
- `H2`: dyadic progression lengths `2 ^ m` (`2 ≤ m`: `4, 8, 16, ...`).
-/

namespace OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2_H2_R1

/-- Three-term arithmetic progressions (`k = 3`) in syndetic-gap sets with divergent reciprocal sum. -/
def H1 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    (∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ n < L, ∀ r < M, N + n + r ∉ A) →
      ∃ a d : ℕ, 0 < d ∧ a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A

/-- Dyadic-length arithmetic progressions (`2 ^ m`, `2 ≤ m`) in syndetic-gap sets with divergent
reciprocal sum. -/
def H2 : Prop :=
  ∀ A : Set ℕ, 0 ∉ A → ¬ Summable (fun a : A => (a.val : ℝ)⁻¹) →
    (∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ n < L, ∀ r < M, N + n + r ∉ A) →
      ∀ m : ℕ, 2 ≤ m → ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin (2 ^ m), a + i.val * d ∈ A

theorem main : H1 → H2 → OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2.H2 := by
  intro h3 hdyad A h0 hdiv hgap k hk
  by_cases hk3 : k = 3
  · subst hk3
    obtain ⟨a, d, hd, h0A, h1A, h2A⟩ := h3 A h0 hdiv hgap
    refine ⟨a, d, hd, fun i => ?_⟩
    fin_cases i
    · simpa using h0A
    · simpa using h1A
    · simpa using h2A
  · have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    obtain ⟨a, d, hd, hap⟩ := hdyad A h0 hdiv hgap k (by omega)
    exact ⟨a, d, hd, fun i => hap (Fin.castLE hle i)⟩

end OMA.R_wp_erdos_conjecture_on_arithmetic_progressions_R2_H2_R1
