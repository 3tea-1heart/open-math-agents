import OMAReductions.R_wp_supersingular_primes_R2

/-!
# Non-Vanishing Weierstrass Coefficient Derivation and Lower/Upper Asymptotic Split for Supersingular Primes (`R2.H2`)

Unconditionally proves that every non-CM short Weierstrass curve `y² = x³ + A x + B` over `ℚ`
satisfies `A ≠ 0 ∧ B ≠ 0` (since `A = 0` yields `j = 0 ∈ cmJ` and `B = 0` yields
`j = 1728 ∈ cmJ`), and decouples the Lang–Trotter `Θ(√X / log X)` asymptotic for cubic Legendre
character-sum vanishing primes into its two independent analytic halves:
- `H1`: Elkies-type lower bound `∃ c₁ > 0, ∀ᶠ X, c₁ * √X / log X ≤ cnt`;
- `H2`: Fouvry–Murty / sieve upper bound `∃ c₂, ∀ᶠ X, cnt ≤ c₂ * √X / log X`.
-/

open Filter
open OMA.S_wp_supersingular_primes

namespace OMA.R_wp_supersingular_primes_R2_H2_R2

private lemma coeff_ne_zero_of_not_cm {A B : ℤ}
    (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hcm : jInv A B ∉ cmJ) :
    A ≠ 0 ∧ B ≠ 0 := by
  constructor
  · intro hA
    apply hcm
    subst hA
    simp [jInv, cmJ]
  · intro hB
    apply hcm
    subst hB
    have h4A : (4 * (A : ℚ) ^ 3) ≠ 0 := by
      have hInt : 4 * A ^ 3 ≠ 0 := by simpa using hdisc
      exact_mod_cast hInt
    have hj : jInv A 0 = 1728 := by
      unfold jInv
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      exact mul_div_cancel_right₀ (1728 : ℚ) h4A
    rw [hj]
    simp [cmJ]

/-- Lower bound (`Ω(√X / log X)`) for good primes `p ≤ X` with vanishing cubic Legendre sum on
non-CM curves (`A ≠ 0`, `B ≠ 0`). -/
def H1 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ X in atTop,
      let cnt : ℕ := Nat.card {p : ℕ // (p : ℝ) ≤ X ∧
        ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
          ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) = 0}
      c₁ * Real.sqrt X / Real.log X ≤ cnt

/-- Upper bound (`O(√X / log X)`) for good primes `p ≤ X` with vanishing cubic Legendre sum on
non-CM curves (`A ≠ 0`, `B ≠ 0`). -/
def H2 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    ∃ c₂ : ℝ, ∀ᶠ X in atTop,
      let cnt : ℕ := Nat.card {p : ℕ // (p : ℝ) ≤ X ∧
        ∃ hp : p.Prime, 5 ≤ p ∧ ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
          ∑ x ∈ Finset.range p, @legendreSym p ⟨hp⟩ ((x : ℤ) ^ 3 + A * (x : ℤ) + B) = 0}
      (cnt : ℝ) ≤ c₂ * Real.sqrt X / Real.log X

theorem main : H1 → H2 → OMA.R_wp_supersingular_primes_R2.H2 := by
  intro h1 h2 A B hdisc hcm
  obtain ⟨hA, hB⟩ := coeff_ne_zero_of_not_cm hdisc hcm
  obtain ⟨c₁, hc₁, hev₁⟩ := h1 A B hA hB hdisc hcm
  obtain ⟨c₂, hev₂⟩ := h2 A B hA hB hdisc hcm
  exact ⟨c₁, c₂, hc₁, hev₁.and hev₂⟩

end OMA.R_wp_supersingular_primes_R2_H2_R2
