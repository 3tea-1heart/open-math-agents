import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1

/-!
# Unconditional `k = 1, 2` Trigonometric Discharges and Split (`3 ≤ k ≤ 10` vs. `11 ≤ k`) for 2-Accessibility of Primes

Unconditionally proves the trigonometric sum bound for:
- `k = 1` using `F = {2}`, `w(2) = 1` (`cos θ ≥ -1`),
- `k = 2` using `F = {2, 3}`, `w(2) = 2/3`, `w(3) = 1/3` (`2/3 cos t + 1/3 cos(2t) = 2/3 (cos t + 1/2)^2 - 1/2 ≥ -1/2`),
and splits `3 ≤ k` into small scales `3 ≤ k ≤ 10` (`H1`) and large scales `11 ≤ k` (`H2`).
-/

namespace OMA.R_opg_2_accessibility_of_primes_R1_H1_R1_H2_R1

private lemma case_k1 :
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (1 : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ) := by
  refine ⟨{2}, fun _ => 1, by simp [Nat.prime_two], by simp, fun θ _ _ => ?_⟩
  simp only [Finset.sum_singleton, one_mul]
  exact Real.neg_one_le_cos _

private lemma case_k2 :
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (2 : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ) := by
  refine ⟨{2, 3}, fun p => if p = 2 then (2 : ℝ) / 3 else 1 / 3, ?_, ?_, fun θ _ _ => ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  · rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    have h23 : (3 : ℕ) ≠ 2 := by decide
    simp only [↓reduceIte, h23]
    have harg : 2 * Real.pi * (((3 - 1 : ℕ) : ℝ)) * θ =
        2 * (2 * Real.pi * (((2 - 1 : ℕ) : ℝ)) * θ) := by norm_num; ring
    rw [harg, Real.cos_two_mul]
    nlinarith [sq_nonneg (Real.cos (2 * Real.pi * (((2 - 1 : ℕ) : ℝ)) * θ) + 1 / 2)]

/-- Small-scale prime-cosine lower bound (`3 ≤ k ≤ 10`). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 10 →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (k : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

/-- Large-scale prime-cosine lower bound (`11 ≤ k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    ∃ (F : Finset ℕ) (w : ℕ → ℝ),
      (∀ p ∈ F, p.Prime) ∧
      (∑ p ∈ F, w p = 1) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 / 2 →
        -1 ≤ (k : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)

theorem main : H1 → H2 → OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    simpa only [Nat.cast_one] using case_k1
  · by_cases hk2 : k = 2
    · subst hk2
      simpa only [Nat.cast_ofNat] using case_k2
    · by_cases hk10 : k ≤ 10
      · exact h1 k (by omega) hk10
      · exact h2 k (by omega)

end OMA.R_opg_2_accessibility_of_primes_R1_H1_R1_H2_R1
