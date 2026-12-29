import OMAReductions.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1

/-!
Split H2 by f 0 ≤ 1 vs 1 < f 0.
-/

namespace OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (f : ℕ → ℝ), f 0 ≤ 1 → (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    (∃ A : ℝ, ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ B < q ∧ f q ≤ A * Real.log q) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n + 1) / f n

def H2 : Prop :=
  ∀ (f : ℕ → ℝ), 1 < f 0 → (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ p : ℕ, p.Prime → 0 < f p) →
    (∀ K : ℝ, ∃ p : ℕ, p.Prime ∧ K * Real.log p < f p) →
    (∃ A : ℝ, ∀ B : ℕ, ∃ q : ℕ, q.Prime ∧ B < q ∧ f q ≤ A * Real.log q) →
    ∀ (C : ℝ) (N : ℕ), ∃ n : ℕ, N ≤ n ∧ C < f (n + 1) / f n

theorem main : H1 → H2 → OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1.H2 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_Erdos897_erdos_897_variants_parts_ii_R1_H1_R1_H2_R1
