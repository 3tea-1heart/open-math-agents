import OMAReductions.R_oeis_a363011_R1_H1_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a363011_R1_H1_R1_H2_R1

open OMA.S_oeis_a363011

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n x e L : ℕ, a n = x → 1 ≤ e → 2 ≤ L → (L - 1) * e < x →
      (∀ t, 1 ≤ t → t < L → x - t * e ∈ T) →
      (∀ y : ℕ, y ∈ T → y < x → ∃ i < n, a i = y) →
      ∃ i d : ℕ, 1 ≤ d ∧ i + (L - 1) * d = n ∧
        ∀ t < L, a (i + t * d) + (L - 1 - t) * e = x

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n x e L : ℕ, a n = x → 1 ≤ e → 2 ≤ L → (L - 1) * e < x →
      (∀ t, 1 ≤ t → t < L → x - t * e ∈ T) →
      (∀ y : ℕ, y ∈ T → y < x → ∃ i < n, a i = y) →
      ∃ i d : ℕ, 1 ≤ d ∧ i + (L - 1) * d = n ∧
        ∀ t < L, a (i + t * d) + (L - 1 - t) * e = x

theorem main : H1 → H2 → OMA.R_oeis_a363011_R1_H1_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a363011_R1_H1_R1_H2_R1
