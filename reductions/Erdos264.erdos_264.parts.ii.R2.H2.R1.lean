import OMAReductions.R_Erdos264_erdos_264_parts_ii_R2

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos264_erdos_264_parts_ii_R2_H2_R1

def H1 : Prop :=
  ∀ (B N0 : ℕ), B ≤ 300 → ∀ (b : ℕ → ℤ),
    1 < B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

def H2 : Prop :=
  ∀ (B N0 : ℕ), 300 < B → ∀ (b : ℕ → ℤ),
    1 < B → B < N0.factorial →
    (∀ n : ℕ, b n ≠ 0 ∧ |b n| ≤ (B : ℤ)) →
    Irrational (∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b n : ℤ) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos264_erdos_264_parts_ii_R2.H2 := by
  intro h1 h2 B N0
  by_cases h : B ≤ 300
  · exact h1 B N0 h
  · exact h2 B N0 (Nat.lt_of_not_ge h)

end OMA.R_Erdos264_erdos_264_parts_ii_R2_H2_R1
