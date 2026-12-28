import OMAReductions.R_oeis_a350127_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a350127_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → OMA.S_oeis_a350127.IsA350127 a →
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      - (ε * (2 * M : ℝ)) ≤
        ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n)

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → OMA.S_oeis_a350127.IsA350127 a →
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      - (ε * (2 * M : ℝ)) ≤
        ∑ n ∈ (Finset.range (2 * M)).filter (fun n => a (a (n + 1)) % 3 ≠ 1),
          (-1 : ℝ) ^ (a n)

theorem main : H1 → H2 → OMA.R_oeis_a350127_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350127_R1_H2_R1
