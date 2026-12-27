import OMAReductions.R_oeis_a263399_R1

/-!
Split H3 at k = 0.
-/

namespace OMA.R_oeis_a263399_R1_H3_R1

open OMA.S_oeis_a263399

def H1 : Prop :=
  ∀ (k : ℤ), k ≤ 0 → ∀ (m n : ℕ), 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    n = 11

def H2 : Prop :=
  ∀ (k : ℤ), 0 < k → ∀ (m n : ℕ), 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    n = 11

theorem main : H1 → H2 → OMA.R_oeis_a263399_R1.H3 := by
  intro h1 h2 k
  rcases le_or_gt k 0 with hle | hgt
  · exact h1 k hle
  · exact h2 k hgt

end OMA.R_oeis_a263399_R1_H3_R1
