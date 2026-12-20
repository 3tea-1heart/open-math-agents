import OMAReductions.R_oeis_a000926_R1_H2_R1
import Mathlib.Tactic.IntervalCases
import Mathlib

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1.H2 := fun n h1 h2 h3 h4 h5 h6 h7 h => by
  rcases (by decide +kernel : ∀ n ≤ 1000, n ≤ 100 ∨ (n % 3 = 2 ∨ n % 4 = 3 ∨ n % 5 = 4 ∨ n % 5 = 1) ∨
    n ∈ OMA.S_oeis_a000926.knownIdoneal ∨ ∃ a < 10, ∃ b < 29, 0 < a ∧ a < b ∧ b < (n - a * b) / (a + b) ∧
      n = a * b + b * ((n - a * b) / (a + b)) + (n - a * b) / (a + b) * a) n h2 with
    g | g | g | ⟨a, -, b, -, g⟩
  · omega
  · omega
  · exact h3 g
  · exact h.2 ⟨a, b, _, g⟩
