import OMAReductions.R_oeis_a087564_R1

/-!
Split H1 at a = 302.
-/

namespace OMA.R_oeis_a087564_R1_H1_R1

def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a → a ≤ 302 → (∀ j : ℕ, a < j → j < 2 * a → ¬ (j.factorial / a.factorial + 1).Prime) →
    ∃ m : ℕ, 2 * a ≤ m ∧
      ∀ r : ℕ, (m + r + 1).Prime →
        (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
        (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r

def H2 : Prop :=
  ∀ a : ℕ, 302 < a → (∀ j : ℕ, a < j → j < 2 * a → ¬ (j.factorial / a.factorial + 1).Prime) →
    ∃ m : ℕ, 2 * a ≤ m ∧
      ∀ r : ℕ, (m + r + 1).Prime →
        (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
        (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r

theorem main : H1 → H2 → OMA.R_oeis_a087564_R1.H1 := by
  intro h1 h2 a hn
  by_cases h : a ≤ 302
  · exact h1 a hn h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a087564_R1_H1_R1
