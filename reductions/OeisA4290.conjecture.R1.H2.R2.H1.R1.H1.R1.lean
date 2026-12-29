import OMAReductions.R_OeisA4290_conjecture_R1_H2_R2_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_OeisA4290_conjecture_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k core exponent : ℕ, k ≤ 150 → 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    core < 10 ^ (k - 1) → 3 ≤ exponent → exponent ≤ 4 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

def H2 : Prop :=
  ∀ k core exponent : ℕ, 150 < k → k ≤ 300 → 5 ≤ k → 0 < core → Nat.Coprime core 10 → 10 ^ (k - 1) - 1 ≤ 2 * core →
    core < 10 ^ (k - 1) → 3 ≤ exponent → exponent ≤ 4 →
    2 ^ exponent * core < 10 ^ k - 1 → 10 ^ k - 1 ≤ 2 ^ (exponent + 1) * core →
    ∃ word < 10 ^ (9 * k - exponent), 0 < word ∧ core ∣ word ∧ ∀ digit ∈ Nat.digits 10 word, digit = 0 ∨ digit = 1

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 k core exponent hhi
  by_cases h : k ≤ 150
  · exact h1 k core exponent h
  · exact h2 k core exponent (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA4290_conjecture_R1_H2_R2_H1_R1_H1_R1
