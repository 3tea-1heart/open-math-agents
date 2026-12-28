import OMAReductions.R_OeisA250131_conjecture_1_R2_H2_R1

/-!
Split H2 at x = 301.
-/

namespace OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1

open OeisA250131

def H1 : Prop :=
  ∀ x : ℕ, 1 < x → x ≤ 301 → ¬ x.Prime → 42359 ≤ x.minFac → (∃ m : ℕ, 1 ≤ m ∧ a m = x) →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = p) ∧
      sInf {j : ℕ | 1 ≤ j ∧ a j = p} < sInf {m : ℕ | 1 ≤ m ∧ a m = x}

def H2 : Prop :=
  ∀ x : ℕ, 301 < x → ¬ x.Prime → 42359 ≤ x.minFac → (∃ m : ℕ, 1 ≤ m ∧ a m = x) →
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ (∃ j : ℕ, 1 ≤ j ∧ a j = p) ∧
      sInf {j : ℕ | 1 ≤ j ∧ a j = p} < sInf {m : ℕ | 1 ≤ m ∧ a m = x}

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R2_H2_R1.H2 := by
  intro h1 h2 x hn
  by_cases h : x ≤ 301
  · exact h1 x hn h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_OeisA250131_conjecture_1_R2_H2_R1_H2_R1
