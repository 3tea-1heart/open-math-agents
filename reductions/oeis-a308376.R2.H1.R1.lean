import OMAReductions.R_oeis_a308376_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a308376_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ∉ ({2, 5, 7, 11, 43, 79} : Finset ℕ) →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = p ∧ IsSquare ((a : ZMod p) ^ 2 - 4) ∧
      IsSquare a ∧ IsSquare b) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
      k * m ≡ 1 [MOD p] ∧ IsSquare (k + m)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p ∉ ({2, 5, 7, 11, 43, 79} : Finset ℕ) →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = p ∧ IsSquare ((a : ZMod p) ^ 2 - 4) ∧
      IsSquare a ∧ IsSquare b) →
    ∃ k m : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ 1 ≤ m ∧ m ≤ p - 1 ∧
      k * m ≡ 1 [MOD p] ∧ IsSquare (k + m)

theorem main : H1 → H2 → OMA.R_oeis_a308376_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a308376_R2_H1_R1
