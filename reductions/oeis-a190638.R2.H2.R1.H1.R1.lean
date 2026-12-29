import OMAReductions.R_oeis_a190638_R2_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a190638_R2_H2_R1_H1_R1

open OMA.S_oeis_a190638 OMA.R_oeis_a190638_R2

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 2 ≤ e → (p ^ e) % 12 = 1 →
    p ^ e ∣ 2 ^ (p - 1) - 1 →
    p ∣ (2 * p ^ e - 1).minFac - 1 →
    ¬ IsPrimePow (2 * p ^ e - 1) →
    isTerm (p ^ e) → False

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 2 ≤ e → (p ^ e) % 12 = 1 →
    p ^ e ∣ 2 ^ (p - 1) - 1 →
    p ∣ (2 * p ^ e - 1).minFac - 1 →
    ¬ IsPrimePow (2 * p ^ e - 1) →
    isTerm (p ^ e) → False

theorem main : H1 → H2 → OMA.R_oeis_a190638_R2_H2_R1.H1 := by
  intro h1 h2 p e
  by_cases h : p ≤ 300
  · exact h1 p e h
  · exact h2 p e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a190638_R2_H2_R1_H1_R1
