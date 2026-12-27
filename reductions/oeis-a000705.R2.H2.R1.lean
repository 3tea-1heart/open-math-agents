import OMAReductions.R_oeis_a000705_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a000705_R2_H2_R1

open OMA.S_oeis_a000705
open Finset

def H1 : Prop :=
  ∀ (p q a b : ℕ), p ≤ 300 → p.Prime → q.Prime → p < q → 1 < b → b < a →
    ∀ ε : ℝ, 0 < ε → ε < 1/16 → Irrational ε →
    (p : ℝ)^ε = ((a : ℝ)+1)/a → (q : ℝ)^ε ≠ ((b : ℝ)+1)/b

def H2 : Prop :=
  ∀ (p q a b : ℕ), 300 < p → p.Prime → q.Prime → p < q → 1 < b → b < a →
    ∀ ε : ℝ, 0 < ε → ε < 1/16 → Irrational ε →
    (p : ℝ)^ε = ((a : ℝ)+1)/a → (q : ℝ)^ε ≠ ((b : ℝ)+1)/b

theorem main : H1 → H2 → OMA.R_oeis_a000705_R2.H2 := by
  intro h1 h2 p q a b
  by_cases h : p ≤ 300
  · exact h1 p q a b h
  · exact h2 p q a b (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000705_R2_H2_R1
