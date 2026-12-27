import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R2

/-!
Split H1 on L 1000.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2_H1_R1

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

def H1 : Prop :=
  ∀ L : ℕ → Bool, L 1000 = true → InAM L →
    ∃ (p : Polynomial ℕ) (V : ℕ → Bool), InP V ∧ ∀ x : ℕ,
      (L x = true → ∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) ∧
      (L x = false → ∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length)

def H2 : Prop :=
  ∀ L : ℕ → Bool, L 1000 = false → InAM L →
    ∃ (p : Polynomial ℕ) (V : ℕ → Bool), InP V ∧ ∀ x : ℕ,
      (L x = true → ∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) ∧
      (L x = false → ∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length)

theorem main : H1 → H2 → OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2.H1 := by
  intro h1 h2 L
  cases h : L 1000
  · exact h2 L h
  · exact h1 L h

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2_H1_R1
