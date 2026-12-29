import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R2

/-!
Split H2 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2_H2_R1

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), p.natDegree ≤ 3 → InP V →
    ∃ (p' : Polynomial ℕ) (V' : ℕ → Bool), InP V' ∧ ∀ x : ℕ,
      ((∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) →
        ∃ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = false).card ≤
            2 ^ p'.eval (encodeNat x).length) ∧
      ((∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length) →
        ∀ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = true).card ≤
            2 ^ p'.eval (encodeNat x).length)

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), 3 < p.natDegree → InP V →
    ∃ (p' : Polynomial ℕ) (V' : ℕ → Bool), InP V' ∧ ∀ x : ℕ,
      ((∃ w < 2 ^ p.eval (encodeNat x).length,
        2 * 2 ^ p.eval (encodeNat x).length ≤
          3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card) →
        ∃ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = false).card ≤
            2 ^ p'.eval (encodeNat x).length) ∧
      ((∀ w < 2 ^ p.eval (encodeNat x).length,
        3 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
            fun r => V (Nat.pair x (Nat.pair w r)) = true).card ≤
          2 ^ p.eval (encodeNat x).length) →
        ∀ w < 2 ^ p'.eval (encodeNat x).length,
          4 * (p'.eval (encodeNat x).length + 1) *
              ((Finset.range (2 ^ p'.eval (encodeNat x).length)).filter
                fun r => V' (Nat.pair x (Nat.pair w r)) = true).card ≤
            2 ^ p'.eval (encodeNat x).length)

theorem main : H1 → H2 → OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2.H2 := by
  intro h1 h2 p V
  by_cases h : p.natDegree ≤ 3
  · exact h1 p V h
  · exact h2 p V (Nat.lt_of_not_ge h)

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R2_H2_R1
