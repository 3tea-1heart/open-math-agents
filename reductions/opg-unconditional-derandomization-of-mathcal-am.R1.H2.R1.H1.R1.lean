import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1

/-!
Split H1 by p.natDegree ≤ 3 vs 3 < p.natDegree.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1_H1_R1

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), p.natDegree ≤ 3 → InP V →
    ∃ (k : Polynomial ℕ) (G : ℕ → Bool), InP G ∧ ∀ x : ℕ,
      3 * goodCoins V x (p.eval (encodeNat x).length) ≤ 2 ^ p.eval (encodeNat x).length →
      ∃ i < k.eval (encodeNat x).length, ∀ y < 2 ^ p.eval (encodeNat x).length,
        V (Nat.pair x (Nat.pair (∑ j ∈ Finset.range (p.eval (encodeNat x).length),
          if G (Nat.pair x (Nat.pair i j)) = true then 2 ^ j else 0) y)) = false

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), 3 < p.natDegree → InP V →
    ∃ (k : Polynomial ℕ) (G : ℕ → Bool), InP G ∧ ∀ x : ℕ,
      3 * goodCoins V x (p.eval (encodeNat x).length) ≤ 2 ^ p.eval (encodeNat x).length →
      ∃ i < k.eval (encodeNat x).length, ∀ y < 2 ^ p.eval (encodeNat x).length,
        V (Nat.pair x (Nat.pair (∑ j ∈ Finset.range (p.eval (encodeNat x).length),
          if G (Nat.pair x (Nat.pair i j)) = true then 2 ^ j else 0) y)) = false

theorem main : H1 → H2 → OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1.H1 := by
  intro h1 h2 p V
  by_cases h : p.natDegree ≤ 3
  · exact h1 p V h
  · exact h2 p V (Nat.lt_of_not_ge h)

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1_H1_R1
