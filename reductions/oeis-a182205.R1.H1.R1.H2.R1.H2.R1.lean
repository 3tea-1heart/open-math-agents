import OMAReductions.R_oeis_a182205_R1_H1_R1_H2_R1
import Mathlib

/-!
# The seed-40 orbit via two conditional transition rates

Credit: @Zihanbubu. Source: https://oeis.org/A182205 and https://oeis.org/A006368.

On the odd visits, residues 3 and 5 modulo 8 are the entries into even
states. Among even visits, residue 2 modulo 4 describes exits. H1 is a
local identity for this flow. H2 and H3 are separate bounds conditional
on the parity of the current state, both weaker than uniform splitting.
The resulting lower bound 3/7 for the even proportion has enough slack
over 5/12 to absorb the checkpoint offset.
-/

namespace OMA.R_oeis_a182205_R1_H1_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a182205

def H1 : Prop :=
  ∀ x : ℕ, (if x%8 = 3 ∨ x%8 = 5 then 1 else 0) + g x % 2 =
    (if x%4 = 2 then 1 else 0) + x % 2

def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    3 * (∑ i ∈ range n, a i % 2) ≤
      7 * ∑ i ∈ range n, if a i % 8 = 3 ∨ a i % 8 = 5 then 1 else 0

def H3 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    7 * (∑ i ∈ range n, if a i % 4 = 2 then 1 else 0) ≤
      4 * ∑ i ∈ range n, if a i % 2 = 0 then 1 else 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a182205_R1_H1_R1_H2_R1.H2 := by
  intro flow h2 h3
  obtain ⟨N, hN⟩ := h2
  obtain ⟨M, hM⟩ := h3
  have tel (n : ℕ) :
      (∑ i ∈ range n, if a i % 8 = 3 ∨ a i % 8 = 5 then 1 else 0) + a n % 2 =
      ∑ i ∈ range n, if a i % 4 = 2 then 1 else 0 := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have step : a (n+1) = g (a n) := Function.iterate_succ_apply' _ _ _
      have h := flow (a n)
      rw [sum_range_succ, sum_range_succ, step]
      omega
  have parts (n : ℕ) :
      (∑ i ∈ range n, a i % 2) +
        (∑ i ∈ range n, if a i % 2 = 0 then 1 else 0) = n := by
    rw [← sum_add_distrib]
    have p (i : ℕ) : a i % 2 + (if a i % 2 = 0 then 1 else 0) = 1 := by
      split <;> omega
    simp [p]
  refine ⟨N + M + 35, ?_⟩
  intro k hk
  have h := tel (12*k)
  have h' := parts (12*k)
  have h₁ := hN (12*k) (by omega)
  have h₂ := hM (12*k) (by omega)
  omega

end OMA.R_oeis_a182205_R1_H1_R1_H2_R1_H2_R1
