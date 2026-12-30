import OMAStatements.S_half_connected_spanning_subgraphs
import Mathlib

/-!
# Eliminate arbitrarily many high-degree independent vertices

Source: Philip Weiss, MathOverflow 516850. Original Lean statement by cenyejinxi.
Credit: @Magicalliuning. Developed with OpenAI Codex.
The partition approach was also used by yuka30240 in board note 3296079.
See the independent-set estimate discussed by Kao and the separate formalization at
https://github.com/Magicalliuning/math-research-supplements/tree/37b88536b29f7a50f4f15cf5361f1c4c6dd1ce94/increments/half/arrays.md

H1 is a universal realization and counting identity. Each occurrence
of a set S specifies a separate vertex, with neighbors exactly S.
H2 is an integer equation with the stronger quantifier that the k new
vertices may all have degree greater than k. The full problem implies
this condition by the independent-set theorem proved in the linked work.
This file proves sufficiency. No general solution to H2 is asserted.
-/

namespace OMA.R_half_connected_spanning_subgraphs_R2
open OMA.S_half_connected_spanning_subgraphs
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (n k : ℕ) (E : Finset (Sym2 (Fin n))) (u : Finset (Fin n) → ℕ),
    0 < n → (∀ p ∈ E, ¬p.IsDiag) → (∑ S, u S) = k →
    ∃ G : SimpleGraph (Fin (n+k)),
      G.edgeSet.ncard = E.card + (∑ S, u S*S.card) ∧
      (n.factorial:ℤ) * connectingCount G =
      (∑ c : Fin n → Fin n,
        let l := (Finset.univ.image c).card
        let e := (E.filter (fun p => (p.map c).IsDiag)).card
        let W := fun S : Finset (Fin n) =>
          ∑ x ∈ S, (2:ℕ)^(S.filter (fun y => y < x ∧ c y = c x)).card
        ((n-l).factorial:ℤ) *
          ((-1:ℤ)^(l-1) * (l-1).factorial * 2^e * ∏ S, (W S:ℤ)^u S))

def H2 : Prop :=
  ∀ k : ℕ, ∃ (n : ℕ) (E : Finset (Sym2 (Fin n))) (u : Finset (Fin n) → ℕ),
    0 < n ∧ (∀ p ∈ E, ¬p.IsDiag) ∧ (∑ S, u S) = k ∧
    (∀ S, u S ≠ 0 → k < S.card) ∧
    2 * (∑ c : Fin n → Fin n,
        let l := (Finset.univ.image c).card
        let e := (E.filter (fun p => (p.map c).IsDiag)).card
        let W := fun S : Finset (Fin n) =>
          ∑ x ∈ S, (2:ℕ)^(S.filter (fun y => y < x ∧ c y = c x)).card
        ((n-l).factorial:ℤ) *
          ((-1:ℤ)^(l-1) * (l-1).factorial * 2^e * ∏ S, (W S:ℤ)^u S)) =
      (n.factorial:ℤ) * 2^(E.card + ∑ S, u S*S.card)

theorem main : H1 → H2 → type_of% @OMA.S_half_connected_spanning_subgraphs.main := by
  intro hcount hsolve hfin
  obtain ⟨k,hk⟩ := hfin.bddAbove
  obtain ⟨n,E,u,hn,he,hu,_,ht⟩ := hsolve k
  obtain ⟨G,hm,hc⟩ := hcount n k E u hn he hu
  rw [← hc,← hm,mul_left_comm] at ht
  have h0 : (n.factorial:ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hh := mul_left_cancel₀ h0 ht
  have hg : IsHalfConnected G := by
    unfold IsHalfConnected
    exact_mod_cast hh
  have hle := hk (show n+k ∈ {m : ℕ | ∃ H : SimpleGraph (Fin m), IsHalfConnected H}
    from ⟨G,hg⟩)
  omega

end OMA.R_half_connected_spanning_subgraphs_R2
