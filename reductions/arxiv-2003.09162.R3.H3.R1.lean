import OMAReductions.R_arxiv_2003_09162_R3

/-!
Split H3 by Fintype.card V ≤ 10 vs 10 < Fintype.card V.
-/

namespace OMA.R_arxiv_2003_09162_R3_H3_R1

open Finset OMA.S_arxiv_2003_09162

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V), Fintype.card V ≤ 10 → 7 ≤ Fintype.card V → (∀ e, tail e ≠ head e) →
    (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) = 0 →
    (∀ e : E, 0 < ∑ c : V → ZMod 3,
      ∏ i : {i : E // i ≠ e}, if c (tail i.val) = c (head i.val) then (2 : ℤ) else -1) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V), 10 < Fintype.card V → 7 ≤ Fintype.card V → (∀ e, tail e ≠ head e) →
    (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) = 0 →
    (∀ e : E, 0 < ∑ c : V → ZMod 3,
      ∏ i : {i : E // i ≠ e}, if c (tail i.val) = c (head i.val) then (2 : ℤ) else -1) →
    Fintype.card E ≤ 3 * Fintype.card V - 8

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R3.H3 := by
  intro h1 h2 V E _ _ _ _ tail head
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V E tail head h
  · exact h2 V E tail head (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2003_09162_R3_H3_R1
