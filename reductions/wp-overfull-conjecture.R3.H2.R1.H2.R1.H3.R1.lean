import OMAReductions.R_wp_overfull_conjecture_R3_H2_R1_H2_R1

/-!
Split H3 at Fintype.card W = 10.
-/

namespace OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H3_R1

open Finset
open Classical in

def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (R : SimpleGraph W) [DecidableRel R.Adj] (D : ℕ), Fintype.card W ≤ 10 → Fintype.card W ≤ 2 ^ 99 → Even (Fintype.card W) → Fintype.card W < 3 * D →
    (∀ v, R.degree v = D) →
    (∀ S : Finset W, Odd S.card → D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card) →
    R.lineGraph.Colorable D

def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (R : SimpleGraph W) [DecidableRel R.Adj] (D : ℕ), 10 < Fintype.card W → Fintype.card W ≤ 2 ^ 99 → Even (Fintype.card W) → Fintype.card W < 3 * D →
    (∀ v, R.degree v = D) →
    (∀ S : Finset W, Odd S.card → D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card) →
    R.lineGraph.Colorable D

theorem main : H1 → H2 → OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2 W _ _ R _ D
  by_cases h : Fintype.card W ≤ 10
  · exact h1 W R D h
  · exact h2 W R D (Nat.lt_of_not_ge h)

end OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1_H3_R1
