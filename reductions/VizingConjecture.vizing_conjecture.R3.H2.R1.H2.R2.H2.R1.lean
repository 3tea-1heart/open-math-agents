import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2

/-!
Split H2 by Fintype.card X ≤ 10 vs 10 < Fintype.card X.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)) (b : ℕ)
    (A W : Finset Y), Fintype.card X ≤ 10 → D.image Prod.fst = univ → D.image Prod.snd = A →
    A ⊆ W → (∃ x ∈ W, x ∉ A) →
    W.card ≤ A.card + ∑ T ∈ A.powerset, (b - T.card) →
    (∀ S : Finset Y, S ⊆ W → S.card < b →
      ∃ x ∈ W, x ∉ S ∧ ∀ y ∈ S, H.Adj x y → x ∉ A ∧ y ∉ A) →
    (∀ x : X, ∀ y ∈ W, (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) →
    G.dominationNumber * b ≤ D.card

def H2 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)) (b : ℕ)
    (A W : Finset Y), 10 < Fintype.card X → D.image Prod.fst = univ → D.image Prod.snd = A →
    A ⊆ W → (∃ x ∈ W, x ∉ A) →
    W.card ≤ A.card + ∑ T ∈ A.powerset, (b - T.card) →
    (∀ S : Finset Y, S ⊆ W → S.card < b →
      ∃ x ∈ W, x ∉ S ∧ ∀ y ∈ S, H.Adj x y → x ∉ A ∧ y ∉ A) →
    (∀ x : X, ∀ y ∈ W, (x,y) ∈ D ∨ ∃ p ∈ D, (G □ H).Adj (x,y) p) →
    G.dominationNumber * b ≤ D.card

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 X Y _ _ _ _ G H D b A W
  by_cases h : Fintype.card X ≤ 10
  · exact h1 G H D b A W h
  · exact h2 G H D b A W (Nat.lt_of_not_ge h)

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H2_R1
