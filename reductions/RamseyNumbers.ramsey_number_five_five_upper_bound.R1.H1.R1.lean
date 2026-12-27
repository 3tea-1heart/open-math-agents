import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_five_five_upper_bound.R1.H1.R1
-- Credit: @TheBeems
-- Search only at a root of degree 8, 10 or 12.
-- All other vertices must obey both neighborhood bounds.

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1

open SimpleGraph RamseyNumbers Finset

def H1 : Prop := IsGraphRamsey 14 3 5

def H2 : Prop := IsGraphRamsey 18 4 4

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 13) →
    ∀ r, G.degree r = 8 ∨ G.degree r = 10 ∨ G.degree r = 12 → False

theorem main : H1 → H2 → H3 →
    OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1.H1 := by
  classical
  intro h35 h44 excludeRoot G hG
  obtain ⟨hk, hi⟩ := hG
  have bounds : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 13 := by
    intro v
    have hu := OMA.Ramsey55.card_lt_of_ramsey (n := 14) (k := 3) (l := 5) h35 _
      (OMA.Ramsey55.neighbor_cliqueFree G v (k := 3) hk)
      (OMA.Ramsey55.neighbor_compl_cliqueFree G v hi)
    have hl := OMA.Ramsey55.card_lt_of_ramsey (n := 18) (k := 4) (l := 4) h44 _
      (OMA.Ramsey55.neighbor_cliqueFree Gᶜ v (k := 4) hi)
      (OMA.Ramsey55.neighbor_compl_cliqueFree Gᶜ v (t := 4) (by simpa using hk))
    rw [card_neighborSet_eq_degree] at hu
    rw [card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at hl
    omega
  have hall : ∀ v, Odd (G.degree v) := by
    intro v
    have hb := bounds v
    have h8 : G.degree v ≠ 8 := fun h => excludeRoot G hk hi bounds v (.inl h)
    have h10 : G.degree v ≠ 10 := fun h => excludeRoot G hk hi bounds v (.inr (.inl h))
    have h12 : G.degree v ≠ 12 := fun h => excludeRoot G hk hi bounds v (.inr (.inr h))
    exact ⟨G.degree v / 2, by omega⟩
  have hp := G.even_card_odd_degree_vertices
  have hf : (univ.filter fun v => Odd (G.degree v)) = univ := by
    ext v
    simp [hall v]
  rw [hf, card_univ, Fintype.card_fin] at hp
  obtain ⟨k, he⟩ := hp
  omega

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H1_R1
