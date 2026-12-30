import OMAReductions.R_bondy_small_cycle_double_cover_R2

/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_bondy_small_cycle_double_cover_R2_H2_R1

open OMA.S_bondy_small_cycle_double_cover SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V ≤ 10 → 4 ≤ Fintype.card V → ¬ G.Connected → G.edgeSet.Nonempty →
    (∀ v : V, G.degree v ≠ 1) →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), 10 < Fintype.card V → 4 ≤ Fintype.card V → ¬ G.Connected → G.edgeSet.Nonempty →
    (∀ v : V, G.degree v ≠ 1) →
    (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
      ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

theorem main : H1 → H2 → OMA.R_bondy_small_cycle_double_cover_R2.H2 := by
  intro h1 h2 V _ _ G
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G h
  · exact h2 V G (Nat.lt_of_not_ge h)

end OMA.R_bondy_small_cycle_double_cover_R2_H2_R1
