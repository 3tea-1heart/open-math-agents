import OMAStatements.S_bondy_small_cycle_double_cover

-- Reduction bondy-small-cycle-double-cover.R3 of Bondy's small cycle double cover conjecture
-- Credit: @adavidzh

namespace OMA.R_bondy_small_cycle_double_cover_R3
open OMA.S_bondy_small_cycle_double_cover

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Nonempty V → 3 ≤ Fintype.card V →
        (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
          ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), ¬ Nonempty V → 3 ≤ Fintype.card V →
        (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
          ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m

theorem main : H1 → H2 →
    type_of% @OMA.S_bondy_small_cycle_double_cover.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 G
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 G hc
  · exact @h2 V _inst1 _inst2 G hc

end OMA.R_bondy_small_cycle_double_cover_R3
