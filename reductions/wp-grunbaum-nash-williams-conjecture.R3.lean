import OMAStatements.S_wp_grunbaum_nash_williams_conjecture

-- Reduction wp-grunbaum-nash-williams-conjecture.R3 of Grünbaum–Nash-Williams conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_grunbaum_nash_williams_conjecture_R3
open OMA.S_wp_grunbaum_nash_williams_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj], Nonempty V → FourConnected G → Toroidal G → G.IsHamiltonian

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj], ¬ Nonempty V → FourConnected G → Toroidal G → G.IsHamiltonian

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_grunbaum_nash_williams_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V G _inst2 _inst3 _inst4
  by_cases hc : Nonempty V
  · exact @h1 V G _inst2 _inst3 _inst4 hc
  · exact @h2 V G _inst2 _inst3 _inst4 hc

end OMA.R_wp_grunbaum_nash_williams_conjecture_R3
