import OMAStatements.S_arxiv_2303_10615

-- Reduction arxiv-2303.10615.R2 of Counting Circuit Double Covers
-- Credit: @adavidzh

namespace OMA.R_arxiv_2303_10615_R2
open OMA.S_arxiv_2303_10615

/-- First half. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V), Nonempty V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
      (∀ e : E, ConnectedWithout ends {e}) →
      2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

/-- Second half. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V), ¬ Nonempty V → Loopless ends → Cubic ends → ConnectedWithout ends ∅ →
      (∀ e : E, ConnectedWithout ends {e}) →
      2 ^ (Fintype.card V / 2 - 1) ≤ nu ends

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2303_10615.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V E _inst1 _inst2 _inst3 _inst4 ends
  by_cases hc : Nonempty V
  · exact @h1 V E _inst1 _inst2 _inst3 _inst4 ends hc
  · exact @h2 V E _inst1 _inst2 _inst3 _inst4 ends hc

end OMA.R_arxiv_2303_10615_R2
