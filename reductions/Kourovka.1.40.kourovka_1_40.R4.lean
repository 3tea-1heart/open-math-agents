import FormalConjectures.Kourovka.«1_40»

-- Reduction Kourovka.1.40.kourovka_1_40.R4 of Conjecture 1.40
-- Credit: @adavidzh

namespace OMA.R_Kourovka_1_40_kourovka_1_40_R4
open Kourovka.«1.40»
open scoped commutatorElement

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), Nonempty G → H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
      IsEngelGroup G

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), ¬ Nonempty G → H.Normal → K.Normal → IsEngelGroup H → IsEngelGroup K → H ⊔ K = ⊤ →
      IsEngelGroup G

theorem main : H1 → H2 →
    type_of% @Kourovka.«1.40».kourovka_1_40 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 H K
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 H K hc
  · exact @h2 G _inst1 H K hc

end OMA.R_Kourovka_1_40_kourovka_1_40_R4
