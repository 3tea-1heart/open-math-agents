import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open MonoidAlgebra

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime] (G : Type) [Group G] [Group.FG G],
    Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra (ZMod p) G, IsIdempotentElem b →
      (MonoidAlgebra.lift (ZMod p) (ZMod p) G (1 : G →* ZMod p) :
        MonoidAlgebra (ZMod p) G →+* ZMod p) b = 0 → b = 0

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime] (G : Type) [Group G] [Group.FG G],
    Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra (ZMod p) G, IsIdempotentElem b →
      (MonoidAlgebra.lift (ZMod p) (ZMod p) G (1 : G →* ZMod p) :
        MonoidAlgebra (ZMod p) G →+* ZMod p) b = 0 → b = 0

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
