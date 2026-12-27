import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MonoidAlgebra

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime] (L : Type) [Field L] [Finite L] [Algebra (ZMod p) L]
    (G : Type) [Group G] [Group.FG G], Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra L G, IsIdempotentElem b →
      (MonoidAlgebra.lift L L G (1 : G →* L) : MonoidAlgebra L G →+* L) b = 0 →
      3 ≤ b.coeff.support.card → b.coeff 1 ^ p = b.coeff 1 →
      ∀ σ τ : L ≃ₐ[ZMod p] L,
        Commute (mapRingHom G σ.toRingEquiv.toRingHom b)
          (mapRingHom G τ.toRingEquiv.toRingHom b)

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime] (L : Type) [Field L] [Finite L] [Algebra (ZMod p) L]
    (G : Type) [Group G] [Group.FG G], Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra L G, IsIdempotentElem b →
      (MonoidAlgebra.lift L L G (1 : G →* L) : MonoidAlgebra L G →+* L) b = 0 →
      3 ≤ b.coeff.support.card → b.coeff 1 ^ p = b.coeff 1 →
      ∀ σ τ : L ≃ₐ[ZMod p] L,
        Commute (mapRingHom G σ.toRingEquiv.toRingHom b)
          (mapRingHom G τ.toRingEquiv.toRingHom b)

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
