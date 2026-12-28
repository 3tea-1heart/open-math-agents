import OMAReductions.R_mo_259231_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_mo_259231_R1_H2_R1

open OMA.S_mo_259231 (regularInvariants syzygyIdeal liftedPolynomial)

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G ≤ 10 → Fintype.card G ≠ 2 →
    ∃ (e : Fin (Fintype.card G) → regularInvariants G) (φ : regularInvariants G →ₐ[ℚ] ℚ),
      (∀ j, (e j : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ (j.val + 1)) ∧
      Irreducible ((Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
        ∑ j : Fin (Fintype.card G),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (e j)))

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 10 < Fintype.card G → Fintype.card G ≠ 2 →
    ∃ (e : Fin (Fintype.card G) → regularInvariants G) (φ : regularInvariants G →ₐ[ℚ] ℚ),
      (∀ j, (e j : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ (j.val + 1)) ∧
      Irreducible ((Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
        ∑ j : Fin (Fintype.card G),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (e j)))

theorem main : H1 → H2 → OMA.R_mo_259231_R1.H2 := by
  intro h1 h2 G _ _
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_mo_259231_R1_H2_R1
