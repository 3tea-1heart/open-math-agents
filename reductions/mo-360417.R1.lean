import OMAStatements.S_mo_360417

-- Reduction mo-360417.R1 of Galois groups of special polynomials
-- Credit: @adavidzh

namespace OMA.R_mo_360417_R1
open OMA.S_mo_360417
open Polynomial

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 5 ≤ p → ∀ f : ℤ[X], Special f → f.natDegree = p →
    Nonempty ((f.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin p))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 5 ≤ p → ∀ f : ℤ[X], Special f → f.natDegree = p →
    Nonempty ((f.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin p))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_360417.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_mo_360417_R1
