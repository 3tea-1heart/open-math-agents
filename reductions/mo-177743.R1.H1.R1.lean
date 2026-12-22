import OMAReductions.R_mo_177743_R1

/-!
# Six-Point Cardinality & Local Separation Reduction for mo-177743.R1.H1

Any finite configuration `S ⊆ ℤ × ℤ` lying on no nonzero integral conic satisfies `6 ≤ S.card`,
and every lattice point `(x, y)` passing the small-local-gcd filter satisfies
`1 ≤ Int.gcd (x - s.1) (y - s.2)` and `2 ≤ max (x - s.1).natAbs (y - s.2).natAbs` for all `s ∈ S`.
-/

namespace OMA.R_mo_177743_R1_H1_R1

open MvPolynomial

/-- Non-conic configurations have at least six points, and small local gcds force local height `≥ 2`. -/
def H1 : Prop :=
  (∀ S : Finset (ℤ × ℤ),
    (¬ ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1, s.2] F = 0) → 6 ≤ S.card) ∧
  ∀ (S : Finset (ℤ × ℤ)) (x y : ℤ),
    (∀ s ∈ S, (Int.gcd (x - s.1) (y - s.2)) ^ 2 < max (x - s.1).natAbs (y - s.2).natAbs) →
    ∀ s ∈ S, 1 ≤ Int.gcd (x - s.1) (y - s.2) ∧ 2 ≤ max (x - s.1).natAbs (y - s.2).natAbs

/-- Simultaneous small-gcd approximation restricted to `6 ≤ S.card` and locally separated points. -/
def H2 : Prop :=
  ∀ (S : Finset (ℤ × ℤ)) (ε : ℝ), 6 ≤ S.card → 0 < ε →
    (¬ ∃ F : MvPolynomial (Fin 2) ℤ, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧
      ∀ s ∈ S, eval ![s.1, s.2] F = 0) →
    ∃ h : MvPolynomial (Fin 2) ℤ, h ≠ 0 ∧ ∃ c : ℝ, ∀ x y : ℤ, eval ![x, y] h ≠ 0 →
      (∀ s ∈ S, 1 ≤ Int.gcd (x - s.1) (y - s.2) ∧
        2 ≤ max (x - s.1).natAbs (y - s.2).natAbs ∧
        (Int.gcd (x - s.1) (y - s.2)) ^ 2 < max (x - s.1).natAbs (y - s.2).natAbs) →
      ((∏ s ∈ S, Int.gcd (x - s.1) (y - s.2) : ℕ) : ℝ) ≤
        c * ((max |x| |y| : ℤ) : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → OMA.R_mo_177743_R1.H1 := by
  rintro ⟨hcard, hsep⟩ h2 S ε hε hno
  obtain ⟨h, hh, c, hc⟩ := h2 S ε (hcard S hno) hε hno
  refine ⟨h, hh, c, fun x y hnz hsmall => hc x y hnz fun s hs => ?_⟩
  obtain ⟨h1, h2'⟩ := hsep S x y hsmall s hs
  exact ⟨h1, h2', hsmall s hs⟩

end OMA.R_mo_177743_R1_H1_R1
