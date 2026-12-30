import OMAStatements.S_mo_495431

-- Reduction mo-495431.R1 of Are there infinitely many $A_4$-quartic fields of prime square discriminant?
-- Credit: @adavidzh
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_495431_R1

/-- Infinitely many prime-conductor cyclic cubic fields with even class number. -/
def H1 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ ∃ (k : Type) (_ : Field k) (_ : NumberField k),
    Module.finrank ℚ k = 3 ∧ IsGalois ℚ k ∧
    NumberField.discr k = (p : ℤ) ^ 2 ∧
    Even (NumberField.classNumber k)}

/-- Each such cyclic cubic field yields an A₄-quartic field with the same prime-square discriminant. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ (k : Type) (_ : Field k) (_ : NumberField k),
      Module.finrank ℚ k = 3 ∧ IsGalois ℚ k ∧
      NumberField.discr k = (p : ℤ) ^ 2 ∧
      Even (NumberField.classNumber k)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 4 ∧ NumberField.discr K = (p : ℤ) ^ 2 ∧
      ∀ L : IntermediateField ℚ K, L = ⊥ ∨ L = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_495431.main := by
  intro h1 h2
  refine Set.Infinite.mono ?_ h1
  intro p hp
  rcases hp with ⟨hpp, hk⟩
  rcases h2 p hpp hk with ⟨K, hK, hKn, hfin, hdisc, hint⟩
  exact ⟨hpp, K, hK, hKn, hfin, hdisc, hint⟩

end OMA.R_mo_495431_R1
