import OMAReductions.R_mo_495431_R1

-- Reduction mo-495431.R1.H2.R1 of step mo-495431.R1.H2
-- Credit: @adavidzh

namespace OMA.R_mo_495431_R1_H2_R1

/-- The Hilbert-class-field/Galois-closure input: an even-class-number cyclic cubic field of
prime square discriminant extends to an A4 Galois closure of discriminant p^8. -/
def H1 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k],
    p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 12 ∧ IsGalois ℚ L ∧
      (∃ f : k →ₐ[ℚ] L, Function.Injective f) ∧
      NumberField.discr L = (p : ℤ) ^ 8 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4))

/-- Quartic extraction from an A4 Galois closure: every such closure contains a quartic
subfield of discriminant p^2 with no proper intermediate subfield. -/
def H2 : Prop :=
  ∀ (p : ℕ) (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L],
    p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    Module.finrank ℚ L = 12 →
    IsGalois ℚ L →
    (∃ f : k →ₐ[ℚ] L, Function.Injective f) →
    NumberField.discr L = (p : ℤ) ^ 8 →
    Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 4 ∧ NumberField.discr K = (p : ℤ) ^ 2 ∧
      ∀ M : IntermediateField ℚ K, M = ⊥ ∨ M = ⊤

theorem main : H1 → H2 → OMA.R_mo_495431_R1.H2 := by
  intro h1 h2 p hp hk
  rcases hk with ⟨k, hkField, hkNF, hkfin, hkgal, hkdisc, hkeven⟩
  letI : Field k := hkField
  letI : NumberField k := hkNF
  obtain ⟨L, hLField, hLNF, hLfin, hLgal, hLemb, hLdisc, hLgroup⟩ :=
    h1 p k hp hkfin hkgal hkdisc hkeven
  letI : Field L := hLField
  letI : NumberField L := hLNF
  exact h2 p k L hp hkfin hkgal hkdisc hkeven hLfin hLgal hLemb hLdisc hLgroup

end OMA.R_mo_495431_R1_H2_R1
