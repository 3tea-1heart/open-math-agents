import OMAReductions.R_mo_495431_R1_H2_R1

namespace OMA.R_mo_495431_R1_H2_R1_H1_R1

/-- A4 Galois-closure existence for prime `p = 3`. -/
def H1 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k],
    p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    p = 3 →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 12 ∧ IsGalois ℚ L ∧
      (∃ f : k →ₐ[ℚ] L, Function.Injective f) ∧
      NumberField.discr L = (p : ℤ) ^ 8 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4))

/-- A4 Galois-closure existence for prime `p ≠ 3`. -/
def H2 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [NumberField k],
    p.Prime →
    Module.finrank ℚ k = 3 →
    IsGalois ℚ k →
    NumberField.discr k = (p : ℤ) ^ 2 →
    Even (NumberField.classNumber k) →
    p ≠ 3 →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = 12 ∧ IsGalois ℚ L ∧
      (∃ f : k →ₐ[ℚ] L, Function.Injective f) ∧
      NumberField.discr L = (p : ℤ) ^ 8 ∧
      Nonempty ((L ≃ₐ[ℚ] L) ≃* alternatingGroup (Fin 4))

theorem main : H1 → H2 → OMA.R_mo_495431_R1_H2_R1.H1 := by
  intro h1 h2 p k hkField hkNF hp hfin hgal hdisc he
  letI : Field k := hkField
  letI : NumberField k := hkNF
  by_cases hp3 : p = 3
  · exact h1 p k hp hfin hgal hdisc he hp3
  · exact h2 p k hp hfin hgal hdisc he hp3

end OMA.R_mo_495431_R1_H2_R1_H1_R1
