import OMAReductions.R_mo_285146_R1

namespace OMA.R_mo_285146_R1_H2_R1

/-- Connected Noetherian rings that are already integral domains: witnessed by `D = R` and `RingHom.id R`. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    IsDomain R →
    (∀ e : R, e * e = e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

/-- Connected Noetherian rings that are not integral domains (`¬ IsDomain R`). -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    ¬ IsDomain R →
    (∀ e : R, e * e = e → e = 0 ∨ e = 1) →
    ∃ (D : Type) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f

theorem main : H1 → H2 → OMA.R_mo_285146_R1.H2 := by
  classical
  intro h1 h2 R _ _ hidem
  by_cases hdom : IsDomain R
  · exact h1 R hdom hidem
  · exact h2 R hdom hidem

end OMA.R_mo_285146_R1_H2_R1
