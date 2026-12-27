import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Descent of a character and its Frobenius values to a cyclic field

The fixed field of the kernel realises the image of the character as
its Galois group. For every prime, the chosen congruence descends along
the inclusion of rings of integers, including at ramified primes.
-/

open NumberField Ideal

namespace CyclicField

private theorem factor {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (χ : Gal(L/K) →* ℂ) :
    ∃ (E : IntermediateField K L) (_ : IsGalois K E) (_ : IsCyclic Gal(E/K))
      (θ : Gal(E/K) →* ℂ), ∀ g : Gal(L/K), θ (g.restrictNormal E) = χ g := by
  let ψ := χ.toHomUnits
  let E := IntermediateField.fixedField ψ.ker
  haveI : IsGalois K E := IsGalois.of_fixedField_normal_subgroup ψ.ker
  let e : Gal(L/K) ⧸ ψ.ker ≃* Gal(E/K) := IsGalois.normalAutEquivQuotient ψ.ker
  let f := (Units.coeHom ℂ).comp (QuotientGroup.kerLift ψ)
  have hf : Function.Injective f :=
    Units.val_injective.comp (QuotientGroup.kerLift_injective ψ)
  let θ := f.comp e.symm.toMonoidHom
  have hθ : Function.Injective θ := hf.comp e.symm.injective
  refine ⟨E, inferInstance, isCyclic_of_injective_ringHom θ hθ, θ, ?_⟩
  intro g
  have hg : e (g : Gal(L/K) ⧸ ψ.ker) = g.restrictNormal E :=
    IsGalois.normalAutEquivQuotient_apply ψ.ker g
  rw [← hg]
  exact congrArg f (e.symm_apply_apply (g : Gal(L/K) ⧸ ψ.ker))

end CyclicField

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro K L _ _ _ _ _ _ χ a ha
  obtain ⟨E, hE, hcyc, θ, hθ⟩ := CyclicField.factor χ
  haveI : IsGalois K E := hE
  let b : Ideal (𝓞 K) → Gal(E/K) := fun P => (a P).restrictNormal E
  refine ⟨E, inferInstance, inferInstance, inferInstance, hE, hcyc, θ, b,
    fun P => hθ (a P), ?_⟩
  intro P hP
  obtain ⟨Q, hQ, hQP, hF⟩ := ha P hP
  haveI : Q.IsMaximal := hQ
  haveI : Q.LiesOver P := hQP
  refine ⟨Q.under (𝓞 E), inferInstance, Ideal.LiesOver.tower_bot Q (Q.under (𝓞 E)) P, ?_⟩
  intro x
  have hx : algebraMap (𝓞 E) (𝓞 L) (b P • x) = a P • algebraMap (𝓞 E) (𝓞 L) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes (a P) E (x : E))
  rw [Ideal.mem_under, map_sub, map_pow, hx]
  exact hF _
