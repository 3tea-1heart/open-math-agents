import OMAStatements.S_mo_390001
import Mathlib

/-!
# Proof of MathOverflow 390001

Take `R4 = 𝔽₂[x, y] / (x², y²)` (dual numbers over dual numbers, self-injective) and its quotient
`R3 = 𝔽₂[x, y] / (x, y)²` (not self-injective). Both spectra are one point, so `tilde` is an
equivalence, and the pullback of `𝒪` along the closed immersion `Spec R3 ⟶ Spec R4` is `𝒪`.
-/

section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt DualNumber

namespace OMA.P_mo_390001

abbrev R4 := DualNumber (DualNumber (ZMod 2))

abbrev R3 := TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)

/-- Dual numbers over a self-injective ring are self-injective. -/
lemma dualInj (R : Type) [CommRing R] [Module.Injective R R] :
    Module.Injective (DualNumber R) (DualNumber R) :=
  Module.Baer.injective fun J g => by
    obtain ⟨φ, hφ⟩ := Module.Injective.extension_property R R _ _ (J.subtype.restrictScalars R)
      J.injective_subtype (sndHom R R ∘ₗ g.restrictScalars R)
    obtain ⟨c, hc⟩ : ∃ c : DualNumber R, ∀ x, snd (x * c) = φ x :=
      ⟨inl (φ ε) + inr (φ 1), fun x => by
        have h : x = x.fst • 1 + x.snd • ε := by ext <;> simp
        conv_rhs => rw [h]
        simp [mul_comm]⟩
    refine ⟨.toSpanSingleton _ _ c, fun a ha => ?_⟩
    have (r : DualNumber R) : snd (r * (a * c - g ⟨a, ha⟩)) = 0 := by
      rw [mul_sub, ← mul_assoc, snd_sub, hc, sub_eq_zero]
      exact (DFunLike.congr_fun hφ ⟨_, J.mul_mem_left r ha⟩).trans
        (congrArg snd (g.map_smul r ⟨a, ha⟩))
    exact sub_eq_zero.1 (TrivSqZeroExt.ext (by simpa using this ε) (by simpa using this 1))

lemma notInj : ¬ Module.Injective R3 R3 := fun h => by
  obtain ⟨F, hF⟩ := Module.Baer.of_injective h (RingHom.ker (fstHom (ZMod 2) (ZMod 2) _))
    { toFun := fun r => inr (r.1.snd.1, 0)
      map_add' := fun _ _ => by ext <;> simp
      map_smul' := fun s ⟨r, (hr : r.fst = 0)⟩ => by ext <;> simp [hr] }
  have key r : r * F 1 = F r := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h1 := congrArg (·.snd.1) ((key _).trans (hF (inr (1, 0)) rfl))
  have h2 := congrArg (·.snd.2) ((key _).trans (hF (inr (0, 1)) rfl))
  simp at h1 h2
  exact one_ne_zero (h1.symm.trans h2)

instance {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] [Subsingleton (PrimeSpectrum R)] :
    Subsingleton (PrimeSpectrum (TrivSqZeroExt R M)) :=
  (PrimeSpectrum.isHomeomorph_comap (fstHom R R M).toRingHom (fun x => ⟨1, one_pos, inl x, by simp⟩)
    fun x hx => isNilpotent_iff_isNilpotent_fst.2 ⟨1, by simpa using hx⟩).surjective.subsingleton

instance (R : CommRingCat) [h : Subsingleton (PrimeSpectrum R)] : Subsingleton (Spec R) := h

instance (R M : Type) [Finite R] [Finite M] : Finite (TrivSqZeroExt R M) := Finite.instProd

lemma unitInj (R : CommRingCat.{0}) [Subsingleton (Spec R)] :
    Injective (tilde (ModuleCat.of R R)) ↔ Module.Injective R R := by
  have (M : (Spec R).Modules) : IsIso (tilde.adjunction.counit.app M) := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    obtain rfl | rfl := U.eq_bot_or_top
    · exact Limits.isIso_of_isTerminal
        (TopCat.Sheaf.isTerminalOfEmpty ⟨_, Scheme.Modules.isSheaf _⟩)
        (TopCat.Sheaf.isTerminalOfEmpty ⟨_, M.isSheaf⟩) _
    · exact (forget₂ (ModuleCat R) Ab).map_isIso
        (moduleSpecΓFunctor.map (tilde.adjunction.counit.app M))
  have := NatIso.isIso_of_isIso_app (tilde.adjunction (R := R)).counit
  rw [Module.injective_iff_injective_object]
  exact tilde.adjunction.toEquivalence.map_injective_iff _

end OMA.P_mo_390001

open OMA.P_mo_390001

theorem OMA.solution : type_of% @OMA.S_mo_390001.main :=
  fun h => by
    let p : CommRingCat.of R4 ⟶ .of R3 := CommRingCat.ofHom
      ⟨⟨⟨fun r => (r.fst.fst, r.fst.snd, r.snd.fst), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
    let i := Spec.map p
    have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective p
      fun x => ⟨((x.fst, x.snd.1), x.snd.2, 0), rfl⟩
    have : (TopologicalSpace.Opens.map i.base).Final :=
      Functor.final_of_adjunction (IsOpenMap.adjunction (f := i.base) fun _ _ => isOpen_discrete _)
    have : (SheafOfModules.pushforward i.toRingCatSheafHom).IsRightAdjoint :=
      (Scheme.Modules.pullbackPushforwardAdjunction i).isRightAdjoint
    have := Module.injective_of_isSemisimpleRing (ZMod 2) (ZMod 2)
    have := dualInj (ZMod 2)
    have := (unitInj (.of R4)).2 (dualInj _)
    exact notInj ((unitInj (.of R3)).1 ((h _ _ i (tilde (.of _ _))).of_iso
      (@asIso _ _ _ _ _
        (SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal i.toRingCatSheafHom))))

end
