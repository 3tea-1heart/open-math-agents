import OMAStatements.S_mo_334336
import Mathlib
-- Credit: @pankajarm

open Polynomial Cardinal

namespace OMA.S_mo_334336

noncomputable def pt (K : Type*) [Field K] (a : K) : PrimeSpectrum K[X] :=
  ⟨RingHom.ker (evalRingHom a),
    (RingHom.ker_isMaximal_of_surjective _ (fun b => ⟨C b, by simp⟩)).isPrime⟩

theorem pt_inj (K : Type*) [Field K] : Function.Injective (pt K) := by
  intro a b h
  have h1 : (X - C a : K[X]) ∈ (pt K b).asIdeal := by
    rw [← h]; simp [pt]
  simp [pt] at h1
  exact (sub_eq_zero.1 h1).symm

theorem card_spec_le : #(PrimeSpectrum ℂ[X]) ≤ 𝔠 := by
  rw [← Cardinal.mk_complex]
  refine le_trans ?_ ((Polynomial.cardinalMk_le_max).trans (by
    rw [Cardinal.mk_complex]; exact max_le le_rfl Cardinal.aleph0_le_continuum))
  refine Cardinal.mk_le_of_injective
    (f := fun p : PrimeSpectrum ℂ[X] => Submodule.IsPrincipal.generator p.asIdeal) ?_
  intro p q h
  ext1
  rw [← Ideal.span_singleton_generator p.asIdeal, ← Ideal.span_singleton_generator q.asIdeal]
  simp only at h
  rw [h]

end OMA.S_mo_334336

open OMA.S_mo_334336 in
theorem OMA.solution : type_of% @OMA.S_mo_334336.main := by
  refine ⟨fun K _ _ _ hK => ?_, ?_⟩
  · have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    refine ⟨K, ⟨pt K, pt_inj K⟩, hK, ?_, fun a => ?_⟩
    · rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      have : PrimeSpectrum.vanishingIdeal (Set.range (⟨pt K, pt_inj K⟩ : K ↪ _)) = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [PrimeSpectrum.mem_vanishingIdeal] at hp
        have : ∀ a : K, p.eval a = (0 : K[X]).eval a := by
          intro a
          have := hp _ ⟨a, rfl⟩
          simpa [pt] using this
        rw [Polynomial.funext this]; exact Submodule.zero_mem _
      rw [this, PrimeSpectrum.zeroLocus_bot]
    · rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal]
      exact RingHom.ker_isMaximal_of_surjective _ (fun b => ⟨C b, by simp⟩)
  · rintro ⟨I, f, hI, -, -⟩
    have key := (Cardinal.lift_lt.2 hI).trans_le
      ((Cardinal.lift_mk_le_lift_mk_of_injective f.injective).trans
        (Cardinal.lift_le.2 card_spec_le))
    simp only [Cardinal.lift_continuum] at key
    exact lt_irrefl _ key
