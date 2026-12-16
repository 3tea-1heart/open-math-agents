import OMAStatements.S_mo_261948
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Substitution

namespace OMA

open scoped BigOperators

lemma homogeneous_eval_scale {S σ : Type*} [CommSemiring S]
    {q : MvPolynomial σ S} {n : ℕ} (hq : q.IsHomogeneous n) (b : S) (v : σ → S) :
    MvPolynomial.eval (b • v) q = b ^ n * MvPolynomial.eval v q := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : (∑ i ∈ d.support, d i) = n := by
    have hw := hq (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  rw [hdeg]
  ac_rfl

noncomputable def seriesDehomVars (A : Type*) [CommRing A] : Fin 2 → PowerSeries (Polynomial A) :=
  (PowerSeries.X : PowerSeries (Polynomial A)) •
    ((PowerSeries.C : Polynomial A →+* PowerSeries (Polynomial A)) ∘ ![Polynomial.X, 1])

lemma seriesDehomVars_valid (A : Type*) [CommRing A] :
    MvPowerSeries.HasSubst (seriesDehomVars A) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  change PowerSeries.constantCoeff (PowerSeries.X * PowerSeries.C (![Polynomial.X, 1] i)) = 0
  simp

noncomputable def seriesDehom (A : Type*) [CommRing A] :
    MvPowerSeries (Fin 2) A →ₐ[A] PowerSeries (Polynomial A) :=
  MvPowerSeries.substAlgHom (seriesDehomVars_valid A)

set_option maxHeartbeats 1000000 in
lemma seriesDehom_lift {A : Type*} [CommRing A] (p : Polynomial A) :
    seriesDehom A (p.homogenize p.natDegree : MvPowerSeries (Fin 2) A) =
      PowerSeries.X ^ p.natDegree * PowerSeries.C p := by
  rw [seriesDehom, MvPowerSeries.substAlgHom_coe, MvPolynomial.aeval_def]
  let w : Fin 2 → Polynomial A := ![Polynomial.X, 1]
  let c : Polynomial A →+* PowerSeries (Polynomial A) := PowerSeries.C
  let f : A →+* PowerSeries (Polynomial A) := c.comp Polynomial.C
  have hf : algebraMap A (PowerSeries (Polynomial A)) = f := by
    ext x
    rw [PowerSeries.algebraMap_apply]
    rfl
  rw [hf]
  let q := p.homogenize p.natDegree
  change MvPolynomial.eval₂ f ((PowerSeries.X : PowerSeries (Polynomial A)) • (c ∘ w)) q = _
  have hq : ((MvPolynomial.map f) q).IsHomogeneous p.natDegree :=
    (p.isHomogeneous_homogenize (n := p.natDegree)).map f
  rw [MvPolynomial.eval₂_eq_eval_map, homogeneous_eval_scale hq]
  congr 1
  rw [← MvPolynomial.eval₂_eq_eval_map]
  change MvPolynomial.eval₂ (c.comp Polynomial.C) (c ∘ w) q = c p
  rw [← MvPolynomial.eval₂_comp_left]
  change c (MvPolynomial.aeval w q) = c p
  rw [Polynomial.aeval_homogenize_X_one p le_rfl]

lemma seriesDehom_mem {A : Type*} [CommRing A] (J : Ideal (Polynomial A))
    (p : Polynomial A) :
    (p.homogenize p.natDegree : MvPowerSeries (Fin 2) A) ∈
      RingHom.ker ((PowerSeries.map (Ideal.Quotient.mk J)).comp (seriesDehom A).toRingHom) ↔
      p ∈ J := by
  rw [RingHom.mem_ker, RingHom.comp_apply]
  change PowerSeries.map (Ideal.Quotient.mk J)
    (seriesDehom A (p.homogenize p.natDegree : MvPowerSeries (Fin 2) A)) = 0 ↔ p ∈ J
  rw [seriesDehom_lift]
  constructor
  · intro h
    have hh := congrArg (PowerSeries.coeff p.natDegree) h
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [PowerSeries.coeff_map] using hh)
  · intro h
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr h]

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_261948.main := by
  classical
  intro A _ h
  let hB : IsNoetherianRing (MvPowerSeries (Fin 2) A) := by
    have hOne := isNoetherianRing_of_ringEquiv (PowerSeries A)
      (MvPowerSeries.renameEquiv A (Equiv.ofUnique Unit (Fin 1))).toRingEquiv
    exact isNoetherianRing_of_ringEquiv (PowerSeries (MvPowerSeries (Fin 1) A))
      (MvPowerSeries.finSuccEquiv A 1).toRingEquiv.symm
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  let lift (p : I) : MvPowerSeries (Fin 2) A :=
    ((p : Polynomial A).homogenize (p : Polynomial A).natDegree : MvPowerSeries (Fin 2) A)
  let L := Ideal.span (Set.range lift)
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing L
  have hs' : (↑s : Set (MvPowerSeries (Fin 2) A)) ⊆
      Submodule.span (MvPowerSeries (Fin 2) A) (Set.range lift) := by
    change (↑s : Set (MvPowerSeries (Fin 2) A)) ⊆ L
    rw [← hs]
    exact Ideal.subset_span
  obtain ⟨t, ht, hst⟩ := Submodule.subset_span_finite_of_subset_span hs'
  have hL : L ≤ Ideal.span (↑t : Set (MvPowerSeries (Fin 2) A)) := by
    rw [← hs]
    exact Ideal.span_le.mpr hst
  have hx (a : t) : ∃ p : I, lift p = a := ht a.property
  choose g hg using hx
  let u : Finset (Polynomial A) := Finset.univ.image (fun a : t => (g a : Polynomial A))
  let J := Ideal.span (↑u : Set (Polynomial A))
  have hker : Ideal.span (↑t : Set (MvPowerSeries (Fin 2) A)) ≤
      RingHom.ker ((PowerSeries.map (Ideal.Quotient.mk J)).comp (seriesDehom A).toRingHom) := by
    apply Ideal.span_le.mpr
    intro x hx
    let a : t := ⟨x, hx⟩
    change (a : MvPowerSeries (Fin 2) A) ∈ _
    rw [← hg a]
    apply (seriesDehom_mem J (g a)).mpr
    apply Ideal.subset_span
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  refine ⟨u, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · intro p hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hp
    exact (g a).property
  · intro p hp
    apply (seriesDehom_mem J p).mp
    apply hker
    apply hL
    exact Ideal.subset_span (Set.mem_range_self (⟨p, hp⟩ : I))
