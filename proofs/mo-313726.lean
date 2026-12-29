import OMAStatements.S_mo_313726
import Mathlib

namespace OMA_Helpers
open Matrix Module Submodule

lemma card_span {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    (Nat.card (ℤ_[p] ⧸ Ideal.span ({a} : Set ℤ_[p])) : ℝ) = ‖a‖⁻¹ := by
  have h1 : Ideal.span ({a} : Set ℤ_[p]) = RingHom.ker (PadicInt.toZModPow (p := p) a.valuation) := by
    rw [PadicInt.ker_toZModPow]
    conv_lhs => rw [PadicInt.unitCoeff_spec ha]
    rw [Ideal.span_singleton_mul_left_unit (Units.isUnit _)]
  rw [h1, Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) a.valuation))).toEquiv, Nat.card_zmod,
    PadicInt.norm_eq_zpow_neg_valuation ha]
  simp

lemma card_equiv {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Submodule ℤ_[p] (Fin n → ℤ_[p]))
    (e : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] N) :
    (Nat.card ((Fin n → ℤ_[p]) ⧸ N) : ℝ) =
      ‖LinearMap.det (N.subtype ∘ₗ (e : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] N))‖⁻¹ := by
  let b := Pi.basisFun ℤ_[p] (Fin n)
  have h : finrank ℤ_[p] N = finrank ℤ_[p] (Fin n → ℤ_[p]) := e.symm.finrank_eq
  let a := smithNormalFormCoeffs b h
  let b' := smithNormalFormTopBasis b h
  let ab := smithNormalFormBotBasis b h
  have ab_eq := smithNormalFormBotBasis_def b h
  let e' : (Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] N := b'.equiv ab (Equiv.refl _)
  let f := N.subtype ∘ₗ (e' : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] N)
  have ha : ∀ i, f (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : Fin n → ℤ_[p]) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet : LinearMap.det f = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1; ext i j
    rw [LinearMap.toMatrix_apply, ha, map_smul, Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases h : i = j
    · rw [h, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ h, Finsupp.single_eq_of_ne h]
  obtain ⟨u, hu⟩ := LinearMap.associated_det_comp_equiv N.subtype e e'
  have hn : ‖LinearMap.det (N.subtype ∘ₗ (e : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] N))‖ = ‖∏ i, a i‖ := by
    rw [← hdet, ← hu, norm_mul, PadicInt.norm_units, mul_one]
  rw [hn, Nat.card_congr (quotientEquivPiSpan N b h).toEquiv, Nat.card_pi, norm_prod,
    ← Finset.prod_inv_distrib, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => card_span (smithNormalFormCoeffs_ne_zero b h i)

lemma card_det {p : ℕ} [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ_[p]) (hA : A.det ≠ 0) :
    (OMA.S_mo_313726.padicTorsion p A : ℝ) = ‖A.det‖⁻¹ := by
  have hi : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Matrix.eq_zero_of_mulVec_eq_zero hA hx
  have := card_equiv (LinearMap.range A.mulVecLin) (LinearEquiv.ofInjective _ hi)
  rw [OMA.S_mo_313726.padicTorsion, this]
  have h2 : (LinearMap.range A.mulVecLin).subtype ∘ₗ
      (LinearEquiv.ofInjective _ hi : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] _) = Matrix.toLin' A := by
    ext; rfl
  rw [h2, LinearMap.det_toLin']

lemma contract {p : ℕ} [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ_[p])
    (x : Fin n → ℤ_[p]) : ‖A *ᵥ x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖∑ j, A i j * x j‖ ≤ ‖x‖
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x) fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (norm_le_pi_norm x j)

lemma iso_iff {p : ℕ} [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ_[p]) :
    ‖A.det‖ = 1 ↔ ∀ x : Fin n → ℤ_[p], ‖A *ᵥ x‖ = ‖x‖ := by
  constructor
  · intro h x
    refine le_antisymm (contract A x) ?_
    have hu : IsUnit A.det := PadicInt.isUnit_iff.2 h
    have := contract A⁻¹ (A *ᵥ x)
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at this
  · intro h
    by_contra hd
    have hd' : ‖A.det‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hd
    have key : ∀ r : ℤ_[p], IsLocalRing.residue ℤ_[p] r = 0 ↔ ‖r‖ < 1 := fun r => by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    have h0 : (A.map (IsLocalRing.residue ℤ_[p])).det = 0 := by
      have := RingHom.map_det (IsLocalRing.residue ℤ_[p]) A
      rw [RingHom.mapMatrix_apply] at this
      rw [← this, key]; exact hd'
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    choose w hw using fun i => IsLocalRing.residue_surjective (R := ℤ_[p]) (v i)
    have h1 : ‖A *ᵥ w‖ < 1 := by
      rw [pi_norm_lt_iff one_pos]
      intro i
      rw [← key, RingHom.map_mulVec]
      have : (IsLocalRing.residue ℤ_[p]) ∘ w = v := funext hw
      rw [this, hv0]; rfl
    rw [h, pi_norm_lt_iff one_pos] at h1
    exact hv (funext fun i => by rw [← hw i]; exact (key _).2 (h1 i))

lemma torsionAt_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) (p : ℕ) :
    (OMA.S_mo_313726.torsionAt p A : ℝ) = ((p ^ A.det.natAbs.factorization p : ℕ) : ℝ) := by
  unfold OMA.S_mo_313726.torsionAt
  split_ifs with hp
  · haveI : Fact p.Prime := ⟨hp⟩
    have hd : (A.map (Int.cast : ℤ → ℤ_[p])).det = (A.det : ℤ_[p]) :=
      (RingHom.map_det (Int.castRingHom ℤ_[p]) A).symm
    have hne : (A.map (Int.cast : ℤ → ℤ_[p])).det ≠ 0 := by
      rw [hd]; exact_mod_cast hA
    rw [card_det _ hne, hd, PadicInt.norm_def, PadicInt.coe_intCast]
    have := Padic.eq_padicNorm (p := p) (A.det : ℚ)
    rw [Rat.cast_intCast] at this
    rw [this, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hA), padicValRat.of_int, padicValInt,
      Nat.factorization_def _ hp]
    simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_313726.main := by
  refine ⟨fun p _ n A => ⟨contract A, fun hA => ?_⟩, fun n A hA => ?_⟩
  · have hc := card_det A hA
    have hpos : 0 < ‖A.det‖ := norm_pos_iff.2 hA
    refine ⟨?_, hc, ?_, ?_⟩
    · refine (Nat.card_ne_zero.1 (?_ : OMA.S_mo_313726.padicTorsion p A ≠ 0)).2
      intro h
      rw [h] at hc
      have := inv_pos.2 hpos
      rw [← hc] at this
      simp at this
    · rw [← iso_iff, ← Nat.cast_inj (R := ℝ), hc, Nat.cast_one, inv_eq_one]
    · have hcont : Continuous fun B : Matrix (Fin n) (Fin n) ℤ_[p] => ‖B.det - A.det‖ :=
        ((continuous_id.matrix_det).sub continuous_const).norm
      have hev : ∀ᶠ B in nhds A, ‖B.det - A.det‖ < ‖A.det‖ :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hA)
      filter_upwards [hev] with B hB
      have h1 : ‖B.det‖ = ‖A.det‖ := by
        have := PadicInt.norm_eq_of_norm_add_lt_right (z1 := B.det) (z2 := -A.det)
          (by rwa [norm_neg, ← sub_eq_add_neg])
        rwa [norm_neg] at this
      have hB0 : B.det ≠ 0 := norm_pos_iff.1 (h1 ▸ hpos)
      refine ⟨hB0, ?_⟩
      rw [← Nat.cast_inj (R := ℝ), hc, card_det B hB0, h1]
  · have hsub : (Function.mulSupport fun p : ℕ => (OMA.S_mo_313726.torsionAt p A : ℝ)) ⊆
        (A.det.natAbs.factorization.support : Set ℕ) := by
      intro p hp
      rw [Function.mem_mulSupport, torsionAt_eq A hA] at hp
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h
      apply hp
      simp [h]
    refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_congr rfl
      (fun p _ => torsionAt_eq A hA p), ← Nat.cast_prod]
    have h1 := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 hA)
    rw [Finsupp.prod] at h1
    have hd : (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
    rw [h1, OMA.S_mo_313726.realTorsion, Matrix.det_mul, Matrix.det_transpose, hd,
      Real.sqrt_mul_self_eq_abs, Nat.cast_natAbs, Int.cast_abs]
