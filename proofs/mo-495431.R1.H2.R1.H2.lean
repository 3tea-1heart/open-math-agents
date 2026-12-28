-- Credit: @longvvy
import OMAReductions.R_mo_495431_R1_H2_R1

open Module NumberField IntermediateField

namespace OMA.QuarticExtraction

/-- The three-cycles generate the alternating group, and each must lie in
any subgroup of index two because its square does. -/
private theorem index_ne_two (H : Subgroup (alternatingGroup (Fin 4))) : H.index ≠ 2 := by
  intro hi
  have htop : H = ⊤ := by
    apply top_unique
    rw [← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
    intro g hg
    change Equiv.Perm.IsThreeCycle (g : Equiv.Perm (Fin 4)) at hg
    have ho : orderOf g = 3 := (Subgroup.orderOf_coe g).symm.trans hg.orderOf
    apply (H.mul_mem_cancel_left (Subgroup.sq_mem_of_index_two hi g)).mp
    change g ^ 3 ∈ H
    rw [← ho, pow_orderOf_eq_one]
    exact H.one_mem
  simp [htop] at hi

variable {L : Type} [Field L] [NumberField L]

private theorem no_quadratic [IsGalois ℚ L]
    (e : Gal(L/ℚ) ≃* alternatingGroup (Fin 4)) (M : IntermediateField ℚ L) :
    finrank ℚ M ≠ 2 := by
  rw [finrank_eq_fixingSubgroup_index L]
  intro hi
  apply index_ne_two (M.fixingSubgroup.comap e.symm.toMonoidHom)
  rw [Subgroup.index_comap_of_surjective _ e.symm.surjective, hi]

private theorem quartic_no_intermediate (h : ∀ F : IntermediateField ℚ L, finrank ℚ F ≠ 2)
    (K : IntermediateField ℚ L) (hK : finrank ℚ K = 4) (M : IntermediateField ℚ K) :
    M = ⊥ ∨ M = ⊤ := by
  rw [← IntermediateField.finrank_eq_one_iff, ← IntermediateField.finrank_eq_one_iff_eq_top]
  by_contra! hn
  have hm : finrank ℚ M * finrank M K = 2 ^ 2 := by
    rw [finrank_mul_finrank, hK]
    rfl
  apply h (lift M)
  rw [← (liftAlgEquiv M).toLinearEquiv.finrank_eq]
  exact ((Nat.prime_two.mul_eq_prime_sq_iff hn.1 hn.2).mp hm).1

/-- Every conjugate of an element of K lies in the chosen complex image of L.
Thus the determinant of the integral basis matrix gives a square root in L. -/
private theorem discr_square_in_normal [Normal ℚ L] (K : IntermediateField ℚ L) :
    ∃ x : L, (discr K : L) = x ^ 2 := by
  classical
  let ι : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hconj (σ : K →ₐ[ℚ] ℂ) (a : K) : σ a ∈ ι.range := by
    apply ((IsIntegral.of_finite ℚ a).map σ).mem_range_algHom_of_minpoly_splits _ ι
    have hm : minpoly ℚ (σ a) = minpoly ℚ (a : L) :=
      (minpoly.algHom_eq σ σ.injective a).trans (IntermediateField.minpoly_eq a)
    rw [hm]
    exact Normal.splits' _
  have hentries (i j : K →+* ℂ) : ∃ y : L, ι y = basisMatrix K i j := by
    rw [basisMatrix, Matrix.of_apply, canonicalEmbedding.latticeBasis_apply]
    exact hconj (RingHom.equivRatAlgHom K ℂ j) (integralBasis K (equivReindex K i))
  choose b hb using hentries
  let B : Matrix (K →+* ℂ) (K →+* ℂ) L := Matrix.of b
  have hB : ι.toRingHom.mapMatrix B = basisMatrix K := by
    ext i j
    exact hb i j
  refine ⟨B.det, ι.toRingHom.injective ?_⟩
  rw [map_intCast, map_pow, RingHom.map_det, hB, discr_eq_basisMatrix_det_sq]

open Polynomial in
/-- A square root in L generates a field of degree at most two. With no quadratic
subfield it is rational, so an integer with such a root is an integer square. -/
private theorem square_descends (h : ∀ F : IntermediateField ℚ L, finrank ℚ F ≠ 2)
    {d : ℤ} {x : L} (hx : (d : L) = x ^ 2) : IsSquare d := by
  have hdiv : minpoly ℚ x ∣ X ^ 2 - C (d : ℚ) := by
    apply minpoly.dvd
    simp [hx]
  have hle : finrank ℚ ℚ⟮x⟯ ≤ 2 := by
    rw [adjoin.finrank (IsIntegral.of_finite ℚ x)]
    simpa only [natDegree_X_pow_sub_C] using
      natDegree_le_of_dvd hdiv (monic_X_pow_sub_C _ two_ne_zero).ne_zero
  have hone : finrank ℚ ℚ⟮x⟯ = 1 := by
    have := h ℚ⟮x⟯
    have := finrank_pos (R := ℚ) (M := ℚ⟮x⟯)
    omega
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp (finrank_adjoin_simple_eq_one_iff.mp hone)
  apply Rat.isSquare_intCast_iff.mp
  refine (isSquare_iff_exists_sq _).mpr ⟨q, (algebraMap ℚ L).injective ?_⟩
  rw [map_intCast, map_pow, hq, hx]

/-- Writing d = z², the tower formula gives |z|⁶ ∣ p⁸. The only possible
absolute values of z are 1 and p, and the discriminant bound excludes 1. -/
private theorem prime_square {p : ℕ} (hp : p.Prime) {d : ℤ}
    (hs : IsSquare d) (hlt : 2 < |d|) (hd : d.natAbs ^ 3 ∣ p ^ 8) :
    d = (p : ℤ) ^ 2 := by
  obtain ⟨z, rfl⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [Int.natAbs_pow, ← pow_mul] at hd
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp
    ((dvd_pow_self z.natAbs (by decide : 2 * 3 ≠ 0)).trans hd)
  rw [ha, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hd
  have hz : z ^ 2 = ((p : ℤ) ^ a) ^ 2 := by
    rw [← Nat.cast_pow, ← ha, Int.natCast_natAbs, sq_abs]
  have ha1 : a = 1 := by
    by_contra h
    have : a = 0 := by omega
    simp [hz, this] at hlt
  simpa [ha1] using hz

private theorem quartic_discr [IsGalois ℚ L] {p : ℕ} (hp : p.Prime)
    (h : ∀ F : IntermediateField ℚ L, finrank ℚ F ≠ 2)
    (hL : discr L = (p : ℤ) ^ 8) (K : IntermediateField ℚ L)
    (hK : finrank ℚ K = 4) (hLK : finrank K L = 3) : discr K = (p : ℤ) ^ 2 := by
  obtain ⟨x, hx⟩ := discr_square_in_normal K
  apply prime_square hp (square_descends h hx) (abs_discr_gt_two (by rw [hK]; decide))
  have ht := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [hL, Int.natAbs_pow, Int.natAbs_natCast, hLK] at ht
  rw [ht]
  exact dvd_mul_left _ _

end OMA.QuarticExtraction

open OMA.QuarticExtraction

theorem OMA.solution : OMA.R_mo_495431_R1_H2_R1.H2 := by
  intro p _k L _ _ _ _ hp _ _ _ _ hdeg hgal _ hdisc hgroup
  obtain ⟨e⟩ := hgroup
  have hno := no_quadratic e
  have hcard : 3 ∣ Nat.card Gal(L/ℚ) := by
    rw [IsGalois.card_aut_eq_finrank, hdeg]
    decide
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 hcard
  let K := fixedField (Subgroup.zpowers g)
  have hLK : finrank K L = 3 := by
    unfold K
    rw [finrank_fixedField_eq_card, Nat.card_zpowers, hg]
  have hK : finrank ℚ K = 4 := by
    have ht := finrank_mul_finrank ℚ K L
    rw [hLK, hdeg] at ht
    omega
  exact ⟨K, inferInstance, inferInstance, hK, quartic_discr hp hno hdisc K hK hLK,
    quartic_no_intermediate hno K hK⟩
