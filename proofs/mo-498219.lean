import OMAStatements.S_mo_498219
import Mathlib

section
open OMA.S_mo_498219 MvPolynomial PowerSeries Finset Module

variable {K : Type*} [Field K] {n d : ℕ} (I : Ideal (MvPolynomial (Fin n) K))

noncomputable def hilb : ℤ⟦X⟧ :=
  .mk fun q => finrank K (gradedPiece I q)

instance (q : ℕ) : Module.Finite K (gradedPiece I q) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg (Fin n) K q).map _)

lemma hilb_sup (hI : IsHomogeneousIdeal I) {f : MvPolynomial (Fin n) K} {e : ℕ}
    (hf : f.IsHomogeneous e) (hreg : ∀ a, f * a ∈ I → a ∈ I) :
    hilb (I ⊔ Ideal.span {f}) = (1 - PowerSeries.X ^ e) * hilb I := by
  ext q
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [hilb, coeff_mk]
  let φ := (Ideal.Quotient.factorₐ K (le_sup_left : I ≤ I ⊔ Ideal.span {f})).toLinearMap
  let m := LinearMap.mulLeft K (Ideal.Quotient.mk I f)
  have hm : Function.Injective m := (injective_iff_map_eq_zero m).mpr fun x hx => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [m, LinearMap.mulLeft_apply, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
    exact hreg a hx
  have himg : gradedPiece (I ⊔ Ideal.span {f}) q = (gradedPiece I q).map φ := by
    rw [gradedPiece, gradedPiece, ← Submodule.map_comp]; rfl
  have hker : gradedPiece I q ⊓ LinearMap.ker φ =
      if e ≤ q then (gradedPiece I (q - e)).map m else ⊥ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, hx⟩
      obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hb
      have : Ideal.Quotient.mk I (i + f * a) =
          Ideal.Quotient.mk I (homogeneousComponent q (f * a)) := by
        rw [← homogeneousComponent_eq_self hp, map_add, map_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hI i hi q), zero_add]
      have comp : homogeneousComponent q (f * a) =
          if e ≤ q then f * homogeneousComponent (q - e) a else 0 := by
        let := MvPolynomial.gradedAlgebra (σ := Fin n) (R := K)
        simpa only [← decomposition.decompose'_apply, DirectSum.Decomposition.decompose'_eq] using
          DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule (Fin n) K) (b := a) q hf
      change Ideal.Quotient.mk I (i + f * a) ∈ _
      rw [this, comp]
      split_ifs
      · exact ⟨_, ⟨_, homogeneousComponent_isHomogeneous (q - e) a, rfl⟩, (map_mul _ _ _).symm⟩
      · simp
    · split_ifs with h
      · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨⟨f * a, Nat.add_sub_of_le h ▸ hf.mul ha, map_mul (Ideal.Quotient.mk I) f a⟩,
          Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩))⟩
      · exact bot_le
  have dim := (φ.domRestrict (gradedPiece I q)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← himg, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hker] at dim
  split_ifs with h
  · rw [if_pos h, ← (Submodule.equivMapOfInjective m hm _).finrank_eq] at dim
    exact eq_sub_of_add_eq (mod_cast dim)
  · rw [if_neg h, finrank_bot] at dim
    rw [sub_zero]
    exact_mod_cast dim

lemma hilb_prefix (f : Fin d → MvPolynomial (Fin n) K) (hI : IsHomogeneousIdeal I)
    (hf : ∀ i, ∃ e, 0 < e ∧ (f i).IsHomogeneous e)
    (hreg : ∀ i a, f i * a ∈ prefixIdeal I f i.val → a ∈ prefixIdeal I f i.val)
    (j : ℕ) (hj : j ≤ d) : ∃ p : Polynomial ℤ, p.Monic ∧
      hilb (prefixIdeal I f j) = (p : ℤ⟦X⟧) * (1 - PowerSeries.X) ^ j * hilb I := by
  have hom (j : ℕ) : IsHomogeneousIdeal (prefixIdeal I f j) := fun a ha q => by
    let := MvPolynomial.gradedAlgebra (σ := Fin n) (R := K)
    refine homogeneousComponent_mem_of_mem (Ideal.IsHomogeneous.sup
      (fun q a ha => (decomposition.decompose'_apply a q).symm ▸ hI a ha q)
      (Ideal.homogeneous_span _ _ ?_)) ha q
    rintro _ ⟨i, _, rfl⟩
    exact (hf i).imp fun _ => And.right
  induction j with
  | zero => exact ⟨1, Polynomial.monic_one, by simp [prefixIdeal]⟩
  | succ j ih =>
    obtain ⟨p, hp, hs⟩ := ih (by omega)
    obtain ⟨e, he, hfe⟩ := hf ⟨j, hj⟩
    have : {a | ∃ i : Fin d, i.val < j + 1 ∧ a = f i} =
        {a | ∃ i : Fin d, i.val < j ∧ a = f i} ∪ {f ⟨j, hj⟩} := by
      ext a
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or]
      exact or_congr_right ⟨fun ⟨i, h, ha⟩ => ha.trans (congrArg f (Fin.ext h)),
        fun h => ⟨⟨j, hj⟩, rfl, h⟩⟩
    refine ⟨p * ∑ k ∈ range e, Polynomial.X ^ k, hp.mul (Polynomial.monic_geom_sum_X he.ne'), ?_⟩
    have h1 := congrArg ((↑) : Polynomial ℤ → ℤ⟦X⟧) (geom_sum_mul_neg Polynomial.X e)
    push_cast at h1
    rw [prefixIdeal, this, Ideal.span_union, ← sup_assoc, ← prefixIdeal,
      hilb_sup _ (hom j) hfe (hreg ⟨j, hj⟩), hs, ← h1, Polynomial.coe_mul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_498219.main := by
  intro K _ n d I h f hproper hhom ⟨hdeg, hreg, _⟩ hcoeff hsym ⟨s, hs, habove, hsocle⟩
  obtain ⟨p, hp, hseries⟩ := hilb_prefix I f hhom hdeg hreg d le_rfl
  have hn : (h : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ d * hilb I := by
    ext q
    have c (j : ℕ) : PowerSeries.coeff j ((1 - PowerSeries.X : ℤ⟦X⟧) ^ d) =
        (-1) ^ j * d.choose j := by
      have := coeff_rescale (((1 + Polynomial.X) ^ d : Polynomial ℤ) : ℤ⟦X⟧) (-1) j
      rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow] at this
      simpa [rescale_neg_one_X, ← sub_eq_add_neg] using this
    rw [Polynomial.coeff_coe, hcoeff, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [c, hilb, coeff_mk]
    refine sum_subset (fun j hj => by simp at hj ⊢; omega) fun j hj hn => ?_
    simp [Nat.choose_eq_zero_of_lt (show d < j by simp at hj hn; omega)]
  have := Ideal.Quotient.nontrivial_iff.mpr hproper
  have h1 : finrank K (gradedPiece I 0) = 1 := by
    rw [gradedPiece, homogeneousSubmodule_zero, Submodule.map_one, Submodule.one_eq_span,
      finrank_span_singleton one_ne_zero]
  have h0 : h.coeff 0 = 1 := by simp [hcoeff 0, h1]
  have hm := hp.mul ((hsym _ le_rfl).trans (by rwa [Nat.sub_self]) : h.Monic)
  rw [mul_assoc, ← hn, ← Polynomial.coe_mul] at hseries
  have c (q) : (p * h).coeff q = finrank K (gradedPiece (prefixIdeal I f d) q) := by
    rw [← Polynomial.coeff_coe, ← hseries]; exact coeff_mk ..
  have top : (p * h).natDegree = s := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [c, habove j hj]; simp)
    (by rw [c]; exact_mod_cast mt Submodule.finrank_eq_zero.mp hs)
  have := hm.coeff_natDegree
  rw [top, c] at this
  rw [hsocle]
  exact_mod_cast this

end
