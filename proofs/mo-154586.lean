import OMAStatements.S_mo_154586

/-!
Proof for mo-154586: the germ of `⟨x, y⟩ ∩ ⟨z, w ^ 2 - x⟩` at the origin has tangent cone
`⟨x, y⟩ * ⟨x, z⟩ = ⟨x, y⟩ ∩ ⟨x, z⟩ ∩ Q3`, where `Q3 = ⟨x ^ 2, y, z⟩` is primary.
-/

namespace OMA.P154586
open MvPolynomial OMA.S_mo_154586 Ideal

abbrev S2 := MvPolynomial (Fin 2) ℂ

noncomputable def ψ1 : R →ₐ[ℂ] S2 := aeval ![0, 0, X 0, X 1]
noncomputable def ψ2 : R →ₐ[ℂ] S2 := aeval ![0, X 0, 0, X 1]
noncomputable def φ2 : R →ₐ[ℂ] S2 := aeval ![X 1 ^ 2, X 0, 0, X 1]
noncomputable def ψ3 : R →ₐ[ℂ] S2 := aeval ![X 0, 0, 0, X 1]
noncomputable def Q3 : Ideal R := comap ψ3.toRingHom (span {X 0 ^ 2})
noncomputable def J : Ideal R := span {X 0, X 1} * span {X 0, X 2}

/-- If `θ ∘ ψ` is the identity modulo `J`, then `J` contains what `θ ∘ ψ` sends into `J`. -/
lemma ker_le (ψ : R →ₐ[ℂ] S2) (a b : Fin 4) (J : Ideal R)
    (h : ∀ i, aeval ![X a, X b] (ψ (X i)) - X i ∈ J) (f : R) (hf : aeval ![X a, X b] (ψ f) ∈ J) :
    f ∈ J := by
  have e : (Quotient.mkₐ ℂ J).comp ((aeval ![X a, X b]).comp ψ) = Quotient.mkₐ ℂ J :=
    algHom_ext fun i => Ideal.Quotient.eq.mpr (h i)
  exact Quotient.eq_zero_iff_mem.mp <| (DFunLike.congr_fun e f).symm.trans <|
    Quotient.eq_zero_iff_mem.mpr hf

lemma L1 (f : R) (h : ψ1 f = 0) : f ∈ span {X 0, X 1} :=
  ker_le ψ1 2 3 _ (fun i => by fin_cases i <;> simp [ψ1, Submodule.mem_span_of_mem]) f (by simp [h])

lemma L2 (f : R) (h : ψ2 f = 0) : f ∈ span {X 0, X 2} :=
  ker_le ψ2 1 3 _ (fun i => by fin_cases i <;> simp [ψ2, Submodule.mem_span_of_mem]) f (by simp [h])

lemma QJ : RingHom.ker ψ1 ⊓ RingHom.ker ψ2 ⊓ Q3 ≤ J := by
  rintro f ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp (L2 f h2)
  replace h1 := L1 b (by simpa [ψ1, X_ne_zero] using h1)
  replace h3 : X 0 ∣ ψ3 a := by
    simpa [Q3, ψ3, mem_span_singleton, pow_two, mul_dvd_mul_iff_right, X_ne_zero] using h3
  refine add_mem (Submodule.mem_colon_singleton.mp (ker_le ψ3 0 3 (J.colon {X 0}) (fun i => ?_) a ?_))
    (mul_mem_mul h1 (subset_span (by simp)))
  · fin_cases i <;> simp [ψ3, J, Submodule.mem_colon_singleton]
    exacts [mul_mem_mul (subset_span (by simp)) (subset_span (by simp)),
      mul_mem_mul_rev (subset_span (by simp)) (subset_span (by simp))]
  · obtain ⟨c, hc⟩ := h3
    rw [hc, map_mul]
    exact mul_mem_right _ _ (Submodule.mem_colon_singleton.mpr (by
      simpa [J] using mul_mem_mul (subset_span (by simp)) (subset_span (by simp))))

lemma JT : J ≤ tangentCone (RingHom.ker ψ1 ⊓ RingHom.ker φ2) := by
  rw [J, span_mul_span', span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨uh, hu⟩ : u.IsHomogeneous 1 ∧ ψ1 u = 0 := by
    rcases hu with rfl | rfl <;> exact ⟨isHomogeneous_X _ _, by simp [ψ1]⟩
  obtain ⟨vh, w, wh, h⟩ : v.IsHomogeneous 1 ∧ ∃ w : R, w.IsHomogeneous 2 ∧ φ2 (v - w) = 0 := by
    rcases hv with rfl | rfl
    exacts [⟨isHomogeneous_X _ _, _, isHomogeneous_X_pow 3 2, by simp [φ2]⟩,
      ⟨isHomogeneous_X _ _, 0, isHomogeneous_zero _ _ _, by simp [φ2]⟩]
  refine subset_span ⟨u * (v - w), ⟨by simp [hu], by simp [h]⟩, 2, fun m hm => ?_, ?_⟩
  all_goals
    rw [mul_sub, map_sub, homogeneousComponent_of_mem (uh.mul vh),
      homogeneousComponent_of_mem (uh.mul wh)]
  · simp [show m ≠ 1 + 1 by omega, show m ≠ 1 + 2 by omega]
  · simp

lemma aev (h : Fin 4 → S2) (K : Ideal S2) (g : R) (H : ∀ m ∈ g.support, ∏ i, h i ^ m i ∈ K) :
    aeval h g ∈ K := by
  rw [aeval_def, eval₂_eq']
  exact sum_mem fun m hm => K.mul_mem_left _ (H m hm)

lemma TQ : tangentCone (RingHom.ker ψ1 ⊓ RingHom.ker φ2) ≤ RingHom.ker ψ1 ⊓ RingHom.ker ψ2 ⊓ Q3 := by
  rw [tangentCone, span_le]
  rintro _ ⟨f, ⟨h1, h2⟩, n, hlow, rfl⟩
  have A : ∀ m ∈ f.support, m 0 ≠ 0 ∨ m 1 ≠ 0 := fun m hm => by
    simpa using mem_ideal_span_X_image.mp
      (by simpa [Set.image_pair] using L1 f h1 : f ∈ span (X '' {0, 1})) m hm
  have B : ∀ m ∈ f.support, n ≤ m.degree := fun m hm => not_lt.mp fun h =>
    mem_support_iff.mp hm (by simpa [hlow _ h, eq_comm] using coeff_homogeneousComponent m.degree f m)
  have C : ∀ m ∈ (homogeneousComponent n f).support,
      (m 0 ≠ 0 ∨ m 1 ≠ 0) ∧ (m 2 = 0 → m 0 ≠ 0 ∧ (m 0 = 1 → m 1 ≠ 0)) := by
    intro m hm
    rw [support_homogeneousComponent, Finset.mem_filter] at hm
    obtain ⟨hm, rfl⟩ := hm
    refine ⟨A m hm, fun h0 => by_contra fun hc => mem_support_iff.mp hm ?_⟩
    have := congr(coeff (Finsupp.single 0 (m 1) + Finsupp.single 1 (2 * m 0 + m 3))
      $(show φ2 f = 0 from h2))
    have t : ∀ d : Fin 4 →₀ ℕ, algebraMap ℂ S2 (coeff d f) * ∏ i, ![X 1 ^ 2, X 0, 0, X 1] i ^ d i =
        monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (2 * d 0 + d 3))
          (if d 2 = 0 then coeff d f else 0) := by
      intro d
      rw [monomial_single_add, ← C_mul_X_pow_eq_monomial]
      simp [Fin.prod_univ_four, zero_pow_eq, algebraMap_eq]
      split_ifs <;> simp [pow_add, pow_mul] <;> ring
    rw [φ2, aeval_def, eval₂_eq', coeff_sum] at this
    simp only [t, coeff_monomial, coeff_zero] at this
    rw [Finset.sum_eq_single m, if_pos rfl, if_pos h0] at this
    · exact this
    · intro d hd hne
      split_ifs with he h2' <;> try rfl
      have e0 := congr($he 0)
      have e1 := congr($he 1)
      simp at e0 e1
      have := A d hd
      have := B d hd
      simp [Finsupp.degree_eq_sum, Fin.sum_univ_four] at this
      exact absurd (Finsupp.ext fun i => by fin_cases i <;> simp <;> omega) hne
    · exact fun h => (h hm).elim
  refine ⟨⟨mem_bot.mp (aev _ ⊥ _ fun m hm => ?_), mem_bot.mp (aev _ ⊥ _ fun m hm => ?_)⟩,
    show ψ3 _ ∈ span _ from aev _ _ _ fun m hm => ?_⟩
  · simpa [Fin.prod_univ_four, pow_eq_zero_iff', X_ne_zero] using (C m hm).1
  · have := C m hm
    simp [Fin.prod_univ_four, pow_eq_zero_iff', X_ne_zero]
    omega
  · rw [mem_span_singleton]
    by_cases h : m 1 = 0 ∧ m 2 = 0
    · have : 2 ≤ m 0 := by have := C m hm; omega
      simp [Fin.prod_univ_four, h, dvd_mul_of_dvd_left, pow_dvd_pow _ this]
    · rcases not_and_or.mp h with h | h <;> simp [Fin.prod_univ_four, h, zero_pow]

lemma dim2 (ψ : R →ₐ[ℂ] S2) (a b : Fin 4) (ha : ψ (X a) = X 0) (hb : ψ (X b) = X 1) :
    ringKrullDim (R ⧸ RingHom.ker ψ) = 2 := by
  have : Function.Surjective ψ := fun p => ⟨aeval ![X a, X b] p, by
    rw [← AlgHom.comp_apply, show ψ.comp (aeval ![X a, X b]) = AlgHom.id ℂ S2 from
      algHom_ext fun i => by fin_cases i <;> simp [ha, hb]]; rfl⟩
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective this).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

end OMA.P154586

open MvPolynomial OMA.P154586 Ideal in
theorem OMA.solution : type_of% @OMA.S_mo_154586.main := by
  have T := le_antisymm TQ (QJ.trans JT)
  have r : ∀ i, i ≠ 3 → X i ∈ Q3.radical := fun i hi =>
    ⟨2, by fin_cases i <;> simp [Q3, ψ3] at hi ⊢⟩
  refine ⟨RingHom.ker ψ1 ⊓ RingHom.ker φ2, RingHom.ker ψ1, RingHom.ker φ2, RingHom.ker ψ1, RingHom.ker ψ2, Q3, rfl,
    RingHom.ker_isPrime _, RingHom.ker_isPrime _,
    fun h => by simpa [φ2] using h (show X 0 ∈ RingHom.ker ψ1 by simp [ψ1]),
    fun h => by simpa [ψ1] using h (show X 2 ∈ RingHom.ker φ2 by simp [φ2]),
    dim2 ψ1 2 3 (by simp [ψ1]) (by simp [ψ1]), dim2 φ2 1 3 (by simp [φ2]) (by simp [φ2]),
    fun f hf => span_le.mpr (by rintro _ (rfl | rfl) <;> simp) (L1 f hf.1),
    T, fun h => ?_, RingHom.ker_isPrime _, RingHom.ker_isPrime _,
    fun h => by simpa [ψ2] using h (show X 1 ∈ RingHom.ker ψ1 by simp [ψ1]),
    fun h => by simpa [ψ1] using h (show X 2 ∈ RingHom.ker ψ2 by simp [ψ2]),
    IsPrimary.comap ?_ _,
    fun f hf => (span_le.mpr (by rintro _ (rfl | rfl) <;> exact r _ (by decide)) :
      span {X 0, X 1} ≤ Q3.radical) (L1 f hf),
    fun f hf => (span_le.mpr (by rintro _ (rfl | rfl) <;> exact r _ (by decide)) :
      span {X 0, X 2} ≤ Q3.radical) (L2 f hf)⟩
  · have : X 0 ∈ RingHom.ker ψ1 ⊓ RingHom.ker ψ2 := ⟨by simp [ψ1], by simp [ψ2]⟩
    rw [← h, T] at this
    have := this.2
    simp [Q3, ψ3, mem_span_singleton] at this
    have := (pow_dvd_pow_iff (m := 1) (X_ne_zero _) X_prime.not_isUnit).mp (by simpa using this)
    omega
  · refine isPrimary_iff.mpr ⟨?_, fun {a b} h => ?_⟩
    · rw [Ne, span_singleton_eq_top, isUnit_pow_iff two_ne_zero]
      exact X_prime.not_isUnit
    · rw [mem_span_singleton] at h ⊢
      by_cases hb : X 0 ∣ b
      · exact .inr ⟨2, mem_span_singleton.mpr (pow_dvd_pow_of_dvd hb 2)⟩
      · exact .inl (X_prime.pow_dvd_of_dvd_mul_right 2 hb h)
