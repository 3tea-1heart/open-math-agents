import OMAStatements.S_mo_152806

open NumberField Polynomial
open scoped ComplexConjugate

namespace OMA.S_mo_152806

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private lemma no_real_sqrt_neg_one (ρ : K →+* ℝ) (x : K) : x ^ 2 ≠ -1 := by
  intro hx
  have h := congrArg ρ hx
  rw [map_pow, map_neg, map_one] at h
  linarith [sq_nonneg (ρ x)]

-- 全实域添加一个平方根 i，即得到全虚二次扩张。
private lemma cm_extension (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsCMField L ∧ Nonempty (K →+* L) := by
  let φ : K →+* ℂ := Classical.choice inferInstance
  let ρ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  let f : K[X] := X ^ 2 - C (-1)
  have hirr : Irreducible f :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two (no_real_sqrt_neg_one ρ)
  let : Fact (Irreducible f) := ⟨hirr⟩
  let L := AdjoinRoot f
  have hd : Module.finrank K L = 2 :=
    (AdjoinRoot.powerBasis hirr.ne_zero).finrank.trans
      ((AdjoinRoot.powerBasis_dim hirr.ne_zero).trans natDegree_X_pow_sub_C)
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (hd.symm ▸ Nat.zero_lt_two)
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra.IsQuadraticExtension K L := ⟨hd⟩
  have hi : (AdjoinRoot.root f : L) ^ 2 = -1 := by
    calc
      (AdjoinRoot.root f : L) ^ 2 = AdjoinRoot.of f (-1) := root_X_pow_sub_C_pow 2 (-1 : K)
      _ = -1 := by rw [map_neg (AdjoinRoot.of f), map_one (AdjoinRoot.of f)]
  let : IsTotallyComplex L := ⟨fun v =>
    InfinitePlace.not_isReal_iff_isComplex.mp fun hv =>
      no_real_sqrt_neg_one (InfinitePlace.embedding_of_isReal hv) _ hi⟩
  exact ⟨L, inferInstance, inferInstance, IsCMField.ofCMExtension K L, ⟨algebraMap K L⟩⟩

-- 在 φ 上方的所有嵌入都给出同一个值，故除以扩张次数的相对迹实现共轭的下降。
private lemma trace_conj [Algebra K L] [IsCMField L] (φ : K →+* ℂ) (x : K) :
    φ (Algebra.trace K L (IsCMField.complexConj L (algebraMap K L x)) /
      (Module.finrank K L : K)) = conj (φ x) := by
  let : Algebra K ℂ := φ.toAlgebra
  have hval (ψ : L →ₐ[K] ℂ) :
      ψ (IsCMField.complexConj L (algebraMap K L x)) = conj (φ x) := by
    exact (IsCMField.complexEmbedding_complexConj L ψ.toRingHom _).trans
      (congrArg (fun z : ℂ => conj z) (ψ.commutes x))
  rw [map_div₀, map_natCast]
  change algebraMap K ℂ _ / _ = _
  rw [trace_eq_sum_embeddings ℂ]
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

private lemma descend [Algebra K L] [IsCMField L] :
    ∃! σ : K ≃ₐ[ℚ] K, ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x) := by
  let c := fun x : K => Algebra.trace K L (IsCMField.complexConj L (algebraMap K L x)) /
    (Module.finrank K L : K)
  let φ : K →+* ℂ := Classical.choice inferInstance
  have hc (x : K) : φ (c x) = conj (φ x) := trace_conj φ x
  have hi : Function.Involutive c := by
    intro x
    apply φ.injective
    rw [hc, hc, starRingEnd_self_apply]
  let σ : K ≃+* K :=
    { toFun := c
      invFun := c
      left_inv := hi
      right_inv := hi
      map_add' := fun a b => φ.injective (by rw [hc, map_add, map_add, map_add, hc, hc])
      map_mul' := fun a b => φ.injective (by rw [hc, map_mul, map_mul, map_mul, hc, hc]) }
  refine ⟨σ.toRatAlgEquiv, fun ψ x => trace_conj (L := L) ψ x, ?_⟩
  intro τ hτ
  exact AlgEquiv.ext fun x => φ.injective ((hτ φ x).trans (hc x).symm)

-- 非平凡共轭的固定域全实，且指数为二。这里不要求 K/ℚ 为 Galois 扩张。
private lemma classify (σ : K ≃ₐ[ℚ] K)
    (h : ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x)) :
    IsTotallyReal K ∨ IsCMField K := by
  have hs (φ : K →+* ℂ) : ComplexEmbedding.IsConj φ σ :=
    RingHom.ext fun x => (h φ x).symm
  by_cases he : σ = 1
  · left
    subst σ
    exact ⟨fun v => InfinitePlace.isReal_iff.mpr
      (ComplexEmbedding.isConj_one_iff.mp (hs v.embedding))⟩
  right
  let : IsTotallyComplex K := ⟨fun v => InfinitePlace.isComplex_iff.mpr
    ((ComplexEmbedding.isConj_ne_one_iff (hs v.embedding)).mp he)⟩
  let F := IntermediateField.fixedField (Subgroup.zpowers σ)
  let : IsTotallyReal F := by
    refine ⟨fun v => InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
    apply RingHom.ext
    intro x
    have hx : σ (x : K) = x :=
      (IntermediateField.mem_fixedField_iff _ _).mp x.property σ (Subgroup.mem_zpowers σ)
    have hv := (h (ComplexEmbedding.lift K v.embedding) (x : K)).symm
    rw [hx] at hv
    change conj (v.embedding x) = v.embedding x
    rwa [← ComplexEmbedding.lift_algebraMap_apply K v.embedding x]
  let φ : K →+* ℂ := Classical.choice inferInstance
  let : Algebra.IsQuadraticExtension F K := ⟨by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers,
      ComplexEmbedding.orderOf_isConj_two_of_ne_one (hs φ) he]⟩
  exact IsCMField.ofCMExtension F K

end OMA.S_mo_152806

open OMA.S_mo_152806 in
theorem OMA.solution : type_of% @OMA.S_mo_152806.main := by
  intro K _ _
  tfae_have 1 → 2 := by
    rintro (hr | hc)
    · exact cm_extension K
    · exact ⟨K, inferInstance, inferInstance, hc, ⟨RingHom.id K⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨L, _, _, hL, ⟨ι⟩⟩
    let := ι.toAlgebra
    exact descend (K := K) (L := L)
  tfae_have 3 → 1 := by
    rintro ⟨σ, hσ, _⟩
    exact classify σ hσ
  tfae_finish
