import OMAStatements.S_mo_76628_c2
open OMA.S_mo_76628_c2 NumberField
namespace OMA.P_mo_76628_c2

section
variable {L : Type} [Field L] [NumberField L] {n : ℕ} {m : Fin n → ℤ} {r : Fin n → L}

lemma flip (hr : ∀ j, r j ^ 2 = (m j : L)) (σ : L ≃ₐ[ℚ] L) (j : Fin n) :
    σ (r j) = r j ∨ σ (r j) = - r j := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hr, map_intCast]

lemma hom_ext {A : Type*} [Field A] [Algebra ℚ A]
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (f g : L →ₐ[ℚ] A)
    (h : ∀ j, f (r j) = g (r j)) : f = g := by
  have := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (S := (⊤ : IntermediateField ℚ L)) (s := Set.range r) htop.symm
    (φ₁ := f.comp (⊤ : IntermediateField ℚ L).val) (φ₂ := g.comp (⊤ : IntermediateField ℚ L).val)
    (by
      rintro _ ⟨j, rfl⟩
      exact h j)
  ext x
  exact DFunLike.congr_fun this ⟨x, trivial⟩

lemma abelian [IsGalois ℚ L] (hr : ∀ j, r j ^ 2 = (m j : L))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) : IsAbelianGalois ℚ L := by
  have : IsMulCommutative Gal(L/ℚ) := by
    refine ⟨⟨fun s t => ?_⟩⟩
    have : ((s * t : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L) = ((t * s : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L) := by
      apply hom_ext htop
      intro j
      rcases flip hr s j with h | h <;> rcases flip hr t j with h' | h' <;>
        simp [AlgEquiv.mul_apply, h, h']
    ext x
    exact DFunLike.congr_fun this x
  exact { }

lemma inertia_trivial (hr : ∀ j, r j ^ 2 = (m j : L))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (h4 : ∀ j, m j % 4 = 1) (hcop : ∀ i j, i ≠ j → IsCoprime (m i) (m j))
    (hne : ∀ j, r j ≠ 0)
    (P : Ideal (𝓞 L)) [hP : P.IsPrime] (σ : L ≃ₐ[ℚ] L) (hD : σ (∏ j, r j) = ∏ j, r j)
    (hσ : ∀ x : 𝓞 L, ∀ y : 𝓞 L, (y : L) = σ x - x → y ∈ P) : σ = 1 := by
  have hint : ∀ j, IsIntegral ℤ ((1 + r j) / 2) := by
    intro j
    obtain ⟨k, hk⟩ : ∃ k, m j = 4 * k + 1 := ⟨m j / 4, by have := h4 j; omega⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C k, by monicity!, ?_⟩
    have := hr j
    rw [hk] at this
    push_cast at this
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [eq_intCast]
    linear_combination this / 4
  have key : ∀ j, σ (r j) ≠ r j → (m j : 𝓞 L) ∈ P := by
    intro j hj
    have h1 := (flip hr σ j).resolve_left hj
    have hrint : IsIntegral ℤ (r j) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (m j), by monicity!, ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp only [eq_intCast, hr, sub_self]
    have h2 : -(⟨r j, hrint⟩ : 𝓞 L) ∈ P := by
      apply hσ ⟨_, hint j⟩
      change -(r j) = σ ((1 + r j) / 2) - (1 + r j) / 2
      rw [map_div₀, map_add, map_one, map_ofNat, h1]
      ring
    have h3 : (m j : 𝓞 L) = -(⟨r j, hrint⟩ : 𝓞 L) * -(⟨r j, hrint⟩ : 𝓞 L) := by
      apply RingOfIntegers.ext
      change ((m j : 𝓞 L) : L) = - r j * - r j
      simp [← hr]
      ring
    rw [h3]
    exact P.mul_mem_left _ h2
  have huniq : ∀ i j, σ (r i) ≠ r i → σ (r j) ≠ r j → i = j := by
    intro i j hi hj
    by_contra hij
    obtain ⟨a, b, hab⟩ := hcop i j hij
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : 𝓞 L) = a * m i + b * m j := by exact_mod_cast hab.symm
    rw [this]
    exact P.add_mem (P.mul_mem_left _ (key i hi)) (P.mul_mem_left _ (key j hj))
  have hall : ∀ j, σ (r j) = r j := by
    intro j
    by_contra hj
    have h1 := (flip hr σ j).resolve_left hj
    have h2 : ∀ i ∈ Finset.univ.erase j, σ (r i) = r i := by
      intro i hi
      by_contra h
      exact (Finset.ne_of_mem_erase hi) (huniq i j h hj)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun i => r i) (Finset.mem_univ j), Finset.prod_congr rfl h2, h1] at hD
    have h3 : ∏ i ∈ Finset.univ.erase j, r i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne i
    have h4 := mul_right_cancel₀ h3 hD
    apply hne j
    linear_combination (-1/2) * h4
  have : (σ : L →ₐ[ℚ] L) = ((1 : L ≃ₐ[ℚ] L) : L →ₐ[ℚ] L) := hom_ext htop _ _ (by simpa using hall)
  ext x
  exact DFunLike.congr_fun this x

lemma finite_unram [IsGalois ℚ L] (hr : ∀ j, r j ^ 2 = (m j : L))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (h4 : ∀ j, m j % 4 = 1) (hcop : ∀ i j, i ≠ j → IsCoprime (m i) (m j))
    (hne : ∀ j, r j ≠ 0) (K : IntermediateField ℚ L) (hD : ∏ j, r j ∈ K)
    (P : Ideal (𝓞 L)) [hP : P.IsPrime] (hP0 : P ≠ ⊥) : Algebra.IsUnramifiedAt (𝓞 K) P := by
  have hK : P.under (𝓞 K) ≠ ⊥ := by
    intro h
    exact hP0 (Ideal.eq_bot_of_comap_eq_bot h)
  have : PerfectField (P.under (𝓞 K)).ResidueField := inferInstance
  rw [← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 K)) P Gal(L/K),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) (P.under (𝓞 K)) P,
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun s t => ?_⟩, ⟨1⟩⟩
  have hs : ∀ s : P.inertia Gal(L/K), s = 1 := by
    rintro ⟨s, hs⟩
    have := inertia_trivial hr htop h4 hcop hne P (s.restrictScalars ℚ)
      (by simpa using s.commutes ⟨_, hD⟩) (by
        intro x y hxy
        have h := hs x
        have : y = s • x - x := by
          apply RingOfIntegers.ext
          rw [hxy]
          rfl
        rw [this]
        exact h)
    ext x
    exact DFunLike.congr_fun this x
  rw [hs s, hs t]
end
section
variable {L : Type} [Field L] [NumberField L]

lemma finrank_two {x : L} {d : ℤ} (hx : x ^ 2 = (d : L)) (hd : ¬ IsSquare d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) = 2 := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
    rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
    intro b hb
    exact hd (Rat.isSquare_intCast_iff.mp ⟨b, by rw [← hb]; ring⟩)
  rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x),
    ← minpoly.eq_of_irreducible_of_monic hirr (by simp [hx]) (by monicity!)]
  exact Polynomial.natDegree_X_pow_sub_C

lemma form {x : L} {a : ℤ} (hx : x ^ 2 = (a : L)) {y : L}
    (hy : y ∈ IntermediateField.adjoin ℚ {x}) : ∃ u v : ℚ, y = u + v * x := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)] at hy
  induction hy using Algebra.adjoin_induction with
  | mem z hz => exact ⟨0, 1, by simp_all⟩
  | algebraMap q => exact ⟨q, 0, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨u, v, rfl⟩ := h1
    obtain ⟨u', v', rfl⟩ := h2
    exact ⟨u + u', v + v', by push_cast; ring⟩
  | mul y z _ _ h1 h2 =>
    obtain ⟨u, v, rfl⟩ := h1
    obtain ⟨u', v', rfl⟩ := h2
    exact ⟨u * u' + v * v' * a, u * v' + v * u', by push_cast; linear_combination (v * v' : L) * hx⟩

lemma notmem {x y : L} {a b : ℤ} (hx : x ^ 2 = (a : L)) (hy : y ^ 2 = (b : L))
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    y ∉ IntermediateField.adjoin ℚ {x} := by
  intro h
  obtain ⟨u, v, rfl⟩ := form hx h
  have h1 : ((2 * u * v : ℚ) : L) * x = ((b - u ^ 2 - v ^ 2 * a : ℚ) : L) := by
    push_cast
    linear_combination hy - (v : L) ^ 2 * hx
  by_cases h0 : 2 * u * v = 0
  · rw [h0] at h1
    have h2 : b - u ^ 2 - v ^ 2 * a = (0 : ℚ) := by
      have : ((b - u ^ 2 - v ^ 2 * a : ℚ) : L) = 0 := by rw [← h1]; simp
      exact_mod_cast this
    rcases mul_eq_zero.mp h0 with h3 | h3
    · have h3 : u = 0 := by simpa using h3
      apply hab
      rw [← Rat.isSquare_intCast_iff]
      exact ⟨v * a, by push_cast; subst h3; linear_combination (a : ℚ) * h2⟩
    · apply hb
      rw [← Rat.isSquare_intCast_iff]
      exact ⟨u, by subst h3; linear_combination h2⟩
  · have h0' : ((2 * u * v : ℚ) : L) ≠ 0 := by exact_mod_cast h0
    apply ha
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨(b - u ^ 2 - v ^ 2 * a) / (2 * u * v), ?_⟩
    have h4 : x = (((b - u ^ 2 - v ^ 2 * a) / (2 * u * v) : ℚ) : L) := by
      rw [Rat.cast_div, ← h1]
      field_simp
    have h5 : (((b - u ^ 2 - v ^ 2 * a) / (2 * u * v) : ℚ) : L) ^ 2 = ((a : ℚ) : L) := by
      rw [← h4, hx]; simp
    have h6 : (((b - u ^ 2 - v ^ 2 * a) / (2 * u * v) : ℚ)) ^ 2 = (a : ℚ) := by exact_mod_cast h5
    rw [← pow_two]
    exact h6.symm

variable {n : ℕ} {m : Fin n → ℤ} {r : Fin n → L}

lemma count [IsGalois ℚ L] (hr : ∀ j, r j ^ 2 = (m j : L))
    (h1 : ∀ j, ¬ IsSquare (m j)) (h2 : ∀ i j, i ≠ j → ¬ IsSquare (m i * m j)) :
    n ≤ 2 ^ Module.finrank ℚ L := by
  classical
  have hinj : Function.Injective fun j =>
      ((IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)
        (IntermediateField.adjoin ℚ {r j})).ofDual : Set Gal(L/ℚ)) := by
    intro i j hij
    by_contra hne
    have h3 : IntermediateField.adjoin ℚ {r i} = IntermediateField.adjoin ℚ {r j} := by
      apply (IsGalois.intermediateFieldEquivSubgroup (F := ℚ) (E := L)).injective
      apply OrderDual.ofDual.injective
      exact SetLike.coe_injective hij
    apply notmem (hr i) (hr j) (h1 i) (h1 j) (h2 i j hne)
    rw [h3]
    exact IntermediateField.mem_adjoin_simple_self ℚ _
  have hc := Nat.card_le_card_of_injective _ hinj
  rw [← IsGalois.card_aut_eq_finrank ℚ L]
  have : Fintype Gal(L/ℚ) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card] using hc

lemma tot_real (hr : ∀ j, r j ^ 2 = (m j : L))
    (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤) (hpos : ∀ j, 0 < m j) :
    IsTotallyReal L := by
  refine ⟨fun w => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  have : (ComplexEmbedding.conjugate w.embedding).toRatAlgHom = w.embedding.toRatAlgHom := by
    apply hom_ext htop
    intro j
    change (starRingEnd ℂ) (w.embedding (r j)) = w.embedding (r j)
    have h : w.embedding (r j) ^ 2 = ((m j : ℝ) : ℂ) := by rw [← map_pow, hr]; simp
    rw [Complex.conj_eq_iff_im]
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at h1 h2
    have h3 : (0 : ℝ) < m j := by exact_mod_cast hpos j
    by_contra h0
    have : (w.embedding (r j)).re = 0 := by
      apply mul_right_cancel₀ h0
      linarith
    rw [this] at h1
    nlinarith [sq_nonneg (w.embedding (r j)).im]
  ext x
  exact DFunLike.congr_fun this x

lemma tot_complex {K : Type} [Field K] [NumberField K] {x : K} {d : ℤ} (hx : x ^ 2 = (d : K))
    (hd : d < 0) : IsTotallyComplex K := by
  refine ⟨fun w => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  intro h
  have h0 := DFunLike.congr_fun h x
  change (starRingEnd ℂ) (w.embedding x) = w.embedding x at h0
  rw [Complex.conj_eq_iff_real] at h0
  obtain ⟨t, ht⟩ := h0
  have h1 : w.embedding x ^ 2 = ((d : ℝ) : ℂ) := by rw [← map_pow, hx]; simp
  rw [ht] at h1
  have h2 : t ^ 2 = (d : ℝ) := by exact_mod_cast h1
  have h3 : (d : ℝ) < 0 := by exact_mod_cast hd
  nlinarith [sq_nonneg t]
end
lemma nonsq {n : ℕ} {m : Fin n → ℤ} {q : Fin n → ℕ} (hq : ∀ j, (q j).Prime)
    (hinj : Function.Injective q) (hm : ∀ j, (m j).natAbs = q j) (S : Finset (Fin n))
    (hS : S.Nonempty) : ¬ IsSquare (∏ j ∈ S, m j) := by
  rintro ⟨s, hs⟩
  obtain ⟨j, hj⟩ := hS
  have h1 : ∏ i ∈ S, q i = s.natAbs * s.natAbs := by
    rw [← Int.natAbs_mul, ← hs, ← Int.natAbsHom_apply, map_prod]
    exact Finset.prod_congr rfl fun i _ => (hm i).symm
  rw [← Finset.mul_prod_erase _ _ hj] at h1
  have h2 : q j ∣ s.natAbs := by
    have : q j ∣ s.natAbs * s.natAbs := ⟨_, h1.symm⟩
    exact ((hq j).dvd_mul.mp this).elim id id
  obtain ⟨t, ht⟩ := h2
  have h3 : ∏ i ∈ S.erase j, q i = q j * (t * t) := by
    apply Nat.eq_of_mul_eq_mul_left (hq j).pos
    rw [h1, ht]; ring
  have h4 : q j ∣ ∏ i ∈ S.erase j, q i := ⟨_, h3⟩
  obtain ⟨i, hi, hd⟩ := ((hq j).prime.dvd_finsetProd_iff _).mp h4
  exact Finset.ne_of_mem_erase hi (hinj ((Nat.prime_dvd_prime_iff_eq (hq j) (hq i)).mp hd)).symm

lemma field_aux (k Ω : Type) [Field k] [CharZero k] [Field Ω] [CharZero Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic k Ω] {n : ℕ} (m : Fin n → ℤ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (_ : IsGalois k L) (r : Fin n → L), (∀ j, r j ^ 2 = (m j : L)) ∧
      IntermediateField.adjoin k (Set.range r) = ⊤ := by
  have hex : ∀ j, ∃ z : Ω, z ^ 2 = (m j : Ω) := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose ρ hρ using hex
  let F : IntermediateField k (Ω) := IntermediateField.adjoin k (Set.range ρ)
  have hfd : FiniteDimensional k F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hmem : ∀ j, ρ j ∈ F := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : IsAlgClosure k Ω := ⟨inferInstance, inferInstance⟩
  have : Normal k Ω := IsAlgClosure.normal k Ω
  have hnorm : Normal k F := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have : σ (ρ j) = ρ j ∨ σ (ρ j) = - ρ j := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hρ, map_intCast]
    change σ (ρ j) ∈ F
    rcases this with h | h <;> rw [h]
    · exact hmem j
    · exact F.neg_mem (hmem j)
  have hgal : IsGalois k F := { }
  let r : Fin n → F := fun j => ⟨ρ j, hmem j⟩
  have hr : ∀ j, r j ^ 2 = (m j : F) := by
    intro j
    apply Subtype.ext
    change ρ j ^ 2 = ((m j : F) : Ω)
    rw [hρ]; simp
  have htop : IntermediateField.adjoin k (Set.range r) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
      ← Set.range_comp]
    rfl
  exact ⟨F, inferInstance, inferInstance, inferInstance, hfd, hgal, r, hr, htop⟩

lemma field_exists {n : ℕ} (m : Fin n → ℤ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : IsGalois ℚ L) (r : Fin n → L), (∀ j, r j ^ 2 = (m j : L)) ∧
      IntermediateField.adjoin ℚ (Set.range r) = ⊤ :=
  @field_aux ℚ (AlgebraicClosure ℚ) _ _ _ _ (AlgebraicClosure.instAlgebra ℚ) _
    (AlgebraicClosure.isAlgebraic ℚ) n m

lemma main_aux {n : ℕ} {m : Fin n → ℤ} {q : Fin n → ℕ} (hq : ∀ j, (q j).Prime)
    (hinj : Function.Injective q) (hm : ∀ j, (m j).natAbs = q j)
    (h4 : ∀ j, m j % 4 = 1) (hinf : (∀ j, 0 < m j) ∨ ∏ j, m j < 0) (N : ℕ)
    (hn : 2 ^ (2 * N + 2) < n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧
      ((∀ j, 0 < m j) → IsTotallyReal K) ∧ (∏ j, m j < 0 → IsTotallyComplex K) ∧
      DegreeExceeds K N := by
  classical
  have hsq := nonsq hq hinj hm
  have hcop : ∀ i j, i ≠ j → IsCoprime (m i) (m j) := by
    intro i j hij
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, hm, hm]
    exact (Nat.coprime_primes (hq i) (hq j)).mpr (hinj.ne hij)
  obtain ⟨F, _, _, a, hfd, hgal, r, hr, htop⟩ := field_exists m
  obtain rfl : a = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have hnf : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hfd }
  have hne : ∀ j, r j ≠ 0 := by
    intro j h
    have := hr j
    rw [h] at this
    have h0 : m j = 0 := by
      have : ((m j : ℤ) : F) = 0 := by rw [← this]; simp
      exact_mod_cast this
    have := h4 j
    rw [h0] at this
    norm_num at this
  have hx : (∏ j, r j) ^ 2 = ((∏ j, m j : ℤ) : F) := by
    rw [← Finset.prod_pow, Int.cast_prod]
    exact Finset.prod_congr rfl fun j _ => hr j
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {∏ j, r j}
  have hxK : ∏ j, r j ∈ K := IntermediateField.mem_adjoin_simple_self ℚ _
  have : Nonempty (Fin n) := ⟨⟨0, (Nat.zero_le _).trans_lt hn⟩⟩
  have hK2 : Module.finrank ℚ K = 2 := finrank_two hx (hsq _ Finset.univ_nonempty)
  have hdeg : N < Module.finrank K F := by
    have h1 := count hr (fun j => by simpa using hsq {j} (Finset.singleton_nonempty j))
      (fun i j hij => by simpa [Finset.prod_pair hij] using hsq {i, j} (Finset.insert_nonempty _ _))
    have h2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (hn.trans_le h1)
    have h3 := Module.finrank_mul_finrank ℚ K F
    rw [hK2] at h3
    omega
  have hreal : (∀ j, 0 < m j) → IsTotallyReal F := tot_real hr htop
  have hcomplex : ∏ j, m j < 0 → IsTotallyComplex K := by
    intro h
    refine tot_complex (x := (⟨_, hxK⟩ : K)) (d := ∏ j, m j) ?_ h
    apply Subtype.ext
    change (∏ j, r j) ^ 2 = (((∏ j, m j : ℤ) : K) : F)
    rw [hx]; simp
  have hab := abelian hr htop
  have hun : IsUnramifiedAbelian K F := by
    refine ⟨inferInstance, fun P _ hP => finite_unram hr htop h4 hcop hne K hxK P hP, ⟨fun w => ?_⟩⟩
    rw [InfinitePlace.isUnramified_iff]
    rcases hinf with h | h
    · exact Or.inl ((hreal h).isReal w)
    · exact Or.inr ((hcomplex h).isComplex _)
  refine ⟨K, inferInstance, inferInstance, hK2, fun h => ?_, hcomplex,
    ⟨F, inferInstance, inferInstance, inferInstance, hun, hdeg⟩, ?_⟩
  · have := hreal h
    infer_instance
  · intro H _ _ _ hH
    obtain ⟨f⟩ := hH.maximal F hun
    have : FiniteDimensional K H := Module.Finite.of_restrictScalars_finite ℚ K H
    exact hdeg.trans_le (LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective)

end OMA.P_mo_76628_c2

open OMA.P_mo_76628_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_76628_c2.main := by
  intro N
  have hinf : {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]}.Infinite :=
    Nat.infinite_setOfPred_prime_modEq_one (by norm_num)
  let e := hinf.natEmbedding
  let p : ℕ → ℕ := fun k => (e k : ℕ)
  have hp : ∀ k, (p k).Prime := fun k => (e k).2.1
  have hp4 : ∀ k, p k % 4 = 1 := fun k => (e k).2.2
  have hpi : Function.Injective p := fun a b h => e.injective (Subtype.ext h)
  clear_value p
  constructor
  · have hpos : ∀ j : Fin (2 ^ (2 * N + 2) + 1), (0 : ℤ) < (p j : ℤ) := fun j => by
      exact_mod_cast (hp j).pos
    obtain ⟨K, i1, i2, h1, h2, -, h3⟩ := main_aux (n := 2 ^ (2 * N + 2) + 1)
      (m := fun j => (p j : ℤ)) (q := fun j => p j) (fun j => hp j)
      (fun a b h => Fin.ext (hpi h)) (fun j => by simp) (fun j => by have := hp4 j; omega)
      (Or.inl hpos) N (Nat.lt_succ_self _)
    exact ⟨K, i1, i2, h1, h2 hpos, h3⟩
  · have hneg : ∏ j : Fin (2 ^ (2 * N + 2) + 1),
        (Fin.cons (-3) (fun j => (p j : ℤ)) : Fin (2 ^ (2 * N + 2) + 1) → ℤ) j < 0 := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have : 0 < ∏ j : Fin (2 ^ (2 * N + 2)), (p j : ℤ) :=
        Finset.prod_pos fun j _ => by exact_mod_cast (hp j).pos
      linarith
    obtain ⟨K, i1, i2, h1, -, h2, h3⟩ := main_aux (n := 2 ^ (2 * N + 2) + 1)
      (m := Fin.cons (-3) (fun j => (p j : ℤ))) (q := Fin.cons 3 (fun j => p j))
      (fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp [hp, Nat.prime_three])
      (by
        rw [Fin.cons_injective_iff]
        refine ⟨?_, fun a b h => Fin.ext (hpi h)⟩
        rintro ⟨j, hj⟩
        have := hp4 j
        simp only at hj
        omega)
      (fun j => by refine Fin.cases ?_ (fun j => ?_) j <;> simp)
      (fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · have := hp4 j
          simp only [Fin.cons_succ]
          omega)
      (Or.inr hneg) N (Nat.lt_succ_self _)
    exact ⟨K, i1, i2, h1, h2 hneg, h3⟩
