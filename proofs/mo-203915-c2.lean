import OMAStatements.S_mo_203915_c2
namespace OMA.P_mo_203915_c2
open Polynomial TensorProduct

/-- independence of `1, s, t` over the squares -/
def Indep {K : Type} [Field K] (s t : K) : Prop :=
  ∀ a b c : K, a ^ 2 + b ^ 2 * s + c ^ 2 * t = 0 → a = 0 ∧ b = 0 ∧ c = 0

lemma coeff_sq {K : Type} [Field K] [CharP K 2] (f : K[X]) (n : ℕ) :
    (f ^ 2).coeff (2 * n) = f.coeff n ^ 2 := by
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  rw [← map_frobenius_expand 2 f, coeff_map, mul_comm, coeff_expand_mul (by norm_num)]
  rfl

lemma key {K : Type} [Field K] [CharP K 2] {s t : K} (h : Indep s t) (β : K) (C' D E : K[X])
    (hD : D ≠ 0) (he : (C s * X ^ 2 + C t) * D ^ 2 = C β * E ^ 2 + C' ^ 2) : False := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hc : ∀ n, s * D.coeff n ^ 2 + t * D.coeff (n + 1) ^ 2
      = β * E.coeff (n + 1) ^ 2 + C'.coeff (n + 1) ^ 2 := by
    intro n
    have := congrArg (fun p => p.coeff (2 * (n + 1))) he
    simp only [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_sq] at this
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, coeff_X_pow_mul, coeff_sq] at this
    exact this
  have h0 : t * D.coeff 0 ^ 2 = β * E.coeff 0 ^ 2 + C'.coeff 0 ^ 2 := by
    have := congrArg (fun p => p.coeff (2 * 0)) he
    simp only [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_sq] at this
    rw [show X ^ 2 * D ^ 2 = X * (X * D ^ 2) by ring] at this
    simpa using this
  obtain ⟨d, e, c, hd, h1⟩ : ∃ d e c : K, d ≠ 0 ∧ t * d ^ 2 = β * e ^ 2 + c ^ 2 := by
    have hl : D.coeff D.natTrailingDegree ≠ 0 := by
      simpa [trailingCoeff] using hD
    rcases hn : D.natTrailingDegree with _ | n
    · exact ⟨_, _, _, by rwa [hn] at hl, h0⟩
    · refine ⟨D.coeff (n + 1), E.coeff (n + 1), C'.coeff (n + 1), by rwa [hn] at hl, ?_⟩
      have := hc n
      rw [coeff_eq_zero_of_lt_natTrailingDegree (by omega : n < D.natTrailingDegree)] at this
      simpa using this
  obtain ⟨d', e', c', hd', h1'⟩ : ∃ d e c : K, d ≠ 0 ∧ s * d ^ 2 = β * e ^ 2 + c ^ 2 := by
    refine ⟨D.coeff D.natDegree, E.coeff (D.natDegree + 1), C'.coeff (D.natDegree + 1), by simpa using hD, ?_⟩
    have := hc D.natDegree
    rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < D.natDegree + 1)] at this
    simpa using this
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hd (h c 0 d (by linear_combination h1 + c ^ 2 * h2)).2.2
  have := (h (c * e' + c' * e) (d' * e) (d * e') (by
    linear_combination e' ^ 2 * h1 + e ^ 2 * h1' +
      (c ^ 2 * e' ^ 2 + c' ^ 2 * e ^ 2 + c * e' * c' * e + β * e ^ 2 * e' ^ 2) * h2)).2.1
  exact mul_ne_zero hd' he0 this

lemma key' {K : Type} [Field K] [CharP K 2] {s t : K} (h : Indep s t) (β : K) (c d : RatFunc K)
    (hd : d ≠ 0) (he : c ^ 2 + d ^ 2 * algebraMap K[X] (RatFunc K) (C s * X ^ 2 + C t)
      = algebraMap K (RatFunc K) β) : False := by
  have h2 : (2 : RatFunc K) = 0 := by
    have h2' : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [← map_ofNat (algebraMap K (RatFunc K)) 2, h2', map_zero]
  obtain ⟨c1, c2, hc2, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) c
  obtain ⟨d1, d2, hd2, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) d
  have hc2' : algebraMap K[X] (RatFunc K) c2 ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hc2
  have hd2' : algebraMap K[X] (RatFunc K) d2 ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hd2
  have hd1 : d1 ≠ 0 := by rintro rfl; simp at hd
  refine key h β (c1 * d2) (d1 * c2) (c2 * d2) (mul_ne_zero hd1 (nonZeroDivisors.ne_zero hc2)) ?_
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)] at he
  simp only [map_add, map_mul, map_pow] at he ⊢
  simp only [Polynomial.algebraMap_eq] at he
  field_simp at he
  linear_combination he - (algebraMap K[X] (RatFunc K) c1 * algebraMap K[X] (RatFunc K) d2) ^ 2 * h2

abbrev P2 := MvPolynomial (Fin 2) (ZMod 2)
abbrev K0 := FractionRing P2

noncomputable def s0 : K0 := algebraMap P2 K0 (MvPolynomial.X 0)
noncomputable def t0 : K0 := algebraMap P2 K0 (MvPolynomial.X 1)

instance : CharP K0 2 := charP_of_injective_algebraMap (IsFractionRing.injective P2 K0) 2

lemma indepP (a b c : P2) (h : a ^ 2 + b ^ 2 * MvPolynomial.X 0 + c ^ 2 * MvPolynomial.X 1 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h2 : (2 : P2) = 0 := CharP.cast_eq_zero P2 2
  have hb := congrArg (MvPolynomial.pderiv 0) h
  have hc := congrArg (MvPolynomial.pderiv 1) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, h2, two_smul, ← two_mul] at hb hc
  subst hb hc
  simpa using h

lemma indep0 : Indep s0 t0 := by
  intro a b c h
  obtain ⟨a1, a2, ha2, rfl⟩ := IsFractionRing.div_surjective (A := P2) a
  obtain ⟨b1, b2, hb2, rfl⟩ := IsFractionRing.div_surjective (A := P2) b
  obtain ⟨c1, c2, hc2, rfl⟩ := IsFractionRing.div_surjective (A := P2) c
  have ha := nonZeroDivisors.ne_zero ha2
  have hb := nonZeroDivisors.ne_zero hb2
  have hc := nonZeroDivisors.ne_zero hc2
  have ha' : algebraMap P2 K0 a2 ≠ 0 := by simpa using ha
  have hb' : algebraMap P2 K0 b2 ≠ 0 := by simpa using hb
  have hc' : algebraMap P2 K0 c2 ≠ 0 := by simpa using hc
  have := indepP (a1 * b2 * c2) (b1 * a2 * c2) (c1 * a2 * b2) (by
    apply IsFractionRing.injective P2 K0
    simp only [s0, t0] at h
    field_simp at h
    simp only [map_add, map_mul, map_pow, map_zero]
    linear_combination h)
  simp_all

noncomputable abbrev L0 (K : Type) [Field K] [CharP K 2] : Subfield K := (frobenius K 2).fieldRange

lemma sq_mem {K : Type} [Field K] [CharP K 2] (z : K) : z ^ 2 ∈ L0 K := ⟨z, rfl⟩

instance {K : Type} [Field K] [CharP K 2] : ExpChar (L0 K) 2 := by
  have : CharP (L0 K) 2 :=
    (RingHom.charP_iff (algebraMap (L0 K) K) (algebraMap (L0 K) K).injective 2).2 inferInstance
  exact ExpChar.prime Nat.prime_two

instance {K : Type} [Field K] [CharP K 2] : IsPurelyInseparable (L0 K) K := by
  rw [isPurelyInseparable_iff_pow_mem (L0 K) 2]
  exact fun x => ⟨1, ⟨x ^ 2, sq_mem x⟩, by simp; rfl⟩

instance : FiniteDimensional (L0 K0) K0 := by
  have hi : ∀ x : K0, IsIntegral (L0 K0) x := fun x => Algebra.IsIntegral.isIntegral x
  have := IntermediateField.finiteDimensional_adjoin_pair (hi s0) (hi t0)
  have hP : ∀ f : P2, algebraMap P2 K0 f ∈ IntermediateField.adjoin (L0 K0) {s0, t0} := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · simp
      · simp
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ?_)
      fin_cases i
      · left; rfl
      · right; rfl
  have ht : IntermediateField.adjoin (L0 K0) {s0, t0} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a1, a2, ha2, rfl⟩ := IsFractionRing.div_surjective (A := P2) x
    exact div_mem (hP _) (hP _)
  rw [ht] at this
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := (L0 K0)) (E := K0)).toLinearEquiv

lemma smul_one_zero {k F' : Type} [Field k] [Field F'] [Algebra k F'] (c : k)
    (h : c • (1 : F') = 0) : c = 0 := by
  rw [Algebra.smul_def, mul_one] at h
  exact (map_eq_zero _).1 h

/-- No descent: a function field over `K` with elements satisfying `y² = s x² + t` is not of the
form `K ⊗[L0 K] F'`. -/
lemma noDescent {K F F' : Type} [Field K] [CharP K 2] {s0 t0 : K} (indep0 : Indep s0 t0)
    [Field F] [Field F'] [Algebra K F] [Algebra (L0 K) F']
    (e : K ⊗[L0 K] F' ≃ₐ[K] F) (x y : F)
    (h : y ^ 2 = algebraMap K F s0 * x ^ 2 + algebraMap K F t0) : False := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  have hsq : ∀ z : F, ∃ u : F', z ^ 2 = e (1 ⊗ₜ u) := by
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul k f =>
      refine ⟨(⟨k ^ 2, sq_mem k⟩ : L0 K) • f ^ 2, ?_⟩
      rw [← map_pow, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_pow]
      congr 2
      simp [Algebra.smul_def]; rfl
    | add a b ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      exact ⟨u + v, by rw [map_add, add_pow_char, hu, hv, TensorProduct.tmul_add, map_add]⟩
  obtain ⟨u, hu⟩ := hsq x
  obtain ⟨v, hv⟩ := hsq y
  have hE : (1 : K) ⊗ₜ[L0 K] v = s0 ⊗ₜ u + t0 ⊗ₜ 1 := by
    apply e.injective
    have h1 : e (s0 ⊗ₜ u) = algebraMap K F s0 * e (1 ⊗ₜ u) := by
      rw [← Algebra.smul_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : e (t0 ⊗ₜ 1) = algebraMap K F t0 := by
      rw [← e.commutes]; rfl
    rw [map_add, h1, h2, ← hu, ← hv, h]
  have hns : t0 ∉ Submodule.span (L0 K) ({1, s0} : Set K) := by
    rw [Submodule.mem_span_pair]
    rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, hab⟩
    have hab' : a ^ 2 + b ^ 2 * s0 = t0 := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hab
      exact hab
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have := (indep0 a b 1 (by linear_combination hab' + t0 * h2)).2.2
    exact one_ne_zero this
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_notMem hns
  have h1 : φ 1 = 0 := hφ' (Submodule.subset_span (by simp))
  have hs : φ s0 = 0 := hφ' (Submodule.subset_span (by simp))
  have := congrArg (fun z => TensorProduct.lid (L0 K) F' (LinearMap.rTensor F' φ z)) hE
  simp only [map_add, LinearMap.rTensor_tmul, h1, hs, TensorProduct.zero_tmul, map_zero, zero_add,
    TensorProduct.lid_tmul] at this
  exact hφ (smul_one_zero _ this.symm)

lemma alg_const {K : Type} [Field K] (x : RatFunc K) (hx : IsIntegral K x) :
    ∃ y, algebraMap K (RatFunc K) y = x := by
  obtain ⟨f, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := K[X]))
  have hf : IsIntegral K f :=
    (isIntegral_algebraMap_iff (IsFractionRing.injective K[X] (RatFunc K))).1 hx
  have hd : f.natDegree = 0 := by
    by_contra hd
    exact (Polynomial.transcendental f hd (by
      simpa using fun h : f = 0 => hd (by rw [h, natDegree_zero]))) hf.isAlgebraic
  obtain ⟨y, rfl⟩ := natDegree_eq_zero.1 hd
  exact ⟨y, by rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]; rfl⟩

lemma trdeg_ratFunc (K : Type) [Field K] : Algebra.trdeg K (RatFunc K) = 1 := by
  have : Algebra.IsAlgebraic K[X] (RatFunc K) := 
    IsLocalization.isAlgebraic _ (nonZeroDivisors K[X])
  rw [← trdeg_add_eq K K[X], trdeg_eq_zero (R := K[X]), add_zero,
    Polynomial.trdeg_of_isDomain]

noncomputable def a0 : RatFunc K0 := algebraMap K0[X] (RatFunc K0) (C s0 * X ^ 2 + C t0)

lemma two_rat : (2 : RatFunc K0) = 0 := by
  have h2' : (2 : K0) = 0 := CharP.cast_eq_zero K0 2
  rw [← map_ofNat (algebraMap K0 (RatFunc K0)) 2, h2', map_zero]

lemma irr0 : Irreducible (X ^ 2 - C a0 : (RatFunc K0)[X]) := by
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  refine key' indep0 0 b 1 one_ne_zero ?_
  change b ^ 2 + 1 ^ 2 * a0 = _
  rw [hb, map_zero]
  linear_combination a0 * two_rat

instance : Fact (Irreducible (X ^ 2 - C a0 : (RatFunc K0)[X])) := ⟨irr0⟩

abbrev F0 := AdjoinRoot (X ^ 2 - C a0 : (RatFunc K0)[X])

lemma monic0 : (X ^ 2 - C a0 : (RatFunc K0)[X]).Monic := monic_X_pow_sub_C _ (by norm_num)

noncomputable def y0 : F0 := AdjoinRoot.root _

lemma y0_sq : y0 ^ 2 = algebraMap (RatFunc K0) F0 a0 := by
  have := AdjoinRoot.eval₂_root (X ^ 2 - C a0 : (RatFunc K0)[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at this
  exact sub_eq_zero.1 this

instance : Module.Finite (RatFunc K0) F0 := monic0.finite_adjoinRoot

instance : IsScalarTower K0 (RatFunc K0) F0 := inferInstance

lemma repr0 (z : F0) : ∃ c d : RatFunc K0,
    z = algebraMap (RatFunc K0) F0 c + algebraMap (RatFunc K0) F0 d * y0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  have hlt := natDegree_modByMonic_lt p monic0 (by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega)
  rw [natDegree_X_pow_sub_C] at hlt
  obtain ⟨d, c, hdc⟩ := exists_eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.1 hlt)
  refine ⟨c, d, ?_⟩
  conv_lhs => rw [← modByMonic_add_div p (X ^ 2 - C a0), hdc]
  rw [map_add, map_mul (AdjoinRoot.mk (X ^ 2 - C a0)) (X ^ 2 - C a0), AdjoinRoot.mk_self, zero_mul,
    add_zero, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, add_comm]
  rfl

lemma closed0 : IsIntegrallyClosedIn K0 F0 := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap K0 F0).injective, fun {z} hz => ?_⟩
  have h2 : (2 : F0) = 0 := by
    rw [← map_ofNat (algebraMap (RatFunc K0) F0) 2, two_rat, map_zero]
  obtain ⟨c, d, rfl⟩ := repr0 z
  have hsq : (algebraMap (RatFunc K0) F0 c + algebraMap (RatFunc K0) F0 d * y0) ^ 2
      = algebraMap (RatFunc K0) F0 (c ^ 2 + d ^ 2 * a0) := by
    simp only [map_add, map_mul, map_pow]
    linear_combination algebraMap (RatFunc K0) F0 d ^ 2 * y0_sq +
      algebraMap (RatFunc K0) F0 c * algebraMap (RatFunc K0) F0 d * y0 * h2
  have hi := hz.pow 2
  rw [hsq, isIntegral_algebraMap_iff (algebraMap (RatFunc K0) F0).injective] at hi
  obtain ⟨β, hβ⟩ := alg_const _ hi
  by_cases hd : d = 0
  · subst hd
    simp only [map_zero, zero_mul, add_zero] at hz ⊢
    rw [isIntegral_algebraMap_iff (algebraMap (RatFunc K0) F0).injective] at hz
    obtain ⟨y, rfl⟩ := alg_const _ hz
    exact ⟨y, IsScalarTower.algebraMap_apply K0 (RatFunc K0) F0 y⟩
  · exact (key' indep0 β c d hd hβ.symm).elim

lemma ess0 : Algebra.EssFiniteType K0 F0 := by
  have : Algebra.EssFiniteType K0[X] (RatFunc K0) := .of_isLocalization _ (nonZeroDivisors K0[X])
  have : Algebra.EssFiniteType K0 (RatFunc K0) := .comp K0 K0[X] (RatFunc K0)
  exact .comp K0 (RatFunc K0) F0

lemma trdeg0 : Algebra.trdeg K0 F0 = 1 := by
  rw [← trdeg_add_eq K0 (RatFunc K0), trdeg_eq_zero (R := RatFunc K0), add_zero, trdeg_ratFunc]

lemma eqn0 : y0 ^ 2 = algebraMap K0 F0 s0 *
    (algebraMap (RatFunc K0) F0 (algebraMap K0[X] (RatFunc K0) X)) ^ 2 + algebraMap K0 F0 t0 := by
  have e1 : a0 = algebraMap K0 (RatFunc K0) s0 * (algebraMap K0[X] (RatFunc K0) X) ^ 2
      + algebraMap K0 (RatFunc K0) t0 := by
    rw [IsScalarTower.algebraMap_apply K0 K0[X] (RatFunc K0),
      IsScalarTower.algebraMap_apply K0 K0[X] (RatFunc K0), ← map_pow, ← map_mul, ← map_add]
    rfl
  refine (y0_sq.trans (congrArg (algebraMap (RatFunc K0) F0) e1)).trans ?_
  rw [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply K0 (RatFunc K0) F0,
    ← IsScalarTower.algebraMap_apply K0 (RatFunc K0) F0]

end OMA.P_mo_203915_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203915_c2.main) := by
  intro h
  obtain ⟨F', _, _, _, _, ⟨e⟩⟩ := h (OMA.P_mo_203915_c2.L0 OMA.P_mo_203915_c2.K0)
    OMA.P_mo_203915_c2.K0
    OMA.P_mo_203915_c2.F0 OMA.P_mo_203915_c2.ess0 OMA.P_mo_203915_c2.trdeg0
    OMA.P_mo_203915_c2.closed0
  exact OMA.P_mo_203915_c2.noDescent OMA.P_mo_203915_c2.indep0 e _ _ OMA.P_mo_203915_c2.eqn0
