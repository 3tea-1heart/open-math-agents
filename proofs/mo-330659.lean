import OMAStatements.S_mo_330659

section

open MvPolynomial OMA.S_mo_330659

namespace OMA.P330659

lemma away_unit {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] (p : A)
    [IsLocalization.Away p B] (hp : Prime p) (u : B) (hu : IsUnit u) :
    ∃ (e : Aˣ) (i n : ℕ), u * algebraMap A B p ^ n = algebraMap A B (p ^ i * e) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj p u
  obtain ⟨m, h⟩ := (IsLocalization.Away.algebraMap_isUnit_iff p).1
    (ha ▸ hu.mul (IsLocalization.Away.algebraMap_pow_isUnit p n))
  obtain ⟨i, -, e, he⟩ := (dvd_prime_pow hp m).1 h
  exact ⟨e⁻¹, i, n, by rw [ha, ← he, Units.mul_inv_cancel_right]⟩

lemma laurent_unit {R : Type} [CommRing R] [IsDomain R] (u : LaurentPolynomial R) (hu : IsUnit u) :
    ∃ (r : R) (n : ℤ), IsUnit r ∧ u = LaurentPolynomial.C r * LaurentPolynomial.T n := by
  obtain ⟨e, i, n, h⟩ := away_unit (Polynomial.X : Polynomial R) Polynomial.prime_X u hu
  obtain ⟨r, hr, hre⟩ := Polynomial.isUnit_iff.1 e.isUnit
  refine ⟨r, i - n, hr, (LaurentPolynomial.isUnit_T n).mul_left_inj.1 ?_⟩
  rw [LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent, ← hre,
    map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one] at h
  rw [h, LaurentPolynomial.mul_T_assoc, sub_add_cancel, mul_comm]

variable (K : Type) [Field K]

lemma smul_mon (c : K) (m n : ℤ) : c • mon K m n = .single n (.single m c) := by
  rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.single_eq_C_mul_T, mon, map_mul,
    mul_assoc, Algebra.smul_def]
  rfl

lemma mon_unit (m n : ℤ) : IsUnit (mon K m n) :=
  ((LaurentPolynomial.isUnit_T m).map _).mul (LaurentPolynomial.isUnit_T n)

lemma unit0 (u : R0 K) : IsUnit u ↔ ∃ (c : K) (m n : ℤ), c ≠ 0 ∧ u = c • mon K m n := by
  constructor
  · intro hu
    obtain ⟨r, n, hr, rfl⟩ := laurent_unit u hu
    obtain ⟨c, m, hc, rfl⟩ := laurent_unit r hr
    exact ⟨c, m, n, hc.ne_zero, by simp [smul_mon]⟩
  · rintro ⟨c, m, n, hc, rfl⟩
    rw [Algebra.smul_def]
    exact (hc.isUnit.map _).mul (mon_unit K m n)

lemma uniq0 (c c' : K) (m m' n n' : ℤ) (hc : c ≠ 0) (h : c • mon K m n = c' • mon K m' n') :
    c = c' ∧ m = m' ∧ n = n' := by
  simp only [smul_mon, AddMonoidAlgebra.single_inj, AddMonoidAlgebra.single_eq_zero] at h
  simp [hc] at h
  tauto

/-- The localized element. -/
noncomputable abbrev w0 : MvPolynomial (Fin 2) K := X 0 * X 1 - 1

lemma prime_w0 : Prime (w0 K) := by
  have : Irreducible ((X 0 : MvPolynomial (Fin 2) K) * X 1 + -1) :=
    irreducible_mul_X_add _ _ _ (X_ne_zero _) (by simp) (by simp [vars_neg])
      fun _ _ h => isUnit_of_dvd_unit h isUnit_one.neg
  rw [← sub_eq_add_neg] at this
  exact this.prime

lemma w0_ne : w0 K ≠ 0 := (prime_w0 K).ne_zero

lemma inj1 : Function.Injective (algebraMap (MvPolynomial (Fin 2) K) (R1 K)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (w0_ne K))

noncomputable def w : (R1 K)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := R1 K) (w0 K)).unit

lemma w_val : (w K : R1 K) = algebraMap (MvPolynomial (Fin 2) K) (R1 K) (w0 K) := rfl

lemma unit1 (u : R1 K) : IsUnit u ↔
    ∃ (c : K) (n : ℤ), c ≠ 0 ∧ u = c • ((w K ^ n : (R1 K)ˣ) : R1 K) := by
  constructor
  · intro hu
    obtain ⟨e, i, n, h⟩ := away_unit (w0 K) (prime_w0 K) u hu
    obtain ⟨c, hc, hce⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 e.isUnit
    refine ⟨c, i - n, hc.ne_zero, (w K ^ n).mul_left_inj.1 ?_⟩
    rw [map_mul, map_pow, ← w_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val] at h
    rw [h, hce, smul_mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
      sub_add_cancel, Algebra.smul_def, mul_comm]
    rfl
  · rintro ⟨c, n, hc, rfl⟩
    rw [Algebra.smul_def]
    exact (hc.isUnit.map _).mul (Units.isUnit _)

/-- The map to Laurent polynomials on the polynomial ring. -/
noncomputable def g0 : MvPolynomial (Fin 2) K →ₐ[K] R0 K :=
  aeval ![mon K 1 0, (1 + mon K 0 1) * mon K (-1) 0]

lemma g0_w : g0 K (w0 K) = mon K 0 1 := by
  simp [g0, mon]
  rw [mul_left_comm, ← map_mul, ← LaurentPolynomial.T_add]
  simp

noncomputable def g : R1 K →ₐ[K] R0 K :=
  IsLocalization.Away.liftAlgHom (w0 K) (f := g0 K) (g0_w K ▸ mon_unit K 0 1)

lemma g_alg (p : MvPolynomial (Fin 2) K) : g K (algebraMap _ _ p) = g0 K p :=
  IsLocalization.lift_eq _ _

/-- A map from Laurent polynomials back to the fraction field. -/
noncomputable def back : R0 K →+* FractionRing (MvPolynomial (Fin 2) K) :=
  LaurentPolynomial.eval₂
    (LaurentPolynomial.eval₂ (algebraMap K _)
      (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) _ (X 0)) (by simp [X_ne_zero])))
    (Units.mk0 (algebraMap (MvPolynomial (Fin 2) K) _ (w0 K))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (w0_ne K)))

lemma back_g0 (p : MvPolynomial (Fin 2) K) : back K (g0 K p) = algebraMap _ _ p := by
  have : (back K).comp (g0 K).toRingHom = algebraMap _ _ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [back, g0]; rfl
    · fin_cases i <;> simp [g0, back, mon, w0]; field_simp
  exact RingHom.congr_fun this p

lemma g_inj : Function.Injective (g K) :=
  (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun h => by rw [inj1 K h],
    fun h => congrArg _ (IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 2) K))
      (by rw [← back_g0, ← back_g0]; exact congrArg _ h))⟩

lemma g_w (n : ℤ) : g K ((w K ^ n : (R1 K)ˣ) : R1 K) = mon K 0 n := by
  have h1 : Units.map (g K : R1 K →* R0 K) (w K) =
      (AddMonoidAlgebra.of _ ℤ).toHomUnits (.ofAdd 1) :=
    Units.ext ((g_alg K _).trans ((g0_w K).trans (by
      rw [mon, LaurentPolynomial.T_zero, map_one, one_mul]; rfl)))
  have := congrArg (fun v => ((v ^ n : (R0 K)ˣ) : R0 K)) h1
  simp only [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one] at this
  rw [mon, LaurentPolynomial.T_zero, map_one, one_mul]
  exact this

lemma uniq1 (c c' : K) (n n' : ℤ) (hc : c ≠ 0)
    (h : c • ((w K ^ n : (R1 K)ˣ) : R1 K) = c' • ((w K ^ n' : (R1 K)ˣ) : R1 K)) :
    c = c' ∧ n = n' := by
  have := uniq0 K c c' 0 0 n n' hc (by simpa [g_w] using congrArg (g K) h)
  exact ⟨this.1, this.2.2⟩

/-- The relation of R2. -/
noncomputable abbrev rel : MvPolynomial (Fin 3) K := X 0 + X 1 + X 0 * X 1 * X 2 - 1

lemma prime_rel : Prime (rel K) := by
  rw [show rel K = X 0 * X 1 * X 2 + (X 0 + X 1 - 1) by ring]
  have nd (i : Fin 3) : ¬ X i ∣ (X 0 + X 1 - 1 : MvPolynomial (Fin 3) K) := fun h => by
    simpa using map_dvd (eval 0) h
  refine (irreducible_mul_X_add _ _ _ (by simp [X_ne_zero]) (fun h => by simpa using vars_mul _ _ h)
    (fun h => ?_) (IsRelPrime.mul_left ?_ ?_)).prime
  · simpa using (vars_sub_subset _).trans
      (Finset.union_subset_union (vars_add_subset _ _) le_rfl) h
  all_goals exact X_prime.irreducible.isRelPrime_iff_not_dvd.2 (nd _)

instance : IsDomain (R2 K) := (Ideal.Quotient.isDomain_iff_prime _).2
  ((Ideal.span_singleton_prime (prime_rel K).ne_zero).2 (prime_rel K))

lemma rel2 : v2 K 0 + v2 K 1 + v2 K 0 * v2 K 1 * v2 K 2 - 1 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- The map R2 -> R1. -/
noncomputable def f0 : MvPolynomial (Fin 3) K →ₐ[K] R1 K :=
  aeval ![v1 K 0, (v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ), -v1 K 1]

lemma w_val' : (w K : R1 K) = v1 K 0 * v1 K 1 - 1 := by
  rw [w_val, w0, map_sub, map_mul, map_one]; rfl

lemma winv : (v1 K 0 * v1 K 1 - 1) * ((w K)⁻¹ : (R1 K)ˣ) = 1 := by
  rw [← w_val', Units.mul_inv]

lemma f0_rel : f0 K (rel K) = 0 := by
  simp [f0, rel]
  linear_combination (1 - v1 K 0) * winv K

noncomputable def f : R2 K →ₐ[K] R1 K :=
  Ideal.Quotient.liftₐ _ (f0 K)
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker (f0 K))).2 (f0_rel K))

lemma f_0 : f K (v2 K 0) = v1 K 0 := aeval_X ..
lemma f_1 : f K (v2 K 1) = (v1 K 0 - 1) * ((w K)⁻¹ : (R1 K)ˣ) := aeval_X ..
lemma f_2 : f K (v2 K 2) = -v1 K 1 := aeval_X ..

lemma f_p : f K (1 + v2 K 0 * v2 K 2) = -(w K : R1 K) := by
  rw [map_add, map_mul, map_one, f_0, f_2, w_val']; ring

lemma f_inj : Function.Injective (f K) := by
  let F := FractionRing (R2 K)
  let e : MvPolynomial (Fin 2) K →ₐ[K] F :=
    aeval ![algebraMap (R2 K) F (v2 K 0), -algebraMap (R2 K) F (v2 K 2)]
  have hs : algebraMap (R2 K) F (1 + v2 K 0 * v2 K 2) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    have := (inj1 K).nontrivial
    simpa [h] using f_p K
  have he : e (w0 K) = -algebraMap (R2 K) F (1 + v2 K 0 * v2 K 2) := by
    simp [e, w0]; ring
  let k : R1 K →ₐ[K] F :=
    IsLocalization.Away.liftAlgHom (w0 K) (f := e) (he ▸ (isUnit_iff_ne_zero.2 hs).neg)
  have hk (i) : k (v1 K i) = e (X i) := IsLocalization.lift_eq _ _
  have h0 : k (f K (v2 K 0)) = algebraMap (R2 K) F (v2 K 0) := by rw [f_0, hk]; exact aeval_X _ _
  have h2 : k (f K (v2 K 2)) = algebraMap (R2 K) F (v2 K 2) := by
    rw [f_2, map_neg, hk, aeval_X]; exact neg_neg _
  have hy : v2 K 1 * (1 + v2 K 0 * v2 K 2) = 1 - v2 K 0 := by linear_combination rel2 K
  have h1 : k (f K (v2 K 1)) = algebraMap (R2 K) F (v2 K 1) := by
    refine mul_right_cancel₀ hs ?_
    have hs' : k (f K (1 + v2 K 0 * v2 K 2)) = algebraMap (R2 K) F (1 + v2 K 0 * v2 K 2) := by
      simp [h0, h2]
    rw [← map_mul, hy, ← hs', ← map_mul, ← map_mul, hy]
    simp [h0]
  have : k.comp (f K) = IsScalarTower.toAlgHom K (R2 K) F := by
    refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun i => ?_)
    fin_cases i
    exacts [h0, h1, h2]
  refine Function.Injective.of_comp (f := k) ?_
  rw [show k ∘ f K = algebraMap (R2 K) F from funext (DFunLike.congr_fun this)]
  exact IsFractionRing.injective _ _

/-- The point (1, 0, -1) of the surface, where 1+xz vanishes. -/
noncomputable def pt : R2 K →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval ![1, 0, -1] : MvPolynomial (Fin 3) K →ₐ[K] K)
    ((Ideal.span_singleton_le_iff_mem (RingHom.ker (aeval ![1, 0, -1] : _ →ₐ[K] K))).2
      (show aeval _ (rel K) = 0 by simp [rel]))

lemma not_unit2 : ¬ IsUnit (1 + v2 K 0 * v2 K 2) := fun h => by
  have : pt K (1 + v2 K 0 * v2 K 2) = 0 := by
    change (aeval ![1, 0, -1] : _ →ₐ[K] K) (1 + X 0 * X 2) = 0
    simp
  exact not_isUnit_zero (this ▸ h.map (pt K))

lemma unit2 (u : R2 K) : IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R2 K) c := by
  refine ⟨fun hu => ?_, fun ⟨c, hc, h⟩ => h ▸ hc.isUnit.map _⟩
  obtain ⟨c, n, hc, hn⟩ := (unit1 K _).1 (hu.map (f K))
  obtain ⟨s, hs, hsu⟩ : ∃ s : R2 K, f K s = w K ∧ ¬ IsUnit s :=
    ⟨-(1 + v2 K 0 * v2 K 2), by rw [map_neg, f_p, neg_neg],
      fun h => not_unit2 K (IsUnit.neg_iff _ |>.1 h)⟩
  obtain ⟨k, hk⟩ := n.eq_nat_or_neg
  have key : IsUnit (s ^ k) := by
    rcases hk with rfl | rfl
    · exact isUnit_of_dvd_unit ⟨algebraMap K _ c, f_inj K (by
        rw [hn, map_mul, map_pow, hs, AlgHom.commutes, Algebra.smul_def, zpow_natCast,
          Units.val_pow_eq_pow_val, mul_comm])⟩ hu
    · exact isUnit_of_dvd_unit ⟨u, f_inj K (by
        rw [map_mul, map_pow, hs, hn, AlgHom.commutes, Algebra.smul_def, zpow_neg, zpow_natCast,
          mul_left_comm, ← Units.val_pow_eq_pow_val, Units.mul_inv, mul_one])⟩
        (hc.isUnit.map (algebraMap K (R2 K)))
  have : n = 0 := by
    obtain rfl : k = 0 := by_contra fun h => hsu ((isUnit_pow_iff h).1 key)
    simpa using hk
  exact ⟨c, hc, f_inj K (by simp [hn, this, Algebra.smul_def])⟩

lemma unit3 (u : R3 K) : IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = algebraMap K (R3 K) c := by
  simp [Polynomial.isUnit_iff, eq_comm]

lemma x_not_unit : ¬ IsUnit (v1 K 0) := fun h => by
  obtain ⟨n, h⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (w0 K)).1 h
  simpa [w0] using map_dvd (eval 0) h

end OMA.P330659

open OMA.P330659

theorem OMA.solution : type_of% @OMA.S_mo_330659.main := by
  intro K _
  have hx : g K (v1 K 0) = mon K 1 0 := (g_alg K _).trans (aeval_X ..)
  refine ⟨⟨unit0 K, uniq0 K⟩, ⟨w K, w_val' K, unit1 K, uniq1 K⟩, ⟨unit2 K, unit3 K⟩,
    ⟨f K, g K, f_inj K, g_inj K, f_0 K, f_2 K, ?_, hx, (g_alg K _).trans (aeval_X ..),
      ⟨x_not_unit K, hx ▸ mon_unit K 1 0⟩,
      ⟨not_unit2 K, f_p K ▸ (Units.isUnit _).neg⟩⟩, ?_, ?_⟩
  · rw [f_1]
    linear_combination (1 - v1 K 0) * winv K
  · intro A B _ _ _ _ r hr
    refine ⟨Units.map_injective hr, fun H u hu => ?_⟩
    obtain ⟨c, hc⟩ := H _ (hu.map r)
    exact ⟨c, hr (by rw [hc, AlgHom.commutes])⟩
  · exact ⟨AddMonoidAlgebra.lift K K ℤ 1, fun c => ⟨algebraMap K _ c, AlgHom.commutes ..⟩,
      LaurentPolynomial.T 1, LaurentPolynomial.isUnit_T 1,
      fun c h => absurd (AddMonoidAlgebra.single_inj.1 h) (by simp)⟩

end
