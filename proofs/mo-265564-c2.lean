import OMAStatements.S_mo_265564_c2

open Polynomial

namespace OMA.P_mo_265564_c2

open OMA.S_mo_265564_c2

/-- reduction modulo `p` on polynomials -/
noncomputable abbrev red (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))

lemma red_eq_zero (p : ℕ) (f : ℤ[X]) : red p f = 0 ↔ ∃ g, f = C (p : ℤ) * g := by
  constructor
  · intro h
    have : C (p : ℤ) ∣ f := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have h2 := congrArg (fun q => q.coeff i) h
      simp only [coe_mapRingHom, coeff_map, coeff_zero, eq_intCast] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
    exact this
  · rintro ⟨g, rfl⟩
    simp

lemma red_surj (p : ℕ) : Function.Surjective (red p) := by
  rw [coe_mapRingHom]
  exact map_surjective _ (ZMod.intCast_surjective)

lemma red_dvd (p : ℕ) (f g : ℤ[X]) (h : red p g ∣ red p f) : ∃ a b, f = g * a + C (p : ℤ) * b := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨a, rfl⟩ := red_surj p k
  obtain ⟨b, hb⟩ := (red_eq_zero p (f - g * a)).1 (by rw [map_sub, map_mul, hk, sub_self])
  exact ⟨a, b, by linear_combination hb⟩

lemma red_C (p : ℕ) : red p (C (p : ℤ)) = 0 := (red_eq_zero p _).2 ⟨1, by simp⟩

lemma obstruction_iff (m g : ℤ[X]) (p : ℕ) (hp : p.Prime) (hg : g.Monic) :
    IsObstruction m p g ↔ Irreducible (red p g) ∧
      ∃ a b c, m = g ^ 2 * c + C (p : ℤ) * g * b + C (p : ℤ) ^ 2 * a := by
  have := Fact.mk hp
  constructor
  · rintro ⟨h1, h2, a, ha⟩
    refine ⟨h1, a, ?_⟩
    have hm := modByMonic_add_div m g
    change red p g ^ 2 ∣ red p m at h2
    have h3 : red p m = red p g * red p (m /ₘ g) := by
      conv_lhs => rw [← hm, ha]
      rw [map_add, map_mul, map_mul, C_pow, map_pow, red_C]; ring
    rw [h3, pow_two] at h2
    obtain ⟨c, b, hq⟩ := red_dvd p _ _ ((mul_dvd_mul_iff_left (Irreducible.ne_zero h1)).1 h2)
    refine ⟨b, c, ?_⟩
    rw [ha, hq, C_pow] at hm
    linear_combination -hm
  · rintro ⟨h1, a, b, c, h⟩
    refine ⟨h1, ⟨red p c, ?_⟩, ?_⟩
    · change red p m = red p g ^ 2 * _
      rw [h]
      simp only [map_add, map_mul, map_pow, red_C]; ring
    · have : m %ₘ g = C ((p : ℤ) ^ 2) * (a %ₘ g) := by
        refine (div_modByMonic_unique (g * c + C (p : ℤ) * b + C ((p:ℤ) ^ 2) * (a /ₘ g)) _ hg ⟨?_, ?_⟩).2
        · have := modByMonic_add_div a g
          conv_rhs => rw [h, ← this]
          rw [C_pow]; ring
        · exact lt_of_le_of_lt (by rw [← smul_eq_C_mul]; exact degree_smul_le _ _) (degree_modByMonic_lt _ hg)
      exact ⟨_, this⟩

lemma ideal_eq (p : ℕ) (g : ℤ[X]) :
    Ideal.comap (red p) (Ideal.span {red p g}) = Ideal.span {C (p : ℤ), g} := by
  ext f
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨a, b, h⟩ := red_dvd p _ _ h
    exact ⟨b, a, by rw [h]; ring⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨red p b, by simp only [map_add, map_mul, red_C]; ring⟩

/-- An obstruction prevents the quotient from being a Dedekind domain. -/
lemma not_dedekind (m g : ℤ[X]) (p : ℕ) (hp : p.Prime) (h1 : Irreducible (red p g)) (a b c : ℤ[X])
    (h : m = g ^ 2 * c + C (p : ℤ) * g * b + C (p : ℤ) ^ 2 * a) :
    ¬ IsDedekindDomain (ℤ[X] ⧸ Ideal.span {m}) := by
  have := Fact.mk hp
  intro hD
  have hp0 : (C (p : ℤ) : ℤ[X]) ≠ 0 := by simp [hp.ne_zero]
  set π := Ideal.Quotient.mk (Ideal.span {m}) with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hπe : ∀ x y, π x = π y → ∃ t, x = y + m * t := by
    intro x y hxy
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hxy)
    exact ⟨t, by linear_combination ht⟩
  have hmax : (Ideal.span {C (p : ℤ), g}).IsMaximal := by
    rw [← ideal_eq]
    have : (Ideal.span {red p g}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible h1
    exact Ideal.comap_isMaximal_of_surjective (red p) (red_surj p)
  have hM : (Ideal.span {π (C (p : ℤ)), π g}).IsMaximal := by
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le hπs (m := Ideal.span {C (p : ℤ), g}) (by
      rw [hπ, Ideal.mk_ker, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨g * b + C (p : ℤ) * a, g * c, by rw [h]; ring⟩)
    rwa [Ideal.map_span, Set.image_pair] at this
  set M := Ideal.span {π (C (p : ℤ)), π g} with hMd
  have hsq : ∀ z ∈ M ^ 2, ∃ u v w, z = π (C (p : ℤ) ^ 2 * u + C (p : ℤ) * g * v + g ^ 2 * w) := by
    intro z hz
    rw [pow_two, hMd, Ideal.span_pair_mul_span_pair] at hz
    have : ∀ x ∈ Ideal.span {π (C (p : ℤ)) * π (C (p : ℤ)), π (C (p : ℤ)) * π g, π g * π (C (p : ℤ)), π g * π g},
        ∃ u v w, x = π (C (p : ℤ) ^ 2 * u + C (p : ℤ) * g * v + g ^ 2 * w) := by
      intro x hx
      simp only [Ideal.mem_span_insert, Ideal.mem_span_singleton'] at hx
      obtain ⟨a1, z1, ⟨a2, z2, ⟨a3, z3, ⟨a4, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
      obtain ⟨a1, rfl⟩ := hπs a1
      obtain ⟨a2, rfl⟩ := hπs a2
      obtain ⟨a3, rfl⟩ := hπs a3
      obtain ⟨a4, rfl⟩ := hπs a4
      refine ⟨a1, a2 + a3, a4, ?_⟩
      simp only [← map_mul, ← map_add]
      congr 1; simp only [C_mul]; ring
    exact this z hz
  have hpM : π (C (p : ℤ)) ∈ M := Ideal.subset_span (by simp)
  have hgM : π g ∈ M := Ideal.subset_span (by simp)
  have key1 : π (C (p : ℤ)) ∉ M ^ 2 := by
    intro hc
    obtain ⟨u, v, w, hz⟩ := hsq _ hc
    obtain ⟨t, ht⟩ := hπe _ _ hz
    rw [h] at ht
    have h2 : red p g ^ 2 * red p (w + c * t) = 0 := by
      have := congrArg (red p) ht
      simp only [map_add, map_mul, map_pow, red_C] at this
      rw [map_add, map_mul]; linear_combination -this
    have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (Irreducible.ne_zero h1))
    obtain ⟨w', hw⟩ := (red_eq_zero p _).1 h3
    have h4 : C (p : ℤ) * 1 = C (p : ℤ) * (C (p : ℤ) * (u + a * t) + g * (v + b * t + g * w')) := by
      linear_combination ht + g ^ 2 * hw
    have h5 := congrArg (red p) (mul_left_cancel₀ hp0 h4)
    simp only [map_add, map_mul, map_one, red_C, zero_mul, zero_add] at h5
    exact h1.not_isUnit (IsUnit.of_mul_eq_one _ h5.symm)
  have key2 : π g ∉ Ideal.span {π (C (p : ℤ))} ⊔ M ^ 2 := by
    intro hc
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hc
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    obtain ⟨s, rfl⟩ := hπs s
    obtain ⟨u, v, w, rfl⟩ := hsq _ hz
    rw [← map_mul, ← map_add] at hyz
    obtain ⟨t, ht⟩ := hπe _ _ hyz.symm
    rw [h] at ht
    have h2 := congrArg (red p) ht
    simp only [map_add, map_mul, map_pow, red_C] at h2
    have h3 : red p g * 1 = red p g * (red p g * (red p w + red p c * red p t)) := by
      linear_combination h2
    have h5 := mul_left_cancel₀ (Irreducible.ne_zero h1) h3
    exact h1.not_isUnit (IsUnit.of_mul_eq_one _ h5.symm)
  have hM0 : M ≠ ⊥ := by
    intro h0
    apply key1
    rw [h0, Ideal.mem_bot] at hpM
    rw [hpM]; exact zero_mem _
  have hIM : Ideal.span {π (C (p : ℤ))} ⊔ M ^ 2 ≤ M :=
    sup_le (by rwa [Ideal.span_singleton_le_iff_mem]) (Ideal.pow_le_self two_ne_zero)
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hIM
  have hMJ : M ≤ J := by
    have : M * J ∣ M * M := by
      rw [← hJ, show M * M = M ^ 2 from (pow_two M).symm]; exact Ideal.dvd_iff_le.2 le_sup_right
    exact Ideal.dvd_iff_le.1 ((mul_dvd_mul_iff_left hM0).1 this)
  rcases (or_iff_not_imp_right.2 fun hne => (hM.eq_of_le hne hMJ).symm : J = M ∨ J = ⊤) with h0 | h0
  · apply key1
    rw [h0, ← pow_two] at hJ
    rw [← hJ]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · apply key2
    rw [hJ, h0, Ideal.mul_top]; exact hgM


/-- A quotient `q(α) / p` that is integral, with `q` monic of degree `< deg m`, forces `p ^ 2 ∣ disc m`. -/
lemma discr_eq (m : ℤ[X]) (hm : m.Monic) (hd : 0 < m.degree) {K : Type} [Field K] [Algebra ℚ K]
    [Module.Finite ℚ K] (pb : PowerBasis ℚ K) (hmin : minpoly ℚ pb.gen = m.map (Int.castRingHom ℚ)) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Algebra.discr ℚ pb.basis = ((e * m.discr : ℤ) : ℚ) := by
  classical
  have hint : IsIntegral ℚ pb.gen := Algebra.IsIntegral.isIntegral _
  have hirr := minpoly.irreducible hint
  have hsep : (minpoly ℚ pb.gen).Separable := hirr.separable
  have hN : (Algebra.norm ℚ) ((aeval pb.gen) (derivative (minpoly ℚ pb.gen))) =
      ((m.resultant (derivative m) m.natDegree (m.natDegree - 1) : ℤ) : ℚ) := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [Algebra.norm_eq_prod_embeddings ℚ (AlgebraicClosure ℚ)]
    have hmap : (m.map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        m.map (Int.castRingHom (AlgebraicClosure ℚ)) := by
      rw [Polynomial.map_map]; congr 1
    have h2 := resultant_eq_prod_eval (m.map (Int.castRingHom (AlgebraicClosure ℚ)))
      ((derivative m).map (Int.castRingHom (AlgebraicClosure ℚ))) (m.natDegree - 1)
      ((natDegree_map_le).trans (natDegree_derivative_le m)) (IsAlgClosed.splits _)
    rw [hm.natDegree_map, resultant_map_map, (hm.map _).leadingCoeff, one_pow, one_mul] at h2
    have h3 : algebraMap ℚ (AlgebraicClosure ℚ)
        ((m.resultant (derivative m) m.natDegree (m.natDegree - 1) : ℤ) : ℚ) =
        (Int.castRingHom (AlgebraicClosure ℚ)) (m.resultant (derivative m) m.natDegree (m.natDegree - 1)) := by
      simp
    rw [h3, h2]
    have hr : (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ) =
        (m.map (Int.castRingHom (AlgebraicClosure ℚ))).roots := by
      rw [aroots, hmin, hmap]
    have hnd : ((minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)).Nodup := nodup_roots hsep.map
    have h4 : ∀ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, σ ((aeval pb.gen) (derivative (minpoly ℚ pb.gen))) =
        eval ((pb.liftEquiv' σ : _) : AlgebraicClosure ℚ)
          ((derivative m).map (Int.castRingHom (AlgebraicClosure ℚ))) := by
      intro σ
      have hd' : derivative (minpoly ℚ pb.gen) = (derivative m).map (Int.castRingHom ℚ) := by
        rw [hmin, derivative_map]
      rw [← aeval_algHom_apply, hd', aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
      congr 1
    rw [Finset.prod_congr rfl (fun σ _ => h4 σ)]
    let : Fintype { y // y ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ) } :=
      Fintype.ofEquiv _ pb.liftEquiv'
    rw [Fintype.prod_equiv pb.liftEquiv' _ (fun y : { y // y ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ) } => eval (y : AlgebraicClosure ℚ)
          ((derivative m).map (Int.castRingHom (AlgebraicClosure ℚ)))) (fun _ => rfl)]
    rw [← hr]
    rw [Finset.prod_multiset_map_count]
    rw [← Finset.prod_subtype (s := ((minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)).toFinset)
      (p := fun y => y ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)) (fun x => Multiset.mem_toFinset)
      (fun y => eval y ((derivative m).map (Int.castRingHom (AlgebraicClosure ℚ))))]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.1 hx), pow_one]
  rw [Algebra.discr_powerBasis_eq_norm, hN, resultant_deriv hd, hm.leadingCoeff, mul_one]
  refine ⟨(-1) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) *
    (-1) ^ (m.natDegree * (m.natDegree - 1) / 2), ?_, by push_cast; ring⟩
  rw [← pow_add]
  exact neg_one_pow_eq_or ℤ _

lemma sq_dvd_discr (m : ℤ[X]) (hm : m.Monic) (hi : Irreducible m) (p : ℕ) (hp : p.Prime)
    (q : ℤ[X]) (hq : q.Monic) (hqd : q.natDegree < m.natDegree) (b s : ℤ[X])
    (h : ∃ t, q ^ 2 = C (p : ℤ) * b * q + C (p : ℤ) ^ 2 * s + m * t) : (p : ℤ) ^ 2 ∣ m.discr := by
  have hiQ : Irreducible (m.map (Int.castRingHom ℚ)) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hm).1 hi
  have := Fact.mk hiQ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmQ : (m.map (Int.castRingHom ℚ)).Monic := hm.map _
  let pb := AdjoinRoot.powerBasis hmQ.ne_zero
  have : Module.Finite ℚ (AdjoinRoot (m.map (Int.castRingHom ℚ))) := pb.finite
  have hmin : minpoly ℚ pb.gen = m.map (Int.castRingHom ℚ) := by
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hmQ
  have hdim : pb.dim = m.natDegree := by
    rw [AdjoinRoot.powerBasis_dim, hm.natDegree_map]
  have hdeg : 0 < m.degree := by
    rw [← natDegree_pos_iff_degree_pos]; omega
  obtain ⟨e, he, hdisc⟩ := discr_eq m hm hdeg pb hmin
  set α := pb.gen with hα
  have hroot : aeval α m = 0 := by
    have := minpoly.aeval ℚ α
    rwa [hmin, aeval_def, eval₂_map, show (algebraMap ℚ _).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (AdjoinRoot (m.map (Int.castRingHom ℚ))) from RingHom.ext_int _ _] at this
  have hαi : IsIntegral ℤ α := ⟨m, hm, hroot⟩
  have hpoly : ∀ f : ℤ[X], IsIntegral ℤ (aeval α f) := fun f => by
    have : aeval α f ∈ Algebra.adjoin ℤ {α} := aeval_mem_adjoin_singleton ℤ α
    exact Algebra.adjoin_le (S := integralClosure ℤ _) (Set.singleton_subset_iff.2 hαi) this
  let j : Fin pb.dim := ⟨q.natDegree, by omega⟩
  let v : Fin pb.dim → ℚ := fun i => (q.coeff i : ℚ) / p
  let P : Matrix (Fin pb.dim) (Fin pb.dim) ℚ := (1 : Matrix _ _ ℚ).updateCol j v
  have hdet : P.det = 1 / p := by
    have h1 := Matrix.det_updateCol_sum (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) j v
    have h2 : (fun k => ∑ i, v i • (1 : Matrix (Fin pb.dim) (Fin pb.dim) ℚ) k i) = v := by
      funext k; simp [Matrix.one_apply]
    rw [h2, Matrix.det_one] at h1
    rw [h1]
    simp only [v, j, smul_eq_mul, mul_one]
    rw [show q.coeff q.natDegree = 1 from hq]; simp
  have hvec : ∀ i, IsIntegral ℤ (Matrix.vecMul pb.basis (P.map (algebraMap ℚ _)) i) := by
    intro i
    by_cases hij : i = j
    · subst hij
      have hsum : Matrix.vecMul pb.basis (P.map (algebraMap ℚ _)) j = aeval α q / (p : AdjoinRoot (m.map (Int.castRingHom ℚ))) := by
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P, Matrix.updateCol_self, v, pb.basis_eq_pow]
        rw [aeval_eq_sum_range' (n := pb.dim) (by omega), ← Fin.sum_univ_eq_sum_range (fun i => q.coeff i • α ^ i),
          Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_div₀, map_natCast, map_intCast, zsmul_eq_mul]
        ring
      rw [hsum]
      have hpK : (p : AdjoinRoot (m.map (Int.castRingHom ℚ))) ≠ 0 := by
        have := (map_ne_zero (algebraMap ℚ (AdjoinRoot (m.map (Int.castRingHom ℚ))))).2 hp0
        simpa using this
      obtain ⟨t, ht⟩ := h
      have h6 := congrArg (aeval α) ht
      simp only [map_add, map_mul, map_pow, hroot, zero_mul, add_zero, map_natCast] at h6
      set β := aeval α q / (p : AdjoinRoot (m.map (Int.castRingHom ℚ))) with hβ
      have h7 : β ^ 2 = aeval α b * β + aeval α s := by
        rw [hβ]; field_simp; linear_combination h6
      let B := integralClosure ℤ (AdjoinRoot (m.map (Int.castRingHom ℚ)))
      have hB : IsIntegral B β := by
        refine ⟨X ^ 2 - (C (⟨_, hpoly b⟩ : B) * X + C (⟨_, hpoly s⟩ : B)), ?_, ?_⟩
        · apply monic_X_pow_sub
          exact lt_of_le_of_lt degree_linear_le (by norm_num)
        · simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C]
          change β ^ 2 - (aeval α b * β + aeval α s) = 0
          rw [h7, sub_self]
      exact isIntegral_trans β hB
    · have : Matrix.vecMul pb.basis (P.map (algebraMap ℚ _)) i = α ^ (i : ℕ) := by
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, P, Matrix.updateCol_ne hij, pb.basis_eq_pow]
        simp [Matrix.one_apply, hα]
      rw [this]; exact hαi.pow _
  have hI := Algebra.discr_isIntegral ℚ hvec
  rw [Algebra.discr_of_matrix_vecMul, hdet, show Algebra.discr ℚ pb.basis = _ from hdisc] at hI
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hI
  have h8 : e * m.discr = (p : ℤ) ^ 2 * z := by
    have : ((e * m.discr : ℤ) : ℚ) = (p : ℚ) ^ 2 * z := by
      rw [eq_intCast] at hz
      rw [hz]; field_simp
    exact_mod_cast this
  rcases he with rfl | rfl
  · exact ⟨z, by linarith⟩
  · exact ⟨-z, by linarith⟩


lemma exists_lift (p : ℕ) (hp : p.Prime) (h : (ZMod p)[X]) (hh : h.Monic) :
    ∃ g : ℤ[X], g.Monic ∧ (∀ i, 0 ≤ g.coeff i ∧ g.coeff i < p) ∧ g.map (Int.castRingHom (ZMod p)) = h := by
  have := Fact.mk hp
  let g : ℤ[X] := ∑ i ∈ Finset.range (h.natDegree + 1), monomial i (((h.coeff i).val : ℕ) : ℤ)
  have hc : ∀ i, g.coeff i = (((h.coeff i).val : ℕ) : ℤ) := by
    intro i
    simp only [g, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  refine ⟨g, ?_, ?_, ?_⟩
  · apply monic_of_natDegree_le_of_coeff_eq_one h.natDegree
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hc, coeff_eq_zero_of_natDegree_lt hi]; simp
    · rw [hc, show h.coeff h.natDegree = 1 from hh, ZMod.val_one]; simp
  · intro i
    rw [hc]
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
  · ext i
    rw [coeff_map, hc]; simp

/-- The local ring at a maximal ideal `(p, g)` is integrally closed when `m ∉ (p, g) ^ 2`. -/
lemma local_closed {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (P : Ideal A) [P.IsMaximal]
    (x y q r : A) (hP : P = Ideal.span {x, y}) (h : y * q + x * r = 0) (hqr : ¬ (q ∈ P ∧ r ∈ P)) :
    IsIntegrallyClosed (Localization.AtPrime P) := by
  let φ := algebraMap A (Localization.AtPrime P)
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime P) = Ideal.span {φ x, φ y} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    conv_lhs => rw [show P.map (algebraMap A (Localization P.primeCompl)) =
      (Ideal.span {x, y}).map (algebraMap A (Localization P.primeCompl)) from by rw [← hP]]
    rw [Ideal.map_span, Set.image_pair]
  have hu : ∀ s, s ∉ P → IsUnit (φ s) := fun s hs =>
    IsLocalization.map_units (Localization.AtPrime P) (⟨s, hs⟩ : P.primeCompl)
  have h' : φ y * φ q + φ x * φ r = 0 := by rw [← map_mul, ← map_mul, ← map_add, h, map_zero]
  have hpr : Submodule.IsPrincipal (IsLocalRing.maximalIdeal (Localization.AtPrime P)) := by
    rw [hmax]
    by_cases hq : q ∈ P
    · obtain ⟨u, hu⟩ := (hu r (fun hr => hqr ⟨hq, hr⟩)).exists_left_inv
      refine ⟨φ y, le_antisymm ?_ ?_⟩
      · rw [Ideal.span_le, Set.pair_subset_iff]
        exact ⟨Ideal.mem_span_singleton'.2 ⟨-(u * φ q), by linear_combination -u * h' + φ x * hu⟩,
          Ideal.mem_span_singleton_self _⟩
      · exact Ideal.span_mono (by simp)
    · obtain ⟨u, hu⟩ := (hu q hq).exists_left_inv
      refine ⟨φ x, le_antisymm ?_ ?_⟩
      · rw [Ideal.span_le, Set.pair_subset_iff]
        exact ⟨Ideal.mem_span_singleton_self _,
          Ideal.mem_span_singleton'.2 ⟨-(u * φ r), by linear_combination -u * h' + φ y * hu⟩⟩
      · exact Ideal.span_mono (by simp)
  have : IsPrincipalIdealRing (Localization.AtPrime P) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime P)).out 4 0).1 hpr
  infer_instance

lemma disc_of_obstruction (m g : ℤ[X]) (hm : m.Monic) (hi : Irreducible m) (p : ℕ) (hp : p.Prime)
    (hg : g.Monic) (hobs : IsObstruction m p g) : (p : ℤ) ^ 2 ∣ m.discr := by
  have := Fact.mk hp
  obtain ⟨h1, h2, a, ha⟩ := hobs
  have hdiv := modByMonic_add_div m g
  rw [ha, C_pow] at hdiv
  change red p g ^ 2 ∣ red p m at h2
  have h3 : red p m = red p g * red p (m /ₘ g) := by
    conv_lhs => rw [← hdiv]
    rw [map_add, map_mul, map_mul, map_pow, red_C]; ring
  rw [h3, pow_two] at h2
  obtain ⟨c, b, hq⟩ := red_dvd p _ _ ((mul_dvd_mul_iff_left (Irreducible.ne_zero h1)).1 h2)
  have hgpos : 0 < g.natDegree := by
    have := Irreducible.natDegree_pos h1
    rwa [hg.natDegree_map] at this
  have hle : g.natDegree ≤ m.natDegree := by
    have h4 : g.map (Int.castRingHom (ZMod p)) ∣ m.map (Int.castRingHom (ZMod p)) := ⟨_, h3⟩
    have := natDegree_le_of_dvd h4 (hm.map _).ne_zero
    rwa [hg.natDegree_map, hm.natDegree_map] at this
  have hqm : (m /ₘ g).Monic := by
    rw [Monic, leadingCoeff_divByMonic_of_monic hg (by
      rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hm.ne_zero]; exact_mod_cast hle)]
    exact hm
  refine sq_dvd_discr m hm hi p hp (m /ₘ g) hqm ?_ b (-(a * c)) ⟨c, ?_⟩
  · rw [natDegree_divByMonic m hg]; omega
  · linear_combination (m /ₘ g) * hq + c * hdiv

lemma dedekind_of_no_obstruction (m : ℤ[X]) (hm : m.Monic) (hi : Irreducible m)
    (H : ∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ m.discr →
        ∀ g : ℤ[X], g.Monic → (∀ i, 0 ≤ g.coeff i ∧ g.coeff i < p) → ¬ IsObstruction m p g) :
    IsDedekindDomain (ℤ[X] ⧸ Ideal.span {m}) := by
  have hpr : (Ideal.span {m}).IsPrime := (Ideal.span_singleton_prime hi.ne_zero).2 hi.prime
  have hdom : IsDomain (ℤ[X] ⧸ Ideal.span {m}) := Ideal.Quotient.isDomain _
  have hfin : Module.Finite ℤ (ℤ[X] ⧸ Ideal.span {m}) := hm.finite_quotient
  have hint : Algebra.IsIntegral ℤ (ℤ[X] ⧸ Ideal.span {m}) := Algebra.IsIntegral.of_finite _ _
  have hdim : Ring.DimensionLEOne (ℤ[X] ⧸ Ideal.span {m}) := Ring.DimensionLEOne.of_isIntegral ℤ _
  have hcl : IsIntegrallyClosed (ℤ[X] ⧸ Ideal.span {m}) := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hPm
    set π := Ideal.Quotient.mk (Ideal.span {m}) with hπ
    have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hπm : π m = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self m)
    -- the residue characteristic
    obtain ⟨p, hp, hpP⟩ : ∃ p : ℕ, p.Prime ∧ π (C (p : ℤ)) ∈ P := by
      have h1 : (Ideal.comap (algebraMap ℤ (ℤ[X] ⧸ Ideal.span {m})) P).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
      rcases Ideal.isPrime_int_iff.1 h1.isPrime with h2 | ⟨p, hp, h2⟩
      · exact absurd h2 (Ring.ne_bot_of_isMaximal_of_not_isField h1 Int.not_isField)
      · refine ⟨p, hp, ?_⟩
        have : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (ℤ[X] ⧸ Ideal.span {m})) P := by
          rw [h2]; exact Ideal.mem_span_singleton_self _
        rw [Ideal.mem_comap] at this
        have h3 : π (C (p : ℤ)) = algebraMap ℤ (ℤ[X] ⧸ Ideal.span {m}) (p : ℤ) := by
          simp
        rwa [h3]
    have := Fact.mk hp
    let Q := Ideal.comap π P
    have hQm : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective π hπs
    have hker : RingHom.ker (red p) ≤ Q := by
      intro f hf
      obtain ⟨g, rfl⟩ := (red_eq_zero p f).1 hf
      exact Q.mul_mem_right _ hpP
    have hRm : (Ideal.map (red p) Q).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le (red_surj p) hker
    have hR0 := Ring.ne_bot_of_isMaximal_of_not_isField hRm (Polynomial.not_isField _)
    obtain ⟨h, hh⟩ := (IsPrincipalIdealRing.principal (Ideal.map (red p) Q)).principal
    rw [← Ideal.span] at hh
    have hh0 : h ≠ 0 := by
      rintro rfl
      apply hR0; rw [hh]; simp
    obtain ⟨g, hg, hgc, hgr⟩ := exists_lift p hp (h * C h.leadingCoeff⁻¹) (monic_mul_leadingCoeff_inv hh0)
    have hgs : Ideal.map (red p) Q = Ideal.span {red p g} := by
      rw [hh, coe_mapRingHom, hgr]
      refine (Ideal.span_singleton_mul_right_unit ?_ _).symm
      exact isUnit_C.2 (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.2 hh0)))
    have hgirr : Irreducible (red p g) := by
      have h0 : red p g ≠ 0 := by
        intro h0; apply hR0; rw [hgs, h0]; simp
      have : (Ideal.span {red p g}).IsPrime := by rw [← hgs]; exact hRm.isPrime
      exact ((Ideal.span_singleton_prime h0).1 this).irreducible
    have hQ : Q = Ideal.span {C (p : ℤ), g} := by
      rw [← ideal_eq, ← hgs, Ideal.comap_map_of_surjective _ (red_surj p)]
      exact (sup_eq_left.2 hker).symm
    have hP : P = Ideal.span {π (C (p : ℤ)), π g} := by
      rw [← Ideal.map_comap_of_surjective π hπs P]
      change Ideal.map π Q = _
      rw [hQ, Ideal.map_span, Set.image_pair]
    have hmQ : m ∈ Q := by
      change π m ∈ P
      rw [hπm]; exact zero_mem _
    obtain ⟨r, q, hrq⟩ := Ideal.mem_span_pair.1 (hQ ▸ hmQ)
    by_cases hqr : π q ∈ P ∧ π r ∈ P
    · exfalso
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (hQ ▸ (show q ∈ Q from hqr.1))
      obtain ⟨u', v', huv'⟩ := Ideal.mem_span_pair.1 (hQ ▸ (show r ∈ Q from hqr.2))
      have hform : ∃ a b c, m = g ^ 2 * c + C (p : ℤ) * g * b + C (p : ℤ) ^ 2 * a :=
        ⟨u', u + v', v, by rw [← hrq, ← huv, ← huv']; ring⟩
      have hobs := (obstruction_iff m g p hp hg).2 ⟨hgirr, hform⟩
      refine H p hp ?_ g hg hgc hobs
      exact disc_of_obstruction m g hm hi p hp hg hobs
    · exact local_closed P (π (C (p : ℤ))) (π g) (π q) (π r) hP
        (by rw [← map_mul, ← map_mul, ← map_add, ← hπm]; congr 1; linear_combination hrq) hqr
  exact { }

end OMA.P_mo_265564_c2

theorem OMA.solution : type_of% @OMA.S_mo_265564_c2.main := by
  intro m hm hi
  tfae_have 1 → 2 := by
    intro hD p hp g hg hobs
    obtain ⟨h1, a, b, c, h⟩ := (OMA.P_mo_265564_c2.obstruction_iff m g p hp hg).1 hobs
    exact OMA.P_mo_265564_c2.not_dedekind m g p hp h1 a b c h hD
  tfae_have 2 → 3 := fun H p hp _ g hg _ => H p hp g hg
  tfae_have 3 → 1 := OMA.P_mo_265564_c2.dedekind_of_no_obstruction m hm hi
  tfae_finish
