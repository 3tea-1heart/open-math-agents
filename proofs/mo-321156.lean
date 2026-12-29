import OMAStatements.S_mo_321156

namespace W321156

open Polynomial

lemma span2 {F E : Type*} [Field F] [Field E] [Algebra F E] (h2 : Module.finrank F E = 2) {b : E}
    (hb : b ∉ Set.range (algebraMap F E)) (z : E) :
    ∃ x y : F, z = algebraMap F E x + algebraMap F E y * b := by
  have hli : LinearIndependent F ![1, b] := (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha =>
    hb ⟨a, by rwa [Algebra.algebraMap_eq_smul_one]⟩
  have := (basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])).sum_repr z
  simp [Fin.sum_univ_two, Algebra.smul_def] at this
  exact ⟨_, _, this.symm⟩

lemma quad {F E : Type*} [Field F] [Field E] [Algebra F E] [NeZero (2 : F)]
    (h2 : Module.finrank F E = 2) : ∃ e : F, ¬ IsSquare e ∧ IsSquare (algebraMap F E e) := by
  obtain ⟨b, hb⟩ := SetLike.exists_not_mem_of_ne_top (⊥ : Subalgebra F E) fun h => by
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one, h2] at h; omega
  rw [Algebra.mem_bot] at hb
  obtain ⟨x, y, h⟩ := span2 h2 hb (b * b)
  obtain ⟨m, rfl⟩ : ∃ m, y = 2 * m := ⟨_, (mul_div_cancel₀ y two_ne_zero).symm⟩
  have hg : (b - algebraMap F E m) * (b - algebraMap F E m) = algebraMap F E (x + m * m) := by
    simp only [map_add, map_mul, map_ofNat] at h ⊢
    linear_combination h
  refine ⟨x + m * m, fun ⟨s, hs⟩ => hb ?_, _, hg.symm⟩
  rw [hs, map_mul] at hg
  rcases mul_self_eq_mul_self_iff.1 hg with h | h
  · exact ⟨s + m, by rw [map_add, ← h, sub_add_cancel]⟩
  · exact ⟨-s + m, by rw [map_add, map_neg, ← h, sub_add_cancel]⟩

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
variable {K : Type*} [Field K] [Algebra R K]

lemma all_square (h2 : Module.finrank R K = 2) (z : K) : IsSquare z := by
  obtain ⟨i, hi⟩ : ∃ i : K, i * i = -1 := by
    obtain ⟨e, he, g, hg⟩ := quad h2
    obtain ⟨t, ht⟩ := (IsRealClosed.isSquare_or_isSquare_neg e).resolve_left he
    refine ⟨g / algebraMap R K t, ?_⟩
    rw [div_mul_div_comm, ← hg, ← map_mul, ← ht, map_neg, div_neg, div_self]
    exact (_root_.map_ne_zero _).2 fun h => he (h ▸ IsSquare.zero)
  obtain ⟨a, b, rfl⟩ := span2 h2 (b := i) (fun ⟨a, ha⟩ => by
    have : a * a = -1 := (algebraMap R K).injective (by rw [map_mul, ha, hi, map_neg, map_one])
    nlinarith [mul_self_nonneg a]) z
  by_cases hb : b = 0
  · rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨algebraMap R K s, by simp [hb, hs]⟩
    · refine ⟨i * algebraMap R K s, ?_⟩
      rw [mul_mul_mul_comm, hi, ← map_mul, ← hs]
      simp [hb]
  obtain ⟨r, hr⟩ := IsSquare.of_nonneg (show (0 : R) ≤ a * a + b * b by nlinarith)
  have h0 : (0 : R) < 2 * (a + |r|) := by
    linarith [(abs_lt.1 (sq_lt_sq.1 (show a ^ 2 < r ^ 2 by nlinarith [mul_self_pos.2 hb]))).1]
  obtain ⟨s, hs⟩ := IsSquare.of_nonneg h0.le
  have hr' := congrArg (algebraMap R K) (show a * a + b * b = |r| * |r| by rw [abs_mul_abs_self, hr])
  refine ⟨(algebraMap R K (a + |r|) + algebraMap R K b * i) / algebraMap R K s, ?_⟩
  rw [div_mul_div_comm, ← map_mul, ← hs, eq_div_iff ((_root_.map_ne_zero _).2 h0.ne')]
  simp only [map_add, map_mul, map_ofNat] at hr' ⊢
  linear_combination hr' - algebraMap R K b * algebraMap R K b * hi

lemma closed (h2 : Module.finrank R K = 2) : IsAlgClosed K := by
  have : FiniteDimensional R K := Module.finite_of_finrank_eq_succ h2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap R K).injective
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have := Fact.mk hp
  have := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have : FiniteDimensional R (AdjoinRoot p) := Module.Finite.trans K _
  have : IsAlgClosure R (AlgebraicClosure (AdjoinRoot p)) :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans R (AdjoinRoot p) _⟩
  let L := IntermediateField.normalClosure R (AdjoinRoot p) (AlgebraicClosure (AdjoinRoot p))
  let := Algebra.compHom L (algebraMap K (AdjoinRoot p))
  have : IsScalarTower K (AdjoinRoot p) L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R K L := .to₁₂₄ R K (AdjoinRoot p) L
  have : IsGalois R L := ⟨⟩
  have : IsGalois K L := .tower_top_of_isGalois R K L
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite R K L
  let P : Sylow 2 Gal(L/R) := default
  have hP : P.1.index = 1 := by
    have hE := IntermediateField.finrank_eq_fixingSubgroup_index _ (IntermediateField.fixedField P.1)
    rw [IntermediateField.fixingSubgroup_fixedField] at hE
    obtain ⟨α, hα⟩ := Field.exists_primitive_element R (IntermediateField.fixedField P.1)
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hE] at hα
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := minpoly R α)
      (hα ▸ Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 P.not_dvd_index))
    rw [← hα]
    exact natDegree_eq_of_degree_eq_some
      (degree_eq_one_of_irreducible_of_root (minpoly.irreducible (.of_finite R α)) hx)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup'
  have hd : Module.finrank K L ∣ 2 ^ n := ⟨2, by
    rw [← hn, ← one_mul (Nat.card _), ← hP, Subgroup.index_mul_card, IsGalois.card_aut_eq_finrank,
      ← Module.finrank_mul_finrank R K L, h2, mul_comm]⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  have h1 : Module.finrank K L = 1 := by
    rcases m with _ | m
    · exact hm
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := Gal(L/K)) 2 (n := m)
      (by rw [IsGalois.card_aut_eq_finrank, hm]; exact pow_dvd_pow 2 m.le_succ)
    have h3 := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
    rw [IntermediateField.finrank_fixedField_eq_card, hH, hm, pow_succ'] at h3
    obtain ⟨e, he, -⟩ := quad (Nat.eq_of_mul_eq_mul_right (by positivity) h3)
    exact (he (all_square h2 e)).elim
  exact exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos one_pos).2
    (finrank_quotient_span_eq_natDegree.symm.trans
      (Nat.eq_one_of_mul_eq_one_right (h1 ▸ Module.finrank_mul_finrank K (AdjoinRoot p) L))))

end W321156

theorem OMA.solution : type_of% @OMA.S_mo_321156.main := by
  intro R _ _ _ _
  constructor
  · have : Fact (∀ r : R, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by nlinarith⟩
    exact ⟨QuadraticAlgebra R (-1) 0, inferInstance, inferInstance,
      QuadraticAlgebra.finrank_eq_two _ _⟩
  · intro K _ _ h2
    have := W321156.closed (R := R) h2
    exact ⟨this, fun σ _ I => MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) I⟩
