import OMAStatements.S_mo_247824

-- Iwahori: in the expansion along column 0 only the entry (n, 1) contributes to the coefficient of t, so the characteristic
-- polynomial is Eisenstein. Hyperspecial: Hensel lifts of the n distinct roots give a monic divisor of full degree.

open PowerSeries hiding map
open Polynomial hiding X C constantCoeff X_dvd_iff coeff X_pow_dvd_iff coeff_X_pow X_ne_zero
open OMA.S_mo_247824 Matrix
theorem P {n} {M : Mat n} (T : Multiset (LaurentSeries ℂ)) (h : T.Nodup) (c : T.card = n) (r : ∀ x ∈ T, (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly.IsRoot x) : HasType M (.replicate n 1) := by
  have m := charpoly_monic (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)))
  have e := eq_of_monic_of_dvd_of_natDegree_le (monic_multiset_prod_of_monic T _ fun x _ => monic_X_sub_C x) m ((Multiset.prod_X_sub_C_dvd_iff_le_roots m.ne_zero T).2 ((Multiset.le_iff_subset h).2 fun x k => (mem_roots m.ne_zero).2 (r x k))) (by simp [charpoly_natDegree_eq_dim, c])
  refine ⟨?_, T.map (Polynomial.X - Polynomial.C ·), ?_, e.symm, by simp [Function.comp_def, c]⟩
  · rw [e]
    exact ((separable_prod_X_sub_C_iff' (f := id) (s := ⟨T, h⟩)).2 fun _ _ _ _ h => h).squarefree
  · simp only [Multiset.mem_map]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨monic_X_sub_C x, irreducible_X_sub_C x⟩
theorem P2 {n} {M : Mat n} (h : M ∈ hyperspecialRadical n) (g : LeadingGeneric M) : HasType M (.replicate n 1) := by
  choose N k using fun i j => X_dvd_iff.2 (h i j)
  have v (f : Polynomial ℂ⟦X⟧) x : constantCoeff (f.eval x) = (f.map constantCoeff).eval (constantCoeff x) := by rw [eval_map, eval₂_at_apply]
  rw [LeadingGeneric, show M.map (coeff 1) = (of N).map constantCoeff by ext i j; simp [k, coeff_one_mul], charpoly_map] at g
  have m := charpoly_monic (of N)
  have L r (h : r ∈ ((of N).charpoly.map constantCoeff).roots) : ∃ a, (of N).charpoly.eval a = 0 ∧ constantCoeff a = r := by
    have h := (mem_roots'.1 h).2
    obtain ⟨a, b, c⟩ := HenselianRing.is_henselian (I := Ideal.span {(X : ℂ⟦X⟧)}) _ m (C r) (by simpa [Ideal.mem_span_singleton, X_dvd_iff, v] using h) (.map _ (by
      rw [isUnit_iff_constantCoeff, v, ← derivative_map]
      simpa using g.eval₂_derivative_ne_zero (RingHom.id ℂ) h))
    exact ⟨a, b, by simpa [Ideal.mem_span_singleton, X_dvd_iff, sub_eq_zero] using c⟩
  choose! a b c using L
  refine P (((of N).charpoly.map constantCoeff).roots.map fun r => algebraMap _ _ (X * a r)) ((nodup_roots g).map_on fun x i y j e => ?_) ?_ ?_
  · rw [← c x i, ← c y j, mul_left_cancel₀ X_ne_zero (IsFractionRing.injective _ _ e)]
  · rw [Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin]
  · simp only [Multiset.mem_map]
    rintro _ ⟨r, h, rfl⟩
    rw [charpoly_map]
    apply IsRoot.map
    have := b r h
    rw [eval_charpoly] at this
    rw [IsRoot, eval_charpoly, show scalar _ (X * a r) - M = X (R := ℂ) • (scalar _ (a r) - of N) by ext1 i j; by_cases i = j <;> simp_all [mul_sub], det_smul, this, mul_zero]
theorem P3 {m} {M : Mat (m + 1)} (h : M ∈ iwahoriRadical (m + 1)) (g : AffineGeneric M) : HasType M {m + 1} := by
  have u : (M.map constantCoeff).IsUpperTriangular := fun i j k => h i j k.le
  have o := M.charpoly_monic
  have d : coeff 1 M.det ≠ 0 := by
    rw [det_succ_column_zero, map_sum, Finset.sum_eq_single (Fin.last m)]
    · simp [coeff_one_mul, h (Fin.last m) 0 (Fin.zero_le _), g.2]
      rw [RingHom.map_det, det_of_isUpperTriangular, ← ne_eq, Finset.prod_ne_zero_iff]
      · exact fun i _ => g.1 i
      · intro i j k
        exact h _ _ (by simpa using Fin.succ_le_castSucc_iff.2 k)
    · intro i _ k
      obtain ⟨z, e⟩ := Fin.exists_succAbove_eq k.symm
      simp only [coeff_one_mul, map_mul, h i 0 (Fin.zero_le _), RingHom.map_det]
      rw [det_eq_zero_of_row_eq_zero z fun j => h _ _ (e ▸ Fin.le_last _)]
      simp
    · simp
  have : Irreducible M.charpoly := by
    refine IsEisensteinAt.irreducible (𝓟 := Ideal.span {X}) ⟨?_, fun {i} k => ?_, fun k => d ?_⟩ span_X_isPrime o.isPrimitive (by simp [charpoly_natDegree_eq_dim])
    · simp [o.leadingCoeff, Ideal.mem_span_singleton, X_dvd_iff]
    · have := congr(Polynomial.coeff $(M.charpoly_map constantCoeff) i)
      rw [charpoly_of_isUpperTriangular _ u] at this
      simp [show ∀ i, constantCoeff (M i i) = 0 from fun i => h i i le_rfl, Polynomial.coeff_X_pow] at this
      rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at k
      rw [Ideal.mem_span_singleton, X_dvd_iff, ← this, if_neg k.ne]
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at k
      rw [det_eq_sign_charpoly_coeff]
      exact X_pow_dvd_iff.1 (k.mul_left _) 1 one_lt_two
  have : Irreducible (M.map (algebraMap ℂ⟦X⟧ (LaurentSeries ℂ))).charpoly := by
    rw [charpoly_map]
    exact o.irreducible_iff_irreducible_map_fraction_map.1 this
  exact ⟨this.squarefree, {_}, by simpa [charpoly_monic], Multiset.prod_singleton _, by simp [charpoly_natDegree_eq_dim]⟩
theorem OMA.solution : type_of% @OMA.S_mo_247824.main := by
  refine ⟨fun m => ⟨⟨fun i j => if i < j then 1 else X, fun i j h => by simp [h.not_gt], fun i => by simp, by simp⟩, fun M => P3⟩, fun n => ⟨⟨diagonal fun i => X * C (i : ℂ), fun i j => ?_, ?_⟩, fun M => P2⟩⟩
  · by_cases i = j <;> simp_all
  · rw [LeadingGeneric, diagonal_map (by simp), charpoly_diagonal, separable_prod_X_sub_C_iff]
    intro i j
    simp [coeff_one_mul, Fin.ext_iff]
