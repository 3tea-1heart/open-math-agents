import OMAStatements.S_mo_346962_c2

namespace OMA.P_mo_346962_c2
open Matrix Polynomial OMA.S_mo_346962_c2

lemma symm_of_eigen {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → (Fin n → ℝ)) (μ : Fin n → ℝ)
    (hv : LinearIndependent ℝ v) (h : ∀ i, T *ᵥ v i = μ i • v i) : ∃ P, Symmetrizes P T := by
  have hu : IsUnit (Matrix.of v)ᵀ.det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact linearIndependent_rows_iff_isUnit.mp hv
  refine ⟨(Matrix.of v)ᵀ, hu, ?_⟩
  have e : T * (Matrix.of v)ᵀ = (Matrix.of v)ᵀ * diagonal μ := by
    ext i j
    have := congrFun (h j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal, mul_apply]
    simp only [transpose_apply, of_apply]
    rw [this, mul_comm]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul]
  exact isSymm_diagonal μ

lemma aeval_mul_eq {n : ℕ} (T Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (h : T * Q = Q * diagonal d) (q : ℝ[X]) :
    aeval T q * Q = Q * diagonal (fun i => q.eval (d i)) := by
  have hp : ∀ k : ℕ, T ^ k * Q = Q * diagonal (fun i => d i ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, diagonal_mul_diagonal]
      simp [pow_succ]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mul, hp, hq, eval_add, ← Matrix.mul_add, diagonal_add]
  | monomial k a =>
    rw [aeval_monomial, Matrix.mul_assoc, hp, ← Matrix.mul_assoc]
    ext i j
    simp [Matrix.mul_diagonal, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul]
    ring

lemma cond_of_symm {n : ℕ} (T P : Matrix (Fin n) (Fin n) ℝ) (h : Symmetrizes P T) :
    (minpoly ℝ T).Splits ∧ Squarefree (minpoly ℝ T) := by
  classical
  obtain ⟨hu, hs⟩ := h
  have hH : (P⁻¹ * T * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hs
  obtain ⟨U, V, d, hUV, hJ⟩ : ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), V * U = 1 ∧
      P⁻¹ * T * P = U * diagonal d * V := by
    refine ⟨(hH.eigenvectorUnitary : Matrix _ _ ℝ), star (hH.eigenvectorUnitary : Matrix _ _ ℝ),
      hH.eigenvalues, ?_, ?_⟩
    · exact Unitary.coe_star_mul_self _
    · have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
  have hUV' : U * V = 1 := mul_eq_one_comm.mp hUV
  have hT : T * (P * U) = (P * U) * diagonal d := by
    have : P * (P⁻¹ * T * P) * U = P * (U * diagonal d * V) * U := by rw [hJ]
    calc T * (P * U) = (P * P⁻¹) * T * P * U := by rw [mul_nonsing_inv _ hu]; simp [Matrix.mul_assoc]
      _ = P * (P⁻¹ * T * P) * U := by simp only [Matrix.mul_assoc]
      _ = P * (U * diagonal d * V) * U := this
      _ = P * U * diagonal d * (V * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUV, Matrix.mul_one]
  set q : ℝ[X] := ∏ x ∈ Finset.univ.image d, (X - C x) with hq
  have h0 : aeval T q = 0 := by
    have h1 := aeval_mul_eq T (P * U) d hT q
    have h2 : (fun i => q.eval (d i)) = 0 := by
      ext i
      rw [hq, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
    rw [h2] at h1
    have h3 : (P * U) * (V * P⁻¹) = 1 := by
      calc (P * U) * (V * P⁻¹) = P * (U * V) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUV', Matrix.mul_one, mul_nonsing_inv _ hu]
    calc aeval T q = aeval T q * ((P * U) * (V * P⁻¹)) := by rw [h3, Matrix.mul_one]
      _ = (aeval T q * (P * U)) * (V * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hd : minpoly ℝ T ∣ q := minpoly.dvd ℝ T h0
  have hm : q.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  refine ⟨Splits.of_dvd (Splits.prod fun x _ => Splits.X_sub_C x) hm.ne_zero hd, ?_⟩
  refine Squarefree.squarefree_of_dvd hd ?_
  exact (separable_prod_X_sub_C_iff'.mpr (by intro x _ y _ h; exact h)).squarefree

lemma ker_le {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.End ℝ V) (s : Finset ℝ) :
    LinearMap.ker (aeval f (∏ x ∈ s, (X - C x))) ≤ Submodule.span ℝ {v | ∃ μ : ℝ, f v = μ • v} := by
  classical
  induction s using Finset.induction_on with
  | empty => intro v hv; simp at hv; simp [hv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hc : IsCoprime (X - C a) (∏ x ∈ s, (X - C x)) :=
      IsCoprime.prod_right fun x hx => isCoprime_X_sub_C_of_isUnit_sub (by
        have : a ≠ x := by rintro rfl; exact ha hx
        exact (sub_ne_zero.mpr this).isUnit)
    rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hc]
    refine sup_le ?_ ih
    intro v hv
    apply Submodule.subset_span
    refine ⟨a, ?_⟩
    simpa [sub_eq_zero] using hv

lemma symm_of_cond {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ)
    (h : (minpoly ℝ T).Splits ∧ Squarefree (minpoly ℝ T)) : ∃ P, Symmetrizes P T := by
  classical
  obtain ⟨hs, hsq⟩ := h
  have hm : (minpoly ℝ T).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral T)
  have hnd : (minpoly ℝ T).roots.Nodup := nodup_roots (PerfectField.separable_iff_squarefree.mpr hsq)
  have hp : minpoly ℝ T = ∏ x ∈ (minpoly ℝ T).roots.toFinset, (X - C x) := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
    rw [Finset.prod_multiset_map_count]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.mp hx), pow_one]
  have hf : aeval (toLin' T) (minpoly ℝ T) = 0 := by
    have := Polynomial.aeval_algHom_apply (toLinAlgEquiv' (R := ℝ) (n := Fin n)).toAlgHom T (minpoly ℝ T)
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hspan : ⊤ ≤ Submodule.span ℝ {v | ∃ μ : ℝ, toLin' T v = μ • v} := by
    have := ker_le (toLin' T) (minpoly ℝ T).roots.toFinset
    rw [← hp, hf, LinearMap.ker_zero] at this
    exact this
  let b := Module.Basis.ofSpan hspan
  have hb : ∀ i, ∃ μ : ℝ, toLin' T (b i) = μ • b i := fun i =>
    Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  have : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_fin_fun] at hc
  let e := (Fintype.equivFinOfCardEq hc.symm).symm
  choose μ hμ using hb
  exact symm_of_eigen T (fun i => b (e i)) (fun i => μ (e i))
    (b.linearIndependent.comp _ e.injective) fun i => by simpa using hμ (e i)

lemma trace_ineq {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h : J.IsSymm) :
    (J * J * J).trace ^ 2 ≤ (J * J).trace ^ 3 := by
  have hs : ∀ i j, J i j = J j i := fun i j => h.apply j i
  have e2 : (J * J).trace = ∑ i, ∑ j, J i j ^ 2 := by
    simp only [trace, diag, mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  have e3 : (J * J * J).trace = ∑ x : Fin n × Fin n, (J * J) x.1 x.2 * J x.1 x.2 := by
    rw [Fintype.sum_prod_type]
    simp only [trace, diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have e4 : ∑ x : Fin n × Fin n, (J * J) x.1 x.2 ^ 2 ≤ (J * J).trace ^ 2 := by
    rw [Fintype.sum_prod_type, e2, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_apply]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hs k j]
  have e5 : ∑ x : Fin n × Fin n, J x.1 x.2 ^ 2 = (J * J).trace := by
    rw [Fintype.sum_prod_type, e2]
  have h0 : 0 ≤ (J * J).trace := by rw [← e5]; positivity
  rw [e3]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [e5]
  nlinarith [mul_le_mul_of_nonneg_right e4 h0]

/-- The matrix for part 2. -/
noncomputable def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 2) ∨ ((i : ℕ) = 2 ∧ (j : ℕ) = 0) then 1
  else if (i : ℕ) ≠ j ∧ (i : ℕ) ≤ j + 2 ∧ (j : ℕ) ≤ i + 2 then 1 / (2 * (n : ℝ) ^ 2) else 0

lemma part2 (n : ℕ) (hn : 3 ≤ n) : ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Pentadiagonal T ∧ PositiveProducts T ∧ ¬ ∃ P, Symmetrizes P T := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < 1 / (2 * (n : ℝ) ^ 2) := by positivity
  have he1 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hnn : ∀ i j, 0 ≤ A n i j := by
    intro i j; unfold A; split_ifs <;> first | exact he.le | norm_num
  refine ⟨A n, ?_, ?_, ?_⟩
  · intro i j hij
    constructor
    · unfold A; rw [if_neg (by omega), if_neg (by omega)]
    · unfold A; rw [if_neg (by omega), if_neg (by omega)]
  · intro i j hij hj
    have hij' : (i : ℕ) < j := hij
    have hp : ∀ i j : Fin n, (i : ℕ) ≠ j → (i : ℕ) ≤ j + 2 → (j : ℕ) ≤ i + 2 → 0 < A n i j := by
      intro i j h1 h2 h3
      unfold A; split_ifs with h h'
      · norm_num
      · exact he
      · exact absurd ⟨h1, h2, h3⟩ h'
    exact mul_pos (hp i j (by omega) (by omega) (by omega)) (hp j i (by omega) (by omega) (by omega))
  · rintro ⟨P, hu, hs⟩
    have hi := trace_ineq _ hs
    have e2 : P⁻¹ * A n * P * (P⁻¹ * A n * P) = P⁻¹ * (A n * A n) * P := by
      calc _ = P⁻¹ * A n * (P * P⁻¹) * A n * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have e3 : P⁻¹ * (A n * A n) * P * (P⁻¹ * A n * P) = P⁻¹ * (A n * A n * A n) * P := by
      calc _ = P⁻¹ * (A n * A n) * (P * P⁻¹) * A n * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [mul_nonsing_inv _ hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have ht : ∀ M : Matrix (Fin n) (Fin n) ℝ, (P⁻¹ * M * P).trace = M.trace := by
      intro M
      rw [trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [e2, e3, ht, ht] at hi
    have h2 : (A n * A n).trace ≤ 1 / 2 := by
      have : ∀ i j, A n i j * A n j i ≤ 1 / (2 * (n : ℝ) ^ 2) := by
        intro i j
        unfold A
        split_ifs <;> first | omega | nlinarith | (norm_num; try positivity)
      calc (A n * A n).trace = ∑ i, ∑ j, A n i j * A n j i := by simp [trace, diag, mul_apply]
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, 1 / (2 * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j
        _ = 1 / 2 := by simp; field_simp
    have h20 : 0 ≤ (A n * A n).trace := by
      simp only [trace, diag, mul_apply]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn _ _) (hnn _ _)
    have h3 : 1 ≤ (A n * A n * A n).trace := by
      let a : Fin n := ⟨0, by omega⟩
      let b : Fin n := ⟨1, by omega⟩
      let c : Fin n := ⟨2, by omega⟩
      have h1 : A n a b * A n b c ≤ (A n * A n) a c := by
        rw [mul_apply]
        exact Finset.single_le_sum (f := fun k => A n a k * A n k c)
          (fun k _ => mul_nonneg (hnn _ _) (hnn _ _)) (Finset.mem_univ b)
      have h20 : ∀ i j, 0 ≤ (A n * A n) i j := fun i j => by
        rw [mul_apply]; exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn _ _) (hnn _ _)
      have h2 : (A n * A n) a c * A n c a ≤ (A n * A n * A n) a a := by
        rw [mul_apply (M := A n * A n)]
        exact Finset.single_le_sum (f := fun k => (A n * A n) a k * A n k a)
          (fun k _ => mul_nonneg (h20 _ _) (hnn _ _)) (Finset.mem_univ c)
      have h3 : (A n * A n * A n) a a ≤ (A n * A n * A n).trace := by
        refine Finset.single_le_sum (f := fun k => (A n * A n * A n) k k) (fun k _ => ?_)
          (Finset.mem_univ a)
        rw [mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (h20 _ _) (hnn _ _)
      have x1 : A n a b = 1 := by simp [A, a, b]
      have x2 : A n b c = 1 := by simp [A, b, c]
      have x3 : A n c a = 1 := by simp [A, a, c]
      rw [x1, x2] at h1
      rw [x3] at h2
      linarith
    have : (A n * A n).trace ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ h20 h2 3
    nlinarith

/-- The diagonal of the matrix for part 3: `1, 2, 0, 3, 4, ...`. -/
def lam (a : ℕ) : ℕ := if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 0 else a

lemma lam_inj {a b : ℕ} (h : lam a = lam b) : a = b := by
  unfold lam at h; split_ifs at h <;> omega

/-- The upper triangular part. -/
def B0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (i : ℕ) = j then (lam i : ℝ)
  else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 2
  else if (i : ℕ) = 1 ∧ (j : ℕ) = 2 then 2
  else if (i : ℕ) = 0 ∧ (j : ℕ) = 2 then 1 else 0

/-- The small part. -/
def B1 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (i : ℕ) ≠ j ∧ (i : ℕ) ≤ j + 2 ∧ (j : ℕ) ≤ i + 2 ∧ ¬ ((i : ℕ) < j ∧ (j : ℕ) ≤ 2) then 1 else 0

/-- The matrix for part 3. -/
def B (n : ℕ) (e : ℝ) : Matrix (Fin n) (Fin n) ℝ := B0 n + e • B1 n

/-- Its characteristic polynomial as a function. -/
noncomputable def chi (n : ℕ) (e x : ℝ) : ℝ := (x • (1 : Matrix (Fin n) (Fin n) ℝ) - B n e).det

lemma chi_cont (n : ℕ) : Continuous fun p : ℝ × ℝ => chi n p.1 p.2 := by
  unfold chi B
  fun_prop

lemma chi_zero (n : ℕ) (x : ℝ) : chi n 0 x = ∏ i : Fin n, (x - lam i) := by
  unfold chi B
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [B0]
  · intro i j hij
    have hij' : (j : ℕ) < i := hij
    have : i ≠ j := by rintro rfl; omega
    have h0 : B0 n i j = 0 := by
      unfold B0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [h0, one_apply_ne this]

lemma chi_neg (n : ℕ) (i : Fin n) : chi n 0 (lam i - 1/2) * chi n 0 (lam i + 1/2) < 0 := by
  rw [chi_zero, chi_zero, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_neg_of_neg_of_pos (by ring_nf; norm_num) (Finset.prod_pos fun j hj => ?_)
  have hne : lam i ≠ lam j := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext (lam_inj h)).symm
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (lam i : ℝ) + 1 ≤ lam j := by exact_mod_cast h
    nlinarith
  · have : (lam j : ℝ) + 1 ≤ lam i := by exact_mod_cast h
    nlinarith

lemma exists_eps (n : ℕ) : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 10 ∧
    ∀ i : Fin n, chi n e (lam i - 1/2) * chi n e (lam i + 1/2) < 0 := by
  have h1 : ∀ᶠ e in nhds (0 : ℝ), ∀ i : Fin n, chi n e (lam i - 1/2) * chi n e (lam i + 1/2) < 0 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun e : ℝ => chi n e (lam i - 1/2) * chi n e (lam i + 1/2) :=
      ((chi_cont n).comp (by fun_prop : Continuous fun e : ℝ => (e, (lam i : ℝ) - 1/2))).mul
        ((chi_cont n).comp (by fun_prop : Continuous fun e : ℝ => (e, (lam i : ℝ) + 1/2)))
    exact hc.continuousAt.eventually_lt continuousAt_const (chi_neg n i)
  have h2 : ∀ᶠ e in nhds (0 : ℝ), e < 1 / 10 := eventually_lt_nhds (by norm_num)
  have h3 := (h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨e, ⟨ha, hb⟩, hc⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨e, hc, hb.le, ha⟩

lemma B_symm (n : ℕ) (e : ℝ)
    (h : ∀ i : Fin n, chi n e (lam i - 1/2) * chi n e (lam i + 1/2) < 0) :
    ∃ P, Symmetrizes P (B n e) := by
  have hr : ∀ i : Fin n, ∃ x : ℝ, |x - lam i| < 1 / 2 ∧ chi n e x = 0 := by
    intro i
    have hc : ContinuousOn (chi n e) (Set.uIcc ((lam i : ℝ) - 1/2) (lam i + 1/2)) :=
      ((chi_cont n).comp (by fun_prop : Continuous fun x : ℝ => (e, x))).continuousOn
    have h0 : (0 : ℝ) ∈ Set.uIcc (chi n e (lam i - 1/2)) (chi n e (lam i + 1/2)) := by
      rw [Set.mem_uIcc]
      rcases mul_neg_iff.mp (h i) with h | h
      · exact Or.inr ⟨h.2.le, h.1.le⟩
      · exact Or.inl ⟨h.1.le, h.2.le⟩
    obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hc h0
    rw [Set.uIcc_of_le (by linarith)] at hx
    refine ⟨x, ?_, hx0⟩
    have n1 : x ≠ lam i - 1/2 := by rintro rfl; have := h i; rw [hx0] at this; simp at this
    have n2 : x ≠ lam i + 1/2 := by rintro rfl; have := h i; rw [hx0] at this; simp at this
    rw [abs_lt]
    constructor
    · have := lt_of_le_of_ne hx.1 (Ne.symm n1); linarith
    · have := lt_of_le_of_ne hx.2 n2; linarith
  choose μ hμ h0 using hr
  have hinj : Function.Injective μ := by
    intro i j hij
    by_contra hne
    have hne : lam i ≠ lam j := fun h => hne (Fin.ext (lam_inj h))
    have hi := abs_lt.mp (hμ i)
    have hj := abs_lt.mp (hμ j)
    rw [hij] at hi
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (lam i : ℝ) + 1 ≤ lam j := by exact_mod_cast h
      linarith
    · have : (lam j : ℝ) + 1 ≤ lam i := by exact_mod_cast h
      linarith
  have hv : ∀ i, ∃ v : Fin n → ℝ, v ≠ 0 ∧ B n e *ᵥ v = μ i • v := by
    intro i
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.mpr (h0 i)
    refine ⟨v, hv, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h
    exact h.symm
  choose v hv hv' using hv
  refine symm_of_eigen _ v μ ?_ hv'
  refine Module.End.eigenvectors_linearIndependent' (toLin' (B n e)) μ hinj v fun i => ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨by simpa using hv' i, hv i⟩

lemma sum3 {n : ℕ} (f : Fin n → ℝ) (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 0) : ∑ k, f k = f a + f b + f c := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c})]
  · rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, add_assoc]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2.1 hk.2.2

lemma sum4 {n : ℕ} (f : Fin n → ℝ) (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → f k = 0) : ∑ k, f k = f a + f b + f c + f d := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {a, b, c, d})]
  · rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact h k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2

lemma final_ineq (e r p q z s t : ℝ) (he : 0 < e) (he1 : e ≤ 1 / 10) (hp : 0 < p) (hq : 0 < q)
    (hz : 0 < z) (hcs : s ^ 2 ≤ p * q) (hr : r = 0 ∨ r = e ^ 2 * s)
    (h1 : s + 2 * q + t = e * p + 2 * s)
    (h2 : 2 * t + z = e * p + e * s)
    (h3 : 2 * t + 2 * z + r = e * s + e * q) : False := by
  have h4 : z + r + e * p = e * q := by linarith
  have h5 : s * (1 - e / 2) = 2 * q - z / 2 - e * p / 2 := by linarith
  have hs : 3 / 2 * q ≤ s := by
    rcases hr with rfl | rfl
    · nlinarith
    · have : s * (1 - e / 2 - e ^ 2 / 2) = q * (2 - e / 2) := by linarith
      have h6 : 0 < 1 - e / 2 - e ^ 2 / 2 := by nlinarith
      have h7 : 0 < s := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg_of_nonpos_of_nonpos hc (neg_nonpos.mpr h6.le)]
      nlinarith [mul_pos h7 he, mul_pos h7 (pow_pos he 2)]
  have hpq : p ≤ q := by
    have hr0 : 0 ≤ r := by
      rcases hr with rfl | rfl
      · exact le_rfl
      · have : 0 < s := by linarith
        positivity
    have : e * p ≤ e * q := by linarith
    exact le_of_mul_le_mul_left this he
  nlinarith

lemma B_not (n : ℕ) (hn : 3 ≤ n) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1 / 10)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : LowerBidiagonal P) (h : Symmetrizes P (B n e)) : False := by
  obtain ⟨hu, hs⟩ := h
  set S := P * Pᵀ with hS
  have hSs : ∀ i j, S i j = S j i := by
    intro i j; simp only [hS, mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hS0 : ∀ i j : Fin n, (i : ℕ) + 2 ≤ j → S i j = 0 := by
    intro i j hij
    simp only [hS, mul_apply, transpose_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : (i : ℕ) = k ∨ (i : ℕ) = k + 1
    · rw [hP j k (by omega) (by omega), mul_zero]
    · rw [hP i k (by omega) (by omega), zero_mul]
  have hS0' : ∀ i j : Fin n, (j : ℕ) + 2 ≤ i → S i j = 0 := fun i j h => by rw [hSs, hS0 j i h]
  have hpos : ∀ i, 0 < S i i := by
    intro i
    simp only [hS, mul_apply, transpose_apply]
    have h0 : 0 ≤ ∑ k, P i k * P i k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (P i k))).mp h.symm
    refine hu.ne_zero (det_eq_zero_of_row_eq_zero i fun k => ?_)
    simpa using this k (Finset.mem_univ k)
  have hcs : ∀ i j, S i j ^ 2 ≤ S i i * S j j := by
    intro i j
    simp only [hS, mul_apply, transpose_apply]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    simp only [sq]
  have hTS : ∀ i j, (B n e * S) i j = (B n e * S) j i := by
    have e1 : B n e * S = P * (P⁻¹ * B n e * P) * Pᵀ := by
      calc B n e * S = (P * P⁻¹) * B n e * (P * Pᵀ) := by rw [mul_nonsing_inv _ hu, Matrix.one_mul]
        _ = _ := by simp only [Matrix.mul_assoc]
    have e2 : (B n e * S)ᵀ = B n e * S := by
      rw [e1, transpose_mul, transpose_mul, transpose_transpose, hs.eq, ← Matrix.mul_assoc]
    intro i j
    exact congrFun (congrFun e2 j) i
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ac : a ≠ c := by simp [a, c]
  have bc : b ≠ c := by simp [b, c]
  have ge3 : ∀ k : Fin n, k ≠ a → k ≠ b → k ≠ c → 3 ≤ (k : ℕ) := by
    intro k h1 h2 h3
    have h1 : (k : ℕ) ≠ 0 := fun h => h1 (Fin.ext h)
    have h2 : (k : ℕ) ≠ 1 := fun h => h2 (Fin.ext h)
    have h3 : (k : ℕ) ≠ 2 := fun h => h3 (Fin.ext h)
    omega
  have hB0 : ∀ i j : Fin n, (i : ℕ) + 3 ≤ j ∨ (j : ℕ) + 3 ≤ i → B n e i j = 0 := by
    intro i j h
    simp only [B, B0, B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    simp
  have q01 := hTS a b
  have q02 := hTS a c
  have q12 := hTS b c
  rw [mul_apply, mul_apply] at q01 q02 q12
  have T00 : B n e a a = 1 := by simp [B, B0, B1, lam, a]
  have T01 : B n e a b = 2 := by simp [B, B0, B1, lam, a, b]
  have T02 : B n e a c = 1 := by simp [B, B0, B1, lam, a, c]
  have T10 : B n e b a = e := by simp [B, B0, B1, lam, a, b]
  have T11 : B n e b b = 2 := by simp [B, B0, B1, lam, b]
  have T12 : B n e b c = 2 := by simp [B, B0, B1, lam, b, c]
  have T20 : B n e c a = e := by simp [B, B0, B1, lam, a, c]
  have T21 : B n e c b = e := by simp [B, B0, B1, lam, b, c]
  have T22 : B n e c c = 0 := by simp [B, B0, B1, lam, c]
  have Sac : S a c = 0 := hS0 _ _ (by simp [a, c])
  have Sca : S c a = 0 := hS0' _ _ (by simp [a, c])
  rw [sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
      rw [hB0 a k (Or.inl (by have := ge3 k h1 h2 h3; simpa [a] using this)), zero_mul]),
    sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
      rw [hS0' k a (by have := ge3 k h1 h2 h3; simp [a]; omega), mul_zero])] at q01
  rw [sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
      rw [hB0 a k (Or.inl (by have := ge3 k h1 h2 h3; simpa [a] using this)), zero_mul]),
    sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
      rw [hS0' k a (by have := ge3 k h1 h2 h3; simp [a]; omega), mul_zero])] at q02
  rw [sum3 (fun k => B n e c k * S k b) a b c ab ac bc (fun k h1 h2 h3 => by
      show B n e c k * S k b = 0
      rw [hS0' k b (by have := ge3 k h1 h2 h3; simp [b]; omega), mul_zero])] at q12
  have hr : ∃ r, (r = 0 ∨ r = e ^ 2 * S a b) ∧ ∑ k, B n e b k * S k c =
      B n e b a * S a c + B n e b b * S b c + B n e b c * S c c + r := by
    rcases Nat.lt_or_ge 3 n with h4 | h4
    · let d : Fin n := ⟨3, h4⟩
      have ad : a ≠ d := by simp [a, d]
      have bd : b ≠ d := by simp [b, d]
      have cd : c ≠ d := by simp [c, d]
      refine ⟨B n e b d * S d c, Or.inr ?_, sum4 _ a b c d ab ac bc ad bd cd fun k h1 h2 h3 h5 => ?_⟩
      · have q03 := hTS a d
        rw [mul_apply, mul_apply] at q03
        rw [sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
            rw [hB0 a k (Or.inl (by have := ge3 k h1 h2 h3; simpa [a] using this)), zero_mul]),
          sum3 _ a b c ab ac bc (fun k h1 h2 h3 => by
            rw [hS0' k a (by have := ge3 k h1 h2 h3; simp [a]; omega), mul_zero])] at q03
        have T13 : B n e b d = e := by simp [B, B0, B1, lam, b, d]
        have T31 : B n e d b = e := by simp [B, B0, B1, lam, b, d]
        rw [hS0 a d (by simp [a, d]), hS0 b d (by simp [b, d]), hB0 d a (by simp [a, d]), Sca,
          T02, T31, hSs b a] at q03
        rw [T13, hSs d c]
        have : S c d = e * S a b := by linarith
        rw [this]; ring
      · have := ge3 k h1 h2 h3
        have h5 : (k : ℕ) ≠ 3 := fun h => h5 (Fin.ext h)
        show B n e b k * S k c = 0
        rw [hS0' k c (by simp [c]; omega), mul_zero]
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [add_zero]
      refine sum3 _ a b c ab ac bc fun k h1 h2 h3 => ?_
      have := ge3 k h1 h2 h3
      omega
  obtain ⟨r, hr, hr'⟩ := hr
  rw [hr'] at q12
  rw [T00, T01, T02, T10, T11, T12, Sca, hSs c b, hSs b a] at q01
  rw [T00, T01, T02, T20, T21, T22, Sac, Sca, hSs b a] at q02
  rw [T10, T11, T12, T20, T21, T22, Sac, hSs c b] at q12
  exact final_ineq e r (S a a) (S b b) (S c c) (S a b) (S b c) he he1 (hpos a) (hpos b) (hpos c)
    (hcs a b) hr (by linarith) (by linarith) (by linarith)

lemma part3 (n : ℕ) (hn : 3 ≤ n) : ∃ T : Matrix (Fin n) (Fin n) ℝ,
      Pentadiagonal T ∧ PositiveProducts T ∧ (∃ P, Symmetrizes P T) ∧
        ¬ ∃ P, LowerBidiagonal P ∧ Symmetrizes P T := by
  obtain ⟨e, he, he1, h⟩ := exists_eps n
  refine ⟨B n e, ?_, ?_, B_symm n e h, fun ⟨P, h1, h2⟩ => B_not n hn e he he1 P h1 h2⟩
  · intro i j hij
    simp only [B, B0, B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    constructor
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      simp
  · intro i j hij hj
    have hij' : (i : ℕ) < j := hij
    have h1 : 0 < B n e j i := by
      simp only [B, B0, B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      simpa using he
    have h2 : 0 < B n e i j := by
      simp only [B, B0, B1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [if_neg (by omega)]
      split_ifs <;> first | omega | (simp; done) | (simp; linarith) | (simp; positivity)
    exact mul_pos h2 h1

end OMA.P_mo_346962_c2

theorem OMA.solution : type_of% @OMA.S_mo_346962_c2.main := by
  exact ⟨fun n T _ => ⟨fun ⟨P, h⟩ => OMA.P_mo_346962_c2.cond_of_symm T P h,
    OMA.P_mo_346962_c2.symm_of_cond T⟩, OMA.P_mo_346962_c2.part2, OMA.P_mo_346962_c2.part3⟩
