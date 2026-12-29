import OMAStatements.S_mo_315345

namespace OMA.S_mo_315345

open Module NumberField Finset

/-- 将整元素组成的有理基换到整数基，换基行列式是整数。 -/
private theorem index_formula {K : Type} [Field K] [NumberField K]
    (b : Basis (Fin 2) ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ c : ℤ, Algebra.discr ℚ b = (c : ℚ) ^ 2 * (discr K : ℚ) := by
  classical
  let e := (integralBasis K).indexEquiv b
  let a := (integralBasis K).reindex e
  have hdet : IsIntegral ℤ (a.toMatrix b).det := by
    apply IsIntegral.det
    intro i j
    simp only [Basis.toMatrix_apply, a, Basis.repr_reindex_apply]
    let x : 𝓞 K := ⟨b j, hb j⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) (e.symm i))
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdet
  refine ⟨c, ?_⟩
  have hd := Algebra.discr_of_matrix_vecMul a (a.toMatrix b)
  rw [a.toMatrix_map_vecMul, ← hc] at hd
  simpa only [a, Basis.coe_reindex, Algebra.discr_reindex, coe_discr,
    eq_intCast] using hd

private theorem quad_trace (a : ℚ) (z : QuadraticAlgebra ℚ a 0) :
    Algebra.trace ℚ _ z = 2 * z.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis a 0)]
  simp [Matrix.trace, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul,
    QuadraticAlgebra.basis, Pi.single_apply, two_mul]

private theorem quad_discr (n : ℕ) :
    Algebra.discr ℚ (QuadraticAlgebra.basis (-(n : ℚ)) 0) = -4 * (n : ℚ) := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, quad_trace]
  simp [QuadraticAlgebra.basis]
  ring

private theorem quad_integral (n : ℕ) (i : Fin 2) :
    IsIntegral ℤ (QuadraticAlgebra.basis (-(n : ℚ)) 0 i) := by
  let b := QuadraticAlgebra.basis (-(n : ℚ)) 0
  fin_cases i
  · have h : b 0 = 1 := by
      ext <;> simp [b, QuadraticAlgebra.basis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    change IsIntegral ℤ (b 0)
    rw [h]
    exact isIntegral_one
  · have h : b 1 ^ 2 = -(n : QuadraticAlgebra ℚ (-(n : ℚ)) 0) := by
      ext <;> simp [b, QuadraticAlgebra.basis, pow_two]
    change IsIntegral ℤ (b 1)
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [h]
    exact (isIntegral_natCast n).neg

/-- 对每个正整数 n 取 ℚ(√(-n))，计算序 ℤ[√(-n)] 的判别式。 -/
private theorem realize {n : ℕ} (hn : 0 < n) :
    ∃ D : ℕ, D ∈ negativeQuadraticDiscriminants (4 * n) ∧
      ∃ c : ℕ, 4 * n = c ^ 2 * D := by
  have : Fact (∀ r : ℚ, r ^ 2 ≠ -(n : ℚ) + 0 * r) := by
    constructor
    intro r
    have : (0 : ℚ) < n := by exact_mod_cast hn
    linarith [sq_nonneg r]
  let K := QuadraticAlgebra ℚ (-(n : ℚ)) 0
  have : NumberField K := NumberField.of_module_finite ℚ K
  let b := QuadraticAlgebra.basis (-(n : ℚ)) 0
  obtain ⟨c, hc⟩ := index_formula (K := K) b (quad_integral n)
  have he : -4 * (n : ℤ) = c ^ 2 * discr K := by
    exact_mod_cast (quad_discr n).symm.trans hc
  have hneg : discr K < 0 := by
    by_contra! h
    have := mul_nonneg (sq_nonneg c) h
    omega
  have he' : 4 * n = c.natAbs ^ 2 * (discr K).natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs he
  refine ⟨(discr K).natAbs, ⟨by omega, ?_, K, inferInstance, inferInstance,
    QuadraticAlgebra.finrank_eq_two _ _, ?_⟩, c.natAbs, he'⟩
  · exact Nat.le_of_dvd (by positivity) ⟨c.natAbs ^ 2, he'.trans (mul_comm _ _)⟩
  · rw [Int.natCast_natAbs, abs_of_neg hneg, neg_neg]

/-- 固定 D 后，由 4n = c²D 中各素因子指数的奇偶性可恢复无平方因子数 n。 -/
private theorem recover {n m D c d : ℕ} (hn : Squarefree n) (hm : Squarefree m)
    (hD : 0 < D) (hc : 4 * n = c ^ 2 * D) (hd : 4 * m = d ^ 2 * D) : n = m := by
  have hc' : c ^ 2 ≠ 0 := left_ne_zero_of_mul (hc ▸ mul_ne_zero (by decide) hn.ne_zero)
  have hd' : d ^ 2 ≠ 0 := left_ne_zero_of_mul (hd ▸ mul_ne_zero (by decide) hm.ne_zero)
  refine Nat.eq_of_factorization_eq hn.ne_zero hm.ne_zero fun p => ?_
  have h₁ := congrArg (fun x : ℕ => x.factorization p) hc
  have h₂ := congrArg (fun x : ℕ => x.factorization p) hd
  simp only [Nat.factorization_mul (by decide : 4 ≠ 0) hn.ne_zero,
    Nat.factorization_mul (by decide : 4 ≠ 0) hm.ne_zero,
    Nat.factorization_mul hc' hD.ne', Nat.factorization_mul hd' hD.ne',
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h₁ h₂
  have := hn.natFactorization_le_one p
  have := hm.natFactorization_le_one p
  omega

/-- 用 2N/(2k+1) 作望远镜求和，控制所有非平凡平方数的倍数总数。 -/
private theorem square_sum (N t : ℕ) (ht : 1 ≤ t) :
    (∑ k ∈ Ioc 1 t, N / (k * k)) + 2 * N / (2 * t + 1) ≤ 2 * N / 3 := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht, add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2 * t + 1)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 2 * (t + 1) + 1)
    have h₁ := Nat.div_mul_le_self N ((t + 1) * (t + 1))
    have h₂ := Nat.mul_le_mul_right (2 * t + 1) (Nat.div_mul_le_self (2 * N) (2 * (t + 1) + 1))
    linarith only [h₁, h₂, Nat.zero_le (N / ((t + 1) * (t + 1)))]

/-- 用各素数平方的倍数覆盖含平方因子的数，可知至少有 N/3 个无平方因子数。 -/
private theorem squarefree_count (N : ℕ) :
    N ≤ 3 * ((Ioc 0 N).filter Squarefree).card := by
  let multiples := fun k : ℕ => (Ioc 0 N).filter (fun m => k * k ∣ m)
  have hsub : (Ioc 0 N).filter (fun m => ¬ Squarefree m) ⊆
      (Ioc 1 (N + 1)).biUnion multiples := by
    intro m hm
    obtain ⟨hm, hbad⟩ := mem_filter.mp hm
    rw [Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hd⟩ := hbad
    have hpm := Nat.le_of_dvd (mem_Ioc.mp hm).1 (dvd_trans (dvd_mul_right p p) hd)
    have hmN := (mem_Ioc.mp hm).2
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hp.one_lt, by omega⟩, mem_filter.mpr ⟨hm, hd⟩⟩
  have hbound : ((Ioc 0 N).filter (fun m => ¬ Squarefree m)).card ≤
      ∑ k ∈ Ioc 1 (N + 1), N / (k * k) :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun k _ => (Nat.Ioc_filter_dvd_card_eq_div N (k * k)).le))
  have hsum : (∑ k ∈ Ioc 1 (N + 1), N / (k * k)) ≤ 2 * N / 3 :=
    (Nat.le_add_right _ _).trans (square_sum N (N + 1) (by omega))
  have hsplit := (Ioc 0 N).card_filter_add_card_filter_not Squarefree
  rw [Nat.card_Ioc, Nat.sub_zero] at hsplit
  omega

end OMA.S_mo_315345

open OMA.S_mo_315345 Finset

theorem OMA.solution : type_of% @OMA.S_mo_315345.main := by
  intro X
  have hsub : negativeQuadraticDiscriminants X ⊆ Set.Ioc 0 X :=
    fun _ h => ⟨h.1, h.2.1⟩
  have hfin := (Set.finite_Ioc 0 X).subset hsub
  refine ⟨?_, by simpa using Set.ncard_le_ncard hsub (Set.finite_Ioc 0 X)⟩
  let S := (Ioc 0 (X / 4)).filter Squarefree
  have hsize : X / 12 ≤ S.card := by
    have : X / 4 ≤ 3 * S.card := squarefree_count (X / 4)
    omega
  refine hsize.trans ?_
  rw [← Set.ncard_coe_finset]
  choose! D hD hindex using fun (n : ℕ) (hn : 0 < n) => realize hn
  have hs : ∀ n ∈ (S : Set ℕ), (0 < n ∧ n ≤ X / 4) ∧ Squarefree n := by
    simp only [S, mem_coe, mem_filter, mem_Ioc, imp_self, implies_true]
  refine Set.ncard_le_ncard_of_injOn D ?_ ?_ hfin
  · intro n hn
    obtain ⟨⟨hn₀, hnX⟩, _⟩ := hs n hn
    obtain ⟨hd, hle, hK⟩ := hD n hn₀
    exact ⟨hd, by omega, hK⟩
  · intro n hn m hm he
    obtain ⟨⟨hn₀, _⟩, hnf⟩ := hs n hn
    obtain ⟨⟨hm₀, _⟩, hmf⟩ := hs m hm
    obtain ⟨c, hc⟩ := hindex n hn₀
    obtain ⟨d, hd⟩ := hindex m hm₀
    rw [he] at hc
    exact recover hnf hmf (hD m hm₀).1 hc hd
