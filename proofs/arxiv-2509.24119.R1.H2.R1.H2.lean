import OMAReductions.R_arxiv_2509_24119_R1_H2_R1

-- Credit: @Zac0dev

open NumberField Finset Polynomial

/- Newton's identities suffice if each of the first d power sums is a
multiple of d! in the integers. In particular we may divide by the
index k at every step without losing integrality. -/
private lemma integral_of_sums {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι)
    {d : ℕ} (hd : Fintype.card ι = d)
    (hs : ∀ j : ℕ, 0 < j → j ≤ d → ∃ z : ℤ, ∑ a, f a ^ j = (d.factorial : ℂ) * z) :
    IsIntegral ℤ (f i) := by
  classical
  let E := fun k => MvPolynomial.aeval f (MvPolynomial.esymm ι ℤ k)
  have he : ∀ k, k ≤ d → IsIntegral ℤ (E k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k = 0
      · simpa [E, h0] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
      have kn : (k : ℂ) ≠ 0 := by exact_mod_cast h0
      have hn := congrArg (MvPolynomial.aeval f) (MvPolynomial.mul_esymm_eq_sum ι ℤ k)
      simp only [map_mul, map_natCast, map_neg, map_one, map_pow, map_sum,
        MvPolynomial.psum, MvPolynomial.aeval_X] at hn
      rw [← mul_div_cancel_left₀ (E k) kn, hn, mul_div_assoc, Finset.sum_div]
      refine ((isIntegral_one.neg).pow _).mul (IsIntegral.sum _ ?_)
      intro a ha
      obtain ⟨ht, hlt⟩ := mem_filter.mp ha
      have hab := mem_antidiagonal.mp ht
      rw [mul_div_assoc]
      refine (((isIntegral_one.neg).pow _).mul (ih a.1 hlt (by omega))).mul ?_
      obtain ⟨z, hz⟩ := hs a.2 (by omega) (by omega)
      obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) hk
      rw [hz, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ kn]
      exact (isIntegral_natCast _).mul (isIntegral_intCast _)
  let s := univ.val.map f
  let P : ℂ[X] := ∏ a, (X - C (f a))
  have hP : P.natDegree = s.card := by simp [P, s]
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := P)
    (monic_prod_X_sub_C _ _) ?_ ?_ ?_
  · have : Nonempty ι := ⟨i⟩
    simp [P]
  · have hz : P.eval (f i) = 0 := by
      unfold P
      rw [Polynomial.eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    rw [hz]
    exact isIntegral_zero
  · intro j
    by_cases hj : j ≤ s.card
    · have hp : P = (s.map fun t => X - C t).prod := by
        simp only [P, s, Finset.prod, Multiset.map_map, Function.comp_def]
      rw [hp, Multiset.prod_X_sub_C_coeff s hj]
      unfold s
      rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm
        ι ℤ _ f]
      have hcard : s.card = d := by simp [s, hd]
      exact (isIntegral_one.neg.pow _).mul (he _ ((Nat.sub_le s.card j).trans hcard.le))
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (lt_of_not_ge hj))]
      exact isIntegral_zero

/- For x with sufficiently divisible trace pairing, put y = c*x/p,
where c is the part of d! prime to p. The trace of y^j is a multiple
of d! for every j from 1 to d. -/
private lemma dvd_of_trace (K : IntermediateField ℚ ℂ) [NumberField K]
    {d p : ℕ} (hd : Module.finrank ℚ K = d) (hp : p.Prime) (x : 𝓞 K)
    (h : ∀ b : 𝓞 K, (p : ℤ) ^ (d + d.factorial.factorization p) ∣
      Algebra.trace ℤ (𝓞 K) (b * x)) : (p : 𝓞 K) ∣ x := by
  classical
  let v := d.factorial.factorization p
  let c := d.factorial / p ^ v
  have hc : p ^ v * c = d.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  let y : K := (c : K) * (x : K) / (p : K)
  have hy : IsIntegral ℤ y := by
    apply (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).mp
    refine integral_of_sums (fun σ : K →ₐ[ℚ] ℂ => σ y) K.val
      ((AlgHom.card ℚ K ℂ).trans hd) ?_
    intro j hj hjd
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have ht : (p : ℤ) ^ (l + 1 + v) ∣ Algebra.trace ℤ (𝓞 K) (x ^ (l + 1)) := by
      rw [pow_succ x]
      exact dvd_trans (pow_dvd_pow _ (Nat.add_le_add_right hjd v)) (h (x ^ l))
    obtain ⟨z, hz⟩ := ht
    refine ⟨(c : ℤ) ^ l * z, ?_⟩
    have hsum : ∑ σ : K →ₐ[ℚ] ℂ, σ (x : K) ^ (l + 1) =
        (p : ℂ) ^ (l + 1 + v) * (z : ℂ) := by
      simp only [← map_pow]
      rw [← trace_eq_sum_embeddings]
      change algebraMap ℚ ℂ (Algebra.trace ℚ K ((x ^ (l + 1) : 𝓞 K) : K)) = _
      rw [← Algebra.coe_trace_int, hz]
      simp
    have pn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [y, map_div₀, map_mul, map_natCast, div_pow, mul_pow, ← Finset.sum_div,
      ← Finset.mul_sum]
    rw [hsum, ← hc, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      div_eq_iff (pow_ne_zero _ pn), pow_add (p : ℂ) (l + 1) v, pow_succ (c : ℂ), Nat.succ_eq_add_one l]
    ring
  have cop : IsCoprime (p : 𝓞 K) (c : 𝓞 K) := by
    have hpc : Nat.Coprime p c := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero d)
    simpa using hpc.isCoprime.map (algebraMap ℤ (𝓞 K))
  apply cop.dvd_of_dvd_mul_left
  refine ⟨⟨y, hy⟩, RingOfIntegers.ext ?_⟩
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
  change (c : K) * (x : K) = (p : K) * y
  exact (mul_div_cancel₀ _ (show (p : K) ≠ 0 by exact_mod_cast hp.ne_zero)).symm

private lemma pow_dvd_of_trace (K : IntermediateField ℚ ℂ) [NumberField K]
    {d p : ℕ} (hd : Module.finrank ℚ K = d) (hp : p.Prime) (n : ℕ) (x : 𝓞 K)
    (h : ∀ b : 𝓞 K, (p : ℤ) ^ (n + (d + d.factorial.factorization p)) ∣
      Algebra.trace ℤ (𝓞 K) (b * x)) : (p : 𝓞 K) ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := dvd_of_trace K hd hp x
      (fun b => dvd_trans (pow_dvd_pow _ (Nat.le_add_left _ _)) (h b))
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply ih
    intro b
    have hb := h b
    rw [Nat.succ_add, pow_succ', mul_left_comm b, ← nsmul_eq_mul p (b * y), map_nsmul,
      nsmul_eq_mul] at hb
    exact (mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp hb

/- Each column of the adjugate gives an integer whose pairing with
every basis element is divisible by the discriminant. -/
private lemma adj_dvd (K : IntermediateField ℚ ℂ) [NumberField K]
    {d p n : ℕ} (hd : Module.finrank ℚ K = d) (hp : p.Prime)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ (𝓞 K))
    (hdet : (p : ℤ) ^ (n + (d + d.factorial.factorization p)) ∣
      (Algebra.traceMatrix ℤ b).det) (i j : ι) :
    (p : ℤ) ^ n ∣ (Algebra.traceMatrix ℤ b).adjugate i j := by
  let A := Algebra.traceMatrix ℤ b
  let x := b.equivFun.symm (fun k => A.adjugate k j)
  have ht (l : ι) : Algebra.trace ℤ (𝓞 K) (b l * x) = (A * A.adjugate) l j := by
    rw [Matrix.mul_apply]
    simp only [x, Module.Basis.equivFun_symm_apply, Finset.mul_sum, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    exact sum_congr rfl fun k _ => by
      rw [mul_comm]
      rfl
  have hx : (p : 𝓞 K) ^ n ∣ x := by
    apply pow_dvd_of_trace K hd hp
    intro y
    rw [← b.sum_repr y, Finset.sum_mul, map_sum]
    apply Finset.dvd_sum
    intro l _
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ht, Matrix.mul_adjugate,
      Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdet _) _
  obtain ⟨y, hy⟩ := hx
  have hy' : x = ((p : ℤ) ^ n) • y := by simpa [zsmul_eq_mul] using hy
  have hr := congrArg (fun a => b.equivFun a i) hy'
  simp only [x, LinearEquiv.apply_symm_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hr
  exact ⟨_, hr⟩

private lemma det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    {p d M : ℕ} (hp : p.Prime) (hd : Fintype.card ι = d) (hd0 : 1 ≤ d)
    (ha : A.det ≠ 0)
    (h : ∀ n : ℕ, (p : ℤ) ^ (n + M) ∣ A.det →
      ∀ i j, (p : ℤ) ^ n ∣ A.adjugate i j) :
    A.det.natAbs.factorization p ≤ d * M := by
  let v := A.det.natAbs.factorization p
  by_cases hv : M ≤ v
  · have hdvd : (p : ℤ) ^ (v - M + M) ∣ A.det := by
      rw [Nat.sub_add_cancel hv, ← Nat.cast_pow, Int.natCast_dvd]
      exact Nat.ordProj_dvd _ _
    choose B hB using h (v - M) hdvd
    have heq : A.adjugate = (p : ℤ) ^ (v - M) • (Matrix.of B) := by
      ext i j
      exact hB i j
    have hh : (p : ℤ) ^ ((v - M) * d) ∣ A.det ^ (d - 1) := by
      rw [← hd, ← Matrix.det_adjugate, heq, Matrix.det_smul, pow_mul]
      exact dvd_mul_right _ _
    rw [← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_pow,
      hp.pow_dvd_iff_le_factorization (pow_ne_zero _ (Int.natAbs_ne_zero.mpr ha)),
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hh
    change (v - M) * d ≤ (d - 1) * v at hh
    rw [Nat.mul_comm (v - M), Nat.mul_sub, Nat.sub_mul, one_mul] at hh
    have hle : v ≤ d * v := Nat.le_mul_of_pos_left _ hd0
    change v ≤ d * M
    omega
  · exact le_trans (le_of_not_ge hv) (Nat.le_mul_of_pos_left _ hd0)

theorem OMA.solution : OMA.R_arxiv_2509_24119_R1_H2_R1.H2 := by
  intro d _ hd p
  refine ⟨d * (d + d.factorial.factorization p), ?_⟩
  intro K inst hK hp
  classical
  have hcard := (Module.finrank_eq_card_basis (integralBasis K)).symm.trans hK
  exact det_bound (Algebra.traceMatrix ℤ (RingOfIntegers.basis K)) hp hcard (by omega)
    (discr_ne_zero K) (fun _ => adj_dvd K hK hp (RingOfIntegers.basis K))
