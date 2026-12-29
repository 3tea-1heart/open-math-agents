import OMAStatements.S_mo_118478_c2

namespace OMA.P_mo_118478_c2

open Matrix OMA.S_mo_118478_c2

/-- The set of example 2 is the set of all `n`-th roots of `a ^ n`. -/
lemma fam_eq {n : ℕ} (hn : 0 < n) {a w : ℂ} (ha : ‖a‖ = 1) (hw : IsPrimitiveRoot w n) :
    {μ : ℂ | ∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a} = {μ : ℂ | μ ^ n = a ^ n} := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have : NeZero n := ⟨hn.ne'⟩
  ext μ
  simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨k, -, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, hw.pow_eq_one, one_pow, one_mul]
  · intro h
    have h1 : (μ / a) ^ n = 1 := by
      rw [div_pow, h, div_self (pow_ne_zero _ ha0)]
    obtain ⟨k, hk, hk2⟩ := hw.eq_pow_of_pow_eq_one h1
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · refine ⟨n, ⟨hn, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one, ← pow_zero w, ← h0, hk2, div_mul_cancel₀ _ ha0]
    · exact ⟨k, ⟨h0, hk.le⟩, by rw [hk2, div_mul_cancel₀ _ ha0]⟩

/-- If the spectrum of `M` is the set of example 2, then the characteristic polynomial is
`X ^ n - a ^ n`. -/
lemma charpoly_eq {n : ℕ} (hn : 0 < n) {a w : ℂ} (ha : ‖a‖ = 1) (hw : IsPrimitiveRoot w n)
    (M : Matrix (Fin n) (Fin n) ℂ) (h : spectrum ℂ M = {μ : ℂ | ∃ k ∈ Finset.Icc 1 n, μ = w ^ k * a}) :
    M.charpoly = Polynomial.X ^ n - Polynomial.C (a ^ n) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  have hcard : ((Finset.range n).image fun k => w ^ k * a).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hw.pow_inj hi hj (mul_right_cancel₀ ha0 hij)
  have hm1 := M.charpoly_monic
  have hm2 : (Polynomial.X ^ n - Polynomial.C (a ^ n) : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C _ hn.ne'
  have hd1 : M.charpoly.degree = n := by
    rw [Polynomial.degree_eq_natDegree hm1.ne_zero, M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hd2 : (Polynomial.X ^ n - Polynomial.C (a ^ n) : Polynomial ℂ).degree = n :=
    Polynomial.degree_X_pow_sub_C hn _
  apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
    ((Finset.range n).image fun k => w ^ k * a)
  · rw [hcard, ← hd1]
    exact Polynomial.degree_sub_lt_left (hd1.trans hd2.symm) hm1.ne_zero
      (by rw [hm1.leadingCoeff, hm2.leadingCoeff])
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    have h1 : (w ^ k * a) ^ n = a ^ n := by
      rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul, hw.pow_eq_one, one_pow, one_mul]
    have h2 : w ^ k * a ∈ spectrum ℂ M := by
      rw [h, fam_eq hn ha hw]
      exact h1
    have h3 := Matrix.mem_spectrum_iff_isRoot_charpoly.1 h2
    rw [h3.eq_zero]
    simp [h1]

/-- The determinant of `z - U` on the unit torus. -/
lemma det_torus {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (hS : S U = cyclicFamily n)
    (d : Fin n → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    (diagonal d - U).det = ∏ i, d i + (-U).det := by
  have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
  have hmem : spectrum ℂ (diagonal (fun i => (d i)⁻¹) * U) ∈ S U :=
    ⟨fun i => (d i)⁻¹, fun i => by simp [hd i], rfl⟩
  rw [hS] at hmem
  obtain ⟨a, w, ha, hw, h⟩ := hmem
  have hc := charpoly_eq hn ha hw _ h
  have hDD : diagonal d * diagonal (fun i => (d i)⁻¹) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hd0 i)
  have e1 : (1 - diagonal (fun i => (d i)⁻¹) * U).det = 1 - a ^ n := by
    have := Matrix.eval_charpoly (diagonal (fun i => (d i)⁻¹) * U) 1
    rw [hc] at this
    simpa using this.symm
  have e0 : (-(diagonal (fun i => (d i)⁻¹) * U)).det = - a ^ n := by
    have := Matrix.eval_charpoly (diagonal (fun i => (d i)⁻¹) * U) 0
    rw [hc] at this
    simpa [hn.ne'] using this.symm
  have f1 : diagonal d - U = diagonal d * (1 - diagonal (fun i => (d i)⁻¹) * U) := by
    rw [mul_sub, mul_one, ← mul_assoc, hDD, one_mul]
  have f0 : -U = diagonal d * (-(diagonal (fun i => (d i)⁻¹) * U)) := by
    rw [mul_neg, ← mul_assoc, hDD, one_mul]
  rw [f1, det_mul, e1]
  conv_rhs => rw [f0, det_mul, e0]
  rw [det_diagonal]
  ring

/-- The same formula on all of `ℂⁿ`, by polynomial extension. -/
lemma det_all {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (hS : S U = cyclicFamily n)
    (z : Fin n → ℂ) : (diagonal z - U).det = ∏ i, z i + (-U).det := by
  let P : MvPolynomial (Fin n) ℂ :=
    (diagonal (fun i => MvPolynomial.X i) - U.map MvPolynomial.C).det
  let Q : MvPolynomial (Fin n) ℂ := ∏ i, MvPolynomial.X i + MvPolynomial.C (-U).det
  have hP : ∀ x, MvPolynomial.eval x P = (diagonal x - U).det := by
    intro x
    simp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hQ : ∀ x, MvPolynomial.eval x Q = ∏ i, x i + (-U).det := by
    intro x
    simp [Q, map_prod]
  have hinf : (Metric.sphere (0 : ℂ) 1).Infinite := by
    refine (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).infinite_of_nontrivial
      ⟨1, by simp, -1, by simp, ?_⟩
    norm_num
  have hPQ : P = Q := by
    refine MvPolynomial.funext_set (fun _ => Metric.sphere (0 : ℂ) 1) (fun _ => hinf) ?_
    intro x hx
    rw [hP, hQ]
    exact det_torus hn U hS x fun i => by simpa using hx i (Set.mem_univ i)
  rw [← hP, hPQ, hQ]

/-- Key lemma: no multiplier vector `z` with `z v = U v`, `v ≠ 0`, has a zero coordinate. -/
lemma key {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.det ≠ 0)
    (hS : S U = cyclicFamily n) (z v : Fin n → ℂ) (hv : v ≠ 0)
    (h : ∀ i, z i * v i = (U *ᵥ v) i) (i : Fin n) : z i ≠ 0 := by
  intro hz
  have h1 : (diagonal z - U).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    funext k
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, h k, sub_self, Pi.zero_apply]
  rw [det_all hn U hS, Finset.prod_eq_zero (Finset.mem_univ i) hz, zero_add, det_neg] at h1
  exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hU) h1

/-- Each row has at most one nonzero entry. -/
lemma row_unique {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.det ≠ 0)
    (hS : S U = cyclicFamily n) (i j k : Fin n) (hj : U i j ≠ 0) (hk : U i k ≠ 0) : j = k := by
  by_contra hjk
  set r : ℂ := ∑ l ∈ (Finset.univ.erase j).erase k, U i l with hr
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℂ, t ≠ 0 ∧ U i k * t + r ≠ 0 := by
    by_cases h : U i k * 1 + r = 0
    · refine ⟨2, two_ne_zero, fun h2 => hk ?_⟩
      linear_combination h2 - h
    · exact ⟨1, one_ne_zero, h⟩
  let v : Fin n → ℂ := fun l => if l = j then -(U i k * t + r) / U i j else if l = k then t else 1
  have hvj : v j = -(U i k * t + r) / U i j := by simp [v]
  have hvk : v k = t := by simp [v, Ne.symm hjk]
  have hv : ∀ l, v l ≠ 0 := by
    intro l
    simp only [v]
    split_ifs
    · exact div_ne_zero (neg_ne_zero.2 ht) hj
    · exact ht0
    · exact one_ne_zero
  have hsum : (U *ᵥ v) i = 0 := by
    have hk' : k ∈ Finset.univ.erase j := by simp [Ne.symm hjk]
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hk', hvj, hvk]
    have : ∑ l ∈ (Finset.univ.erase j).erase k, U i l * v l = r := by
      rw [hr]
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      simp [v, hl.1, hl.2]
    rw [this]
    field_simp
    ring
  refine key hn U hU hS (fun l => (U *ᵥ v) l / v l) v (fun h => hv i (congrFun h i))
    (fun l => div_mul_cancel₀ _ (hv l)) i ?_
  simp [hsum]

lemma forward {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.det ≠ 0)
    (hS : S U = cyclicFamily n) :
    ∃ σ : Equiv.Perm (Fin n), σ.IsCycleOn Set.univ ∧ ∀ i j, U i j ≠ 0 ↔ i = σ j := by
  have hrow : ∀ i, ∃ j, U i j ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    exact hU (det_eq_zero_of_row_eq_zero i h)
  have hcol : ∀ j, ∃ i, U i j ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    exact hU (det_eq_zero_of_column_eq_zero j h)
  choose τ hτ using hrow
  have hτs : Function.Surjective τ := by
    intro j
    obtain ⟨i, hi⟩ := hcol j
    exact ⟨i, row_unique hn U hU hS i _ _ (hτ i) hi⟩
  let τe : Equiv.Perm (Fin n) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1
    (Finite.injective_iff_surjective.2 hτs))
  have hτe : ∀ i, τe i = τ i := fun i => rfl
  have hiff : ∀ i j, U i j ≠ 0 ↔ i = τe.symm j := by
    intro i j
    rw [Equiv.eq_symm_apply, hτe]
    exact ⟨fun h => row_unique hn U hU hS i _ _ (hτ i) h, fun h => h ▸ hτ i⟩
  refine ⟨τe.symm, ⟨Set.bijOn_univ.2 τe.symm.bijective, ?_⟩, hiff⟩
  intro x _ y _
  by_contra hxy
  classical
  let v : Fin n → ℂ := fun l => if Equiv.Perm.SameCycle τe.symm x l then 1 else 0
  have hvx : v x = 1 := if_pos (Equiv.Perm.SameCycle.refl _ _)
  have hz : ∀ i, ¬ Equiv.Perm.SameCycle τe.symm x i → (U *ᵥ v) i = 0 := by
    intro i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : U i l = 0
    · rw [hl, zero_mul]
    · have h1 := (hiff i l).1 hl
      have h2 : ¬ Equiv.Perm.SameCycle τe.symm x l := by
        intro h
        apply hi
        rw [h1]
        exact Equiv.Perm.sameCycle_apply_right.2 h
      simp [v, h2]
  refine key hn U hU hS (fun l => (U *ᵥ v) l) v (fun h => ?_) (fun l => ?_) y (hz y hxy)
  · rw [h] at hvx
    simp at hvx
  · by_cases hl : Equiv.Perm.SameCycle τe.symm x l
    · simp [v, hl]
    · rw [hz l hl, zero_mul]

/-- Action of a monomial matrix. -/
lemma mulVec_mono {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hA : ∀ i j, A i j ≠ 0 → i = σ j) (v : Fin n → ℂ) (j : Fin n) :
    (A *ᵥ v) (σ j) = A (σ j) j * v j := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_single j (fun l _ hl => ?_) (fun h => absurd (Finset.mem_univ j) h)
  by_cases h : A (σ j) l = 0
  · rw [h, zero_mul]
  · exact absurd (σ.injective (hA _ _ h)).symm hl

/-- The spectrum of a monomial matrix over one full cycle. -/
lemma spec_mono {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hσ : σ.IsCycleOn Set.univ) (hA : ∀ i j, A i j ≠ 0 → i = σ j) (h0 : ∀ j, A (σ j) j ≠ 0) :
    spectrum ℂ A = {μ : ℂ | μ ^ n = ∏ j, A (σ j) j} := by
  have hσ' : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simpa using hσ
  have hb : ∏ j, A (σ j) j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have heig : ∀ μ : ℂ, μ ∈ spectrum ℂ A ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
    intro μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      ← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [sub_mulVec, sub_eq_zero, eq_comm]
    have : (scalar (Fin n)) μ *ᵥ v = μ • v := by
      funext i
      simp [scalar_apply, mulVec_diagonal]
    rw [this]
  let i0 : Fin n := ⟨0, hn⟩
  ext μ
  rw [heig, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, h⟩
    have hstep : ∀ j, A (σ j) j * v j = μ * v (σ j) := by
      intro j
      rw [← mulVec_mono A σ hA, h, Pi.smul_apply, smul_eq_mul]
    obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hv
    have hall : ∀ k : ℕ, v ((σ ^ k) j0) ≠ 0 := by
      intro k
      induction k with
      | zero => simpa using hj0
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        intro hz
        have := hstep ((σ ^ k) j0)
        rw [hz, mul_zero] at this
        exact mul_ne_zero (h0 _) ih this
    have hall' : ∀ j, v j ≠ 0 := by
      intro j
      obtain ⟨k, -, hk⟩ := hσ'.exists_pow_eq (Finset.mem_univ j0) (Finset.mem_univ j)
      rw [← hk]
      exact hall k
    have hp : (∏ j, A (σ j) j) * ∏ j, v j = μ ^ n * ∏ j, v j := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ => hstep j,
        Finset.prod_mul_distrib, Finset.prod_const, hcard, Equiv.prod_comp σ v]
    exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => hall' j) hp).symm
  · intro hμ
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hμ
      exact hb hμ.symm
    let a : ℕ → ℂ := fun l => A (σ ((σ ^ l) i0)) ((σ ^ l) i0)
    let f : ℕ → ℂ := fun k => (μ ^ k)⁻¹ * ∏ l ∈ Finset.range k, a l
    have ha0 : ∀ l, a l ≠ 0 := fun l => h0 _
    have hinj : ∀ k l, (σ ^ k) i0 = (σ ^ l) i0 ↔ k ≡ l [MOD n] := by
      intro k l
      rw [hσ'.pow_apply_eq_pow_apply (Finset.mem_univ i0), hcard]
    have haper : ∀ l, a (n + l) = a l := by
      intro l
      have : (σ ^ (n + l)) i0 = (σ ^ l) i0 := (hinj _ _).2 (by simp [Nat.ModEq])
      simp only [a, this]
    have hprod : ∏ l ∈ Finset.range n, a l = μ ^ n := by
      rw [hμ]
      refine Finset.prod_bij (fun l _ => (σ ^ l) i0) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro k hk l hl hkl
        have := (hinj k l).1 hkl
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.1 hk),
          Nat.mod_eq_of_lt (Finset.mem_range.1 hl)] at this
        exact this
      · intro j _
        obtain ⟨k, hk, hk2⟩ := hσ'.exists_pow_eq (Finset.mem_univ i0) (Finset.mem_univ j)
        exact ⟨k, Finset.mem_range.2 (by simpa using hk), hk2⟩
      · intro l _
        rfl
    have hfper : Function.Periodic f n := by
      intro k
      simp only [f]
      rw [add_comm k n, Finset.prod_range_add, hprod, Finset.prod_congr rfl fun l _ => haper l,
        pow_add]
      field_simp
    have hf : ∀ k l, (σ ^ k) i0 = (σ ^ l) i0 → f k = f l := by
      intro k l h
      rw [← hfper.map_mod_nat k, ← hfper.map_mod_nat l, (hinj k l).1 h]
    have hfs : ∀ k, a k * f k = μ * f (k + 1) := by
      intro k
      simp only [f]
      rw [Finset.prod_range_succ, pow_succ]
      field_simp
    choose κ hκ using fun j => hσ'.exists_pow_eq (Finset.mem_univ i0) (Finset.mem_univ j)
    refine ⟨fun j => f (κ j), fun h => ?_, ?_⟩
    · have := congrFun h i0
      simp only [f, Pi.zero_apply] at this
      exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hμ0))
        (Finset.prod_ne_zero_iff.2 fun l _ => ha0 l) this
    · funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      rw [mulVec_mono A σ hA, Pi.smul_apply, smul_eq_mul]
      have e1 : f (κ (σ j)) = f (κ j + 1) := by
        apply hf
        rw [(hκ (σ j)).2, pow_succ', Equiv.Perm.mul_apply, (hκ j).2]
      have e2 : a (κ j) = A (σ j) j := by
        simp only [a, (hκ j).2]
      rw [e1, ← hfs, e2]

lemma backward {n : ℕ} (hn : 0 < n) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) (hσ : σ.IsCycleOn Set.univ)
    (hiff : ∀ i j, U i j ≠ 0 ↔ i = σ j) : S U = cyclicFamily n := by
  have hnorm : ∀ j, ‖U (σ j) j‖ = 1 := by
    intro j
    have h1 : (star U * U) j j = 1 := by
      rw [mem_unitaryGroup_iff'.1 hU, one_apply_eq]
    rw [mul_apply, Finset.sum_eq_single (σ j)] at h1
    · rw [star_apply, Complex.star_def, Complex.conj_mul'] at h1
      have h2 : ‖U (σ j) j‖ ^ 2 = 1 := by exact_mod_cast h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    · intro i _ hi
      have : U i j = 0 := by
        by_contra h
        exact hi ((hiff i j).1 h)
      rw [this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hspec : ∀ d : Fin n → ℂ, (∀ i, ‖d i‖ = 1) →
      spectrum ℂ (diagonal d * U) = {μ : ℂ | μ ^ n = (∏ j, d j) * ∏ j, U (σ j) j} := by
    intro d hd
    have hd0 : ∀ i, d i ≠ 0 := fun i h => by simpa [h] using hd i
    rw [spec_mono hn _ σ hσ]
    · simp only [diagonal_mul, Finset.prod_mul_distrib, Equiv.prod_comp σ d]
    · intro i j h
      rw [diagonal_mul] at h
      exact (hiff i j).1 (right_ne_zero_of_mul h)
    · intro j
      rw [diagonal_mul]
      exact mul_ne_zero (hd0 _) ((hiff _ _).2 rfl)
  have hc : ‖∏ j, U (σ j) j‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => hnorm j
  set c := ∏ j, U (σ j) j with hcdef
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc
  apply Set.eq_of_subset_of_subset
  · rintro s ⟨d, hd, rfl⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((∏ j, d j) * c) hn
    have hna : ‖a‖ = 1 := by
      have : ‖a‖ ^ n = 1 := by
        rw [← norm_pow, ha, norm_mul, hc, mul_one, norm_prod]
        exact Finset.prod_eq_one fun j _ => hd j
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
    have hw := Complex.isPrimitiveRoot_exp n hn.ne'
    exact ⟨a, _, hna, hw, by rw [fam_eq hn hna hw, hspec d hd, ha]⟩
  · rintro s ⟨a, w, ha, hw, rfl⟩
    let i0 : Fin n := ⟨0, hn⟩
    have hd : ∀ i, ‖(Function.update (fun _ => (1 : ℂ)) i0 (a ^ n / c)) i‖ = 1 := by
      intro i
      by_cases h : i = i0
      · subst h
        simp [ha, hc]
      · simp [h]
    refine ⟨Function.update (fun _ => (1 : ℂ)) i0 (a ^ n / c), hd, ?_⟩
    rw [fam_eq hn ha hw, hspec _ hd, Finset.prod_update_of_mem (Finset.mem_univ i0)]
    simp [div_mul_cancel₀ _ hc0]

end OMA.P_mo_118478_c2

theorem OMA.solution : type_of% @OMA.S_mo_118478_c2.main := by
  intro n hn U hU
  constructor
  · intro hS
    refine OMA.P_mo_118478_c2.forward hn U ?_ hS
    exact (Matrix.UnitaryGroup.det_isUnit ⟨U, hU⟩).ne_zero
  · rintro ⟨σ, hσ, h⟩
    exact OMA.P_mo_118478_c2.backward hn U hU σ hσ h
