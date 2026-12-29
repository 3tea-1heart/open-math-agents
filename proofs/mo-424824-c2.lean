import OMAStatements.S_mo_424824_c2

namespace OMA.P_mo_424824_c2
open Module OMA.S_mo_424824_c2

theorem nf_nonzero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V →ₗ[ℂ] V) (s : ℂ) (hs : s ≠ 0) (hB : ∀ v, B (B v) = (s ^ 2) • v) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ V) (r : ι → ℂ),
      (∀ k, r k ^ 2 = s ^ 2) ∧ ∀ k, B (b k) = r k • b k := by
  let P := LinearMap.ker (B - s • LinearMap.id)
  let Q := LinearMap.ker (B + s • LinearMap.id)
  have hP : ∀ v, v ∈ P ↔ B v = s • v := by
    intro v; simp [P, LinearMap.mem_ker, sub_eq_zero]
  have hQ : ∀ v, v ∈ Q ↔ B v = -(s • v) := by
    intro v; simp [Q, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have h2 : (2 * s) ≠ 0 := by simpa using hs
  have hc : IsCompl P Q := by
    constructor
    · rw [Submodule.disjoint_def]
      intro v h1 h3
      rw [hP] at h1
      rw [hQ, h1] at h3
      have : (2 * s) • v = 0 := by
        rw [mul_smul, two_smul]; nth_rewrite 1 [h3]; simp
      exact (smul_eq_zero.mp this).resolve_left h2
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      rw [Submodule.mem_sup]
      refine ⟨(2 * s)⁻¹ • (B v + s • v), ?_, (2 * s)⁻¹ • (s • v - B v), ?_, ?_⟩
      · rw [hP]; simp only [map_smul, map_add, hB]; module
      · rw [hQ]; simp only [map_smul, map_sub, hB]; module
      · rw [← smul_add]
        have : B v + s • v + (s • v - B v) = (2 * s) • v := by module
        rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]
  let bP := Module.finBasis ℂ P
  let bQ := Module.finBasis ℂ Q
  refine ⟨_, inferInstance, (bP.prod bQ).map (Submodule.prodEquivOfIsCompl P Q hc),
    Sum.elim (fun _ => s) (fun _ => -s), ?_, ?_⟩
  · rintro (k | k) <;> simp
  · rintro (k | k)
    · simpa using (hP _).1 (bP k).2
    · simpa using (hQ _).1 (bQ k).2

theorem nf_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V →ₗ[ℂ] V) (hB : ∀ v, B (B v) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℂ V) (A : Set ι) (f : ι → ι),
      (∀ k ∈ A, f k ∉ A ∧ B (b k) = b (f k)) ∧ (∀ k ∉ A, B (b k) = 0) ∧ Set.InjOn f A := by
  let K := LinearMap.ker B
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl K
  let bC := Module.finBasis ℂ C
  let v : Fin (finrank ℂ C) → K := fun i => ⟨B (bC i), hB _⟩
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : B (∑ i, g i • (bC i : V)) = 0 := by
      have := congrArg (Subtype.val) hg
      simpa [v] using this
    have h2 : (∑ i, g i • bC i : C) = 0 := by
      have h3 : ((∑ i, g i • bC i : C) : V) ∈ K := by
        rw [LinearMap.mem_ker]; simpa using h1
      exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ h3 (Subtype.property _))
    exact Fintype.linearIndependent_iff.1 bC.linearIndependent g h2
  let bK := Basis.sumExtend hv
  have hbK : ∀ i, bK (Sum.inl i) = v i := by
    intro i; simp [bK, Basis.sumExtend]; rfl
  have : Finite (Fin (finrank ℂ C) ⊕ Basis.sumExtendIndex hv) := Module.Finite.finite_basis bK
  have : Fintype (Fin (finrank ℂ C) ⊕ Basis.sumExtendIndex hv) := Fintype.ofFinite _
  refine ⟨_, inferInstance, (bK.prod bC).map (Submodule.prodEquivOfIsCompl K C hC),
    Set.range Sum.inr, Sum.elim Sum.inl (fun i => Sum.inl (Sum.inl i)), ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨by simp, by simp [hbK, v]⟩
  · rintro (k | k) hk
    · simpa using (bK k).2
    · exact absurd ⟨k, rfl⟩ hk
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simpa using h

/-- Normal form on one eigenspace, as matrices. -/
theorem nf {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (c : ℂ)
    (hB : B * B = c • (1 : Matrix ι ι ℂ)) :
    ∃ (b : Basis ι ℂ (ι → ℂ)) (r : ι → ℂ) (A : Set ι) (f : ι → ι),
      (∀ k, r k ^ 2 = c) ∧ (∀ k ∈ A, c = 0 ∧ f k ∉ A ∧ B.mulVec (b k) = b (f k)) ∧
      (∀ k ∉ A, B.mulVec (b k) = r k • b k) ∧ Set.InjOn f A := by
  have hB' : ∀ v, B.mulVecLin (B.mulVecLin v) = c • v := by
    intro v; simp [hB, Matrix.smul_mulVec]
  by_cases hc : c = 0
  · subst hc
    obtain ⟨κ, _, b, A, f, h1, h2, h3⟩ := nf_zero B.mulVecLin (by simpa using hB')
    let e : κ ≃ ι := b.indexEquiv (Pi.basisFun ℂ ι)
    refine ⟨b.reindex e, 0, e.symm ⁻¹' A, fun k => e (f (e.symm k)), by simp, ?_, ?_, ?_⟩
    · intro k hk
      have := h1 _ hk
      simpa using this
    · intro k hk
      have := h2 _ hk
      simpa using this
    · intro j hj k hk h
      exact e.symm.injective (h3 hj hk (e.injective h))
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by norm_num)
    subst hs
    have hs : s ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨κ, _, b, r, h1, h2⟩ := nf_nonzero B.mulVecLin s hs hB'
    let e : κ ≃ ι := b.indexEquiv (Pi.basisFun ℂ ι)
    refine ⟨b.reindex e, fun k => r (e.symm k), ∅, id, fun k => h1 _, by simp, ?_, by simp⟩
    intro k _
    simpa using h2 (e.symm k)

/-- The matrix with columns `e (f k)` for `k ∈ A` and `r k • e k` otherwise. -/
def jf {ι : Type} [DecidableEq ι] (r : ι → ℂ) (A : Finset ι) (f : ι → ι) : Matrix ι ι ℂ :=
  fun j k => if k ∈ A then (if j = f k then 1 else 0) else (if j = k then r k else 0)

/-- Global normal form. -/
theorem nf_all {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (B : Matrix ι ι ℂ)
    (hB : B * B = Matrix.diagonal d) :
    ∃ (S : Matrix ι ι ℂ) (r : ι → ℂ) (A : Finset ι) (f : ι → ι),
      IsUnit S ∧ (∀ j k, d j ≠ d k → S j k = 0) ∧ (∀ k, r k ^ 2 = d k) ∧
      (∀ k ∈ A, d k = 0 ∧ d (f k) = 0 ∧ f k ∉ A) ∧ Set.InjOn f A ∧
      B * S = S * jf r A f := by
  classical
  have hcomm : ∀ j k, d j ≠ d k → B j k = 0 := by
    intro j k hjk
    have h : B * Matrix.diagonal d = Matrix.diagonal d * B := by rw [← hB, mul_assoc]
    have h1 := congrFun (congrFun h j) k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 : (d j - d k) * B j k = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.2 hjk)
  have hsum : ∀ (c : ℂ) (g : ι → ℂ), (∀ j, d j ≠ c → g j = 0) →
      ∑ j, g j = ∑ j : {j // d j = c}, g j := by
    intro c g hg
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j => d j = c)) (by simp) g]
    rw [Finset.sum_filter_of_ne]
    intro j _ h; by_contra h'; exact h (hg j h')
  have key : ∀ c : ℂ, _ := fun c => nf (ι := {j // d j = c})
    (B.submatrix Subtype.val Subtype.val) c (by
    ext j k
    have h1 := congrFun (congrFun hB j) k
    rw [Matrix.mul_apply, hsum c] at h1
    · rw [Matrix.mul_apply]
      simp only [Matrix.submatrix_apply]
      rw [h1, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
      by_cases h : j = k
      · simp [h, k.2]
      · simp [h, Subtype.val_injective.ne h]
    · intro i hi
      rw [hcomm j i (by rw [j.2]; exact Ne.symm hi), zero_mul])
  choose b r A f h1 h2 h3 h4 using key
  let S : Matrix ι ι ℂ := fun j k => if h : d j = d k then b (d k) ⟨k, rfl⟩ ⟨j, h⟩ else 0
  have hS : ∀ (c : ℂ) (k : {j // d j = c}) (j : ι) (h : d j = c), S j k = b c k ⟨j, h⟩ := by
    rintro c ⟨k, rfl⟩ j h
    simp [S, h]
  have hS0 : ∀ j k, d j ≠ d k → S j k = 0 := by
    intro j k h; simp [S, h]
  refine ⟨S, fun k => r (d k) ⟨k, rfl⟩, Finset.univ.filter (fun k => ⟨k, rfl⟩ ∈ A (d k)),
    fun k => f (d k) ⟨k, rfl⟩, ?_, hS0, fun k => h1 _ _, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv, hSv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hv
    ext k
    have h5 := Fintype.linearIndependent_iff.1 (b (d k)).linearIndependent
      (fun i => v i) (by
        ext ⟨j, hj⟩
        have h6 := congrFun hSv j
        rw [Matrix.mulVec, dotProduct, hsum (d k)] at h6
        · rw [Finset.sum_apply]
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h6 ⊢
          rw [← h6]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hS _ i j hj, mul_comm]
        · intro i hi
          rw [hS0 j i (by rw [hj]; exact Ne.symm hi), zero_mul])
    exact h5 ⟨k, rfl⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨h5, h6, _⟩ := h2 _ _ hk.2
    refine ⟨h5, by rw [(f (d k) ⟨k, rfl⟩).2, h5], ?_⟩
    rw [Finset.mem_filter]
    rintro ⟨_, h7⟩
    apply h6
    have : ∀ (c : ℂ) (i : {j // d j = c}), (⟨i, rfl⟩ : {j // d j = d i}) ∈ A (d i) → i ∈ A c := by
      rintro c ⟨i, rfl⟩ h; exact h
    exact this _ _ h7
  · have : ∀ (c c' : ℂ) (i : {j // d j = c}) (i' : {j // d j = c'}), c = c' → i ∈ A c → i' ∈ A c' →
        (f c i : ι) = f c' i' → (i : ι) = i' := by
      rintro c _ i i' rfl h h' h5
      exact congrArg _ (h4 c h h' (Subtype.ext h5))
    intro j hj k hk h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hk
    have h5 := (h2 _ _ hj).1
    have h6 := (h2 _ _ hk).1
    exact this _ _ ⟨j, rfl⟩ ⟨k, rfl⟩ (h5.trans h6.symm) hj hk h
  · ext j k
    have hL : ∀ h : d j = d k, (B * S) j k =
        (B.submatrix Subtype.val Subtype.val).mulVec (b (d k) ⟨k, rfl⟩) (⟨j, h⟩ : {i // d i = d k}) := by
      intro h
      rw [Matrix.mul_apply, hsum (d k), Matrix.mulVec, dotProduct]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hS (d k) ⟨k, rfl⟩ i i.2]; rfl
      · intro i hi
        rw [hS0 i k hi, mul_zero]
    have hL0 : d j ≠ d k → (B * S) j k = 0 := by
      intro h
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h' : d j = d i
      · rw [hS0 i k (by rwa [← h']), mul_zero]
      · rw [hcomm j i h', zero_mul]
    by_cases hk : (⟨k, rfl⟩ : {j // d j = d k}) ∈ A (d k)
    · have hR : (S * jf (fun k => r (d k) ⟨k, rfl⟩)
          (Finset.univ.filter (fun k => (⟨k, rfl⟩ : {j // d j = d k}) ∈ A (d k)))
          (fun k => (f (d k) ⟨k, rfl⟩ : ι))) j k = S j (f (d k) ⟨k, rfl⟩) := by
        rw [Matrix.mul_apply]; simp [jf, hk]
      rw [hR]
      by_cases h : d j = d k
      · rw [hL h, (h2 _ _ hk).2.2, hS (d k) (f (d k) ⟨k, rfl⟩) j h]
      · rw [hL0 h, hS0]; rw [(f (d k) ⟨k, rfl⟩).2]; exact h
    · have hR : (S * jf (fun k => r (d k) ⟨k, rfl⟩)
          (Finset.univ.filter (fun k => (⟨k, rfl⟩ : {j // d j = d k}) ∈ A (d k)))
          (fun k => (f (d k) ⟨k, rfl⟩ : ι))) j k = S j k * r (d k) ⟨k, rfl⟩ := by
        rw [Matrix.mul_apply]; simp [jf, hk]
      rw [hR]
      by_cases h : d j = d k
      · rw [hL h, h3 _ _ hk, hS (d k) ⟨k, rfl⟩ j h, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rw [hL0 h, hS0 j k h, zero_mul]


theorem rootForm_sq {n : ℕ} [NeZero n] (d r : ZMod n → ℂ) (A : Finset (ZMod n)) (f : ZMod n → ZMod n)
    (h1 : ∀ k, r k ^ 2 = d k) (h2 : ∀ k ∈ A, d k = 0 ∧ d (f k) = 0 ∧ f k ∉ A) :
    rootForm r A f * rootForm r A f = Matrix.diagonal d := by
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hk : k ∈ A
  · obtain ⟨a, b, c⟩ := h2 k hk
    have hr : r (f k) = 0 := by have := h1 (f k); rw [b] at this; simpa using this
    rw [Finset.sum_eq_single (f k)]
    · have h5 : rootForm r A f j (f k) = 0 := by
        unfold rootForm; rw [if_neg c, hr, ite_self]
      rw [h5, zero_mul]
      split_ifs with h
      · rw [h, a]
      · rfl
    · intro i _ hi
      have h5 : rootForm r A f i k = 0 := by
        unfold rootForm; rw [if_pos hk, if_neg hi]
      rw [h5, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [rootForm, hk, if_false, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases h : j = k
    · subst h; simp [← h1, sq]
    · simp [h]

theorem dft_conv {n : ℕ} [NeZero n] (x a : ZMod n → ℂ) (k : ZMod n) :
    ZMod.dft (convOp x a) k = ZMod.dft x k * ZMod.dft a k := by
  simp only [ZMod.dft_apply, convOp, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : -((i + j) * k) = -(i * k) + -(j * k) := by ring
  simp only [Equiv.coe_addRight, add_sub_cancel_right, this, AddChar.map_add_eq_mul]
  ring

/-- The map with matrix `B` in Fourier coordinates. -/
noncomputable def lift {n : ℕ} [NeZero n] (B : Matrix (ZMod n) (ZMod n) ℂ) :
    (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) :=
  ZMod.dft.symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ ZMod.dft.toLinearMap

theorem lift_surj {n : ℕ} [NeZero n] (T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ)) : ∃ B, T = lift B := by
  refine ⟨LinearMap.toMatrix' (ZMod.dft.toLinearMap ∘ₗ T ∘ₗ ZMod.dft.symm.toLinearMap), ?_⟩
  refine LinearMap.ext fun v => ?_
  simp [lift, ← Matrix.toLin'_apply']

theorem lift_inj {n : ℕ} [NeZero n] {B C : Matrix (ZMod n) (ZMod n) ℂ} (h : lift B = lift C) :
    B = C := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have := LinearMap.congr_fun h (ZMod.dft.symm v)
  simpa [lift] using this

theorem lift_mul {n : ℕ} [NeZero n] (B C : Matrix (ZMod n) (ZMod n) ℂ) :
    lift B ∘ₗ lift C = lift (B * C) := by
  refine LinearMap.ext fun v => ?_
  simp [lift]

theorem lift_diag {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    convOp x = lift (Matrix.diagonal (ZMod.dft x)) := by
  refine LinearMap.ext fun v => ?_
  apply ZMod.dft.injective
  ext k
  rw [dft_conv]
  simp [lift, Matrix.mulVec_diagonal]

theorem sq_iff {n : ℕ} [NeZero n] (x : ZMod n → ℂ) (B : Matrix (ZMod n) (ZMod n) ℂ) :
    lift B ∘ₗ lift B = convOp x ↔ B * B = Matrix.diagonal (ZMod.dft x) := by
  rw [lift_mul, lift_diag]
  exact ⟨lift_inj, fun h => by rw [h]⟩

theorem part2 {n : ℕ} [NeZero n] (x : ZMod n → ℂ) :
    (∀ T : (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ), T ∘ₗ T = convOp x → ∃ y, T = convOp y) ↔
      Function.Injective (ZMod.dft x) := by
  constructor
  · intro h j k hjk
    by_contra hne
    choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (ZMod.dft x i) (n := 2) (by norm_num)
    let q : ZMod n → ℂ := Function.update s k (-(s j))
    have hq : ∀ i, q i ^ 2 = ZMod.dft x i := by
      intro i
      by_cases hi : i = k
      · subst hi; simp [q, hs, hjk]
      · simp [q, hi, hs]
    have hqq : q j + q k = 0 := by simp [q, hne]
    obtain ⟨y, hy⟩ := h (lift (Matrix.diagonal q + Matrix.single j k 1)) (by
      rw [sq_iff, add_mul, mul_add, mul_add]
      ext a b
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal,
        Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hne), Matrix.zero_apply]
      simp only [← sq, hq]
      by_cases hab : j = a ∧ k = b
      · obtain ⟨rfl, rfl⟩ := hab
        simp only [Matrix.single_apply_same]
        linear_combination hqq
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ hab]; ring)
    rw [lift_diag] at hy
    have h1 := congrFun (congrFun (lift_inj hy) j) k
    simp [Matrix.diagonal_apply_ne _ hne] at h1
  · intro hinj T hT
    obtain ⟨B, rfl⟩ := lift_surj T
    rw [sq_iff] at hT
    refine ⟨ZMod.dft.symm (fun i => B i i), ?_⟩
    rw [lift_diag, LinearEquiv.apply_symm_apply]
    congr 1
    ext j k
    rw [Matrix.diagonal_apply]
    split_ifs with hjk
    · rw [hjk]
    · have h : B * Matrix.diagonal (ZMod.dft x) = Matrix.diagonal (ZMod.dft x) * B := by
        rw [← hT, mul_assoc]
      have h1 := congrFun (congrFun h j) k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
      have h2 : (ZMod.dft x j - ZMod.dft x k) * B j k = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.2 (hinj.ne hjk))

end OMA.P_mo_424824_c2

theorem OMA.solution : type_of% @OMA.S_mo_424824_c2.main := by
  intro n _ x
  refine ⟨fun T => ⟨fun hT => ?_, ?_⟩, OMA.P_mo_424824_c2.part2 x⟩
  · obtain ⟨B, rfl⟩ := OMA.P_mo_424824_c2.lift_surj T
    rw [OMA.P_mo_424824_c2.sq_iff] at hT
    obtain ⟨S, r, A, f, hS, h1, h2, h3, h4, h5⟩ := OMA.P_mo_424824_c2.nf_all _ B hT
    refine ⟨S, r, A, f, hS, h1, h2, h3, h4, ?_⟩
    have h6 : S * OMA.S_mo_424824_c2.rootForm r A f = B * S := h5.symm
    rw [h6, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS), mul_one]
    rfl
  · rintro ⟨S, r, A, f, hS, h1, h2, h3, -, rfl⟩
    refine (OMA.P_mo_424824_c2.sq_iff x _).2 ?_
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hS
    have hcomm : S * Matrix.diagonal (ZMod.dft x) = Matrix.diagonal (ZMod.dft x) * S := by
      ext j k
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : ZMod.dft x j = ZMod.dft x k
      · rw [h, mul_comm]
      · rw [h1 j k h]; ring
    calc _ = S * OMA.S_mo_424824_c2.rootForm r A f * (S⁻¹ * S) *
          OMA.S_mo_424824_c2.rootForm r A f * S⁻¹ := by simp only [mul_assoc]
      _ = S * (OMA.S_mo_424824_c2.rootForm r A f * OMA.S_mo_424824_c2.rootForm r A f) * S⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hdet, mul_one]; simp only [mul_assoc]
      _ = _ := by
        rw [OMA.P_mo_424824_c2.rootForm_sq _ r A f h2 h3, hcomm, mul_assoc,
          Matrix.mul_nonsing_inv _ hdet, mul_one]
