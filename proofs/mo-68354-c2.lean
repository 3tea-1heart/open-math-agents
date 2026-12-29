import OMAStatements.S_mo_68354_c2
open Matrix Module
open scoped ComplexOrder
namespace OMA.P_mo_68354_c2

/-- anticommuting involutions force exponential dimension -/
lemma cliff_dim (k : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (A : ℕ → V →ₗ[ℂ] V), (∀ i < 2 * k, ∀ v, A i (A i v) = v) →
    (∀ i < 2 * k, ∀ j < 2 * k, i ≠ j → ∀ v, A i (A j v) = - A j (A i v)) →
    2 ^ k ≤ finrank ℂ V := by
  induction k with
  | zero => intro V _ _ _ _ A _ _; simpa using Nat.one_le_iff_ne_zero.2 (finrank_pos (R := ℂ) (M := V)).ne'
  | succ k ih =>
    intro V _ _ _ _ A h1 h2
    have a0 := h1 0 (by omega)
    have a1 := h1 1 (by omega)
    have a01 := h2 0 (by omega) 1 (by omega) (by omega)
    let U : Submodule ℂ V := LinearMap.ker (A 0 - LinearMap.id)
    have hU : ∀ v, v ∈ U ↔ A 0 v = v := fun v => by
      simp [U, LinearMap.mem_ker, sub_eq_zero]
    have hB : ∀ j, j < 2 * k → ∀ v ∈ U, (Complex.I • (A 1 ∘ₗ A (j + 2))) v ∈ U := by
      intro j hj v hv
      rw [hU] at hv ⊢
      have := h2 0 (by omega) (j+2) (by omega) (by omega) v
      simp [a01, this, hv]
    let B : ℕ → U →ₗ[ℂ] U := fun j => if h : j < 2 * k then
      (Complex.I • (A 1 ∘ₗ A (j + 2))).restrict (hB j h) else 0
    have hBv : ∀ j, j < 2 * k → ∀ v : U, ((B j v : U) : V) = Complex.I • A 1 (A (j+2) v) := by
      intro j hj v
      simp [B, hj, LinearMap.restrict_apply]
    have hne : Nontrivial U := by
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      by_cases h : v + A 0 v = 0
      · refine ⟨⟨⟨A 1 v, ?_⟩, 0, ?_⟩⟩
        · rw [hU, a01, eq_neg_of_add_eq_zero_right h]; simp
        · intro h'
          have h'' : A 1 v = 0 := congrArg Subtype.val h'
          apply hv; rw [← a1 v, h'']; simp
      · refine ⟨⟨⟨v + A 0 v, ?_⟩, 0, ?_⟩⟩
        · rw [hU, map_add, a0, add_comm]
        · intro h'; exact h (congrArg Subtype.val h')
    have key := ih U B ?_ ?_
    · have hdis : U ⊓ U.map (A 1) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hx, y, hy, rfl⟩
        have hx' := (hU _).1 hx
        have hy' := (hU _).1 hy
        rw [a01, hy'] at hx'
        have : (2:ℂ) • A 1 y = 0 := by rw [two_smul]; nth_rw 1 [← hx']; simp
        simpa using this
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq U (U.map (A 1))
      have hinj : Function.Injective (A 1) := fun x y h => by rw [← a1 x, h, a1]
      have h4 : finrank ℂ (U.map (A 1)) = finrank ℂ U :=
        (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (A 1) hinj U)).symm
      have h5 := Submodule.finrank_le (U ⊔ U.map (A 1))
      rw [hdis, h4] at h3
      simp at h3
      rw [pow_succ]; omega
    · intro i hi v
      apply Subtype.ext
      rw [hBv i hi, hBv i hi]
      have e1 := h2 (i+2) (by omega) 1 (by omega) (by omega) (A (i+2) v)
      have e2 := h1 (i+2) (by omega) (v:V)
      simp [e1, e2, a1, smul_smul]
    · intro i hi j hj hij v
      apply Subtype.ext
      rw [hBv i hi, hBv j hj, Submodule.coe_neg, hBv j hj, hBv i hi]
      have e1 := h2 (i+2) (by omega) 1 (by omega) (by omega) (A (j+2) v)
      have e2 := h2 (j+2) (by omega) 1 (by omega) (by omega) (A (i+2) v)
      have e3 := h2 (i+2) (by omega) (j+2) (by omega) (by omega) (v:V)
      simp [e1, e2, e3, a1, smul_smul]

/-- existence of anticommuting Hermitian involutions -/
lemma cliff_exists (m : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
    (g : ℕ → Matrix ι ι ℂ), (∀ i, (g i).IsHermitian) ∧ (∀ i, g i * g i = 1) ∧
    ∀ i < m, ∀ j < m, i ≠ j → g i * g j = - (g j * g i) := by
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, inferInstance, fun _ => 1, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨ι, _, _, _, g, h1, h2, h3⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, inferInstance, inferInstance,
      fun i => if i < m then fromBlocks (g i) 0 0 (-g i) else fromBlocks 0 1 1 0, ?_, ?_, ?_⟩
    · intro i
      have := h1 i
      unfold Matrix.IsHermitian at *
      dsimp only
      split_ifs <;> simp [fromBlocks_conjTranspose, this]
    · intro i
      dsimp only
      split_ifs <;> simp [fromBlocks_multiply, h2]
    · intro i hi j hj hij
      dsimp only
      split_ifs with a b b
      · simp [fromBlocks_multiply, fromBlocks_neg, h3 i a j b hij]
      · simp [fromBlocks_multiply, fromBlocks_neg]
      · simp [fromBlocks_multiply, fromBlocks_neg]
      · omega

lemma poly_lt (q : Polynomial ℕ) : ∃ k : ℕ, q.eval k < 2 ^ k := by
  have h : Filter.Tendsto (fun k : ℕ => ((q.eval k : ℕ) : ℝ) / 2 ^ k) Filter.atTop (nhds 0) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simpa [add_div] using hp.add hq
    | monomial e a =>
      have := (tendsto_pow_const_div_const_pow_of_one_lt e (r := (2:ℝ)) (by norm_num)).const_mul (a:ℝ)
      simpa [mul_div_assoc] using this
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨k, ?_⟩
  rw [div_lt_one (by positivity)] at hk
  exact_mod_cast hk

open scoped MatrixOrder Matrix.Norms.L2Operator in
lemma fac {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (h : A.PosSemidef) : ∃ X : Matrix (Fin n) (Fin n) 𝕜, A = Xᴴ * X := by
  refine ⟨CFC.sqrt A, ?_⟩
  have h1 : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
  rw [h1.isHermitian.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]

/-- Hermitian case -/
lemma herm {n d : ℕ} (Q : Fin n → Matrix (Fin d) (Fin d) ℂ) (hQ : ∀ i, (Q i).IsHermitian) :
    ∃ P : Fin n → Matrix (Fin n) (Fin n) ℂ, (∀ i, (P i).IsHermitian) ∧
      ∀ i j, (P i * P j).trace = (Q i * Q j).trace := by
  have hre : ∀ i j, (((Q i * Q j).trace.re : ℝ) : ℂ) = (Q i * Q j).trace := by
    intro i j
    rw [← Complex.conj_eq_iff_re]
    change star _ = _
    rw [← trace_conjTranspose, conjTranspose_mul, hQ i, hQ j, trace_mul_comm]
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => (Q i * Q j).trace.re
  have hG : G.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j; exact congrArg Complex.re (trace_mul_comm (Q j) (Q i))
    · intro x
      have h0 := (posSemidef_conjTranspose_mul_self (∑ i, (x i : ℂ) • Q i)).trace_nonneg
      have h1 : (∑ i, (x i : ℂ) • Q i)ᴴ = ∑ i, (x i : ℂ) • Q i := by
        simp [conjTranspose_sum, conjTranspose_smul, fun i => (hQ i).eq]
      rw [h1] at h0
      have h2 := (Complex.le_def.1 h0).1
      have h3 : star x ⬝ᵥ G *ᵥ x = ((∑ i, (x i : ℂ) • Q i) * ∑ i, (x i : ℂ) • Q i).trace.re := by
        simp only [dotProduct, mulVec, G, Finset.sum_mul, Finset.mul_sum, trace_sum, Pi.star_apply,
          star_trivial, Complex.re_sum, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [trace_mul_comm (Q i)]
        ring
      rw [h3]
      exact h2
  obtain ⟨B, hB⟩ := fac hG
  refine ⟨fun i => diagonal fun k => (B k i : ℂ), fun i => ?_, fun i j => ?_⟩
  · unfold Matrix.IsHermitian; rw [diagonal_conjTranspose]; congr 1; ext k; simp
  · rw [← hre i j]
    change _ = ((G i j : ℝ) : ℂ)
    rw [hB, diagonal_mul_diagonal, trace_diagonal]
    simp [mul_apply]


lemma cliff_fin (m : ℕ) : ∃ (d : ℕ) (g : ℕ → Matrix (Fin d) (Fin d) ℂ), d ≠ 0 ∧
    (∀ i, (g i).IsHermitian) ∧ (∀ i, g i * g i = 1) ∧
    ∀ i < m, ∀ j < m, i ≠ j → g i * g j = - (g j * g i) := by
  obtain ⟨ι, _, _, _, g, h1, h2, h3⟩ := cliff_exists m
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  refine ⟨Fintype.card ι, fun i => e (g i), Fintype.card_ne_zero, fun i => ?_, fun i => ?_, fun i hi j hj hij => ?_⟩
  · exact (h1 i).submatrix _
  · rw [← map_mul, h2, map_one]
  · rw [← map_mul, h3 i hi j hj hij, map_neg, map_mul]

section transfer
variable {κ : Type} {d e : ℕ} (Q : κ → Matrix (Fin d) (Fin d) ℂ) (P : κ → Matrix (Fin e) (Fin e) ℂ)

lemma tr_lin (h : ∀ i j, (P i * P j).trace = (Q i * Q j).trace) (a b : κ →₀ ℝ) :
    (Finsupp.linearCombination ℝ P a * Finsupp.linearCombination ℝ P b).trace =
    (Finsupp.linearCombination ℝ Q a * Finsupp.linearCombination ℝ Q b).trace := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, trace_add, hx, hy]
  | single i r =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, trace_add, hx, hy]
    | single j s => simp [h]

lemma lin_zero (h : ∀ i j, (P i * P j).trace = (Q i * Q j).trace) (hP : ∀ i, (P i).IsHermitian)
    (a : κ →₀ ℝ) (ha : Finsupp.linearCombination ℝ Q a = 0) :
    Finsupp.linearCombination ℝ P a = 0 := by
  have h1 := tr_lin Q P h a a
  have h2 : (Finsupp.linearCombination ℝ P a)ᴴ = Finsupp.linearCombination ℝ P a := by
    clear ha h1
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, conjTranspose_add, hx, hy]
    | single i r => simp [conjTranspose_smul, (hP i).eq]
  rw [ha] at h1
  apply trace_conjTranspose_mul_self_eq_zero_iff.1
  rw [h2, h1]; simp
end transfer

lemma psd_mul_zero {e : ℕ} {A B : Matrix (Fin e) (Fin e) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  obtain ⟨X, rfl⟩ := fac hA
  obtain ⟨Y, rfl⟩ := fac hB
  have : (X * Yᴴ) = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.1
    rw [← h, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, trace_mul_comm Y]
    simp only [Matrix.mul_assoc]
  calc _ = Xᴴ * (X * Yᴴ) * Y := by simp only [Matrix.mul_assoc]
    _ = 0 := by simp [this]

/-- Matrices with anticommuting relations relative to a common square. -/
lemma dim_bound {e k : ℕ} (S : Matrix (Fin e) (Fin e) ℂ) (hS : S.IsHermitian) (h0 : S ≠ 0)
    (A : ℕ → Matrix (Fin e) (Fin e) ℂ) (h1 : ∀ i < 2 * k, A i * A i = S)
    (h2 : ∀ i < 2 * k, ∀ j < 2 * k, i ≠ j → A i * A j = - (A j * A i)) : 2 ^ k ≤ e := by
  have : ∃ i, hS.eigenvalues i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (hS.eigenvalues_eq_zero_iff.1 (funext hc))
  obtain ⟨i0, hi0⟩ := this
  set l : ℂ := (hS.eigenvalues i0 : ℂ)
  have hl : l ≠ 0 := by simpa [l] using hi0
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (l⁻¹) (n := 2) (by norm_num)
  let U : Submodule ℂ (Fin e → ℂ) := LinearMap.ker (S.mulVecLin - l • LinearMap.id)
  have hU : ∀ v, v ∈ U ↔ S *ᵥ v = l • v := fun v => by simp [U, LinearMap.mem_ker, sub_eq_zero]
  have hne : Nontrivial U := by
    refine ⟨⟨⟨(hS.eigenvectorBasis i0).ofLp, ?_⟩, 0, ?_⟩⟩
    · rw [hU, hS.mulVec_eigenvectorBasis]; ext; simp [l]
    · intro h
      have h' := congrArg Subtype.val h
      apply hS.eigenvectorBasis.orthonormal.ne_zero i0
      ext x; exact congrFun h' x
  have hA : ∀ j, j < 2 * k → ∀ v ∈ U, (c • (A j).mulVecLin) v ∈ U := by
    intro j hj v hv
    rw [hU] at hv ⊢
    have : S * A j = A j * S := by rw [← h1 j hj, Matrix.mul_assoc]
    simp only [LinearMap.smul_apply, mulVecLin_apply, mulVec_smul, mulVec_mulVec, this]
    rw [← mulVec_mulVec, hv, mulVec_smul, smul_comm]
  let B : ℕ → U →ₗ[ℂ] U := fun j => if h : j < 2 * k then
      (c • (A j).mulVecLin).restrict (hA j h) else 0
  have hBv : ∀ j, j < 2 * k → ∀ v : U, ((B j v : U) : Fin e → ℂ) = c • (A j *ᵥ v) := by
    intro j hj v
    simp [B, hj, LinearMap.restrict_apply]
  have key := cliff_dim k U B ?_ ?_
  · exact key.trans ((Submodule.finrank_le U).trans (by simp))
  · intro i hi v
    apply Subtype.ext
    rw [hBv i hi, hBv i hi, mulVec_smul, mulVec_mulVec, h1 i hi, (hU _).1 v.2, smul_smul, smul_smul,
      ← pow_two, hc, inv_mul_cancel₀ hl, one_smul]
  · intro i hi j hj hij v
    apply Subtype.ext
    rw [hBv i hi, hBv j hj, Submodule.coe_neg, hBv j hj, hBv i hi]
    simp only [mulVec_smul, mulVec_mulVec, h2 i hi j hj hij, neg_mulVec, smul_neg]


section abstract_module
variable {M : Type} [AddCommGroup M] [Module ℝ M]

lemma mod1 (o a b : M) : (1 / 2 : ℝ) • (o + a) + (1 / 2 : ℝ) • (o - a) - (1 / 2 : ℝ) • (o + b)
    - (1 / 2 : ℝ) • (o - b) = 0 := by module

lemma mod2 (r : ℝ) (o a b : M) : (1 / 2 : ℝ) • (o + r • (a + b)) - (1 / 2 : ℝ) • (o - r • (a + b))
    - r • ((1 / 2 : ℝ) • (o + a) - (1 / 2 : ℝ) • (o - a)
      + ((1 / 2 : ℝ) • (o + b) - (1 / 2 : ℝ) • (o - b))) = 0 := by module

lemma mod3 (o a : M) : (1 / 2 : ℝ) • (o + a) + (1 / 2 : ℝ) • (o - a) = o := by module

lemma mod4 (o a : M) : (1 / 2 : ℝ) • (o + -a + (a + o)) = o := by module

lemma mod5 (o a : M) : (1 / 2 : ℝ) • (o + a) = (1 / 2 * (1 / 2) : ℝ) • (o + a + (a + o)) := by module
end abstract_module

/-- The index set: one two-outcome family for each generator and each pair of generators. -/
abbrev K (m : ℕ) := (Fin m ⊕ Fin m × Fin m) × Bool

lemma core {k e d : ℕ} (hk : 0 < k) (hd : d ≠ 0) (g : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (g1 : ∀ i, g i * g i = 1)
    (Q : K (2 * k) → Matrix (Fin d) (Fin d) ℂ)
    (h : Fin (2 * k) ⊕ Fin (2 * k) × Fin (2 * k) → Matrix (Fin d) (Fin d) ℂ)
    (hh : ∀ x, h x * h x = 1)
    (hl : ∀ i, h (.inl i) = g i)
    (hr : ∀ i j, i ≠ j → h (.inr (i, j)) = (√2 / 2 : ℝ) • (g i + g j))
    (hQt : ∀ x, Q (x, true) = (1 / 2 : ℝ) • (1 + h x))
    (hQf : ∀ x, Q (x, false) = (1 / 2 : ℝ) • (1 - h x))
    (P : K (2 * k) → Matrix (Fin e) (Fin e) ℂ) (hP : ∀ i, (P i).PosSemidef)
    (hPQ : ∀ i j, (P i * P j).trace = (Q i * Q j).trace) : 2 ^ k ≤ e := by
  have hH : ∀ i, (P i).IsHermitian := fun i => (hP i).isHermitian
  let x0 : Fin (2 * k) ⊕ Fin (2 * k) × Fin (2 * k) := .inl ⟨0, by omega⟩
  let S := P (x0, true) + P (x0, false)
  have hs : ∀ x, P (x, true) + P (x, false) = S := by
    intro x
    have := lin_zero Q P hPQ hH (Finsupp.single (x, true) 1 + Finsupp.single (x, false) 1
      - Finsupp.single (x0, true) 1 - Finsupp.single (x0, false) 1) (by
        simp only [map_add, map_sub, Finsupp.linearCombination_single, hQt, hQf, one_smul]
        exact mod1 _ _ _)
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul] at this
    rw [sub_sub, sub_eq_zero] at this
    exact this
  have hz : ∀ x, P (x, true) * P (x, false) = 0 := by
    intro x
    apply psd_mul_zero (hP _) (hP _)
    rw [hPQ, hQt, hQf]
    have : (1 + h x) * (1 - h x) = 0 := by
      have := hh x
      noncomm_ring
      simp [this]
    rw [smul_mul_smul_comm, this]; simp
  have hz' : ∀ x, P (x, false) * P (x, true) = 0 := by
    intro x
    have := congrArg conjTranspose (hz x)
    rwa [conjTranspose_mul, hH, hH, conjTranspose_zero] at this
  let D : Fin (2 * k) ⊕ Fin (2 * k) × Fin (2 * k) → Matrix (Fin e) (Fin e) ℂ :=
    fun x => P (x, true) - P (x, false)
  have hD : ∀ x, D x * D x = S * S := by
    intro x
    rw [← hs x]
    simp only [D, sub_mul, mul_sub, add_mul, mul_add, hz, hz']
    abel
  have hDl : ∀ i j, i ≠ j → D (.inr (i, j)) = (√2 / 2 : ℝ) • (D (.inl i) + D (.inl j)) := by
    intro i j hij
    have := lin_zero Q P hPQ hH (Finsupp.single (.inr (i, j), true) 1
      - Finsupp.single (.inr (i, j), false) 1
      - (√2 / 2 : ℝ) • (Finsupp.single (.inl i, true) 1 - Finsupp.single (.inl i, false) 1
      + (Finsupp.single (.inl j, true) 1 - Finsupp.single (.inl j, false) 1))) (by
        simp only [map_add, map_sub, map_smul, Finsupp.linearCombination_single, hQt, hQf, hr i j hij, hl, one_smul]
        exact mod2 _ _ _ _)
    simp only [map_add, map_sub, map_smul, Finsupp.linearCombination_single, one_smul] at this
    exact sub_eq_zero.1 this
  have hanti : ∀ i j, i ≠ j → D (.inl i) * D (.inl j) = - (D (.inl j) * D (.inl i)) := by
    intro i j hij
    have h1 := hD (.inr (i, j))
    rw [hDl i j hij, smul_mul_smul_comm] at h1
    have h2 : (√2 / 2 * (√2 / 2) : ℝ) = 1 / 2 := by
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      linarith
    rw [h2, add_mul, mul_add, mul_add, hD, hD] at h1
    have h3 := congrArg (fun M => (2:ℝ) • M) h1
    simp only [smul_smul] at h3
    rw [show (2 * (1/2) : ℝ) = 1 by norm_num, one_smul, two_smul] at h3
    rw [eq_neg_iff_add_eq_zero]
    have h4 : (D (.inl i) * D (.inl j) + D (.inl j) * D (.inl i)) + (S * S + S * S) = 0 + (S * S + S * S) := by
      rw [zero_add]; exact Eq.trans (by abel) h3
    exact add_right_cancel h4
  have hSH : S.IsHermitian := (hH _).add (hH _)
  have hS0 : S * S ≠ 0 := by
    intro h0
    have h1 := tr_lin Q P hPQ (Finsupp.single (x0, true) 1 + Finsupp.single (x0, false) 1)
      (Finsupp.single (x0, true) 1 + Finsupp.single (x0, false) 1)
    simp only [map_add, Finsupp.linearCombination_single, one_smul] at h1
    change (S * S).trace = _ at h1
    rw [h0, hQt, hQf, show (1 / 2 : ℝ) • (1 + h x0) + (1 / 2 : ℝ) • (1 - h x0) = 1 from mod3 _ _] at h1
    simp at h1
    exact hd (by exact_mod_cast h1.symm)
  apply dim_bound (S * S) (by rw [Matrix.IsHermitian, conjTranspose_mul, hSH]) hS0
    (fun i => if hi : i < 2 * k then D (.inl ⟨i, hi⟩) else 0)
  · intro i hi; simp only [hi, dif_pos, hD]
  · intro i hi j hj hij
    simp only [hi, hj, dif_pos]
    exact hanti _ _ (by simpa using hij)

lemma proj_psd {d : ℕ} (h : Matrix (Fin d) (Fin d) ℂ) (hH : h.IsHermitian) (h1 : h * h = 1) :
    ((1 / 2 : ℝ) • (1 + h)).PosSemidef := by
  have : (1 / 2 : ℝ) • (1 + h) = ((1 / 2 : ℝ) • (1 + h))ᴴ * ((1 / 2 : ℝ) • (1 + h)) := by
    rw [conjTranspose_smul, conjTranspose_add, hH.eq, conjTranspose_one, star_trivial,
      smul_mul_smul_comm, add_mul, mul_add, mul_add, h1, one_mul, mul_one, one_mul]
    exact mod5 _ _
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

lemma exists_family {k : ℕ} (hk : 0 < k) : ∃ (d : ℕ) (Q : K (2 * k) → Matrix (Fin d) (Fin d) ℂ),
    (∀ i, (Q i).PosSemidef) ∧ ∀ (e : ℕ) (P : K (2 * k) → Matrix (Fin e) (Fin e) ℂ),
      (∀ i, (P i).PosSemidef) → (∀ i j, (P i * P j).trace = (Q i * Q j).trace) → 2 ^ k ≤ e := by
  obtain ⟨d, g, hd, gH, g1, g2⟩ := cliff_fin (2 * k)
  let h : Fin (2 * k) ⊕ Fin (2 * k) × Fin (2 * k) → Matrix (Fin d) (Fin d) ℂ := fun x =>
    match x with
    | .inl i => g i
    | .inr (i, j) => if i = j then g i else (√2 / 2 : ℝ) • (g i + g j)
  have hH : ∀ x, (h x).IsHermitian := by
    rintro (i | ⟨i, j⟩)
    · exact gH i
    · simp only [h]
      split_ifs
      · exact gH i
      · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, gH, gH, star_trivial]
  have hh : ∀ x, h x * h x = 1 := by
    rintro (i | ⟨i, j⟩)
    · exact g1 i
    · simp only [h]
      split_ifs with hij
      · exact g1 i
      · have h2 : (√2 / 2 * (√2 / 2) : ℝ) = 1 / 2 := by
          have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
          linarith
        rw [smul_mul_smul_comm, h2, add_mul, mul_add, mul_add, g1, g1,
          g2 i i.2 j j.2 (fun h => hij (Fin.ext h))]
        exact mod4 _ _
  let Q : K (2 * k) → Matrix (Fin d) (Fin d) ℂ := fun x =>
    match x with
    | (x, true) => (1 / 2 : ℝ) • (1 + h x)
    | (x, false) => (1 / 2 : ℝ) • (1 - h x)
  refine ⟨d, Q, ?_, fun e P hP hPQ => core hk hd g g1 Q h hh (fun _ => rfl)
    (fun i j hij => by simp [h, hij]) (fun _ => rfl) (fun _ => rfl) P hP hPQ⟩
  rintro ⟨x, _ | _⟩
  · have := proj_psd (- h x) (hH x).neg (by simp [hh])
    simpa only [Q, sub_eq_add_neg] using this
  · exact proj_psd (h x) (hH x) (hh x)

lemma card_K (m : ℕ) : Fintype.card (K m) = 2 * (m + m ^ 2) := by
  simp [K]; ring

end OMA.P_mo_68354_c2

open OMA.P_mo_68354_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_68354_c2.main := by
  refine ⟨⟨Polynomial.X, fun n d Q hQ => ?_⟩, ?_⟩
  · obtain ⟨P, h1, h2⟩ := herm Q hQ
    exact ⟨n, by simp, P, h1, h2⟩
  · rintro ⟨p, hp⟩
    obtain ⟨k, hk⟩ := poly_lt (p.comp (2 * (2 * (Polynomial.X + 1) + (2 * (Polynomial.X + 1)) ^ 2)))
    obtain ⟨d, Q, hQ, hmin⟩ := exists_family (k := k + 1) (by omega)
    let e := Fintype.equivFin (K (2 * (k + 1)))
    obtain ⟨r, hr, P, hP, hPQ⟩ := hp _ d (fun i => Q (e.symm i)) (fun i => hQ _)
    have h1 := hmin r (fun x => P (e x)) (fun x => hP _) (fun x y => by simpa using hPQ (e x) (e y))
    rw [card_K] at hr
    simp at hk
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
