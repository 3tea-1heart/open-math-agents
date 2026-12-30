import OMAStatements.S_mo_231678_c2

open Matrix OMA.S_mo_231678_c2
open scoped Kronecker ComplexOrder

namespace OMA.P_mo_231678_c2

theorem mem_spec_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (c : ℂ) :
    c ∈ spectrum ℂ M ↔ ∃ x : n → ℂ, x ≠ 0 ∧ M *ᵥ x = c • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩
  · rintro ⟨x, hx, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using h), hx⟩

theorem block_bound {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ)
    (hR : R.IsHermitian) (μ q : ℝ) (hq : ∀ i, (1 - μ * hR.eigenvalues i) ^ 2 ≤ q) (v : n → ℂ) :
    ∑ i, ‖((1 - (μ : ℂ) • R) *ᵥ v) i‖ ^ 2 ≤ q * ∑ i, ‖v i‖ ^ 2 := by
  have key : ∀ i, inner ℂ (hR.eigenvectorBasis i) (WithLp.toLp 2 ((1 - (μ : ℂ) • R) *ᵥ v)) =
      ((1 - μ * hR.eigenvalues i : ℝ) : ℂ) *
        inner ℂ (hR.eigenvectorBasis i) (WithLp.toLp 2 v) := by
    intro i
    have h1 := hR.mulVec_eigenvectorBasis i
    have hT : (1 - (μ : ℂ) • R)ᴴ = 1 - (μ : ℂ) • R := by
      rw [conjTranspose_sub, conjTranspose_smul, hR.eq]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only
    rw [dotProduct_comm, dotProduct_mulVec, ← hT, ← star_mulVec, sub_mulVec, smul_mulVec, h1,
      dotProduct_comm _ (star _)]
    simp only [one_mulVec, star_sub, star_smul, sub_dotProduct, smul_dotProduct]
    simp
    ring
  have n1 : ∀ z : n → ℂ, ∑ i, ‖z i‖ ^ 2 =
      ∑ i, ‖inner ℂ (hR.eigenvectorBasis i) (WithLp.toLp 2 z)‖ ^ 2 := by
    intro z
    rw [OrthonormalBasis.sum_sq_norm_inner_right, EuclideanSpace.norm_sq_eq]
  rw [n1, n1 v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [key, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hq i) (by positivity)

theorem weights {N : ℕ} (Ag : Matrix (Fin N) (Fin N) ℝ) (h : IsRightStochastic Ag) (t : ℝ)
    (ht : 1 < t) : ∃ w : Fin N → ℝ, (∀ k, 0 < w k) ∧ ∀ l, ∑ k, w k * Ag k l ≤ t * w l := by
  have ht0 : 0 < t := by linarith
  have hnn : ∀ n k l, 0 ≤ (Ag ^ n) k l := by
    intro n
    induction n with
    | zero => intro k l; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro k l; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih _ _) (h.1 _ _)
  have hrow : ∀ n k, ∑ l, (Ag ^ n) k l = 1 := by
    intro n
    induction n with
    | zero => intro k; simp [Matrix.one_apply]
    | succ n ih =>
      intro k
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, h.2, mul_one]
      exact ih k
  set a : ℕ → Fin N → ℝ := fun n l => ∑ i, (Ag ^ n) i l with ha
  have a0 : ∀ l, a 0 l = 1 := by intro l; simp [ha, Matrix.one_apply]
  have ann : ∀ n l, 0 ≤ a n l := fun n l => Finset.sum_nonneg fun i _ => hnn _ _ _
  have aN : ∀ n l, a n l ≤ N := by
    intro n l
    have : a n l ≤ ∑ i : Fin N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← hrow n i]
      exact Finset.single_le_sum (f := fun l => (Ag ^ n) i l) (fun j _ => hnn _ _ _)
        (Finset.mem_univ l)
    simpa using this
  have astep : ∀ n l, ∑ k, a n k * Ag k l = a (n + 1) l := by
    intro n l
    simp only [ha, pow_succ, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (N : ℝ) ht
  refine ⟨fun l => ∑ n ∈ Finset.range (K + 1), (t⁻¹) ^ n * a n l, fun l => ?_, fun l => ?_⟩
  · beta_reduce
    rw [Finset.sum_range_succ']
    have : 0 ≤ ∑ n ∈ Finset.range K, (t⁻¹) ^ (n + 1) * a (n + 1) l :=
      Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (ann _ _)
    simp only [pow_zero, a0]
    linarith
  · have e1 : ∑ k, (∑ n ∈ Finset.range (K + 1), (t⁻¹) ^ n * a n k) * Ag k l =
        t * ∑ n ∈ Finset.range (K + 1), (t⁻¹) ^ (n + 1) * a (n + 1) l := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← astep, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ]; field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ ht0.le
    have e2 := Finset.sum_range_succ' (fun n => (t⁻¹) ^ n * a n l) (K + 1)
    have e3 := Finset.sum_range_succ (fun n => (t⁻¹) ^ n * a n l) (K + 1)
    have e4 : (t⁻¹) ^ (K + 1) * a (K + 1) l ≤ 1 := by
      rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
      refine (aN _ _).trans (hK.le.trans ?_)
      exact pow_le_pow_right₀ ht.le (Nat.le_succ K)
    simp only [pow_zero, a0] at e2
    linarith

theorem avg_bound {N : ℕ} (Ag : Matrix (Fin N) (Fin N) ℝ) (h : IsRightStochastic Ag)
    (w : Fin N → ℝ) (hw : ∀ k, 0 < w k) (t : ℝ) (ht : ∀ l, ∑ k, w k * Ag k l ≤ t * w l)
    (y : Fin N → ℂ) :
    ∑ k, w k * ‖∑ l, (Ag k l : ℂ) * y l‖ ^ 2 ≤ t * ∑ k, w k * ‖y k‖ ^ 2 := by
  have h1 : ∀ k, ‖∑ l, (Ag k l : ℂ) * y l‖ ^ 2 ≤ ∑ l, Ag k l * ‖y l‖ ^ 2 := by
    intro k
    refine le_trans ?_ (Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun l => Ag k l)
      (fun l => ‖y l‖) (fun l _ => h.1 k l) (h.2 k) (fun l _ => norm_nonneg _) 2)
    gcongr
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.1 k l)]
  calc _ ≤ ∑ k, w k * ∑ l, Ag k l * ‖y l‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (hw k).le
    _ = ∑ l, (∑ k, w k * Ag k l) * ‖y l‖ ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc]
    _ ≤ ∑ l, t * w l * ‖y l‖ ^ 2 :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ht l) (by positivity)
    _ = _ := by rw [Finset.mul_sum]; simp_rw [mul_assoc]

theorem matB_mulVec {N m : ℕ} (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (μ : ℝ)
    (x : Fin N × Fin (m + 1) → ℂ) (k : Fin N) (i : Fin (m + 1)) :
    (matB R μ *ᵥ x) (k, i) = ((1 - (μ : ℂ) • R k) *ᵥ fun j => x (k, j)) i := by
  simp only [mulVec, dotProduct, matB, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

theorem matA_inl {N m : ℕ} (Ag : Matrix (Fin N) (Fin N) ℝ) (z : (Fin N × Fin m) ⊕ Fin N → ℂ)
    (k : Fin N) (j : Fin m) :
    (matA m Ag *ᵥ z) (Sum.inl (k, j)) = ∑ l, (Ag k l : ℂ) * z (Sum.inl (l, j)) := by
  simp [matA, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

theorem matA_inr {N m : ℕ} (Ag : Matrix (Fin N) (Fin N) ℝ) (z : (Fin N × Fin m) ⊕ Fin N → ℂ)
    (k : Fin N) : (matA m Ag *ᵥ z) (Sum.inr k) = z (Sum.inr k) := by
  simp [matA, mulVec, dotProduct, Matrix.one_apply]

theorem matC_mulVec {N m : ℕ} (e : (Fin N × Fin m) ⊕ Fin N ≃ Fin N × Fin (m + 1))
    (Ag : Matrix (Fin N) (Fin N) ℝ) (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (μ : ℝ)
    (x : Fin N × Fin (m + 1) → ℂ) (s : (Fin N × Fin m) ⊕ Fin N) :
    (matC e Ag R μ *ᵥ x) (e s) = (matA m Ag *ᵥ fun s => (matB R μ *ᵥ x) (e s)) s := by
  rw [matC, ← mulVec_mulVec, reindex_apply]
  simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply]
  rw [← e.sum_comp]
  simp

theorem upper {N m : ℕ} (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hR : ∀ k, (R k).IsHermitian) (μ q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ k i, (1 - μ * (hR k).eigenvalues i) ^ 2 ≤ q)
    (Ag : Matrix (Fin N) (Fin N) ℝ) (h : IsRightStochastic Ag) (t : ℝ) (ht : 1 < t) (c : ℂ)
    (hc : c ∈ spectrum ℂ (matC (nodeOrder N m) Ag R μ)) : ‖c‖ ^ 2 ≤ t * q := by
  obtain ⟨x, hx, hcx⟩ := (mem_spec_iff _ _).1 hc
  obtain ⟨w, hw, hwA⟩ := weights Ag h t ht
  set y := matB R μ *ᵥ x with hy
  have B1 : ∑ k, w k * ∑ i, ‖y (k, i)‖ ^ 2 ≤ q * ∑ k, w k * ∑ i, ‖x (k, i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := block_bound (R k) (hR k) μ q (hq k) (fun j => x (k, j))
    simp_rw [hy, matB_mulVec]
    calc _ ≤ w k * _ := mul_le_mul_of_nonneg_left this (hw k).le
      _ = _ := by ring
  have C1 : ∀ k (j : Fin m), c * x (k, j.castSucc) = ∑ l, (Ag k l : ℂ) * y (l, j.castSucc) := by
    intro k j
    have := matC_mulVec (nodeOrder N m) Ag R μ x (Sum.inl (k, j))
    rw [hcx, matA_inl] at this
    simpa [nodeOrder] using this
  have C2 : ∀ k, c * x (k, Fin.last m) = y (k, Fin.last m) := by
    intro k
    have := matC_mulVec (nodeOrder N m) Ag R μ x (Sum.inr k)
    rw [hcx, matA_inr] at this
    simpa [nodeOrder] using this
  have sw : ∀ z : Fin N × Fin (m + 1) → ℂ, ∑ k, w k * ∑ i, ‖z (k, i)‖ ^ 2 =
      ∑ i, ∑ k, w k * ‖z (k, i)‖ ^ 2 := by
    intro z; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have A1 : ‖c‖ ^ 2 * ∑ k, w k * ∑ i, ‖x (k, i)‖ ^ 2 ≤ t * ∑ k, w k * ∑ i, ‖y (k, i)‖ ^ 2 := by
    rw [sw, sw, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : ‖c‖ ^ 2 * ∑ k, w k * ‖x (k, i)‖ ^ 2 = ∑ k, w k * ‖c * x (k, i)‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul]; ring
    rw [e1]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp_rw [C2]
      have : 0 ≤ ∑ k, w k * ‖y (k, Fin.last m)‖ ^ 2 :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (by positivity)
      nlinarith
    · simp_rw [C1]
      exact avg_bound Ag h w hw t hwA (fun l => y (l, j.castSucc))
  have pos : 0 < ∑ k, w k * ∑ i, ‖x (k, i)‖ ^ 2 := by
    obtain ⟨⟨k, i⟩, hki⟩ := Function.ne_iff.1 hx
    refine Finset.sum_pos' (fun k _ => mul_nonneg (hw k).le (by positivity))
      ⟨k, Finset.mem_univ _, mul_pos (hw k) ?_⟩
    exact Finset.sum_pos' (fun i _ => by positivity)
      ⟨i, Finset.mem_univ _, by have := norm_pos_iff.2 hki; positivity⟩
  have : ‖c‖ ^ 2 * ∑ k, w k * ∑ i, ‖x (k, i)‖ ^ 2 ≤ (t * q) * ∑ k, w k * ∑ i, ‖x (k, i)‖ ^ 2 := by
    calc _ ≤ _ := A1
      _ ≤ t * (q * _) := mul_le_mul_of_nonneg_left B1 (by linarith)
      _ = _ := by ring
  exact le_of_mul_le_mul_right this pos

theorem second (N m : ℕ) (hN : 1 ≤ N)
    (R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hR : ∀ k, (R k).PosDef) (μ : ℝ) :
    (∀ Ag : Matrix (Fin N) (Fin N) ℝ, IsRightStochastic Ag →
      spectralRadius ℂ (matC (nodeOrder N m) Ag R μ) < 1) ↔
    0 < μ ∧ ∀ k i, μ * (hR k).isHermitian.eigenvalues i < 2 := by
  constructor
  · intro h
    have h1 := h 1 ⟨fun k l => by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      fun k => by simp [Matrix.one_apply]⟩
    have hA : matC (nodeOrder N m) 1 R μ = matB R μ := by
      have : matA m (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
        rw [matA, Matrix.map_one _ (by simp) (by simp), Matrix.one_kronecker_one, fromBlocks_one]
      rw [matC, this]; simp
    rw [hA] at h1
    have key : ∀ k i, |1 - μ * (hR k).isHermitian.eigenvalues i| < 1 := by
      intro k i
      set H := (hR k).isHermitian
      have hmem : ((1 - μ * H.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (matB R μ) := by
        rw [mem_spec_iff]
        refine ⟨fun p => if p.1 = k then H.eigenvectorBasis i p.2 else 0, ?_, ?_⟩
        · intro h0
          have : H.eigenvectorBasis i = 0 := by
            ext j; simpa using congrFun h0 (k, j)
          have h2 := H.eigenvectorBasis.orthonormal.1 i
          rw [this] at h2; simp at h2
        · ext ⟨l, j⟩
          rw [matB_mulVec]
          by_cases hl : l = k
          · subst hl
            have h3 := congrFun (H.mulVec_eigenvectorBasis i) j
            simp only [if_true, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply]
            rw [h3]
            simp
            ring
          · simp [hl, mulVec, dotProduct]
      have h4 := lt_of_le_of_lt
        (le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (matB R μ)) => (‖k‖₊ : ENNReal)) _ hmem) h1
      have h5 : ‖((1 - μ * H.eigenvalues i : ℝ) : ℂ)‖₊ < 1 := by exact_mod_cast h4
      have h6 : ‖((1 - μ * H.eigenvalues i : ℝ) : ℂ)‖ < 1 := by exact_mod_cast h5
      rwa [Complex.norm_real, Real.norm_eq_abs] at h6
    refine ⟨?_, fun k i => ?_⟩
    · have := (abs_lt.1 (key ⟨0, hN⟩ 0)).2
      have hp := (hR ⟨0, hN⟩).eigenvalues_pos 0
      by_contra hμ
      push Not at hμ
      nlinarith
    · linarith [(abs_lt.1 (key k i)).1]
  · rintro ⟨hμ, hlt⟩ Ag hAg
    have hq1 : ∀ k i, (1 - μ * (hR k).isHermitian.eigenvalues i) ^ 2 < 1 := by
      intro k i
      have hp := mul_pos hμ ((hR k).eigenvalues_pos i)
      have := hlt k i
      nlinarith
    have : Nonempty (Fin N × Fin (m + 1)) := ⟨(⟨0, hN⟩, 0)⟩
    obtain ⟨⟨k0, i0⟩, hmax⟩ := Finite.exists_max
      (fun p : Fin N × Fin (m + 1) => (1 - μ * (hR p.1).isHermitian.eigenvalues p.2) ^ 2)
    set q := (1 - μ * (hR k0).isHermitian.eigenvalues i0) ^ 2 with hq
    have q0 : 0 ≤ q := sq_nonneg _
    have q1 : q < 1 := hq1 k0 i0
    have hb : ∀ c ∈ spectrum ℂ (matC (nodeOrder N m) Ag R μ), ‖c‖ ≤ √((1 + (1 - q)) * q) := by
      intro c hc
      exact Real.le_sqrt_of_sq_le (upper R (fun k => (hR k).isHermitian) μ q q0
        (fun k i => hmax (k, i)) Ag hAg _ (by linarith) c hc)
    have hs : √((1 + (1 - q)) * q) < 1 := by
      rw [Real.sqrt_lt' one_pos]; nlinarith [sq_pos_of_pos (sub_pos.2 q1)]
    refine lt_of_le_of_lt (b := ENNReal.ofReal √((1 + (1 - q)) * q)) ?_ (by simpa using hs)
    refine iSup₂_le fun c hc => ?_
    rw [← enorm_eq_nnnorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb c hc)

theorem first (N m : ℕ) (hN : 2 ≤ N) (hm : 1 ≤ m) :
      ∃ Ag : Matrix (Fin N) (Fin N) ℝ, IsRightStochastic Ag ∧ (∀ k l, 0 < Ag k l) ∧
        ∃ R : Fin N → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ k, (R k).PosDef) ∧
          ∀ μ : ℝ, 0 < μ → 1 < spectralRadius ℂ (matC (printedOrder N m) Ag R μ) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  set e := printedOrder (n + 2) (m + 1) with he
  have e0 : e (Sum.inl (0, 0)) = (0, 0) := by
    rw [he, printedOrder]
    simp only [Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]
    ext; simp [finProdFinEquiv]
  have e1 : e (Sum.inl (1, 0)) = (0, Fin.last (m + 1)) := by
    rw [he, printedOrder]
    simp only [Equiv.trans_apply]
    rw [Equiv.symm_apply_eq]
    ext; simp [finProdFinEquiv]
  let π : Fin (n + 2) → ℝ := fun l => if l = 0 then 15 / 16 else 1 / (16 * (n + 1))
  have hn : (0 : ℝ) < n + 1 := by positivity
  have π0 : π 0 = 15 / 16 := by simp [π]
  have π1 : π 1 ≤ 1 / 16 := by
    simp only [π, one_ne_zero, if_false]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have πpos : ∀ l, 0 < π l := by intro l; simp only [π]; split_ifs <;> positivity
  have πsum : ∑ l, π l = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [π, Fin.succ_ne_zero, if_true, if_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; norm_num
  let u : Fin (m + 1 + 1) → ℂ := fun i => if i = 0 then 1 else if i = Fin.last (m + 1) then -3 else 0
  let R : Fin (n + 2) → Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ :=
    fun k => if k = 0 then 1 + vecMulVec u (star u) else 1
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun _ l => π l
  refine ⟨P, ⟨fun _ l => (πpos l).le, fun _ => πsum⟩, fun _ l => πpos l, R,
    fun k => ?_, fun μ hμ => ?_⟩
  · simp only [R]; split_ifs
    · exact PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star u)
    · exact PosDef.one
  let v : (Fin (n + 2) × Fin (m + 1)) ⊕ Fin (n + 2) → ℂ :=
    Sum.elim (fun p => if p.2 = 0 then 1 else 0) (fun _ => 0)
  let d : (Fin (n + 2) × Fin (m + 1)) ⊕ Fin (n + 2) → ℂ :=
    fun s => (if s = Sum.inl (0, 0) then 1 else 0) - 3 * (if s = Sum.inl (1, 0) then 1 else 0)
  let x : Fin (n + 2) × Fin (m + 1 + 1) → ℂ := fun p => v (e.symm p)
  have hx0 : x (0, 0) = 1 := by simp [x, ← e0, v]
  have hx1 : x (0, Fin.last (m + 1)) = 1 := by simp [x, ← e1, v]
  have hlast : (Fin.last (m + 1)) ≠ 0 := Fin.last_pos.ne'
  have hu : star u ⬝ᵥ (fun j => x (0, j)) = -2 := by
    have : ∀ j, star u j * x (0, j) = (if j = 0 then 1 else 0) +
        (if j = Fin.last (m + 1) then -3 else 0) := by
      intro j
      simp only [Pi.star_apply, u]
      by_cases h0 : j = 0
      · subst h0; simp [hx0, hlast.symm]
      · by_cases h1 : j = Fin.last (m + 1)
        · subst h1; simp [hx1, hlast]
        · simp [h0, h1]
    simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    norm_num
  have hB : ∀ s, (matB R μ *ᵥ x) (e s) = (1 - μ) * v s + 2 * μ * d s := by
    intro s
    obtain ⟨⟨k, i⟩, hs⟩ : ∃ p, e s = p := ⟨_, rfl⟩
    have hvs : x (k, i) = v s := by simp [x, ← hs]
    have hds : d s = if k = 0 then u i else 0 := by
      have a0 : s = Sum.inl (0, 0) ↔ k = 0 ∧ i = 0 := by
        rw [← e.injective.eq_iff, e0, hs, Prod.mk.injEq]
      have a1 : s = Sum.inl (1, 0) ↔ k = 0 ∧ i = Fin.last (m + 1) := by
        rw [← e.injective.eq_iff, e1, hs, Prod.mk.injEq]
      simp only [d, a0, a1, u]
      by_cases hk : k = 0
      · by_cases h0 : i = 0
        · subst h0; simp [hk, hlast.symm]
        · by_cases h1 : i = Fin.last (m + 1) <;> simp [hk, h0, h1]
      · simp [hk]
    rw [hs, matB_mulVec, hds, ← hvs]
    by_cases hk : k = 0
    · subst hk
      simp only [R, if_true, sub_mulVec, smul_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, hu,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp
      ring
    · simp only [R, hk, if_false, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  let r : ℝ := 1 + μ * (2 * π 0 - 6 * π 1 - 1)
  have hr : 1 < r := by
    have : 0 < 2 * π 0 - 6 * π 1 - 1 := by rw [π0]; linarith
    have := mul_pos hμ this
    simp only [r]; linarith
  have hmem : (r : ℂ) ∈ spectrum ℂ (matC e P R μ) := by
    rw [mem_spec_iff]
    refine ⟨x, fun h0 => by have := congrFun h0 (0, 0); rw [hx0] at this; simp at this, ?_⟩
    ext p
    obtain ⟨s, rfl⟩ := e.surjective p
    rw [matC_mulVec]
    have hxs : (((r : ℂ) • x) (e s)) = r * v s := by simp [x]
    rw [hxs]
    simp_rw [hB]
    rcases s with ⟨k, j⟩ | k
    · rw [matA_inl]
      by_cases hj : j = 0
      · subst hj
        change ∑ l, (π l : ℂ) * _ = _
        have hsum : ∑ l, (π l : ℂ) = 1 := by exact_mod_cast πsum
        simp only [v, d, Sum.elim_inl, if_true, Sum.inl.injEq, Prod.mk.injEq, and_true, mul_one]
        have : ∀ l : Fin (n + 2), (π l : ℂ) * ((1 - μ) + 2 * μ * ((if l = 0 then 1 else 0) -
            3 * (if l = 1 then 1 else 0))) = (1 - (μ : ℂ)) * (π l : ℂ) + (if l = 0 then 2 * (μ : ℂ) * (π l : ℂ) else (0 : ℂ)) -
              (if l = 1 then 6 * (μ : ℂ) * (π l : ℂ) else (0 : ℂ)) := by
          intro l; split_ifs <;> ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        simp [r]
        ring
      · simp [v, d, hj]
    · rw [matA_inr]; simp [v, d]
  refine lt_of_lt_of_le ?_
    (le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ _) => (‖k‖₊ : ENNReal)) _ hmem)
  have : 1 < ‖(r : ℂ)‖₊ := by
    have h : 1 < ‖(r : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hr
    exact_mod_cast h
  exact_mod_cast this

end OMA.P_mo_231678_c2

theorem OMA.solution : type_of% @OMA.S_mo_231678_c2.main :=
  ⟨OMA.P_mo_231678_c2.first, fun N m hN R hR μ => OMA.P_mo_231678_c2.second N m hN R hR μ⟩
