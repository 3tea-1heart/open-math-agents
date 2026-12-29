import OMAStatements.S_mo_323612_c2

namespace OMA.P_mo_323612_c2

open Matrix OMA.S_mo_323612_c2

theorem eig_iff {K m : Type} [Field K] [Fintype m] [DecidableEq m] (A : Matrix m m K) (μ : K) :
    μ ∈ spectrum K A ↔ ∃ v : m → K, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.algebraMap_eq_diagonal, eq_comm]
  have : (diagonal (algebraMap K (m → K) μ)) *ᵥ v = μ • v := by
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [this]

section
variable {n : Type} [Fintype n] [DecidableEq n]

theorem map_mulVec_eq (D : Matrix n n ℝ) (x : n → ℂ) (i : n) :
    ((D.map (fun r : ℝ => (r : ℂ))) *ᵥ x) i =
      ⟨(D *ᵥ fun j => (x j).re) i, (D *ᵥ fun j => (x j).im) i⟩ := by
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct]

/-- Real form of the eigenvalue equation. -/
def Pair (D L : Matrix n n ℝ) (μ : ℂ) (u w : n → ℝ) : Prop :=
  (∀ i, (μ.re ^ 2 - μ.im ^ 2) * u i - 2 * μ.re * μ.im * w i - μ.re * (D *ᵥ u) i
      + μ.im * (D *ᵥ w) i + (L *ᵥ u) i = 0) ∧
  (∀ i, 2 * μ.re * μ.im * u i + (μ.re ^ 2 - μ.im ^ 2) * w i - μ.re * (D *ᵥ w) i
      - μ.im * (D *ᵥ u) i + (L *ᵥ w) i = 0)

theorem blockA_mulVec (D L : Matrix n n ℝ) (z : n ⊕ n → ℂ) :
    blockA D L *ᵥ z = Sum.elim
      ((D.map (fun r : ℝ => (r : ℂ))) *ᵥ (z ∘ Sum.inl) - z ∘ Sum.inr)
      ((L.map (fun r : ℝ => (r : ℂ))) *ᵥ (z ∘ Sum.inl)) := by
  have h1 : ((-1 : Matrix n n ℝ).map (fun r : ℝ => (r : ℂ))) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have h0 : ((0 : Matrix n n ℝ).map (fun r : ℝ => (r : ℂ))) = 0 := by
    ext i j
    simp
  rw [blockA, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec, h1, h0]
  simp [sub_eq_add_neg, Matrix.neg_mulVec]

theorem pair_iff (D L : Matrix n n ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (blockA D L) ↔ ∃ u w : n → ℝ, (u ≠ 0 ∨ w ≠ 0) ∧ Pair D L μ u w := by
  rw [eig_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    rw [blockA_mulVec] at h
    have e1 := fun i => congrFun h (Sum.inl i)
    have e2 := fun i => congrFun h (Sum.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, map_mulVec_eq, Function.comp,
      Pi.smul_apply, smul_eq_mul, Complex.ext_iff, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im] at e1 e2
    refine ⟨fun j => (z (Sum.inl j)).re, fun j => (z (Sum.inl j)).im, ?_, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      apply hz
      have hx : ∀ i, (z (Sum.inl i)).re = 0 := fun i => congrFun hc.1 i
      have hy : ∀ i, (z (Sum.inl i)).im = 0 := fun i => congrFun hc.2 i
      have a1 : (fun j => (z (Sum.inl j)).re) = 0 := hc.1
      have a2 : (fun j => (z (Sum.inl j)).im) = 0 := hc.2
      funext k
      rcases k with i | i
      · exact Complex.ext (hx i) (hy i)
      · have := e1 i
        rw [a1, a2, hx, hy] at this
        simp at this
        exact Complex.ext this.1 this.2
    · intro i
      linear_combination (e2 i).1 - μ.re * (e1 i).1 + μ.im * (e1 i).2
    · intro i
      linear_combination (e2 i).2 - μ.re * (e1 i).2 - μ.im * (e1 i).1
  · rintro ⟨u, w, hne, h1, h2⟩
    refine ⟨Sum.elim (fun i => ⟨u i, w i⟩)
      (fun i => ⟨(D *ᵥ u) i - (μ.re * u i - μ.im * w i),
        (D *ᵥ w) i - (μ.re * w i + μ.im * u i)⟩), ?_, ?_⟩
    · intro h0
      rcases hne with h | h
      · apply h
        funext i
        exact congrArg Complex.re (congrFun h0 (Sum.inl i))
      · apply h
        funext i
        exact congrArg Complex.im (congrFun h0 (Sum.inl i))
    · rw [blockA_mulVec]
      funext k
      rcases k with i | i
      · simp only [Sum.elim_inl, Pi.sub_apply, map_mulVec_eq, Function.comp, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul]
        apply Complex.ext <;> simp
      · simp only [Sum.elim_inl, map_mulVec_eq, Function.comp, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul]
        apply Complex.ext
        · simp only [Complex.mul_re]
          linear_combination h1 i
        · simp only [Complex.mul_im]
          linear_combination h2 i

theorem symm_dot {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

/-- Pairing with the eigenvector. -/
theorem pair_quad {D L : Matrix n n ℝ} (hD : D.IsSymm) (hL : L.IsSymm) {μ : ℂ} {u w : n → ℝ}
    (h : Pair D L μ u w) :
    (μ.re ^ 2 - μ.im ^ 2) * (u ⬝ᵥ u + w ⬝ᵥ w) - μ.re * (u ⬝ᵥ D *ᵥ u + w ⬝ᵥ D *ᵥ w)
      + (u ⬝ᵥ L *ᵥ u + w ⬝ᵥ L *ᵥ w) = 0 ∧
    μ.im * (2 * μ.re * (u ⬝ᵥ u + w ⬝ᵥ w) - (u ⬝ᵥ D *ᵥ u + w ⬝ᵥ D *ᵥ w)) = 0 := by
  obtain ⟨h1, h2⟩ := h
  have v1 : (μ.re ^ 2 - μ.im ^ 2) • u - (2 * μ.re * μ.im) • w - μ.re • (D *ᵥ u)
      + μ.im • (D *ᵥ w) + L *ᵥ u = 0 := by
    funext i; simpa using h1 i
  have v2 : (2 * μ.re * μ.im) • u + (μ.re ^ 2 - μ.im ^ 2) • w - μ.re • (D *ᵥ w)
      - μ.im • (D *ᵥ u) + L *ᵥ w = 0 := by
    funext i; simpa using h2 i
  have a1 := congrArg (fun x => u ⬝ᵥ x) v1
  have a2 := congrArg (fun x => w ⬝ᵥ x) v2
  have b1 := congrArg (fun x => w ⬝ᵥ x) v1
  have b2 := congrArg (fun x => u ⬝ᵥ x) v2
  simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_zero]
    at a1 a2 b1 b2
  have c := dotProduct_comm u w
  have d := symm_dot hD u w
  have l := symm_dot hL u w
  constructor
  · linear_combination a1 + a2 - 2 * μ.re * μ.im * c * (-1) - μ.im * d
  · linear_combination b2 - b1 - (μ.re ^ 2 - μ.im ^ 2) * c + μ.re * d - l

theorem dot_nonneg (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dot_pos {x : n → ℝ} (h : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_nonneg x) fun e => h (dotProduct_self_eq_zero.1 e.symm)

theorem psd_nonneg {D : Matrix n n ℝ} (hD : D.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ D *ᵥ x := by
  simpa using hD.dotProduct_mulVec_nonneg x

theorem psd_ker {D : Matrix n n ℝ} (hD : D.PosSemidef) {x : n → ℝ} (h : x ⬝ᵥ D *ᵥ x = 0) :
    D *ᵥ x = 0 := (hD.dotProduct_mulVec_zero_iff x).1 (by simpa using h)

theorem symm_herm {L : Matrix n n ℝ} (hL : L.IsSymm) : L.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hL

theorem herm_symm {L : Matrix n n ℝ} (hL : L.IsHermitian) : L.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hL; exact hL

theorem lam_least [Nonempty n] {L : Matrix n n ℝ} (hL : L.IsSymm) :
    IsLeast (spectrum ℝ L) (lamMin L) := by
  have hf := Matrix.finite_spectrum L
  have hne : (spectrum ℝ L).Nonempty := by
    rw [(symm_herm hL).spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  exact ⟨hne.csInf_mem hf, fun x hx => csInf_le hf.bddBelow hx⟩

theorem min_least [Nonempty n] (D L : Matrix n n ℝ) :
    IsLeast (Complex.re '' spectrum ℂ (blockA D L)) (minRe D L) := by
  have hf := (Matrix.finite_spectrum (blockA D L)).image Complex.re
  have hne : (Complex.re '' spectrum ℂ (blockA D L)).Nonempty :=
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (blockA D L)).image _
  exact ⟨hne.csInf_mem hf, fun x hx => csInf_le hf.bddBelow hx⟩

/-- A symmetric matrix is bounded below by any lower bound of its spectrum. -/
theorem lower_bound {L : Matrix n n ℝ} (hL : L.IsSymm) {t : ℝ}
    (ht : ∀ s ∈ spectrum ℝ L, t ≤ s) (x : n → ℝ) : t * (x ⬝ᵥ x) ≤ x ⬝ᵥ L *ᵥ x := by
  have hs : (L - t • (1 : Matrix n n ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hL.eq]
  have hp : (L - t • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [(symm_herm hs).posSemidef_iff_eigenvalues_nonneg]
    intro i
    have hm := (symm_herm hs).eigenvalues_mem_spectrum_real i
    obtain ⟨v, hv, he⟩ := (eig_iff _ _).1 hm
    have : t ≤ (symm_herm hs).eigenvalues i + t := by
      apply ht
      rw [eig_iff]
      refine ⟨v, hv, ?_⟩
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at he
      rw [he, add_smul]
    simpa using this
  have := psd_nonneg hp x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- The quadratic form of the pencil. -/
def q (D L : Matrix n n ℝ) (t : ℝ) (x : n → ℝ) : ℝ :=
  t ^ 2 * (x ⬝ᵥ x) - t * (x ⬝ᵥ D *ᵥ x) + x ⬝ᵥ L *ᵥ x

theorem exists_real_eig {D L : Matrix n n ℝ} (hD : D.IsSymm) (hL : L.IsSymm) {s t : ℝ}
    (hs : ∀ x, x ⬝ᵥ x = 1 → 0 ≤ q D L s x) (ht : ∃ x, x ⬝ᵥ x = 1 ∧ q D L t x ≤ 0) :
    ∃ r ∈ Set.uIcc s t, (r : ℂ) ∈ spectrum ℂ (blockA D L) ∧
      ∀ x, x ⬝ᵥ x = 1 → 0 ≤ q D L r x := by
  set K : Set (n → ℝ) := {x | x ⬝ᵥ x = 1} with hK
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : n → ℝ)) (r := 1)).subset fun x hx => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : x i * x i ≤ x ⬝ᵥ x :=
        Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      have hx' : x ⬝ᵥ x = 1 := hx
      rw [hx'] at h1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
  have hqc : Continuous (fun p : ℝ × (n → ℝ) => q D L p.1 p.2) := by
    unfold q dotProduct Matrix.mulVec dotProduct
    fun_prop
  have hcont : Continuous fun t => sInf (q D L t '' K) := hKc.continuous_sInf hqc
  obtain ⟨x0, hx0, hx0'⟩ := ht
  have hKne : K.Nonempty := ⟨x0, hx0⟩
  have hatt : ∀ r, ∃ x ∈ K, sInf (q D L r '' K) = q D L r x ∧ ∀ y ∈ K, q D L r x ≤ q D L r y := by
    intro r
    exact hKc.exists_sInf_image_eq_and_le hKne
      (hqc.comp (Continuous.prodMk_right r)).continuousOn
  have h1 : 0 ≤ sInf (q D L s '' K) := by
    obtain ⟨x, hx, e, _⟩ := hatt s
    rw [e]; exact hs x hx
  have h2 : sInf (q D L t '' K) ≤ 0 := by
    obtain ⟨x, hx, e, h⟩ := hatt t
    rw [e]; exact (h x0 hx0).trans hx0'
  have h3 := intermediate_value_uIcc (a := s) (b := t) hcont.continuousOn
  obtain ⟨r, hr, hr0⟩ := h3 (Set.mem_uIcc.2 (Or.inr ⟨h2, h1⟩) : (0 : ℝ) ∈ _)
  obtain ⟨x, hx, e, hmin⟩ := hatt r
  have hr0' : sInf (q D L r '' K) = 0 := hr0
  rw [hr0'] at e
  refine ⟨r, hr, ?_, fun y hy => e.le.trans (hmin y hy)⟩
  -- the matrix of the pencil at `r`
  set M : Matrix n n ℝ := r ^ 2 • (1 : Matrix n n ℝ) - r • D + L with hM
  have hMv : ∀ y, M *ᵥ y = r ^ 2 • y - r • (D *ᵥ y) + L *ᵥ y := by
    intro y
    rw [hM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hMq : ∀ y, y ⬝ᵥ M *ᵥ y = q D L r y := by
    intro y
    rw [hMv, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    simp [q]
  have hMs : M.IsSymm := by
    rw [hM, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, hL.eq, hD.eq]
  have hMp : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symm_herm hMs) fun y => ?_
    rw [star_trivial]
    by_cases hy : y = 0
    · simp [hy]
    · have hp := dot_pos hy
      set c := Real.sqrt (y ⬝ᵥ y) with hc
      have hcp : 0 < c := Real.sqrt_pos.2 hp
      have hc2 : c * c = y ⬝ᵥ y := Real.mul_self_sqrt hp.le
      have hz : (c⁻¹ • y) ∈ K := by
        change (c⁻¹ • y) ⬝ᵥ (c⁻¹ • y) = 1
        rw [dotProduct_smul, smul_dotProduct, ← hc2]
        simp only [smul_eq_mul]
        field_simp
      have h := hmin _ hz
      rw [← e, ← hMq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct] at h
      simp only [smul_eq_mul] at h
      have h4 : y ⬝ᵥ M *ᵥ y = c * c * (c⁻¹ * (c⁻¹ * (y ⬝ᵥ M *ᵥ y))) := by field_simp
      rw [h4]
      positivity
  have hker := psd_ker hMp ((hMq x).trans e.symm)
  rw [pair_iff]
  refine ⟨x, 0, Or.inl ?_, ?_, ?_⟩
  · rintro rfl
    have : (0 : n → ℝ) ⬝ᵥ 0 = 1 := hx
    simp at this
  · intro i
    have := congrFun hker i
    rw [hMv] at this
    simp at this
    simpa using this
  · intro i
    simp

theorem trace_cap [Nonempty n] (D L : Matrix n n ℝ) :
    2 * (Fintype.card n : ℝ) * minRe D L ≤ D.trace := by
  have h := Matrix.trace_eq_sum_roots_charpoly (blockA D L)
  have ht : (blockA D L).trace = ((D.trace : ℝ) : ℂ) := by
    simp [blockA, Matrix.trace, Fintype.sum_sum_type]
  have hcard : (blockA D L).charpoly.roots.card = 2 * Fintype.card n := by
    rw [← (IsAlgClosed.splits (blockA D L).charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum]
    ring
  have hre : D.trace = ((blockA D L).charpoly.roots.map Complex.re).sum := by
    have := congrArg Complex.re (ht.symm.trans h)
    rw [Complex.ofReal_re] at this
    rw [this]
    exact map_multiset_sum Complex.reAddGroupHom _
  rw [hre]
  have := Multiset.card_nsmul_le_sum (s := (blockA D L).charpoly.roots.map Complex.re)
    (a := minRe D L) (by
      intro x hx
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.1 hx
      apply (min_least D L).2
      refine ⟨μ, ?_, rfl⟩
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact Polynomial.isRoot_of_mem_roots hμ)
  rw [Multiset.card_map, hcard, nsmul_eq_mul] at this
  push_cast at this
  exact this

theorem general [Nonempty n] (D L : Matrix n n ℝ) (hDp : D.PosSemidef) (hL : L.IsSymm) :
    IsLeast (spectrum ℝ L) (lamMin L) ∧
    IsLeast (Complex.re '' spectrum ℂ (blockA D L)) (minRe D L) ∧
    (minRe D L < 0 ↔ lamMin L < 0) ∧
    (lamMin L = 0 → minRe D L = 0) ∧
    (0 < minRe D L ↔
      0 < lamMin L ∧ ¬ ∃ (v : n → ℝ) (κ : ℝ), v ≠ 0 ∧ L *ᵥ v = κ • v ∧ D *ᵥ v = 0) ∧
    2 * (Fintype.card n : ℝ) * minRe D L ≤ D.trace ∧
    (∀ v : n → ℝ, v ⬝ᵥ v = 1 → L *ᵥ v = lamMin L • v → 0 ≤ lamMin L →
      4 * lamMin L ≤ (v ⬝ᵥ D *ᵥ v) ^ 2 →
        minRe D L * (v ⬝ᵥ D *ᵥ v) ≤ 2 * lamMin L) ∧
    (∀ a b : ℝ, 0 < a →
      (∀ x : n → ℝ, a * (x ⬝ᵥ x) ≤ x ⬝ᵥ D *ᵥ x ∧ x ⬝ᵥ D *ᵥ x ≤ b * (x ⬝ᵥ x)) →
      0 ≤ lamMin L → min (a / 2) (lamMin L / b) ≤ minRe D L) := by
  have hD : D.IsSymm := herm_symm hDp.isHermitian
  have hl := lam_least hL
  have hm := min_least D L
  set lam := lamMin L with hlam
  set m := minRe D L with hmdef
  have hlow : ∀ x : n → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ L *ᵥ x := lower_bound hL fun s hs => hl.2 hs
  obtain ⟨μ, hμ, hμm⟩ := hm.1
  obtain ⟨u, w, hne, hP⟩ := (pair_iff D L μ).1 hμ
  obtain ⟨q1, q2⟩ := pair_quad hD hL hP
  rw [hμm] at q1 q2
  have hN : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
    rcases hne with h | h
    · linarith [dot_pos h, dot_nonneg w]
    · linarith [dot_pos h, dot_nonneg u]
  have hd : 0 ≤ u ⬝ᵥ D *ᵥ u + w ⬝ᵥ D *ᵥ w := add_nonneg (psd_nonneg hDp u) (psd_nonneg hDp w)
  have hlN : lam * (u ⬝ᵥ u + w ⬝ᵥ w) ≤ u ⬝ᵥ L *ᵥ u + w ⬝ᵥ L *ᵥ w := by
    linarith [hlow u, hlow w]
  obtain ⟨v0, hv0, hv0e⟩ := (eig_iff L lam).1 hl.1
  -- a unit eigenvector for `lam`
  obtain ⟨e, he1, heL⟩ : ∃ e : n → ℝ, e ⬝ᵥ e = 1 ∧ L *ᵥ e = lam • e := by
    have hp := dot_pos hv0
    set c := Real.sqrt (v0 ⬝ᵥ v0) with hc
    have hcp : 0 < c := Real.sqrt_pos.2 hp
    have hc2 : c * c = v0 ⬝ᵥ v0 := Real.mul_self_sqrt hp.le
    refine ⟨c⁻¹ • v0, ?_, ?_⟩
    · rw [dotProduct_smul, smul_dotProduct, ← hc2]
      simp only [smul_eq_mul]
      field_simp
    · rw [Matrix.mulVec_smul, hv0e, smul_comm]
  have hnn : 0 ≤ lam → 0 ≤ m := by
    intro h
    by_contra hc
    push Not at hc
    have hlN0 := mul_nonneg h hN.le
    rcases mul_eq_zero.1 q2 with h0 | h0
    · rw [h0] at q1
      nlinarith [mul_pos (mul_pos_of_neg_of_neg hc hc) hN, mul_nonneg (neg_nonneg.2 hc.le) hd]
    · nlinarith [mul_pos (neg_pos.2 hc) hN]
  have hneg : lam < 0 → m < 0 := by
    intro h
    have hT : Real.sqrt (-lam) ^ 2 = -lam := Real.sq_sqrt (by linarith)
    obtain ⟨r, hr, hrs, hrq⟩ := exists_real_eig (D := D) (L := L) (s := -Real.sqrt (-lam)) (t := 0)
      hD hL (by
        intro x hx
        have h1 := hlow x
        have h2 := psd_nonneg hDp x
        have h3 := mul_nonneg (Real.sqrt_nonneg (-lam)) h2
        unfold q
        rw [hx] at h1 ⊢
        nlinarith)
      ⟨e, he1, by
        unfold q
        rw [heL, dotProduct_smul, he1]
        simp only [smul_eq_mul]
        linarith⟩
    rw [Set.uIcc_of_le (by linarith [Real.sqrt_nonneg (-lam)])] at hr
    have hmr : m ≤ r := hm.2 ⟨_, hrs, Complex.ofReal_re r⟩
    rcases lt_or_eq_of_le hr.2 with h0 | h0
    · linarith
    · exfalso
      have h1 := hrq e he1
      rw [h0] at h1
      unfold q at h1
      rw [heL, dotProduct_smul, he1] at h1
      simp only [smul_eq_mul] at h1
      linarith
  have hzero : lam = 0 → m = 0 := by
    intro h
    refine le_antisymm ?_ (hnn h.ge)
    obtain ⟨r, hr, hrs, -⟩ := exists_real_eig (D := D) (L := L) (s := 0) (t := 0)
      hD hL (by
        intro x hx
        have h1 := hlow x
        rw [h] at h1
        unfold q
        linarith)
      ⟨e, he1, by
        unfold q
        rw [heL, dotProduct_smul, h]
        simp⟩
    rw [Set.uIcc_self, Set.mem_singleton_iff] at hr
    have hmr : m ≤ r := hm.2 ⟨_, hrs, Complex.ofReal_re r⟩
    rwa [hr] at hmr
  refine ⟨hl, hm, ⟨fun h => ?_, hneg⟩, hzero, ⟨fun h => ?_, ?_⟩, trace_cap D L, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    linarith [hnn hc]
  · have hlp : 0 < lam := by
      by_contra hc
      push Not at hc
      rcases lt_or_eq_of_le hc with h0 | h0
      · linarith [hneg h0]
      · linarith [hzero h0]
    refine ⟨hlp, ?_⟩
    rintro ⟨v, κ, hv, hvL, hvD⟩
    have hvp := dot_pos hv
    have hκ : 0 < κ := by
      have h1 := hlow v
      rw [hvL, dotProduct_smul, smul_eq_mul] at h1
      exact lt_of_lt_of_le hlp (le_of_mul_le_mul_right h1 hvp)
    have hs : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    have hmem : (⟨0, Real.sqrt κ⟩ : ℂ) ∈ spectrum ℂ (blockA D L) := by
      rw [pair_iff]
      refine ⟨v, 0, Or.inl hv, ?_, ?_⟩
      · intro i
        rw [hvL, hvD]
        simp [hs]
      · intro i
        rw [hvD]
        simp
    have := hm.2 ⟨_, hmem, rfl⟩
    simp only at this
    linarith
  · rintro ⟨hlp, hno⟩
    refine lt_of_le_of_ne (hnn hlp.le) fun h0 => ?_
    rw [← h0] at q1 q2
    have hLp := lt_of_lt_of_le (mul_pos hlp hN) hlN
    have him : μ.im ≠ 0 := by
      intro h1
      rw [h1] at q1
      linarith
    have hd0 : u ⬝ᵥ D *ᵥ u + w ⬝ᵥ D *ᵥ w = 0 := by
      have := (mul_eq_zero.1 q2).resolve_left him
      linarith
    have hu : D *ᵥ u = 0 := psd_ker hDp (by linarith [psd_nonneg hDp u, psd_nonneg hDp w])
    have hw : D *ᵥ w = 0 := psd_ker hDp (by linarith [psd_nonneg hDp u, psd_nonneg hDp w])
    obtain ⟨p1, p2⟩ := hP
    have hre : μ.re = 0 := hμm.trans h0.symm
    rw [hre] at p1 p2
    apply hno
    rcases hne with h | h
    · refine ⟨u, μ.im ^ 2, h, ?_, hu⟩
      funext i
      have := p1 i
      rw [hu, hw] at this
      simp at this
      simp
      linarith
    · refine ⟨w, μ.im ^ 2, h, ?_, hw⟩
      funext i
      have := p2 i
      rw [hu, hw] at this
      simp at this
      simp
      linarith
  · intro v hv hvL hlp hle
    set d := v ⬝ᵥ D *ᵥ v with hddef
    have hd0 : 0 ≤ d := psd_nonneg hDp v
    rcases hd0.lt_or_eq with hdp | hdz
    · have ht0 : 0 ≤ 2 * lam / d := by positivity
      obtain ⟨r, hr, hrs, -⟩ := exists_real_eig (D := D) (L := L) (s := 0) (t := 2 * lam / d)
        hD hL (by
          intro x hx
          have h1 := hlow x
          rw [hx] at h1
          unfold q
          linarith)
        ⟨v, hv, by
          unfold q
          rw [hvL, dotProduct_smul, hv, ← hddef]
          simp only [smul_eq_mul]
          have h1 : (2 * lam / d) ^ 2 * 1 - 2 * lam / d * d + lam * 1
              = lam * (4 * lam - d ^ 2) / d ^ 2 := by
            field_simp
            ring
          rw [h1]
          apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg d)
          exact mul_nonpos_of_nonneg_of_nonpos hlp (by linarith)⟩
      rw [Set.uIcc_of_le ht0] at hr
      have hmr : m ≤ r := hm.2 ⟨_, hrs, Complex.ofReal_re r⟩
      exact (le_div_iff₀ hdp).1 (hmr.trans hr.2)
    · rw [← hdz]
      linarith
  · intro a b ha hab hlp
    have h1 := hab u
    have h2 := hab w
    have hm0 := hnn hlp
    have hb : 0 < b := by
      have h3 := hab e
      rw [he1] at h3
      linarith
    rcases mul_eq_zero.1 q2 with h0 | h0
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ hb]
      rw [h0] at q1
      have h3 : m * (u ⬝ᵥ D *ᵥ u + w ⬝ᵥ D *ᵥ w) ≤ m * (b * (u ⬝ᵥ u + w ⬝ᵥ w)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      have h4 := mul_nonneg (sq_nonneg m) hN.le
      refine le_of_mul_le_mul_right ?_ hN
      nlinarith
    · refine (min_le_left _ _).trans ?_
      refine le_of_mul_le_mul_right ?_ hN
      linarith

end

theorem family (c : ℝ) :
    lamMin (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c ∧
    (minRe D₀ (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ↔ c = 0) ∧
    (0 < minRe D₀ (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔ 0 < c) := by
  have hDp : D₀.PosSemidef := by
    have : D₀ = Matrix.diagonal ![1, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D₀]
    rw [this, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> simp
  have hL : (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L₀]
  have hv : ∀ x : Fin 3 → ℝ, (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x =
      ![(2 + c) * x 0 - 2 * x 1, -2 * x 0 + (4 + c) * x 1 - 2 * x 2, -2 * x 1 + (2 + c) * x 2] := by
    intro x
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    fin_cases i <;> simp [L₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  obtain ⟨g1, -, g3, g4, g5, -⟩ := general D₀ _ hDp hL
  have hlam : lamMin (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = c := by
    apply le_antisymm
    · apply g1.2
      rw [eig_iff]
      refine ⟨![1, 1, 1], fun h => by simpa using congrFun h 0, ?_⟩
      rw [hv]
      funext i
      fin_cases i <;> simp <;> ring
    · obtain ⟨x, hx, he⟩ := (eig_iff _ _).1 g1.1
      have h1 := congrArg (fun y => x ⬝ᵥ y) he
      have hp := dot_pos hx
      simp only [hv, dotProduct_smul, smul_eq_mul] at h1
      refine le_of_mul_le_mul_right ?_ hp
      rw [← h1]
      simp only [dotProduct, Fin.sum_univ_three]
      simp
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]
  rw [hlam] at g3 g4 g5
  have hno : ¬ ∃ (v : Fin 3 → ℝ) (κ : ℝ), v ≠ 0 ∧
      (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v = κ • v ∧ D₀ *ᵥ v = 0 := by
    rintro ⟨v, κ, hne, h1, h2⟩
    rw [hv] at h1
    have a0 := congrFun h2 0
    have a2 := congrFun h2 2
    have b0 := congrFun h1 0
    simp [D₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at a0 a2 b0
    apply hne
    rw [a0] at b0
    funext i
    fin_cases i
    · exact a0
    · simp at b0 ⊢
      exact b0
    · exact a2
  have g5' : 0 < minRe D₀ (L₀ + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔ 0 < c :=
    g5.trans ⟨fun h => h.1, fun h => ⟨h, hno⟩⟩
  refine ⟨hlam, ⟨fun h => ?_, g4⟩, g5'⟩
  rcases lt_trichotomy c 0 with hc | hc | hc
  · linarith [g3.2 hc]
  · exact hc
  · linarith [g5'.2 hc]

end OMA.P_mo_323612_c2

theorem OMA.solution : type_of% @OMA.S_mo_323612_c2.main := by
  refine ⟨?_, OMA.P_mo_323612_c2.family⟩
  intro n _ _ _ D L hD hL
  exact OMA.P_mo_323612_c2.general D L hD hL
