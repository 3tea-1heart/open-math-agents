import OMAStatements.S_mo_350765_c2

namespace OMA.P_mo_350765_c2

open OMA.S_mo_350765_c2 Matrix
open scoped Matrix.Norms.Elementwise

/-- The matrix with ones on the diagonal and `e` in the rest of the first row and column. -/
def Q (n : ℕ) (e : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then e else 0

lemma Q_mulVec_zero (n : ℕ) (e : ℝ) (x : Fin (n + 1) → ℝ) :
    (Q n e *ᵥ x) 0 = x 0 + e * ∑ i : Fin n, x i.succ := by
  simp [Matrix.mulVec, dotProduct, Q, Fin.sum_univ_succ, Finset.mul_sum, (Fin.succ_ne_zero _).symm]

lemma Q_mulVec_succ (n : ℕ) (e : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin n) :
    (Q n e *ᵥ x) i.succ = e * x 0 + x i.succ := by
  simp [Matrix.mulVec, dotProduct, Q, Fin.sum_univ_succ, Fin.succ_ne_zero]

lemma quad (n : ℕ) (e : ℝ) (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (Q n e *ᵥ x) = x ⬝ᵥ x + 2 * e * x 0 * ∑ i : Fin n, x i.succ := by
  simp only [dotProduct, Fin.sum_univ_succ, Q_mulVec_zero, Q_mulVec_succ, mul_add,
    Finset.sum_add_distrib]
  have : ∑ i : Fin n, x i.succ * (e * x 0) = e * x 0 * ∑ i : Fin n, x i.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

lemma bound (N : ℕ) (hN : 0 < N) (x : Fin (N ^ 2 + 1) → ℝ) :
    |2 * (1 / (2 * N) : ℝ) * x 0 * ∑ i : Fin (N ^ 2), x i.succ| ≤ (x ⬝ᵥ x) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N ^ 2))))
    (f := fun i => x i.succ)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_pow] at h
  have h2 : x ⬝ᵥ x = x 0 ^ 2 + ∑ i : Fin (N ^ 2), x i.succ ^ 2 := by
    simp [dotProduct, Fin.sum_univ_succ, pow_two]
  rw [h2]
  set T := ∑ i : Fin (N ^ 2), x i.succ
  set R := ∑ i : Fin (N ^ 2), x i.succ ^ 2
  have h3 : (T / N) ^ 2 ≤ R := by
    rw [div_pow, div_le_iff₀ (by positivity)]; linarith
  have h4 : 2 * (1 / (2 * N) : ℝ) * x 0 * T = x 0 * (T / N) := by field_simp
  rw [h4, abs_le]
  constructor <;> nlinarith [sq_nonneg (x 0 + T / N), sq_nonneg (x 0 - T / N)]

lemma Q_posDef (N : ℕ) (hN : 0 < N) : (Q (N ^ 2) (1 / (2 * N))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Q, star_trivial, eq_comm (a := j) (b := i),
      or_comm (a := j = 0)]
  · intro x hx
    have h1 := bound N hN x
    have h2 : 0 < x ⬝ᵥ x := by
      have := Matrix.dotProduct_star_self_pos_iff (v := x) |>.2 hx
      simpa using this
    rw [star_trivial, quad]
    linarith [(abs_le.1 h1).1]

lemma eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (h : μ ∈ spectrum ℝ A) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩

lemma spec (N : ℕ) (hN : 0 < N) :
    spectrum ℝ (Q (N ^ 2) (1 / (2 * N)))⁻¹ ⊆ Set.Icc (2 / 3) 2 := by
  intro μ hμ
  obtain ⟨x, hx, h⟩ := eig _ _ hμ
  have hu := (Q_posDef N hN).isUnit
  have h1 : x = μ • (Q (N ^ 2) (1 / (2 * N)) *ᵥ x) := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.one_mulVec]
  have h2 : 0 < x ⬝ᵥ x := by
    have := Matrix.dotProduct_star_self_pos_iff (v := x) |>.2 hx
    simpa using this
  have h3 : x ⬝ᵥ x = μ * (x ⬝ᵥ (Q (N ^ 2) (1 / (2 * N)) *ᵥ x)) := by
    conv_lhs => rw [h1]
    rw [smul_dotProduct, dotProduct_comm, ← h1, smul_eq_mul]
  rw [quad] at h3
  have h4 := abs_le.1 (bound N hN x)
  set q := x ⬝ᵥ x
  set r := 2 * (1 / (2 * N) : ℝ) * x 0 * ∑ i : Fin (N ^ 2), x i.succ
  have hpos : 0 < q + r := by linarith [h4.1]
  have hμ' : μ = q / (q + r) := by rw [eq_div_iff hpos.ne']; linarith
  rw [hμ']
  constructor
  · rw [le_div_iff₀ hpos]; linarith [h4.2]
  · rw [div_le_iff₀ hpos]; linarith [h4.1]

lemma corner (N : ℕ) (hN : 0 < N) : (Q (N ^ 2) (1 / (2 * N)))⁻¹ 0 0 = 4 / 3 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (Q_posDef N hN).isUnit
  let b : Fin (N ^ 2 + 1) → ℝ := Fin.cons (4 / 3) fun _ => -(4 / 3) * (1 / (2 * N))
  have hb : Q (N ^ 2) (1 / (2 * N)) *ᵥ b = Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Q_mulVec_zero]
      simp [b]
      field_simp
      norm_num
    · rw [Q_mulVec_succ]
      simp [b, Fin.succ_ne_zero]
      ring
  have h : (Q (N ^ 2) (1 / (2 * N)))⁻¹ *ᵥ (Pi.single 0 1) = b := by
    rw [← hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  have := congrFun h 0
  simpa [b] using this

lemma final (C N t : ℝ) (hN0 : 0 < N) (hNC : 2 * C < N) (ht : 0 ≤ t) (h1 : t ≤ 1 / (2 * N))
    (h4 : 1 / 4 ≤ C * t) : False := by
  have h5 : t * (2 * N) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h1
  rcases le_or_gt C 0 with hc | hc
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) ht]
  · nlinarith [mul_le_mul_of_nonneg_left h5 hc.le, mul_lt_mul_of_pos_right hNC hN0]

lemma lhs {p : ℕ} (i : Fin p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    |(A i i)⁻¹ - (B i i)⁻¹| ≤ ‖(principal A {i})⁻¹ - (principal B {i})⁻¹‖ := by
  have key : ∀ D : Matrix (Fin p) (Fin p) ℝ,
      (principal D {i})⁻¹ ⟨i, by simp⟩ ⟨i, by simp⟩ = (D i i)⁻¹ := by
    intro D
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv']
    rfl
  have h2 := Matrix.norm_entry_le_entrywise_sup_norm
    ((principal A {i})⁻¹ - (principal B {i})⁻¹) (i := ⟨i, by simp⟩) (j := ⟨i, by simp⟩)
  rwa [Matrix.sub_apply, key, key, Real.norm_eq_abs] at h2

lemma rhs (n : ℕ) (e : ℝ) (he : 0 ≤ e) :
    ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) - Q n e‖ ≤ e := by
  rw [Matrix.norm_le_iff he]
  intro i j
  rw [Matrix.sub_apply, Matrix.one_apply]
  unfold Q
  split_ifs
  · simpa using he
  · rw [zero_sub, norm_neg, Real.norm_of_nonneg he]
  · simpa using he

end OMA.P_mo_350765_c2

open OMA.S_mo_350765_c2 OMA.P_mo_350765_c2 Matrix in
open scoped Matrix.Norms.Elementwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350765_c2.main) := by
  intro H
  obtain ⟨C, hC⟩ := H (2 / 3) 2 (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2 * C))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNC : 2 * C < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hP := Q_posDef N hNn
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have h := hC (N ^ 2 + 1) {0} 1 (Q (N ^ 2) (1 / (2 * N)))⁻¹ Matrix.PosDef.one hP.inv
    (by
      intro μ hμ
      rw [spectrum.one_eq] at hμ
      rw [Set.mem_singleton_iff.1 hμ]
      constructor <;> norm_num) (spec N hNn)
  rw [Matrix.nonsing_inv_nonsing_inv _ hu, inv_one] at h
  have h1 := rhs (N ^ 2) (1 / (2 * N)) (by positivity)
  have h2 := lhs 0 (1 : Matrix (Fin (N ^ 2 + 1)) (Fin (N ^ 2 + 1)) ℝ) (Q (N ^ 2) (1 / (2 * N)))⁻¹
  rw [corner N hNn, Matrix.one_apply_eq] at h2
  have h3 : |(1 : ℝ)⁻¹ - (4 / 3)⁻¹| = 1 / 4 := by
    rw [abs_of_pos] <;> norm_num
  rw [h3] at h2
  exact final C N _ hN0 hNC (norm_nonneg _) h1 (h2.trans h)
