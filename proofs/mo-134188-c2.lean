import OMAStatements.S_mo_134188_c2

open Filter Topology OMA.S_mo_134188_c2

namespace OMA.P_mo_134188_c2

variable {n : ℕ} {φ : Matrix (Fin n) (Fin n) ℝ} {X : Fin n → ℝ}

lemma isPos_transpose {Φ Ω : Fin n → ℝ} (h : IsPosSolution φ X Φ Ω) :
    IsPosSolution φ.transpose X Ω Φ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- the scaled matrix has row sums `X` -/
lemma row_margin {Φ Ω : Fin n → ℝ} (h : IsPosSolution φ X Φ Ω) (i : Fin n) :
    ∑ j, φ i j * X i * X j / (Φ i * Ω j) = X i := by
  have hΦ := h.1 i
  have h1 : ∑ j, φ i j * X i * X j / (Φ i * Ω j) = X i / Φ i * ∑ j, φ i j * X j / Ω j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := h.2.1 j
    field_simp
  rw [h1, ← h.2.2.1 i]
  field_simp

lemma col_margin {Φ Ω : Fin n → ℝ} (h : IsPosSolution φ X Φ Ω) (j : Fin n) :
    ∑ i, φ i j * X i * X j / (Φ i * Ω j) = X j := by
  refine Eq.trans ?_ (row_margin (isPos_transpose h) j)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.transpose_apply]
  rw [mul_comm (Φ i)]
  ring

/-! ### Existence -/

lemma scalar_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, b * |t| - C ≤ a * Real.exp t - b * t := by
  refine ⟨|2 * b * (1 - Real.log (2 * b / a))|, abs_nonneg _, fun t => ?_⟩
  have h1 := Real.add_one_le_exp (t - Real.log (2 * b / a))
  rw [Real.exp_sub, Real.exp_log (by positivity)] at h1
  have h2 : 2 * b * (t - Real.log (2 * b / a) + 1) ≤ a * Real.exp t := by
    calc _ ≤ 2 * b * (Real.exp t / (2 * b / a)) := by gcongr
      _ = _ := by field_simp
  have h3 := neg_abs_le (2 * b * (1 - Real.log (2 * b / a)))
  have h4 := abs_nonneg (2 * b * (1 - Real.log (2 * b / a)))
  have h5 : 0 < a * Real.exp t := by positivity
  rcases abs_cases t with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith

lemma exists_min {B : Matrix (Fin n) (Fin n) ℝ} (hφ : ∀ i j, 0 ≤ φ i j)
    (hB0 : ∀ i j, 0 ≤ B i j) (hB : ∀ i j, 0 < B i j ↔ 0 < φ i j) :
    ∃ x y : Fin n → ℝ, ∀ x' y' : Fin n → ℝ,
      ∑ i, ∑ j, (φ i j * Real.exp (x i + y j) - B i j * (x i + y j)) ≤
      ∑ i, ∑ j, (φ i j * Real.exp (x' i + y' j) - B i j * (x' i + y' j)) := by
  classical
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun p q => if 0 < φ q.1 q.2 then p.1 q.1 + p.2 q.2 else 0
      map_add' := by
        intro p q; ext r; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := by
        intro c q; ext r
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let h : Fin n × Fin n → ℝ → ℝ := fun q t =>
    if 0 < φ q.1 q.2 then φ q.1 q.2 * Real.exp t - B q.1 q.2 * t else |t|
  have hbd : ∀ q, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t, c * |t| - C ≤ h q t := by
    intro q
    by_cases hq : 0 < φ q.1 q.2
    · obtain ⟨C, hC, H⟩ := scalar_bound hq ((hB _ _).2 hq)
      refine ⟨_, C, (hB _ _).2 hq, hC, fun t => ?_⟩
      simp only [h, if_pos hq]; exact H t
    · refine ⟨1, 0, one_pos, le_rfl, fun t => ?_⟩
      simp only [h, if_neg hq]; linarith
  choose c C hc hC hcC using hbd
  let G : (Fin n × Fin n → ℝ) → ℝ := fun s => ∑ q, h q (s q)
  have hGc : Continuous G := by
    refine continuous_finsetSum _ fun q _ => ?_
    by_cases hq : 0 < φ q.1 q.2
    · simp only [h, if_pos hq]; fun_prop
    · simp only [h, if_neg hq]; fun_prop
  have hcl : IsClosed (LinearMap.range L : Set (Fin n × Fin n → ℝ)) :=
    Submodule.closed_of_finiteDimensional _
  have hGF : ∀ x y : Fin n → ℝ, G (L (x, y)) =
      ∑ i, ∑ j, (φ i j * Real.exp (x i + y j) - B i j * (x i + y j)) := by
    intro x y
    simp only [G]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hq : 0 < φ i j
    · simp [h, L, hq]
    · have h1 : φ i j = 0 := le_antisymm (not_lt.1 hq) (hφ i j)
      have h2 : B i j = 0 := le_antisymm (not_lt.1 fun h' => hq ((hB i j).1 h')) (hB0 i j)
      simp [h, L, h1, h2]
  let R : Fin n × Fin n → ℝ := fun q => (|G 0| + ∑ r, C r) / c q
  have hK : IsCompact (Set.pi Set.univ fun q => Set.Icc (-R q) (R q)) :=
    isCompact_univ_pi fun q => isCompact_Icc
  obtain ⟨s, hs, hmin⟩ := hGc.continuousOn.exists_isMinOn' (s := (LinearMap.range L : Set _)) hcl
    (x₀ := 0) (Submodule.zero_mem _) (by
      refine Filter.Eventually.filter_mono inf_le_left ?_
      filter_upwards [hK.compl_mem_cocompact] with s hs
      simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hs
      obtain ⟨q, hq⟩ := hs
      have hq' : R q < |s q| := by
        by_contra hcon
        exact hq (Set.mem_Icc.2 (abs_le.1 (not_lt.1 hcon)))
      have h1 : |G 0| + ∑ r, C r < c q * |s q| := by
        have := (div_lt_iff₀ (hc q)).1 hq'
        linarith
      have h2 : c q * |s q| ≤ ∑ r, c r * |s r| :=
        Finset.single_le_sum (f := fun r => c r * |s r|)
          (fun r _ => mul_nonneg (hc r).le (abs_nonneg _)) (Finset.mem_univ q)
      have h3 : ∑ r, (c r * |s r| - C r) ≤ G s := Finset.sum_le_sum fun r _ => hcC r (s r)
      rw [Finset.sum_sub_distrib] at h3
      have := le_abs_self (G 0)
      linarith)
  obtain ⟨⟨x, y⟩, rfl⟩ := hs
  refine ⟨x, y, fun x' y' => ?_⟩
  rw [← hGF, ← hGF]
  exact hmin ⟨(x', y'), rfl⟩

lemma critical {B : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n → ℝ}
    (hmin : ∀ x' y' : Fin n → ℝ,
      ∑ i, ∑ j, (φ i j * Real.exp (x i + y j) - B i j * (x i + y j)) ≤
      ∑ i, ∑ j, (φ i j * Real.exp (x' i + y' j) - B i j * (x' i + y' j)))
    (c d : Fin n → ℝ) :
    ∑ i, ∑ j, (φ i j * Real.exp (x i + y j) - B i j) * (c i + d j) = 0 := by
  let f : ℝ → ℝ := fun t => ∑ i, ∑ j, (φ i j * Real.exp ((x i + t * c i) + (y j + t * d j))
    - B i j * ((x i + t * c i) + (y j + t * d j)))
  have hd : HasDerivAt f
      (∑ i, ∑ j, (φ i j * Real.exp (x i + y j) - B i j) * (c i + d j)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => (x i + t * c i) + (y j + t * d j)) (c i + d j) 0 := by
      have := (((hasDerivAt_id' (0:ℝ)).mul_const (c i)).const_add (x i)).fun_add
        (((hasDerivAt_id' (0:ℝ)).mul_const (d j)).const_add (y j))
      rwa [one_mul, one_mul] at this
    have h2 := (h1.exp.const_mul (φ i j)).fun_sub (h1.const_mul (B i j))
    convert h2 using 1
    simp only [zero_mul, add_zero]; ring
  refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => ?_) hd
  simpa [f] using hmin (fun i => x i + t * c i) (fun j => y j + t * d j)

lemma exists_of_pattern (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB0 : ∀ i j, 0 ≤ B i j) (hB : ∀ i j, 0 < B i j ↔ 0 < φ i j)
    (hr : ∀ i, ∑ j, B i j = X i) (hc : ∀ j, ∑ i, B i j = X j) :
    ∃ Φ Ω, IsPosSolution φ X Φ Ω := by
  classical
  obtain ⟨x, y, hmin⟩ := exists_min hφ hB0 hB
  have hrow : ∀ i, Real.exp (x i) * ∑ j, φ i j * Real.exp (y j) = X i := by
    intro i
    have := critical hmin (Pi.single i 1) 0
    simp only [Pi.zero_apply, add_zero, ← Finset.sum_mul] at this
    rw [Finset.sum_eq_single i (by intro b _ hb; simp [hb]) (by simp)] at this
    simp only [Pi.single_eq_same, mul_one, Finset.sum_sub_distrib, hr] at this
    rw [Finset.mul_sum, ← sub_eq_zero, ← this]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.exp_add]; ring
  have hcol : ∀ j, Real.exp (y j) * ∑ i, φ i j * Real.exp (x i) = X j := by
    intro j
    have := critical hmin 0 (Pi.single j 1)
    rw [Finset.sum_comm] at this
    simp only [Pi.zero_apply, zero_add, ← Finset.sum_mul] at this
    rw [Finset.sum_eq_single j (by intro b _ hb; simp [hb]) (by simp)] at this
    simp only [Pi.single_eq_same, mul_one, Finset.sum_sub_distrib, hc] at this
    rw [Finset.mul_sum, ← sub_eq_zero, ← this]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.exp_add]; ring
  refine ⟨fun i => X i / Real.exp (x i), fun j => X j / Real.exp (y j),
    fun i => div_pos (hX i) (Real.exp_pos _), fun j => div_pos (hX j) (Real.exp_pos _), ?_, ?_⟩
  · intro i
    simp only
    rw [div_eq_iff (Real.exp_pos _).ne', mul_comm]
    nth_rewrite 1 [← hrow i]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hX l).ne'
    field_simp
  · intro j
    simp only
    rw [div_eq_iff (Real.exp_pos _).ne', mul_comm]
    nth_rewrite 1 [← hcol j]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hX l).ne'
    field_simp

/-! ### Comparison of two solutions -/

lemma log_term {r : ℝ} (hr : 0 < r) : 0 ≤ (r - 1) * Real.log r := by
  rcases le_total 1 r with h | h
  · exact mul_nonneg (by linarith) (Real.log_nonneg h)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.log_nonpos hr.le h)

lemma log_term_eq {r : ℝ} (hr : 0 < r) (h : (r - 1) * Real.log r = 0) : r = 1 := by
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · exact Real.eq_one_of_pos_of_log_eq_zero hr h

lemma products_eq (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Φ Ω Φ' Ω' : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) (h' : IsPosSolution φ X Φ' Ω') (i j : Fin n)
    (hij : 0 < φ i j) : Φ' i * Ω' j = Φ i * Ω j := by
  let P : Fin n → Fin n → ℝ := fun i j => φ i j * X i * X j / (Φ i * Ω j)
  let P' : Fin n → Fin n → ℝ := fun i j => φ i j * X i * X j / (Φ' i * Ω' j)
  let r : Fin n → Fin n → ℝ := fun i j => Φ i * Ω j / (Φ' i * Ω' j)
  have hr : ∀ i j, 0 < r i j := fun i j =>
    div_pos (mul_pos (h.1 i) (h.2.1 j)) (mul_pos (h'.1 i) (h'.2.1 j))
  have hP : ∀ i j, 0 ≤ P i j := fun i j => div_nonneg
    (mul_nonneg (mul_nonneg (hφ i j) (hX i).le) (hX j).le) (mul_pos (h.1 i) (h.2.1 j)).le
  let a : Fin n → ℝ := fun i => Real.log (Φ i) - Real.log (Φ' i)
  let b : Fin n → ℝ := fun j => Real.log (Ω j) - Real.log (Ω' j)
  have hlog : ∀ i j, Real.log (r i j) = a i + b j := by
    intro i j
    have h1 := (h.1 i).ne'; have h2 := (h.2.1 j).ne'
    have h3 := (h'.1 i).ne'; have h4 := (h'.2.1 j).ne'
    simp only [r, a, b]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul h1 h2, Real.log_mul h3 h4]
    ring
  have hPP : ∀ i j, P' i j - P i j = P i j * (r i j - 1) := by
    intro i j
    have h1 := (h.1 i).ne'; have h2 := (h.2.1 j).ne'
    have h3 := (h'.1 i).ne'; have h4 := (h'.2.1 j).ne'
    simp only [P, P', r]
    field_simp
  have hsum : ∑ i, ∑ j, P i j * ((r i j - 1) * Real.log (r i j)) = 0 := by
    have e : ∀ i j, P i j * ((r i j - 1) * Real.log (r i j)) =
        (P' i j - P i j) * a i + (P' i j - P i j) * b j := by
      intro i j; rw [hPP, hlog]; ring
    simp only [e, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => (P' i j - P i j) * b j)]
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib]
    have e1 : ∀ i, ∑ j, P i j = X i := row_margin h
    have e2 : ∀ i, ∑ j, P' i j = X i := row_margin h'
    have e3 : ∀ j, ∑ i, P i j = X j := col_margin h
    have e4 : ∀ j, ∑ i, P' i j = X j := col_margin h'
    simp [e1, e2, e3, e4]
  have hnn : ∀ i j, 0 ≤ P i j * ((r i j - 1) * Real.log (r i j)) := fun i j =>
    mul_nonneg (hP i j) (log_term (hr i j))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).1 hsum i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).1 h1 j (Finset.mem_univ j)
  have hPpos : 0 < P i j :=
    div_pos (mul_pos (mul_pos hij (hX i)) (hX j)) (mul_pos (h.1 i) (h.2.1 j))
  have h3 := log_term_eq (hr i j) ((mul_eq_zero.1 h2).resolve_left hPpos.ne')
  exact ((div_eq_one_iff_eq (mul_pos (h'.1 i) (h'.2.1 j)).ne').1 h3).symm

lemma eq_of_products (hφ : ∀ i j, 0 ≤ φ i j) {Φ Ω Φ' Ω' : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) (h1 : ∀ i, 0 < Φ' i) (h2 : ∀ j, 0 < Ω' j)
    (H : ∀ i j, 0 < φ i j → Φ' i * Ω' j = Φ i * Ω j) (i : Fin n) :
    Φ' i = ∑ l, φ i l * X l / Ω' l := by
  have e : ∑ l, φ i l * X l / Ω' l = Φ' i / Φ i * ∑ l, φ i l * X l / Ω l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := (h.1 i).ne'; have a2 := (h.2.1 l).ne'; have a4 := (h2 l).ne'
    rcases (hφ i l).eq_or_lt with h0 | h0
    · simp [← h0]
    · have := H i l h0
      field_simp
      linear_combination (-(X l)) * this
  rw [e, ← h.2.2.1 i]
  have := (h.1 i).ne'
  field_simp

lemma solution_iff (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Φ Ω : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) {Φ' Ω' : Fin n → ℝ} (h1 : ∀ i, 0 < Φ' i) (h2 : ∀ j, 0 < Ω' j) :
    IsPosSolution φ X Φ' Ω' ↔ ∀ i j, 0 < φ i j → Φ' i * Ω' j = Φ i * Ω j := by
  refine ⟨fun h' i j hij => products_eq hφ hX h h' i j hij, fun H => ⟨h1, h2, ?_, ?_⟩⟩
  · exact eq_of_products hφ h h1 h2 H
  · refine eq_of_products (φ := φ.transpose) (fun i j => hφ j i) (isPos_transpose h) h2 h1 ?_
    intro i j hij
    have := H j i hij
    linarith

/-! ### The iteration -/

lemma row_le (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Ω Ω' : Fin n → ℝ} {m : ℝ}
    (hm : 0 < m) (h : ∀ j, 0 < Ω j) (hle : ∀ j, m * Ω j ≤ Ω' j) (i : Fin n) :
    m * rowUpdate φ X Ω' i ≤ rowUpdate φ X Ω i := by
  simp only [rowUpdate]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 := h l
  have h2 : 0 < Ω' l := lt_of_lt_of_le (by positivity) (hle l)
  rw [← mul_div_assoc, div_le_div_iff₀ h2 h1]
  have := mul_le_mul_of_nonneg_left (hle l) (mul_nonneg (hφ i l) (hX l).le)
  nlinarith

lemma step_bounds (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Φ Ω : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {Ω' : Fin n → ℝ}
    (h1 : ∀ j, m * Ω j ≤ Ω' j) (h2 : ∀ j, Ω' j ≤ M * Ω j) :
    (∀ i, 0 < rowUpdate φ X Ω' i) ∧
    (∀ j, m * Ω j ≤ colUpdate φ X (rowUpdate φ X Ω') j) ∧
    (∀ j, colUpdate φ X (rowUpdate φ X Ω') j ≤ M * Ω j) := by
  have eΦ : rowUpdate φ X Ω = Φ := funext fun i => (h.2.2.1 i).symm
  have eΩ : rowUpdate φ.transpose X Φ = Ω := funext fun i => (h.2.2.2 i).symm
  have hpos' : ∀ j, 0 < Ω' j := fun j => lt_of_lt_of_le (mul_pos hm (h.2.1 j)) (h1 j)
  have a1 : ∀ i, m * rowUpdate φ X Ω' i ≤ Φ i := by
    intro i; have := row_le hφ hX hm h.2.1 h1 i; rwa [eΦ] at this
  have a2 : ∀ i, M⁻¹ * Φ i ≤ rowUpdate φ X Ω' i := by
    intro i
    have := row_le hφ hX (inv_pos.2 hM) hpos' (Ω' := Ω)
      (fun j => by rw [inv_mul_le_iff₀ hM]; exact h2 j) i
    rwa [eΦ] at this
  have hrow : ∀ i, 0 < rowUpdate φ X Ω' i := fun i =>
    lt_of_lt_of_le (mul_pos (inv_pos.2 hM) (h.1 i)) (a2 i)
  refine ⟨hrow, ?_, ?_⟩
  · intro j
    have := row_le (φ := φ.transpose) (fun i j => hφ j i) hX hm hrow a1 j
    rwa [eΩ] at this
  · intro j
    have := row_le (φ := φ.transpose) (fun i j => hφ j i) hX (inv_pos.2 hM) h.1 a2 j
    rw [eΩ, inv_mul_le_iff₀ hM] at this
    exact this

lemma iter_bounds (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Φ Ω : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) {Ω₀ : Fin n → ℝ} {N : ℕ}
    (h1 : ∀ j, m * Ω j ≤ iter φ X Ω₀ N j) (h2 : ∀ j, iter φ X Ω₀ N j ≤ M * Ω j)
    (k : ℕ) (hk : N ≤ k) :
    (∀ j, m * Ω j ≤ iter φ X Ω₀ k j) ∧ (∀ j, iter φ X Ω₀ k j ≤ M * Ω j) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ k _ ih => exact (step_bounds hφ hX h hm hM ih.1 ih.2).2

lemma energy {Ω : Fin n → ℝ} (hX : ∀ i, 0 < X i) (h : ∀ j, 0 < Ω j)
    (h1 : ∀ i, 0 < rowUpdate φ X Ω i)
    (h2 : ∀ j, 0 < colUpdate φ X (rowUpdate φ X Ω) j) :
    ∑ j, X j * Real.log (colUpdate φ X (rowUpdate φ X Ω) j) ≤ ∑ j, X j * Real.log (Ω j) ∧
    (∑ j, X j * Real.log (colUpdate φ X (rowUpdate φ X Ω) j) = ∑ j, X j * Real.log (Ω j) →
      colUpdate φ X (rowUpdate φ X Ω) = Ω) := by
  set Ω' := colUpdate φ X (rowUpdate φ X Ω) with hΩ'
  have hS : ∑ j, X j * (Ω' j / Ω j) = ∑ j, X j := by
    have e : ∀ j, X j * (Ω' j / Ω j) =
        ∑ l, X l / rowUpdate φ X Ω l * (φ l j * X j / Ω j) := by
      intro j
      rw [hΩ', colUpdate, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum]
    change X l / rowUpdate φ X Ω l * rowUpdate φ X Ω l = X l
    exact div_mul_cancel₀ _ (h1 l).ne'
  have hr : ∀ j, 0 < Ω' j / Ω j := fun j => div_pos (h2 j) (h j)
  have hl : ∀ j, Real.log (Ω' j / Ω j) = Real.log (Ω' j) - Real.log (Ω j) := fun j =>
    Real.log_div (h2 j).ne' (h j).ne'
  have hterm : ∀ j, 0 ≤ X j * (Ω' j / Ω j - 1 - Real.log (Ω' j / Ω j)) := fun j =>
    mul_nonneg (hX j).le (by linarith [Real.log_le_sub_one_of_pos (hr j)])
  have hsum : ∑ j, X j * (Ω' j / Ω j - 1 - Real.log (Ω' j / Ω j)) =
      ∑ j, X j * Real.log (Ω j) - ∑ j, X j * Real.log (Ω' j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hS, hl, mul_one]
    ring
  constructor
  · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j
    linarith
  · intro heq
    rw [heq, sub_self] at hsum
    funext j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 hsum j (Finset.mem_univ j)
    have h4 := (mul_eq_zero.1 h3).resolve_left (hX j).ne'
    have h5 : Ω' j / Ω j = 1 := by
      by_contra hne
      have := Real.log_lt_sub_one_of_pos (hr j) hne
      linarith
    exact (div_eq_one_iff_eq (h j).ne').1 h5

lemma row_tendsto {ι : Type*} {l : Filter ι} {f : ι → Fin n → ℝ} {Ω : Fin n → ℝ}
    (h : ∀ j, 0 < Ω j) (hf : Tendsto f l (𝓝 Ω)) :
    Tendsto (fun k => rowUpdate φ X (f k)) l (𝓝 (rowUpdate φ X Ω)) := by
  rw [tendsto_pi_nhds] at hf ⊢
  intro i
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.div (hf j) (h j).ne'

lemma col_tendsto {ι : Type*} {l : Filter ι} {f : ι → Fin n → ℝ} {Φ : Fin n → ℝ}
    (h : ∀ j, 0 < Φ j) (hf : Tendsto f l (𝓝 Φ)) :
    Tendsto (fun k => colUpdate φ X (f k)) l (𝓝 (colUpdate φ X Φ)) :=
  row_tendsto (φ := φ.transpose) h hf

lemma energy_tendsto {ι : Type*} {l : Filter ι} {f : ι → Fin n → ℝ} {Ω : Fin n → ℝ}
    (h : ∀ j, 0 < Ω j) (hf : Tendsto f l (𝓝 Ω)) :
    Tendsto (fun k => ∑ j, X j * Real.log (f k j)) l (𝓝 (∑ j, X j * Real.log (Ω j))) := by
  rw [tendsto_pi_nhds] at hf
  exact tendsto_finsetSum _ fun j _ => ((hf j).log (h j).ne').const_mul _

lemma exists_bounds {Ω Ω₀ : Fin n → ℝ} (h : ∀ j, 0 < Ω j) (h0 : ∀ j, 0 < Ω₀ j) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ (∀ j, m * Ω j ≤ Ω₀ j) ∧ (∀ j, Ω₀ j ≤ M * Ω j) := by
  have up : ∀ {A C : Fin n → ℝ}, (∀ j, 0 < A j) → (∀ j, 0 < C j) →
      ∃ M : ℝ, 0 < M ∧ ∀ j, C j ≤ M * A j := by
    intro A C hA hC
    refine ⟨1 + ∑ j, C j / A j, ?_, fun j => ?_⟩
    · have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (div_pos (hC j) (hA j)).le
      linarith
    · have := Finset.single_le_sum (f := fun j => C j / A j)
        (fun j _ => (div_pos (hC j) (hA j)).le) (Finset.mem_univ j)
      rw [← div_le_iff₀ (hA j)]
      linarith
  obtain ⟨M, hM, H⟩ := up h h0
  obtain ⟨K, hK, H'⟩ := up h0 h
  exact ⟨K⁻¹, M, inv_pos.2 hK, hM, fun j => by rw [inv_mul_le_iff₀ hK]; exact H' j, H⟩

lemma iter_converges (hφ : ∀ i j, 0 ≤ φ i j) (hX : ∀ i, 0 < X i) {Φs Ωs : Fin n → ℝ}
    (h : IsPosSolution φ X Φs Ωs) {Ω₀ : Fin n → ℝ} (h0 : ∀ j, 0 < Ω₀ j) :
    ∃ Φ Ω, IsPosSolution φ X Φ Ω ∧
      Tendsto (fun k => rowUpdate φ X (iter φ X Ω₀ k)) atTop (𝓝 Φ) ∧
      Tendsto (iter φ X Ω₀) atTop (𝓝 Ω) := by
  obtain ⟨m, M, hm, hM, b1, b2⟩ := exists_bounds h.2.1 h0
  have hb := fun k => iter_bounds hφ hX h hm hM (Ω₀ := Ω₀) (N := 0) b1 b2 k (Nat.zero_le k)
  have hpos : ∀ k j, 0 < iter φ X Ω₀ k j := fun k j =>
    lt_of_lt_of_le (mul_pos hm (h.2.1 j)) ((hb k).1 j)
  have hrpos : ∀ k i, 0 < rowUpdate φ X (iter φ X Ω₀ k) i := fun k =>
    (step_bounds hφ hX h hm hM (hb k).1 (hb k).2).1
  let V : (Fin n → ℝ) → ℝ := fun Ω => ∑ j, X j * Real.log (Ω j)
  have hit : ∀ k, iter φ X Ω₀ (k + 1) = colUpdate φ X (rowUpdate φ X (iter φ X Ω₀ k)) :=
    fun _ => rfl
  have hanti : Antitone fun k => V (iter φ X Ω₀ k) := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hp := hpos (k + 1)
    rw [hit k] at hp ⊢
    exact (energy hX (hpos k) (hrpos k) hp).1
  have hbdd : BddBelow (Set.range fun k => V (iter φ X Ω₀ k)) := by
    have hlow : ∀ k, ∑ j, X j * Real.log (m * Ωs j) ≤ ∑ j, X j * Real.log (iter φ X Ω₀ k j) :=
      fun k => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos hm (h.2.1 j)) ((hb k).1 j)) (hX j).le
    generalize ∑ j, X j * Real.log (m * Ωs j) = c at hlow
    exact ⟨c, Set.forall_mem_range.2 hlow⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  have hK : IsCompact (Set.pi Set.univ fun j => Set.Icc (m * Ωs j) (M * Ωs j)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨Ω, hΩK, g, hg, hΩ⟩ := hK.tendsto_subseq
    (x := iter φ X Ω₀) (fun k j _ => ⟨(hb k).1 j, (hb k).2 j⟩)
  have hΩb : ∀ j, m * Ωs j ≤ Ω j ∧ Ω j ≤ M * Ωs j := fun j => hΩK j (Set.mem_univ j)
  have hΩpos : ∀ j, 0 < Ω j := fun j => lt_of_lt_of_le (mul_pos hm (h.2.1 j)) (hΩb j).1
  obtain ⟨s1, s2, _⟩ := step_bounds hφ hX h hm hM (fun j => (hΩb j).1) (fun j => (hΩb j).2)
  have s3 : ∀ j, 0 < colUpdate φ X (rowUpdate φ X Ω) j := fun j =>
    lt_of_lt_of_le (mul_pos hm (h.2.1 j)) (s2 j)
  generalize (⨅ k, V (iter φ X Ω₀ k)) = c at hlim
  have c1 : Tendsto (fun k => V (iter φ X Ω₀ (g k))) atTop (𝓝 c) := hlim.comp hg.tendsto_atTop
  have d1 : Tendsto (fun k => V (iter φ X Ω₀ (g k))) atTop (𝓝 (V Ω)) := energy_tendsto hΩpos hΩ
  have l1 : V Ω = c := tendsto_nhds_unique d1 c1
  have l2' : Tendsto (fun k => colUpdate φ X (rowUpdate φ X (iter φ X Ω₀ (g k)))) atTop
      (𝓝 (colUpdate φ X (rowUpdate φ X Ω))) :=
    col_tendsto s1 (row_tendsto hΩpos hΩ)
  have c2 : Tendsto (fun k => V (iter φ X Ω₀ (g k + 1))) atTop (𝓝 c) :=
    hlim.comp ((tendsto_add_atTop_nat 1).comp hg.tendsto_atTop)
  simp only [hit] at c2
  have d2 : Tendsto (fun k => V (colUpdate φ X (rowUpdate φ X (iter φ X Ω₀ (g k))))) atTop
      (𝓝 (V (colUpdate φ X (rowUpdate φ X Ω)))) := energy_tendsto s3 l2'
  have l2 : V (colUpdate φ X (rowUpdate φ X Ω)) = c := tendsto_nhds_unique d2 c2
  have hfix := (energy hX hΩpos s1 s3).2 (l2.trans l1.symm)
  have hsol : IsPosSolution φ X (rowUpdate φ X Ω) Ω :=
    ⟨s1, hΩpos, fun _ => rfl, fun j => (congrFun hfix j).symm⟩
  have hconv : Tendsto (iter φ X Ω₀) atTop (𝓝 Ω) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (2 * Ω j))
    have hj := hΩpos j
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ2 : δ * Ω j < ε := by
      have : δ * Ω j ≤ ε / (2 * Ω j) * Ω j :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hj.le
      have e : ε / (2 * Ω j) * Ω j = ε / 2 := by field_simp
      linarith
    have hev : ∀ᶠ k in atTop, ∀ i, (1 - δ) * Ω i ≤ iter φ X Ω₀ (g k) i ∧
        iter φ X Ω₀ (g k) i ≤ (1 + δ) * Ω i := by
      rw [eventually_all]
      intro i
      have hi := hΩpos i
      have := (tendsto_pi_nhds.1 hΩ i).eventually
        (Icc_mem_nhds (a := (1 - δ) * Ω i) (b := (1 + δ) * Ω i) (by nlinarith) (by nlinarith))
      exact this
    obtain ⟨k, hk⟩ := hev.exists
    generalize g k = N at hk
    use N
    intro p hp
    have := iter_bounds hφ hX hsol (m := 1 - δ) (M := 1 + δ) (by linarith) (by linarith)
      (fun i => (hk i).1) (fun i => (hk i).2) p hp
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [this.1 j, this.2 j]
  exact ⟨_, Ω, hsol, row_tendsto hΩpos hconv, hconv⟩

/-! ### Positive matrices -/

lemma exists_of_pos (hφ : ∀ i j, 0 < φ i j) (hX : ∀ i, 0 < X i) :
    ∃ Φ Ω, IsPosSolution φ X Φ Ω := by
  have hS : ∀ _ : Fin n, 0 < ∑ l, X l := fun i =>
    Finset.sum_pos (fun l _ => hX l) ⟨i, Finset.mem_univ i⟩
  have hB : ∀ i j, 0 < X i * X j / ∑ l, X l := fun i j =>
    div_pos (mul_pos (hX i) (hX j)) (hS i)
  refine exists_of_pattern (fun i j => (hφ i j).le) hX
    (B := fun i j => X i * X j / ∑ l, X l) (fun i j => (hB i j).le)
    (fun i j => ⟨fun _ => hφ i j, fun _ => hB i j⟩) (fun i => ?_) (fun j => ?_)
  · have := (hS i).ne'
    rw [← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  · have := (hS j).ne'
    rw [← Finset.sum_div, ← Finset.sum_mul]
    field_simp

lemma scaling_iff (hφ : ∀ i j, 0 < φ i j) (hX : ∀ i, 0 < X i) {Φ Ω : Fin n → ℝ}
    (h : IsPosSolution φ X Φ Ω) (Φ' Ω' : Fin n → ℝ) :
    IsPosSolution φ X Φ' Ω' ↔ ∃ t : ℝ, 0 < t ∧ Φ' = t⁻¹ • Φ ∧ Ω' = t • Ω := by
  constructor
  · intro h'
    have H := fun i j => products_eq (fun i j => (hφ i j).le) hX h h' i j (hφ i j)
    rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨o⟩⟩
    · exact ⟨1, one_pos, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · have a1 := h.1 o
      have a2 := h'.1 o
      have hΩ : ∀ j, Ω' j = Φ o / Φ' o * Ω j := by
        intro j
        have := H o j
        field_simp
        linarith
      refine ⟨Φ o / Φ' o, div_pos a1 a2, ?_, ?_⟩
      · funext i
        have b := H i o
        rw [hΩ o] at b
        have := h.2.1 o
        simp only [Pi.smul_apply, smul_eq_mul, inv_div]
        field_simp at b ⊢
        linarith
      · funext j
        simpa using hΩ j
  · rintro ⟨t, ht, rfl, rfl⟩
    refine (solution_iff (fun i j => (hφ i j).le) hX h
      (fun i => mul_pos (inv_pos.2 ht) (h.1 i)) (fun j => mul_pos ht (h.2.1 j))).2 ?_
    intro i j _
    change t⁻¹ * Φ i * (t * Ω j) = Φ i * Ω j
    field_simp

end OMA.P_mo_134188_c2

open OMA.P_mo_134188_c2

theorem OMA.solution : type_of% @OMA.S_mo_134188_c2.main := by
  intro n φ X hφ hX
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨Φ, Ω, h⟩
    refine ⟨fun i j => φ i j * X i * X j / (Φ i * Ω j), fun i j => ?_, fun i j => ?_,
      row_margin h, col_margin h⟩
    · exact div_nonneg (mul_nonneg (mul_nonneg (hφ i j) (hX i).le) (hX j).le)
        (mul_pos (h.1 i) (h.2.1 j)).le
    · have h1 := h.1 i
      have h2 := h.2.1 j
      have h3 := hX i
      have h4 := hX j
      constructor
      · intro hp
        rcases (hφ i j).eq_or_lt with h0 | h0
        · simp [← h0] at hp
        · exact h0
      · intro hp
        positivity
  · rintro ⟨B, h1, h2, h3, h4⟩
    exact exists_of_pattern hφ hX h1 h2 h3 h4
  · rintro ⟨Φ, Ω, h⟩ Ω₀ h0
    exact iter_converges hφ hX h h0
  · intro Φ Ω h Φ' Ω' h1 h2
    exact solution_iff hφ hX h h1 h2
  · intro hpos
    exact ⟨exists_of_pos hpos hX, fun Φ Ω h Φ' Ω' => scaling_iff hpos hX h Φ' Ω'⟩
