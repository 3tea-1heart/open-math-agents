import OMAStatements.S_mo_256897_c2

namespace OMA.P_mo_256897_c2
open OMA.S_mo_256897_c2 Matrix Finset

lemma rank_iff {n l : ℕ} (N : Matrix (Fin n) (Fin l) ℝ) :
    LinearIndependent ℝ N.col ↔ N.rank = l := by
  rw [linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols, Fintype.card_fin]
  exact eq_comm

lemma trace_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp [trace, mul_apply, sq]

/-- the example, given by its rows -/
noncomputable def mat (n k l : ℕ) (h : l < k) (i : Fin n) : Fin k → ℝ :=
  if i.1 = 0 then Pi.single ⟨0, by omega⟩ 8 + Pi.single ⟨l, h⟩ 6
  else if i.1 = l then Pi.single ⟨0, by omega⟩ 3 - Pi.single ⟨l, h⟩ 4
  else if hi : i.1 < k then Pi.single ⟨i.1, hi⟩ (if i.1 < l then 10 else 5) else 0

lemma mat_gram {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) : of (mat n k l h2) * (of (mat n k l h2))ᵀ =
    diagonal fun i => if i.1 < l then 100 else if i.1 < k then 25 else 0 := by
  ext i j
  change mat n k l h2 i ⬝ᵥ mat n k l h2 j = _
  simp only [mat, diagonal_apply, Fin.ext_iff]
  have z : 0 ≠ l := by omega
  split_ifs <;> first
    | omega
    | norm_num [add_dotProduct, sub_dotProduct, single_dotProduct, Pi.single_apply, Fin.ext_iff, z.symm, *]

/-- the order 2 optimum -/
noncomputable def opt (n l : ℕ) (i : Fin n) : Fin l → ℝ :=
  if hi : i.1 < l then Pi.single ⟨i.1, hi⟩ 10 else 0

lemma opt_gram (n l : ℕ) : of (opt n l) * (of (opt n l))ᵀ = diagonal fun i => if i.1 < l then 100 else 0 := by
  ext i j
  change opt n l i ⬝ᵥ opt n l j = _
  simp only [opt, diagonal_apply, Fin.ext_iff]
  split_ifs <;> first
    | omega
    | norm_num [single_dotProduct, Pi.single_apply, Fin.ext_iff, *]

lemma rk {n m r : ℕ} {X : Matrix (Fin n) (Fin m) ℝ} {d : Fin n → ℝ} (h : X * Xᵀ = diagonal d)
    (hd : ∀ i, d i ≠ 0 ↔ i.1 < r) (hr : r ≤ n) : X.rank = r := by
  rw [← rank_self_mul_transpose, h, rank_diagonal, Fintype.card_subtype, filter_congr fun i _ => hd i,
    Fin.card_filter_val_lt, min_eq_right hr]

noncomputable abbrev E {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  ∑ a : Fin h → Fin n, (tensorSum M h a - tensorSum N h a) ^ 2

lemma E_two {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) :
    E 2 M N = ∑ i, ∑ j, (M * Mᵀ - N * Nᵀ) i j ^ 2 := by
  rw [E, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp [tensorSum, mul_apply, Fin.prod_univ_two]

lemma inner_pow {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) :
    ∑ a : Fin h → Fin n, tensorSum M h a * tensorSum N h a = ∑ i, ∑ j, (Mᵀ * N) i j ^ h := by
  simp only [tensorSum, sum_mul_sum, ← prod_mul_distrib, mul_apply, transpose_apply, Fintype.sum_pow]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- `opt` is optimal at order 2, and an optimal `N` has the same zero rows -/
lemma key {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) (h3 : k < n) (N : Matrix (Fin n) (Fin l) ℝ)
    (hN : N.rank = l) :
    E 2 (of (mat n k l h2)) (of (opt n l)) ≤ E 2 (of (mat n k l h2)) N ∧
    (E 2 (of (mat n k l h2)) N ≤ E 2 (of (mat n k l h2)) (of (opt n l)) →
      (∀ i : Fin n, l ≤ i.1 → N i = 0) ∧ N ⟨0, by omega⟩ ≠ 0) := by
  have hd : IsUnit (Nᵀ * N).det := (isUnit_iff_isUnit_det _).1 <|
    linearIndependent_cols_iff_isUnit.1 <| (rank_iff _).2 <| (rank_transpose_mul_self N).trans hN
  -- the orthogonal projection onto the column space
  set P := N * (Nᵀ * N)⁻¹ * Nᵀ with hP
  have a1 : Pᵀ = P := by simp [P, transpose_nonsing_inv, Matrix.mul_assoc]
  have a3 : P * N = N := by
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  have a2 : P * P = P := by
    nth_rw 2 [hP]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a3]
  have a4 : P.trace = l := by
    rw [hP, trace_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hd]
    simp
  have b1 : (1 - P)ᵀ = 1 - P := by simp [a1]
  have b2 : (1 - P) * (1 - P) = 1 - P := IsIdempotentElem.one_sub a2
  have pos (B : Matrix (Fin n) (Fin n) ℝ) (h : Bᵀ = B) (h' : B * B = B) (i) : 0 ≤ B i i :=
    by simpa [h, h'] using (posSemidef_self_mul_conjTranspose B).diag_nonneg (i := i)
  have tr (B C : Matrix (Fin n) (Fin n) ℝ) (h : Bᵀ = B) (h' : B * B = B) :
      ∑ i, ∑ j, (B * C) i j ^ 2 = (B * (C * Cᵀ)).trace := by
    rw [← trace_sq, transpose_mul, h, ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc B C,
      ← Matrix.mul_assoc B B, h']
  have p (i) : 0 ≤ P i i := pos _ a1 a2 i
  have q (i) : 0 ≤ 1 - P i i := by simpa using pos _ b1 b2 i
  have hw (i : Fin n) : 0 ≤ if i.1 < l then 1 - P i i else P i i := by
    split_ifs
    exacts [q i, p i]
  have g := mat_gram (n := n) h1 h2
  set d : Fin n → ℝ := fun i => if i.1 < l then 100 else if i.1 < k then 25 else 0
  set A := diagonal d - N * Nᵀ with hA
  have hQ : (1 - P) * A = (1 - P) * diagonal d := by
    simp [hA, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, a3]
  have L : ∑ i, d i ^ 2 * (1 - P i i) ≤ ∑ i, ∑ j, A i j ^ 2 := calc
    _ = ((1 - P) * (diagonal d * (diagonal d)ᵀ)).trace := by simp [trace, mul_diagonal, sq, mul_comm]
    _ = ((1 - P) * (A * Aᵀ)).trace := by rw [← tr _ _ b1 b2, ← tr _ _ b1 b2, hQ]
    _ ≤ (A * Aᵀ).trace := by
      rw [Matrix.sub_mul 1, Matrix.one_mul, trace_sub]
      exact sub_le_self _ (by rw [← tr _ _ a1 a2]; positivity)
    _ = _ := trace_sq A
  have u : ∑ i : Fin n, (P i i - if i.1 < l then 1 else 0) = 0 := by
    rw [sum_sub_distrib, sum_boole, Fin.card_filter_val_lt, min_eq_right (by omega)]
    exact sub_eq_zero.2 a4
  have e : E 2 (of (mat n k l h2)) (of (opt n l)) = ∑ i : Fin n, (if i.1 < l then 0 else d i) ^ 2 := by
    rw [E_two, g, opt_gram, diagonal_sub, ← trace_sq, diagonal_transpose, diagonal_mul_diagonal,
      trace_diagonal]
    exact sum_congr rfl fun i _ => by simp only [d]; split_ifs <;> norm_num
  have s : ∑ i : Fin n, ((if i.1 < l then 0 else d i) ^ 2 + if i.1 < l then 1 - P i i else P i i)
      ≤ ∑ i : Fin n, (d i ^ 2 * (1 - P i i) + 700 * (P i i - if i.1 < l then 1 else 0)) := by
    refine sum_le_sum fun i _ => ?_
    simp only [d]
    split_ifs <;> linarith [p i, q i]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, u, ← e] at s
  have t : E 2 (of (mat n k l h2)) (of (opt n l)) + ∑ i : Fin n, (if i.1 < l then 1 - P i i else P i i)
      ≤ E 2 (of (mat n k l h2)) N := by
    rw [E_two _ N, g]
    linarith
  have w := sum_nonneg fun i (_ : i ∈ univ) => hw i
  refine ⟨by linarith, fun hle => ?_⟩
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).1 (w.antisymm' (by linarith))
  refine ⟨fun i hi => ?_, fun hc => ?_⟩
  · have r := h0 i (mem_univ _)
    rw [if_neg (by omega)] at r
    have : P i = 0 := dotProduct_self_eq_zero.1 <| show (P * Pᵀ) i i = 0 by rw [a1, a2, r]
    ext j
    rw [← a3]
    simp [mul_apply, this]
  · have r := h0 ⟨0, by omega⟩ (mem_univ _)
    simp [P, mul_apply, hc, show 0 < l from h1] at r

end OMA.P_mo_256897_c2

open OMA.P_mo_256897_c2 OMA.S_mo_256897_c2 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_256897_c2.main := by
  intro n k l h1 h2 h3
  have ro : (of (opt n l)).rank = l := rk (opt_gram n l) (fun i => by simp) (by omega)
  refine ⟨of (mat n k l h2),
    (rank_iff _).2 (rk (mat_gram h1 h2) (fun i => by split_ifs <;> simp <;> omega) h3.le),
    ⟨of (opt n l), ro, fun N hN => Real.sqrt_le_sqrt (key h1 h2 h3 N hN).1⟩,
    fun N ⟨hr, hm⟩ h hh ⟨_, hm'⟩ => ?_⟩
  obtain ⟨hz, this⟩ := (key h1 h2 h3 N hr).2 ((Real.sqrt_le_sqrt_iff (by positivity)).1 (hm _ ro))
  obtain ⟨q, hq⟩ := Function.ne_iff.1 this
  -- perturb the zero row `l` of `N`
  let D : Matrix (Fin n) (Fin l) ℝ := single ⟨l, by omega⟩ q 1
  have hD : Nᵀ * D = 0 := by
    ext a b
    by_cases b = q <;> simp [D, *]
  have hD' : Dᵀ * N = 0 := by simpa using congrArg transpose hD
  have hr' (t : ℝ) : (N + t • D).rank = l := by
    refine (rank_le_width _).antisymm (le_of_eq_of_le ?_ (rank_mul_le_right Nᵀ _))
    simp [Matrix.mul_add, hD, rank_transpose_mul_self, hr]
  have d0 : deriv (fun t : ℝ => E h (of (mat n k l h2)) (N + t • D)) 0 = 0 :=
    IsLocalMin.deriv_eq_zero <| Filter.Eventually.of_forall fun t => by
      simpa using (Real.sqrt_le_sqrt_iff (by positivity)).1 (hm' _ (hr' t))
  simp only [E, sub_sq, sq (tensorSum _ _ _), sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum,
    inner_pow] at d0
  simp (disch := fun_prop) [Matrix.mul_add, Matrix.add_mul, hD, hD', deriv_fun_add, deriv_fun_sub,
    deriv_fun_sum, deriv_fun_pow] at d0
  have κ (a b) : ((of (mat n k l h2))ᵀ * D) a b = if q = b then mat n k l h2 ⟨l, by omega⟩ a else 0 := by
    simp [D, mul_apply, single_apply, ite_and]
  simp [κ] at d0
  have c (a : Fin k) (ha : a.1 = 0 ∨ a.1 = l) :
      ((of (mat n k l h2))ᵀ * N) a q = mat n k l h2 ⟨0, by omega⟩ a * N ⟨0, by omega⟩ q := by
    rw [mul_apply]
    refine sum_eq_single (⟨0, by omega⟩ : Fin n) (fun b _ hb => ?_) (by simp)
    have hb' : b.1 ≠ 0 := fun h => hb (Fin.ext h)
    obtain h | h := lt_or_ge b.1 l
    · simp [mat, hb', h.ne, show b.1 < k by omega, Fin.ext_iff, show a.1 ≠ b.1 by omega]
    · simp [hz b h]
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 3 := ⟨h - 3, by omega⟩
  simp [c, mat, show l ≠ 0 by omega, Pi.single_apply, mul_sub, sum_sub_distrib] at d0
  refine mul_ne_zero (show (m : ℝ) + 3 ≠ 0 by positivity) (mul_ne_zero (pow_ne_zero (m + 2) hq)
    (sub_pos.2 <| show (6 : ℝ) ^ (m + 1) < 8 ^ (m + 1) by apply pow_lt_pow_left₀ <;> norm_num).ne') ?_
  rw [mul_pow, mul_pow] at d0
  linear_combination (1/24 : ℝ) * d0
