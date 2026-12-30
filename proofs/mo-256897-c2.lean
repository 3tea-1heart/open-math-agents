import OMAStatements.S_mo_256897_c2

namespace OMA.P_mo_256897_c2
open OMA.S_mo_256897_c2 Matrix

lemma rank_iff {n l : ℕ} (N : Matrix (Fin n) (Fin l) ℝ) :
    N.rank = l ↔ LinearIndependent ℝ (fun i : Fin l => fun r : Fin n => N r i) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols,
    Fintype.card_fin]
  exact eq_comm

lemma li_iff {n l : ℕ} (N : Matrix (Fin n) (Fin l) ℝ) :
    LinearIndependent ℝ (fun i : Fin l => fun r : Fin n => N r i) ↔
      ∀ c : Fin l → ℝ, (∀ r, ∑ i, N r i * c i = 0) → ∀ i, c i = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro H c hc
    apply H c
    funext r
    simpa [Finset.sum_apply, mul_comm] using hc r
  · intro H c hc
    apply H c
    intro r
    have := congrFun hc r
    simpa [Finset.sum_apply, mul_comm] using this

/-- the orthogonal projection onto the column space -/
lemma proj {n l : ℕ} (N : Matrix (Fin n) (Fin l) ℝ) (hN : N.rank = l) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ P * P = P ∧ P * N = N ∧ P.trace = l ∧
      ∀ i, (∀ j, N i j = 0) → P i i = 0 := by
  have hu : IsUnit (Nᵀ * N) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    have := (rank_iff (Nᵀ * N)).1 (by rw [Matrix.rank_transpose_mul_self]; exact hN)
    exact this
  have hd : IsUnit (Nᵀ * N).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have h1 := Matrix.nonsing_inv_mul _ hd
  have h2 := Matrix.mul_nonsing_inv _ hd
  refine ⟨N * (Nᵀ * N)⁻¹ * Nᵀ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · calc _ = N * ((Nᵀ * N)⁻¹ * (Nᵀ * N)) * (Nᵀ * N)⁻¹ * Nᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2]; simp
  · intro i hi
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [hi j, zero_mul]

lemma trace_sq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

lemma lower {n l : ℕ} (d : Fin n → ℝ) (N : Matrix (Fin n) (Fin l) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (h1 : Pᵀ = P) (h2 : P * P = P) (h3 : P * N = N) :
    ∑ i, d i ^ 2 * (1 - P i i) ≤ ∑ i, ∑ j, (Matrix.diagonal d - N * Nᵀ) i j ^ 2 := by
  set A := Matrix.diagonal d - N * Nᵀ with hA
  have h4 : Nᵀ * P = Nᵀ := by
    conv_rhs => rw [← h3, Matrix.transpose_mul, h1]
  have hB : A * (1 - P) = Matrix.diagonal d * (1 - P) := by
    rw [hA, Matrix.sub_mul]
    have : N * Nᵀ * (1 - P) = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_sub, h4, Matrix.mul_one, sub_self, Matrix.mul_zero]
    rw [this, sub_zero]
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2]; simp
  have hQt : (1 - P)ᵀ = 1 - P := by rw [Matrix.transpose_sub, h1, Matrix.transpose_one]
  have e1 : A * Aᵀ = (A * P) * (A * P)ᵀ + A * (1 - P) * Aᵀ := by
    rw [Matrix.transpose_mul, h1, ← Matrix.mul_assoc, Matrix.mul_assoc A P P, h2,
      ← Matrix.add_mul, ← Matrix.mul_add]; simp
  have e2 : (A * (1 - P) * Aᵀ) = Matrix.diagonal d * (1 - P) * Matrix.diagonal d := by
    calc A * (1 - P) * Aᵀ = A * ((1 - P) * (1 - P)) * Aᵀ := by rw [hQ]
      _ = (A * (1 - P)) * (A * (1 - P))ᵀ := by
        rw [Matrix.transpose_mul, hQt]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * ((1 - P) * (1 - P)) * Matrix.diagonal d := by
        rw [hB, Matrix.transpose_mul, hQt, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ]
  have e3 : (Matrix.diagonal d * (1 - P) * Matrix.diagonal d).trace = ∑ i, d i ^ 2 * (1 - P i i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.sub_apply, Matrix.one_apply_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← trace_sq, e1, Matrix.trace_add, e2, e3, trace_sq]
  have : 0 ≤ ∑ i, ∑ j, (A * P) i j ^ 2 := by positivity
  linarith

/-- the example -/
noncomputable def mat (n k l : ℕ) : Matrix (Fin n) (Fin k) ℝ := fun i j =>
  if i.1 = 0 then (if j.1 = 0 then 8 else if j.1 = l then 6 else 0)
  else if i.1 = l then (if j.1 = 0 then 3 else if j.1 = l then -4 else 0)
  else if i.1 = j.1 then (if i.1 < l then 10 else 5) else 0

noncomputable def dd (n k l : ℕ) : Fin n → ℝ := fun i =>
  if i.1 < l then 100 else if i.1 < k then 25 else 0

section
variable {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k)
include h1 h2

lemma row0 (i : Fin n) (hi : i.1 = 0) (c : Fin k → ℝ) :
    ∑ j, mat n k l i j * c j = 8 * c ⟨0, by omega⟩ + 6 * c ⟨l, h2⟩ := by
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨l, h2⟩ (by simp; omega)]
  · simp [mat, hi, show l ≠ 0 by omega]
  · rintro j - ⟨a, b⟩
    simp only [ne_eq, Fin.ext_iff] at a b
    simp [mat, hi, a, b]
  · simp
  · simp

lemma rowl (i : Fin n) (hi : i.1 = l) (c : Fin k → ℝ) :
    ∑ j, mat n k l i j * c j = 3 * c ⟨0, by omega⟩ - 4 * c ⟨l, h2⟩ := by
  rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin k) ⟨l, h2⟩ (by simp; omega)]
  · simp [mat, hi, show l ≠ 0 by omega]; ring
  · rintro j - ⟨a, b⟩
    simp only [ne_eq, Fin.ext_iff] at a b
    simp [mat, hi, a, b, show l ≠ 0 by omega]
  · simp
  · simp

omit h1 h2 in
lemma rowo (i : Fin n) (hi : i.1 ≠ 0) (hi' : i.1 ≠ l) (hk : i.1 < k) (c : Fin k → ℝ) :
    ∑ j, mat n k l i j * c j = (if i.1 < l then 10 else 5) * c ⟨i.1, hk⟩ := by
  rw [Finset.sum_eq_single (⟨i.1, hk⟩ : Fin k)]
  · simp [mat, hi, hi']
  · intro j _ a
    have : i.1 ≠ j.1 := fun h => a (Fin.ext h.symm)
    simp [mat, hi, hi', this]
  · simp

lemma rowz (i : Fin n) (hk : ¬ i.1 < k) (c : Fin k → ℝ) :
    ∑ j, mat n k l i j * c j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have := j.2
  simp [mat, show i.1 ≠ 0 by omega, show i.1 ≠ l by omega, show i.1 ≠ j.1 by omega]

lemma mat_li (h3 : k < n) : LinearIndependent ℝ (fun i : Fin k => fun r : Fin n => mat n k l r i) := by
  rw [li_iff]
  intro c hc
  have a := hc ⟨0, by omega⟩
  have b := hc ⟨l, by omega⟩
  rw [row0 h1 h2 _ rfl] at a
  rw [rowl h1 h2 _ rfl] at b
  intro i
  by_cases hi : i.1 = 0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; linarith
  by_cases hi' : i.1 = l
  · rw [show i = ⟨l, h2⟩ from Fin.ext hi']; linarith
  have e := hc ⟨i.1, by omega⟩
  rw [rowo (⟨i.1, by omega⟩ : Fin n) hi hi' i.2] at e
  rcases mul_eq_zero.1 e with e | e
  · split_ifs at e <;> norm_num at e
  · exact e

lemma gram : mat n k l * (mat n k l)ᵀ = Matrix.diagonal (dd n k l) := by
  ext i i'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hii : i = i' ↔ i.1 = i'.1 := Fin.ext_iff
  by_cases hi : i.1 = 0
  · rw [row0 h1 h2 i hi]
    simp only [mat, Matrix.diagonal_apply, dd, hii, hi]
    split_ifs <;> first | omega | norm_num
  by_cases hi' : i.1 = l
  · rw [rowl h1 h2 i hi']
    simp only [mat, Matrix.diagonal_apply, dd, hii, hi']
    split_ifs <;> first | omega | norm_num
  by_cases hk : i.1 < k
  · rw [rowo i hi hi' hk]
    simp only [mat, Matrix.diagonal_apply, dd, hii]
    split_ifs <;> first | omega | norm_num
  · rw [rowz h1 h2 i hk]
    simp only [Matrix.diagonal_apply, dd]
    split_ifs <;> first | omega | norm_num

end

/-- squared distance in terms of inner products -/
lemma inner_pow {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) :
    ∑ a : Fin h → Fin n, tensorSum M h a * tensorSum N h a = ∑ i, ∑ j, (∑ r, M r i * N r j) ^ h := by
  simp only [tensorSum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← Finset.prod_mul_distrib]
  rw [← Fin.prod_const h (∑ r, M r i * N r j), Finset.prod_univ_sum]
  simp

noncomputable def E {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ)
    (N : Matrix (Fin n) (Fin l) ℝ) : ℝ :=
  ∑ a : Fin h → Fin n, (tensorSum M h a - tensorSum N h a) ^ 2

lemma E_eq {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) (h : ℕ) :
    E h M N = ∑ i, ∑ j, (∑ r, M r i * M r j) ^ h - 2 * ∑ i, ∑ j, (∑ r, M r i * N r j) ^ h
      + ∑ i, ∑ j, (∑ r, N r i * N r j) ^ h := by
  rw [← inner_pow, ← inner_pow, ← inner_pow, E, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma E_two {n k l : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) :
    E 2 M N = ∑ i, ∑ j, (M * Mᵀ - N * Nᵀ) i j ^ 2 := by
  rw [E, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  simp [tensorSum, Matrix.mul_apply, Fin.prod_univ_two]

lemma isMin_iff {n k l : ℕ} (h : ℕ) (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin n) (Fin l) ℝ) :
    IsMinimizer h M N ↔ N.rank = l ∧ ∀ N' : Matrix (Fin n) (Fin l) ℝ, N'.rank = l →
      E h M N ≤ E h M N' := by
  have : ∀ N' : Matrix (Fin n) (Fin l) ℝ, frobDist h M N ≤ frobDist h M N' ↔ E h M N ≤ E h M N' := by
    intro N'
    exact Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun a _ => sq_nonneg _)
  simp only [IsMinimizer, this]

/-- the order 2 optimum -/
noncomputable def opt (n l : ℕ) : Matrix (Fin n) (Fin l) ℝ := fun i j => if i.1 = j.1 then 10 else 0

lemma opt_rank {n l : ℕ} (h : l < n) : (opt n l).rank = l := by
  rw [rank_iff, li_iff]
  intro c hc i
  have := hc ⟨i.1, by omega⟩
  rw [Finset.sum_eq_single i] at this
  · simpa [opt] using this
  · intro j _ a
    have : i.1 ≠ j.1 := fun h => a (Fin.ext h.symm)
    simp [opt, this]
  · simp

lemma opt_gram {n l : ℕ} : opt n l * (opt n l)ᵀ =
    Matrix.diagonal (fun i : Fin n => if i.1 < l then (100 : ℝ) else 0) := by
  ext i i'
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases hi : i.1 < l
  · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin l)]
    · simp only [opt, hi, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · intro j _ a
      have : i.1 ≠ j.1 := fun h => a (Fin.ext h.symm)
      simp [opt, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j _
      have := j.2
      simp [opt, show i.1 ≠ j.1 by omega]

noncomputable def low (n k l : ℕ) : Fin n → ℝ := fun i => if i.1 < l then 0 else dd n k l i

lemma E_opt {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) :
    E 2 (mat n k l) (opt n l) = ∑ i, low n k l i ^ 2 := by
  rw [E_two, gram h1 h2, opt_gram]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, low, dd]
    split_ifs <;> norm_num
  · intro j _ a
    simp [Matrix.diagonal_apply_ne _ a.symm]
  · simp

lemma sum_ind {n l : ℕ} (h : l < n) : ∑ i : Fin n, (if i.1 < l then (1 : ℝ) else 0) = l := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < l then (1 : ℝ) else 0) n, ← Finset.sum_filter,
    Finset.sum_const, show (Finset.range n).filter (· < l) = Finset.range l by
      ext; simp; omega]
  simp

lemma key {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) (h3 : k < n) (N : Matrix (Fin n) (Fin l) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (a1 : Pᵀ = P) (a2 : P * P = P) (a3 : P * N = N)
    (a4 : P.trace = l) :
    (∀ i, 0 ≤ P i i ∧ P i i ≤ 1) ∧
    ∑ i, low n k l i ^ 2 + 9375 * ∑ i : Fin n, (if i.1 < l then 1 - P i i else 0)
      ≤ E 2 (mat n k l) N := by
  have hp : ∀ i, P i i = ∑ j, P i j ^ 2 := by
    intro i
    conv_lhs => rw [← a2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]; congr 1
    conv_lhs => rw [← a1, Matrix.transpose_apply]
  have hp1 : ∀ i, 0 ≤ P i i ∧ P i i ≤ 1 := by
    intro i
    have h0 : P i i ^ 2 ≤ P i i := by
      conv_rhs => rw [hp]
      exact Finset.single_le_sum (f := fun j => P i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    constructor <;> nlinarith [sq_nonneg (P i i)]
  refine ⟨hp1, ?_⟩
  have L := lower (dd n k l) N P a1 a2 a3
  rw [← gram h1 h2, ← E_two] at L
  refine le_trans ?_ L
  have hs : ∑ i : Fin n, 625 * ((if i.1 < l then (1 : ℝ) else 0) - P i i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_ind (by omega)]
    have : ∑ i, P i i = l := a4
    rw [this]; ring
  rw [Finset.mul_sum, ← add_zero (∑ i, low n k l i ^ 2 + _), ← hs, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := hp1 i
  simp only [low, dd]
  split_ifs <;> nlinarith

lemma opt_min {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) (h3 : k < n) :
    IsMinimizer 2 (mat n k l) (opt n l) := by
  rw [isMin_iff]
  refine ⟨opt_rank (by omega), fun N hN => ?_⟩
  obtain ⟨P, a1, a2, a3, a4, -⟩ := proj N hN
  obtain ⟨hp, hk⟩ := key h1 h2 h3 N P a1 a2 a3 a4
  rw [E_opt h1 h2]
  have : 0 ≤ ∑ i : Fin n, (if i.1 < l then 1 - P i i else 0) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have := hp i
    split_ifs <;> linarith
  linarith

lemma min_shape {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) (h3 : k < n) (N : Matrix (Fin n) (Fin l) ℝ)
    (hN : IsMinimizer 2 (mat n k l) N) :
    (∀ i : Fin n, l ≤ i.1 → ∀ j, N i j = 0) ∧ ∃ j, N ⟨0, by omega⟩ j ≠ 0 := by
  rw [isMin_iff] at hN
  obtain ⟨P, a1, a2, a3, a4, a5⟩ := proj N hN.1
  obtain ⟨hp, hk⟩ := key h1 h2 h3 N P a1 a2 a3 a4
  have hle := hN.2 _ (opt_rank (n := n) (l := l) (by omega))
  rw [E_opt h1 h2] at hle
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (if i.1 < l then 1 - P i i else 0) := by
    intro i _
    have := hp i
    split_ifs <;> linarith
  have h0 : ∑ i : Fin n, (if i.1 < l then 1 - P i i else 0) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn)
  have hone := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0
  have hz : ∑ i : Fin n, (if i.1 < l then 0 else P i i) = 0 := by
    have e : ∑ i : Fin n, (if i.1 < l then 0 else P i i) =
        ∑ i, P i i - ∑ i : Fin n, (if i.1 < l then (1 : ℝ) else 0)
          + ∑ i : Fin n, (if i.1 < l then 1 - P i i else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have t : ∑ i, P i i = l := a4
    rw [e, h0, t, sum_ind (by omega)]; ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (by
    intro i _
    have := hp i
    split_ifs <;> linarith)).1 hz
  constructor
  · intro i hi j
    have q := hzero i (Finset.mem_univ _)
    rw [if_neg (by omega)] at q
    have hq : ∑ j, P i j ^ 2 = 0 := by
      rw [← q]
      conv_rhs => rw [← a2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]; congr 1
      conv_rhs => rw [← a1, Matrix.transpose_apply]
    have hq' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (P i j))).1 hq
    rw [← a3, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pow_eq_zero_iff (two_ne_zero) |>.1 (hq' m hm), zero_mul]
  · by_contra hc
    push Not at hc
    have q := hone ⟨0, by omega⟩ (Finset.mem_univ _)
    rw [if_pos (by show 0 < l; omega), a5 _ hc] at q
    norm_num at q

lemma not_min {n k l : ℕ} (h1 : 1 ≤ l) (h2 : l < k) (h3 : k < n) (N : Matrix (Fin n) (Fin l) ℝ)
    (hr : N.rank = l) (hz : ∀ i : Fin n, l ≤ i.1 → ∀ j, N i j = 0)
    (q : Fin l) (hq : N ⟨0, by omega⟩ q ≠ 0) (h : ℕ) (hh : 2 < h) :
    ¬ IsMinimizer h (mat n k l) N := by
  rw [isMin_iff]
  rintro ⟨-, hm⟩
  set M := mat n k l with hM
  let L : Fin n := ⟨l, by omega⟩
  have hL : ∀ j, N L j = 0 := hz L le_rfl
  -- the perturbation
  let N' : ℝ → Matrix (Fin n) (Fin l) ℝ := fun t i j => N i j + if i = L ∧ j = q then t else 0
  have hr' : ∀ t, (N' t).rank = l := by
    intro t
    rw [rank_iff, li_iff] at hr ⊢
    intro c hc
    apply hr c
    intro r
    by_cases hrL : r = L
    · rw [hrL]; exact Finset.sum_eq_zero fun j _ => by rw [hL, zero_mul]
    · simpa [N', hrL] using hc r
  have g1 : ∀ t i j, ∑ r, M r i * N' t r j = ∑ r, M r i * N r j + if j = q then t * M L i else 0 := by
    intro t i j
    simp only [N', mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single L]
    · simp [mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  have g2 : ∀ t i j, ∑ r, N' t r i * N' t r j =
      ∑ r, N r i * N r j + if i = q ∧ j = q then t ^ 2 else 0 := by
    intro t i j
    rw [← Finset.sum_add_sum_compl {L}, ← Finset.sum_add_sum_compl {L} (fun r => N r i * N r j)]
    have : ∑ r ∈ ({L} : Finset (Fin n))ᶜ, N' t r i * N' t r j = ∑ r ∈ ({L} : Finset (Fin n))ᶜ, N r i * N r j := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have : r ≠ L := by simpa using hr
      simp [N', this]
    rw [this]
    simp only [Finset.sum_singleton, N', hL]
    by_cases a : i = q <;> by_cases b : j = q <;> simp [a, b] <;> ring
  let f : ℝ → ℝ := fun t => E h M (N' t)
  have hmin : ∀ t, f 0 ≤ f t := by
    intro t
    have : N' 0 = N := by ext i j; simp [N']
    simp only [f, this]
    exact hm _ (hr' t)
  have hder : HasDerivAt f (- 2 * ∑ i, (h : ℝ) * (∑ r, M r i * N r q) ^ (h - 1) * M L i) 0 := by
    have e : f = fun t => ∑ i, ∑ j, (∑ r, M r i * M r j) ^ h
        - 2 * ∑ i, ∑ j, (∑ r, M r i * N r j + if j = q then t * M L i else 0) ^ h
        + ∑ i, ∑ j, (∑ r, N r i * N r j + if i = q ∧ j = q then t ^ 2 else 0) ^ h := by
      funext t
      simp only [f, E_eq, g1, g2]
    rw [e]
    have d1 : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, (∑ r, M r i * N r j + if j = q then t * M L i else 0) ^ h)
        (∑ i, ∑ j, if j = q then (h : ℝ) * (∑ r, M r i * N r q) ^ (h - 1) * M L i else 0) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      by_cases a : j = q
      · subst a
        simp only [if_true]
        have := (((hasDerivAt_id (0 : ℝ)).mul_const (M L i)).const_add (∑ r, M r i * N r j)).fun_pow h
        simpa using this
      · simp only [a, if_false]
        exact hasDerivAt_const _ _
    have d2 : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, (∑ r, N r i * N r j + if i = q ∧ j = q then t ^ 2 else 0) ^ h)
        (∑ i : Fin l, ∑ j : Fin l, 0) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      by_cases a : i = q ∧ j = q
      · simp only [a, and_self, if_true]
        have := (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add (∑ r, N r q * N r q)).fun_pow h
        simpa using this
      · simp only [a, if_false]
        exact hasDerivAt_const _ _
    have := ((d1.const_mul 2).const_sub (∑ i, ∑ j, (∑ r, M r i * M r j) ^ h)).add d2
    refine this.congr_deriv ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]
    ring
  have hloc : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
  have h0 := hloc.hasDerivAt_eq_zero hder
  -- evaluate the derivative
  have ev : ∑ i, (h : ℝ) * (∑ r, M r i * N r q) ^ (h - 1) * M L i
      = h * (3 * (8 * N ⟨0, by omega⟩ q) ^ (h - 1) - 4 * (6 * N ⟨0, by omega⟩ q) ^ (h - 1)) := by
    have r1 := rowl h1 h2 L rfl (fun i => (h : ℝ) * (∑ r, M r i * N r q) ^ (h - 1))
    have c : ∀ (j : Fin k) (v : ℝ), (j.1 = 0 ∨ j.1 = l) → M ⟨0, by omega⟩ j = v →
        ∑ r, M r j * N r q = v * N ⟨0, by omega⟩ q := by
      intro j v hj hv
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n), hv]
      · intro b _ hb
        have hb' : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        by_cases hbl : l ≤ b.1
        · rw [hz b hbl, mul_zero]
        · have : b.1 ≠ j.1 := by omega
          simp [hM, mat, hb', show b.1 ≠ l by omega, this]
      · simp
    rw [c ⟨0, by omega⟩ 8 (Or.inl rfl) (by simp [hM, mat]),
      c ⟨l, h2⟩ 6 (Or.inr rfl) (by simp [hM, mat, show l ≠ 0 by omega])] at r1
    calc _ = ∑ i, M L i * ((h : ℝ) * (∑ r, M r i * N r q) ^ (h - 1)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [r1]; ring
  rw [ev] at h0
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 3 := ⟨h - 3, by omega⟩
  set x := N ⟨0, by omega⟩ q
  have hlt : (6 : ℝ) ^ (m + 1) < 8 ^ (m + 1) := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hfin : ((m + 3 : ℕ) : ℝ) * x ^ (m + 2) * (24 * (8 ^ (m + 1) - 6 ^ (m + 1))) = 0 := by
    have : m + 3 - 1 = m + 2 := by omega
    rw [this, mul_pow, mul_pow] at h0
    have e8 : (8 : ℝ) ^ (m + 2) = 8 * 8 ^ (m + 1) := by ring
    have e6 : (6 : ℝ) ^ (m + 2) = 6 * 6 ^ (m + 1) := by ring
    rw [e8, e6] at h0
    linear_combination (-1 / 2) * h0
  have p1 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have p2 : x ^ (m + 2) ≠ 0 := pow_ne_zero _ hq
  have p3 : (24 * ((8 : ℝ) ^ (m + 1) - 6 ^ (m + 1))) ≠ 0 := by
    have : 0 < (8 : ℝ) ^ (m + 1) - 6 ^ (m + 1) := by linarith
    positivity
  exact mul_ne_zero (mul_ne_zero p1 p2) p3 hfin

end OMA.P_mo_256897_c2

open OMA.P_mo_256897_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_256897_c2.main := by
  intro n k l h1 h2 h3
  refine ⟨mat n k l, mat_li h1 h2 h3, ⟨opt n l, opt_min h1 h2 h3⟩, fun N hN h hh => ?_⟩
  obtain ⟨hz, q, hq⟩ := min_shape h1 h2 h3 N hN
  exact not_min h1 h2 h3 N hN.1 hz q hq h hh
