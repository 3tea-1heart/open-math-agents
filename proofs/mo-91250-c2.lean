import OMAStatements.S_mo_91250_c2

namespace OMA.P_mo_91250_c2
open Matrix Finset OMA.S_mo_91250_c2

lemma hadamard_ineq : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    M.det ^ 2 ≤ ∏ i, ∑ j, M i j ^ 2 := by
  intro n M
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (M i)
  have h := (b.toBasis.orientation).abs_volumeForm_apply_le v
  rw [(b.toBasis.orientation).volumeForm_robust b rfl] at h
  have e : b.toBasis.det v = M.det := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  rw [e] at h
  calc M.det ^ 2 = |M.det| ^ 2 := (sq_abs _).symm
    _ ≤ (∏ i, ‖v i‖) ^ 2 := by gcongr
    _ = _ := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp [v]

def border {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  fun i j => Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * C i' j') j) i

lemma border_det {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    (border C).det = (-2) ^ k * C.det := by
  let B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
    fun i j => Fin.cases 1 (fun i' => Fin.cases 0 (fun j' => (-2) * C i' j') j) i
  have h : (border C).det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cases 0 (fun _ => 1)) 0 rfl ?_
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [border, B]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [border, B]
      · simp [border, B]; ring
  rw [h, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have : (B.submatrix (Fin.succAbove 0) Fin.succ) = (-2 : ℝ) • C := by
    ext i j
    rfl
  rw [this, Matrix.det_smul]
  simp [B]

lemma sub_bound {n k : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (i0 j0 : Fin n) (b : ℝ) (hb : 1 ≤ b)
    (hP : ∀ i j, (i ≠ i0 ∨ j ≠ j0) → P i j = 0 ∨ P i j = 1) (h0 : P i0 j0 = b)
    (r c : Fin k → Fin n) (hr : Function.Injective r) (hc : Function.Injective c) :
    4 ^ k * (P.submatrix r c).det ^ 2 ≤ (k+1 : ℝ) ^ k * (k + 1 + ((2*b-1)^2 - 1)) := by
  set M := (2*b-1)^2 - 1 with hM
  have hM0 : 0 ≤ M := by rw [hM]; nlinarith
  have h1 := hadamard_ineq _ (border (P.submatrix r c))
  rw [border_det, mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at h1
  norm_num at h1
  refine h1.trans ?_
  rw [Fin.prod_univ_succ]
  have e0 : ∑ j, border (P.submatrix r c) 0 j ^ 2 = (k+1 : ℝ) := by simp [border]
  have key : ∀ i j, (border (P.submatrix r c) (Fin.succ i) (Fin.succ j)) ^ 2
      = 1 + if r i = i0 ∧ c j = j0 then M else 0 := by
    intro i j
    simp only [border, Fin.cases_succ, submatrix_apply]
    split_ifs with h
    · rw [h.1, h.2, h0, hM]; ring
    · rcases hP (r i) (c j) (by tauto) with h | h <;> rw [h] <;> norm_num
  have e1 : ∀ i, ∑ j, border (P.submatrix r c) (Fin.succ i) j ^ 2
      ≤ (k+1 : ℝ) + if r i = i0 then M else 0 := by
    intro i
    rw [Fin.sum_univ_succ]
    simp only [key, Finset.sum_add_distrib]
    have : ∑ j, (if r i = i0 ∧ c j = j0 then M else 0) ≤ if r i = i0 then M else 0 := by
      split_ifs with h
      · simp only [h, true_and]
        by_cases hj : ∃ j, c j = j0
        · obtain ⟨j, hj⟩ := hj
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro j' _ hne
            rw [if_neg]; intro h'; exact hne (hc (h'.trans hj.symm))
          · simp
        · push Not at hj
          simp [hj, hM0]
      · simp [h]
    simp [border] at this ⊢
    linarith
  rw [e0]
  have e2 : ∏ i, ∑ j, border (P.submatrix r c) (Fin.succ i) j ^ 2
      ≤ ∏ i, ((k+1 : ℝ) + if r i = i0 then M else 0) :=
    Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun i _ => e1 i)
  have hk1 : (0:ℝ) < k + 1 := by positivity
  by_cases hi : ∃ i, r i = i0
  · obtain ⟨i, hi⟩ := hi
    have e3 : ∏ i, ((k+1 : ℝ) + if r i = i0 then M else 0) = (k+1+M) * (k+1)^(k-1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos hi]
      congr 1
      rw [Finset.prod_congr rfl (g := fun _ => (k+1 : ℝ))]
      · simp
      · intro i' hi'
        rw [if_neg, add_zero]
        intro h; exact (Finset.ne_of_mem_erase hi') (hr (h.trans hi.symm))
    have hk : k ≠ 0 := by rintro rfl; exact i.elim0
    rw [e3] at e2
    calc _ ≤ (k+1 : ℝ) * ((k+1+M) * (k+1)^(k-1)) := by gcongr
      _ = _ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp [pow_succ]; ring
  · push Not at hi
    simp only [hi, if_false, add_zero] at e2
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e2
    calc _ ≤ (k+1 : ℝ) * (k+1)^k := by gcongr
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def Had (N : ℕ) : Prop := ∃ H : Matrix (Fin N) (Fin N) ℝ,
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (N : ℝ) • 1

lemma had_two_mul {N : ℕ} (h : Had N) : Had (2 * N) := by
  obtain ⟨H, h1, h2⟩ := h
  let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hT : T * Tᵀ = (2:ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hT1 : ∀ i j, T i j = 1 ∨ T i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [T]
  refine ⟨(kroneckerMap (· * ·) T H).submatrix finProdFinEquiv.symm finProdFinEquiv.symm, ?_, ?_⟩
  · intro i j
    simp only [submatrix_apply, kroneckerMap_apply]
    rcases hT1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 with a | a <;>
    rcases h1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 with b | b <;>
    rw [a, b] <;> norm_num
  · rw [transpose_submatrix, submatrix_mul_equiv, ← kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      hT, h2, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    ext i j
    simp only [submatrix_apply, Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
    simp

lemma had_pow (m : ℕ) : Had (2 ^ m) := by
  induction m with
  | zero => 
    rw [pow_zero]
    refine ⟨Matrix.of fun _ _ => 1, by simp, ?_⟩
    ext i j
    rw [Matrix.mul_apply, Subsingleton.elim i j]
    simp
  | succ m ih => rw [pow_succ, mul_comm]; exact had_two_mul ih

lemma had_norm {n : ℕ} (hn : 3 ≤ n) (h : Had (n+1)) : ∃ H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = ((n+1 : ℕ) : ℝ) • 1 ∧ (∀ j, H 0 j = 1) ∧
    (∀ i, H i 0 = 1) ∧ ∃ i j : Fin n, H i.succ j.succ = 1 := by
  obtain ⟨G, h1, h2⟩ := h
  have sq : ∀ i j, G i j * G i j = 1 := by
    intro i j; rcases h1 i j with a | a <;> rw [a] <;> norm_num
  let H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => G i j * G 0 j * (G i 0 * G 0 0)
  have a1 : ∀ i j, H i j = 1 ∨ H i j = -1 := by
    intro i j
    rcases h1 i j with a | a <;> rcases h1 0 j with b | b <;> rcases h1 i 0 with c | c <;>
      rcases h1 0 0 with d | d <;> simp only [H, a, b, c, d] <;> norm_num
  have a2 : H * Hᵀ = ((n+1 : ℕ) : ℝ) • 1 := by
    ext i j
    have := congrFun (congrFun h2 i) j
    rw [Matrix.mul_apply] at this ⊢
    simp only [transpose_apply] at this ⊢
    have e : ∑ x, H i x * H j x = (G i 0 * G j 0) * ∑ x, G i x * G j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [H]
      linear_combination (G i x * G j x * G i 0 * G j 0) * (G 0 0 * G 0 0 * sq 0 x + sq 0 0)
    rw [e, this]
    by_cases hij : i = j
    · subst hij; rw [sq, one_mul]
    · simp [Matrix.one_apply, hij]
  have a3 : ∀ j, H 0 j = 1 := by
    intro j; simp only [H]; rw [sq, sq]; norm_num
  have a4 : ∀ i, H i 0 = 1 := by
    intro i; simp only [H]; linear_combination G 0 0 * G 0 0 * sq i 0 + sq 0 0
  refine ⟨H, a1, a2, a3, a4, ⟨0, by omega⟩, ?_⟩
  by_contra hcon
  push Not at hcon
  have := congrFun (congrFun a2 (Fin.succ ⟨0, by omega⟩)) 0
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
  have hm : ∀ j : Fin n, H (Fin.succ ⟨0, by omega⟩) j.succ = -1 := fun j => (a1 _ _).resolve_left (hcon j)
  simp only [transpose_apply, a3, a4, hm] at this
  simp [Matrix.one_apply] at this
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma num (M : ℝ) (hM : 0 ≤ M) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ k n : ℕ, 1 ≤ k → k < n → N = n + 1 →
    (n:ℝ) * (k * Real.log (k+1) + Real.log (k+1+M)) < k * ((n+1) * Real.log (n+1)) := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((8*M+8)*(9*M+8) + 16 * M + 8)
  refine ⟨N0, ?_⟩
  rintro N hN k n hk hkn rfl
  have hN' : ((8*M+8)*(9*M+8) + 16 * M + 8) ≤ (n:ℝ) + 1 := by
    refine hN0.trans ?_; exact_mod_cast hN
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkn' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
  set q : ℝ := k + 1 with hq
  have hq2 : 2 ≤ q := by linarith
  have hlogN : 0 < Real.log ((n:ℝ)+1) := Real.log_pos (by linarith)
  have hn0 : (0:ℝ) < n := by linarith
  have hkq : (k:ℝ) = q - 1 := by rw [hq]; ring
  by_cases hs : q * (q + M) < n + 1
  · have h1 : Real.log q + Real.log (q+M) < Real.log (n+1) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_lt_log (by positivity) hs
    have h2 : 0 ≤ Real.log (q+M) := Real.log_nonneg (by linarith)
    have h3 : (k:ℝ) * Real.log q + Real.log (q+M) ≤ k * (Real.log q + Real.log (q+M)) := by
      nlinarith
    have h4 : (k:ℝ) * Real.log q + Real.log (q+M) < k * Real.log (n+1) :=
      h3.trans_lt (by gcongr)
    calc _ < (n:ℝ) * (k * Real.log (n+1)) := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (by linarith : (0:ℝ) < k) hlogN]
  · push Not at hs
    have hqQ : 8*M+8 ≤ q := by
      by_contra hc
      push Not at hc
      have : q * (q+M) ≤ (8*M+8)*(9*M+8) := by
        apply mul_le_mul <;> linarith
      linarith
    have l1 : Real.log q ≤ q/2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < q/2 by linarith)
      rw [Real.log_div (by positivity) (by norm_num)] at this
      have := Real.log_two_lt_d9
      linarith
    have l2 : Real.log (q+M) ≤ Real.log q + M / q := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (q+M)/q by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have : (q+M)/q - 1 = M/q := by field_simp; ring
      linarith
    have l3 : ((n:ℝ)+1-q) ≤ (n+1) * (Real.log (n+1) - Real.log q) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < q/((n:ℝ)+1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h
      have h' := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n+1 by positivity)
      have : ((n:ℝ)+1) * (q/((n:ℝ)+1) - 1) = q - (n+1) := by field_simp
      linarith
    have l4 : (n:ℝ) * (M/q) < ((n:ℝ)+1-q) * (q/4) := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hd : 1 ≤ (n:ℝ)+1-q := by linarith
      by_cases hh : ((n:ℝ)+1)/2 ≤ q
      · have : (n:ℝ) * M < q/4*q := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hd) (show 0 ≤ q/4*q by positivity)]
      · push Not at hh
        have h1 : 2*M < q/4*q := by nlinarith
        have h2 : ((n:ℝ)+1)/2 ≤ (n:ℝ)+1-q := by linarith
        nlinarith [mul_le_mul h2 h1.le (by positivity) (by linarith)]
    have l5 : ((n:ℝ)+1-q) * (q/4) ≤ ((n:ℝ)+1-q) * (k - Real.log q) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [hkq]; linarith
    have l6 := mul_le_mul_of_nonneg_left l3 (show (0:ℝ) ≤ k by positivity)
    have l7 := mul_le_mul_of_nonneg_left l2 hn0.le
    rw [hkq] at *
    nlinarith


lemma family (b : ℝ) (hb : 1 ≤ b) : ∃ n : ℕ, 0 < n ∧ ∃ A B : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, A i j = 0 ∨ A i j = 1) ∧ (∀ i j, B i j = 0 ∨ B i j = b) ∧ ¬ HasLargeSubmatrix A B := by
  set M := (2*b-1)^2 - 1 with hM
  have hM0 : 0 ≤ M := by rw [hM]; nlinarith
  obtain ⟨N0, hN0⟩ := num M hM0
  obtain ⟨N1, hN1⟩ := exists_nat_gt b
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ (N0 + N1 + 2) = n + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hbig : N0 + N1 + 2 < n + 1 := hn ▸ Nat.lt_two_pow_self
  have hn3 : 3 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ (N0 + N1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨H, h1, h2, h3, h4, i1, j1, h5⟩ := had_norm hn3 (hn ▸ had_pow (N0 + N1 + 2))
  have hbN : b < (n:ℝ) + 1 := by
    have : (N1:ℝ) < n + 1 := by exact_mod_cast (by omega : N1 < n + 1)
    linarith
  have hNpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => (1 - H i.succ j.succ) / 2
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = i1 ∧ j = j1 then b else 0
  have hA : ∀ i j, A i j = 0 ∨ A i j = 1 := by
    intro i j; rcases h1 i.succ j.succ with a | a <;> simp only [A, a] <;> norm_num
  have hB : ∀ i j, B i j = 0 ∨ B i j = b := by
    intro i j; simp only [B]; split_ifs <;> simp
  have hAB : ∀ i j, (A + B) i j = A i j + if i = i1 ∧ j = j1 then b else 0 := fun _ _ => rfl
  have bA : border A = H := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [border, h3]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [border, h4]
      · simp only [border, Fin.cases_succ, A]; ring
  have dH : H.det ^ 2 = ((n:ℝ)+1) ^ (n+1) := by
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at this
    simp at this
    rw [sq, this]
  have dA : 4 ^ n * A.det ^ 2 = ((n:ℝ)+1) ^ (n+1) := by
    rw [← dH, ← bA, border_det, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hdetH : H.det ≠ 0 := by
    intro h; rw [h] at dH
    have : (0:ℝ) < ((n:ℝ)+1) ^ (n+1) := by positivity
    simp at dH; linarith
  have hdetA : A.det ≠ 0 := by
    intro h; rw [← bA, border_det, h] at hdetH; simp at hdetH
  have dP : (A + B).det = A.det * (1 - 2 * b / (n+1)) := by
    have e : border (A + B) = H + replicateCol Unit (Pi.single i1.succ (-2*b)) *
        replicateRow Unit (Pi.single j1.succ (1:ℝ)) := by
      rw [← bA]
      ext i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [border, Pi.single_apply]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [border, Pi.single_apply]
        · simp only [border, Fin.cases_succ, hAB, Finset.univ_unique,
            Finset.sum_singleton, replicateCol_apply, replicateRow_apply, Pi.single_apply, Fin.succ_inj]
          by_cases hi : i' = i1 <;> by_cases hj : j' = j1 <;> simp [hi, hj] <;> ring
    have hinv : H⁻¹ = (1/((n:ℝ)+1)) • Hᵀ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_smul, h2, smul_smul]
      push_cast
      rw [one_div_mul_cancel hNpos.ne', one_smul]
    have := Matrix.det_add_replicateCol_mul_replicateRow (ι := Unit) (A := H)
      (isUnit_iff_ne_zero.2 hdetH) (Pi.single i1.succ (-2*b)) (Pi.single j1.succ (1:ℝ))
    rw [← e, border_det, hinv, ← bA, border_det, bA] at this
    have e2 : (1 + replicateRow Unit (Pi.single j1.succ (1:ℝ)) * ((1/((n:ℝ)+1)) • Hᵀ) *
        replicateCol Unit (Pi.single i1.succ (-2*b))).det = 1 - 2 * b / (n+1) := by
      rw [Matrix.det_unique, Matrix.add_apply, Matrix.mul_apply]
      simp [Matrix.mul_apply, Pi.single_apply, h5]
      ring
    rw [e2, mul_assoc] at this
    exact mul_left_cancel₀ (by positivity) this
  refine ⟨n, by omega, A, B, hA, hB, ?_⟩
  rintro ⟨k, hk, r, c, hr, hc, hle⟩
  have hkn : k ≤ n := by simpa using Fintype.card_le_of_injective r hr
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hX : 0 < |A.det| := abs_pos.2 hdetA
  rcases hkn.eq_or_lt with rfl | hlt
  · have hr' : Function.Bijective r := Finite.injective_iff_bijective.1 hr
    have hc' : Function.Bijective c := Finite.injective_iff_bijective.1 hc
    have e : |((A + B).submatrix r c).det| = |(A + B).det| :=
      Matrix.abs_det_submatrix_equiv_equiv (Equiv.ofBijective r hr') (Equiv.ofBijective c hc') (A + B)
    rw [e, dP, abs_mul] at hle
    have hlt : |1 - 2 * b / ((k:ℝ)+1)| < 1 := by
      have : 0 < b / ((k:ℝ)+1) := by positivity
      have : b / ((k:ℝ)+1) < 1 := (div_lt_one hNpos).2 hbN
      rw [mul_div_assoc, abs_lt]; constructor <;> linarith
    have : (|A.det| * |1 - 2 * b / ((k:ℝ)+1)|) ^ (1/(k:ℝ)) < |A.det| ^ (1/(k:ℝ)) := by
      apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
      nlinarith
    linarith
  · have hP : ∀ i j, (i ≠ i1 ∨ j ≠ j1) → (A + B) i j = 0 ∨ (A + B) i j = 1 := by
      intro i j hij
      have : B i j = 0 := by simp only [B]; rw [if_neg]; tauto
      rw [Matrix.add_apply, this, add_zero]; exact hA i j
    have hP0 : (A + B) i1 j1 = b := by
      have : A i1 j1 = 0 := by simp only [A, h5]; norm_num
      rw [hAB, this]; simp
    have hs := sub_bound (A + B) i1 j1 b hb hP hP0 r c hr hc
    rw [← hM] at hs
    set Y := |((A + B).submatrix r c).det| with hYdef
    have hY : 0 < Y := by
      rcases (abs_nonneg ((A + B).submatrix r c).det).eq_or_lt with h | h
      · rw [hYdef, ← h, Real.zero_rpow (by positivity)] at hle
        have : 0 < |A.det| ^ (1/(n:ℝ)) := by positivity
        linarith
      · exact h
    rw [← sq_abs, ← hYdef] at hs
    rw [← sq_abs] at dA
    have g1 := congrArg Real.log dA
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at g1
    have g2 := Real.log_le_log (by positivity) hs
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at g2
    have g3 := Real.log_le_log (by positivity) hle
    rw [Real.log_rpow hX, Real.log_rpow hY, one_div_mul_eq_div, one_div_mul_eq_div,
      div_le_div_iff₀ hnR hkR] at g3
    have g4 := hN0 (n+1) (by omega) k n hk hlt rfl
    push_cast at g1 g2
    have g5 := mul_le_mul_of_nonneg_left g2 hnR.le
    have g6 := congrArg (fun x => (k:ℝ) * x) g1
    nlinarith

end OMA.P_mo_91250_c2

open OMA.S_mo_91250_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_91250_c2.main := by
  constructor
  · intro K hK hcl
    obtain ⟨n, hn, A, B, hA, hB, hno⟩ := OMA.P_mo_91250_c2.family (K + 1) (by linarith)
    refine hno (hcl n hn A B ?_ ?_ ?_)
    · intro i j; rcases hA i j with h | h <;> rw [h] <;> norm_num
    · intro i j; rcases hB i j with h | h <;> rw [h]; linarith
    · intro i j hne r s
      rw [(hB i j).resolve_left hne]
      rcases hA r s with h | h <;> rw [h] <;> linarith
  · intro hcl
    obtain ⟨n, hn, A, B, hA, hB, hno⟩ := OMA.P_mo_91250_c2.family 2 (by norm_num)
    refine hno (hcl n hn A B hA ?_)
    intro i j
    rcases hB i j with h | h <;> rw [h]
    · exact ⟨le_rfl, 0, by norm_num⟩
    · exact ⟨by norm_num, 1, by norm_num⟩
