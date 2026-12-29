import OMAReductions.R_oeis_a356490_R1_H1_R2

-- Reduction oeis-a356490.R1.H1.R2.H3.R1 of step oeis-a356490.R1.H1.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a356490_R1_H1_R2_H3_R1

open Matrix OMA.S_oeis_a356490

-- Perturb both endpoint diagonal entries by x. The linear coefficient is twice
-- the adjacent determinant. The quadratic coefficient is the interior determinant.
-- Fold the perturbed matrix across its center and compare at x = 0, 1 and -1.
-- The odd order gives the adjacent identity, and the even order gives a square.
-- The reindexing adapts det_odd_index from the imported reduction by @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de1c0326febfcae1f471530ab7f0f5eaa7b4239c/reductions/oeis-a356490.R1.H1.R2.lean

private lemma det_diag {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i : Fin (n+1)) (x : ℤ) :
    (A + single i i x).det = A.det + x * (A.submatrix i.succAbove i.succAbove).det := by
  have sub (j : Fin (n+1)) :
      (A + single i i x).submatrix i.succAbove j.succAbove =
        A.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [(i.succAbove_ne a).symm]
  rw [det_succ_row _ i, det_succ_row A i]
  simp_rw [sub, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [← two_mul, pow_mul]
  · intro j _ h
    simp [Ne.symm h]
  · simp

private lemma change_ends (n : ℕ) (x : ℤ) :
    let i := Fin.last (n+1)
    (M (n+2) + single i i x + single 0 0 x).det =
      (M (n+2)).det + 2*x*(M (n+1)).det + x^2*(M n).det := by
  intro i
  have first (r : ℕ) :
      (M (r+1)).submatrix Fin.castSucc Fin.castSucc = M r := by
    ext u v
    simp [M]
  have last :
      (M (n+2) + single i i x).submatrix Fin.succ Fin.succ =
        M (n+1) + single (Fin.last n) (Fin.last n) x := by
    ext u v
    simp [M, single_apply, i, Fin.ext_iff]
  rw [det_diag, det_diag, Fin.succAbove_zero, last, det_diag]
  simp only [i, Fin.succAbove_last, first]
  ring

private lemma edge_difference (n : ℕ) (hn : 0 < n) :
    let i := Fin.last n
    (M (n+1) + single i i 1 + single 0 0 1).det -
      (M (n+1) + single i i (-1) + single 0 0 (-1)).det = 4 * (M n).det := by
  cases n with
  | zero => omega
  | succ n =>
    dsimp only
    rw [change_ends n 1, change_ends n (-1)]
    ring

-- The indexing follows det_odd_index in the imported reduction.
private lemma edge_fold (r : ℕ) (x : ℤ) :
    let m := r+1
    let n := (m+1)+r
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*m-i.val-j.val) : ℤ)
    let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (m-i.val) : ℤ)
    let D := M m - B
    let T := M m + B - u * uᵀ
    (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).det =
      2 * (D + single 0 0 x).det * (T + single 0 0 x).det := by
  intro m n B u D T
  let e : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (n+1) :=
    (Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans finSumFinEquiv
  have left (i : Fin m) : (e (.inl (.inl i)) : ℕ) = i := rfl
  have center (i : Fin 1) : (e (.inl (.inr i)) : ℕ) = m := by
    change m + (i : ℕ) = m
    omega
  have right (i : Fin m) : (e (.inr i) : ℕ) = 2 * m - (i : ℕ) := by
    change m + 1 + (m - ((i : ℕ) + 1)) = _
    omega
  have hM : (M (n+1)).submatrix e e =
      fromBlocks (fromBlocks (M m) u uᵀ (fun _ _ => 2))
        (fromRows B uᵀ) (fromCols B u) (M m) := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [Matrix.fromBlocks, Matrix.fromRows, Matrix.fromCols, Sum.elim, M, B, u, left, center, right]
    case inr.inr =>
      apply congrArg (Nat.nth Nat.Prime)
      have h : ((2 * m - (i : ℕ) : ℕ) : ℤ) - ((2 * m - (j : ℕ) : ℕ) : ℤ) =
          -((i : ℤ) - j) := by omega
      rw [h, Int.natAbs_neg]
    all_goals
      apply congrArg (Nat.nth Nat.Prime)
      omega
  have h0 : (0 : Fin (n+1)) = e (.inl (.inl 0)) := by apply Fin.ext; rw [left]; rfl
  have hn : Fin.last n = e (.inr 0) := by
    apply Fin.ext
    rw [right, Fin.val_last, Fin.val_zero]
    dsimp [n,m]
    omega
  let A := M m + single 0 0 x
  have hP : (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).submatrix e e =
      fromBlocks (fromBlocks A u uᵀ (fun _ _ => 2))
        (fromRows B uᵀ) (fromCols B u) A := by
    rw [hn, h0]
    ext i j
    have he := congrArg (fun W => W i j) hM
    simp only [Matrix.submatrix_apply] at he
    simp only [Matrix.submatrix_apply, Matrix.add_apply, he]
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [A, Matrix.single_apply, Matrix.fromBlocks, Sum.elim]
  rw [← Matrix.det_submatrix_equiv_self e, hP]
  refine (A356.det_centrosymm_blocks A B u uᵀ (fun _ _ => 2)).trans ?_
  rw [PrimeToeplitzOdd.centered_det]
  rw [show A - B = D + single 0 0 x by dsimp [A,D]; abel,
    show A + B - u * uᵀ = T + single 0 0 x by dsimp [A,T]; abel]
  ring

private lemma adjacent_identity (r : ℕ) :
    let m := r+1
    let B : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*m-i.val-j.val) : ℤ)
    let u : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (m-i.val) : ℤ)
    let D := M m - B
    let T := M m + B - u * uᵀ
    let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-i.val-j.val) : ℤ)
    let v : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (r-i.val) : ℤ)
    (M (m+m)).det = (M r - C).det * T.det + D.det * (M r + C - v * vᵀ).det := by
  intro m B u D T C v
  have hB (i j : Fin r) : B i.succ j.succ = C i j := by
    simp only [B, C, Matrix.of_apply, Fin.val_succ]
    congr 2
    dsimp [m]
    omega
  have hu (i : Fin r) (j : Fin 1) : u i.succ j = v i j := by
    simp [u, v, m]
  have hM (i j : Fin r) : M m i.succ j.succ = M r i j := by simp [M]
  have hD : D.submatrix Fin.succ Fin.succ = M r - C := by
    ext i j
    simp only [D, Matrix.submatrix_apply, Matrix.sub_apply, hB, hM]
  have hT : T.submatrix Fin.succ Fin.succ = M r + C - v * vᵀ := by
    ext i j
    simp only [T, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, hB, hM, hu]
  let n := (m+1)+r
  have hn : n = m+m := by dsimp [n,m]; omega
  have h := edge_difference n (by dsimp [n]; omega)
  have hf (x : ℤ) :
      (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).det =
      2 * (D.det + x * (M r - C).det) * (T.det + x * (M r + C - v * vᵀ).det) := by
    refine (edge_fold r x).trans ?_
    change 2 * (D + single 0 0 x).det * (T + single 0 0 x).det = _
    rw [det_diag, det_diag, Fin.succAbove_zero, hD, hT]
  dsimp only at h
  rw [hf 1, hf (-1), hn] at h
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  linear_combination -h


private lemma mirrored_blocks {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (fromBlocks A B B A).det = (A-B).det * (A+B).det := by
  let U := fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 1 (1 : Matrix (Fin m) (Fin m) ℤ)
  have h : fromBlocks A B B A * U = U * fromBlocks (A+B) B 0 (A-B) := by
    dsimp [U]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp [add_comm]
  have hU : U.det = 1 := by simp [U]
  have e := congrArg Matrix.det h
  rw [det_mul, det_mul, hU, one_mul, mul_one, det_fromBlocks_zero₂₁] at e
  exact e.trans (mul_comm _ _)

private lemma edge_even (r : ℕ) (x : ℤ) :
    let m := r+1
    let n := m+r
    let R : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*m-1-i.val-j.val) : ℤ)
    (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).det =
      ((M m - R) + single 0 0 x).det * ((M m + R) + single 0 0 x).det := by
  intro m n R
  let e : Fin m ⊕ Fin m ≃ Fin (n+1) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have left (i : Fin m) : (e (.inl i) : ℕ) = i := rfl
  have right (i : Fin m) : (e (.inr i) : ℕ) = 2*m-1-i.val := by
    change m + (m - ((i : ℕ)+1)) = _
    omega
  have hM : (M (n+1)).submatrix e e = fromBlocks (M m) R R (M m) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [M, R, Matrix.fromBlocks, Sum.elim, left, right]
    case inr.inr =>
      apply congrArg (Nat.nth Nat.Prime)
      have h : ((2*m-1-i.val : ℕ) : ℤ) - ((2*m-1-j.val : ℕ) : ℤ) =
          -((i : ℤ) - j) := by omega
      rw [h, Int.natAbs_neg]
    all_goals
      apply congrArg (Nat.nth Nat.Prime)
      omega
  have h0 : (0 : Fin (n+1)) = e (.inl 0) := by apply Fin.ext; rw [left]; rfl
  have hn : Fin.last n = e (.inr 0) := by
    apply Fin.ext
    rw [right, Fin.val_last, Fin.val_zero]
    dsimp [n,m]
    omega
  let A := M m + single 0 0 x
  have hP : (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).submatrix e e =
      fromBlocks A R R A := by
    rw [hn, h0]
    ext i j
    have he := congrArg (fun W => W i j) hM
    simp only [Matrix.submatrix_apply] at he
    simp only [Matrix.submatrix_apply, Matrix.add_apply, he]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [A, Matrix.single_apply, Matrix.fromBlocks, Sum.elim]
  rw [← Matrix.det_submatrix_equiv_self e, hP, mirrored_blocks]
  rw [show A - R = M m - R + single 0 0 x by dsimp [A]; abel,
    show A + R = M m + R + single 0 0 x by dsimp [A]; abel]

private lemma square_gap (r : ℕ) :
    IsSquare ((M ((r+1)+r)).det ^ 2 - (M ((r+1)+(r+1))).det * (M (r+r)).det) := by
  let m := r+1
  let n := m+r
  let R : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*m-1-i.val-j.val) : ℤ)
  let F := M m - R
  let G := M m + R
  let a := (F.submatrix Fin.succ Fin.succ).det
  let b := (G.submatrix Fin.succ Fin.succ).det
  have hf (x : ℤ) :
      (M (n+1) + single (Fin.last n) (Fin.last n) x + single 0 0 x).det =
      (F.det + x*a) * (G.det + x*b) := by
    refine (edge_even r x).trans ?_
    change (F + single 0 0 x).det * (G + single 0 0 x).det = _
    rw [det_diag, det_diag, Fin.succAbove_zero]
  have hh : (M (n+1)).det = F.det * G.det := by simpa using hf 0
  have h (x : ℤ) : (M (n+1)).det + 2*x*(M n).det + x^2*(M (r+r)).det =
      (F.det + x*a) * (G.det + x*b) := by
    refine Eq.trans ?_ (hf x)
    have hn : r+r = n-1 := by dsimp [n,m]; omega
    rw [hn]
    have hn0 : 0 < n := by dsimp [n,m]; omega
    generalize n = l at hn0 ⊢
    cases l with
    | zero => omega
    | succ l => exact (change_ends l x).symm
  have cross : F.det * b + a * G.det = 2 * (M n).det := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination h (-1) - h 1
  have interior : (M (r+r)).det = a*b := by
    linear_combination h 1 - hh + cross
  change IsSquare ((M n).det ^ 2 - (M (n+1)).det * (M (r+r)).det)
  rw [hh, interior]
  refine ⟨(M n).det - F.det * b, ?_⟩
  linear_combination -(F.det * b) * cross


private lemma fold_even (m : ℕ) :
    let R : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*m-1-i.val-j.val) : ℤ)
    (M (m+m)).det = (M m - R).det * (M m + R).det := by
  intro R
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have left (i : Fin m) : (e (.inl i) : ℕ) = i := rfl
  have right (i : Fin m) : (e (.inr i) : ℕ) = 2*m-1-i.val := by
    change m + (m - ((i : ℕ)+1)) = _
    omega
  rw [← Matrix.det_submatrix_equiv_self e, ← mirrored_blocks]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [M, R, Matrix.fromBlocks, Sum.elim, left, right]
  case inr.inr =>
    apply congrArg (Nat.nth Nat.Prime)
    have h : ((2*m-1-i.val : ℕ) : ℤ) - ((2*m-1-j.val : ℕ) : ℤ) =
        -((i : ℤ) - j) := by omega
    rw [h, Int.natAbs_neg]
  all_goals
    apply congrArg (Nat.nth Nat.Prime)
    omega

private lemma first_order :
    let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*2-i.val-j.val) : ℤ)
    (M 2 - B).det.natAbs ≠ 1 := by
  intro B
  norm_num [Matrix.det_fin_two, Matrix.sub_apply, M, B, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven]


private lemma gap_in_halves (r : ℕ) :
    let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-i.val-j.val) : ℤ)
    let v : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (r-i.val) : ℤ)
    let R : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-1-i.val-j.val) : ℤ)
    let a := (M r - C).det
    let b := (M r + C - v * vᵀ).det
    let q := (M r - R).det * (M r + R).det
    IsSquare ((2*a*b)^2 - (M ((r+1)+(r+1))).det*q) := by
  intro C v R a b q
  have h := square_gap r
  have he : (M (r+r)).det = q := fold_even r
  have ho : (M ((r+1)+r)).det = 2*a*b := PrimeToeplitzOdd.odd_factorization r
  rwa [ho, he] at h

-- Both tests involve matrices of order 2*k-1 and primes of index at most
-- 4*k-2. Neither test needs the last two primes or a finite-field witness.
-- At k = 1 the difference test would fail, so we handle it by first_order.

/-- Exclude the sum discriminant on the shorter prefix. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
    let r := 2*k-1
    let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-i.val-j.val) : ℤ)
    let v : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (r-i.val) : ℤ)
    let R : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-1-i.val-j.val) : ℤ)
    let a := (M r - C).det
    let b := (M r + C - v * vᵀ).det
    let q := (M r - R).det * (M r + R).det
    let e : ℤ := if k % 2 = 0 then 1 else -1
    ¬ IsSquare ((2*a*b)^2 - (a*e + b)*q)

/-- Exclude the difference discriminant on the shorter prefix. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
    let r := 2*k-1
    let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-i.val-j.val) : ℤ)
    let v : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ =>
      (Nat.nth Nat.Prime (r-i.val) : ℤ)
    let R : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      (Nat.nth Nat.Prime (2*r-1-i.val-j.val) : ℤ)
    let a := (M r - C).det
    let b := (M r + C - v * vᵀ).det
    let q := (M r - R).det * (M r + R).det
    let e : ℤ := if k % 2 = 0 then 1 else -1
    ¬ IsSquare ((2*a*b)^2 - (a*e - b)*q)

theorem main : H1 → H2 → OMA.R_oeis_a356490_R1_H1_R2.H3 := by
  intro hplus hminus k hk
  by_cases hk1 : k = 1
  · subst k
    intro m B u D T s _ _
    have hD : D.det.natAbs ≠ 1 := first_order
    obtain ⟨p, hp, v, hv, hz⟩ := (OMA.R_oeis_a356490_R1_H1_R2.singular_over_prime_iff D).mpr hD
    exact ⟨p, hp, v, hv, Or.inl hz⟩
  have hk2 : 2 ≤ k := by omega
  let r := 2*k-1
  have hm : 2*k = r+1 := by dsimp [r]; omega
  rw [hm]
  intro m B u D T s _ h256
  by_cases hd : D.det.natAbs = 1
  · by_cases ht : T.det.natAbs = 1
    · exfalso
      let C : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
        (Nat.nth Nat.Prime (2*r-i.val-j.val) : ℤ)
      let v : Matrix (Fin r) (Fin 1) ℤ := Matrix.of fun i _ =>
        (Nat.nth Nat.Prime (r-i.val) : ℤ)
      let R : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
        (Nat.nth Nat.Prime (2*r-1-i.val-j.val) : ℤ)
      let a := (M r - C).det
      let b := (M r + C - v * vᵀ).det
      let q := (M r - R).det * (M r + R).det
      let e : ℤ := if k % 2 = 0 then 1 else -1
      have hs : IsSquare ((2*a*b)^2 - (M (m+m)).det*q) := gap_in_halves r
      have he : (M (m+m)).det = a*T.det + D.det*b := adjacent_identity r
      have heT : T.det = e := by
        by_cases h : k % 2 = 0 <;> simp only [e, h, if_true, if_false] at h256 ⊢ <;> omega
      rw [he, heT] at hs
      rcases (show D.det = 1 ∨ D.det = -1 by omega) with h|h
      · rw [h, one_mul] at hs
        exact hplus k hk2 hs
      · rw [h, neg_one_mul, ← sub_eq_add_neg] at hs
        exact hminus k hk2 hs
    · obtain ⟨p, hp, v, hv, hz⟩ := (OMA.R_oeis_a356490_R1_H1_R2.singular_over_prime_iff T).mpr ht
      exact ⟨p, hp, v, hv, Or.inr hz⟩
  · obtain ⟨p, hp, v, hv, hz⟩ := (OMA.R_oeis_a356490_R1_H1_R2.singular_over_prime_iff D).mpr hd
    exact ⟨p, hp, v, hv, Or.inl hz⟩

end OMA.R_oeis_a356490_R1_H1_R2_H3_R1
