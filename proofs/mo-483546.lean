import OMAStatements.S_mo_483546

section

open Polynomial Matrix Paraunitary Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp] theorem evalMatrix_mul (z : ℂ) (A B : Matrix n n ℂ[X]) :
    evalMatrix z (A*B) = evalMatrix z A * evalMatrix z B :=
  Matrix.map_mul (f := evalRingHom z)

theorem eval_det (z : ℂ) (A : Matrix n n ℂ[X]) : (evalMatrix z A).det = eval z A.det :=
  ((evalRingHom z).map_det A).symm

theorem det_constMatrix (A : Matrix n n ℂ) : (constMatrix A).det = C A.det :=
  (RingHom.map_det C A).symm

theorem constant_of_invertible_start (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A)
    (inv : (evalMatrix 0 A).det ≠ 0) : A = constMatrix (evalMatrix 1 A) := by
  ext1 i j
  obtain ⟨⟨a,b⟩, -, hm⟩ := Finset.univ.exists_max_image
    (fun p : n × n => (A p.1 p.2).natDegree) ⟨(i,j), Finset.mem_univ _⟩
  let D := (A a b).natDegree
  replace hm (i j : n) : (A i j).natDegree ≤ D := hm (i,j) (Finset.mem_univ _)
  have zero : D = 0 := by
    by_contra nz
    let R : Matrix n n ℂ[X] := of fun i j => reflect D ((A j i).map (starRingEnd ℂ))
    have product : A * R = (X : ℂ[X])^D • 1 := by
      ext1 i j
      refine eq_of_infinite_eval_eq _ _ ((Set.infinite_of_injOn_mapsTo (t := unitCircle)
        (f := fun x : ℝ => (⟨x, √(1-x^2)⟩ : ℂ)) (fun _ _ _ _ h => congrArg re h) (fun x hx => by
          have := Real.sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [hx.1, hx.2])
          simp [unitCircle, Complex.ext_iff, ← sq, this, mul_comm])
        (Set.Icc_infinite zero_lt_one)).mono fun z hz => ?_)
      have hz' : z * star z = 1 := (mul_comm _ _).trans hz
      let _ : Invertible (star z) := ⟨z, hz', hz⟩
      have r : evalMatrix z R = z^D • (evalMatrix z A)ᴴ := by
        ext i j
        change eval z (R i j) = z^D * star (eval z (A j i))
        rw [← show eval z (R i j) * star z^D = star (eval z (A j i)) from
          (eval₂_reflect_mul_pow (RingHom.id ℂ) (star z) D _ (natDegree_map_le.trans (hm j i))).trans
            (eval_map_apply (starRingEnd ℂ) z), mul_left_comm, ← mul_pow, hz', one_pow, mul_one]
      change evalMatrix z (A*R) i j = evalMatrix z ((X : ℂ[X])^D • 1) i j
      rw [evalMatrix_mul, r, Matrix.mul_smul, (h z hz).1]
      simp [evalMatrix, one_apply, apply_ite (eval z)]
    have q : evalMatrix 0 A * evalMatrix 0 R = 0 := by
      rw [← evalMatrix_mul, product]
      ext; simp [evalMatrix, zero_pow nz]
    have r0 := congrFun₂ ((((isUnit_iff_isUnit_det _).2 inv.isUnit).mul_right_eq_zero).1 q) b a
    simp [evalMatrix, R, ← coeff_zero_eq_eval_zero, coeff_reflect, D] at r0
    exact nz (by simp [D, r0])
  change _ = C (eval 1 (A i j))
  rw [eq_C_of_natDegree_le_zero ((hm i j).trans_eq zero), eval_C]

theorem determinant_nonzero (A : Matrix n n ℂ[X]) (h : unitaryOnCircle A) : A.det ≠ 0 := by
  intro z
  have := congrArg det (h 1 (by simp [unitCircle])).1
  simp [eval_det, z] at this

@[simp] theorem proj_sq (P : RankOne n) : P.proj * P.proj = P.proj := by
  simp [RankOne.proj, vecMulVec_mul_vecMulVec, P.normalized]

theorem eval_delay (P : RankOne n) (z : ℂ) : evalMatrix z (delay P) = 1 - P.proj + z • P.proj := by
  ext; simp [delay, evalMatrix, constMatrix, mul_comm z]

theorem delay_det (P : RankOne n) : (delay P).det = X := by
  rw [show delay P = 1 + replicateCol Unit ((X-1 : ℂ[X]) • (C ∘ P.column)) * replicateRow Unit (C ∘ P.row) by
    ext1 i j; simp [delay, constMatrix, RankOne.proj, mul_apply, vecMulVec_apply, one_apply, apply_ite C]; ring,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, ← RingHom.map_dotProduct, P.normalized]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_483546.main := by
  intro n _ _ A h
  induction hk : A.det.natDegree generalizing A with
  | zero =>
    have e := constant_of_invertible_start A h (by
      rw [eval_det, ← coeff_zero_eq_eval_zero, ← hk, coeff_natDegree, Ne, leadingCoeff_eq_zero]
      exact determinant_nonzero A h)
    refine ⟨⟨[], rfl, by simpa using e⟩, by rw [pow_zero, mul_one, ← det_constMatrix, ← e], fun i j => ?_⟩
    rw [e]
    exact (natDegree_C _).le
  | succ k ih =>
    obtain ⟨P, hP⟩ : ∃ P : RankOne n, evalMatrix 0 A * P.proj = 0 := by
      obtain ⟨x, nonzero, kernel⟩ := exists_mulVec_eq_zero_iff.2 (show (evalMatrix 0 A).det = 0 by
        by_contra hn
        rw [constant_of_invertible_start A h hn, det_constMatrix, natDegree_C] at hk
        omega)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 nonzero
      have s0 : 0 < ∑ i, normSq (x i) := Finset.sum_pos' (fun _ _ => normSq_nonneg _)
        ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩
      have e : star x ⬝ᵥ x = (∑ i, normSq (x i) : ℝ) := by
        simp [dotProduct, normSq_eq_conj_mul_self]
      refine ⟨⟨x, (star x ⬝ᵥ x)⁻¹ • star x, ?_, ?_⟩, ?_⟩
      · rw [smul_dotProduct]
        exact inv_mul_cancel₀ (e ▸ mod_cast s0.ne')
      · ext
        simp [e, vecMulVec_apply]
        ring
      · simp [RankOne.proj, mul_vecMulVec, kernel]
    obtain ⟨B, rfl⟩ : ∃ B, B * delay P = A := by
      choose S hS using fun i j => show X ∣ (A * constMatrix P.proj) i j by
        simpa [X_dvd_iff, coeff_zero_eq_eval_zero, mul_apply, eval_finsetSum, constMatrix, evalMatrix]
          using congrFun₂ hP i j
      set Q := constMatrix P.proj
      have QQ : Q * Q = Q := by simp [Q, constMatrix, ← Matrix.map_mul]
      have e : (X : ℂ[X]) • of S = A * Q := by ext1 i j; exact (hS i j).symm
      refine ⟨A * (1 - Q) + of S * Q, ?_⟩
      rw [show delay P = 1 - Q + (X : ℂ[X]) • Q by simp [delay, Q, constMatrix, Matrix.map_sub]]
      simp [add_mul, mul_add, mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.smul_mul, QQ, e]
    have hB : unitaryOnCircle B := fun z hz => by
      have u := (h z hz).1
      have d : evalMatrix z (delay P) * (evalMatrix z (delay P))ᴴ = 1 := by
        simp [eval_delay, add_mul, mul_add, sub_mul, mul_sub, smul_smul, show P.projᴴ = P.proj from P.hermitian,
          show (starRingEnd ℂ) z * z = 1 from hz]
      rw [evalMatrix_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (evalMatrix z (delay P)), d,
        Matrix.one_mul] at u
      exact ⟨u, mul_eq_one_comm.1 u⟩
    rw [det_mul, delay_det, natDegree_mul_X (determinant_nonzero B hB)] at hk
    obtain ⟨⟨F, l, e⟩, d, b⟩ := ih B hB (Nat.succ.inj hk)
    have ev : evalMatrix 1 (B * delay P) = evalMatrix 1 B := by simp [eval_delay]
    refine ⟨⟨F ++ [P], by simp [l], by simp [ev, ← Matrix.mul_assoc, ← e]⟩,
      by rw [det_mul, delay_det, d, ev, pow_succ, mul_assoc], fun i j => ?_⟩
    rw [mul_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_mul_le_of_le (b i l) ?_
    simp [delay, constMatrix]
    compute_degree

end
