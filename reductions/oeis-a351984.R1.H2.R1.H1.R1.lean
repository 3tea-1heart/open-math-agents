import OMAReductions.R_oeis_a351984_R1_H2_R1

-- Reduction oeis-a351984.R1.H2.R1.H1.R1 of step oeis-a351984.R1.H2.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a351984_R1_H2_R1_H1_R1

open Finset
/- Spectral exclusions and a diagonal test for symmetric binary maximizers.
Theorems restricted127 and diagonal127 prove H1 and H2. The remaining
integer orbit classification H3 is open.

Source: https://oeis.org/A351984 (Stefano Spezia), A005312 for scores.
Source for the earlier exact census and order-ten benchmark:
https://github.com/ajghergich/math-is-hard/tree/34d4d46fc4fe873e0d013cc12b7039e2b0a9acd1/results/symmetric-binary-inverse-10
Credit: @PaulClark4AWC for the imported integer score formula, @Aranduil
for the parent orbit reduction and @perturbedmuffin for the earlier
row/column local search in the project notes. The seven matrices below
come from a separate search and are checked by integer inverse certificates.
The scores are lower bounds. No optimality assumption enters the proof.

Border J-2A by ones to form a sign matrix H. The squared eigenvalues
sum to (n+1)^2 and have product 4^n det(A)^2. Deleting a least one
bounds its reciprocal by AM-GM. Deleting it and any second one bounds
all other reciprocals. The inverse block gives score(A) ≤ 4 score(H).
-/

open OMA.S_oeis_a351984
open OMA.R_oeis_a351984_R1

-- Eliminate the upper right block of H * H⁻¹. The two equations
-- in the right column give the inverse of the Schur complement directly.
private theorem corner127 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin 1) (Fin n) ℝ) (C : Matrix (Fin n) (Fin 1) ℝ)
    (inv : IsUnit A.det) :
    let H := Matrix.fromBlocks 1 B C (C * B + (-2:ℝ) • A)
    IsUnit H.det → (-2:ℝ) • H⁻¹.toBlocks₂₂ = A⁻¹ := by
  intro H h
  have eq : Matrix.fromBlocks 1 B C (C * B + (-2:ℝ) • A) * H⁻¹ =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) :=
    (H.mul_nonsing_inv h).trans Matrix.fromBlocks_one.symm
  rw [← Matrix.fromBlocks_toBlocks H⁻¹, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj] at eq
  obtain ⟨_,top,_,bot⟩ := eq
  rw [Matrix.one_mul] at top
  rw [Matrix.add_mul, Matrix.mul_assoc, ← add_assoc, ← Matrix.mul_add, top,
    Matrix.mul_zero, zero_add, Matrix.smul_mul] at bot
  calc
    _ = A⁻¹ * ((-2:ℝ) • (A * H⁻¹.toBlocks₂₂)) := by
      rw [Matrix.mul_smul, A.nonsing_inv_mul_cancel_left _ inv]
    _ = A⁻¹ := by rw [bot, Matrix.mul_one]

private theorem cornersum127 {n : ℕ} (Y : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ) :
    (∑ i, ∑ j, (Y.toBlocks₂₂ i j)^2) ≤ ∑ i, ∑ j, (Y i j)^2 := by
  rw [Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (by positivity) (sum_le_sum ?_)
  intro i _
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (by positivity)

-- Border a binary matrix by a row and column of ones. Its Schur
-- complement is exactly -2 times the original matrix.
theorem border127 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (sym : ∀ i j, A i j = A j i) (bin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (inv : A.det ≠ 0) :
    ∃ H : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ, H.IsHermitian ∧
      H.det^2 = (4:ℝ)^n * A.det^2 ∧
      (∑ i, ∑ j, (H i j)^2) = ((n:ℝ)+1)^2 ∧
      (∑ i, ∑ j, (A⁻¹ i j)^2) ≤ 4 * (∑ i, ∑ j, (H⁻¹ i j)^2) := by
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ => 1
  let C : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let H := Matrix.fromBlocks 1 B C (C * B + (-2:ℝ) • A)
  have ones (i j : Fin n) : (C*B) i j = 1 := by
    simp [C,B,Matrix.mul_apply]
  have det : H.det = (-2:ℝ)^n * A.det := by
    unfold H
    rw [Matrix.det_fromBlocks_one₁₁, add_sub_cancel_left, Matrix.det_smul, Fintype.card_fin]
  refine ⟨H,?_,?_,?_,?_⟩
  · refine Matrix.isHermitian_fromBlocks_iff.mpr ⟨Matrix.isHermitian_one,?_,?_,?_⟩
    · ext i j; simp [B,C]
    · ext i j; simp [B,C]
    · unfold Matrix.IsHermitian
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply, ones,
        Matrix.smul_apply, sym j i]
  · rw [det, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  · have sign (i j : Fin 1 ⊕ Fin n) : (H i j)^2 = 1 := by
      rcases i with i|i <;> rcases j with j|j
      · simp [H, Subsingleton.elim i j]
      · simp [H,B]
      · simp [H,C]
      · rcases bin i j with h|h <;> norm_num [H,ones,h]
    simp only [sign, sum_const, card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · have unit : IsUnit H.det := by
      rw [isUnit_iff_ne_zero, det]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) inv
    have h : (-2:ℝ) • H⁻¹.toBlocks₂₂ = A⁻¹ :=
      corner127 A B C (isUnit_iff_ne_zero.mpr inv) unit
    rw [← h]
    refine le_trans (b := 4 * (∑ i, ∑ j, (H⁻¹.toBlocks₂₂ i j)^2)) ?_
      (mul_le_mul_of_nonneg_left (cornersum127 H⁻¹) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun j _ => by norm_num [Matrix.smul_apply, mul_pow]

open Matrix Unitary in
private theorem squares127 {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (sym : H.IsHermitian) (U : unitary (Matrix ι ι ℝ))
    (v : ι → ℝ) (spec : H = conjStarAlgAut ℝ _ U (diagonal v)) :
    (∑ i, (v i)^2) = (∑ i, ∑ j, (H i j)^2) := by
  calc
    _ = (H*H).trace := by
      rw [spec, ← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, one_mul, trace_diagonal]
      simp only [sq]
    _ = _ := by
      simp only [trace, diag_apply, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have e : H j i = H i j := by simpa using sym.apply i j
      rw [e,sq]

open Matrix Unitary in
theorem spectrum127 {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (sym : H.IsHermitian) (inv : H.det ≠ 0) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (∏ i, v i) = H.det^2 ∧
      (∑ i, v i) = (∑ i, ∑ j, (H i j)^2) ∧
      (∑ i, (v i)⁻¹) = (∑ i, ∑ j, (H⁻¹ i j)^2) := by
  let v := sym.eigenvalues
  let U := sym.eigenvectorUnitary
  have det : H.det = ∏ i, v i := by simpa [v] using sym.det_eq_prod_eigenvalues
  have nz (i : ι) : v i ≠ 0 :=
    prod_ne_zero_iff.mp (by rw [← det]; exact inv : (∏ j, v j) ≠ 0) i (mem_univ i)
  have spec : H = conjStarAlgAut ℝ _ U (diagonal v) := by
    simpa [v,U,Function.comp_def] using sym.spectral_theorem
  have rev : H⁻¹ = conjStarAlgAut ℝ _ U (diagonal fun i => (v i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [spec, ← map_mul, diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (nz _), diagonal_one, map_one]
  refine ⟨fun i => (v i)^2, fun i => sq_pos_of_ne_zero (nz i), ?_,
    squares127 H sym U v spec, ?_⟩
  · rw [prod_pow, det]
  · simpa only [inv_pow] using squares127 H⁻¹ sym.inv U (fun i => (v i)⁻¹) rev

/-- Remove the least entry and apply AM–GM once for its reciprocal.
Removing a second entry bounds all the remaining reciprocals uniformly. -/
theorem bound127 {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (vp : ∀ i, 0 < v i) {n : ℕ} (card : Fintype.card ι = n+1) (hn : 2 ≤ n)
    {T D r : ℝ} (dp : 0 < D) (rp : 0 ≤ r) (vol : D ≤ ∏ i, v i)
    (mass : (∑ i, v i) ≤ T) (thr : (T / (↑(n-1 : ℕ) : ℝ))^(n-1) ≤ D*r^2) :
    (∑ i, (v i)⁻¹) ≤ (T / (n:ℝ))^n / D + n*r := by
  have am (S : Finset ι) (m : ℕ) (sm : S.card = m) (mp : 0 < m) :
      (∏ i ∈ S, v i) ≤ (T / (m:ℝ))^m := by
    have hw : 0 < ∑ _i ∈ S, (1:ℝ) := by simpa [sm] using mp
    have gm := Real.geom_mean_le_arith_mean S (fun _ => 1) v (fun _ _ => le_rfl.trans zero_le_one)
      hw (fun i _ => (vp i).le)
    simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, sm] at gm
    have up : (∑ i ∈ S, v i) ≤ T :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (vp i).le)).trans mass
    have nn : 0 ≤ ∏ i ∈ S, v i := prod_nonneg (fun i _ => (vp i).le)
    have h := pow_le_pow_left₀ (Real.rpow_nonneg nn _)
      (gm.trans (div_le_div_of_nonneg_right up (Nat.cast_nonneg m))) m
    rwa [Real.rpow_inv_natCast_pow nn mp.ne'] at h
  have ne : (univ : Finset ι).Nonempty :=
    card_pos.mp (by rw [card_univ,card]; omega)
  obtain ⟨i,hi,least⟩ := exists_min_image univ v ne
  let S := (univ : Finset ι).erase i
  have sc : S.card = n := by
    unfold S
    rw [card_erase_of_mem hi,card_univ,card,Nat.add_sub_cancel]
  have hD : D ≤ v i * ∏ j ∈ S, v j :=
    vol.trans_eq (mul_prod_erase univ v hi).symm
  have head : (v i)⁻¹ ≤ (T / (n:ℝ))^n / D := by
    rw [inv_le_iff_one_le_mul₀' (vp i), ← mul_div_assoc, le_div_iff₀ dp, one_mul]
    exact hD.trans (mul_le_mul_of_nonneg_left (am S n sc (by omega)) (vp i).le)
  have tail (j : ι) (hj : j ∈ S) : (v j)⁻¹ ≤ r := by
    have count : (S.erase j).card = n-1 := by rw [card_erase_of_mem hj,sc]
    have rest := (am _ _ count (by omega)).trans thr
    have sd : D ≤ D * (r * v j)^2 := by
      calc
        D ≤ v i * (v j * ∏ k ∈ S.erase j, v k) := by rw [mul_prod_erase S v hj]; exact hD
        _ ≤ v i * (v j * (D*r^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rest (vp j).le) (vp i).le
        _ ≤ v j * (v j * (D*r^2)) :=
          mul_le_mul_of_nonneg_right (least j (mem_univ _))
            (mul_nonneg (vp j).le (mul_nonneg dp.le (sq_nonneg _)))
        _ = _ := by ring
    have bound : 1 ≤ (r * v j)^2 := (mul_le_mul_iff_right₀ dp).mp (by rwa [mul_one])
    apply (inv_le_iff_one_le_mul₀ (vp j)).mpr
    exact (sq_le_sq₀ zero_le_one (mul_nonneg rp (vp j).le)).mp (by rwa [one_pow])
  rw [← add_sum_erase univ _ hi]
  refine add_le_add head ?_
  calc
    (∑ j ∈ S, (v j)⁻¹) ≤ ∑ _j ∈ S, r := sum_le_sum tail
    _ = _ := by rw [sum_const,nsmul_eq_mul,sc]

/-- For a lower bound on squared determinant, one spectral term is estimated by deleting
the smallest squared eigenvalue. The others cost at most r each. -/
theorem big127 {n : ℕ} (hn : 2 ≤ n) (A : BinaryMatrix n)
    (ad : Admissible A) {t : ℝ} (tp : 0 < t) (large : t ≤ (realMatrix A).det^2)
    (r : ℝ) (rp : 0 ≤ r)
    (thr : ((((n:ℝ)+1)^2) / ((n-1 : ℕ) : ℝ))^(n-1) ≤ 4^n*t*r^2) :
    score A ≤ 4 * (((((n:ℝ)+1)^2) / n)^n / (4^n*t) + n*r) := by
  have sym (i j : Fin n) : realMatrix A i j = realMatrix A j i := by
    simp only [realMatrix,ad.1 i j]
  have bin (i j : Fin n) : realMatrix A i j = 0 ∨ realMatrix A i j = 1 := by
    unfold realMatrix
    split <;> simp
  obtain ⟨H,hs,hd,hm,hu⟩ := border127 (realMatrix A) sym bin ad.2
  have dv : (4:ℝ)^n*t ≤ H.det^2 := by
    rw [hd]
    exact mul_le_mul_of_nonneg_left large (by positivity)
  have nonzero : H.det ≠ 0 := by
    have := lt_of_lt_of_le (by positivity : (0:ℝ) < 4^n*t) dv
    exact fun eq => by simp [eq] at this
  obtain ⟨v,vp,vol,mass,inv⟩ := spectrum127 H hs nonzero
  have card : Fintype.card (Fin 1 ⊕ Fin n) = n+1 := by simp [add_comm]
  have main := bound127 v vp card hn (by positivity : (0:ℝ) < 4^n*t) rp
    (dv.trans_eq vol.symm) (mass.trans hm).le thr
  rw [inv] at main
  exact hu.trans (mul_le_mul_of_nonneg_left main (by norm_num))

/-- A witness can be checked using one multiplication over the integers.
No expansion of a symbolic determinant is necessary. -/
theorem cert127 {n : ℕ} (A : BinaryMatrix n) (B : Matrix (Fin n) (Fin n) ℤ) (w : ℕ)
    (sym : A = A.transpose)
    (right : A.map Bool.toInt * B = 1) (total : (∑ i, ∑ j, (B i j)^2) = w) :
    Admissible A ∧ score A = w := by
  let X := (Int.castRingHom ℝ).mapMatrix B
  have eq : realMatrix A = (Int.castRingHom ℝ).mapMatrix (A.map Bool.toInt) := by
    ext i j
    simp only [realMatrix,RingHom.mapMatrix_apply,Matrix.map_apply]
    cases A i j <;> simp
  have prod : realMatrix A * X = 1 := by
    rw [eq]
    unfold X
    rw [← map_mul,right,map_one]
  have unit := Matrix.isUnit_det_of_right_inverse prod
  refine ⟨⟨fun i j => congrArg (fun M => M i j) sym,unit.ne_zero⟩,?_⟩
  have back : (realMatrix A)⁻¹ = X := Matrix.inv_eq_right_inv prod
  unfold score
  rw [back]
  simp only [X,RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  exact_mod_cast total

/-- A certified lower bound above the spectral cap for determinant
magnitude at least t forces every maximizer below that threshold. -/
theorem threshold127 {n w : ℕ} (hn : 2 ≤ n) (t : ℕ) (tp : 0 < t) (r : ℝ) (rp : 0 ≤ r)
    (win : ∃ A : BinaryMatrix n, Admissible A ∧ score A = (w:ℝ))
    (thr : ((((n:ℝ)+1)^2) / ((n-1 : ℕ) : ℝ))^(n-1) ≤ 4^n*(t:ℝ)^2*r^2)
    (cap : 4 * (((((n:ℝ)+1)^2) / n)^n / (4^n*(t:ℝ)^2) + n*r) < (w:ℝ)) :
    ∀ A : BinaryMatrix n, Maximizer A → (A.map Bool.toInt).det.natAbs < t := by
  rintro A ⟨ad,maximal⟩
  obtain ⟨B,hB,hit⟩ := win
  by_contra! h
  have large : (t:ℝ)^2 ≤ (realMatrix A).det^2 := by
    rw [det_eq]
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs] at h
    have l : (t:ℝ) ≤ |(((A.map Bool.toInt).det : ℤ):ℝ)| := by exact_mod_cast h
    simpa using pow_le_pow_left₀ (by positivity) l 2
  have up := big127 hn A ad (by positivity : 0 < (t:ℝ)^2) large r rp thr
  exact cap.not_ge (hit.symm.le.trans ((maximal B hB).trans up))

set_option maxHeartbeats 2400000 in
theorem win10_127 :
    ∃ A : BinaryMatrix 10, Admissible A ∧ score A = (108041:ℕ) := by
  let A : BinaryMatrix 10 :=
    !![false, true, true, false, true, true, true, false, false, false;
       true, true, false, true, true, true, false, false, true, false;
       true, false, false, true, true, false, true, true, true, false;
       false, true, true, false, false, false, true, true, true, false;
       true, true, true, false, true, false, false, true, false, true;
       true, true, false, false, false, true, false, false, true, true;
       true, false, true, true, false, false, true, false, false, true;
       false, false, true, true, true, false, false, false, true, true;
       false, true, true, true, false, true, false, true, false, true;
       false, false, false, false, true, true, true, true, true, true]
  let B : Matrix (Fin 10) (Fin 10) ℤ :=
    !![28, -49, 47, -20, -10, 38, -25, 14, 13, -30;
       -49, 86, -82, 35, 18, -66, 44, -25, -23, 52;
       47, -82, 78, -33, -17, 63, -42, 24, 22, -50;
       -20, 35, -33, 14, 7, -27, 18, -10, -9, 21;
       -10, 18, -17, 7, 4, -14, 9, -5, -5, 11;
       38, -66, 63, -27, -14, 51, -34, 19, 18, -40;
       -25, 44, -42, 18, 9, -34, 23, -13, -12, 27;
       14, -25, 24, -10, -5, 19, -13, 7, 7, -15;
       13, -23, 22, -9, -5, 18, -12, 7, 6, -14;
       -30, 52, -50, 21, 11, -40, 27, -15, -14, 32]
  refine ⟨A,cert127 A B 108041 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win11_127 :
    ∃ A : BinaryMatrix 11, Admissible A ∧ score A = (724614:ℕ) := by
  let A : BinaryMatrix 11 :=
    !![false, true, false, true, true, true, false, false, true, true, false;
       true, true, false, false, false, false, true, true, false, true, true;
       false, false, true, true, true, true, false, true, false, true, true;
       true, false, true, true, false, false, true, false, true, true, false;
       true, false, true, false, true, false, false, false, true, false, true;
       true, false, true, false, false, true, false, true, true, true, false;
       false, true, false, true, false, false, true, true, true, false, true;
       false, true, true, false, false, true, true, true, true, false, false;
       true, false, false, true, true, true, true, true, false, false, false;
       true, true, true, true, false, true, false, false, false, false, true;
       false, true, true, false, true, false, true, false, false, true, true]
  let B : Matrix (Fin 11) (Fin 11) ℤ :=
    !![10, 34, 25, 17, 18, -47, -31, 33, -14, -7, -39;
       34, 114, 85, 57, 60, -159, -104, 112, -48, -24, -131;
       25, 85, 64, 43, 45, -119, -78, 84, -36, -18, -98;
       17, 57, 43, 29, 30, -80, -52, 56, -24, -12, -66;
       18, 60, 45, 30, 32, -84, -55, 59, -25, -13, -69;
       -47, -159, -119, -80, -84, 222, 145, -156, 67, 34, 183;
       -31, -104, -78, -52, -55, 145, 95, -102, 44, 22, 120;
       33, 112, 84, 56, 59, -156, -102, 110, -47, -24, -129;
       -14, -48, -36, -24, -25, 67, 44, -47, 20, 10, 55;
       -7, -24, -18, -12, -13, 34, 22, -24, 10, 5, 28;
       -39, -131, -98, -66, -69, 183, 120, -129, 55, 28, 151]
  refine ⟨A,cert127 A B 724614 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win12_127 :
    ∃ A : BinaryMatrix 12, Admissible A ∧ score A = (5441695:ℕ) := by
  let A : BinaryMatrix 12 :=
    !![false, true, false, false, true, true, true, false, false, false, true, true;
       true, false, true, false, false, true, true, false, false, true, false, false;
       false, true, true, false, false, false, true, true, true, true, true, false;
       false, false, false, false, true, true, false, true, false, true, true, false;
       true, false, false, true, true, false, true, false, true, true, true, false;
       true, true, false, true, false, false, true, true, false, false, true, true;
       true, true, true, false, true, true, false, false, true, false, false, false;
       false, false, true, true, false, true, false, false, true, true, true, true;
       false, false, true, false, true, false, true, true, true, false, false, true;
       false, true, true, true, true, false, false, true, false, true, false, true;
       true, false, true, true, true, true, false, true, false, false, true, false;
       true, false, false, false, false, true, false, true, true, true, false, true]
  let B : Matrix (Fin 12) (Fin 12) ℤ :=
    !![276, -78, 195, -382, 74, -328, -232, -149, -139, 89, 314, 251;
       -78, 22, -55, 108, -21, 93, 66, 42, 39, -25, -89, -71;
       195, -55, 138, -270, 52, -232, -164, -105, -98, 63, 222, 177;
       -382, 108, -270, 528, -102, 454, 321, 206, 192, -123, -434, -347;
       74, -21, 52, -102, 20, -88, -62, -40, -37, 24, 84, 67;
       -328, 93, -232, 454, -88, 390, 276, 177, 165, -106, -373, -298;
       -232, 66, -164, 321, -62, 276, 195, 125, 117, -75, -264, -211;
       -149, 42, -105, 206, -40, 177, 125, 80, 75, -48, -169, -135;
       -139, 39, -98, 192, -37, 165, 117, 75, 70, -45, -158, -126;
       89, -25, 63, -123, 24, -106, -75, -48, -45, 29, 101, 81;
       314, -89, 222, -434, 84, -373, -264, -169, -158, 101, 357, 285;
       251, -71, 177, -347, 67, -298, -211, -135, -126, 81, 285, 228]
  refine ⟨A,cert127 A B 5441695 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win13_127 :
    ∃ A : BinaryMatrix 13, Admissible A ∧ score A = (39908448:ℕ) := by
  let A : BinaryMatrix 13 :=
    !![false, true, true, true, true, false, true, false, false, true, false, true, true;
       true, false, false, true, false, false, true, true, true, true, true, false, true;
       true, false, true, false, true, true, true, false, true, false, false, true, true;
       true, true, false, false, false, true, false, true, false, true, false, true, true;
       true, false, true, false, true, false, false, true, false, false, true, true, false;
       false, false, true, true, false, true, false, false, true, true, true, true, false;
       true, true, true, false, false, false, true, false, false, true, true, true, false;
       false, true, false, true, true, false, false, true, false, false, true, true, true;
       false, true, true, false, false, true, false, false, false, false, true, false, true;
       true, true, false, true, false, true, true, false, false, false, true, true, false;
       false, true, false, false, true, true, true, true, true, true, true, false, false;
       true, false, true, true, true, true, true, true, false, true, false, false, false;
       true, true, true, true, false, false, false, true, true, false, false, false, false]
  let B : Matrix (Fin 13) (Fin 13) ℤ :=
    !![-1110, -331, 530, -218, -1139, 111, 1146, 1317, -188, -637, -279, 681, -31;
       -331, -99, 158, -65, -340, 33, 342, 393, -56, -190, -83, 203, -9;
       530, 158, -253, 104, 544, -53, -547, -629, 90, 304, 133, -325, 15;
       -218, -65, 104, -43, -224, 22, 225, 259, -37, -125, -55, 134, -6;
       -1139, -340, 544, -224, -1169, 114, 1176, 1352, -193, -654, -286, 699, -32;
       111, 33, -53, 22, 114, -11, -115, -132, 19, 64, 28, -68, 3;
       1146, 342, -547, 225, 1176, -115, -1183, -1360, 194, 658, 288, -703, 32;
       1317, 393, -629, 259, 1352, -132, -1360, -1563, 223, 756, 331, -808, 37;
       -188, -56, 90, -37, -193, 19, 194, 223, -32, -108, -47, 115, -5;
       -637, -190, 304, -125, -654, 64, 658, 756, -108, -366, -160, 391, -18;
       -279, -83, 133, -55, -286, 28, 288, 331, -47, -160, -70, 171, -8;
       681, 203, -325, 134, 699, -68, -703, -808, 115, 391, 171, -418, 19;
       -31, -9, 15, -6, -32, 3, 32, 37, -5, -18, -8, 19, -1]
  refine ⟨A,cert127 A B 39908448 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win14_127 :
    ∃ A : BinaryMatrix 14, Admissible A ∧ score A = (319672914:ℕ) := by
  let A : BinaryMatrix 14 :=
    !![false, true, true, false, true, false, false, false, true, false, false, true, true, true;
       true, false, false, false, true, false, false, true, true, true, true, false, true, false;
       true, false, false, false, false, true, true, false, true, true, true, true, false, true;
       false, false, false, true, false, false, true, true, false, true, false, true, true, true;
       true, true, false, false, false, true, true, true, false, false, false, false, true, true;
       false, false, true, false, true, true, true, true, true, true, false, false, true, false;
       false, false, true, true, true, true, false, true, false, false, true, true, true, false;
       false, true, false, true, true, true, true, true, true, false, true, false, false, true;
       true, true, true, false, false, true, false, true, false, false, true, true, false, false;
       false, true, true, true, false, true, false, false, false, true, true, false, true, true;
       false, true, true, false, false, false, true, true, true, true, false, true, false, false;
       true, false, true, true, false, false, true, false, true, false, true, false, true, false;
       true, true, false, true, true, true, true, false, false, true, false, true, true, false;
       true, false, true, true, true, false, false, true, false, true, false, false, false, true]
  let B : Matrix (Fin 14) (Fin 14) ℤ :=
    !![195, -71, -275, 669, -606, 570, -843, 228, 936, -71, -743, 96, 61, -140;
       -71, 26, 100, -244, 221, -208, 307, -83, -341, 26, 271, -35, -22, 51;
       -275, 100, 388, -944, 855, -804, 1189, -322, -1320, 100, 1048, -135, -86, 198;
       669, -244, -944, 2296, -2080, 1956, -2892, 783, 3211, -243, -2549, 329, 209, -481;
       -606, 221, 855, -2080, 1884, -1772, 2620, -709, -2909, 220, 2309, -298, -189, 436;
       570, -208, -804, 1956, -1772, 1667, -2464, 667, 2736, -207, -2172, 280, 178, -410;
       -843, 307, 1189, -2892, 2620, -2464, 3643, -986, -4045, 306, 3211, -414, -263, 606;
       228, -83, -322, 783, -709, 667, -986, 267, 1095, -83, -869, 112, 71, -164;
       936, -341, -1320, 3211, -2909, 2736, -4045, 1095, 4491, -340, -3565, 460, 292, -673;
       -71, 26, 100, -243, 220, -207, 306, -83, -340, 26, 270, -35, -22, 51;
       -743, 271, 1048, -2549, 2309, -2172, 3211, -869, -3565, 270, 2830, -365, -232, 534;
       96, -35, -135, 329, -298, 280, -414, 112, 460, -35, -365, 47, 30, -69;
       61, -22, -86, 209, -189, 178, -263, 71, 292, -22, -232, 30, 19, -44;
       -140, 51, 198, -481, 436, -410, 606, -164, -673, 51, 534, -69, -44, 101]
  refine ⟨A,cert127 A B 319672914 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win15_127 :
    ∃ A : BinaryMatrix 15, Admissible A ∧ score A = (2233891805:ℕ) := by
  let A : BinaryMatrix 15 :=
    !![false, true, false, false, false, true, false, false, false, true, true, true, false, false, true;
       true, true, true, true, false, false, true, false, false, true, false, false, true, false, true;
       false, true, false, false, false, false, true, true, true, true, false, true, true, true, false;
       false, true, false, true, true, false, true, false, true, false, true, false, true, false, true;
       false, false, false, true, true, true, true, false, false, true, true, true, true, true, false;
       true, false, false, false, true, true, false, true, false, false, false, false, true, true, true;
       false, true, true, true, true, false, false, true, true, true, true, false, false, true, true;
       false, false, true, false, false, true, true, true, true, false, true, true, true, false, true;
       false, false, true, true, false, false, true, true, false, false, true, true, true, true, false;
       true, true, true, false, true, false, true, false, false, false, true, true, false, true, false;
       true, false, false, true, true, false, true, true, true, true, false, true, false, false, true;
       true, false, true, false, true, false, false, true, true, true, true, true, true, false, false;
       false, true, true, true, true, true, false, true, true, false, false, true, true, false, false;
       false, false, true, false, true, true, true, false, true, true, false, false, false, true, false;
       true, true, false, true, false, true, true, true, false, false, true, false, false, false, false]
  let B : Matrix (Fin 15) (Fin 15) ℤ :=
    !![-6366, 1741, 1266, -4461, 6918, -1715, 4933, 6673, -8477, 2736, -805, -2026, 81, -5661, 70;
       1741, -476, -346, 1220, -1892, 469, -1349, -1825, 2318, -748, 220, 554, -22, 1548, -19;
       1266, -346, -252, 887, -1376, 341, -981, -1327, 1686, -544, 160, 403, -16, 1126, -14;
       -4461, 1220, 887, -3126, 4848, -1202, 3457, 4676, -5940, 1917, -564, -1420, 57, -3967, 49;
       6918, -1892, -1376, 4848, -7518, 1864, -5361, -7252, 9212, -2973, 875, 2202, -88, 6152, -76;
       -1715, 469, 341, -1202, 1864, -462, 1329, 1798, -2284, 737, -217, -546, 22, -1525, 19;
       4933, -1349, -981, 3457, -5361, 1329, -3823, -5171, 6569, -2120, 624, 1570, -63, 4387, -54;
       6673, -1825, -1327, 4676, -7252, 1798, -5171, -6995, 8886, -2868, 844, 2124, -85, 5934, -73;
       -8477, 2318, 1686, -5940, 9212, -2284, 6569, 8886, -11288, 3643, -1072, -2698, 108, -7538, 93;
       2736, -748, -544, 1917, -2973, 737, -2120, -2868, 3643, -1176, 346, 871, -35, 2433, -30;
       -805, 220, 160, -564, 875, -217, 624, 844, -1072, 346, -102, -256, 10, -716, 9;
       -2026, 554, 403, -1420, 2202, -546, 1570, 2124, -2698, 871, -256, -645, 26, -1802, 22;
       81, -22, -16, 57, -88, 22, -63, -85, 108, -35, 10, 26, -1, 72, -1;
       -5661, 1548, 1126, -3967, 6152, -1525, 4387, 5934, -7538, 2433, -716, -1802, 72, -5034, 62;
       70, -19, -14, 49, -76, 19, -54, -73, 93, -30, 9, 22, -1, 62, -1]
  refine ⟨A,cert127 A B 2233891805 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 2400000 in
theorem win16_127 :
    ∃ A : BinaryMatrix 16, Admissible A ∧ score A = (16032890865:ℕ) := by
  let A : BinaryMatrix 16 :=
    !![false, true, false, false, true, true, true, true, true, true, true, false, false, false, false, false;
       true, false, true, true, false, true, true, false, true, true, true, false, false, false, true, false;
       false, true, true, false, false, false, true, true, false, true, false, true, false, false, false, true;
       false, true, false, false, false, true, false, false, false, true, true, true, true, true, true, false;
       true, false, false, false, true, true, false, true, true, true, false, true, false, true, true, true;
       true, true, false, true, true, true, false, false, true, true, true, true, false, true, false, false;
       true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, false;
       true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false;
       true, true, false, false, true, true, true, false, false, false, true, false, true, false, true, true;
       true, true, true, true, true, true, false, false, false, true, false, false, true, false, false, false;
       true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true;
       false, false, true, true, true, true, false, true, false, false, true, false, false, true, true, true;
       false, false, false, true, false, false, true, true, true, true, true, false, true, true, false, true;
       false, false, false, true, true, true, true, true, false, false, false, true, true, true, false, false;
       false, true, false, true, true, false, true, false, true, false, false, true, false, false, true, true;
       false, false, true, false, true, false, false, false, true, false, true, true, true, false, true, false]
  let B : Matrix (Fin 16) (Fin 16) ℤ :=
    !![-8524, -123, 8926, -7487, -3792, 14943, 2547, -13219, 11423, -5613, -6165, -2012, 1670, 7350, -10050, 9494;
       -123, -2, 129, -108, -55, 216, 37, -191, 165, -81, -89, -29, 24, 106, -145, 137;
       8926, 129, -9347, 7840, 3971, -15648, -2667, 13843, -11962, 5878, 6456, 2107, -1749, -7697, 10524, -9942;
       -7487, -108, 7840, -6576, -3331, 13125, 2237, -11611, 10033, -4930, -5415, -1767, 1467, 6456, -8827, 8339;
       -3792, -55, 3971, -3331, -1687, 6648, 1133, -5881, 5082, -2497, -2743, -895, 743, 3270, -4471, 4224;
       14943, 216, -15648, 13125, 6648, -26196, -4465, 23174, -20025, 9840, 10808, 3527, -2928, -12885, 17618, -16644;
       2547, 37, -2667, 2237, 1133, -4465, -761, 3950, -3413, 1677, 1842, 601, -499, -2196, 3003, -2837;
       -13219, -191, 13843, -11611, -5881, 23174, 3950, -20501, 17715, -8705, -9561, -3120, 2590, 11399, -15586, 14724;
       11423, 165, -11962, 10033, 5082, -20025, -3413, 17715, -15308, 7522, 8262, 2696, -2238, -9850, 13468, -12723;
       -5613, -81, 5878, -4930, -2497, 9840, 1677, -8705, 7522, -3696, -4060, -1325, 1100, 4840, -6618, 6252;
       -6165, -89, 6456, -5415, -2743, 10808, 1842, -9561, 8262, -4060, -4459, -1455, 1208, 5316, -7269, 6867;
       -2012, -29, 2107, -1767, -895, 3527, 601, -3120, 2696, -1325, -1455, -475, 394, 1735, -2372, 2241;
       1670, 24, -1749, 1467, 743, -2928, -499, 2590, -2238, 1100, 1208, 394, -327, -1440, 1969, -1860;
       7350, 106, -7697, 6456, 3270, -12885, -2196, 11399, -9850, 4840, 5316, 1735, -1440, -6338, 8666, -8187;
       -10050, -145, 10524, -8827, -4471, 17618, 3003, -15586, 13468, -6618, -7269, -2372, 1969, 8666, -11849, 11194;
       9494, 137, -9942, 8339, 4224, -16644, -2837, 14724, -12723, 6252, 6867, 2241, -1860, -8187, 11194, -10575]
  refine ⟨A,cert127 A B 16032890865 ?_ ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem restricted127 (n : ℕ) (lo : 10 ≤ n) (hi : n ≤ 16) :
    ∀ A : BinaryMatrix n, Maximizer A →
      (A.map Bool.toInt).det.natAbs < (if n ≤ 14 then 2 else 3) := by
  interval_cases n
  · exact threshold127 (by decide) 2 (by decide) 59 (by norm_num) win10_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 2 (by decide) 152 (by norm_num) win11_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 2 (by decide) 410 (by norm_num) win12_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 2 (by decide) 1159 (by norm_num) win13_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 2 (by decide) 3413 (by norm_num) win14_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 3 (by decide) 6954 (by norm_num) win15_127 (by norm_num) (by norm_num)
  · exact threshold127 (by decide) 3 (by decide) 22002 (by norm_num) win16_127 (by norm_num) (by norm_num)

/-- For orders 10 through 14 every maximizer is unimodular.
For orders 15 and 16 the determinant has magnitude at most two. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 16 → ∀ A : BinaryMatrix n, Maximizer A →
    (A.map Bool.toInt).det.natAbs < (if n ≤ 14 then 2 else 3)

/-- Necessary local condition from toggling a diagonal bit. It is an
integer comparison on the original adjugate, with one exception when
the toggle makes the matrix singular. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ A : BinaryMatrix n, Maximizer A →
    let d := (A.map Bool.toInt).det
    let U := (A.map Bool.toInt).adjugate
    ∀ i : Fin n,
      let t := if A i i then (-1:ℤ) else 1
      U i i + t*d = 0 ∨
        (∑ j, (U j i)^2) * (∑ k, (U i k)^2) ≤
          2*(U i i+t*d)*(∑ j, ∑ k, U j k * U j i * U i k)

/-- Remaining classification over integer candidates. Only compare with
matrices surviving the local inequalities and the available determinant
bounds. Scores compare by cross multiplication. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 ≤ n →
    let d (A : BinaryMatrix n) := (A.map Bool.toInt).det
    let S (A : BinaryMatrix n) := ∑ i, ∑ j, ((A.map Bool.toInt).adjugate i j)^2
    let good (A : BinaryMatrix n) :=
      (∀ i j, A i j = A j i) ∧ d A ≠ 0 ∧
      (n ≤ 16 → (d A).natAbs < (if n ≤ 14 then 2 else 3)) ∧
      (let U := (A.map Bool.toInt).adjugate
       ∀ i : Fin n,
        let t := if A i i then (-1:ℤ) else 1
        U i i + t*d A = 0 ∨
          (∑ j, (U j i)^2) * (∑ k, (U i k)^2) ≤
            2*(U i i+t*d A)*(∑ j, ∑ k, U j k * U j i * U i k))
    let top (A : BinaryMatrix n) := good A ∧
      ∀ C : BinaryMatrix n, good C → S C * (d A)^2 ≤ S A * (d C)^2
    ∀ A B : BinaryMatrix n, top A → top B →
      ∃ p q : Equiv.Perm (Fin n), ∀ i j, B i j = A (p i) (q j)

-- Adding 1 or -1 to a diagonal entry changes the inverse by a rank-one matrix.
-- Verify the proposed right inverse before using nonsingularity of B.
theorem toggle127 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (inv : A.det ≠ 0)
    (i : Fin n) (t : ℝ) (unit : t*t=1)
    (flip : ∀ j k, B j k = A j k + (if j = i ∧ k = i then t else 0))
    (ne : A⁻¹ i i + t ≠ 0) :
    B.det ≠ 0 ∧ ∀ j k, B⁻¹ j k = A⁻¹ j k - (A⁻¹ j i * A⁻¹ i k) / (A⁻¹ i i + t) := by
  let X := Matrix.of fun j k => A⁻¹ j k - (A⁻¹ j i * A⁻¹ i k) / (A⁻¹ i i + t)
  have old := A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr inv)
  have update (j k : Fin n) :
      (B * A⁻¹) j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k +
        (if j = i then t * A⁻¹ i k else 0) := by
    conv_rhs => lhs; rw [← old]
    by_cases hj : j = i
    · simp [Matrix.mul_apply, flip, hj, add_mul, sum_add_distrib, ite_mul]
    · simp [Matrix.mul_apply, flip, hj]
  have prod : B * X = 1 := by
    ext j k
    have e : (B * X) j k =
        (B * A⁻¹) j k - ((B * A⁻¹) j i * A⁻¹ i k) / (A⁻¹ i i + t) := by
      simp only [Matrix.mul_apply, X, Matrix.of_apply, mul_sub, sum_sub_distrib,
        ← mul_div_assoc, ← mul_assoc, sum_mul, sum_div]
    rw [e, update, update]
    by_cases hj : j = i
    · subst j
      have cancel : 1 + t * A⁻¹ i i = t * (A⁻¹ i i + t) := by linarith only [unit]
      rw [if_pos rfl, if_pos rfl, Matrix.one_apply_eq, cancel]
      field_simp
      ring
    · simp [Matrix.one_apply, hj]
  refine ⟨Matrix.det_ne_zero_of_right_inverse prod, fun j k => ?_⟩
  rw [Matrix.inv_eq_right_inv prod]
  rfl

/-- Exact change of the squared Frobenius norm under the rank-one update. -/
theorem energy127_eq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (z : ℝ) (ne : z ≠ 0) :
    z^2 * (∑ j, ∑ k, (X j k)^2) + (∑ j, (X j i)^2) * (∑ k, (X i k)^2) =
      z^2 * (∑ j, ∑ k, (X j k - (X j i * X i k) / z)^2) +
      2*z*(∑ j, ∑ k, X j k * X j i * X i k) := by
  rw [mul_sum, sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  field_simp
  ring

theorem energy127_upper {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (z : ℝ) (ne : z ≠ 0)
    (le : (∑ j, ∑ k, (X j k - (X j i * X i k) / z)^2) ≤ (∑ j, ∑ k, (X j k)^2)) :
    (∑ j, (X j i)^2) * (∑ k, (X i k)^2) ≤ 2*z*(∑ j, ∑ k, X j k * X j i * X i k) := by
  linarith only [energy127_eq X i z ne, mul_le_mul_of_nonneg_left le (sq_nonneg z)]

theorem scale127 {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (d t : ℤ) (eq : ∀ j k, (U j k : ℝ) = d * X j k)
    (le : (∑ j, (X j i)^2) * (∑ k, (X i k)^2) ≤
      2*(X i i+(t:ℝ))*(∑ j, ∑ k, X j k * X j i * X i k)) :
    (∑ j, (U j i)^2) * (∑ k, (U i k)^2) ≤
      2*(U i i+t*d)*(∑ j, ∑ k, U j k * U j i * U i k) := by
  have cube (a b c : ℝ) : (d:ℝ)*a * (d*b) * (d*c) = (d:ℝ)^3 * (a*b*c) := by ring
  have h : (∑ j, (U j i:ℝ)^2) * (∑ k, (U i k:ℝ)^2) ≤
      2*((U i i:ℝ)+(t:ℝ)*d)*(∑ j, ∑ k, (U j k:ℝ) * U j i * U i k) := by
    simp only [eq, mul_pow, cube, ← Finset.mul_sum]
    convert mul_le_mul_of_nonneg_left le (show 0 ≤ (d:ℝ)^4 by positivity) using 1 <;> first | rfl | ring
  exact_mod_cast h

theorem diagonal127 : H2 := by
  intro n A max d U i t
  let X := (realMatrix A)⁻¹
  have inv := max.1.2
  have eq (j k : Fin n) : (U j k : ℝ) = d * X j k := by
    have ne : (d:ℝ) ≠ 0 := by rw [← det_eq A];exact inv
    unfold X U d
    rw [Matrix.inv_def,det_eq,realMatrix_eq,← RingHom.map_adjugate,Ring.inverse_eq_inv']
    simp only [Matrix.smul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,smul_eq_mul,eq_intCast]
    rw [← mul_assoc,mul_inv_cancel₀ ne,one_mul]
  by_cases zero : X i i + (t:ℝ) = 0
  · left
    have e : (U i i : ℝ) + t * (d:ℝ) = 0 := by
      rw [eq]
      linear_combination (d:ℝ) * zero
    exact_mod_cast e
  right
  let B : BinaryMatrix n := Matrix.of fun j k => if j=i ∧ k=i then !(A i i) else A j k
  have sym (j k : Fin n) : B j k = B k j := by
    simp only [B,Matrix.of_apply,and_comm (a := j=i),max.1.1 j k]
  have flip (j k : Fin n) : realMatrix B j k =
      realMatrix A j k + (if j=i ∧ k=i then (t:ℝ) else 0) := by
    by_cases h : j=i ∧ k=i
    · obtain ⟨rfl,rfl⟩ := h
      unfold t
      cases h' : A k k <;> norm_num [B,realMatrix,h']
    · simp [realMatrix,B,h]
  have unit : (t:ℝ)*t = 1 := by unfold t;split <;> norm_num
  obtain ⟨nz,hit⟩ := toggle127 _ _ inv i _ unit flip zero
  have le := max.2 B ⟨sym,nz⟩
  apply scale127 X U i d t eq
  apply energy127_upper X i _ zero
  unfold score at le
  simp only [hit] at le
  exact le

theorem final127 (detBound : H1) (localTest : H2) (classify : H3)
    (n : ℕ) (hn : 10 ≤ n) (A B : BinaryMatrix n) (ma : Maximizer A) (mb : Maximizer B) :
    ∃ p q : Equiv.Perm (Fin n), ∀ i j, B i j = A (p i) (q j) := by
  have cmp (W : BinaryMatrix n) (mw : Maximizer W) (C : BinaryMatrix n) (ac : Admissible C) :
      (∑ i, ∑ j, ((C.map Bool.toInt).adjugate i j)^2) * (W.map Bool.toInt).det^2 ≤
        (∑ i, ∑ j, ((W.map Bool.toInt).adjugate i j)^2) * (C.map Bool.toInt).det^2 := by
    have le := mw.2 C ac
    have pos (X : BinaryMatrix n) (h : Admissible X) :
        (0:ℝ) < (((X.map Bool.toInt).det:ℤ):ℝ)^2 := by
      rw [← det_eq]
      exact sq_pos_of_ne_zero h.2
    rw [score_eq,score_eq,div_le_div_iff₀ (pos C ac) (pos W mw.1)] at le
    exact_mod_cast le
  apply classify n hn A B
  · obtain ⟨sym,nz⟩ := (admissible_iff A).mp ma.1
    exact ⟨⟨sym,nz,fun hi => detBound n hn hi A ma,localTest n A ma⟩,
      fun C hc => cmp A ma C ((admissible_iff C).mpr ⟨hc.1,hc.2.1⟩)⟩
  · obtain ⟨sym,nz⟩ := (admissible_iff B).mp mb.1
    exact ⟨⟨sym,nz,fun hi => detBound n hn hi B mb,localTest n B mb⟩,
      fun C hc => cmp B mb C ((admissible_iff C).mpr ⟨hc.1,hc.2.1⟩)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a351984_R1_H2_R1.H1 := by
  exact final127

end OMA.R_oeis_a351984_R1_H2_R1_H1_R1
