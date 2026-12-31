import OMAStatements.S_oeis_a386566

open OMA.S_oeis_a386566 Finset PowerSeries
noncomputable section

private def P : ℚ⟦X⟧ := 1 + X
private def Q : ℚ⟦X⟧ := 1 - 4*X
private def B (j : ℕ) := P^(5*j) * P⁻¹
private def c (j : ℕ) : ℚ := (5*j-1).choose j

private lemma pInv : P*P⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [P])
private lemma qInv : Q*Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])

private lemma bin (m j : ℕ) : coeff j (P^m) = m.choose j := by
  rw [P,← Polynomial.coe_one,← Polynomial.coe_X,← Polynomial.coe_add,
    ← Polynomial.coe_pow,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

private lemma bpos (j : ℕ) : B (j+1) = P^(5*j+4) := by
  rw [B,show 5*(j+1)=5*j+4+1 by omega,pow_succ,mul_assoc,pInv,mul_one]

private lemma bc (j : ℕ) : coeff j (B j) = c j := by
  cases j with
  | zero => simp [B,P,c,constantCoeff_inv]
  | succ j => rw [bpos,bin,c,show 5*(j+1)-1=5*j+4 by omega]

-- The choice Q = 1 - 4X kills every positive diagonal coefficient.
private lemma cancelDiag (j : ℕ) : coeff (j+1) (B (j+1)*Q) = 0 := by
  rw [Q,bpos,mul_sub,mul_one,← mul_assoc,map_sub,coeff_succ_mul_X,
    ← map_ofNat C,coeff_mul_C,bin,bin]
  have r := Nat.choose_succ_right_eq (5*j+4) j
  rw [show 5*j+4-j=(j+1)*4 by omega,← mul_assoc,mul_right_comm] at r
  have h := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) r
  rw [h]
  push_cast
  ring

-- Push an arbitrary series through the change of variable X/(1+X)^5.
private lemma expand (n : ℕ) (Y : ℚ⟦X⟧) :
    coeff n (B n * Y) = ∑ k ∈ range (n+1), c k * coeff (n-k) (B (n-k)*Q*Y) := by
  induction n generalizing Y with
  | zero => simp [Q,c]
  | succ n ih =>
    obtain ⟨Z,e⟩ := X_dvd_iff.mpr
      (show constantCoeff (Y-C (constantCoeff Y)) = 0 by simp)
    have b (j : ℕ) : B (j+1) = B j * P^5 := by
      rw [B,B,Nat.mul_succ,pow_add]; ring
    rw [sub_eq_iff_eq_add.mp e,sum_range_succ]
    have u : constantCoeff (B 0 * Q) = 1 := by simp [B,Q,P,constantCoeff_inv]
    simp only [mul_add,map_add,coeff_mul_C,bc,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,
      u,map_mul,constantCoeff_X,zero_mul,one_mul,mul_zero,zero_add]
    rw [show B (n+1)*(X*Z) = X*(B n*(P^5*Z)) by rw [b]; ring,
      coeff_succ_X_mul,ih]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [show n+1-k=n-k+1 by have := mem_range.mp hk;omega,cancelDiag,zero_mul,mul_zero,add_zero,
      show B (n-k+1)*Q*(X*Z) = X*(B (n-k)*Q*(P^5*Z)) by rw [b]; ring,coeff_succ_X_mul]

private lemma row (n : ℕ) :
    (a n : ℚ) = coeff n (X*P^(5*n)*Q⁻¹) := by
  let Y := X*P*Q⁻¹
  have h (j : ℕ) : B j*Y = X*P^(5*j)*Q⁻¹ := by
    unfold B Y
    linear_combination X*P^(5*j)*Q⁻¹*pInv
  have u (j : ℕ) : B j*Q*Y = X*P^(5*j) := by
    rw [mul_right_comm,h]
    linear_combination X*P^(5*j)*qInv
  rw [← h,expand,sum_range_succ,u,Nat.sub_self]
  simp only [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,mul_zero,add_zero]
  unfold a
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have r := mem_range.mp hk
  rw [u,show n-k=n-k-1+1 by omega,coeff_succ_X_mul,bin,
    show 5*(n-k-1+1)=5*n-5*k by omega]
  rfl

private def D (z : ℚ) := (z+1)*(2*z+1)*(4*z+1)*(4*z+3)
private def R (z : ℚ) := 5000*z^3+8775*z^2+4735*z+768
private def v (n : ℕ) : ℚ := ((5*n).choose n : ℚ) / D n

private lemma ratio (n : ℕ) :
    8*D ((n:ℚ)+1)*v (n+1) =
      5*(5*(n:ℚ)+1)*(5*(n:ℚ)+2)*(5*(n:ℚ)+3)*(5*(n:ℚ)+4)*v n := by
  unfold v D
  rw [Nat.mul_succ,Nat.cast_choose ℚ (by omega : n+1 ≤ 5*n+5),
    Nat.cast_choose ℚ (by omega : n ≤ 5*n),show 5*n+5-(n+1)=4*n+4 by omega,show 5*n-n=4*n by omega]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  ring

-- Adjacent coefficients in a binomial row, including out-of-range zeroes.
private lemma move (n i : ℕ) :
    (4*(n:ℚ)+i+1)*coeff n (X^(i+1)*P^(5*n)) = (n-(i:ℚ))*coeff n (X^i*P^(5*n)) := by
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases h : i+1 ≤ n
  · rw [if_pos h,if_pos (by omega),bin,bin]
    have e := Nat.choose_succ_right_eq (5*n) (n-(i+1))
    rw [show n-(i+1)+1=n-i by omega,show 5*n-(n-(i+1))=4*n+i+1 by omega] at e
    have t := congrArg (Nat.cast (R:=ℚ)) e
    rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ n)] at t
    push_cast at t
    linear_combination -t
  rw [if_neg h]
  by_cases d : i=n
  · simp [d]
  rw [if_neg (by omega),mul_zero,mul_zero]

-- (256 P^5 - 3125 X)/Q is a polynomial of degree four.
set_option maxHeartbeats 1800000 in
private lemma diff (n : ℕ) :
    256*(a (n+1):ℚ) - 3125*(a n:ℚ) = R n * v n := by
  have e : C (256:ℚ)*(P^(5*(n+1))*Q⁻¹) - C (3125:ℚ)*(X*P^(5*n)*Q⁻¹) =
      C (256:ℚ)*(X^0*P^(5*n)) - C (821:ℚ)*(X^1*P^(5*n)) - C (724:ℚ)*(X^2*P^(5*n)) -
      C (336:ℚ)*(X^3*P^(5*n)) - C (64:ℚ)*(X^4*P^(5*n)) := by
    rw [Nat.mul_succ,pow_add]
    simp only [map_ofNat]
    generalize P^(5*n) = W
    unfold P Q
    have h := qInv
    unfold Q at h
    linear_combination W*(256-821*X-724*X^2-336*X^3-64*X^4)*h
  have u := congrArg (coeff n) e
  simp only [map_sub,coeff_C_mul] at u
  rw [row,row,mul_assoc,coeff_succ_X_mul,u,v,← mul_div_assoc,eq_div_iff (by unfold D; positivity)]
  have b : coeff n (X^0*P^(5*n)) = (↑((5*n).choose n) : ℚ) := by rw [pow_zero,one_mul,bin]
  rw [← b]
  let z : ℚ := n
  unfold D R
  linear_combination (norm := (dsimp only [z];ring))
    -(8192*z^3+15480*z^2+9145*z+1665)*move n 0 -
    2*(4*z+1)*(812*z^2+1163*z+399)*move n 1 -
    32*(2*z+1)*(4*z+1)*(11*z+9)*move n 2 -
    16*(2*z+1)*(4*z+1)*(4*z+3)*move n 3

-- Eliminate v from three consecutive first differences.
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386566.main := by
  intro n h
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  qify
  simp only [show k+3-1=k+2 by omega,show k+3-2=k+1 by omega,Nat.add_sub_cancel]
  let z : ℚ := k+3
  let u := 96*(18270873280*z-32560150837)
  let w := 3125*(4958243695*z-6717884799)
  let m := -40*(37866675700000*z^5+321963344052500*z^4-2669155751406250*z^3+
    6301748757143875*z^2-6210651070976010*z+2234689293231549)
  linear_combination (norm := (dsimp only [D,R,u,w,m,z];push_cast;ring))
    u*8*D (k+2)*diff (k+2) + m*diff (k+1) -
    w*5*(5*(k:ℚ)+1)*(5*k+2)*(5*k+3)*(5*k+4)*diff k +
    u*R (k+2)*ratio (k+1) + w*R k*ratio k

end
