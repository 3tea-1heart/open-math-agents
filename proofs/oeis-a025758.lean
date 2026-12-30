import OMAStatements.S_oeis_a025758

namespace OMA.S_oeis_a025758

noncomputable def u (r : ℚ) (n : ℕ) : ℚ := Ring.choose r n * (-25 : ℚ)^n
noncomputable def d (n : ℕ) : ℚ := -64*u (1/5) n+16*u (2/5) n-4*u (3/5) n+u (4/5) n

lemma H_add (r s : ℚ) : H (r+s) = H r * H s := by
  simp only [H, PowerSeries.binomialSeries_add, map_mul]

lemma H_one : H 1 = 1-25*PowerSeries.X := by
  unfold H
  rw [show (1 : ℚ) = (1 : ℕ) by rfl, PowerSeries.binomialSeries_nat]
  simp only [pow_one, map_add, map_one, PowerSeries.rescale_X, map_neg, map_ofNat]
  ring

lemma H_const (r : ℚ) : PowerSeries.constantCoeff (H r) = 1 := by
  simp [H, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma T_pow (n : ℕ) : T^n = H ((n : ℚ)/5) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [pow_succ, ih, T, ← H_add]
    congr 1
    push_cast
    ring

lemma T_five : T^5 = 1-25*PowerSeries.X := by
  rw [T_pow]
  norm_num only [Nat.cast_ofNat, show (5 : ℚ)/5 = 1 by norm_num]
  exact H_one

lemma rationalization :
    (PowerSeries.C 205-PowerSeries.C 5*PowerSeries.X)*G =
      PowerSeries.C 256-PowerSeries.C 64*T+PowerSeries.C 16*T^2-PowerSeries.C 4*T^3+T^4 := by
  unfold G
  rw [← mul_assoc, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq (by norm_num [T, H_const, map_ofNat])]
  simp only [map_ofNat]
  linear_combination T_five

lemma coeff_H (r : ℚ) (n : ℕ) : PowerSeries.coeff n (H r) = u r n := by
  simp [H, u]
  ring

lemma coefficient_relation (n : ℕ) : 205*a (n+1)-5*a n = d (n+1) := by
  have hc := congrArg (PowerSeries.coeff (n+1)) rationalization
  rw [T_pow 2,T_pow 3,T_pow 4] at hc
  simp only [sub_mul,mul_assoc,map_add,map_sub,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C,Nat.add_one_ne_zero,if_false,T,coeff_H] at hc
  norm_num at hc
  unfold a d
  linear_combination hc

lemma choose_step (r : ℚ) (n : ℕ) :
    ((n : ℚ)+1)*Ring.choose r (n+1) = (r-(n : ℚ))*Ring.choose r n := by
  simpa [nsmul_eq_mul, mul_comm] using Ring.choose_smul_choose r (Nat.le_succ n)

lemma u_step (r : ℚ) (n : ℕ) :
    ((n : ℚ)+1)*u r (n+1) = (25*(n : ℚ)-25*r)*u r n := by
  unfold u
  rw [pow_succ]
  linear_combination (-25 : ℚ)^n * (-25) * choose_step r n

lemma u_fourth_shift (r : ℚ)
    (hr : (5*r-1)*(5*r-2)*(5*r-3)*(5*r-4) = 0) (n : ℕ) :
    ((n : ℚ)+4)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+4) +
      (-100*(n : ℚ)-100)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+3) +
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500)*((n : ℚ)+2)*((n : ℚ)+1)*u r (n+2) +
      (-62500*(n : ℚ)^3-12500*(n : ℚ))*((n : ℚ)+1)*u r (n+1) +
      625*(5*(n : ℚ)-1)*(5*(n : ℚ)-2)*(5*(n : ℚ)-3)*(5*(n : ℚ)-4)*u r n = 0 := by
  have h0 := u_step r n
  have h1 := u_step r (n+1)
  have h2 := u_step r (n+2)
  have h3 := u_step r (n+3)
  push_cast at h1 h2 h3
  linear_combination
    ((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*h3 +
    ((n : ℚ)+2)*((n : ℚ)+1)*(-75*(n : ℚ)-25-25*r)*h2 +
    ((n : ℚ)+1)*(3750*(n : ℚ)^2+3750*(n : ℚ)+1500+
      (-75*(n : ℚ)-25-25*r)*(25*(n : ℚ)+50-25*r))*h1 +
    (-62500*(n : ℚ)^3-12500*(n : ℚ)+
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500+
        (-75*(n : ℚ)-25-25*r)*(25*(n : ℚ)+50-25*r))*(25*(n : ℚ)+25-25*r))*h0 +
    625*u r n*hr

lemma d_fourth_shift (n : ℕ) :
    ((n : ℚ)+4)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+4) +
      (-100*(n : ℚ)-100)*((n : ℚ)+3)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+3) +
      (3750*(n : ℚ)^2+3750*(n : ℚ)+1500)*((n : ℚ)+2)*((n : ℚ)+1)*d (n+2) +
      (-62500*(n : ℚ)^3-12500*(n : ℚ))*((n : ℚ)+1)*d (n+1) +
      625*(5*(n : ℚ)-1)*(5*(n : ℚ)-2)*(5*(n : ℚ)-3)*(5*(n : ℚ)-4)*d n = 0 := by
  have h1 := u_fourth_shift (1/5) (by norm_num) n
  have h2 := u_fourth_shift (2/5) (by norm_num) n
  have h3 := u_fourth_shift (3/5) (by norm_num) n
  have h4 := u_fourth_shift (4/5) (by norm_num) n
  unfold d
  linear_combination -64*h1+16*h2-4*h3+h4

end OMA.S_oeis_a025758

open OMA.S_oeis_a025758 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025758.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := d_fourth_shift (k+1)
  simp only [Nat.add_assoc, Nat.reduceAdd, ← coefficient_relation] at h
  simp only [Nat.reduceSubDiff]
  push_cast at h ⊢
  linear_combination (1/5 : ℚ)*h
