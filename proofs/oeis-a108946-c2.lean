import OMAStatements.S_oeis_a108946_c2
import Mathlib

namespace OMA.OEISA108946C2

open OMA.S_oeis_a108946_c2

open OMA.S_oeis_a108946_c2

open PowerSeries

theorem signed_key : signedSeries * ((1-X)*(X+1)*(X^2+4*X+1)) = 1 + X + X * X := by
  have h : constantCoeff ((1-X)*(X+1)*(X^2+4*X+1) : ℚ⟦X⟧) ≠ 0 := by simp
  unfold signedSeries
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]
  ring

theorem signed_exp (P : ℚ⟦X⟧) : P * ((1-X)*(X+1)*(X^2+4*X+1))
    = P + (4:ℕ) • (P * X) - (4:ℕ) • (P * X * X * X) - P * X * X * X * X := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem dev_key : deviationSeries * (1-14*X+X^2) = 1 - (7:ℕ) • X := by
  have h : constantCoeff ((1-14*X+X^2) : ℚ⟦X⟧) ≠ 0 := by simp
  unfold deviationSeries
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]

theorem dev_exp (P : ℚ⟦X⟧) : P * (1-14*X+X^2) = P - (14:ℕ) • (P * X) + P * X * X := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem tri_key : triangularSeries * ((1-X)*(1-14*X+X^2)) = X := by
  have h : constantCoeff ((1-X)*(1-14*X+X^2) : ℚ⟦X⟧) ≠ 0 := by simp
  unfold triangularSeries
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

theorem tri_exp (P : ℚ⟦X⟧) : P * ((1-X)*(1-14*X+X^2))
    = P - (15:ℕ) • (P * X) + (15:ℕ) • (P * X * X) - P * X * X * X := by
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem a_rec (n : ℕ) : a (n+4) + 4 * a (n+3) - 4 * a (n+1) - a n = 0 := by
  have h := congrArg (coeff (n+4)) signed_key
  rw [signed_exp] at h
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_one, coeff_X] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold a
  split_ifs at h <;> first | contradiction | omega | linarith

theorem a_init : a 0 = 1 ∧ a 1 = -3 ∧ a 2 = 13 ∧ a 3 = -48 := by
  have h0 := congrArg (coeff 0) signed_key
  have h1 := congrArg (coeff 1) signed_key
  have h2 := congrArg (coeff 2) signed_key
  have h3 := congrArg (coeff 3) signed_key
  rw [signed_exp] at h0 h1 h2 h3
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_X] at h0 h1 h2 h3
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h0 h1 h2 h3
  simp only [↓reduceIte, Nat.reduceEqDiff] at h0 h1 h2 h3
  unfold a
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem D_rec (n : ℕ) : coeff (n+2) deviationSeries
    = 14 * coeff (n+1) deviationSeries - coeff n deviationSeries := by
  have h := congrArg (coeff (n+2)) dev_key
  rw [dev_exp] at h
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_one, coeff_X] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  split_ifs at h <;> first | contradiction | omega | linarith

theorem D_init : coeff 0 deviationSeries = 1 ∧ coeff 1 deviationSeries = 7 := by
  have h0 := congrArg (coeff 0) dev_key
  have h1 := congrArg (coeff 1) dev_key
  rw [dev_exp] at h0 h1
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_X] at h0 h1
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h0 h1
  simp only [↓reduceIte, Nat.reduceEqDiff] at h0 h1
  refine ⟨?_, ?_⟩ <;> linarith

theorem t_rec (n : ℕ) : triangular (n+3)
    = 15 * triangular (n+2) - 15 * triangular (n+1) + triangular n := by
  have h := congrArg (coeff (n+3)) tri_key
  rw [tri_exp] at h
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_X] at h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h
  unfold triangular
  split_ifs at h <;> first | contradiction | omega | linarith

theorem t_init : triangular 0 = 0 ∧ triangular 1 = 1 ∧ triangular 2 = 15 := by
  have h0 := congrArg (coeff 0) tri_key
  have h1 := congrArg (coeff 1) tri_key
  have h2 := congrArg (coeff 2) tri_key
  rw [tri_exp] at h0 h1 h2
  simp only [map_add, map_sub, map_nsmul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_X] at h0 h1 h2
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h0 h1 h2
  simp only [↓reduceIte, Nat.reduceEqDiff] at h0 h1 h2
  unfold triangular
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem E_all (m : ℕ) : a (2*m+2) + 4 * a (2*m+1) + a (2*m) = 2
    ∧ a (2*m+3) + 4 * a (2*m+2) + a (2*m+1) = 1 := by
  induction m with
  | zero =>
    obtain ⟨h0, h1, h2, h3⟩ := a_init
    show a 2 + 4 * a 1 + a 0 = 2 ∧ a 3 + 4 * a 2 + a 1 = 1
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨e1, e2⟩ := ih
    have r1 := a_rec (2*m)
    have r2 := a_rec (2*m+1)
    show a (2*m+4) + 4 * a (2*m+3) + a (2*m+2) = 2
      ∧ a (2*m+5) + 4 * a (2*m+4) + a (2*m+3) = 1
    have r2' : a (2*m+5) + 4 * a (2*m+4) - 4 * a (2*m+2) - a (2*m+1) = 0 := r2
    constructor <;> linarith

theorem Q_all (n : ℕ) : 8 * a (2*n) = coeff n deviationSeries + coeff (n+1) deviationSeries
    ∧ 2 * a (2*n+1) = 1 - coeff (n+1) deviationSeries := by
  induction n with
  | zero =>
    obtain ⟨h0, h1, -, -⟩ := a_init
    obtain ⟨d0, d1⟩ := D_init
    show 8 * a 0 = coeff 0 deviationSeries + coeff 1 deviationSeries
      ∧ 2 * a 1 = 1 - coeff 1 deviationSeries
    constructor <;> linarith
  | succ n ih =>
    obtain ⟨q1, q2⟩ := ih
    obtain ⟨e1, e2⟩ := E_all n
    have dr := D_rec n
    show 8 * a (2*n+2) = coeff (n+1) deviationSeries + coeff (n+2) deviationSeries
      ∧ 2 * a (2*n+3) = 1 - coeff (n+2) deviationSeries
    constructor <;> linarith

theorem T_all (n : ℕ) :
    96 * triangular n = coeff n deviationSeries + coeff (n+1) deviationSeries - 8
    ∧ 96 * triangular (n+1) = coeff (n+1) deviationSeries + coeff (n+2) deviationSeries - 8
    ∧ 96 * triangular (n+2) = coeff (n+2) deviationSeries + coeff (n+3) deviationSeries - 8 := by
  induction n with
  | zero =>
    obtain ⟨t0, t1, t2⟩ := t_init
    obtain ⟨d0, d1⟩ := D_init
    have d2 := D_rec 0
    have d3 := D_rec 1
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have tr := t_rec n
    have d1 := D_rec n
    have d2 := D_rec (n+1)
    have d3 := D_rec (n+2)
    linarith

theorem main' : 
    ∀ n : ℕ,
    c (2*n)=24*triangular n ∧ c (2*n+1)= -deviation (n+2) ∧
    d (2*n)= -2 ∧ d (2*n+1)= -1
    := by
  intro n
  obtain ⟨e1, e2⟩ := E_all n
  obtain ⟨q1, q2⟩ := Q_all n
  obtain ⟨t1, -, -⟩ := T_all n
  have hdev : deviation (n+2) = coeff (n+1) deviationSeries := rfl
  rw [hdev]
  show a (2*n) - 4 * a (2*n+1) - a (2*n+2) = 24 * triangular n
    ∧ a (2*n+1) - 4 * a (2*n+2) - a (2*n+3) = -coeff (n+1) deviationSeries
    ∧ -a (2*n) - 4 * a (2*n+1) - a (2*n+2) = -2
    ∧ -a (2*n+1) - 4 * a (2*n+2) - a (2*n+3) = -1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end OMA.OEISA108946C2

theorem OMA.solution : type_of% @OMA.S_oeis_a108946_c2.main := by
  exact OMA.OEISA108946C2.main'
