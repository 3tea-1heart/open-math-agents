import OMAStatements.S_mo_8558
import Mathlib

/-! Let `p` be the series with `p (1 - X)² = 1 - X + a X`. Lagrange inversion is replaced by one explicit map: the coefficient of `X^k` in `T u` is
that of `u R p^k`, where `R = 1 - X p' / p`. Shifting coefficients gives `T (X u) = X T (p u)` (`L`), and the derivative of `p^(n+1)` gives
`T 1 = 1` (`Z`, `O`). Writing `u = X w + c`, an induction on the coefficient alone shows that `T` is multiplicative (`M`). Applying `T` to the
equation of `p` shows that `T p` solves the equation for `G` (`E`); its coefficients are those of `p^(k+1) / (k + 1)`, that is `moment a k` (`c`).
Two solutions `G`, `H` satisfy `(G - H) (1 + X W) = 0`, so the solution is unique. No fixed point has to be constructed. -/

open PowerSeries OMA.S_mo_8558
theorem OMA.solution : type_of% @OMA.S_mo_8558.main := by
  intro a G
  generalize d : ((X * a • mk 1 + 1) * mk 1 : ℝ⟦X⟧) = p
  have i : p⁻¹ * p = 1 := PowerSeries.inv_mul_cancel _ (by simp [← d])
  let R := 1 - X * derivative ℝ p * p⁻¹
  have Z (n k : ℕ) : (n + 1 : ℝ) * coeff k (R * p ^ (n + 1)) = (n + 1 - k) * coeff k (p ^ (n + 1)) := by
    rw [show R * p ^ (n + 1) = p ^ (n + 1) - X * (p ^ n * derivative ℝ p) by linear_combination -X * derivative ℝ p * p ^ n * i, map_sub]
    rcases k with _ | k
    · simp
    have := coeff_derivative (p ^ (n + 1)) k
    rw [Derivation.leibniz_pow, map_nsmul] at this
    simp at *
    linarith
  let T (u : ℝ⟦X⟧) : ℝ⟦X⟧ := mk fun k ↦ coeff k (u * (R * p ^ k))
  have L c u v : T (X * u + C c * v) = X * T (p * u) + C c * T v := by
    ext (_ | k) <;> simp [T, add_mul, mul_assoc]
    ring_nf
  have O : T 1 = 1 := by
    ext (_ | k)
    · simp [T, R]
    · simpa [T, coeff_one, Nat.cast_add_one_ne_zero k] using Z k (k + 1)
  have M u v : T (u * v) = T u * T v := by
    ext k
    induction k generalizing u v with
    | zero => simp [T, R]
    | succ k h =>
      obtain ⟨w, c, rfl⟩ : ∃ w c, u = X * w + C c * 1 := ⟨_, _, by simpa using eq_X_mul_shift_add_const u⟩
      rw [show (X * w + C c * 1) * v = X * (w * v) + C c * v by ring, L, L, ← mul_assoc]
      simp [add_mul, mul_assoc, ← h, O]
  have c k : coeff k (T p) = moment a k := by
    have := Z k k
    rw [moment, eq_div_iff (by positivity)]
    simp [T, mul_left_comm p, ← pow_succ'] at *
    rw [mul_comm, this, ← d, mul_pow, add_pow, Finset.sum_mul, map_sum, Finset.sum_range_succ]
    refine (add_eq_left.2 ?_).trans (Finset.sum_congr rfl fun l h ↦ ?_)
    · simp [mul_pow, smul_pow, mul_assoc, coeff_X_pow_mul']
    · simp at h
      simp [mul_pow, smul_pow, mul_assoc, coeff_X_pow_mul', h, ← nsmul_eq_mul, mul_smul_comm, ← pow_add]
      rw [← add_assoc, mk_one_pow_eq_mk_choose_add, coeff_mk, Nat.choose_symm_add, show l + k + (k - l) = 2 * k by omega]
      simp
      ring
  have E : T p * (1 - X * T p) ^ 2 = 1 - X * T p + C a * (X * T p) := by
    have h : T (p * ((X * C (-1) + C 1 * 1) * (X * C (-1) + C 1 * 1))) = T (X * C (a - 1) + C 1 * 1) := by
      congr 1
      rw [← d]
      simp [smul_eq_C_mul]
      linear_combination (1 - X + C a * X * (mk 1 * (1 - X) + 1)) * mk_one_mul_one_sub_eq_one ℝ
    have t c : T (p * C c) = C c * T p := by ext; simp [T, mul_comm p, mul_assoc]
    rw [M, M, L, L, O, t, t] at h
    simp at h
    linear_combination h
  constructor <;> intro g
  · have e : (G - T p) * (1 + X * (1 - C a - 2 * (G + T p) + X * (G ^ 2 + G * T p + T p ^ 2))) = 0 := by linear_combination g - E
    rwa [sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right fun h ↦ by simpa using congrArg constantCoeff h)]
  · rwa [show G = T p from ext fun k ↦ (g k).trans (c k).symm]
