import OMAStatements.S_oeis_a005908

namespace OMA.P_oeis_a005908

open OMA.S_oeis_a005908 PowerSeries

def A : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 4
  | n + 5 => 2 * A (n + 4) + A (n + 3) - A (n + 1) - A n

def B : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 6
  | n + 5 => 2 * B (n + 4) + B (n + 3) - B (n + 1) - B n

lemma AB_rel (n : ℕ) :
    A (n + 2) = B (n + 1) + B n ∧ B (n + 3) = B (n + 2) + B (n + 1) + A (n + 2) + A (n + 1) - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 => exact ⟨rfl, rfl⟩
    | k + 5 =>
      have ha (m : ℕ) : A (m+5) = 2*A (m+4) + A (m+3) - A (m+1) - A m := rfl
      have hb (m : ℕ) : B (m+5) = 2*B (m+4) + B (m+3) - B (m+1) - B m := rfl
      have h4 := ih (k + 4) (by omega)
      have h3 := ih (k + 3) (by omega)
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      constructor <;> linarith [ha (k+2),ha (k+1),hb (k+3),hb (k+2),hb (k+1),hb k]

-- Scale the centered error by √5. This quadratic form contracts exactly
-- by the factor -goldenConj under the error recurrence.
noncomputable def d (n : ℕ) : ℝ :=
  (Real.sqrt 5 + 5) / 2 * A n - Real.sqrt 5 * B n - 1
noncomputable def Q (x y : ℝ) : ℝ := x^2 + x*y + Real.goldenRatio*y^2

lemma floor_A (n : ℕ) : ⌊Real.goldenRatio * (A n : ℝ)⌋ = B n := by
  cases n with
  | zero => simp [A,B]
  | succ k =>
    have hlo : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : Real.sqrt 5 < 9/4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hcube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq]
    have bound (m : ℕ) : Q (d (m+1)) (d (m+2)) < 3/4 := by
      induction m with
      | zero =>
        norm_num [Q, d, A, B, Real.goldenRatio]
        ring_nf
        rw [hsq, hcube]
        linarith
      | succ m ih =>
        have step : d (m+3) = Real.goldenConj * (d (m+1) + d (m+2)) := by
          unfold d
          rw [(AB_rel (m+1)).1, (AB_rel m).2, Real.goldenConj]
          push_cast
          ring_nf
          rw [hsq]
          ring
        have contract (x y : ℝ) : Q y (Real.goldenConj * (x+y)) = -Real.goldenConj * Q x y := by
          unfold Q Real.goldenConj Real.goldenRatio
          ring_nf
          rw [hsq, hcube]
          ring
        rw [show m + 1 + 2 = m + 3 from rfl, step, contract]
        unfold Real.goldenConj
        nlinarith
    have h : d (k+1)^2 < 1 := by
      have aux := bound k
      unfold Q at aux
      have hp : 1 < Real.goldenRatio := by unfold Real.goldenRatio; linarith
      nlinarith [sq_nonneg (d (k+1) + 2*d (k+2)),
        mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg (d (k+2)))]
    have hd : d (k+1) = Real.sqrt 5 * (Real.goldenRatio * (A (k+1) : ℝ) - B (k+1)) - 1 := by
      unfold d Real.goldenRatio
      ring_nf
      rw [hsq]
      ring
    rw [Int.floor_eq_iff]
    constructor
    · apply (mul_le_mul_iff_right₀ (by linarith : 0 < Real.sqrt 5)).mp; nlinarith
    · apply (mul_lt_mul_iff_right₀ (by linarith : 0 < Real.sqrt 5)).mp; nlinarith

lemma a_eq_A (n : ℕ) : a n = A n := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more k hk hs => rw [a, hs, hk, floor_A, floor_A, (AB_rel k).1]

theorem main_proof : type_of% @OMA.S_oeis_a005908.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp [a_eq_A]; rfl
  · rw [show (X * (-X ^ 3 - X ^ 2 - X + 1) : PowerSeries ℤ) = -(X ^ 4) - X ^ 3 - X ^ 2 + X by ring]
    rw [← map_ofNat C 2]
    ext n
    simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, map_neg, coeff_C_mul, one_mul,
      coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_mk, a_eq_A]
    match n with
    | 0 | 1 | 2 | 3 | 4 => norm_num [A, coeff_succ_X_mul, a_eq_A]
    | k + 5 => simp [coeff_succ_X_mul, A, a_eq_A]; ring

end OMA.P_oeis_a005908

theorem OMA.solution : type_of% @OMA.S_oeis_a005908.main := OMA.P_oeis_a005908.main_proof
