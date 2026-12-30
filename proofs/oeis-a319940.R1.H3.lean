import OMAReductions.R_oeis_a319940_R1

-- Step oeis-a319940.R1.H3: hypothesis H3 of reduction oeis-a319940.R1
-- Credit: @sobrien032
-- Method: the rows are turned into an integer recursion (`c`, counting pointer structures reachable from a
-- root; `lemma1` is the identity linking it to the row series). Modulo 2 two instances of the recursion
-- (`key`) give the odd-row parity directly.

namespace A319940

open PowerSeries Finset

/-- the row series `exp(-t A) / (1 - t x)^t` -/
noncomputable def F (A : ℚ⟦X⟧) (t : ℕ) : ℚ⟦X⟧ :=
  subst (C (-(t : ℚ)) * A) (exp ℚ) * (1 - C (t : ℚ) * X)⁻¹ ^ t

/-- `u e_u = Σ_{j<u} (t^(j+2) - (j+1) a_(j+1) t) e_(u-1-j)` -/
theorem deriv_rec (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (t u : ℕ) :
    (u : ℚ) * coeff u (F A t) =
      ∑ j ∈ range u, ((t : ℚ) ^ (j + 2) - (j + 1) * coeff (j + 1) A * t) *
        coeff (u - 1 - j) (F A t) := by
  have hQ : (1 - C (t : ℚ) * X)⁻¹ = rescale (t : ℚ) (mk 1) := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    simpa [rescale_X] using congrArg (rescale (t : ℚ)) (mk_one_mul_one_sub_eq_one ℚ)
  have h : d⁄dX ℚ (F A t) = (d⁄dX ℚ (C (-(t : ℚ)) * A) +
      C ((t : ℚ) ^ 2) * (1 - C (t : ℚ) * X)⁻¹) * F A t := by
    rw [F, Derivation.leibniz, derivative_pow, derivative_inv',
      derivative_subst (HasSubst.of_constantCoeff_zero' (by simp [hA0])), derivative_exp]
    cases t <;> simp
    ring
  cases u with
  | zero => simp
  | succ v =>
    rw [Nat.cast_succ, mul_comm, ← coeff_derivative, h, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j _ => ?_
    rw [hQ, map_add, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_mk,
      Nat.add_sub_cancel, Pi.one_apply]
    push_cast
    ring

/-- the stack recursion: `c a m k d` = signed number of ways `k` pending pointers, with `d` vertices
already discovered, discover exactly `m` new vertices -/
def c (a : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | m, 0, _ => if m = 0 then 1 else 0
  | m, k + 1, d => d * c a m k d
      + ∑ j : Fin m, (c a (m - 1 - j) (k + 1 + j + 1) (d + 1 + j)
        - (j.1 + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j))
termination_by m k _ => (m, k)

theorem c_succ (a : ℕ → ℤ) (m k d : ℕ) :
    c a m (k + 1) d = d * c a m k d
      + ∑ j ∈ range m, (c a (m - 1 - j) (k + 1 + j + 1) (d + 1 + j)
        - (j + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) (d + 1 + j)) := by
  rw [c, sum_range]

/-- Lemma 1 in stack form -/
theorem lemma1 (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = a j) (t : ℕ) :
    ∀ u s k, s + u = t →
      ∑ i ∈ range (u + 1), c a i k s * coeff (u - i) (F A t)
        = (t : ℚ) ^ k * coeff u (F A t) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ihu =>
    intro s k hs
    induction k with
    | zero => simp [c, ite_mul]
    | succ k ih =>
      push_cast [c_succ a _ k s]
      simp only [add_mul (_ * _), sum_add_distrib, sum_mul, mul_assoc, ← mul_sum, ih]
      rw [sum_comm' (t' := range u) (s' := fun j => Ico (j + 1) (u + 1)) (by simp; omega),
        show (t : ℚ) ^ (k + 1) * coeff u (F A t) = s * (t ^ k * coeff u (F A t))
          + t ^ k * (u * coeff u (F A t)) by rw [← hs]; push_cast; ring,
        deriv_rec A hA0, mul_sum]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [sum_Ico_eq_sum_range, Nat.add_sub_add_right, show u - j = u - 1 - j + 1 by omega]
      simp only [show ∀ i, j + 1 + i - 1 - j = i by omega,
        show ∀ i, u - (j + 1 + i) = u - 1 - j - i by omega,
        sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum,
        ihu (u - 1 - j) (by omega) (s + 1 + j) _ (by omega), ha]
      ring

/-- rows give `c a m (k+1) 0 = 0` -/
theorem c_at_zero (A : ℚ⟦X⟧) (hA0 : constantCoeff A = 0) (a : ℕ → ℤ)
    (ha : ∀ j, coeff j A = a j) (hrow : ∀ n : ℕ, 0 < n → coeff n (F A n) = 0) (m k : ℕ) :
    c a m (k + 1) 0 = 0 := by
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    have h := lemma1 A hA0 a ha m m 0 (k + 1) (by omega)
    have h0 : coeff 0 (F A m) = 1 := by
      rw [F, coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
        coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp [hA0])), finsum_eq_single _ 0]
      · simp
      · intro d hd
        simp [hA0, hd]
    rw [sum_range_succ, sum_eq_zero fun i hi => by simp [ih i (mem_range.mp hi)]] at h
    cases m <;> simpa [h0, hrow] using h

theorem cz_shift (a : ℕ → ℤ) (m k d : ℕ) : (c a m k (d + 2) : ZMod 2) = c a m k d := by
  induction m, k, d using c.induct with
  | case3 m k d h h1 h2 =>
    rw [c, c]
    simp [show ∀ j, d + 2 + 1 + j = d + 1 + j + 2 by omega, h, h1, h2, CharTwo.two_eq_zero]
  | _ => simp [c]

theorem cz (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k d : ℕ) :
    (c a m (k + 1) d : ZMod 2) = d * c a m (k + 1) 1 := by
  induction d using Nat.twoStepInduction with
  | zero => simp [hzero]
  | one => simp
  | more d ih _ => simp [cz_shift, ih, CharTwo.two_eq_zero]

theorem cz_succ (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m k d : ℕ) :
    (c a m (k + 1) d : ZMod 2) = d * c a m k d + ∑ j ∈ range m, (d + 1 + j : ZMod 2) *
      (c a (m - 1 - j) (k + 1 + j + 1) 1 - (j + 1) * a (j + 1) * c a (m - 1 - j) (k + 1) 1) := by
  push_cast [c_succ a m k d]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [cz a hzero _ _ (d + 1 + j), cz a hzero _ k (d + 1 + j)]
  push_cast
  ring

theorem c_one (a : ℕ → ℤ) (k : ℕ) : c a 0 k 1 = 1 := by
  induction k <;> rw [c] <;> simp [*]

theorem key (a : ℕ → ℤ) (hzero : ∀ m k, c a m (k + 1) 0 = 0) (m : ℕ) :
    ∑ j ∈ range m, (j : ZMod 2) * a (j + 2) * c a (m - 1 - j) 1 1 = 0 := by
  have ha1 := hzero 1 0
  rw [c] at ha1
  simp [c_one] at ha1
  replace ha1 : a 1 = 1 := by omega
  have h0 := cz_succ a hzero (m + 1) 0 0
  have h1 := cz_succ a hzero m 1 1
  rw [hzero, sum_range_succ'] at h0
  simp [ha1, add_assoc] at h0 h1
  rw [h1, add_sub_cancel_left, ← sum_add_distrib] at h0
  refine Eq.trans (sum_congr rfl fun j _ => ?_) h0.symm
  rw [show m - (j + 1) = m - 1 - j by omega, show 1 + (j + 2) = 2 + (j + 1) by omega]
  have sq : ∀ x : ZMod 2, x * (x + 1) = 0 := by decide
  have := sq j
  grind

end A319940

open A319940 PowerSeries Finset in
theorem OMA.solution : OMA.R_oeis_a319940_R1.H3 := by
  intro A ⟨hA0, hrows⟩ hden n hn hodd hprev
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ j, coeff j A = a j :=
    ⟨_, fun j => (Rat.coe_int_num_of_den_eq_one (hden j)).symm⟩
  have hzero := c_at_zero A hA0 a ha fun n hn => by
    rw [← hrows n hn, F]
    congr 2
    rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← mul_pow,
      PowerSeries.inv_mul_cancel _ (by simp), one_pow]
  simp only [ha, Rat.num_intCast, ← Int.even_iff, ← ZMod.intCast_eq_zero_iff_even] at hprev ⊢
  obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 3 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m - 1, by omega⟩
  have h := key a hzero (2 * q + 2)
  rw [sum_range_succ, sum_eq_zero, zero_add, show 2 * q + 2 - 1 - (2 * q + 1) = 0 by omega,
    c_one] at h
  · simpa [CharTwo.two_eq_zero] using h
  · intro j hj
    have := mem_range.mp hj
    cases j with
    | zero => simp
    | succ j => rw [hprev _ (by omega) (by omega), mul_zero, zero_mul]
