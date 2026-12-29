import OMAStatements.S_strong_monodromy_conjecture_regular_functions

open OMA.S_strong_monodromy_conjecture_regular_functions
open MvPowerSeries
open scoped Polynomial

namespace MonomialProof

variable {d : ℕ}

/-- 各个坐标实际被求导的次数。 -/
noncomputable def orders : List (Fin d) → Fin d →₀ ℕ
  | [] => 0
  | i :: w => Finsupp.single i 1 + orders w

lemma orders_surjective (m : Fin d →₀ ℕ) : ∃ w, orders w = m := by
  induction m using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add i n m _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n h =>
      obtain ⟨w, hw⟩ := h
      exact ⟨i :: w, by rw [orders, hw, Finsupp.single_add]; ac_rfl⟩

/-- 对 x^{(s+1)m} 求 α 阶偏导时出现的下降阶乘。 -/
noncomputable def factor (m α : Fin d →₀ ℕ) : ℂ[X] :=
  ∏ i, ∏ j ∈ Finset.range (α i), ((m i : ℂ[X]) * (Polynomial.X + 1) - (j : ℂ[X]))

lemma factor_step (m α : Fin d →₀ ℕ) (i : Fin d) :
    factor m (Finsupp.single i 1 + α) =
      factor m α * ((m i : ℂ[X]) * (Polynomial.X + 1) - (α i : ℂ[X])) := by
  let g := fun t => (m t : ℂ[X]) * (Polynomial.X + 1) - (α t : ℂ[X])
  change _ = factor m α * g i
  rw [← Fintype.prod_ite_eq' i g, factor, factor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : t = i
  · subst t
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, if_true, Nat.one_add,
      Finset.prod_range_succ, g]
  · simp [Finsupp.single_eq_of_ne h, h]

lemma coeff_partials (m : Fin d →₀ ℕ) (k : ℕ) (w : List (Fin d)) (u : Fin d →₀ ℕ) :
    coeff u (partials w (monomial ((k + 1) • m) (1 : ℂ))) =
      if u + orders w = (k + 1) • m then (factor m (orders w)).eval (k : ℂ) else 0 := by
  induction w generalizing u with
  | nil => simp [partials, orders, coeff_monomial, factor]
  | cons i w ih =>
    rw [partials, coeff_pderiv, ih, orders, add_assoc, factor_step]
    split_ifs with h
    · have hi := congrArg (fun v : Fin d →₀ ℕ => (v i : ℂ)) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.smul_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hi
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_natCast, Polynomial.eval_natCast]
      congr 1
      linear_combination hi
    · rw [zero_mul]

/-- 超出单项式次数时，下降阶乘的乘积中出现零项。 -/
lemma factor_vanishes (m α : Fin d →₀ ℕ) (k : ℕ) (h : ¬ α ≤ (k + 1) • m) :
    (factor m α).eval (k : ℂ) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finsupp.le_def.mpr h)
  simp only [factor, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge hi))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_natCast,
    Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- 补回被偏导消去的幂，避免在幂级数环中引入负指数。 -/
lemma shift_partials (m : Fin d →₀ ℕ) (k : ℕ) (w : List (Fin d)) :
    partials w (monomial ((k + 1) • m) (1 : ℂ)) * monomial (orders w) 1 =
      monomial ((k + 1) • m) ((factor m (orders w)).eval (k : ℂ)) := by
  apply MvPowerSeries.ext
  intro u
  rw [coeff_mul_monomial, coeff_monomial]
  by_cases h : orders w ≤ u
  · rw [if_pos h, mul_one, coeff_partials, tsub_add_cancel_of_le h]
  · rw [if_neg h]
    split_ifs with hu
    · subst u
      exact (factor_vanishes m _ k h).symm
    · rfl

/-- 提取 x^{km} 的系数。只有每个方向的求导次数都至少为 mᵢ 才能贡献。 -/
lemma coeff_term (m : Fin d →₀ ℕ) (k : ℕ) (w : List (Fin d)) (a : MvPowerSeries (Fin d) ℂ) :
    coeff (k • m) (a * partials w (monomial ((k + 1) • m) (1 : ℂ))) =
      if m ≤ orders w then
        coeff (orders w - m) a * (factor m (orders w)).eval (k : ℂ) else 0 := by
  rw [← mul_one (coeff (k • m) _), ← coeff_add_mul_monomial _ (orders w),
    mul_assoc, shift_partials, coeff_mul_monomial, succ_nsmul]
  simp only [add_le_add_iff_left, add_tsub_add_eq_tsub_left]

lemma factor_dvd (m α : Fin d →₀ ℕ) (h : m ≤ α) : factor m m ∣ factor m α := by
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono (h i))

/-- 由所有整数特化处的等式恢复关于 s 的多项式恒等式。 -/
lemma necessary (m : Fin d →₀ ℕ) (q : ℂ[X]) (h : BernsteinEq m q) :
    factor m m ∣ q := by
  obtain ⟨r, c, a, w, he⟩ := h
  let summand (j : Fin r) : ℂ[X] :=
    if m ≤ orders (w j) then
      c j * (Polynomial.C (coeff (orders (w j) - m) (a j)) * factor m (orders (w j)))
    else 0
  have hq : q = ∑ j, summand j := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨k, rfl⟩
    change q.eval (k : ℂ) = (∑ j, summand j).eval (k : ℂ)
    have hk := congrArg (coeff (k • m)) (he k)
    simp only [monomial_pow, one_pow, coeff_smul, coeff_monomial_same, mul_one,
      map_sum, coeff_term] at hk
    rw [hk, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : m ≤ orders (w j) <;> simp [summand, hj]
  rw [hq]
  apply Finset.dvd_sum
  intro j _
  unfold summand
  split_ifs with hj
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (factor_dvd m _ hj) _) _
  · exact dvd_zero _

/-- 反向直接取各方向恰好求导 mᵢ 次的常系数算子，再乘以商多项式。 -/
lemma sufficient (m : Fin d →₀ ℕ) (q : ℂ[X]) (h : factor m m ∣ q) :
    BernsteinEq m q := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨w, hw⟩ := orders_surjective m
  refine ⟨1, fun _ => p, fun _ => 1, fun _ => w, ?_⟩
  intro k
  have hp : partials w (monomial m (1 : ℂ) ^ (k + 1)) =
      (factor m m).eval (k : ℂ) • (monomial m (1 : ℂ) ^ k) := by
    rw [monomial_pow, monomial_pow, one_pow, one_pow]
    apply MvPowerSeries.ext
    intro u
    rw [coeff_partials, hw, succ_nsmul, coeff_smul, coeff_monomial]
    simp only [add_left_inj, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_one, one_mul, hp, ← mul_smul, Polynomial.eval_mul, mul_comm]

lemma factor_ne_zero (m : Fin d →₀ ℕ) : factor m m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have h := congrArg (Polynomial.eval (0 : ℂ)) he
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
    zero_add, mul_one, sub_eq_zero, Nat.cast_inj] at h
  exact (Finset.mem_range.mp hj).ne h.symm

lemma denom_dvd (m : Fin d →₀ ℕ) (hm : ∀ i, 0 < m i) :
    (topZeta m).denom ∣ factor m m := by
  let D := ∏ i, ((m i : ℂ[X]) * Polynomial.X + 1)
  have hz : (topZeta m).denom ∣ D := by
    simpa only [topZeta, D, map_one] using RatFunc.denom_div_dvd (1 : ℂ[X]) D
  apply hz.trans
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  have hi : m i - 1 ∈ Finset.range (m i) := Finset.mem_range.mpr (Nat.sub_lt (hm i) Nat.one_pos)
  have hlast : (m i : ℂ[X]) * Polynomial.X + 1 =
      (m i : ℂ[X]) * (Polynomial.X + 1) - ((m i - 1 : ℕ) : ℂ[X]) := by
    rw [Nat.cast_sub (hm i), Nat.cast_one]
    ring
  rw [hlast]
  exact Finset.dvd_prod_of_mem (fun j : ℕ => (m i : ℂ[X]) * (Polynomial.X + 1) - (j : ℂ[X])) hi

end MonomialProof

open MonomialProof

theorem OMA.solution :
    type_of% @OMA.S_strong_monodromy_conjecture_regular_functions.main := by
  intro n m hm
  let b := normalize (factor m m)
  have hd : (topZeta m).denom ∣ b := dvd_normalize_iff.mpr (denom_dvd m hm)
  refine ⟨Polynomial.monic_normalize (factor_ne_zero m), ?_, hd, ?_⟩
  · intro q
    rw [normalize_dvd_iff]
    exact ⟨necessary m q, sufficient m q⟩
  · intro s hs
    exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hd hs
