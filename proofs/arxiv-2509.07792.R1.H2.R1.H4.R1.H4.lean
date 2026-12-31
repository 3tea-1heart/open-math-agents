import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1

-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H4: hypothesis H4 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1
-- H4 := ∀ n : ℕ, (fun X : ℝ => ∑ N ∈ Finset.Icc 1 ⌊X⌋₊, ∑ d ∈ N.divisors, ArithmeticFunction.vonMangoldt d * Real.log d ^ n) ~[atTop] (fun X : ℝ => X * Real.log X ^ (n + 1) / (n + 1))

/-!
The asymptotic `sum_{N ≤ X} sum_{d | N} Lambda(d) log^n d ~ X log^(n+1) X / (n+1)`.

* The double sum is `sum_{d ≤ N} g(d) * floor(N / d)` with `g(d) = Lambda(d) log^n d`, which is within
  `sum g(d) = O(N log^n N)` (Chebyshev) of `N * sum g(d) / d`.
* The case of `g = Lambda` and Stirling-type bounds for `log N!` give Mertens' estimate.
* Summation by parts transfers it to the weight `log^n`, and the Riemann sum of `log^n` against the
  increments of `log` is `log^(n+1) N / (n+1) + O(log^n N)`.
* Finally `floor X` is replaced by `X` with the equivalences `floor X ~ X` and `log floor X ~ log X`.
-/

section

open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log

theorem OMA.vm_sandwich (f : ArithmeticFunction ℝ) (hf : ∀ d, 0 ≤ f d) (N : ℕ) :
    |∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, f d - N * ∑ d ∈ Ioc 0 N, f d / d| ≤
      ∑ d ∈ Ioc 0 N, f d := by
  simp_rw [← coe_mul_zeta_apply]
  rw [sum_Ioc_mul_zeta_eq_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  have h1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
  have h2 := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rw [Nat.floor_div_eq_div] at h2
  rw [mul_div_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (hf d)]
  exact mul_le_of_le_one_right (hf d) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem OMA.vm_mertens (N : ℕ) : |∑ d ∈ Ioc 0 N, Λ d / d - log N| ≤ log 4 + 5 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp; positivity
  have hN0 : (0 : ℝ) < N := mod_cast hN
  have h1 := OMA.vm_sandwich Λ (fun _ => vonMangoldt_nonneg) N
  have h2 := Chebyshev.psi_le_const_mul_self hN0.le
  rw [Chebyshev.psi, Nat.floor_natCast] at h2
  have e : ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, Λ d = log N.factorial := by
    simp_rw [vonMangoldt_sum]
    rw [← prod_Ico_id_eq_factorial, Nat.cast_prod]
    exact (log_prod fun x hx => Nat.cast_ne_zero.2 (by simp at hx; omega)).symm
  rw [e] at h1
  have h3 := log_le_log (by positivity) (pow_div_factorial_le_exp _ hN0.le N)
  rw [log_div (by positivity) (by positivity), log_pow, log_exp] at h3
  have h4 := log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).2 N.factorial_le_pow)
  rw [Nat.cast_pow, log_pow] at h4
  rw [abs_le] at h1 ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ hN0 <;> linarith [h1.1, h1.2]

theorem OMA.vm_key {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : b - a ≤ 1) (n : ℕ) :
    |b ^ n * (b - a) - (b ^ (n + 1) - a ^ (n + 1)) / (n + 1)| ≤ b ^ n - a ^ n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := pow_add_mul_le_add_pow ha (show 0 ≤ 2 * a + (b - a) by linarith) (n + 1)
  have h2 := abs_pow_sub_pow_le (a := b) (b := a) (n := n + 1)
  have h3 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 (pow_le_pow_left₀ ha hab n))
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ha hab _)), abs_of_nonneg (sub_nonneg.2 hab),
    abs_of_nonneg (ha.trans hab), abs_of_nonneg ha, max_eq_left hab] at h2
  rw [add_sub_cancel, Nat.add_sub_cancel, Nat.cast_add_one] at h1
  rw [Nat.add_sub_cancel, Nat.cast_add_one] at h2
  have h4 : a ^ n * (b - a) ≤ (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) := by
    rw [le_div_iff₀ hn]; linarith
  have h5 : (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) ≤ b ^ n * (b - a) := by
    rw [div_le_iff₀ hn]; linarith
  rw [abs_le]
  constructor <;> linarith

theorem OMA.vm_Bn (n N : ℕ) :
    |∑ d ∈ Ioc 0 N, Λ d * log d ^ n / d - log N ^ (n + 1) / (n + 1)| ≤
      (2 * (log 4 + 5) + 1) * log N ^ n := by
  have hS : ∀ (f : ℕ → ℝ) m, ∑ d ∈ Ioc 0 m, f d = ∑ j ∈ range m, f (j + 1) := fun f m => by
    rw [range_eq_Ico, sum_Ico_add']; rfl
  have t : ∀ k m, ∑ j ∈ range m, (log (j + 1 : ℕ) ^ k - log j ^ k) =
      log m ^ k - log (0 : ℕ) ^ k := fun k m => sum_range_sub (fun j : ℕ => log j ^ k) m
  have hl : ∀ j : ℕ, log j ≤ log (j + 1 : ℕ) ∧ log (j + 1 : ℕ) - log j ≤ 1 := by
    intro j
    rcases j.eq_zero_or_pos with rfl | hj
    · simp
    have := log_le_log (by positivity)
      (show ((j + 1 : ℕ) : ℝ) ≤ 2 * j by exact_mod_cast (by omega : j + 1 ≤ 2 * j))
    rw [log_mul two_ne_zero (by positivity)] at this
    exact ⟨log_le_log (by positivity) (by simp),
      by linarith [log_le_sub_one_of_pos (two_pos (α := ℝ))]⟩
  let u : ℕ → ℝ := fun j => log (j + 1 : ℕ) ^ n
  let w : ℕ → ℝ := fun j => Λ (j + 1) / (j + 1 : ℕ) - (log (j + 1 : ℕ) - log j)
  have hw : ∀ m, |∑ j ∈ range m, w j| ≤ log 4 + 5 := fun m => by
    have h := OMA.vm_mertens m
    have e := t 1 m
    simp only [pow_one, Nat.cast_zero, log_zero, sub_zero] at e
    rwa [hS, ← e, ← sum_sub_distrib] at h
  have hu : Monotone u := fun i j h => by
    dsimp only [u]; gcongr
  have h0 : 0 ≤ u 0 := pow_nonneg (log_natCast_nonneg _) _
  have hA : |∑ j ∈ range N, u j * w j| ≤ 2 * (log 4 + 5) * u (N - 1) := by
    have h := sum_range_by_parts u w N
    simp only [smul_eq_mul] at h
    have h1 : ‖∑ i ∈ range (N - 1), (u (i + 1) - u i) * ∑ j ∈ range (i + 1), w j‖ ≤
        ∑ i ∈ range (N - 1), (u (i + 1) - u i) * (log 4 + 5) :=
      norm_sum_le_of_le _ fun i _ => by
        have := sub_nonneg.2 (hu i.le_succ)
        rw [norm_mul, norm_of_nonneg this]
        exact mul_le_mul_of_nonneg_left (hw _) this
    rw [← sum_mul, sum_range_sub] at h1
    have h2 : ‖u (N - 1) * ∑ j ∈ range N, w j‖ ≤ u (N - 1) * (log 4 + 5) := by
      have := h0.trans (hu (N - 1).zero_le)
      rw [norm_mul, norm_of_nonneg this]
      exact mul_le_mul_of_nonneg_left (hw N) this
    rw [h]
    exact (norm_sub_le_of_le h2 h1).trans
      (by nlinarith [mul_nonneg h0 ((abs_nonneg _).trans (hw 0))])
  have hR : |∑ j ∈ range N, u j * (log (j + 1 : ℕ) - log j) - log N ^ (n + 1) / (n + 1)| ≤
      log N ^ n := by
    have e : log N ^ (n + 1) / (n + 1) =
        ∑ j ∈ range N, (log (j + 1 : ℕ) ^ (n + 1) - log j ^ (n + 1)) / (n + 1) := by
      rw [← sum_div, t]; simp
    rw [e, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ =>
      OMA.vm_key (log_natCast_nonneg j) (hl j).1 (hl j).2 n).trans ?_)
    rw [t]
    exact sub_le_self _ (pow_nonneg (log_natCast_nonneg 0) n)
  have u' : u (N - 1) = log N ^ n := by cases N <;> simp [u]
  have e : ∑ d ∈ Ioc 0 N, Λ d * log d ^ n / d =
      ∑ j ∈ range N, u j * w j + ∑ j ∈ range N, u j * (log (j + 1 : ℕ) - log j) := by
    rw [hS, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by dsimp only [u, w]; ring
  rw [e, add_sub_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [u'] at hA
  linarith

theorem OMA.vm_int (n : ℕ) :
    (fun N : ℕ => ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, Λ d * log d ^ n) ~[atTop]
      fun N => N * log N ^ (n + 1) / (n + 1) := by
  have h : (fun N : ℕ => ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, Λ d * log d ^ n -
      N * log N ^ (n + 1) / (n + 1)) =O[atTop] fun N => N * log N ^ n := by
    refine isBigO_of_le' (c := 3 * log 4 + 15) _ fun N => ?_
    have h1 := OMA.vm_sandwich ⟨fun d => Λ d * log d ^ n, by simp⟩
      (fun d => mul_nonneg vonMangoldt_nonneg (pow_nonneg (log_natCast_nonneg d) n)) N
    have h2 := mul_le_mul_of_nonneg_left (OMA.vm_Bn n N) N.cast_nonneg
    have h3 := mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self N.cast_nonneg)
      (pow_nonneg (log_natCast_nonneg N) n)
    rw [Chebyshev.psi, Nat.floor_natCast, sum_mul, mul_assoc] at h3
    have h4 : ∑ d ∈ Ioc 0 N, Λ d * log d ^ n ≤ ∑ d ∈ Ioc 0 N, Λ d * log N ^ n :=
      sum_le_sum fun d hd => by
        rw [mem_Ioc] at hd
        have := hd.1
        gcongr
        exact hd.2
    simp only [coe_mk] at h1
    rw [norm_of_nonneg (by positivity : (0 : ℝ) ≤ N * log N ^ n)]
    refine (abs_sub_le _ (N * ∑ d ∈ Ioc 0 N, Λ d * log d ^ n / d) _).trans ?_
    rw [mul_div_assoc, ← mul_sub, abs_mul, Nat.abs_cast]
    linarith
  refine (h.trans_isLittleO ?_).isEquivalent
  have l := (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) n.lt_add_one).comp_tendsto
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [div_eq_inv_mul, Function.comp_def] using
    ((isBigO_refl (fun N : ℕ => (N : ℝ)) atTop).mul_isLittleO l).const_mul_right
      (inv_ne_zero (show (n : ℝ) + 1 ≠ 0 by positivity))

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H4 := by
  intro n
  have e := isEquivalent_nat_floor (R := ℝ)
  exact ((OMA.vm_int n).comp_tendsto tendsto_nat_floor_atTop).trans
    ((e.mul ((e.log tendsto_id).pow (n + 1))).div .refl)

end
