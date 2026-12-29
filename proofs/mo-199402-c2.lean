import OMAStatements.S_mo_199402_c2

namespace OMA.P_mo_199402_c2

open Polynomial OMA.S_mo_199402_c2

/-- real Bernoulli polynomial -/
noncomputable def B (n : ℕ) : ℝ[X] := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)

/-- Faulhaber polynomial -/
noncomputable def F (d : ℕ) : ℝ[X] := C (1 / (2 * (d : ℝ) + 1)) * (B (2 * d + 1)).comp (1 + X)

/-- the denominator -/
noncomputable def D : ℝ[X] := X * (X + 1) * (C 2 * X + 1)

lemma D_eval (x : ℝ) : D.eval x = x * (x + 1) * (2 * x + 1) := by simp [D]

lemma F_eval (d : ℕ) (x : ℝ) : (F d).eval x = (B (2 * d + 1)).eval (1 + x) / (2 * d + 1) := by
  simp [F]; ring

lemma B_step (n : ℕ) (x : ℝ) :
    (B n).eval (1 + x) = (B n).eval x + n * x ^ (n - 1) := by
  have h := congrArg (fun p => (p.map (algebraMap ℚ ℝ)).eval x) (bernoulli_comp_one_add_X n)
  simpa [B, Polynomial.map_comp] using h

lemma B_refl (n : ℕ) (x : ℝ) : (B n).eval (1 - x) = (-1) ^ n * (B n).eval x := by
  have h := congrArg (fun p => (p.map (algebraMap ℚ ℝ)).eval x) (bernoulli_comp_one_sub_X n)
  simpa [B, Polynomial.map_comp] using h

lemma B_zero (d : ℕ) (hd : 1 ≤ d) : (B (2 * d + 1)).eval 0 = 0 := by
  have h : (Polynomial.bernoulli (2 * d + 1)).eval 0 = 0 := by
    rw [bernoulli_eval_zero, bernoulli_eq_zero_of_odd ⟨d, rfl⟩ (by omega)]
  have := congrArg (algebraMap ℚ ℝ) h
  rw [B, eval_map, eval₂_at_zero]
  rw [← coeff_zero_eq_eval_zero, map_zero] at this
  exact this

lemma F_step (d : ℕ) (x : ℝ) : (F d).eval (x + 1) = (F d).eval x + (x + 1) ^ (2 * d) := by
  rw [F_eval, F_eval, B_step, add_comm x 1]
  have : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma F_refl (d : ℕ) (x : ℝ) : (F d).eval (-1 - x) = -(F d).eval x := by
  rw [F_eval, F_eval, show 1 + (-1 - x) = 1 - (1 + x) by ring, B_refl,
    Odd.neg_one_pow ⟨d, rfl⟩]
  ring

lemma F_zero (d : ℕ) (hd : 1 ≤ d) : (F d).eval 0 = 0 := by
  have h := F_step d (-1)
  have h2 : (F d).eval (-1) = 0 := by
    rw [F_eval, show (1 : ℝ) + -1 = 0 by ring, B_zero d hd, zero_div]
  rw [h2] at h
  simpa [show 2 * d ≠ 0 by omega] using h

lemma F_neg_one (d : ℕ) (hd : 1 ≤ d) : (F d).eval (-1) = 0 := by
  have := F_refl d 0
  simpa [F_zero d hd] using this

lemma F_neg_half (d : ℕ) : (F d).eval (-1 / 2) = 0 := by
  have := F_refl d (-1 / 2)
  rw [show (-1 : ℝ) - -1 / 2 = -1 / 2 by ring] at this
  linarith

lemma F_half (d : ℕ) : (F d).eval (1 / 2) = (1 / 2) ^ (2 * d) := by
  have := F_step d (-1 / 2)
  rw [F_neg_half, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, zero_add] at this
  exact this

lemma F_one (d : ℕ) (hd : 1 ≤ d) : (F d).eval 1 = 1 := by
  have := F_step d 0
  simpa [F_zero d hd] using this

lemma F_nat (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    (F d).eval (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * d) := by
  induction n with
  | zero => simpa using F_zero d hd
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    push_cast
    exact F_step d n

lemma F_nonneg (d : ℕ) (x : ℝ) (hx : 0 ≤ x) (h : 0 ≤ (F d).eval x) (m : ℕ) :
    0 ≤ (F d).eval (x + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have := F_step d (x + m)
    push_cast
    rw [← add_assoc, this]
    positivity

lemma F_big (d : ℕ) (hd : 1 ≤ d) (x : ℝ) (k : ℤ) (hk : 2 * x = k) (h3 : 3 ≤ k) :
    (9 / 4 : ℝ) ^ d ≤ (F d).eval x := by
  have hx : (3 / 2 : ℝ) ≤ x := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast h3
    linarith
  have key : 0 ≤ (F d).eval (x - 1) := by
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := Int.even_or_odd k
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨(j - 2).toNat, by omega⟩
      have := F_nonneg d 1 (by norm_num) (by rw [F_one d hd]; norm_num) m
      rw [hj] at hk
      push_cast at hk
      rwa [show x - 1 = 1 + m by linarith]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨(j - 1).toNat, by omega⟩
      have := F_nonneg d (1 / 2) (by norm_num) (by rw [F_half]; positivity) m
      rw [hj] at hk
      push_cast at hk
      rwa [show x - 1 = 1 / 2 + m by linarith]
  have h := F_step d (x - 1)
  rw [sub_add_cancel] at h
  have h2 : (9 / 4 : ℝ) ^ d ≤ x ^ (2 * d) := by
    rw [pow_mul]
    gcongr
    nlinarith
  linarith

lemma F_deriv (d : ℕ) (x : ℝ) : (derivative (F d)).eval x = (B (2 * d)).eval (1 + x) := by
  have h : derivative (B (2 * d + 1)) = C (2 * (d : ℝ) + 1) * B (2 * d) := by
    rw [B, derivative_map, derivative_bernoulli, B]
    simp
    exact Or.inl (Or.inl (map_ofNat C 2).symm)
  have : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  rw [F, derivative_C_mul, derivative_comp, h]
  simp
  field_simp

lemma D_ne : D ≠ 0 := by
  intro h
  have := D_eval 1
  rw [h] at this
  norm_num at this

lemma isQ_iff (d : ℕ) (hd : 1 ≤ d) (P : ℝ[X]) : IsQuotient d P ↔ F d = D * P := by
  constructor
  · intro h
    apply eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (fun a b hab => by simpa using hab))
    rintro _ ⟨n, rfl⟩
    have h1 := h (n + 1) (by omega)
    show (F d).eval ((n + 1 : ℕ) : ℝ) = (D * P).eval ((n + 1 : ℕ) : ℝ)
    rw [eval_mul, h1, F_nat d hd, D_eval]
    have : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1) * (2 * (n + 1 : ℕ) + 1) ≠ 0 := by positivity
    field_simp
  · intro h n hn
    have h1 := congrArg (eval (n : ℝ)) h
    rw [eval_mul, F_nat d hd, D_eval] at h1
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ) * (n + 1) * (2 * n + 1) ≠ 0 := by positivity
    rw [h1]
    field_simp

lemma exQ (d : ℕ) (hd : 1 ≤ d) : ∃ P, F d = D * P := by
  obtain ⟨Q1, h1⟩ := dvd_iff_isRoot.mpr (show IsRoot (F d) 0 from F_zero d hd)
  have e1 : IsRoot Q1 (-1) := by
    have := F_neg_one d hd
    rw [h1] at this
    simpa using this
  obtain ⟨Q2, h2⟩ := dvd_iff_isRoot.mpr e1
  have e2 : IsRoot Q2 (-1 / 2) := by
    have := F_neg_half d
    rw [h1, h2] at this
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    norm_num at this
    simpa [IsRoot, neg_div] using this
  obtain ⟨Q3, h3⟩ := dvd_iff_isRoot.mpr e2
  refine ⟨C (1 / 2) * Q3, ?_⟩
  rw [h1, h2, h3, D]
  have : (C 2 * X + 1 : ℝ[X]) = C 2 * (X - C (-1 / 2)) := by
    rw [mul_sub, ← C_mul]; norm_num
  rw [this]
  have h4 : (C 2 : ℝ[X]) * C (1 / 2) = 1 := by rw [← C_mul]; norm_num
  simp only [map_neg, map_one, map_zero]
  linear_combination (-(X * (X + 1) * (X - C (-1 / 2)) * Q3)) * h4

/-! Growth -/

lemma tail_bound (p : ℕ) (hp : 2 ≤ p) (t : ℕ → ℝ) (ht : ∀ n, |t n| ≤ 1) (s : ℝ)
    (h : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ p * t n) s) :
    |t 1| - (1 / 2) ^ (p - 2) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2) ≤ |s| := by
  have h1 : HasSum (fun n : ℕ => if n = 1 then t 1 else 0) (t 1) := hasSum_ite_eq 1 (t 1)
  have h2 := h.sub h1
  have h3 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (p - 2) * (1 / (n : ℝ) ^ 2))
      ((1 / 2) ^ (p - 2) * (∑' n : ℕ, 1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num)).hasSum.mul_left _
  have h4 := tsum_of_norm_bounded (f := fun n : ℕ => 1 / (n : ℝ) ^ p * t n -
    if n = 1 then t 1 else 0) h3 (by
      intro n
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · simp [show p ≠ 0 by omega]
        · simp
      · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [if_neg (by omega), sub_zero, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ p)]
        calc 1 / (n : ℝ) ^ p * |t n| ≤ 1 / (n : ℝ) ^ p * 1 := by gcongr; exact ht n
          _ = (1 / n) ^ (p - 2) * (1 / (n : ℝ) ^ 2) := by
            rw [one_div_pow, mul_one, one_div_mul_one_div, ← pow_add]
            congr 2; omega
          _ ≤ _ := by gcongr)
  rw [h2.tsum_eq, Real.norm_eq_abs] at h4
  have := abs_sub_abs_le_abs_sub (t 1) s
  rw [abs_sub_comm] at this
  linarith

lemma growth (c : ℝ) (hc : 0 < c) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ (t : ℕ → ℝ) (e v : ℝ), |e| = 1 → (∀ n, |t n| ≤ 1) → |t 1| = c →
      HasSum (fun n : ℕ => 1 / (n : ℝ) ^ p * t n)
        (e * (2 * Real.pi) ^ p / 2 / (p.factorial : ℝ) * v) → M * R ^ p ≤ |v| / p := by
  set K := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have l1 : Filter.Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p * (4 * K)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (4 * K)
  have l2 : Filter.Tendsto (fun p : ℕ => (2 * R * (2 * Real.pi)) ^ p / (p.factorial : ℝ) * M)
      Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop
      (2 * R * (2 * Real.pi))).mul_const M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((l1.eventually (gt_mem_nhds (half_pos hc))).and (l2.eventually (gt_mem_nhds hc)))
  refine ⟨N + 2, fun p hp t e v he ht h1 hs => ?_⟩
  obtain ⟨a1, a2⟩ := hN p (by omega)
  have b := tail_bound p (by omega) t ht _ hs
  have hq : (1 / 2 : ℝ) ^ (p - 2) = (1 / 2) ^ p * 4 := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]; ring
  rw [h1, hq] at b
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ p := by positivity
  have hf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast p.factorial_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  rw [abs_mul, abs_div, abs_div, abs_mul, he, one_mul, abs_of_pos hpi, abs_of_pos hf,
    abs_of_pos (two_pos : (0 : ℝ) < 2)] at b
  have b2 : c / 2 ≤ (2 * Real.pi) ^ p / 2 / (p.factorial : ℝ) * |v| := by
    have : (1 / 2 : ℝ) ^ p * 4 * K = (1 / 2) ^ p * (4 * K) := by ring
    linarith
  have b3 : (2 * R * (2 * Real.pi)) ^ p / (p.factorial : ℝ) * M ≤
      (2 * Real.pi) ^ p / (p.factorial : ℝ) * |v| := by
    have : (2 * Real.pi) ^ p / 2 / (p.factorial : ℝ) * |v| =
      (2 * Real.pi) ^ p / (p.factorial : ℝ) * |v| / 2 := by ring
    linarith
  have b4 : (2 * R) ^ p * M ≤ |v| := by
    have hh : (0 : ℝ) < (2 * Real.pi) ^ p / (p.factorial : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hh
    calc _ = (2 * R * (2 * Real.pi)) ^ p / (p.factorial : ℝ) * M := by
          rw [mul_pow (2 * R)]; ring
      _ ≤ _ := b3
  rw [le_div_iff₀ hp0]
  have hp2 : (p : ℝ) ≤ 2 ^ p := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc M * R ^ p * p ≤ M * R ^ p * 2 ^ p := by gcongr
    _ = (2 * R) ^ p * M := by rw [mul_pow]; ring
    _ ≤ _ := b4

/-- faster than every geometric sequence -/
def Fast (a : ℕ → ℝ) : Prop :=
  ∀ R M : ℝ, 1 ≤ R → 0 ≤ M → ∃ N : ℕ, ∀ d ≥ N, M * R ^ d ≤ |a d|

lemma Fast.of_close {a b : ℕ → ℝ} (ha : Fast a) (y : ℝ) (h : ∀ d, |a d - b d| ≤ y ^ (2 * d)) :
    Fast b := by
  intro R M hR hM
  obtain ⟨N, hN⟩ := ha (max R (y ^ 2)) (M + 1) (le_max_of_le_left hR) (by linarith)
  refine ⟨N, fun d hd => ?_⟩
  have h1 := hN d hd
  have h2 := h d
  rw [pow_mul] at h2
  have h3 : (y ^ 2) ^ d ≤ (max R (y ^ 2)) ^ d := by gcongr; exact le_max_right _ _
  have h4 : M * R ^ d ≤ M * (max R (y ^ 2)) ^ d := by gcongr; exact le_max_left _ _
  have h5 := abs_sub_abs_le_abs_sub (a d) (b d)
  linarith

lemma fast_int (x : ℝ) (h : Fast (fun d => (F d).eval x)) (n : ℤ) :
    Fast (fun d => (F d).eval (x + n)) := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ i ih =>
    refine ih.of_close (x + i + 1) fun d => ?_
    have := F_step d (x + i)
    push_cast at *
    rw [← add_assoc, this, sub_add_cancel_left, abs_neg, abs_of_nonneg]
    rw [pow_mul]; positivity
  | pred i ih =>
    refine ih.of_close (x + (-i - 1) + 1) fun d => ?_
    have := F_step d (x + (-i - 1))
    push_cast at *
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -i by ring] at *
    rw [this, add_sub_cancel_left, abs_of_nonneg]
    rw [pow_mul]; positivity

lemma fast_generic (x : ℝ) (hx : ¬ ∃ k : ℤ, 2 * x = k) : Fast (fun d => (F d).eval x) := by
  have key : Fast (fun d => (F d).eval (Int.fract x - 1)) := by
    have hs : Real.sin (2 * Real.pi * (1 : ℕ) * Int.fract x) ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      apply hx
      refine ⟨n + 2 * ⌊x⌋, ?_⟩
      have : (n : ℝ) = 2 * Int.fract x := by
        have hp := Real.pi_pos.ne'
        apply mul_right_cancel₀ hp
        rw [hn]; push_cast; ring
      push_cast
      rw [this]
      have := Int.floor_add_fract x
      linarith
    intro R M hR hM
    obtain ⟨N, hN⟩ := growth _ (abs_pos.mpr hs) R M (by linarith) hM
    refine ⟨N + 1, fun d hd => ?_⟩
    have h1 := hasSum_one_div_nat_pow_mul_sin (k := d) (by omega)
      (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have h2 := hN (2 * d + 1) (by omega)
      (fun n => Real.sin (2 * Real.pi * n * Int.fract x)) ((-1) ^ (d + 1)) _
      (by simp) (fun n => Real.abs_sin_le_one _) rfl h1
    have h3 : (F d).eval (Int.fract x - 1) =
        (B (2 * d + 1)).eval (Int.fract x) / ((2 * d + 1 : ℕ) : ℝ) := by
      rw [F_eval]; push_cast; ring_nf
    show _ ≤ |(F d).eval (Int.fract x - 1)|
    rw [h3, abs_div, Nat.abs_cast]
    refine le_trans ?_ h2
    gcongr
    omega
  have := fast_int _ key (⌊x⌋ + 1)
  convert this using 3
  have := Int.floor_add_fract x
  push_cast
  linarith

lemma cos_big (y : ℝ) (hy : y = 0 ∨ y = 1 / 2 ∨ y = 1) (M : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ M ≤ |(B (2 * d)).eval y| := by
  have hI : y ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hy with rfl | rfl | rfl <;> norm_num
  have hc : |Real.cos (2 * Real.pi * (1 : ℕ) * y)| = 1 := by
    rcases hy with rfl | rfl | rfl
    · simp
    · rw [show 2 * Real.pi * (1 : ℕ) * (1 / 2) = Real.pi by push_cast; ring]; simp
    · simp
  obtain ⟨N, hN⟩ := growth 1 one_pos 1 |M| (by norm_num) (abs_nonneg _)
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := N + 1) (by omega) hI
  have h2 := hN (2 * (N + 1)) (by omega)
      (fun n => Real.cos (2 * Real.pi * n * y)) ((-1) ^ (N + 1 + 1)) _
      (by simp) (fun n => Real.abs_cos_le_one _) hc h1
  refine ⟨N + 1, by omega, ?_⟩
  rw [one_pow, mul_one] at h2
  refine (le_abs_self M).trans (h2.trans (div_le_self (abs_nonneg _) ?_))
  exact_mod_cast (by omega : 1 ≤ 2 * (N + 1))

lemma root_big (A : ℕ → ℝ[X]) (hA : ∀ d, 1 ≤ d → F d = D * A d) (x : ℝ)
    (hx : x = 0 ∨ x = -1 / 2 ∨ x = -1) :
    ¬ ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → |(A d).eval x| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨d, hd, h⟩ := cos_big (1 + x)
    (by rcases hx with rfl | rfl | rfl <;> norm_num) (M + 1)
  have h1 := hM d hd
  have h2 := F_deriv d x
  rw [hA d hd, derivative_mul, eval_add, eval_mul, eval_mul, D_eval,
    show x * (x + 1) * (2 * x + 1) = 0 by rcases hx with rfl | rfl | rfl <;> norm_num] at h2
  have h3 : |(derivative D).eval x| ≤ 1 := by
    have : (derivative D).eval x = 6 * x ^ 2 + 6 * x + 1 := by
      simp [D]; ring
    rw [this]
    rcases hx with rfl | rfl | rfl <;> norm_num [abs_le]
  rw [← h2, zero_mul, add_zero, abs_mul] at h
  nlinarith [abs_nonneg ((A d).eval x), abs_nonneg ((derivative D).eval x)]

lemma unb (A : ℕ → ℝ[X]) (hA : ∀ d, 1 ≤ d → F d = D * A d) (x : ℝ)
    (h : ∀ M : ℝ, ∃ d : ℕ, 1 ≤ d ∧ M ≤ |(F d).eval x|) :
    ¬ ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → |(A d).eval x| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨d, hd, h1⟩ := h (|D.eval x| * M + 1)
  rw [hA d hd, eval_mul, abs_mul] at h1
  have := mul_le_mul_of_nonneg_left (hM d hd) (abs_nonneg (D.eval x))
  linarith

lemma bdd (A : ℕ → ℝ[X]) (hA : ∀ d, 1 ≤ d → F d = D * A d) (x : ℝ)
    (h0 : 1 ≤ |D.eval x|) (h : ∀ d : ℕ, 1 ≤ d → |(F d).eval x| ≤ 1) :
    ∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → |(A d).eval x| ≤ M := by
  refine ⟨1, fun d hd => ?_⟩
  have h1 := h d hd
  rw [hA d hd, eval_mul, abs_mul] at h1
  nlinarith [abs_nonneg ((A d).eval x)]

lemma geo_big (M : ℝ) : ∃ d : ℕ, 1 ≤ d ∧ M ≤ (9 / 4 : ℝ) ^ d := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 9 / 4)
  exact ⟨n + 1, by omega, hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

lemma answer (A : ℕ → ℝ[X]) (hA : ∀ d, 1 ≤ d → F d = D * A d) (x : ℝ) :
    (∃ M : ℝ, ∀ d : ℕ, 1 ≤ d → |(A d).eval x| ≤ M) ↔
      (x = 1 ∨ x = -2 ∨ x = 1 / 2 ∨ x = -3 / 2) := by
  have half_le (d : ℕ) : |(1 / 2 : ℝ) ^ (2 * d)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · intro hb
    by_cases hx : ∃ k : ℤ, 2 * x = k
    · obtain ⟨k, hk⟩ := hx
      by_cases h3 : 3 ≤ k
      · refine absurd hb (unb A hA x fun M => ?_)
        obtain ⟨d, hd, h⟩ := geo_big M
        exact ⟨d, hd, h.trans ((F_big d hd x k hk h3).trans (le_abs_self _))⟩
      by_cases h5 : k ≤ -5
      · refine absurd hb (unb A hA x fun M => ?_)
        obtain ⟨d, hd, h⟩ := geo_big M
        refine ⟨d, hd, h.trans ?_⟩
        have := F_big d hd (-1 - x) (-2 - k) (by push_cast; linarith) (by omega)
        rw [F_refl] at this
        exact this.trans (neg_le_abs _)
      have : k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast at hk
      · right; left; linarith
      · right; right; right; linarith
      · exact absurd hb (root_big A hA x (by right; right; linarith))
      · exact absurd hb (root_big A hA x (by right; left; linarith))
      · exact absurd hb (root_big A hA x (by left; linarith))
      · right; right; left; linarith
      · left; linarith
    · refine absurd hb (unb A hA x fun M => ?_)
      obtain ⟨N, hN⟩ := fast_generic x hx 1 |M| le_rfl (abs_nonneg _)
      refine ⟨N + 1, by omega, (le_abs_self M).trans ?_⟩
      simpa using hN (N + 1) (by omega)
  · rintro (rfl | rfl | rfl | rfl)
    · exact bdd A hA _ (by rw [D_eval]; norm_num) fun d hd => by rw [F_one d hd]; norm_num
    · refine bdd A hA _ (by rw [D_eval]; norm_num [abs_of_neg]) fun d hd => ?_
      rw [show (-2 : ℝ) = -1 - 1 by norm_num, F_refl, F_one d hd]; norm_num
    · exact bdd A hA _ (by rw [D_eval]; norm_num) fun d hd => by rw [F_half]; exact half_le d
    · refine bdd A hA _ (by rw [D_eval]; norm_num [abs_of_neg]) fun d hd => ?_
      rw [show (-3 / 2 : ℝ) = -1 - 1 / 2 by norm_num, F_refl, F_half, abs_neg]; exact half_le d

end OMA.P_mo_199402_c2

open OMA.P_mo_199402_c2 OMA.S_mo_199402_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_199402_c2.main := by
  refine ⟨fun d hd => ?_, fun A hA x => answer A (fun d hd => (isQ_iff d hd _).mp (hA d hd)) x⟩
  obtain ⟨P, hP⟩ := exQ d hd
  refine ⟨P, (isQ_iff d hd P).mpr hP, fun Q hQ => ?_⟩
  have hQ' := (isQ_iff d hd Q).mp hQ
  exact mul_left_cancel₀ D_ne (hQ'.symm.trans hP)
