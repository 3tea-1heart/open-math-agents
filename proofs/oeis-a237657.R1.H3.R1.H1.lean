import OMAReductions.R_oeis_a237657_R1_H3_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a291545.lean#L8-L521 (via LTS Wiki)
-- Credit: @TheLittleOne1234 (formalized in proofs/OeisA110835.conjecture.R2.H1.lean and preserved in proofs/oeis-a291545.lean)

section

open Real Finset Chebyshev
open scoped ArithmeticFunction.vonMangoldt

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, log n

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * log y - y

theorem sum_quot (N d : ℕ) (f : ℕ → ℕ) (h : f 0 = 0) :
    ∑ n ∈ Ioc 0 (N / d), Λ n * f (N / d / n) = ∑ n ∈ Ioc 0 N, Λ n * f (N / n / d) := by
  refine (sum_congr rfl fun n _ => by rw [Nat.div_right_comm]).trans
    (sum_subset (Ioc_subset_Ioc_right (N.div_le_self d)) fun n _ _ => ?_)
  simp [Nat.div_right_comm N n, Nat.div_eq_of_lt (show N / d < n by simp_all), h]

/-- Chebyshev's identity for `log (N / d)!`. -/
theorem T_div (N d : ℕ) : T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (N / n / d : ℕ) := by
  refine Eq.trans ?_ (sum_quot N d id rfl)
  simp [T, ← ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum]

theorem psi_div (N d : ℕ) : ψ (N / d : ℕ) = ∑ n ∈ Ioc 0 N, Λ n * (min (N / n / d) 1 : ℕ) := by
  rw [← sum_quot N d (min · 1) rfl, psi, Nat.floor_natCast]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Ioc] at hn
  simp [Nat.min_eq_right (Nat.div_pos hn.2 hn.1)]

theorem sum_mono (N : ℕ) (f h : ℕ → ℕ) (hf : ∀ k, f k ≤ h k) :
    ∑ n ∈ Ioc 0 N, Λ n * f (N / n) ≤ ∑ n ∈ Ioc 0 N, Λ n * h (N / n) :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hf _))
    ArithmeticFunction.vonMangoldt_nonneg

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · linarith
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [log_div ha.ne' hb.ne', mul_sub b (a / b), mul_div_cancel₀ a hb.ne'] at this
  linarith

theorem T_bd (n : ℕ) : g n ≤ T n ∧ T n ≤ g (n + 1) + 1 := by
  induction n with
  | zero => norm_num [T, g]
  | succ n ih =>
    have a := g_tangent (a := n + 1) (b := n) (by positivity) (by positivity)
    have b := g_tangent (a := n + 1) (b := n + 1 + 1) (by positivity) (by positivity)
    simp only [T, sum_Ioc_succ_top n.zero_le] at ih ⊢
    push_cast
    constructor <;> linarith

theorem T_near (N d : ℕ) (hN : 0 < N) (hd : 0 < d := by norm_num) :
    g (N / d) - log (N + 1) ≤ T (N / d) ∧ T (N / d) ≤ g (N / d) + log (N + 1) + 1 := by
  have x0 : (0 : ℝ) < N / d := by positivity
  have h1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
  have h2 : (N : ℝ) / d ≤ (N / d : ℕ) + 1 :=
    (Nat.floor_div_eq_div (K := ℝ) N d ▸ Nat.lt_floor_add_one _).le
  have h4 : (N : ℝ) / d ≤ N := div_le_self (by positivity) (by exact_mod_cast hd)
  have l1 : log (N / d) ≤ log (N + 1) := log_le_log x0 (by linarith)
  have l2 : log ((N / d : ℕ) + 1) ≤ log (N + 1) := log_le_log (by positivity) (by linarith)
  have l0 : 0 ≤ log ((N / d : ℕ) + 1) := log_nonneg (by simp)
  have a := g_tangent x0 (Nat.cast_nonneg (N / d))
  have b := g_tangent (a := (N / d : ℕ) + 1) (by positivity) x0.le
  have := T_bd (N / d)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right l1 (sub_nonneg.2 h1)]

/-- Chebyshev's two bounds, with Nagura's refinement of the upper one. -/
theorem key (N : ℕ) : 0.921 * N - 5 * log (N + 1) - 3 ≤ ψ N ∧
    ψ N + ψ (N / 7 : ℕ) ≤ ψ (N / 6 : ℕ) + ψ (N / 10 : ℕ) + 0.9213 * N + 5 * log (N + 1) + 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · norm_num [psi]
  have l := sum_mono N (fun k => k / 1 + k / 30) (fun k => k / 2 + k / 3 + k / 5 + min (k / 1) 1)
    (fun k => by omega)
  have u := sum_mono N (fun k => k / 2 + k / 3 + k / 5 + min (k / 1) 1 + min (k / 7) 1)
    (fun k => k / 1 + k / 30 + min (k / 6) 1 + min (k / 10) 1) (fun k => by
      obtain h | h := lt_or_ge k 10
      · interval_cases k <;> decide
      rw [min_eq_right, min_eq_right, min_eq_right, min_eq_right] <;> omega)
  simp only [Nat.cast_add, mul_add, sum_add_distrib, ← T_div, ← psi_div] at l u
  have ⟨_, _⟩ := T_near N 1 hN
  have ⟨_, _⟩ := T_near N 2 hN
  have ⟨_, _⟩ := T_near N 3 hN
  have ⟨_, _⟩ := T_near N 5 hN
  have ⟨_, _⟩ := T_near N 30 hN
  norm_num at *
  obtain ⟨A, hA, e⟩ : ∃ A : ℝ, (0.921 ≤ A ∧ A ≤ 0.9213) ∧
      g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
    refine ⟨7 / 15 * log 2 + 3 / 10 * log 3 + 1 / 6 * log 5,
      by constructor <;> linarith [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9, log_two_lt_d9,
        log_three_lt_d9, log_five_lt_d9], ?_⟩
    simp (disch := positivity) only [g, log_div, show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul]
    ring
  have := mul_le_mul_of_nonneg_right hA.1 N.cast_nonneg
  have := mul_le_mul_of_nonneg_right hA.2 N.cast_nonneg
  constructor <;> linarith

theorem S_le (N : ℕ) : ψ N ≤ 1.077 * N + 99 * √N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [psi]
  have a := ih (N / 6) (by omega)
  have b := ih (N / 10) (by omega)
  have c := (key (N / 7)).1
  have d := (key N).2
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ N / 6 := Nat.cast_div_le
  have m10 : ((N / 10 : ℕ) : ℝ) ≤ N / 10 := Nat.cast_div_le
  have m7 : (N : ℝ) ≤ 7 * (N / 7 : ℕ) + 6 := by norm_cast; omega
  have s2 : √N ^ 2 = N := sq_sqrt N.cast_nonneg
  have s6 : √(N / 6 : ℕ) ≤ 0.41 * √N := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have s10 : √(N / 10 : ℕ) ≤ 0.32 * √N := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have l7 : log ((N / 7 : ℕ) + 1) ≤ log (N + 1) :=
    log_le_log (by positivity) (by simp [Nat.div_le_self])
  have l : log (N + 1) ≤ 2 * √N := by
    rw [log_le_iff_le_exp (by positivity), two_mul, exp_add]
    nlinarith [add_one_le_exp √N, sqrt_nonneg N]
  have : 1 ≤ √N := one_le_sqrt.2 (by exact_mod_cast hN)
  linarith

theorem nagura_large (N : ℕ) (hN : (25000000 : ℝ) ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 5 * p < 6 * N := by
  by_contra! hcon
  set M := (6 * N - 1) / 5 with hM
  have Mle : (M : ℝ) * 5 ≤ 6 * N := by norm_cast; omega
  have Mge : (6 * N : ℝ) ≤ 5 * M + 5 := by norm_cast; omega
  have a := (key M).1
  have b := psi_sub_theta_le (show (1 : ℝ) ≤ M by linarith)
  have c : θ M ≤ θ N := by
    simp only [theta_eq_sum_primesLE_log]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => log_natCast_nonneg _
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨not_lt.1 fun h => ?_, hp.2⟩
    have := hcon p hp.2 h
    omega
  have d := theta_le_psi N
  have e := S_le N
  have s2 : √N ^ 2 = N := sq_sqrt N.cast_nonneg
  have s3 : 5000 ≤ √N := le_sqrt_of_sq_le (by linarith)
  have sM : √M ≤ 1.1 * √N := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have lM : log (M + 1) ≤ 16 + √N / 2048 := by
    have h := log_le_log (by positivity)
      (show (M : ℝ) + 1 ≤ 2 ^ 25 * (√N / 4096) ^ 2 by rw [div_pow, s2]; linarith)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
    push_cast at h
    linarith [log_le_sub_one_of_pos (show 0 < √N / 4096 by positivity), log_two_lt_d9]
  have lM' : log M ≤ log (M + 1) := log_le_log (by linarith) (by linarith)
  have := mul_le_mul sM (lM'.trans lM) (log_natCast_nonneg M) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right s3 (sqrt_nonneg N)]

/-- A chain of primes, each less than `6/5` of the previous one, settles the small cases. -/
theorem chain_cover (x : ℕ) (l : List ℕ) : ∀ a,
    List.IsChain (fun a b => b.Prime ∧ 5 * b < 6 * a) (a :: l) → a ≤ x → (∃ p ∈ l, x < p) →
    ∃ p, p.Prime ∧ x < p ∧ 5 * p < 6 * x := by
  induction l with
  | nil => simp
  | cons b t ih =>
    intro a h hax ⟨p, hp, hxp⟩
    rw [List.isChain_cons_cons] at h
    rcases lt_or_ge x b with hb | hb
    · exact ⟨b, h.1.1, hb, by omega⟩
    exact ih b h.2 hb ⟨p, (List.mem_cons.1 hp).resolve_left (by omega), hxp⟩

theorem OMA.solution : OMA.R_oeis_a237657_R1_H3_R1.H1 := by
  intro x hx
  rcases lt_or_ge x 25000000 with h | h
  · exact chain_cover x [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721, 12582853, 15099419, 18119291, 21743131, 26091727] 25 (by norm_num) hx ⟨26091727, by simp, by omega⟩
  · exact nagura_large x (by exact_mod_cast h)

end
