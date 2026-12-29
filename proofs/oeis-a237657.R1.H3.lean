import OMAReductions.R_oeis_a237657_R1
import Mathlib

-- Composed from the merged reduction and its child proofs.

-- Reduction oeis-a237657.R1.H3.R1 of step oeis-a237657.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a237657_R1_H3_R1

/-!
H3 asks, for every `n > 5`, for a prime `p` with `n < p < 2 n` whose index `pi(p)` is prime.
Route: put `k = pi(n)`.  A prime `q` with `k < q < 6 k / 5` (H1, Nagura 1952) satisfies
`q <= pi(2 n)` by H2 (`6 pi(n) <= 5 pi(2 n)`, a corollary of the Rosser-Schoenfeld bounds).
Then `p = nth prime q` has `pi(p) = q` prime, `pi(p) > pi(n)` gives `n < p`, and `pi(p) <= pi(2 n)`
gives `p <= 2 n`, hence `p < 2 n`.  Both hypotheses are needed only from `n >= 97`
(where `pi(n) >= 25`); the cases `6 <= n <= 96` are proved below with explicit primes.
-/

/-- Nagura (1952): for `x >= 25` there is a prime strictly between `x` and `6 x / 5`. -/
def H1 : Prop := ∀ x : ℕ, 25 ≤ x → ∃ q, q.Prime ∧ x < q ∧ 5 * q < 6 * x

/-- Ratio bound for the prime-counting function, from `n >= 97` on. -/
def H2 : Prop := ∀ n : ℕ, 97 ≤ n → 6 * Nat.primeCounting n ≤ 5 * Nat.primeCounting (2 * n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a235112.R1.lean (via LTS Wiki)
theorem counting_nth_prime (k : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime k) = k + 1 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq k)

theorem lt_of_primeCounting_lt {n p : ℕ} (h : Nat.primeCounting n < Nat.primeCounting p) :
    n < p := by
  by_contra hc
  have := Nat.monotone_primeCounting (not_lt.mp hc)
  omega

theorem le_of_primeCounting_le {p m : ℕ} (hp : p.Prime)
    (h : Nat.primeCounting p ≤ Nat.primeCounting m) : p ≤ m := by
  by_contra hc
  have hmp : m + 1 ≤ p := by omega
  have h1 : Nat.primeCounting p = Nat.count Nat.Prime p + 1 := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    change Nat.count Nat.Prime (p + 1) = _
    rw [Nat.count_succ, if_pos hp]
  have h2 : Nat.primeCounting m = Nat.count Nat.Prime (m + 1) := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    rfl
  have h3 : Nat.count Nat.Prime (m + 1) ≤ Nat.count Nat.Prime p := Nat.count_monotone _ hmp
  omega

theorem witness {n p : ℕ} (hp : p.Prime) (hq : (Nat.primeCounting p).Prime) (h1 : n < p)
    (h2 : p < 2 * n) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime :=
  ⟨p, hp, h1, h2, hq⟩

set_option maxRecDepth 100000 in
theorem small_cases (n : ℕ) (h1 : 6 ≤ n) (h2 : n ≤ 96) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime := by
  have e11 : Nat.primeCounting 11 = 5 := by decide
  have e17 : Nat.primeCounting 17 = 7 := by decide
  have e31 : Nat.primeCounting 31 = 11 := by decide
  have e41 : Nat.primeCounting 41 = 13 := by decide
  have e59 : Nat.primeCounting 59 = 17 := by decide
  have e67 : Nat.primeCounting 67 = 19 := by decide
  have e83 : Nat.primeCounting 83 = 23 := by decide
  have e109 : Nat.primeCounting 109 = 29 := by decide
  rcases (show n ≤ 10 ∨ (11 ≤ n ∧ n ≤ 16) ∨ (17 ≤ n ∧ n ≤ 30) ∨ (31 ≤ n ∧ n ≤ 40) ∨
      (41 ≤ n ∧ n ≤ 58) ∨ (59 ≤ n ∧ n ≤ 66) ∨ (67 ≤ n ∧ n ≤ 82) ∨ 83 ≤ n by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact witness (p := 11) (by norm_num) (by rw [e11]; norm_num) (by omega) (by omega)
  · exact witness (p := 17) (by norm_num) (by rw [e17]; norm_num) (by omega) (by omega)
  · exact witness (p := 31) (by norm_num) (by rw [e31]; norm_num) (by omega) (by omega)
  · exact witness (p := 41) (by norm_num) (by rw [e41]; norm_num) (by omega) (by omega)
  · exact witness (p := 59) (by norm_num) (by rw [e59]; norm_num) (by omega) (by omega)
  · exact witness (p := 67) (by norm_num) (by rw [e67]; norm_num) (by omega) (by omega)
  · exact witness (p := 83) (by norm_num) (by rw [e83]; norm_num) (by omega) (by omega)
  · exact witness (p := 109) (by norm_num) (by rw [e109]; norm_num) (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem large_cases (hH1 : H1) (hH2 : H2) (n : ℕ) (hn : 97 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime := by
  have e97 : Nat.primeCounting 97 = 25 := by decide
  have hk : 25 ≤ Nat.primeCounting n := e97 ▸ Nat.monotone_primeCounting hn
  obtain ⟨q, hq, hkq, hq6⟩ := hH1 _ hk
  have hr := hH2 n hn
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hpi : Nat.primeCounting (Nat.nth Nat.Prime (q - 1)) = q := by
    rw [counting_nth_prime]; omega
  have hpp : (Nat.nth Nat.Prime (q - 1)).Prime := Nat.prime_nth_prime _
  refine ⟨Nat.nth Nat.Prime (q - 1), hpp, ?_, ?_, ?_⟩
  · exact lt_of_primeCounting_lt (by rw [hpi]; exact hkq)
  · have hle : Nat.nth Nat.Prime (q - 1) ≤ 2 * n :=
      le_of_primeCounting_le hpp (by rw [hpi]; omega)
    rcases Nat.lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have h2 : 2 ∣ Nat.nth Nat.Prime (q - 1) := h ▸ dvd_mul_right 2 n
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2
      omega
  · rw [hpi]; exact hq

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1.H3 := by
  intro hH1 hH2
  unfold OMA.R_oeis_a237657_R1.H3
  intro n hn
  by_cases hs : n ≤ 96
  · exact small_cases n (by omega) hs
  · exact large_cases hH1 hH2 n (by omega)

end OMA.R_oeis_a237657_R1_H3_R1


namespace Child0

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

theorem result : OMA.R_oeis_a237657_R1_H3_R1.H1 := by
  intro x hx
  rcases lt_or_ge x 25000000 with h | h
  · exact chain_cover x [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721, 12582853, 15099419, 18119291, 21743131, 26091727] 25 (by norm_num) hx ⟨26091727, by simp, by omega⟩
  · exact nagura_large x (by exact_mod_cast h)

end

end Child0

namespace Child1

-- Credit: @Falcury
/-!
The prime count grows by at least a fifth on doubling. For n ≥ 8192, estimate the
central binomial coefficient, charging the small prime factors only once each
at log(2n) and bounding the middle range by Chebyshev's theta. Below 8192,
monotonicity reduces the task to exact counts at interval endpoints.
-/
open Finset
namespace Doubled
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a354159.lean#L507-L545
-- Credit: @FahadSirafy
lemma pi_simple (n : ℕ) : 3 * n.primeCounting ≤ n + 9 := by
  have h : Nat.primeCounting 6 = 3 := by decide
  by_cases h6 : n < 6
  · have := Nat.monotone_primeCounting h6.le
    omega
  have h' := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) le_rfl (n-6)
  rw [show 6 + (n - 6) = n by omega, h, show Nat.totient 6 = 2 by decide] at h'
  omega

lemma pi_integral (y : ℝ) (hy : 2 ≤ y) :
    (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤ y/3 + 3 * log y := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc 2 y) : 0 < t := by
    rw [Set.uIcc_of_le hy] at ht
    linarith [ht.1]
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 2 y) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hm : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hp : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t)
      MeasureTheory.volume 2 y := by
    simp_rw [div_eq_mul_inv]
    exact hm.intervalIntegrable.mul_continuousOn hi
  have hh : IntervalIntegrable (fun t : ℝ => 3 * t⁻¹) MeasureTheory.volume 2 y :=
    (continuousOn_const.mul hi).intervalIntegrable
  have maj : (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤
      ∫ t in (2:ℝ)..y, (1:ℝ)/3 + 3 * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hy hp (intervalIntegrable_const.add hh) ?_
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    have h : 3 * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 9 := by
      exact_mod_cast pi_simple ⌊t⌋₊
    have hf := Nat.floor_le ht'.le
    change (Nat.primeCounting ⌊t⌋₊ : ℝ)/t ≤ (1:ℝ)/3 + 3 * t⁻¹
    field_simp
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const hh, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv (by
        rw [Set.uIcc_of_le hy]; simp), smul_eq_mul, Real.log_div (by linarith) (by norm_num)] at maj
  linarith [Real.log_two_gt_d9]


-- Adapted from the proof of A204814, counting only primes in the small range.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a204814.R1.H2.lean#L63-L113 (via LTS Wiki)
section
open Nat Finset
/-- Refines the prime-factor split in mathlib's proof of Bertrand's postulate.
The small-prime estimates are those of Patrick Stevens and Bolton Bailey,
Mathlib/NumberTheory/Bertrand.lean, copyright 2020, Apache-2.0. -/
theorem centralBinom_with_count (t : ℕ) (ht : 2 < t) :
    centralBinom t ≤ (2*t) ^ (primeCounting (2*t).sqrt) * 4^(2*t/3) *
      (2*t) ^ (primeCounting (2*t) - primeCounting t) := by
  let f := fun p : ℕ => p ^ (centralBinom t).factorization p
  have hpos : 0 < 2*t := by omega
  have hall : centralBinom t = ∏ p ∈ primesLE (2*t), f p := by
    rw [← t.prod_pow_factorization_centralBinom, primesLE_eq_filter_range]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have hbody : ∏ p ∈ primesLE t, f p = ∏ p ∈ primesLE (2*t/3), f p := by
    symm
    apply Finset.prod_subset (primesLE_mono (by omega))
    intro p hp hnot
    have hle := Nat.le_of_mem_primesLE hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl : 2*t/3 < p := by
      by_contra! hn
      exact hnot (Nat.mem_primesLE.mpr ⟨hn, hprime⟩)
    have hh : 2*t < 3*p := by omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul ht hle hh]
  have hsmall : ∏ p ∈ primesLE t, f p ≤ (2*t) ^ (primeCounting (2*t).sqrt) * 4^(2*t/3) := by
    rw [hbody, ← Finset.prod_filter_mul_prod_filter_not (primesLE (2*t/3)) (· ≤ (2*t).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      rw [← primesLE_card_eq_primeCounting]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact mem_primesLE.mpr ⟨hle, prime_of_mem_primesLE hp⟩
    · apply le_trans _ (primorial_le_four_pow (2*t/3))
      refine (Finset.prod_le_prod' fun p hp => (show f p ≤ p from ?_)).trans ?_
      · obtain ⟨hpp, hlarge⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (one_lt_of_mem_primesLE hpp).le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hlarge))
      · apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (prime_of_mem_primesLE hp).one_lt.le
  have hsub : primesLE t ⊆ primesLE (2*t) := primesLE_mono (by omega)
  have htail : ∏ p ∈ primesLE (2*t) \ primesLE t, f p ≤
      (2*t)^(primeCounting (2*t) - primeCounting t) := by
    refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [hall, ← Finset.prod_sdiff hsub, mul_comm]
  exact Nat.mul_le_mul hsmall htail


end

lemma small_cost {n : ℕ} (hn : 8192 ≤ n) :
    let L := Real.log (2*n)
    0 < L ∧ L ≤ (n:ℝ)/800 ∧
      ((Nat.primeCounting (2*n).sqrt : ℝ) + 1) * L ≤ 0.058 * n := by
  let s := Real.sqrt (2*n)
  have nx : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 128 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have sq : s^2 = 2*n := Real.sq_sqrt (by positivity)
  have Lpos := Real.log_pos (show (1:ℝ) < 2*n by linarith)
  have sp : 0 < s := by linarith
  have le : Real.log (2*n) ≤ 10*s/128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s/128 by positivity)
    rw [Real.log_div sp.ne' (by norm_num), show (128:ℝ) = 2^7 by norm_num,
      Real.log_pow] at h
    rw [← sq,Real.log_pow]
    norm_num at h ⊢
    linarith [Real.log_two_lt_d9]
  have small : (Nat.sqrt (2*n):ℝ) ≤ s := by
    unfold s
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have cnt : 3 * (Nat.primeCounting (2*n).sqrt:ℝ) ≤ (Nat.sqrt (2*n) : ℝ) + 9 := by
    exact_mod_cast pi_simple (2*n).sqrt
  refine ⟨Lpos,by nlinarith [mul_le_mul_of_nonneg_right hs sp.le],?_⟩
  have coeff : (Nat.primeCounting (2*n).sqrt:ℝ) + 1 ≤ 0.37 * s := by linarith
  exact (mul_le_mul coeff le Lpos.le (by positivity)).trans (by nlinarith)

lemma upper {n : ℕ} (hn : 8192 ≤ n) :
    (Nat.primeCounting n : ℝ) * Real.log (2*n) < 2*n := by
  have nx : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have h : (2:ℝ) ≤ n := by linarith
  have hθ := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral h
  rw [Nat.floor_natCast] at hθ
  have hθ' := Chebyshev.theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ n)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hθ'
  norm_num at hθ'
  have p := pi_integral n h
  have b : 3 * (n.primeCounting:ℝ) ≤ (n:ℝ) + 9 := by exact_mod_cast pi_simple n
  have s := (small_cost hn).2.1
  have le := Real.log_le_log (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith only [nx,b,s,le,p,hθ,hθ',mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) n.primeCounting)]

end Doubled
namespace Doubled

/-- Keeping the exact prime count below the square root bounds the cost of
the small factors by 0.058 n. The middle factors cost at most two thirds
of the log of 4^n, leaving more than 0.4 n in the doubled interval. -/
theorem mass {n : ℕ} (hn : 8192 ≤ n) :
    0.4 * (n:ℝ) < ((Nat.primeCounting (2*n) - Nat.primeCounting n : ℕ) : ℝ) *
      Real.log (2*n) := by
  let t := (2*n).sqrt.primeCounting
  let d := Nat.primeCounting (2*n) - Nat.primeCounting n
  let q := 2*n/3
  have ht : 4^n < n * ((2*n)^t * 4^q * (2*n)^d) :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
      (Nat.mul_le_mul_left n (centralBinom_with_count n (by omega)))
  have ht' : (4:ℝ)^n < (n:ℝ) * ((2*n : ℝ)^t * 4^q * (2*n:ℝ)^d) := by
    exact_mod_cast ht
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lh := Real.log_lt_log (by positivity) ht'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at lh
  have le : 3 * (q:ℝ) ≤ 2*n := by
    exact_mod_cast (show 3 * q ≤ 2*n by unfold q;omega)
  have four : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have ls := Real.log_le_log np (show (n:ℝ) ≤ 2*n by linarith)
  have cost : ((t:ℝ)+1) * Real.log (2*n) ≤ 0.058*n := (small_cost hn).2.2
  change _ < (d:ℝ) * _
  linarith only [lh,ls,cost,np,mul_le_mul_of_nonneg_right le
    (show 0 ≤ Real.log 4 by linarith),mul_lt_mul_of_pos_right four np]

theorem tail {n : ℕ} (hn : 8192 ≤ n) :
    6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  have pos := (small_cost hn).1
  have h : (n.primeCounting:ℝ) <
      5 * ((Nat.primeCounting (2*n) - Nat.primeCounting n : ℕ) : ℝ) := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [upper hn,mass hn]
  have h' : n.primeCounting < 5 * (Nat.primeCounting (2*n) - Nat.primeCounting n) := by
    exact_mod_cast h
  omega
end Doubled
namespace Doubled

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => decide (n < d*d) || (!(n % d == 0) && trial n k (d+1))

lemma trial_spec (n k d : ℕ) : trial n k d = true ↔
    ∀ q, d ≤ q → q < d+k → q*q ≤ n → ¬ q ∣ n := by
  induction k generalizing d with
  | zero =>
    rw [trial,eq_self_iff_true,true_iff]
    intro q hq hq'
    omega
  | succ k ih =>
    rw [trial,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',ih]
    simp only [beq_eq_false_iff_ne,← Nat.dvd_iff_mod_eq_zero,ne_eq]
    constructor
    · rintro (lt|⟨h,hs⟩) q hq hu b
      · exact (lt.not_ge ((Nat.mul_le_mul hq hq).trans b)).elim
      rcases eq_or_lt_of_le hq with rfl|e
      · exact h
      · exact hs q e (by omega) b
    · intro h
      rcases lt_or_ge n (d*d) with lt|le
      · exact Or.inl lt
      exact Or.inr ⟨h d le_rfl (by omega) le,fun q hq hu => h q (by omega) (by omega)⟩

lemma prime_test {n : ℕ} (h : 2 ≤ n) (u : n ≤ 16384) :
    trial n 128 2 = true ↔ n.Prime := by
  rw [trial_spec]
  constructor
  · intro test
    by_contra hn
    have le := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have b : n.minFac < 2+128 := by nlinarith
    exact test _ (Nat.minFac_prime (by omega : n ≠ 1)).two_le b (by simpa only [sq] using le) (Nat.minFac_dvd n)
  · intro hp q hq _ hsq dvd
    rcases (Nat.dvd_prime hp).mp dvd with rfl|rfl <;> nlinarith

/-- Count primes in (a, min b (a+2^d)] by a balanced recursion. -/
def scan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a < b && 1 ≤ a && trial (a+1) 128 2 then 1 else 0
  | d+1, a => if b ≤ a then 0 else scan b d a + scan b d (a+2^d)

lemma scan_spec (b : ℕ) (hb : b ≤ 16384) (d a : ℕ) :
    Nat.primeCounting (min b (a+2^d)) = Nat.primeCounting (min b a) + scan b d a := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero,scan]
    by_cases h : a < b
    · rw [min_eq_right h,min_eq_right h.le]
      by_cases ha : 1 ≤ a
      · have ht := prime_test (n := a+1) (by omega) (by omega)
        rw [Nat.primeCounting_eq_primeCounting'_succ,Nat.primeCounting_eq_primeCounting'_succ]
        change Nat.count Nat.Prime (a+1+1) = Nat.count Nat.Prime (a+1) + _
        rw [Nat.count_succ]
        simp [h,ha,ht]
      · have := show a = 0 by omega
        subst a
        simp
    · rw [min_eq_left (by omega),min_eq_left (by omega)]
      simp [h]
  | succ d ih =>
    rw [scan]
    split_ifs with h
    · rw [min_eq_left (h.trans (Nat.le_add_right _ _)),min_eq_left h,Nat.add_zero]
    · rw [← Nat.add_assoc,← ih,← ih, pow_succ]
      congr 2
      omega


lemma block {a b prev val : ℕ} (p : a.primeCounting = prev)
    (bounds : a ≤ b ∧ b ≤ a + 2^10 ∧ b ≤ 16384)
    (test : prev + scan b 10 a = val) : b.primeCounting = val := by
  obtain ⟨le,upper,hb⟩ := bounds
  have t := scan_spec b hb 10 a
  rw [min_eq_left upper,min_eq_right le,p,test] at t
  exact t

lemma cover (n a b : ℕ) {u v : ℕ} (lo : a ≤ n) (hi : n ≤ b)
    (low : Nat.primeCounting (2*a) = u) (high : Nat.primeCounting b = v)
    (test : 6 * v ≤ 5 * u) : 6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  have := Nat.monotone_primeCounting hi
  have := Nat.monotone_primeCounting (Nat.mul_le_mul_left 2 lo)
  omega


lemma c0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
lemma c2 : Nat.primeCounting 2 = 1 :=
  block c0 (by decide) (by decide +kernel)
lemma c4 : Nat.primeCounting 4 = 2 :=
  block c2 (by decide) (by decide +kernel)
lemma c6 : Nat.primeCounting 6 = 3 :=
  block c4 (by decide) (by decide +kernel)
lemma c10 : Nat.primeCounting 10 = 4 :=
  block c6 (by decide) (by decide +kernel)
lemma c12 : Nat.primeCounting 12 = 5 :=
  block c10 (by decide) (by decide +kernel)
lemma c14 : Nat.primeCounting 14 = 6 :=
  block c12 (by decide) (by decide +kernel)
lemma c18 : Nat.primeCounting 18 = 7 :=
  block c14 (by decide) (by decide +kernel)
lemma c26 : Nat.primeCounting 26 = 9 :=
  block c18 (by decide) (by decide +kernel)
lemma c30 : Nat.primeCounting 30 = 10 :=
  block c26 (by decide) (by decide +kernel)
lemma c38 : Nat.primeCounting 38 = 12 :=
  block c30 (by decide) (by decide +kernel)
lemma c52 : Nat.primeCounting 52 = 15 :=
  block c38 (by decide) (by decide +kernel)
lemma c62 : Nat.primeCounting 62 = 18 :=
  block c52 (by decide) (by decide +kernel)
lemma c82 : Nat.primeCounting 82 = 22 :=
  block c62 (by decide) (by decide +kernel)
lemma c106 : Nat.primeCounting 106 = 27 :=
  block c82 (by decide) (by decide +kernel)
lemma c130 : Nat.primeCounting 130 = 31 :=
  block c106 (by decide) (by decide +kernel)
lemma c166 : Nat.primeCounting 166 = 38 :=
  block c130 (by decide) (by decide +kernel)
lemma c198 : Nat.primeCounting 198 = 45 :=
  block c166 (by decide) (by decide +kernel)
lemma c262 : Nat.primeCounting 262 = 55 :=
  block c198 (by decide) (by decide +kernel)
lemma c316 : Nat.primeCounting 316 = 65 :=
  block c262 (by decide) (by decide +kernel)
lemma c398 : Nat.primeCounting 398 = 78 :=
  block c316 (by decide) (by decide +kernel)
lemma c502 : Nat.primeCounting 502 = 95 :=
  block c398 (by decide) (by decide +kernel)
lemma c634 : Nat.primeCounting 634 = 115 :=
  block c502 (by decide) (by decide +kernel)
lemma c810 : Nat.primeCounting 810 = 140 :=
  block c634 (by decide) (by decide +kernel)
lemma c1006 : Nat.primeCounting 1006 = 168 :=
  block c810 (by decide) (by decide +kernel)
lemma c1318 : Nat.primeCounting 1318 = 214 :=
  block c1006 (by decide) (by decide +kernel)
lemma c1622 : Nat.primeCounting 1622 = 257 :=
  block c1318 (by decide) (by decide +kernel)
lemma c2112 : Nat.primeCounting 2112 = 318 :=
  block c1622 (by decide) (by decide +kernel)
lemma c2638 : Nat.primeCounting 2638 = 382 :=
  block c2112 (by decide) (by decide +kernel)
lemma c3406 : Nat.primeCounting 3406 = 478 :=
  block c2638 (by decide) (by decide +kernel)
lemma c3448 : Nat.primeCounting 3448 = 481 :=
  block c3406 (by decide) (by decide +kernel)
lemma c4216 : Nat.primeCounting 4216 = 576 :=
  block c3448 (by decide) (by decide +kernel)
lemma c4226 : Nat.primeCounting 4226 = 578 :=
  block c4216 (by decide) (by decide +kernel)
lemma c4994 : Nat.primeCounting 4994 = 668 :=
  block c4226 (by decide) (by decide +kernel)
lemma c5622 : Nat.primeCounting 5622 = 738 :=
  block c4994 (by decide) (by decide +kernel)
lemma c6390 : Nat.primeCounting 6390 = 833 :=
  block c5622 (by decide) (by decide +kernel)
lemma c6898 : Nat.primeCounting 6898 = 886 :=
  block c6390 (by decide) (by decide +kernel)
lemma c7666 : Nat.primeCounting 7666 = 971 :=
  block c6898 (by decide) (by decide +kernel)
lemma c8192 : Nat.primeCounting 8192 = 1028 :=
  block c7666 (by decide) (by decide +kernel)
lemma c8960 : Nat.primeCounting 8960 = 1113 :=
  block c8192 (by decide) (by decide +kernel)
lemma c9728 : Nat.primeCounting 9728 = 1199 :=
  block c8960 (by decide) (by decide +kernel)
lemma c10496 : Nat.primeCounting 10496 = 1283 :=
  block c9728 (by decide) (by decide +kernel)
lemma c11246 : Nat.primeCounting 11246 = 1359 :=
  block c10496 (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma initial (n : ℕ) (h : 2 ≤ n) (u : n < 8192) :
    6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  by_cases h2 : n ≤ 2
  · exact cover n 2 2 (by omega) (by omega) c4 c2 (by decide)
  by_cases h4 : n ≤ 4
  · exact cover n 3 4 (by omega) (by omega) c6 c4 (by decide)
  by_cases h6 : n ≤ 6
  · exact cover n 5 6 (by omega) (by omega) c10 c6 (by decide)
  by_cases h12 : n ≤ 12
  · exact cover n 7 12 (by omega) (by omega) c14 c12 (by decide)
  by_cases h18 : n ≤ 18
  · exact cover n 13 18 (by omega) (by omega) c26 c18 (by decide)
  by_cases h30 : n ≤ 30
  · exact cover n 19 30 (by omega) (by omega) c38 c30 (by decide)
  by_cases h52 : n ≤ 52
  · exact cover n 31 52 (by omega) (by omega) c62 c52 (by decide)
  by_cases h82 : n ≤ 82
  · exact cover n 53 82 (by omega) (by omega) c106 c82 (by decide)
  by_cases h130 : n ≤ 130
  · exact cover n 83 130 (by omega) (by omega) c166 c130 (by decide)
  by_cases h198 : n ≤ 198
  · exact cover n 131 198 (by omega) (by omega) c262 c198 (by decide)
  by_cases h316 : n ≤ 316
  · exact cover n 199 316 (by omega) (by omega) c398 c316 (by decide)
  by_cases h502 : n ≤ 502
  · exact cover n 317 502 (by omega) (by omega) c634 c502 (by decide)
  by_cases h810 : n ≤ 810
  · exact cover n 503 810 (by omega) (by omega) c1006 c810 (by decide)
  by_cases h1318 : n ≤ 1318
  · exact cover n 811 1318 (by omega) (by omega) c1622 c1318 (by decide)
  by_cases h2112 : n ≤ 2112
  · exact cover n 1319 2112 (by omega) (by omega) c2638 c2112 (by decide)
  by_cases h3448 : n ≤ 3448
  · exact cover n 2113 3448 (by omega) (by omega) c4226 c3448 (by decide)
  by_cases h5622 : n ≤ 5622
  · exact cover n 3449 5622 (by omega) (by omega) c6898 c5622 (by decide)
  exact cover n 5623 8192 (by omega) (by omega) c11246 c8192 (by decide)

end Doubled

theorem Doubled.all (n : ℕ) : 6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  by_cases hn : 8192 ≤ n
  · exact Doubled.tail hn
  by_cases lo : 2 ≤ n
  · exact Doubled.initial n lo (by omega)
  rw [Nat.primeCounting_eq_zero_iff.mpr (by omega : n ≤ 1)]
  omega

theorem result : OMA.R_oeis_a237657_R1_H3_R1.H2 := by
  intro n _
  exact Doubled.all n

end Child1

theorem OMA.solution : OMA.R_oeis_a237657_R1.H3 :=
  OMA.R_oeis_a237657_R1_H3_R1.main Child0.result Child1.result
