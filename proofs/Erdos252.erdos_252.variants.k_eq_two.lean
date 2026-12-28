import FormalConjectures.ErdosProblems.«252»

/-!
`∑ σ₂(n) / n!` is irrational (Erdős and Kac, 1954).

Suppose the sum is the rational `q`, take any prime `p ≥ q.den + 99` and multiply by `(p - 1)!`.
The terms before `p` become integers and the term at `p` becomes `p + 1 / p`. As `∑ 1 / d ^ 2 = π ^ 2 / 6`,
`n ^ 2 ≤ σ₂(n) ≤ 5 / 3 * n ^ 2`, so the term at `p + 1` is above `1` and all the terms after `p` add up to
less than `1.9`: an integer would lie strictly between `p + 1` and `p + 2`.
The previous version took a prime `p ≡ 1 (mod 5040)`, from Dirichlet's theorem; here any large prime works.
In the proof `p = n + 1`.
-/

-- First proof: @ysanatomic. Earlier shortenings: @prestoncoleman96, @caa1982, @xterLeVrai.
-- This revision: @ThalyssonLeite, written with Claude Code.

open ArithmeticFunction Finset Nat

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_two := by
  have s n : (sigma 2 n : ℝ) ≤ 5 / 3 * n ^ 2 := by
    simp [sigma_eq_sum_div]
    refine ((sum_le_sum fun d _ => ?_).trans (sum_le_hasSum _ ?_
      (hasSum_zeta_two.mul_left (n ^ 2 : ℝ)))).trans ?_
    grw [cast_div_le, div_pow, mul_one_div]
    bound
    grw [Real.pi_lt_d2]; nlinarith
  rintro ⟨q, e⟩
  obtain ⟨_ | n, l, P⟩ := exists_infinite_primes (q.den + 99)
  omega
  let f k : ℝ := n ! * (sigma 2 k / k !)
  have : (98 : ℝ) ≤ n := by simp; omega
  have z j : 0 ≤ f (j + (n + 3)) := by positivity
  have b j : f (j + (n + 3)) ≤ 0.1 / 2 / 2 ^ j := by
    unfold f
    grw [s]
    induction' j with j i
    swap
    grw [pow_succ (2 : ℝ), ← div_div, ← i, add_right_comm]
    all_goals simp [factorial_succ, field]; nlinarith
  have h := (summable_geometric_two' _).of_nonneg_of_le z b
  obtain ⟨k, d⟩ := dvd_factorial q.pos (by omega : q.den ≤ n)
  obtain ⟨m, c⟩ : ∃ m : ℤ, m = n ! * q - ∑ j ∈ range (n + 1), f j := by
    refine (Int.castAddHom ℝ).range.sub_mem ⟨k * q.num, ?_⟩ (sum_mem fun j i =>
      (factorial_dvd_factorial (by grind : j ≤ n)).elim fun k d => ⟨k * sigma 2 j, ?_⟩) <;>
      simp [f, d, q.cast_def, field]
  have : n + 2 < f (n + 1) + f (n + 2) ∧ f (n + 1) + f (n + 2) < n + 2.9 := by
    have x := single_le_sum (f := (· ^ 2)) (by simp) (by simp : n + 2 ∈ divisors (n + 2))
    have y := s (n + 2)
    rify at x
    simp [f, factorial_succ, sigma_apply, P.sum_divisors, field] at x y ⊢
    constructor <;> nlinarith
  have t : ∑' k, f k = n ! * q := e ▸ tsum_mul_left
  rw [← h.sum_add_tsum_nat_add', sum_range_succ, sum_range_succ] at t
  have : n + 2 < m ∧ m < n + 3 := by
    rify; constructor <;> linarith [hasSum_le b h.hasSum (hasSum_geometric_two' _), h.hasSum.nonneg z]
  omega
