import FormalConjectures.ErdosProblems.«252»

/-!
`∑ σ₂(n) / n!` is irrational (Erdős and Kac, 1954).

Suppose the sum is the rational `q`, take any prime `p ≥ q.den + 100` and multiply by `(p - 1)!`.
The terms before `p` become integers and the term at `p` becomes `p + 1 / p`. As `∑ 1 / d ^ 2 = π ^ 2 / 6`,
`n ^ 2 ≤ σ₂(n) ≤ 5 / 3 * n ^ 2`, so the terms after `p` add up to at least `1` and to less than `2 - 1 / p`:
an integer would lie strictly between `p + 1` and `p + 2`.
The previous version took a prime `p ≡ 1 (mod 5040)`, from Dirichlet's theorem; here any large prime works.
-/

-- First proof: @ysanatomic. Earlier shortenings: @prestoncoleman96, @caa1982, @xterLeVrai.
-- This revision: @ThalyssonLeite, written with Claude Code.

open ArithmeticFunction Finset Nat

theorem OMA.solution : type_of% @Erdos252.erdos_252.variants.k_eq_two := by
  have hσ (n : ℕ) : (sigma 2 n : ℝ) ≤ 5 / 3 * n ^ 2 := by
    rw [sigma_eq_sum_div, cast_sum]
    calc _ = ∑ d ∈ n.divisors, 1 / (d : ℝ) ^ 2 * n ^ 2 := sum_congr rfl fun d h => by
          have := pos_of_mem_divisors h
          rw [cast_pow, cast_div (dvd_of_mem_divisors h) (by positivity)]; field_simp
      _ ≤ _ := by
        rw [← sum_mul]; gcongr
        nlinarith [sum_le_hasSum n.divisors (fun _ _ => by positivity) hasSum_zeta_two, Real.pi_lt_d2, Real.pi_pos]
  rintro ⟨q, hq⟩
  obtain ⟨p, hp, hP⟩ := exists_infinite_primes (q.den + 100)
  let F := (p - 1)!
  let f (n : ℕ) : ℝ := F * (sigma 2 n / n !)
  have hF : (p ! : ℝ) = p * F := mod_cast (mul_factorial_pred hP.ne_zero).symm
  have : (0 : ℝ) < F := mod_cast factorial_pos _
  have hp0 : (100 : ℝ) ≤ p := mod_cast (by omega : 100 ≤ p)
  have hb (j : ℕ) : f (j + (p + 1)) ≤ 5 / 3 * ((p + 1) / p) * (1 / 10) ^ j := by
    have : F * ((j + (p + 1) : ℕ) : ℝ) ^ 2 / (j + (p + 1))! ≤ (p + 1) / p * (1 / 10) ^ j := by
      induction j with
      | zero => simp [factorial_succ, hF]; field_simp; simp
      | succ j ih =>
        rw [pow_succ (1 / 10 : ℝ), ← mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
        rw [add_right_comm, factorial_succ]
        push_cast
        field_simp
        nlinarith [(cast_nonneg j : (0 : ℝ) ≤ j)]
    calc _ ≤ F * (5 / 3 * ((j + (p + 1) : ℕ) : ℝ) ^ 2 / (j + (p + 1))!) := by dsimp [f]; gcongr; exact hσ _
      _ ≤ _ := by linear_combination 5 / 3 * this
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left (5 / 3 * (((p : ℝ) + 1) / p))
  have h0 j : 0 ≤ f j := by positivity
  have hs := Summable.of_nonneg_of_le (fun _ => h0 _) hb hg.summable
  have hu := hs.tsum_le_tsum hb hg.summable
  have hl := hs.le_tsum 0 fun _ _ => h0 _
  have hS := ((summable_nat_add_iff (p + 1)).1 hs).sum_add_tsum_nat_add (p + 1)
  obtain ⟨m, hm⟩ : F * q - ∑ j ∈ range p, f j ∈ (Int.castRingHom ℝ).range := by
    refine sub_mem ?_ (sum_mem fun j hj => ?_)
    · obtain ⟨k, hk⟩ : q.den ∣ F := dvd_factorial q.pos (by omega)
      exact ⟨k * q.num, by simp [hk, Rat.cast_def]; field_simp⟩
    · obtain ⟨k, hk⟩ := factorial_dvd_factorial (show j ≤ p - 1 by have := mem_range.1 hj; omega)
      exact ⟨k * sigma 2 j, by simp [f, F, hk]; field_simp⟩
  have hf : f p = p + 1 / p := by
    simp only [f, hF, show sigma 2 p = 1 + p ^ 2 by simpa [sum_range_succ] using sigma_apply_prime_pow (k := 2) (i := 1) hP]
    push_cast; field_simp; ring
  have h1 : 1 ≤ f (0 + (p + 1)) := by
    have : ((p : ℝ) + 1) ^ 2 ≤ sigma 2 (p + 1) := mod_cast
      sigma_apply (k := 2) (n := p + 1) ▸ single_le_sum (f := (· ^ 2)) (by simp) (mem_divisors_self _ (by omega))
    simp only [f, zero_add, factorial_succ]; push_cast; rw [hF]
    field_simp; nlinarith
  rw [hq, Erdos252.erdos_252_sum, ← tsum_mul_left] at hm
  change (m : ℝ) = ∑' n, f n - _ at hm
  rw [← hS, sum_range_succ, hf] at hm
  rw [hg.tsum_eq, add_div, div_self (by positivity)] at hu
  have h3 : 1 / (p : ℝ) ≤ 1 / 100 := by gcongr
  have : (0 : ℝ) < 1 / p := by positivity
  have : (p : ℤ) + 1 < m := mod_cast (by linarith : (p : ℝ) + 1 < m)
  have : m < (p : ℤ) + 2 := mod_cast (by linarith : (m : ℝ) < p + 2)
  omega
