import OMAReductions.R_oeis_a229088_R1

-- Credit: @amp2600
-- Total identity adapted from @blakewest's reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/226525

open Finset OMA.S_oeis_a229088 ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a229088_R1.H2 := by
  intro k hk hg
  refine ⟨by omega, ?_⟩
  have total : 2 * (sigma 1 k + antisigma k) = k * (k + 1) := by
    have h : Icc 1 k = Ico 1 (k + 1) := by ext; simp
    have e := sum_range_add_sum_Ico (fun i : ℕ => i) (show 1 ≤ k + 1 by omega)
    rw [sum_range_one, zero_add, sum_range_id] at e
    rw [sigma_one_apply, Nat.divisors, antisigma, h, sum_filter_add_sum_filter_not, e]
    simpa [Nat.mul_comm] using Nat.mul_div_cancel'
      (show 2 ∣ k * (k + 1) from dvd_mul_of_dvd_left (by omega) _)
  let g := Nat.gcd (sigma 1 k) k
  have eq : k = g * 4 := by change 4 * g = k at hg; omega
  obtain ⟨q, hq⟩ : g ∣ sigma 1 k := Nat.gcd_dvd_left _ _
  have cop : q.Coprime 4 := by
    have e : g * Nat.gcd q 4 = g * 1 := by
      rw [← Nat.gcd_mul_left, ← hq, ← eq, mul_one]
    exact Nat.mul_left_cancel (show 0 < g by omega) e
  obtain ⟨r, hr⟩ := Nat.coprime_two_right.mp (cop.of_dvd_right (by decide : 2 ∣ 4))
  have e : sigma 1 k + k * (2*g) = antisigma k + k * r := by
    rw [hr] at hq
    rw [eq] at total hq ⊢
    nlinarith only [total, hq]
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun x => x % k) e
