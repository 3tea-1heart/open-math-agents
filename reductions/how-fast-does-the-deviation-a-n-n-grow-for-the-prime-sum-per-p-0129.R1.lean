import OMAStatements.S_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129

-- Credit: @jimmytsang-dev
-- SPDX-License-Identifier: Apache-2.0
-- P-0129 (OEIS A128280). The original Lean statement is by @SkylerIreland.

/- A decomposition of the prime-sum problem. The inputs are a quantitative
prime number theorem, the derivation of Siegel-Walfisz, and a uniform displacement bound.
The latter estimates every term up to N with an arbitrary log saving.
The proof below takes the finite maximum and passes to the limit. -/
namespace OMA.R_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129_R1
open Filter OMA.S_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129

def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))

def H2 : Prop := (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) →
    ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
        ArithmeticFunction.vonMangoldt n) - x / (Nat.totient k : ℝ)| ≤
          K * x * Real.exp (-c * Real.sqrt (Real.log x))

def H3 : Prop := (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) →
    (∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
        ArithmeticFunction.vonMangoldt n) - x / (Nat.totient k : ℝ)| ≤
          K * x * Real.exp (-c * Real.sqrt (Real.log x))) →
    ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ N →
      (Int.natAbs ((a n : ℤ) - n) : ℝ) ≤ (N : ℝ) / Real.log N ^ A

theorem main : H1 → H2 → H3 → type_of% @OMA.S_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129.main := by
  intro hp hs hd
  have hu := hd hp (hs hp) 1 zero_lt_one
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz0 : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz0 ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [hu, eventually_ge_atTop 1] with N hN hpos
    have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup (Finset.range (N+1))
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j => Int.natAbs ((a j : ℤ) - j))
    have hb := hN n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    rw [Real.rpow_one] at hb
    change (D N : ℝ) / N ≤ 1 / Real.log N
    rw [D, he, div_le_iff₀ h, one_div, mul_comm, ← div_eq_mul_inv]
    exact hb

end OMA.R_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129_R1
