import OMAReductions.R_Green55_green_55_R1

/-!
# Dyadic Threshold Reduction (`k = 2^m`) and Characteristic Split (`p = 3` vs. `p ≥ 5`) for `Green55.green_55.R1.H2`

Unconditionally proves:
1. Threshold monotonicity in `k`: since `1 / (2 ^ k : ℝ) ≤ 1 / (k : ℝ)` for every `k ≥ 1`,
   proving the matrix inverse correlation theorem at dyadic scales `1 / 2 ^ m` implies it for all
   positive integers `k ≥ 1`.
2. Every odd prime `p` (`p.Prime`, `p ≠ 2`) satisfies either `p = 3` or `5 ≤ p`.

Splits `Green55.green_55.R1.H2` cleanly into:
- `H1`: characteristic `p = 3` at dyadic thresholds `1 / 2 ^ m`;
- `H2`: odd primes `p ≥ 5` at dyadic thresholds `1 / 2 ^ m`.
-/

namespace OMA.R_Green55_green_55_R1_H2_R2

open scoped BigOperators Classical
open Complex

/-- Characteristic `p = 3` matrix inverse theorem at dyadic thresholds `1 / 2 ^ m`. -/
def H1 : Prop :=
  ∀ (m : ℕ),
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : 𝔽 3 n × 𝔽 3 n → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_h_bound : (1 / ((3 : ℕ) ^ n : ℝ)) *
          ∑ h : 𝔽 3 n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ 1 / ((2 ^ m : ℕ) : ℝ)),
        ∃ (a b g : 𝔽 3 n → ℂ) (M : Fin n → Fin n → ZMod 3),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
          ‖(1 / ((3 : ℕ) ^ (2 * n) : ℝ)) * ∑ x : 𝔽 3 n, ∑ y : 𝔽 3 n,
            f (x, y) * star (a x * b y * g (x - y) *
              ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j))‖ ≥ c

/-- Odd primes `p ≥ 5` matrix inverse theorem at dyadic thresholds `1 / 2 ^ m`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp5 : 5 ≤ p) (m : ℕ),
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : 𝔽 p n × 𝔽 p n → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_h_bound : (1 / (p ^ n : ℝ)) *
          ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ 1 / ((2 ^ m : ℕ) : ℝ)),
        ∃ (a b g : 𝔽 p n → ℂ) (M : Fin n → Fin n → ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
          ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
            f (x, y) * star (a x * b y * g (x - y) *
              ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j))‖ ≥ c

theorem main : H1 → H2 → OMA.R_Green55_green_55_R1.H2 := by
  intro h3 h5 p hprime hp2 k hk
  have hp_prime : Nat.Prime p := hprime.out
  have hinv_le : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hkle : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    exact one_div_le_one_div_of_le hk_pos hkle
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨c, hc, hcor⟩ := h3 k
    exact ⟨c, hc, fun n hn f hf hb => hcor n hn f hf (le_trans hinv_le hb)⟩
  · have hp5 : 5 ≤ p := by
      have h2 := hp_prime.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp_prime (by decide)
      omega
    obtain ⟨c, hc, hcor⟩ := h5 p hp5 k
    exact ⟨c, hc, fun n hn f hf hb => hcor n hn f hf (le_trans hinv_le hb)⟩

end OMA.R_Green55_green_55_R1_H2_R2
