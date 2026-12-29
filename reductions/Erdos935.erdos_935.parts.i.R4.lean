import FormalConjectures.ErdosProblems.«935»

/-!
# Unconditional `1 < ε` Monotonicity Discharge and `ℓ = 1` vs. `2 ≤ ℓ` Split for Erdős 935 Part (i) (`R4`)

Unconditionally proves that for every `1 < ε`, the eventual upper bound
`B 2 (∏_{m ∈ [n, n + ℓ]} m) < n ^ (2 + ε)` follows from `ε = 1` via `n ^ (2 + 1) ≤ n ^ (2 + ε)`
for `n ≥ 1`.

Splits the remaining `0 < ε ≤ 1` regime into `ℓ = 1` (`H1`) and `2 ≤ ℓ` (`H2`).
-/

namespace OMA.R_Erdos935_erdos_935_parts_i_R4

open Filter

/-- Base case `ℓ = 1` for `0 < ε ≤ 1` in Erdős Problem 935 Part (i). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 1), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Higher-length regime `2 ≤ ℓ` for `0 < ε ≤ 1` in Erdős Problem 935 Part (i). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
    ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.i := by
  intro h1 h2
  have eventually_of_le_one : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      ∀ᶠ n : ℕ in atTop,
        ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε) := by
    intro ε hε0 hε1 ℓ hℓ
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      exact h1 ε hε0 hε1
    · exact h2 ε hε0 hε1 ℓ (by omega)
  intro ε hε ℓ hℓ
  by_cases hle1 : ε ≤ 1
  · exact eventually_of_le_one hε hle1 hℓ
  · have h1lt : (1 : ℝ) < ε := lt_of_not_ge hle1
    have hbase := eventually_of_le_one (by norm_num : (0 : ℝ) < 1) le_rfl hℓ
    filter_upwards [hbase, Filter.eventually_ge_atTop 1] with n hn hge1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
    have hpow : (n : ℝ) ^ (2 + (1 : ℝ)) ≤ (n : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact lt_of_lt_of_le hn hpow

end OMA.R_Erdos935_erdos_935_parts_i_R4
