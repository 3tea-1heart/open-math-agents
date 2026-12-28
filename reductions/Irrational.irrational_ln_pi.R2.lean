import FormalConjectures.Wikipedia.Irrational

/-!
# Unconditional Integer Discharge (`1 < log π < 2`) and Denominator-Parity Split for `Irrational.irrational_ln_pi.R2`

Unconditionally proves `1 < Real.log Real.pi < 2` (from `e < 3 < π < 4 < e^2`), ruling out all
integer values (`q.den = 1`), and splits proper reduced rationals (`2 ≤ q.den`) into even
denominators (`H1`) and odd denominators (`3 ≤ q.den`, `H2`).
-/

open Real

namespace OMA.R_Irrational_irrational_ln_pi_R2

private lemma one_lt_log_pi : (1 : ℝ) < Real.log π := by
  have he : Real.exp 1 < π := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (3 : ℝ) < π := Real.pi_gt_three
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

private lemma log_pi_lt_two : Real.log π < (2 : ℝ) := by
  have hpi : π < Real.exp 2 := by
    have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : π < 4 := Real.pi_lt_four
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hlog := Real.log_lt_log Real.pi_pos hpi
  rwa [Real.log_exp] at hlog

/-- `Real.log π` is not a rational number with even denominator (`2 ≤ q.den`, `Even q.den`). -/
def H1 : Prop :=
  ∀ q : ℚ, 2 ≤ q.den → Even q.den → (q : ℝ) ≠ Real.log π

/-- `Real.log π` is not a rational number with odd denominator (`3 ≤ q.den`, `Odd q.den`). -/
def H2 : Prop :=
  ∀ q : ℚ, 3 ≤ q.den → Odd q.den → (q : ℝ) ≠ Real.log π

theorem main : H1 → H2 → type_of% @Irrational.irrational_ln_pi := by
  intro h1 h2 ⟨q, hq⟩
  by_cases hden : q.den = 1
  · have hqint : (q : ℝ) = (q.num : ℝ) := by
      have hr : q = (q.num : ℚ) := by
        rw [← Rat.num_div_den q, hden]
        simp
      rw [hr]
      push_cast
      rfl
    have h1lt : (1 : ℝ) < (q.num : ℝ) := by linarith [one_lt_log_pi]
    have hlt2 : (q.num : ℝ) < (2 : ℝ) := by linarith [log_pi_lt_two]
    have h1z : (1 : ℤ) < q.num := by exact_mod_cast h1lt
    have h2z : q.num < (2 : ℤ) := by exact_mod_cast hlt2
    omega
  · have hpos : 0 < q.den := q.pos
    rcases Nat.even_or_odd q.den with hev | hodd
    · exact h1 q (by omega) hev hq
    · obtain ⟨k, hk⟩ := hodd
      exact h2 q (by omega) ⟨k, hk⟩ hq

end OMA.R_Irrational_irrational_ln_pi_R2
