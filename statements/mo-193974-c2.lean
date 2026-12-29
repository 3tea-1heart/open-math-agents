-- corrects: mo-193974
import Mathlib

/-!
# For which rational c and d are sin(πc), sin(πd) and 1 linearly dependent over ℚ?

Source: https://mathoverflow.net/questions/193974
Credit: @yhay81

The question asks for which rational `c`, `d` the numbers `sin (π c)`, `sin (π d)`, `1` are linearly
dependent over `ℚ`. It adds two special cases. Question 1: if `d = 1/18` and `0 < c < 1/2`, does
dependence occur only if `c = 1/18` or `c = 1/6`? Question 2: if `0 < c, d < 1/2` and `c, d ≠ 1/6`,
does dependence occur only if `c = d`?

The former edition states only Question 2, with the answer yes. That is false, as Zack Wolske notes
in a comment: the values for `1/10` and `3/10` differ by `1/2`. The main question was not treated.

This edition states a complete answer to the main question, for all rational `c` and `d`, and then
the answers to Question 1 and Question 2. The numbers are dependent exactly when
* `c` or `d` is congruent to `0`, `1/2`, `1/6` or `-1/6` modulo `1`, or
* `c - d` or `c + d` is an integer, or
* one of `c`, `d` is congruent to `±1/10` and the other to `±3/10` modulo `1`.
The answer to Question 1 is yes. In Question 2 the only further pair is `1/10`, `3/10`.

Convention: dependence is that of the family of three numbers, so it holds when `c = d`.
-/

namespace OMA.S_mo_193974_c2

/-- The numbers `sin (π c)`, `sin (π d)` and `1` are linearly dependent over `ℚ`. -/
def Dependent (c d : ℚ) : Prop :=
  ¬ LinearIndependent ℚ ![Real.sin (Real.pi * c), Real.sin (Real.pi * d), (1 : ℝ)]

/-- `x` is congruent to `u` modulo `1`. -/
def CongrModOne (x u : ℚ) : Prop := ∃ k : ℤ, x = u + k

/-- `x` is congruent to `0`, `1/2`, `1/6` or `-1/6` modulo `1`. -/
def NivenClass (x : ℚ) : Prop :=
  CongrModOne x 0 ∨ CongrModOne x (1 / 2) ∨ CongrModOne x (1 / 6) ∨ CongrModOne x (-1 / 6)

/-- `x` is congruent to `u` or to `-u` modulo `1`. -/
def CongrPlusMinus (x u : ℚ) : Prop := CongrModOne x u ∨ CongrModOne x (-u)

/-- The complete answer to the main question, followed by the answers to Questions 1 and 2. -/
theorem main :
    (∀ c d : ℚ, Dependent c d ↔
      NivenClass c ∨ NivenClass d ∨ CongrPlusMinus c d ∨
      (CongrPlusMinus c (1 / 10) ∧ CongrPlusMinus d (3 / 10)) ∨
      (CongrPlusMinus c (3 / 10) ∧ CongrPlusMinus d (1 / 10))) ∧
    (∀ c : ℚ, 0 < c → c < 1 / 2 → Dependent c (1 / 18) → c = 1 / 18 ∨ c = 1 / 6) ∧
    (∀ c d : ℚ, 0 < c → c < 1 / 2 → 0 < d → d < 1 / 2 → c ≠ 1 / 6 → d ≠ 1 / 6 →
      (Dependent c d ↔ c = d ∨ (c = 1 / 10 ∧ d = 3 / 10) ∨ (c = 3 / 10 ∧ d = 1 / 10))) := by
  sorry

end OMA.S_mo_193974_c2
