import OMAStatements.S_oeis_a283965
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/04a9a1f8185bc72344627ce8bb523afeb663b6ca/proofs/oeis-a283965.lean (via LTS Wiki)

open OMA.S_oeis_a283965 Real

def g : ℝ → Word → Prop
  | x, b :: w => let y := x + cond b √3 0 - 1; -√3 < y ∧ y < 2 ∧ g y w
  | _, _ => True

lemma t n w : ∀ x, g x w → x > -√3 → n ≤ ones w → 0 < n → |x + √3 * n - nthOne n w - 1 / 2| < 3 / 2 := by
  fun_induction nthOne n w <;> grind [g, ones]

theorem OMA.solution : type_of% @OMA.S_oeis_a283965.main := fun n h => by
  have s : √3 ^ 2 = 3 ∧ 1 < √3 := by norm_num [lt_sqrt]
  have p x y (h : x < y) := mul_lt_mul_of_neg_left h (by grind : 1-√3 < 0)
  have l w : ∀ x < 2, x > -√3 → g x w → g ((1 - √3) * x) (subst w) ∧ 2 * ones w ≤ ones (subst w) := by
    induction w <;> grind [g, subst, letter, ones]
  have k : g 0 (iter n) ∧ n < ones (iter n) := by
    induction n <;> grind [iter, g, ones]
  have := t n _ 0 k.1
  grind [a]
