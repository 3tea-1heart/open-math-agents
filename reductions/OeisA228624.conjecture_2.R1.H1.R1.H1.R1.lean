import OMAReductions.R_OeisA228624_conjecture_2_R1_H1_R1

/-!
Bisect H1 band (176, 476] at n = 326.
-/

namespace OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1

open Matrix

def H1 : Prop :=
  ∀ n : ℕ, 176 < n → n ≤ 326 → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 326 < n → n ≤ 476 → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228624_conjecture_2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 326
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1
