import OMAReductions.R_OeisA238902_conjecture_1_R3_H1_R1

/-!
Bisect H1 band (0, 32768] at n = 16384.
-/

namespace OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 16384 → n < 65536 → 0 < OeisA238902.a n

def H2 : Prop :=
  ∀ n : ℕ, 16384 < n → n ≤ 32768 → n < 65536 → 0 < OeisA238902.a n

theorem main : H1 → H2 → OMA.R_OeisA238902_conjecture_1_R3_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 16384
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H1_R1
