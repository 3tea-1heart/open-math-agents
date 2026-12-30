import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 band (100, 400] at n = 250.
-/

namespace OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1_H1_R1

open OeisA7468

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → n % 2 = 0 → a n % 4 = 0 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    (a n / 4).sqrt ^ 2 < a n / 4

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → n % 2 = 0 → a n % 4 = 0 →
    (∃ r : Fin 3465, a n % 3465 = (r.val * r.val) % 3465) →
    (a n / 4).sqrt ^ 2 < a n / 4

theorem main : H1 → H2 → OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 250
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1_H1_R1
