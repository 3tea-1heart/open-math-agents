import OMAReductions.R_OeisA217703_conjecture_1_R1_H2_R1

/-!
Bisect H1 band (100, 400] at n = 250.
-/

namespace OMA.R_OeisA217703_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → Irreducible (Polynomial.map (Int.castRingHom ℚ) (OeisA217703.polyS n))

theorem main : H1 → H2 → OMA.R_OeisA217703_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 250
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA217703_conjecture_1_R1_H2_R1_H1_R1
