import OMAReductions.R_oeis_a402459_R2

/-!
Split H1 at w.length = 10.
-/

namespace OMA.R_oeis_a402459_R2_H1_R1

def H1 : Prop :=
  ∀ w : List ℕ, w.length ≤ 10 → w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    (∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten) →
    IsSquare (Nat.ofDigits 3 w) →
    ¬ IsSquare (Nat.ofDigits 3 (w.map (· + 1)))

def H2 : Prop :=
  ∀ w : List ℕ, 10 < w.length → w.getLast? = some 1 → (∀ d ∈ w, d ≤ 1) →
    (∀ (p : ℕ) (v : List ℕ), p.Prime → w ≠ (List.replicate p v).flatten) →
    IsSquare (Nat.ofDigits 3 w) →
    ¬ IsSquare (Nat.ofDigits 3 (w.map (· + 1)))

theorem main : H1 → H2 → OMA.R_oeis_a402459_R2.H1 := by
  intro h1 h2 w
  by_cases h : w.length ≤ 10
  · exact h1 w h
  · exact h2 w (Nat.lt_of_not_ge h)

end OMA.R_oeis_a402459_R2_H1_R1
