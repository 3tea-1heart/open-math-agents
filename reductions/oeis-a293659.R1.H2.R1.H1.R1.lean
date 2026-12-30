import OMAReductions.R_oeis_a293659_R1_H2_R1

/-!
Split H1 at word.length = 10.
-/

namespace OMA.R_oeis_a293659_R1_H2_R1_H1_R1

open OMA.S_oeis_a293659

def H1 : Prop :=
  ∀ word : List ℕ, word.length ≤ 10 → 4 ≤ word.length → (∀ digit ∈ word, digit = 1 ∨ digit = 5) →
    1 ∈ word → 5 ∈ word →
    (∀ shift tail, word.rotate shift ≠ (List.replicate 16 1 ++ List.replicate 16 5) ++ tail ∧
      word.rotate shift ≠ (List.replicate 16 5 ++ List.replicate 16 1) ++ tail) →
    ∃ shift, ¬ (Nat.ofDigits 6 (word.rotate shift)).Prime

def H2 : Prop :=
  ∀ word : List ℕ, 10 < word.length → 4 ≤ word.length → (∀ digit ∈ word, digit = 1 ∨ digit = 5) →
    1 ∈ word → 5 ∈ word →
    (∀ shift tail, word.rotate shift ≠ (List.replicate 16 1 ++ List.replicate 16 5) ++ tail ∧
      word.rotate shift ≠ (List.replicate 16 5 ++ List.replicate 16 1) ++ tail) →
    ∃ shift, ¬ (Nat.ofDigits 6 (word.rotate shift)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a293659_R1_H2_R1.H1 := by
  intro h1 h2 word
  by_cases h : word.length ≤ 10
  · exact h1 word h
  · exact h2 word (Nat.lt_of_not_ge h)

end OMA.R_oeis_a293659_R1_H2_R1_H1_R1
