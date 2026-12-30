import OMAReductions.R_OeisA153330_conjecture2_R2_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA153330_conjecture2_R2_H1_R1_H2_R1

open OeisA153330

def H1 : Prop :=
  ∀ n k : ℕ, 300 < n → n ≤ 600 → 0 < n → collatzSteps n = some k →
    3 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n)

def H2 : Prop :=
  ∀ n k : ℕ, 600 < n → 0 < n → collatzSteps n = some k →
    3 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n)

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture2_R2_H1_R1.H2 := by
  intro h1 h2 n k hlo
  by_cases h : n ≤ 600
  · exact h1 n k hlo h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_OeisA153330_conjecture2_R2_H1_R1_H2_R1
