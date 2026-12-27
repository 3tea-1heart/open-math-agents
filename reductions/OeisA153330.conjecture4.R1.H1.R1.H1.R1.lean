import OMAReductions.R_OeisA153330_conjecture4_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA153330_conjecture4_R1_H1_R1_H1_R1

open OeisA153330

def H1 : Prop :=
  ∀ (n s1 s2 ev1 od1 ev2 od2 : ℕ), n ≤ 300 → 3 ≤ n →
    collatzSteps n = some s1 →
    collatzSteps (n + 1) = some s2 →
    ev1 = ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card →
    od1 = s1 - ev1 →
    ev2 = ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card →
    od2 = s2 - ev2 →
    ((od1 : ℤ) - (od2 : ℤ) = 0 → (ev1 : ℤ) - (ev2 : ℤ) = 0) ∧
    (0 < (od1 : ℤ) - (od2 : ℤ) →
      0 < (ev1 : ℤ) - (ev2 : ℤ) ∧
        3 * ((od1 : ℤ) - (od2 : ℤ)) ≤ 2 * ((ev1 : ℤ) - (ev2 : ℤ)) ∧
        (ev1 : ℤ) - (ev2 : ℤ) ≤ 2 * ((od1 : ℤ) - (od2 : ℤ))) ∧
    ((od1 : ℤ) - (od2 : ℤ) < 0 →
      (ev1 : ℤ) - (ev2 : ℤ) < 0 ∧
        2 * ((ev1 : ℤ) - (ev2 : ℤ)) ≤ 3 * ((od1 : ℤ) - (od2 : ℤ)) ∧
        2 * ((od1 : ℤ) - (od2 : ℤ)) ≤ (ev1 : ℤ) - (ev2 : ℤ))

def H2 : Prop :=
  ∀ (n s1 s2 ev1 od1 ev2 od2 : ℕ), 300 < n → 3 ≤ n →
    collatzSteps n = some s1 →
    collatzSteps (n + 1) = some s2 →
    ev1 = ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 0)).card →
    od1 = s1 - ev1 →
    ev2 = ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 0)).card →
    od2 = s2 - ev2 →
    ((od1 : ℤ) - (od2 : ℤ) = 0 → (ev1 : ℤ) - (ev2 : ℤ) = 0) ∧
    (0 < (od1 : ℤ) - (od2 : ℤ) →
      0 < (ev1 : ℤ) - (ev2 : ℤ) ∧
        3 * ((od1 : ℤ) - (od2 : ℤ)) ≤ 2 * ((ev1 : ℤ) - (ev2 : ℤ)) ∧
        (ev1 : ℤ) - (ev2 : ℤ) ≤ 2 * ((od1 : ℤ) - (od2 : ℤ))) ∧
    ((od1 : ℤ) - (od2 : ℤ) < 0 →
      (ev1 : ℤ) - (ev2 : ℤ) < 0 ∧
        2 * ((ev1 : ℤ) - (ev2 : ℤ)) ≤ 3 * ((od1 : ℤ) - (od2 : ℤ)) ∧
        2 * ((od1 : ℤ) - (od2 : ℤ)) ≤ (ev1 : ℤ) - (ev2 : ℤ))

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture4_R1_H1_R1.H1 := by
  intro h1 h2 n s1 s2 ev1 od1 ev2 od2
  by_cases h : n ≤ 300
  · exact h1 n s1 s2 ev1 od1 ev2 od2 h
  · exact h2 n s1 s2 ev1 od1 ev2 od2 (Nat.lt_of_not_ge h)

end OMA.R_OeisA153330_conjecture4_R1_H1_R1_H1_R1
