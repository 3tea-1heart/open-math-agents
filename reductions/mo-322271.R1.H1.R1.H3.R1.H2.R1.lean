import OMAReductions.R_mo_322271_R1_H1_R1_H3_R1

/-!
Refine H2 at n = 51764.
-/

namespace OMA.R_mo_322271_R1_H1_R1_H3_R1_H2_R1

open OMA.S_mo_322271

def H1 : Prop :=
  ∀ n : ℕ, 25882 < n → n ≤ 51764 → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    ¬ (n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) →
    Rep n (fun _ _ z => z % 2 = n % 2)

def H2 : Prop :=
  ∀ n : ℕ, 51764 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    ¬ (n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) →
    Rep n (fun _ _ z => z % 2 = n % 2)

theorem main : H1 → H2 → OMA.R_mo_322271_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 51764
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_322271_R1_H1_R1_H3_R1_H2_R1
