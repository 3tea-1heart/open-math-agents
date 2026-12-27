import OMAReductions.R_mo_322271_R1_H1_R1

/-!
Split H3 at n = 25882.
-/

namespace OMA.R_mo_322271_R1_H1_R1_H3_R1

open OMA.S_mo_322271

def H1 : Prop :=
  ∀ n : ℕ, 25582 < n → n ≤ 25882 → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    ¬ (n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) →
    Rep n (fun _ _ z => z % 2 = n % 2)

def H2 : Prop :=
  ∀ n : ℕ, 25882 < n → (n % 4 = 1 ∨ n % 4 = 2) → Squarefree n →
    ¬ (n % 3 = 2 ∧ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) →
    Rep n (fun _ _ z => z % 2 = n % 2)

theorem main : H1 → H2 → OMA.R_mo_322271_R1_H1_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25882
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_322271_R1_H1_R1_H3_R1
