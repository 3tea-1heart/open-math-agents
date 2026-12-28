import OMAReductions.R_oeis_a326825_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a326825_R1_H2_R1

open OMA.S_oeis_a326825

def H1 : Prop :=
  ∀ n : Nat, n ≤ 300 → 3 ≤ n → n % 4 = 3 → f n % 4 ≠ 0 → f (f n) % 16 ≠ 0 →
    ∃ i : Nat, f^[i] n = 1 ∨ f^[i] n = 5

def H2 : Prop :=
  ∀ n : Nat, 300 < n → 3 ≤ n → n % 4 = 3 → f n % 4 ≠ 0 → f (f n) % 16 ≠ 0 →
    ∃ i : Nat, f^[i] n = 1 ∨ f^[i] n = 5

theorem main : H1 → H2 → OMA.R_oeis_a326825_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a326825_R1_H2_R1
