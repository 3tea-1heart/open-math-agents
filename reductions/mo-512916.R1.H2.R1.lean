import OMAReductions.R_mo_512916_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_512916_R1_H2_R1

open OMA.S_mo_512916 (Choi IsPPTChannel composeChoi OutputTwoExtendible)
open scoped ComplexOrder Kronecker

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 0 < n → ∀ P Q : Choi n,
    (¬ ∀ i j k l : Fin n, P (i, k) (j, l) =
      if i = j ∧ k = i ∧ l = j then 1 else 0) →
    IsPPTChannel P → IsPPTChannel Q → OutputTwoExtendible (composeChoi Q P)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 0 < n → ∀ P Q : Choi n,
    (¬ ∀ i j k l : Fin n, P (i, k) (j, l) =
      if i = j ∧ k = i ∧ l = j then 1 else 0) →
    IsPPTChannel P → IsPPTChannel Q → OutputTwoExtendible (composeChoi Q P)

theorem main : H1 → H2 → OMA.R_mo_512916_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_512916_R1_H2_R1
