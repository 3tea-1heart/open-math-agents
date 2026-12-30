import OMAReductions.R_wpc_prouhet_tarry_escott_R1_H2_R1

/-!
Split H2 at m = 306.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1

open OMA.S_wpc_prouhet_tarry_escott (IsIdealSolution)

def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m → m ≤ 306 → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

def H2 : Prop :=
  ∀ m : ℕ, 306 < m → ∃ A : Multiset ℤ, A.card = 2 * m + 1 ∧ (∀ a ∈ A, -a ∉ A) ∧
    ∀ j ∈ Finset.range m, (A.map (fun a => a ^ (2 * j + 1))).sum = 0

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 306
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R1_H2_R1
