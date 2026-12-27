import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2

/-!
Split H1 at a = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ (a : ℕ), a ≤ 300 → ∀ (U : Finset ℕ), 262 ≤ a →
    (∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r) →
    (∀ r ∈ U, ¬257 ∣ r+1) → (∑ r ∈ U, (r+1).factorization 3) = 4 →
    (U.filter (fun r => 3 ∣ r+1)).card = 4 ∨
      ((U.filter (fun r => 3 ∣ r+1)).card = 3 ∧ (U ∩ {47,61,71}).card = 2)

def H2 : Prop :=
  ∀ (a : ℕ), 300 < a → ∀ (U : Finset ℕ), 262 ≤ a →
    (∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r) →
    (∀ r ∈ U, ¬257 ∣ r+1) → (∑ r ∈ U, (r+1).factorization 3) = 4 →
    (U.filter (fun r => 3 ∣ r+1)).card = 4 ∨
      ((U.filter (fun r => 3 ∣ r+1)).card = 3 ∧ (U ∩ {47,61,71}).card = 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2.H1 := by
  intro h1 h2 a
  by_cases h : a ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2_H1_R1
