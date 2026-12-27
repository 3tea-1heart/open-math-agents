import OMAReductions.R_mo_440527_R2

/-!
Split H4 at n = 401.
-/

namespace OMA.R_mo_440527_R2_H4_R1

open OMA.S_mo_440527
open MulAction
open scoped MatrixGroups
open Equiv Subgroup

def H1 : Prop :=
  ∀ n : ℕ, 101 ≤ n → n ≤ 401 → ¬(IsPrimePow (n-1) ∧ 2 ∣ n-1) →
    (¬∃ qs ns : List ℕ, (∀ q ∈ qs, IsPrimePow q ∧ 4 ≤ q) ∧
      (∀ a ∈ ns, 5 ≤ a) ∧ 2 ≤ qs.length + ns.length ∧
      (qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)).prod *
        (ns.map fun a => a.factorial / 2).prod = n.factorial / 2) →
    ∃ k ∈ simpleOrders, ∃ r : ℕ, 1 < r ∧ k * r = n.factorial / 2 ∧
      r ∈ Submonoid.closure simpleOrders

def H2 : Prop :=
  ∀ n : ℕ, 401 < n → ¬(IsPrimePow (n-1) ∧ 2 ∣ n-1) →
    (¬∃ qs ns : List ℕ, (∀ q ∈ qs, IsPrimePow q ∧ 4 ≤ q) ∧
      (∀ a ∈ ns, 5 ≤ a) ∧ 2 ≤ qs.length + ns.length ∧
      (qs.map fun q => q * (q - 1) * (q + 1) / (if 2 ∣ q - 1 then 2 else 1)).prod *
        (ns.map fun a => a.factorial / 2).prod = n.factorial / 2) →
    ∃ k ∈ simpleOrders, ∃ r : ℕ, 1 < r ∧ k * r = n.factorial / 2 ∧
      r ∈ Submonoid.closure simpleOrders

theorem main : H1 → H2 → OMA.R_mo_440527_R2.H4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 401
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_440527_R2_H4_R1
