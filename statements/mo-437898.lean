import Mathlib.Init

namespace OMA.S_mo_437898

def rsDegree (n m : Nat) : Nat := n * m

def hasRankinSelberg (n m : Nat) : Prop := 1 ≤ n ∧ 1 ≤ m

def standardDegree (n : Nat) : Nat := n

def sym2Degree (n : Nat) : Nat := n * (n + 1) / 2

def ext2Degree (n : Nat) : Nat := n * (n - 1) / 2

theorem main :
    (∀ n m : Nat, rsDegree n m = rsDegree m n) ∧
    (∀ n : Nat, rsDegree n 1 = standardDegree n) ∧
    (∀ n : Nat, 1 ≤ n → sym2Degree n + ext2Degree n = rsDegree n n) ∧
    (∀ n m : Nat, hasRankinSelberg n m → 1 ≤ rsDegree n m) := by
  sorry

end OMA.S_mo_437898
