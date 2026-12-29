import Mathlib.Init

namespace OMA.S_mo_118028

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumSqNat : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqNat xs

def NilpotentOrbitCodimEven : Prop :=
  ∀ l : List Nat,
    let n := sumNat l
    sumSqNat l % 2 = n % 2 ∧ (n * n) % 2 = sumSqNat l % 2

theorem main : NilpotentOrbitCodimEven := by sorry

end OMA.S_mo_118028
