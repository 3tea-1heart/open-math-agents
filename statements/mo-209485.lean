import Mathlib.Init

namespace OMA.S_mo_209485

def projBundleHodge (r : Nat) (h : Nat → Nat → Nat) (p q : Nat) : Nat :=
  (List.range r).foldl (fun acc i => acc + if i ≤ p && i ≤ q then h (p - i) (q - i) else 0) 0

theorem main :
    (∀ h : Nat → Nat → Nat, ∀ p q : Nat, projBundleHodge 1 h p q = h p q) ∧
    (∀ h : Nat → Nat → Nat, projBundleHodge 2 h 0 0 = h 0 0) ∧
    (∀ h : Nat → Nat → Nat, projBundleHodge 2 h 1 1 = h 1 1 + h 0 0) ∧
    (∀ h : Nat → Nat → Nat, ∀ r : Nat, projBundleHodge 0 h r r = 0) := by
  sorry

end OMA.S_mo_209485
