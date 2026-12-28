import Mathlib.Init

namespace OMA.S_mo_393419

def acampoExp (m : Nat) (chi : Int) : Int :=
  (m : Int) * chi

def monodromyTrace (deg : Nat) : List Int → Int
  | [] => 0
  | t :: ts => t - monodromyTrace deg ts

theorem main :
    (∀ m : Nat, acampoExp m 0 = 0) ∧
    (∀ m : Nat, acampoExp 0 m = 0) ∧
    (∀ m1 m2 : Nat, ∀ chi : Int, acampoExp (m1 + m2) chi = acampoExp m1 chi + acampoExp m2 chi) ∧
    (∀ m : Nat, ∀ c1 c2 : Int, acampoExp m (c1 + c2) = acampoExp m c1 + acampoExp m c2) := by
  sorry

end OMA.S_mo_393419
