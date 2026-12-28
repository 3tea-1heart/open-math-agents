import Mathlib.Init

namespace OMA.S_mo_480941

def SimIterate {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => SimIterate step n (step x)

def SimIterateAdd : Prop :=
  ∀ {α : Type} (step : α → α) (m n : Nat) (x : α),
    SimIterate step (m + n) x = SimIterate step n (SimIterate step m x)

theorem main : SimIterateAdd := by sorry

end OMA.S_mo_480941
