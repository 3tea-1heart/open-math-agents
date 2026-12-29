import Mathlib.Init

namespace OMA.S_mo_467044

structure SheafPres where
  extDisSize : Nat
  valueRank : Nat

def condProduct (a b : SheafPres) : SheafPres :=
  ⟨a.extDisSize + b.extDisSize, a.valueRank * b.valueRank⟩

def condUnit : SheafPres := ⟨0, 1⟩

theorem main :
    (∀ a : SheafPres, condProduct condUnit a = a) ∧
    (∀ a : SheafPres, condProduct a condUnit = a) ∧
    (∀ a b : SheafPres, condProduct a b = condProduct b a) ∧
    (∀ a b c : SheafPres,
      condProduct (condProduct a b) c = condProduct a (condProduct b c)) := by
  sorry

end OMA.S_mo_467044
