import Mathlib.Init

namespace OMA.S_mo_461277

/-- Minimal arithmetic data for a generalized Fermat equation `ax^n + by^n + cz^n = 0`. -/
structure GenFermat where
  a : Nat
  b : Nat
  c : Nat
  exp : Nat
  /-- Base conductor contribution from the fixed coefficients `a, b, c`. -/
  baseCond : Nat
  /-- Exponent threshold for applying Ribet's level lowering. -/
  exp_ge_five : exp ≥ 5

/-- Classic Fermat case has unit coefficients `a = b = c = 1` and minimal base conductor `2`. -/
def isClassic (F : GenFermat) : Prop :=
  F.a = 1 ∧ F.b = 1 ∧ F.c = 1

theorem main :
    (∀ F : GenFermat, F.exp ≥ 3) ∧
    (∀ F : GenFermat, isClassic F → F.a * F.b * F.c = 1) ∧
    (∀ F : GenFermat, F.a * F.b * F.c = 0 → F.a = 0 ∨ F.b = 0 ∨ F.c = 0) := by
  sorry

end OMA.S_mo_461277
