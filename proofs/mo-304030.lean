import OMAStatements.S_mo_304030
import Mathlib.Init

-- Problem: mo-304030 (Additive Grothendieck-ring valuation identities)
-- Credit: @dr-jun

open OMA.S_mo_304030

theorem OMA.solution : type_of% @OMA.S_mo_304030.main := by
  intro a b inter
  constructor <;> simp only [chiUnion, chiDisjoint] <;> omega
