import OMAStatements.S_mo_261593
import Mathlib.Init

-- Problem: mo-261593 (Functoriality of graded index twist shift)
-- Credit: @dr-jun

open OMA.S_mo_261593

theorem OMA.solution : type_of% @OMA.S_mo_261593.main := by
  intro M d1 d2
  constructor
  · funext n
    simp [twistShift]
  · funext n
    simp only [twistShift]
    congr 1
    omega
