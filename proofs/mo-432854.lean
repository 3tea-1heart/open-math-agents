import OMAStatements.S_mo_432854

-- Problem: mo-432854
-- Upstream: formal-conjectures statements/mo-432854.lean (declaration OMA.S_mo_432854.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compare coordinates: the plane and line embeddings are injective and only share 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨fun a a' h => ?_, fun b b' h => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · funext i
    fin_cases i
    · exact congrFun h 3
    · exact congrFun h 4
  · funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · funext i
    fin_cases i
    · exact (congrFun h 3).symm
    · exact (congrFun h 4).symm
