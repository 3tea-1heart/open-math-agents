import OMAStatements.S_mse_4848183

namespace GridCoverage
open OMA.S_mse_4848183

def param (q : Fin 5) : ℚ := (q.val : ℚ) / 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma covers : ∀ x y z : Fin 3, ∃ i : Fin 12, ∃ q : Fin 5,
    0 ≤ param q ∧ param q ≤ 1 ∧ pointOn i (param q) = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  decide +kernel
end GridCoverage

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  intro x y z
  obtain ⟨i,q,h⟩ := GridCoverage.covers x y z
  exact ⟨i, GridCoverage.param q, h⟩