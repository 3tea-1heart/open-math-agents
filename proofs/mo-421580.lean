import OMAStatements.S_mo_421580

-- the pairing is symmetric and linear and s_d v = v + <v,d> d, so grind closes the isometry
open OMA.S_mo_421580 in
theorem OMA.solution : type_of% @OMA.S_mo_421580.main := by
  intro L _ B v p q w d C n g s a z m
  have S x y : mukaiPair B x y = mukaiPair B y x := by grind [mukaiPair]
  have l x k y w : mukaiPair B (x + k • y) w = mukaiPair B x w + k * mukaiPair B y w := by
    simp [mukaiPair, a, m]; ring
  have r v : sphericalRefl B d v = v + mukaiPair B v d • d := rfl
  refine ⟨S _ _, by grind [mukaiPair], fun h => ?_, by omega, ?_, ?_, ?_, fun h => ⟨?_, ?_⟩, by simp⟩
  · have := h v.2.1
    grind [mukaiPair]
  · simp [mukaiPair, z]
  · simp [mukaiPair, z]; grind
  · grind [mukaiPair]
  · rw [r, r, l, h]; module
  · grind
