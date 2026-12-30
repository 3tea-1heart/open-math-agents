import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1

/-!
基于 Qiyuan Gu 的 Grünbaum–Nash-Williams 形式证明。
-- Source: https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/2b50d9c72ac9542b4c96b67cf435c977102487cc/reductions
-- Credit: @Folqr (statement), @laurilehtinen (Lean 4.33.1 port in R2).
Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
R1 重新组织依赖，沿几何论证拆分证明。在所有有向不交圈族的同调类中选取支撑边。
-/



open GNW CMap CMap.TorusCoords SimpleGraph

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R1_H2_R1.H1 := by
  intro D _ _ _ M hT
  classical
  obtain ⟨τ, hτ, hZ⟩ := CMap.TorusCoords.exists_good_zero hT
  have hn := CMap.TorusCoords.famW_negClosed (τ := τ)
  have hsp := CMap.TorusCoords.famW_spans hτ hT
  obtain ⟨Γ, hΓ⟩ := Lattice.exists_isMaxEdgeNormal hn hsp
  obtain ⟨E, -⟩ := Lattice.EdgeSetup.exists_of_max hn hsp hΓ
  exact ⟨τ, hτ, hZ, ⟨E⟩⟩
