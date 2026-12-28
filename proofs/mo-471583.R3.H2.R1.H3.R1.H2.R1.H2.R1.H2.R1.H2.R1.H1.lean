import OMAReductions.R_mo_471583_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/feaf3d580e89cb5886a794424c88b1393f6ea95e
-- Credit: OpenAI, @laurilehtinen (Lean 4.33.1 port), Apache-2.0
-- 此版本改用乘积假设和双重间隙条件，并重新划分各步的依赖和结论。

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) {w : ℕ}
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
theorem OMA.solution : OMA.R_mo_471583_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.easy_neighbor
