import OMAReductions.R_Hall_weak_hall_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件据 lefttosolve2/open-math-agents 的 ABC.abc.variants.quality.R3
系列改编（99b57a2cd255b12562ad609061f8effa8d96d04d，Apache-2.0）。
这里仅需 abc 的常数界，省去对数形式的推论。
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
variable (s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale) {w : ℕ}
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := @OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.easy_neighbor
