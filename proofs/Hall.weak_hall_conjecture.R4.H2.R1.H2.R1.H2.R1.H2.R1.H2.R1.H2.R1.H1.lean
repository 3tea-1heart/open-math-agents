import OMAReductions.R_Hall_weak_hall_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件据 lefttosolve2/open-math-agents 的 ABC.abc.variants.quality.R3
系列改编（99b57a2cd255b12562ad609061f8effa8d96d04d，Apache-2.0）。
这里仅需 abc 的常数界，省去对数形式的推论。
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun {a b} h => @OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_le_ten_pow a b h
