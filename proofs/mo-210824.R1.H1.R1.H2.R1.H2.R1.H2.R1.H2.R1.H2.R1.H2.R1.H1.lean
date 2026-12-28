import OMAReductions.R_mo_210824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/ABC, license Apache-2.0).
本文件改编自 lefttosolve2/open-math-agents 的 ABC.abc.variants.lt_constant_mul.R3
（bd0e247d53f7dc9f5b3c7e3d87b170bc55760773，Apache-2.0）。
调整导入、命名空间和归约结论，直接使用有理数 abc 的非严格不等式。
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem OMA.solution : OMA.R_mo_210824_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := fun {a b} h => @OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_le_ten_pow a b h
