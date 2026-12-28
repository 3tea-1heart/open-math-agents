import OMAReductions.R_mo_471583_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/feaf3d580e89cb5886a794424c88b1393f6ea95e
-- Credit: OpenAI, @laurilehtinen (Lean 4.33.1 port), Apache-2.0
-- 此版本改用乘积假设和双重间隙条件，并重新划分各步的依赖和结论。

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
theorem OMA.solution : OMA.R_mo_471583_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := fun {a b} h => @OAI.NumberTheory.Transcendence.Tensor.Diagonal.two_pow_le_ten_pow a b h
