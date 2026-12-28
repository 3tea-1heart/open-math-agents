import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1

/-!
The cutoff leaves exactly 25291 and 28348. For each one we give the
decomposition n = x + y explicitly, leaving only a fixed primality test.
The two numerical primality certificates together exceed 512 KiB.
Source: https://oeis.org/A231577 (Zhi-Wei Sun).
-/

-- Reduction OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step OeisA231577.conjecture.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @ErwinTxp

namespace OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- 25291 = 5106 + 20185
def H1 : Prop := Nat.Prime (2^5106 + 20185 * 20186 / 2)

-- 28348 = 4874 + 23474
def H2 : Prop := Nat.Prime (2^4874 + 23474 * 23475 / 2)

theorem main : H1 → H2 → OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h₁ h₂ n hm hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have he : n = 25291 ∨ n = 28348 := by omega
  rcases he with rfl | rfl
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 25291 5106 (by decide) (by decide) h₁
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 28348 4874 (by decide) (by decide) h₂

end OMA.R_OeisA231577_conjecture_R1_H2_R1_H2_R1_H3_R1_H1_R1
