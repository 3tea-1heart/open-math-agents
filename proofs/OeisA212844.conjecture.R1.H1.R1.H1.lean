import OMAReductions.R_OeisA212844_conjecture_R1_H1_R1

-- Credit: @xor2k for the five witnesses and the original proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/179525

open OeisA212844

-- Each step halves the exponent. Evaluating the remaining power directly
-- makes the identity valid at any depth. At depth 48 all five exponents
-- have reached zero, so the kernel only needs small modular products.
private def residue (n : Nat) : Nat → Nat → Nat
  | 0, e => 2 ^ e % n
  | k + 1, e => (residue n k (e / 2) ^ 2 * 2 ^ (e % 2)) % n

private theorem residue_eq (n k e : Nat) : residue n k e = 2 ^ e % n := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [residue, ih, ← Nat.mod_mul_mod, ← Nat.pow_mod, Nat.mod_mul_mod,
      ← Nat.pow_mul, ← Nat.pow_add, show e / 2 * 2 + e % 2 = e by omega]

private theorem hit (n h : Nat) (hn : 1 ≤ n := by decide)
    (hc : residue n 48 (n + 2) = h := by decide +kernel) :
    ∃ m : Nat, 1 ≤ m ∧ a m = h :=
  ⟨n, hn, (residue_eq n 48 (n + 2)).symm.trans hc⟩

theorem OMA.solution : OMA.R_OeisA212844_conjecture_R1_H1_R1.H1 := by
  intro h hm _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact hit 248470753627423 69
  · exact hit 384480474673 91
  · exact hit 16647865799 157
  · exact hit 72737443202759 175
  · exact hit 9995439539 195
