import OMAReductions.R_oeis_a179406_R1_H2_R1

-- Credit: @yi908478-oss
-- The threshold and square-root reduction are from A179406 and @vmancier.
-- This checks the inclusive window in @walterreade's split.
namespace FifthWindow
noncomputable section

private def refineRoot (n r : ℕ) : ℕ :=
  Nat.div (Nat.add r (Nat.div n r)) 2

/-- Three integer Newton steps suggest a root. No convergence theorem is
needed, since both inequalities involving the result are checked. -/
private def candidate (x n : ℕ) : ℕ :=
  let r := Nat.mul (Nat.mul x x) 14204
  refineRoot n (refineRoot n (refineRoot n r))

private def test (x : ℕ) : Bool :=
  let n := x ^ 5
  let r := candidate x n
  Nat.ble (Nat.add 11189593811932 (Nat.mul r r)) n &&
    Nat.ble (Nat.add n 1) (Nat.mul (Nat.add r 1) (Nat.add r 1))

private theorem bound {x : ℕ} (h : test x = true) :
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 := by
  let r := candidate x (x ^ 5)
  have hh := (iff_of_eq (Bool.and_eq_true _ _)).mp h
  have lo : 11189593811932 + r * r ≤ x ^ 5 := Nat.le_of_ble_eq_true hh.1
  have hi : x ^ 5 < (r + 1) * (r + 1) := Nat.le_of_ble_eq_true hh.2
  have hu : Nat.sqrt (x ^ 5) ≤ r := by
    by_contra! hn
    exact (Nat.not_le_of_lt hi) ((Nat.mul_le_mul hn hn).trans (Nat.sqrt_le _))
  have le : Nat.sqrt (x ^ 5) * Nat.sqrt (x ^ 5) ≤ r * r := Nat.mul_le_mul hu hu
  rw [sq]
  omega

private def allFrom : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => test a && allFrom n (a + 1)

private theorem select {a n x : ℕ} (h : allFrom n a = true)
    (hl : a ≤ x) (hu : x < a + n) : test x = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [allFrom, Bool.and_eq_true] at h
    by_cases ha : x = a
    · exact ha.symm ▸ h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 4096 in
private theorem checked : allFrom 301 201723052 = true := by decide +kernel

theorem window (x : ℕ) (h : 201723052 ≤ x) (h' : x ≤ 201723352) :
    11189593811932 ≤ x ^ 5 - (Nat.sqrt (x ^ 5)) ^ 2 :=
  bound (select checked h (by omega))

end
end FifthWindow

theorem OMA.solution : OMA.R_oeis_a179406_R1_H2_R1.H1 := by
  intro x h h' _
  exact FifthWindow.window x h h'
