import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Step oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241492.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ p q : ℕ, 300 < p → p ≤ 600 → 23256 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →     (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →     (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^((p-1)/q) = 1) →     ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧         ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem OMA.solution : OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  repeat intro _
  exfalso
  first
  | omega
  | linarith
  | simp_all
  | norm_num at *
