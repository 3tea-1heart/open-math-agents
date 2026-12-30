import OMAReductions.R_oeis_a236306_R1_H1_R1_H2_R1

/-!
# A236306, the safe-prime branch for 300 < q ≤ 600

Source: Zhi-Wei Sun, OEIS A236306. The step asks for existence, so we
can use one prime for both moduli. The residues of 83! are 211 modulo
359 and 239 modulo 479. The kernel checks the factorial and the square
tests directly in each finite ring.
-/

-- Credit: @op200

private theorem admissible {q r : ℕ} (lo : 300 < q) (hi : q ≤ 600)
    (hq : q.Prime) (hr : r.Prime) (shape : q = 2*r+1)
    (h8 : q % 8 = 7) (h5 : q % 5 = 1 ∨ q % 5 = 4) : q = 359 ∨ q = 479 := by
  have check : ∀ i : Fin 300,
      let n := 301 + i.val
      n % 8 = 7 → (n % 5 = 1 ∨ n % 5 = 4) → n.Prime → (n / 2).Prime →
        n = 359 ∨ n = 479 := by decide +kernel
  have h := check ⟨q - 301, by omega⟩
  dsimp only at h
  rw [Nat.add_sub_of_le lo] at h
  exact h h8 h5 hq (by rwa [show q / 2 = r by omega])

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a236306_R1_H1_R1_H2_R1.H1 := by
  intro q r lo hi hq hr shape _ h8 h5
  refine ⟨83, by decide, by omega, ?_⟩
  rcases admissible lo hi hq hr shape h8 h5 with rfl | rfl <;>
    unfold IsSquare <;> decide +kernel
