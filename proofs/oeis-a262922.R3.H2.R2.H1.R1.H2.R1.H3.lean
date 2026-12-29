import OMAReductions.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1

-- Credit: @cubeysoft

open OMA.S_oeis_a262922

/-- The even outputs after odd additions would be both nonincreasing
and bounded below by the growing update modulus. -/
private theorem oddAdds {R u N M : ℕ} (hn : N ≤ M)
    (tail : ∀ n ≥ N, (sequence R u n).gcd (n + 2) ≠ 1 ∨
      sequence R u (n + 3) ≤ sequence R u (n + 1))
    (oddAdd : ∀ k ≥ M, (sequence R u (2 * k + 1)).gcd (2 * k + 3) = 1) :
    False := by
  let x := fun k => sequence R u (2*k+2)
  have dec (k : ℕ) (hk : M ≤ k) : x (k+1) ≤ x k := by
    have h := tail (2*k+1) (by omega)
    rw [show 2*k+1+2 = 2*k+3 by omega,
        show 2*k+1+3 = 2*(k+1)+2 by omega] at h
    exact h.resolve_left (not_not.mpr (oddAdd k hk))
  have le (k : ℕ) (hk : M ≤ k) : x k ≤ x M := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (dec k hk).trans ih
  let k := M + x M
  have hk : M ≤ k := Nat.le_add_right _ _
  have eq : x k = sequence R u (2*k+1)+(2*k+3)+R := by
    dsimp only [x]
    rw [show 2*k+2 = 2*k+1+1 by omega, OMA.S_oeis_a262922.sequence.eq_2,
        show 2*k+1+2 = 2*k+3 by omega, if_pos (oddAdd k hk)]
  have := le k hk
  have hmk : x M ≤ k := Nat.le_add_left _ _
  omega

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H1_R1_H2_R1.H3 := by
  intro R u N M _ _ hn tail oddAdd
  exact (oddAdds hn tail oddAdd).elim
