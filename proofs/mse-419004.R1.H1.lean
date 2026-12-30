import OMAReductions.R_mse_419004_R1

open OMA.S_mse_419004

theorem OMA.solution : OMA.R_mse_419004_R1.H1 := by
  intro x hx hx2
  have hpos : (0 : ℤ) < (x : ℤ) ^ 2 + 2 * (x : ℤ) := by
    have : 0 < x := hx.pos
    positivity
  refine ⟨hpos, ?_⟩
  have hnat : ((x : ℤ) ^ 2 + 2 * (x : ℤ)).toNat = x * (x + 2) := by
    have heq : (x : ℤ) ^ 2 + 2 * (x : ℤ) = ((x * (x + 2) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [heq, Int.toNat_natCast]
  unfold IsSemiprime
  rw [hnat]
  have hlen : (x * (x + 2)).primeFactorsList.length =
      x.primeFactorsList.length + (x + 2).primeFactorsList.length := by
    rw [← List.length_append]
    exact (Nat.perm_primeFactorsList_mul hx.ne_zero hx2.ne_zero).length_eq
  rw [hlen, Nat.primeFactorsList_prime hx, Nat.primeFactorsList_prime hx2]
  norm_num
