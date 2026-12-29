import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2

private lemma diagonal {d m n k : ℕ} (hd : 0 < d) (h : d^m + d^n = d^k) : d = 2 := by
  have hm : m < k := by
    by_contra! hkm
    have := Nat.pow_le_pow_right hd hkm
    have := pow_pos hd n
    omega
  have hn : n < k := by
    by_contra! hkn
    have := Nat.pow_le_pow_right hd hkn
    have := pow_pos hd m
    omega
  have hd' : d ≤ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hd (k-1))
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k), ← h, mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right hd (by omega))
      (Nat.pow_le_pow_right hd (by omega))
  by_contra h2
  have : d = 1 := by omega
  simp [this] at h

theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2.H2 := fun _ _ _ _ hd h => diagonal hd h
