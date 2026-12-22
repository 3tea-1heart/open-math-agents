import OMAReductions.R_mo_285137_R1


theorem OMA.solution : OMA.R_mo_285137_R1.H1 := by
  intro f hdeg hmon
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  have heval : ∀ z : ℤ, f.eval z = z + f.coeff 0 := by
    intro z
    have hc1 : f.coeff 1 = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_one, hc1]
    simp
    ring
  refine Set.infinite_of_forall_exists_gt (fun k => ?_)
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max (k + 1) 5)
  have hk_lt : k < p := by
    have : k + 1 ≤ max (k + 1) 5 := le_max_left _ _
    omega
  have hp5 : 5 ≤ p := (le_max_right (k + 1) 5).trans hge
  let b : ℤ := f.coeff 0
  let rem : ℤ := (-b) % (p : ℤ)
  have hpz_pos : (0 : ℤ) < (p : ℤ) := by omega
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg (-b) (by omega)
  have hrem_lt : rem < (p : ℤ) := Int.emod_lt_of_pos (-b) hpz_pos
  let x : ℕ := if rem = 0 then p else rem.toNat
  have hx_pos : 0 < x := by
    dsimp [x]
    split_ifs with h0
    · omega
    · omega
  have hx_le : x ≤ p := by
    dsimp [x]
    split_ifs with h0
    · exact le_refl p
    · omega
  have hdvd : (p : ℤ) ∣ f.eval (x : ℤ) := by
    rw [heval]
    have hmod_eq : rem = (-b) - (p : ℤ) * ((-b) / (p : ℤ)) := Int.emod_def (-b) (p : ℤ)
    by_cases h0 : rem = 0
    · have hxz : (x : ℤ) = (p : ℤ) := by simp [x, h0]
      refine ⟨1 - ((-b) / (p : ℤ)), ?_⟩
      linarith
    · have hxz : (x : ℤ) = rem := by
        simp [x, h0, Int.toNat_of_nonneg hrem_nn]
      refine ⟨-((-b) / (p : ℤ)), ?_⟩
      linarith
  have hlt : (x : ℝ) < (1 / 4 : ℝ) * (p : ℝ) ^ ((2 : ℝ) / (f.natDegree : ℝ)) := by
    rw [hdeg]
    have hexp : ((2 : ℝ) / ((1 : ℕ) : ℝ)) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hxr : (x : ℝ) ≤ (p : ℝ) := by exact_mod_cast hx_le
    have hp5r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    nlinarith
  exact ⟨p, ⟨hp, x, hx_pos, hdvd, hlt⟩, hk_lt⟩
