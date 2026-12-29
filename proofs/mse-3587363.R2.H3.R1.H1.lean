import OMAReductions.R_mse_3587363_R2_H3_R1

-- Credit: @qwe75983

private def root (x : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) (2 ^ (x.log2 / 2 + 1)) (fun _ y => (y + x/y)/2)

theorem OMA.solution : OMA.R_mse_3587363_R2_H3_R1.H1 := by
  intro n c d hi lo hc hsmall hd _ _ he
  have gap : ∀ k ∈ List.range' 8 293, let r := root k.factorial 13
      r^2 ≤ k.factorial ∧ k.factorial + k ≤ (r+1)^2 := by decide +kernel
  obtain ⟨a,b⟩ := gap n (List.mem_range'_1.mpr (by omega))
  have h : 1 ≤ d^2 := by obtain ⟨k,rfl⟩ := hd; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : (c*d)^2 = n.factorial + c^2 := by
    rw [he, mul_pow, ← mul_add_one, Nat.sub_add_cancel h]
  rcases le_or_gt (c*d) (root n.factorial 13) with l|l
  · have := (Nat.pow_le_pow_left l 2).trans a
    have : 0 < c^2 := by positivity
    omega
  · have := b.trans (Nat.pow_le_pow_left l 2)
    omega
