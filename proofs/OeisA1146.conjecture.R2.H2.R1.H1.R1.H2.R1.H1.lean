import OMAReductions.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1

-- Credit: @op200

/-- Above 256 the next simultaneous solution of these congruences is 32896. -/
lemma OMA.Hasler.next_bound {k : ℕ} (hk : 256 < k) (h128 : 128 ∣ k)
    (h255 : 255 ∣ k - 1) : 32896 ≤ k := by
  have ha : 128 ∣ k - 256 := Nat.dvd_sub h128 (by decide)
  have hb : 255 ∣ k - 256 := by
    simpa only [Nat.sub_sub] using Nat.dvd_sub h255 (dvd_refl 255)
  have hd : 32640 ∣ k - 256 :=
    (show Nat.Coprime 128 255 by decide).mul_dvd_of_dvd_of_dvd ha hb
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hk) hd
  omega

theorem OMA.solution : OMA.R_OeisA1146_conjecture_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro k t hlo hhi ht _ _ hpow h255 _ _ _ _ _ _
  have h128 : 128 ∣ k := dvd_trans (pow_dvd_pow 2 ht) hpow
  have := OMA.Hasler.next_bound (by omega) h128 h255
  omega
