import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2

-- Proof of hypothesis H4 of reduction oeis-a351871.R1.H2.R1.H2.R3.H2.R2.
-- Credit: @LiamQuatrevaux

lemma OMA.gcd_lt_six {g h x y : ℕ} (e : g * y = 2 * x + y) (f : h * x = 2 * y + x)
    (n : x + y ≠ 0) : g < 6 := by
  have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; omega)
  match h with
  | 0 | 1 => omega
  | h + 2 => nlinarith [Nat.zero_le (h * x)]

lemma OMA.core {a b c x y : ℕ} (n : x + y ≠ 0)
    (h0b : a.gcd b * c = a.gcd b ^ 2 + a + b) (h0v : a.gcd b * y = 2 * x + y)
    (h1b : b.gcd c * (a + x) = b.gcd c ^ 2 + b + c) (h1v : b.gcd c * x = 2 * y + x)
    (h2b : b + y = 1 + c + a) : False := by
  have := gcd_lt_six h0v h1v n
  have := gcd_lt_six h1v h0v (by omega)
  generalize hg0 : a.gcd b = g at *
  generalize hg1 : b.gcd c = h at *
  interval_cases g <;> interval_cases h <;> try omega
  simp [show b = 2 * a by omega] at hg0
  simp [show b = 6 by omega, show c = 6 by omega] at hg1

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2.H4 := by
  intro b v _ _ _ _ hbP hbP1 hvP hvP1 _ hg2 hrec
  obtain ⟨h0b, h0v, -⟩ := hrec 0 (by omega)
  obtain ⟨h1b, h1v, -⟩ := hrec 1 (by omega)
  obtain ⟨h2b, h2v, -⟩ := hrec 2 (by omega)
  simp only [Nat.reduceAdd, hg2, hvP, one_mul, one_pow] at *
  rw [hbP] at h1b
  by_contra
  exact OMA.core (x := v 0) (y := v 2) (by omega) h0b (by omega) h1b (by omega) (by omega)
