import OMAReductions.R_oeis_a248007_R1_H3_R2

-- Step oeis-a248007.R1.H3.R2.H2 of @czm111111, following @perturbedmuffin.
-- Credit: @billylubanski with Codex (gpt-6.3-astra).
-- Sun and Orr's A248007, formalized by @azmiozgen. We use the parent
-- interpolation and witness lemmas, following Salvo Tringali's scaling
-- observation. The beta worker independently found the same multiple.

/-- Write φ(d) = (p-1)u. Replacing p-1 by p makes the dyadic multiple
larger and leaves both copies of p-1 available to supply its power of two. -/
private theorem dyadicReplacement {d p b : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    (ht : 2 ^ b ∣ (p - 1) ^ 2) (high : d < 2 ^ b * d.totient) :
    ∃ e m : ℕ, 0 < m ∧ m ≤ d * p ^ e ∧
      m + d * p ^ e ∣ m.totient * (d * p ^ e).totient := by
  have hfac := Nat.totient_dvd_of_dvd hpd
  rw [Nat.totient_prime hp] at hfac
  obtain ⟨u, hu⟩ := hfac
  have lower : d.totient ≤ p * u := by
    rw [hu]
    exact Nat.mul_le_mul_right u (Nat.sub_le _ _)
  have upper : p * u ≤ 2 * d := by
    have hp2 := hp.two_le
    calc
      p * u ≤ (2 * (p - 1)) * u := Nat.mul_le_mul_right u (by omega)
      _ = 2 * d.totient := by rw [mul_assoc, hu]
      _ ≤ 2 * d := Nat.mul_le_mul_left _ d.totient_le
  have hdvd : 2 ^ b * (p * u) ∣ p ^ 1 * ((p - 1) * d.totient) := by
    rw [pow_one, hu]
    simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using Nat.mul_dvd_mul_right ht (p * u)
  obtain ⟨w, hw, lo, hi⟩ := OMA.R_oeis_a248007_R1_H3_R2.interpolate
    (d := d) (dvd_mul_right (2 ^ b) (p * u))
    (high.trans_le (Nat.mul_le_mul_left _ lower))
    (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ upper)
  exact OMA.R_oeis_a248007_R1_H3_R2.divisorWitness hp hpd (hw.trans hdvd) lo hi

theorem OMA.solution : OMA.R_oeis_a248007_R1_H3_R2.H2 := by
  intro d p s _ _ hp hpd _ _ hs hpow _ _ _ special
  apply dyadicReplacement (b := s+1) hp hpd
  · rw [pow_succ, sq]
    exact mul_dvd_mul hpow ((pow_dvd_pow 2 hs).trans hpow)
  · obtain ⟨a, ha⟩ := special
    have hpa := pow_pos hp.pos a
    rcases ha with h | h <;> omega

