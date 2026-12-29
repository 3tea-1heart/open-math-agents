import OMAReductions.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1

-- Thue-type descent for X^2 + 2Y^2 keeping track of the root t of -2 modulo k.

theorem OMA.a270559_thue : ∀ (n : ℕ) (k t : ℤ), k.natAbs = n → 0 < k → k ∣ t^2 + 2 →
    ∃ a b : ℤ, k = a^2 + 2*b^2 ∧ k ∣ t*a + 2*b ∧ k ∣ a - t*b := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k t hkn hk hdiv
  by_cases h1 : k = 1
  · subst h1
    exact ⟨1, 0, by ring, one_dvd _, one_dvd _⟩
  have hk2 : 2 ≤ k := by omega
  have hex : ∃ s : ℤ, k ∣ t - s ∧ -k ≤ 2*s ∧ 2*s ≤ k := by
    have e0 := Int.emod_nonneg t (by omega : k ≠ 0)
    have e1 := Int.emod_lt_of_pos t hk
    have e2 : t % k = t - k * (t / k) := Int.emod_def t k
    rcases le_or_gt (2 * (t % k)) k with h | h
    · exact ⟨t % k, ⟨t / k, by rw [e2]; ring⟩, by omega, h⟩
    · exact ⟨t % k - k, ⟨t / k + 1, by rw [e2]; ring⟩, by omega, by omega⟩
  obtain ⟨s, hts, hs1, hs2⟩ := hex
  have hds : k ∣ s^2 + 2 := by
    have e : s^2 + 2 = (t^2 + 2) - (t - s)*(t + s) := by ring
    rw [e]
    exact dvd_sub hdiv (Dvd.dvd.mul_right hts _)
  obtain ⟨m, hm⟩ := hds
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    nlinarith [sq_nonneg s]
  have h4 : 4*s^2 ≤ k^2 := by nlinarith
  have hmk : m < k := by nlinarith
  have hlt : m.natAbs < n := by
    rw [← hkn]
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hm0.le hmk
  have hmdiv : m ∣ s^2 + 2 := ⟨k, by rw [hm]; ring⟩
  obtain ⟨a, b, hab, ⟨c, hc⟩, ⟨d, hd⟩⟩ := ih m.natAbs hlt m s rfl hm0 hmdiv
  refine ⟨c, d, ?_, ?_, ?_⟩
  · have this : (m*c)^2 + 2*(m*d)^2 = (s^2+2)*(a^2+2*b^2) := by
      rw [← hc, ← hd]; ring
    have e : m^2 * (c^2 + 2*d^2) = m^2 * k := by
      linear_combination this + (-(s^2+2)) * hab + m * hm
    exact (mul_left_cancel₀ (pow_ne_zero 2 hm0.ne') e).symm
  · have e : m * (s*c + 2*d) = m * (a*k) := by
      linear_combination (-s) * hc + (-2) * hd + a * hm
    have e2 : s*c + 2*d = a*k := mul_left_cancel₀ hm0.ne' e
    have e3 : t*c + 2*d = (s*c + 2*d) + (t - s)*c := by ring
    rw [e3, e2]
    exact dvd_add (dvd_mul_left k a) (Dvd.dvd.mul_right hts c)
  · have e : m * (c - s*d) = m * (b*k) := by
      linear_combination (-1) * hc + s * hd + b * hm
    have e2 : c - s*d = b*k := mul_left_cancel₀ hm0.ne' e
    have e3 : c - t*d = (c - s*d) - (t - s)*d := by ring
    rw [e3, e2]
    exact dvd_sub (dvd_mul_left k b) (Dvd.dvd.mul_right hts d)

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k t hk hd
  obtain ⟨a, b, h1, h2, -⟩ := OMA.a270559_thue _ k t rfl hk hd
  exact ⟨a, b, h1, Or.inr h2⟩
