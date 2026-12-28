import OMAReductions.R_oeis_a264752_R1
import Mathlib

private lemma pp {n d} (h : ¬OMA.S_oeis_a264752.IsGood n) (h1 : d ∣ n) (h2 : 1 < d)
    (h3 : d < n) : ∃ m e : ℕ, 2 ≤ e ∧ n = m ^ e := by
  by_contra c
  exact h ⟨h2.trans h3, Nat.not_prime_of_dvd_of_lt h1 h2 h3, c⟩

theorem OMA.solution : OMA.R_oeis_a264752_R1.H1 := by
  intro s hs h0 h1 h2
  rcases Nat.even_or_odd s with se | so
  · have key : ∀ n, 11 ≤ n → Even n → ¬S_oeis_a264752.IsGood n → 4 ∣ n := fun n hn he h => by
      obtain ⟨m, e, c, rfl⟩ := pp h he.two_dvd one_lt_two (by omega)
      exact (pow_dvd_pow_of_dvd (Nat.even_pow.mp he).1.two_dvd 2).trans (pow_dvd_pow m c)
    have := key s hs se h0
    have := key (s + 2) (by omega) (se.add even_two) h2
    omega
  · have se : Even (s + 1) := so.add_one
    obtain ⟨m, a, ha, hm⟩ := pp h1 se.two_dvd one_lt_two (by omega)
    have me : Even m := (Nat.even_pow.mp (hm ▸ se)).1
    have m2 : 2 ≤ m := (Nat.one_lt_pow_iff (by omega : a ≠ 0)).mp (by omega)
    have ao : Odd a := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨b, rfl⟩
      obtain ⟨p, hp⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero b (by omega : m ≠ 0))
      rw [pow_add, hp] at hm
      have po : Odd p := by simpa [hp, Nat.even_add_one] using me.pow_of_ne_zero (n := b) (by omega)
      have e : p * (p + 2) = s := by linarith
      have : 1 < p := by nlinarith
      obtain ⟨y, c, hc, rfl⟩ := pp h0 ⟨_, e.symm⟩ this (by nlinarith)
      have cp := Nat.coprime_self_add_right.mpr po.coprime_two_right
      obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp) e
      obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cp.symm)
        ((mul_comm _ _).trans e)
      have c0 : c ≠ 0 := by omega
      have uo : Odd u := (Nat.odd_pow_iff c0).mp (hu ▸ po)
      have vo : Odd v := (Nat.odd_pow_iff c0).mp (hv ▸ po.add_even even_two)
      have : u < v := lt_of_pow_lt_pow_left' c (by omega)
      rw [Nat.odd_iff] at uo vo
      have := (pow_add_pow_le (Nat.zero_le u) (Nat.zero_le 2) c0).trans
        (Nat.pow_le_pow_left (show u + 2 ≤ v by omega) c)
      have := c.lt_two_pow_self
      omega
    have a3 : 3 ≤ a := by
      rcases ao with ⟨k, rfl⟩
      omega
    have : m < m ^ a := lt_self_pow₀ m2 (by omega)
    have pz := pp h2 (d := m + 1) (by
      simpa [← hm, add_assoc] using ao.nat_add_dvd_pow_add_pow m 1) (by omega) (by omega)
    have m4 : 4 ≤ m := by
      rcases m2.eq_or_lt with rfl | c
      · obtain ⟨z, d, hd, hz⟩ := pz
        have zo : Odd z := (Nat.odd_pow_iff (by omega)).mp (hz ▸ so.add_even even_two)
        obtain ⟨q, hq, q1, qa⟩ : ∃ q, Odd q ∧ 1 < q ∧ q ∣ 2 ^ a := by
          rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
          · obtain ⟨w, hw⟩ := zo.pow (n := k)
            rw [pow_mul', hw] at hz
            have e : 4 * (w * (w + 1)) = 2 ^ a := by linarith
            have : 2 ≤ w := by nlinarith
            rcases Nat.even_or_odd w with c | c
            · exact ⟨w + 1, c.add_one, by omega, e ▸ (dvd_mul_left _ _).mul_left _⟩
            · exact ⟨w, c, this, e ▸ (dvd_mul_right _ _).mul_left _⟩
          · refine ⟨∑ i ∈ .range (2 * k + 1), z ^ i, ?_, ?_, z - 1, ?_⟩
            · simp [Finset.odd_sum_iff_odd_card_odd, zo.pow]
            · exact (Finset.sum_le_sum fun i _ => Nat.one_le_pow i z zo.pos).trans_lt'
                (by simp; omega)
            · rw [geom_sum_mul_of_one_le zo.pos, ← hz]
              omega
        cases q1.ne' ((hq.coprime_two_right.pow_right a).eq_one_of_dvd qa)
      · rcases me with ⟨k, rfl⟩
        omega
    have d1 := Nat.sub_one_dvd_pow_sub_one m a
    rw [← hm] at d1
    exact ⟨m, a, m4, me, a3, ao, hm, pp h0 d1 (by omega) (by omega), pz⟩
