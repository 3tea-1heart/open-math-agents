import OMAReductions.R_mo_269278_R1_H2_R1

open OMA.S_mo_269278

private lemma no_nat_sq_eq_two_sq : ∀ b : ℕ, 0 < b → ∀ a : ℕ, a ^ 2 ≠ 2 * b ^ 2 := by
  intro b
  induction' b using Nat.strong_induction_on with b ih
  intro hb a hsq
  have ha_ev : Even a := by
    rcases Nat.even_or_odd a with hev | ⟨k, rfl⟩
    · exact hev
    · have : (2 * k + 1) ^ 2 % 2 = 1 := by ring_nf; omega
      omega
  rcases ha_ev with ⟨k, rfl⟩
  have hbk : b ^ 2 = 2 * (k ^ 2) := by ring_nf at hsq ⊢; omega
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    subst hk_z
    nlinarith
  have hkb : k < b := by nlinarith
  exact ih k hkb hk_pos b hbk

private lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have heq : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
    have h1 : q * q.den = q.num := Rat.mul_den_eq_num q
    calc (q.num : ℚ) ^ 2 = (q * q.den) ^ 2 := by rw [h1]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = 2 * (q.den : ℚ) ^ 2 := by rw [hq]
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast heq
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have habs := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  exact no_nat_sq_eq_two_sq q.den q.den_pos q.num.natAbs hnat

theorem OMA.solution : OMA.R_mo_269278_R1_H2_R1.H1 := by
  refine ⟨fun x hx => ?_, fun a b c ha hlt hev hod heq => ?_⟩
  · unfold area
    have hx2_gt1 : (1 : ℚ) < x ^ 2 := by nlinarith
    have hden_pos : (0 : ℚ) < (x ^ 2 + 1) ^ 2 := by positivity
    have hpos : (0 : ℚ) < 2 * x * (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 :=
      div_pos (by nlinarith) hden_pos
    have hpoly_ne : x ^ 2 - 2 * x - 1 ≠ 0 := by
      intro hz
      have hsq : (x - 1) ^ 2 = 2 := by linear_combination hz
      exact rat_sq_ne_two (x - 1) hsq
    have hpoly_pos : (0 : ℚ) < (x ^ 2 - 2 * x - 1) ^ 2 := sq_pos_of_ne_zero hpoly_ne
    have hlt1 : 2 * (2 * x * (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) < 1 := by
      rw [mul_div_assoc', div_lt_one hden_pos]
      nlinarith
    exact ⟨hpos, hlt1⟩
  · obtain ⟨k, rfl⟩ := hev
    have ha2 : 2 ≤ k + k := by omega
    have hc3 : 3 ≤ c := by
      obtain ⟨m, rfl⟩ := hod
      by_contra hlt3
      have hm0 : m = 0 := by omega
      subst hm0
      omega
    have hb0 : 0 < b := by
      by_contra h0
      have hb_eq : b = 0 := by omega
      rw [hb_eq] at heq
      have hsq : (k + k) ^ 2 = (c ^ 2) ^ 2 := by linarith
      nlinarith
    have hodd_c4 : Odd (c ^ 4) := hod.pow
    have hodd_b : Odd b := by
      rcases Nat.even_or_odd b with ⟨r, rfl⟩ | hb_od
      · exfalso
        obtain ⟨t, ht⟩ := hodd_c4
        have hsum : (k + k) ^ 2 + (r + r) ^ 2 = 2 * (2 * k ^ 2 + 2 * r ^ 2) := by ring
        omega
      · exact hb_od
    exact ⟨ha2, hb0, hodd_b, hc3⟩
