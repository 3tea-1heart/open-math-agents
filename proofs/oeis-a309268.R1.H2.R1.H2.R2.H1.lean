import OMAReductions.R_oeis_a309268_R1_H2_R1_H2_R2

-- Korselt's criterion (necessity): a Carmichael number is squarefree and q-1 divides m-1 for each prime q dividing m.

theorem OMA.a309268_korselt (m : ℕ) (hm : 1 < m ∧ ¬ m.Prime ∧ ∀ b : ℕ, Nat.Coprime b m → b ^ (m - 1) ≡ 1 [MOD m]) :
    Squarefree m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q-1 ∣ m-1 := by
  obtain ⟨hm1, -, hf⟩ := hm
  have sqf : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hqm : q ∣ m := dvd_trans (dvd_mul_right q q) hqq
    obtain ⟨r, hmr⟩ := hqm
    have hr : 0 < r := by rcases Nat.eq_zero_or_pos r with h | h <;> [simp [h] at hmr; exact h] <;> omega
    have hqr : q ∣ r := by
      rw [hmr] at hqq
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos hqq
    obtain ⟨s, hs⟩ := hqr
    have hmrr : r * r = m * s := by rw [hmr, hs]; ring
    have hcop : Nat.Coprime (1 + r) m := by
      have c1 : Nat.Coprime (1 + r) r := by
        rw [add_comm]; simp
      have c2 : Nat.Coprime (1 + r) (r * r) := Nat.Coprime.mul_right c1 c1
      exact Nat.Coprime.coprime_dvd_right ⟨s, hmrr⟩ c2
    have hb := hf (1 + r) hcop
    have binom : ∀ k : ℕ, ∃ c : ℕ, (1 + r) ^ k = 1 + k * r + r * r * c := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨c, hc⟩ := ih
        exact ⟨k + c + r * c, by rw [pow_succ, hc]; push_cast; ring⟩
    obtain ⟨c, hc⟩ := binom (m - 1)
    have e1 : (1 + (m - 1) * r) % m = 1 % m := by
      have := hb
      unfold Nat.ModEq at this
      rw [hc, show r * r * c = m * (s * c) by rw [hmrr]; ring, Nat.add_mul_mod_self_left] at this
      exact this
    have h3 : (m - 1) * r ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel' 1 (by rw [add_zero]; exact e1)
    have h4 := (Nat.modEq_zero_iff_dvd.1 h3)
    rw [hmr] at h4
    have h5 : q ∣ q * r - 1 := Nat.dvd_of_mul_dvd_mul_right hr h4
    have h6 : q ∣ q * r - (q * r - 1) := Nat.dvd_sub (dvd_mul_right q r) h5
    have h7 : q * r - (q * r - 1) = 1 := by
      have : 0 < q * r := by rw [← hmr]; omega
      omega
    rw [h7] at h6
    exact hq.one_lt.ne' (Nat.dvd_one.1 h6)
  refine ⟨sqf, ?_⟩
  intro q hq hqm
  have := Fact.mk hq
  obtain ⟨r, hmr⟩ := hqm
  have hqr : Nat.Coprime q r := by
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    obtain ⟨t, ht⟩ := h
    have : q * q ∣ m := ⟨t, by rw [hmr, ht]; ring⟩
    exact (Nat.squarefree_iff_prime_squarefree.1 sqf) q hq this
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hq]
  set a := (g : ZMod q).val with ha
  obtain ⟨b, hbq, hbr⟩ := Nat.chineseRemainder hqr a 1
  have hga : ((a : ℕ) : ZMod q) = (g : ZMod q) := ZMod.natCast_zmod_val _
  have hbg : ((b : ℕ) : ZMod q) = (g : ZMod q) := by
    rw [← hga]; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hbq
  have cq : Nat.Coprime b q := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    have : ((b : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [hbg] at this
    exact g.ne_zero this
  have cr : Nat.Coprime b r := by
    unfold Nat.Coprime
    rw [Nat.ModEq.gcd_eq hbr]
    simp
  have hcop : Nat.Coprime b m := by rw [hmr]; exact Nat.Coprime.mul_right cq cr
  have hb := hf b hcop
  rw [hmr] at hb
  have hbq' : b ^ (q * r - 1) ≡ 1 [MOD q] := Nat.ModEq.of_mul_right r hb
  have hz : ((b ^ (q * r - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 hbq'
  push_cast at hz
  rw [hbg] at hz
  have hu : g ^ (q * r - 1) = 1 := by
    ext
    push_cast
    exact hz
  rw [hmr, ← hord]
  exact orderOf_dvd_of_pow_eq_one hu

theorem OMA.solution : OMA.R_oeis_a309268_R1_H2_R1_H2_R2.H1 := by
  intro m hm
  exact OMA.a309268_korselt m hm
