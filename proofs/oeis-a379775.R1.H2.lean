import OMAReductions.R_oeis_a379775_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A379775

open OMA.S_oeis_a379775

private theorem prime_step (S : Finset ℕ) {x : ℕ} (hx : x.Prime) :
    (OMA.S_oeis_a379775.next S x).Prime ∧ OMA.S_oeis_a379775.next S x ∉ S := by
  let b := 2 * x - 2
  let P := ∏ p ∈ S.filter Odd, p
  let m := (b + 1) * P
  have hb : 0 < b := by have := hx.one_lt; unfold b; omega
  have co : Nat.Coprime 2 m := by
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.mpr ⟨x - 1, by unfold b at *; omega⟩
    · exact Nat.coprime_prod_right_iff.mpr fun _ h => (Finset.mem_filter.mp h).2.coprime_two_left
  have pm : 0 < m := by obtain ⟨z, hz⟩ := co.odd_of_left; omega
  let k := Nat.totient m
  have big : 1 < 2^k := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr pm).ne'
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' big.le).mp (Nat.ModEq.pow_totient co).symm
  have pt : 0 < m * t := by omega
  have pp : 0 < P := Nat.pos_of_mul_pos_left (show 0 < (b+1)*P from pm)
  have pos : 0 < b * P * t := Nat.mul_pos (Nat.mul_pos hb pp) (Nat.pos_of_mul_pos_left pt)
  obtain ⟨q, hq, d⟩ := Nat.exists_prime_and_dvd (show b * P * t + 1 ≠ 1 by omega)
  let ok := fun j p : ℕ => p.Prime ∧ p ∣ 2 ^ j * b + 1 ∧ p ∉ S
  have h : {j | ∃ p, ok j p}.Nonempty := by
    refine ⟨k, q, hq, ?_, fun mem => hq.not_dvd_one ?_⟩
    · rw [show 2^k = 1 + m*t by omega, show (1 + m*t)*b+1 = (b+1)*(b*P*t+1) by unfold m; ring]
      exact dvd_mul_of_dvd_right d _
    · refine (Nat.dvd_add_iff_right ?_).mpr d
      apply dvd_mul_of_dvd_left
      rcases hq.eq_two_or_odd with rfl | odd
      · exact dvd_mul_of_dvd_left (by unfold b; omega) _
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
          ⟨mem, Nat.odd_iff.mpr odd⟩)) _
  have h' : {p | ok (sInf {j | ∃ p, ok j p}) p}.Nonempty := Nat.sInf_mem h
  exact ⟨(Nat.sInf_mem h').1, (Nat.sInf_mem h').2.2⟩

theorem OMA.solution : OMA.R_oeis_a379775_R1.H2 := by
  let f := fun k => (terms k).getLastD 0
  have inv (n : ℕ) : (f n).Prime ∧ (∀ i ≤ n, f i ∈ terms n) ∧ ∀ i < n, f i ≠ f n := by
    induction n with
    | zero =>
      refine ⟨Nat.prime_two, ?_, by simp⟩
      intro i hi
      simp [show i = 0 by omega, f, terms]
    | succ n ih =>
      let z := OMA.S_oeis_a379775.next (terms n).toFinset (f n)
      have hz : f (n+1) = z := by
        have last (l : List ℕ) (y : ℕ) : (l ++ [y]).getLastD 0 = y := by
          cases l <;> simp [List.getLastD]
        unfold f
        rw [terms, last]
      have h := prime_step (terms n).toFinset ih.1
      rw [hz]
      refine ⟨h.1, ?_, ?_⟩
      · intro i hi
        rw [terms]
        rcases Nat.eq_or_lt_of_le hi with rfl | lt
        · rw [hz]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (ih.2.1 i (by omega))
      · intro i hi eq
        apply h.2
        exact List.mem_toFinset.mpr (eq ▸ ih.2.1 i (by omega) : z ∈ terms n)
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy (i - 1) (j - 1) with h | h | h
  · exact ((inv _).2.2 _ h eq).elim
  · omega
  · exact ((inv _).2.2 _ h eq.symm).elim
