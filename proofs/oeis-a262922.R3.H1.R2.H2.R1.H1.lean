import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1

-- Credit: @cubeysoft
-- The parity observation at multiples of four is adapted from @Deathtr0yer.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H1.R2.H2.R1.H1.R1.lean
open OMA.S_oeis_a262922

private lemma oddInput {x n : ℕ} (he : n % 2 = 0) (hg : x.gcd n = 1) : x % 2 = 1 := by
  by_contra hh
  have h : 2 ∣ x.gcd n := Nat.dvd_gcd (by omega) (by omega)
  omega

private lemma chooseBlock (M B : ℕ) :
    ∃ k p c : ℕ, 0 < k ∧ B < p ∧ Nat.Prime p ∧
      1 ≤ c ∧ c ≤ 3 ∧ M + 3*k + 4 = c*p := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (M+B+10)
  have hn : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime pp).mp h with h | h <;> omega
  have ex : ∃ t, 0 < t ∧ t ≤ 3 ∧ (t*p) % 3 = (M+4) % 3 := by
    by_cases h : p % 3 = (M+4) % 3
    · exact ⟨1, by decide, by decide, by simpa using h⟩
    by_cases h' : (2*p) % 3 = (M+4) % 3
    · exact ⟨2, by decide, by decide, h'⟩
    exact ⟨3, by decide, by decide, by omega⟩
  obtain ⟨c,hc,hc',ht⟩ := ex
  have hl : p ≤ c*p := by simpa using Nat.mul_le_mul_right p hc
  exact ⟨(c*p-(M+4))/3,p,c,by omega,by omega,pp,hc,hc',by omega⟩

private lemma conflict (M R : ℕ) (Y D : ℕ → ℕ)
    (drop : ∀ k, Y k ≤ Y (k+1) + 2)
    (step : ∀ k, D k * Y (k+1) = Y k + 2*(M+3*k) + 5 + 2*R)
    (dv : ∀ k, D k ∣ M+3*k+4)
    (le : ∀ k, D k ≤ Y k + 2*R)
    (cap : ∀ k, (M+3*k)%4 = 0 → 4 ≤ D k) : False := by
  have bound (k : ℕ) : 3*Y k ≤ 2*(M+3*k) + 2*R + 50 := by
    let t := (M+3*k)%4
    have ht : t ≤ 3 := by unfold t; omega
    have hm : (M+3*(k+t))%4 = 0 := by unfold t; omega
    have hd : Y k ≤ Y (k+t) + 2*t := by
      have aux (i : ℕ) : Y k ≤ Y (k+i) + 2*i := by
        induction i with
        | zero => simp
        | succ i ih =>
          have h := drop (k+i)
          rw [← Nat.add_assoc k i 1]
          omega
      exact aux t
    have h := Nat.mul_le_mul_right (Y (k+t+1)) (cap _ hm)
    rw [step] at h
    have := drop (k+t)
    omega
  let C := 2*R+60
  obtain ⟨k,p,c,hk,hp,pp,hc,hc',eq⟩ := chooseBlock M ((C+2+2*R)*C+2*R+100)
  have hp1 : p ≤ M+3*k+4 := by rw [eq]; simpa using Nat.mul_le_mul_right p hc
  have hp2 : M+3*k+4 ≤ 3*p := by rw [eq]; exact Nat.mul_le_mul_right p hc'
  have big (j : ℕ) (hj : k ≤ j) : C < Y j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    by_contra! h
    change Y (i+1) ≤ C at h
    have h1 := drop i
    have h2 := le i
    have h3 := Nat.mul_le_mul (show D i ≤ C+2+2*R by omega) h
    rw [step] at h3
    omega
  have hd := dv k
  rw [eq] at hd
  by_cases h : p ∣ D k
  · have hpos : 0 < D k := Nat.pos_of_dvd_of_pos hd (by omega)
    have hy := big (k+1) (by omega)
    have h8 : 10 ≤ Y (k+1) := by unfold C at hy; omega
    have h9 := Nat.mul_le_mul (Nat.le_of_dvd hpos h) h8
    rw [step] at h9
    have h10 := bound k
    omega
  · have hcD : D k ∣ c := (pp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd
    have hu := Nat.mul_le_mul_right (Y (k+1)) ((Nat.le_of_dvd hc hcD).trans hc')
    rw [step] at hu
    have hb := bound (k+1)
    have hh := big k le_rfl
    unfold C at hh
    omega

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H2_R1.H1 := by
  rintro R u M hr he _ ⟨_,pat⟩
  have re := Nat.even_iff.mp he
  let m := fun k : ℕ => M+3*k
  let Y := fun k => sequence R u (m k)
  let D := fun k => Nat.gcd (sequence R u (m k+2)) (m k+4)
  have shift (k : ℕ) : m (k+1) = m k + 3 := by dsimp [m]; omega
  have add (k : ℕ) : sequence R u (m k+1) = Y k + (m k+2) + R := by
    rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos (show (sequence R u (m k)).gcd (m k+2) = 1 from (pat k).1.1)]
  have pair (k : ℕ) : sequence R u (m k+2) = Y k + 2*m k + 5 + 2*R := by
    rw [show m k+2 = (m k+1)+1 by omega, OMA.S_oeis_a262922.sequence.eq_2,
        if_pos (show (sequence R u (m k+1)).gcd (m k+1+2) = 1 from (pat k).2.1.1),
        add k]
    omega
  have parity (k : ℕ) : (Y k + m k)%2 = 1 := by
    by_cases ev : m k%2 = 0
    · have := oddInput (x := Y k) (n := m k+2) (by omega) (pat k).1.1
      omega
    · have hh := oddInput (x := sequence R u (m k+1)) (n := m k+3) (by omega) (pat k).2.1.1
      rw [add] at hh
      omega
  have dv (k : ℕ) : D k ∣ m k+4 := Nat.gcd_dvd_right _ _
  have dl (k : ℕ) : D k ∣ sequence R u (m k+2) := Nat.gcd_dvd_left _ _
  have step (k : ℕ) : D k * Y (k+1) = Y k + 2*m k + 5 + 2*R := by
    have eq : Y (k+1) = if D k = 1 then sequence R u (m k+2) + (m k+4) + R
                            else sequence R u (m k+2) / D k := by
      unfold Y
      rw [shift, show m k+3 = m k+2+1 by omega, OMA.S_oeis_a262922.sequence.eq_2]
    split at eq
    · rename_i hD
      have hm : m k%2 = 1 := by
        have hp := parity k
        by_contra h
        have hd : 2 ∣ D k := Nat.dvd_gcd (by rw [pair]; omega) (by omega)
        omega
      have h := parity (k+1)
      rw [shift] at h
      rw [pair] at eq
      have := parity k
      omega
    · rw [eq, Nat.mul_div_cancel' (dl k), pair]
  apply conflict M R Y D _ step dv
  · intro k
    have h := dl k
    rw [pair] at h
    have hh := Nat.dvd_sub h (dvd_mul_of_dvd_right (dv k) 2)
    have hpos : 0 < Y k + 2*m k + 5 + 2*R - 2*(m k+4) := by omega
    exact (Nat.le_of_dvd hpos hh).trans (by omega)
  · intro k hm
    change m k % 4 = 0 at hm
    have h := parity (k+1)
    rw [shift] at h
    have hp := parity k
    have h1 : 2 ∣ D k := Nat.dvd_gcd (by rw [pair]; omega) (by omega)
    have h2 : 2 ∣ Y (k+1) := by omega
    have h4 : 4 ∣ D k := by
      refine Nat.dvd_gcd ?_ (by omega)
      rw [pair, ← step]
      exact Nat.mul_dvd_mul h1 h2
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h4
  · intro k
    have hg : sequence R u (m k+1) < sequence R u (m k+4) := (pat k).1.2
    rw [add, show m k+4 = m (k+1)+1 by rw [shift], add, shift] at hg
    omega
