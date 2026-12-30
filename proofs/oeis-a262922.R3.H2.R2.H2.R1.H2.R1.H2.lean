import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1

-- Credit: @cubeysoft
open OMA.S_oeis_a262922

/-- At modulus 4p the quotient is too large to allow a factor p.
The ensuing lower bound then persists and precludes every larger even divisor. -/
private theorem stabilize (M R : ℕ) (Y D : ℕ → ℕ)
    (step : ∀ k ≥ M, D k * Y (k+1) = Y k + 3*(4*k+6) + 3*R)
    (near : ∀ k ≥ M, Y k ≤ Y (k+1)+7)
    (evenD : ∀ k ≥ M, 2 ∣ D k)
    (pos : ∀ k, 0 < D k)
    (dvd : ∀ k, D k ∣ 4*k+8)
    (small : ∀ k ≥ M, D k ≤ Y k + 3*R) :
    ∃ K ≥ M, ∀ j ≥ K, D j = 2 := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (2*M + 100*R + 1000)
  have odd : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime pp).mp h with h | h <;> omega
  let k := p-2
  have hk : M ≤ k := by dsimp [k]; omega
  have ep : 4*k+8 = 4*p := by dsimp [k]; omega
  have eq := step k hk
  have nd := near k hk
  have ed := evenD k hk
  have pd := pos k
  have low : 20 ≤ Y (k+1) := by
    by_contra! h
    have hs := small k hk
    have hh := Nat.mul_le_mul (show D k ≤ 27+3*R by omega) (show Y (k+1) ≤ 20 by omega)
    rw [eq] at hh
    omega
  have hnp : ¬ p ∣ D k := by
    intro hpD
    have hh := Nat.mul_le_mul (show p-1 ≤ D k-1 by have := Nat.le_of_dvd pd hpD; omega) low
    rw [Nat.sub_mul (D k), eq, one_mul] at hh
    omega
  have d4 : D k ≤ 4 := by
    have hd : D k ∣ 4*p := ep ▸ dvd k
    exact Nat.le_of_dvd (by decide) ((pp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_right hd)
  have push (i : ℕ) (hi : k ≤ i) (hi4 : D i ≤ 4) : D (i+1) ≤ 4 := by
    have h := Nat.mul_le_mul_right (Y (i+1)) hi4
    rw [step i (by omega)] at h
    have hn := near (i+1) (by omega)
    have he := evenD (i+1) (by omega)
    by_contra! hne
    have hh := Nat.mul_le_mul_right (Y (i+1+1)) (show 6 ≤ D (i+1) by omega)
    rw [step (i+1) (by omega)] at hh
    omega
  have cap (i : ℕ) (hi : k ≤ i) : D i ≤ 4 := by
    induction i, hi using Nat.le_induction with
    | base => exact d4
    | succ i hi ih => exact push i hi ih
  have ex : ∃ i ≥ k, D i = 2 := by
    by_contra! h
    let E (i : ℕ) : ℤ := 3*(Y i : ℤ) - 3*(4*(i : ℤ)+6) - 3*(R : ℤ) + 16
    have decay (i : ℕ) (hi : k ≤ i) : (E (i+1)).natAbs < (E i).natAbs := by
      have hh := step i (by omega)
      have he := evenD i (by omega)
      have hd := cap i hi
      have hn := h i hi
      have hp' := pos i
      rw [show D i = 4 by omega] at hh
      unfold E
      omega
    have aux (n : ℕ) : (E (k+n)).natAbs + n ≤ (E k).natAbs := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := decay (k+n) (by omega)
        rw [← Nat.add_assoc k n 1]
        omega
    have := aux ((E k).natAbs+1)
    omega
  obtain ⟨j,hj,h2⟩ := ex
  have keep (i : ℕ) (hi : k ≤ i) (hi2 : D i = 2) : D (i+1) = 2 := by
    have h := step i (by omega)
    rw [hi2] at h
    have hn := near (i+1) (by omega)
    have he := evenD (i+1) (by omega)
    have hd := pos (i+1)
    by_contra hne
    have hh := Nat.mul_le_mul_right (Y (i+1+1)) (show 4 ≤ D (i+1) by omega)
    rw [step (i+1) (by omega)] at hh
    omega
  refine ⟨j, by omega, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact h2
  | succ i hi ih => exact keep i (by omega) ih

private lemma addAt {R u i : ℕ} (h : (sequence R u i).gcd (i+2) = 1) :
    sequence R u (i+1) = sequence R u i + (i+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H2_R1.H2 := by
  intro R u N M hr _ hnm _ even odd inf
  let Y := fun k => sequence R u (4*k+3)
  let D := fun k => (sequence R u (4*k+6)).gcd (4*k+8)
  have dv (k : ℕ) : D k ∣ 4*k+8 := Nat.gcd_dvd_right _ _
  have pos (k : ℕ) : 0 < D k := Nat.gcd_pos_of_pos_right _ (by omega)
  have first (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+4) = Y k + (4*k+5) + R := by
    have h := odd (2*k+1) (by omega)
    rw [show 2*(2*k+1)+1=4*k+3 by omega,show 2*(2*k+1)+3=4*k+3+2 by omega] at h
    exact addAt (i:=4*k+3) h
  have good (k : ℕ) (hk : M ≤ k) :
      (sequence R u (4*k+4)).gcd (4*k+6) = 1 ∧ sequence R u (4*k+5) < sequence R u (4*k+9) := by
    have h := (even (k+1) (by omega)).1
    rwa [show 4*(k+1)=4*k+4 by omega] at h
  have second (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+5) = Y k + 2*(4*k+6) + 2*R - 1 := by
    have h := addAt (R:=R) (u:=u) (i:=4*k+4) (good k hk).1
    have e := first k hk
    rw [show 4*k+4+1=4*k+5 by omega] at h
    omega
  have third (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+6) = Y k + 3*(4*k+6) + 3*R := by
    have h := odd (2*k+2) (by omega)
    rw [show 2*(2*k+2)+1=4*k+5 by omega,show 2*(2*k+2)+3=4*k+5+2 by omega] at h
    have b := addAt (R:=R) (u:=u) (i:=4*k+5) h
    rw [show 4*k+5+1=4*k+6 by omega, second k hk] at b
    omega
  have ed (k : ℕ) (hk : M ≤ k) : 2 ∣ D k := by
    have hg := (good k hk).1
    have ho : ¬ 2 ∣ sequence R u (4*k+4) := by
      intro hh
      have h2 := Nat.dvd_gcd hh (show 2 ∣ 4*k+6 by omega)
      omega
    have := first k hk
    exact Nat.dvd_gcd (by rw [third k hk]; omega) (by omega)
  have step (k : ℕ) (hk : M ≤ k) : D k * Y (k+1) = Y k + 3*(4*k+6) + 3*R := by
    have he := ed k hk
    have hn : (sequence R u (4*k+6)).gcd (4*k+6+2) ≠ 1 :=
      show D k ≠ 1 by omega
    unfold Y
    rw [show 4*(k+1)+3 = 4*k+6+1 by omega, OMA.S_oeis_a262922.sequence.eq_2, if_neg hn]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).trans (third k hk)
  have near (k : ℕ) (hk : M ≤ k) : Y k ≤ Y (k+1)+7 := by
    have h := (good k hk).2
    rw [show 4*k+9=4*(k+1)+5 by omega, second k hk, second (k+1) (by omega)] at h
    omega
  have small (k : ℕ) (hk : M ≤ k) : D k ≤ Y k+3*R := by
    have hd : D k ∣ sequence R u (4*k+6) := Nat.gcd_dvd_left _ _
    rw [third k hk] at hd
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right (dv k) 3)
    exact (Nat.le_of_dvd (by omega) hh).trans (by omega)
  obtain ⟨K,hK,he⟩ := stabilize M R Y D step near ed pos dv small
  obtain ⟨j,hj,hg⟩ := inf (K+1) (by omega)
  have h := he (j-1) (by omega)
  unfold D at h
  rw [show 4*(j-1)+6=4*j+2 by omega, show 4*(j-1)+8=4*j+4 by omega] at h
  omega
