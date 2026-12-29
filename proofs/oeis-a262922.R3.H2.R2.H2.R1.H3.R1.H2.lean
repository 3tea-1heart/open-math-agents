import OMAReductions.R_oeis_a262922_R3_H2_R2_H2_R1_H3_R1

-- Credit: @cubeysoft
open OMA.S_oeis_a262922

/-- At modulus 2p the quotient is too large to allow a factor p.
The ensuing lower bound then persists and precludes every larger even divisor. -/
private theorem stabilize (M R : ℕ) (Y D : ℕ → ℕ)
    (step : ∀ k ≥ M, D k * Y (k+1) = Y k + 3*(4*k+4) + 3*R)
    (near : ∀ k ≥ M, Y k ≤ Y (k+1)+7)
    (evenD : ∀ k ≥ M, 2 ∣ D k)
    (pos : ∀ k, 0 < D k)
    (dvd : ∀ k, D k ∣ 4*k+6)
    (small : ∀ k ≥ M, D k ≤ Y k + 3*R) :
    ∃ K ≥ M, ∀ j ≥ K, D j = 2 := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (2*M + 100*R + 1000)
  have odd : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime pp).mp h with h | h <;> omega
  let k := (p-3)/2
  have hk : M ≤ k := by dsimp [k]; omega
  have ep : 4*k+6 = 2*p := by dsimp [k]; omega
  have eq := step k hk
  have nd := near k hk
  have ed := evenD k hk
  have pd := pos k
  have low : 10 ≤ Y (k+1) := by
    by_contra! h
    have hs := small k hk
    have hh := Nat.mul_le_mul (show D k ≤ 17+3*R by omega) (show Y (k+1) ≤ 10 by omega)
    rw [eq] at hh
    omega
  have hnp : ¬ p ∣ D k := by
    intro hpD
    have hh := Nat.mul_le_mul (show p-1 ≤ D k-1 by have := Nat.le_of_dvd pd hpD; omega) low
    rw [Nat.sub_mul (D k), eq, one_mul] at hh
    omega
  have d2 : D k = 2 := by
    have hd : D k ∣ 2*p := ep ▸ dvd k
    have ht := (pp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_right hd
    have := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  refine ⟨k+1, by omega, ?_⟩
  intro j hj
  have inv (i : ℕ) (hi : k+1 ≤ i) : 4*i+4+R+15 ≤ Y i := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [d2] at eq
      omega
    | succ i hi ih =>
      have h := step i (by omega)
      have de := evenD i (by omega)
      have dp := pos i
      have hn := near i (by omega)
      have h2 : D i = 2 := by
        by_contra hne
        have hh := Nat.mul_le_mul_right (Y (i+1)) (show 4 ≤ D i by omega)
        rw [h] at hh
        omega
      rw [h2] at h
      omega
  have hi := inv j hj
  have h := step j (by omega)
  have de := evenD j (by omega)
  have dp := pos j
  have hn := near j (by omega)
  by_contra hne
  have hh := Nat.mul_le_mul_right (Y (j+1)) (show 4 ≤ D j by omega)
  rw [h] at hh
  omega

private lemma addAt {R u i : ℕ} (h : (sequence R u i).gcd (i+2) = 1) :
    sequence R u (i+1) = sequence R u i + (i+2) + R := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h]

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H2_R1_H3_R1.H2 := by
  intro R u N M hr _ hnm _ even odd inf
  let Y := fun k => sequence R u (4*k+1)
  let D := fun k => (sequence R u (4*k+4)).gcd (4*k+6)
  have dv (k : ℕ) : D k ∣ 4*k+6 := Nat.gcd_dvd_right _ _
  have pos (k : ℕ) : 0 < D k := Nat.gcd_pos_of_pos_right _ (by omega)
  have first (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+2) = Y k + (4*k+3) + R := by
    have h := odd (2*k) (by omega)
    rw [show 2*(2*k) = 4*k by omega] at h
    exact addAt (i:=4*k+1) h
  have second (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+3) = Y k + 2*(4*k+4) + 2*R - 1 := by
    have h := addAt (R:=R) (u:=u) (i:=4*k+2) (even k (by omega)).2.1
    have e := first k hk
    rw [show 4*k+2+1=4*k+3 by omega] at h
    omega
  have third (k : ℕ) (hk : M ≤ k) :
      sequence R u (4*k+4) = Y k + 3*(4*k+4) + 3*R := by
    have h := odd (2*k+1) (by omega)
    rw [show 2*(2*k+1)+1=4*k+3 by omega,show 2*(2*k+1)+3=4*k+3+2 by omega] at h
    have b := addAt (R:=R) (u:=u) (i:=4*k+3) h
    rw [show 4*k+3+1=4*k+4 by omega, second k hk] at b
    omega
  have ed (k : ℕ) (hk : M ≤ k) : 2 ∣ D k := by
    have hg := (even k (by omega)).2.1
    have ho : ¬ 2 ∣ sequence R u (4*k+2) := by
      intro hh
      have h2 := Nat.dvd_gcd hh (show 2 ∣ 4*k+4 by omega)
      omega
    have := first k hk
    exact Nat.dvd_gcd (by rw [third k hk]; omega) (by omega)
  have step (k : ℕ) (hk : M ≤ k) : D k * Y (k+1) = Y k + 3*(4*k+4) + 3*R := by
    have he := ed k hk
    have hn : (sequence R u (4*k+4)).gcd (4*k+4+2) ≠ 1 :=
      show D k ≠ 1 by omega
    unfold Y
    rw [show 4*(k+1)+1 = 4*k+4+1 by omega, OMA.S_oeis_a262922.sequence.eq_2, if_neg hn]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).trans (third k hk)
  have near (k : ℕ) (hk : M ≤ k) : Y k ≤ Y (k+1)+7 := by
    have h := (even k (by omega)).2.2
    rw [show 4*k+7=4*(k+1)+3 by omega, second k hk, second (k+1) (by omega)] at h
    omega
  have small (k : ℕ) (hk : M ≤ k) : D k ≤ Y k+3*R := by
    have hd : D k ∣ sequence R u (4*k+4) := Nat.gcd_dvd_left _ _
    rw [third k hk] at hd
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_right (dv k) 3)
    exact (Nat.le_of_dvd (by omega) hh).trans (by omega)
  obtain ⟨K,hK,he⟩ := stabilize M R Y D step near ed pos dv small
  obtain ⟨j,hj,hg⟩ := inf (K+1) (by omega)
  have h := he (j-1) (by omega)
  unfold D at h
  rw [show 4*(j-1)+4=4*j by omega, show 4*(j-1)+6=4*j+2 by omega] at h
  omega
