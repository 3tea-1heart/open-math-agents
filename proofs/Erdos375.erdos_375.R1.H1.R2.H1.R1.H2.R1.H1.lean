import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1

/-!
Overlapping intervals ending at certified primes cover every integer
in the band. The gap estimate only needs the next-prime condition
for its last implication.
-/
private theorem byFactorial {p k : ℕ} (lo : 1 < p) (hi : p < (k+1)^2)
    (good : Nat.gcd p k.factorial = 1) : p.Prime := by
  by_contra ne
  have a := Nat.minFac_sq_le_self (by omega : 0 < p) ne
  have b := Nat.minFac_prime (show p ≠ 1 by omega)
  have c : p.minFac ≤ k := by
    by_contra! h
    have z := Nat.mul_le_mul (show k+1 ≤ p.minFac by omega) (show k+1 ≤ p.minFac by omega)
    rw [sq] at a hi
    omega
  have e := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial b.pos c)
  rw [good, Nat.dvd_one] at e
  exact b.ne_one e


private def valid : ℕ → List ℕ → Bool
  | a, [] => decide (600 < a)
  | a, p::ps =>
    (decide (1 < p) && decide (p < 26^2) && (Nat.gcd p (Nat.factorial 25) == 1)) &&
    decide (p ≤ a+18) && valid p ps

private theorem cover (ps : List ℕ) (a : ℕ) (h : valid a ps = true) (x : ℕ)
    (lo : a ≤ x) (hi : x ≤ 600) : ∃ p, x < p ∧ p ≤ x+18 ∧ Nat.Prime p := by
  induction ps generalizing a with
  | nil =>
    simp only [valid,decide_eq_true_eq] at h
    omega
  | cons p ps ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨l,u⟩,g⟩,b⟩,rest⟩ := h
    by_cases e : x < p
    · exact ⟨p,e,by omega,byFactorial (k:=25) l u g⟩
    exact ih p rest (by omega)

private def ends : List ℕ := [317, 331, 349, 367, 383, 401, 419, 433, 449, 467, 479, 491, 509, 523, 541, 557, 571, 587, 601]
private theorem checked : valid 301 ends = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro p q lo hi _ _ _ _ _ gap
  obtain ⟨r,a,b,c⟩ := cover ends 301 checked p lo hi
  have low : 17 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  by_contra! h
  exact gap r a (by omega) c
