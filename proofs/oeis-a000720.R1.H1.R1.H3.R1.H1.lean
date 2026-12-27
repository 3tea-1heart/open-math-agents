import OMAReductions.R_oeis_a000720_R1_H1_R1_H3_R1

-- Source: https://oeis.org/A000720
-- Credit: @PythonProgrammer77

-- The first feasible x is 424. All the possible intervals (y, x+y]
-- at this value fit inside the single interval (179576, 180200].
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma small_count : Nat.primeCounting 424 = 82 := by decide +kernel

-- Sieving by all primes through 53 leaves 81 candidates, which suffices.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma survivors :
    Nat.count (fun j => Nat.gcd (179577+j) (Nat.factorial 53) = 1) 624 = 81 := by
  decide +kernel

private lemma advance (a b : ℕ) (ha : 53 < a) :
    Nat.primeCounting (a+b) ≤ Nat.primeCounting a +
      Nat.count (fun j => Nat.gcd (a+1+j) (Nat.factorial 53) = 1) b := by
  change Nat.count Nat.Prime (a+b+1) ≤ Nat.count Nat.Prime (a+1) + _
  rw [show a+b+1 = a+1+b by omega, Nat.count_add]
  apply Nat.add_le_add_left
  apply Nat.count_mono_left
  intro j _ hp
  exact hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ a+1+j ≤ 53) (hp.dvd_factorial.mp hd))

private lemma short_interval (x y : ℕ) (hx : x ≤ 424) (hy : y ≤ x^2)
    (hl : 180000 < x+y) :
    Nat.primeCounting (x+y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  have he : x = 424 := by
    by_contra! hn
    have h := Nat.pow_le_pow_left (show x ≤ 423 by omega) 2
    omega
  subst x
  have hu := Nat.monotone_primeCounting (show 424 + y ≤ 180200 by omega)
  have hb := Nat.monotone_primeCounting (show 179576 ≤ y by omega)
  have step := advance 179576 624 (by decide)
  rw [show 179576 + 624 = 180200 from rfl, show 179576 + 1 = 179577 from rfl, survivors] at step
  rw [small_count]
  omega

theorem OMA.solution : OMA.R_oeis_a000720_R1_H1_R1_H3_R1.H1 := by
  exact fun x y hx _ _ hy hl _ _ _ _ _ => short_interval x y (by omega) hy hl
