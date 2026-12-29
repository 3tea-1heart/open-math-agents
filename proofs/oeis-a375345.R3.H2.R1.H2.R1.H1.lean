import OMAReductions.R_oeis_a375345_R3_H2_R1_H2_R1

/-!
Parity fixes the one allowed initial offset. The finite checks use
ordinary natural remainders, with no assumption about primality of the
seed or of the intermediate values.
-/
private def climb (k c : ℕ) : ℕ → ℕ
  | 0 => 2*k+c
  | i+1 => let z := climb k c i; z + Nat.gcd z (k-i)

private def endValue (k c : ℕ) : ℕ := climb k c k

private theorem fold (k c i : ℕ) :
    (List.range i).foldl (fun z j => z + Nat.gcd z (k-j)) (2*k+c) = climb k c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.foldl_append,ih,climb]
    rfl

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


private def check (k : ℕ) : Bool :=
  let x := endValue k (1 + k%2)
  decide (1 < x) && decide (x < 44^2) && Nat.gcd x (Nat.factorial 43) == 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch301 : ∀ j : Fin 25, check (301+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch326 : ∀ j : Fin 25, check (326+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch351 : ∀ j : Fin 25, check (351+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch376 : ∀ j : Fin 25, check (376+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch401 : ∀ j : Fin 25, check (401+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch426 : ∀ j : Fin 25, check (426+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch451 : ∀ j : Fin 25, check (451+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch476 : ∀ j : Fin 25, check (476+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch501 : ∀ j : Fin 25, check (501+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch526 : ∀ j : Fin 25, check (526+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch551 : ∀ j : Fin 25, check (551+j.val) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem batch576 : ∀ j : Fin 25, check (576+j.val) = true := by
  decide +kernel

private theorem allOk (k : ℕ) (lo : 300 < k) (hi : k ≤ 600) : check k = true := by
  by_cases h301 : k < 326
  · have z : check (301+(k-301)) = true := batch301 ⟨k-301,by omega⟩
    rwa [show 301+(k-301)=k by omega] at z
  by_cases h326 : k < 351
  · have z : check (326+(k-326)) = true := batch326 ⟨k-326,by omega⟩
    rwa [show 326+(k-326)=k by omega] at z
  by_cases h351 : k < 376
  · have z : check (351+(k-351)) = true := batch351 ⟨k-351,by omega⟩
    rwa [show 351+(k-351)=k by omega] at z
  by_cases h376 : k < 401
  · have z : check (376+(k-376)) = true := batch376 ⟨k-376,by omega⟩
    rwa [show 376+(k-376)=k by omega] at z
  by_cases h401 : k < 426
  · have z : check (401+(k-401)) = true := batch401 ⟨k-401,by omega⟩
    rwa [show 401+(k-401)=k by omega] at z
  by_cases h426 : k < 451
  · have z : check (426+(k-426)) = true := batch426 ⟨k-426,by omega⟩
    rwa [show 426+(k-426)=k by omega] at z
  by_cases h451 : k < 476
  · have z : check (451+(k-451)) = true := batch451 ⟨k-451,by omega⟩
    rwa [show 451+(k-451)=k by omega] at z
  by_cases h476 : k < 501
  · have z : check (476+(k-476)) = true := batch476 ⟨k-476,by omega⟩
    rwa [show 476+(k-476)=k by omega] at z
  by_cases h501 : k < 526
  · have z : check (501+(k-501)) = true := batch501 ⟨k-501,by omega⟩
    rwa [show 501+(k-501)=k by omega] at z
  by_cases h526 : k < 551
  · have z : check (526+(k-526)) = true := batch526 ⟨k-526,by omega⟩
    rwa [show 526+(k-526)=k by omega] at z
  by_cases h551 : k < 576
  · have z : check (551+(k-551)) = true := batch551 ⟨k-551,by omega⟩
    rwa [show 551+(k-551)=k by omega] at z
  by_cases h576 : k < 601
  · have z : check (576+(k-576)) = true := batch576 ⟨k-576,by omega⟩
    rwa [show 576+(k-576)=k by omega] at z
  omega

theorem OMA.solution : OMA.R_oeis_a375345_R3_H2_R1_H2_R1.H1 := by
  rintro k c lo hi _ h ⟨j,hj⟩
  have e : c = 1 + k%2 := by omega
  rw [fold,e]
  have good := allOk k lo hi
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
  exact byFactorial (k:=43) good.1.1 good.1.2 good.2
