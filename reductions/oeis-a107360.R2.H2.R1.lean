import OMAReductions.R_oeis_a107360_R2

-- Reduction oeis-a107360.R2.H2.R1 of step oeis-a107360.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a107360_R2_H2_R1

/-!
The New Mersenne conjecture above 127.

Both prime predicates separately force a prime exponent. For the quotient
by three, cancel three in the divisibility coming from an odd factor.

The range through 520 is certified here. For M = 2^p-1 prime, Fermat
forces 3^(2^p) to be 9 modulo M. The kernel checks that this fails at
every prime exponent from 128 through 520 by iterated modular squaring.
Among the four shapes the only such prime exponent is 257. There we
also exclude a prime W = (2^p+1)/3 using 3^(2^p+1) modulo W.

If 2p+1 is prime it divides one of 2^p-1 and 2^p+1, ruling out simultaneous
primality. A prime exponent of any listed shape already forces 2p+1 to
be composite by congruences modulo 3 and 5. In the two power-of-two
shapes we further force the inner exponent to be a power of two or a
prime, respectively.

The remaining implications pair the two primality tests on two families
of exponents and ask for the shape of any simultaneous hit.
-/

open OMA.S_oeis_a107360

private lemma odd_div (x : ℕ) {j : ℕ} (hj : Odd j) : x+1 ∣ x^j+1 := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show 2*k+2+1 = 2*k+1+2 by omega, pow_add]
    apply (Nat.dvd_add_iff_left (dvd_mul_left (x+1) x)).mpr
    rw [show x^(2*k+1) * x^2 + 1 + x*(x+1) = (x^(2*k+1)+1)*x^2 + (x+1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma w_exp {p : ℕ} (h : 127 < p) (ho : Odd p)
    (hw : ((2^p+1)/3).Prime) : p.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩
  intro a ha hap hd
  have ha3 := Nat.mul_div_cancel' (odd_div 2 (ho.of_dvd_nat hd))
  have hp3 := Nat.mul_div_cancel' (odd_div 2 ho)
  have d : 2^a+1 ∣ 2^p+1 := by
    obtain ⟨b, rfl⟩ := hd
    rw [pow_mul]
    exact odd_div _ (ho.of_dvd_nat (dvd_mul_left b a))
  have dd : (2^a+1)/3 ∣ (2^p+1)/3 := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by decide)
    rw [ha3, hp3]
    exact d
  have bot := Nat.pow_le_pow_right (show 0 < 2 by decide) ha
  have top := Nat.pow_lt_pow_right (show 1 < 2 by decide) hap
  have := (Nat.dvd_prime hw).mp dd
  omega

private lemma flt {q : ℕ} (h : q.Prime) (a : ℕ) : a^q ≡ a [MOD q] := by
  let : Fact q.Prime := ⟨h⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.pow_card _

private lemma growth {p : ℕ} (h : 127 < p) : 3*(2*p+1) < 2^p - 1 := by
  change 128 ≤ p at h
  induction p, h using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

private lemma safe_exclusion {p : ℕ} (h : 127 < p) (ho : Odd p)
    (hm : (2^p-1).Prime) (hw : ((2^p+1)/3).Prime) : ¬ (2*p+1).Prime := by
  intro hq
  have big := growth h
  have E : 2^(2*p+1) = 2^p * 2^p * 2 := by
    rw [pow_succ, two_mul, pow_add]
  have lower : 2 ≤ 2^(2*p+1) := Nat.le_self_pow (by omega) 2
  have d := (Nat.modEq_iff_dvd' lower).mp (flt hq 2).symm
  have rearr : 2^(2*p+1) - 2 = (2^p-1)*(2^p+1)*2 := by
    rw [E, Nat.sub_mul, one_mul, Nat.mul_add, mul_one]
    have : 0 < 2^p * 2^p := by positivity
    omega
  rw [rearr] at d
  rcases hq.dvd_mul.mp d with d | d
  · rcases hq.dvd_mul.mp d with d | d
    · have := (Nat.dvd_prime hm).mp d
      omega
    · have e : 3 * ((2^p+1)/3) = 2^p+1 := Nat.mul_div_cancel' (odd_div 2 ho)
      rw [← e] at d
      rcases hq.dvd_mul.mp d with d | d
      · have := Nat.le_of_dvd (by decide : 0 < 3) d
        omega
      · have := (Nat.dvd_prime hw).mp d
        omega
  · have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega

private lemma shape_exclusion {p : ℕ} (h : 127 < p) (hp : p.Prime) (ha : NA p) :
    ¬ (2*p+1).Prime := by
  intro hq
  have h3 := Nat.prime_def_lt'.mp hp |>.2 3 (by decide) (by omega)
  have h5 := Nat.prime_def_lt'.mp hp |>.2 5 (by decide) (by omega)
  have q3 := Nat.prime_def_lt'.mp hq |>.2 3 (by decide) (by omega)
  have q5 := Nat.prime_def_lt'.mp hq |>.2 5 (by decide) (by omega)
  obtain ⟨k, hk⟩ := ha
  have r : ∀ i : ℕ, 4^i % 3 = 1 := by
    intro i
    rw [Nat.pow_mod]
    simp
  rcases hk with hk | hk | hk | hk
  · rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have five : 4^i % 5 = 1 ∨ 4^i % 5 = 4 := by
        clear hk
        induction i with
        | zero => decide
        | succ i ih =>
          rw [pow_succ, Nat.mul_mod]
          rcases ih with ih | ih <;> rw [ih] <;> decide
      rw [← two_mul, pow_mul, show (2:ℕ)^2 = 4 by rfl] at hk
      omega
    · rw [pow_succ, pow_mul, show (2:ℕ)^2 = 4 by rfl] at hk
      have := r i
      omega
  · have : 2^k % 3 = 1 ∨ 2^k % 3 = 2 := by
      clear hk
      induction k with
      | zero => decide
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with ih | ih <;> rw [ih] <;> decide
    omega
  · have := r k
    omega
  · have := r k
    omega

private lemma small_shape {p : ℕ} (h : 127 < p) (u : p ≤ 520)
    (hp : p.Prime) (ha : NA p) : p = 257 := by
  obtain ⟨k, hk⟩ := ha
  have hc : p=129 ∨ p=253 ∨ p=255 ∨ p=257 ∨ p=259 ∨ p=511 ∨ p=513 := by
    have h2 : 2^k ≤ 521 → k < 10 := by
      intro b
      by_contra! ke
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) ke
      omega
    have h4 : 4^k ≤ 523 → k < 5 := by
      intro b
      by_contra! ke
      have := Nat.pow_le_pow_right (show 0 < 4 by decide) ke
      omega
    rcases hk with hk | hk | hk | hk
    · have b := h2 (by omega)
      interval_cases k <;> norm_num at hk <;> omega
    · have b := h2 (by omega)
      interval_cases k <;> norm_num at hk <;> omega
    · have b := h4 (by omega)
      interval_cases k <;> norm_num at hk <;> omega
    · have b := h4 (by omega)
      interval_cases k <;> norm_num at hk <;> omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd hp (by norm_num)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem screen : ∀ j : Fin 393,
    let p := 128 + j.val
    let m := 2^p-1
    p.Prime → Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x%m) p % m ≠ 9 % m := by
  decide +kernel

private lemma sq_spec (q k : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 3 (fun _ x => x*x%q) k ≡ 3^(2^k) [MOD q] := by
  induction k with
  | zero => exact Nat.ModEq.refl _
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_two]
    exact (Nat.mod_modEq _ _).trans (ih.mul ih)

set_option maxHeartbeats 650000 in
private lemma large_m {p : ℕ} (h : 127 < p) (hp : p.Prime)
    (hm : (2^p-1).Prime) : 520 < p := by
  by_contra! u
  have reject := screen ⟨p-128, by omega⟩
  dsimp only at reject
  rw [show 128 + (p - 128) = p by omega] at reject
  apply reject hp
  have ok : 3^(2^p) ≡ 9 [MOD 2^p-1] := by
    have t := (flt hm 3).mul_right 3
    have pos : 0 < 2^p := by positivity
    rw [← pow_succ, Nat.sub_add_cancel (by omega)] at t
    exact t
  exact (sq_spec (2^p-1) p).trans ok

private lemma large_aw {p : ℕ} (h : 127 < p) (ho : Odd p)
    (ha : NA p) (hw : ((2^p+1)/3).Prime) : 520 < p := by
  by_contra! u
  have W : 3 * ((2^p+1)/3) = 2^p+1 := Nat.mul_div_cancel' (odd_div 2 ho)
  have t := (flt hw 3).pow 3
  rw [← pow_mul, mul_comm _ 3, W, pow_succ] at t
  have fail := ((sq_spec ((2^p+1)/3) p).mul_right 3).trans t
  have eq := small_shape h u (w_exp h ho hw) ha
  subst p
  exact absurd fail (by decide +kernel)


private lemma plus_shape {k : ℕ} (hk : 127 < 2^k + 1) (hp : (2^k + 1).Prime) :
    ∃ n : ℕ, k = 2^n := by
  have hn : k ≠ 0 := by
    intro h
    subst k
    norm_num at hk
  obtain ⟨n, m, hodd, he⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hd : 2^(2^n)+1 ∣ 2^k+1 := by
    rw [he, pow_mul]
    exact odd_div _ hodd
  have pos : 0 < 2^(2^n) := by positivity
  have le : 2^n ≤ k := Nat.le_of_dvd (by omega) ⟨m, he⟩
  refine ⟨n, ?_⟩
  by_contra neq
  have lt := Nat.pow_lt_pow_right (show 1 < 2 by decide) (show 2^n < k by omega)
  have := (Nat.dvd_prime hp).mp hd
  omega

private lemma minus_shape {p k : ℕ} (h : 127 < p) (hp : p.Prime) (e : p+1 = 2^k) :
    k.Prime := by
  have ne : k ≠ 1 := by
    intro he
    subst k
    norm_num at e
    omega
  have pr : (2^k-1).Prime := by simpa only [← e, Nat.add_sub_cancel] using hp
  exact (Nat.prime_of_pow_sub_one_prime ne pr).2

/-- Large prime exponents of Fermat or Mersenne type. -/
def H1 : Prop :=
  ∀ p : ℕ, 520 < p → p.Prime → ¬ (2*p+1).Prime →
    ((∃ n : ℕ, p = 2^(2^n)+1) ∨ (∃ k : ℕ, k.Prime ∧ p+1 = 2^k)) →
    ((2^p-1).Prime ↔ ((2^p+1)/3).Prime)

/-- Large prime exponents at distance three from a power of four. -/
def H2 : Prop :=
  ∀ p : ℕ, 520 < p → p.Prime → ¬ (2*p+1).Prime →
    (∃ k : ℕ, p = 4^k+3 ∨ p+3 = 4^k) →
    ((2^p-1).Prime ↔ ((2^p+1)/3).Prime)

/-- Simultaneous primality forces a listed shape in the remaining range. -/
def H3 : Prop :=
  ∀ p : ℕ, 520 < p → p.Prime → ¬ (2*p+1).Prime →
    (2^p-1).Prime → ((2^p+1)/3).Prime → NA p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a107360_R2.H2 := by
  intro two four both p h ho
  have mp : (2^p-1).Prime → p.Prime :=
    fun hm => (Nat.prime_of_pow_sub_one_prime (by omega) hm).2
  have link (u : 520 < p) (hp : p.Prime) (a : NA p) :
      (2^p-1).Prime ↔ ((2^p+1)/3).Prime := by
    have nq := shape_exclusion h hp a
    obtain ⟨k, e | e | e | e⟩ := a
    · obtain ⟨n, hn⟩ := plus_shape (e ▸ h : 127 < 2^k+1) (e ▸ hp)
      exact two p u hp nq (.inl ⟨n, by rw [e, hn]⟩)
    · exact two p u hp nq (.inr ⟨k, minus_shape h hp e, e⟩)
    · exact four p u hp nq ⟨k, .inl e⟩
    · exact four p u hp nq ⟨k, .inr e⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, hm⟩
    exact (link (large_m h (mp hm) hm) (mp hm) a).mp hm
  · rintro ⟨a, hw⟩
    exact (link (large_aw h ho a hw) (w_exp h ho hw) a).mpr hw
  · rintro ⟨hm, hw⟩
    exact both p (large_m h (mp hm) hm) (mp hm) (safe_exclusion h ho hm hw) hm hw

end OMA.R_oeis_a107360_R2_H2_R1
