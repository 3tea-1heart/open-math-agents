import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1

-- Reduction OeisA212844.conjecture.R1.H2.R1.H2.R4 of step OeisA212844.conjecture.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R4

/-!
## A212844. Prime extensions from the inverse residue

Write B = 2^v, X = B h and A = B m with m odd. Seek an index A q.
Fermat reduces the congruence at q to divisibility by q of
D = 2^(A+2−v) − h. At m, assume 2^(A d) = 1 and 2^(A(d−1)+2) = X
modulo m, with d equal to 3 or 4. Then q = −1 modulo d gives the
required congruence. Every divisor of D equal to −1 modulo d has a
prime factor of this class. It suffices to avoid factors of m and
primes at most h/m. The factorial in H2 represents exactly this cutoff.

For d = 3 the residue of D is independent of the odd multiplier m.
If it is 2, only the prime 5 can interfere below 11 when all prime
factors of m are 1 modulo 3. In that case 5 divides X−4.
H1 expresses the resulting size restriction using only a cubic test
modulo m and local tests modulo its prime factors. The lifting argument
raises congruences modulo each prime to congruences modulo all of m.

The three examples lie above the midpoint of the original interval.
The first two use m = 7^9 and m = 7^20. The last uses d = 4 and
m = 59649589127497217. They prove existence without writing out q.

The Fermat argument follows @marcusbuffett's first reduction. The
prime-power lift generalizes the geometric sum calculation in the
second direct reduction of this step. The third reduction uses the
forward residue at its short modulus. Here we use the inverse.
-/

/-- Extract a prime in the negative unit class modulo three or four. -/
private lemma minus_prime {d x : ℕ} (hd : d = 3 ∨ d = 4)
    (hx : x % d = d-1) : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p % d = d-1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have h1 : 1 < x := by rcases hd with rfl|rfl <;> omega
    obtain ⟨p,hp,hpx⟩ := Nat.exists_prime_and_dvd h1.ne'
    by_cases h : p % d = d-1
    · exact ⟨p,hp,hpx,h⟩
    obtain ⟨k,rfl⟩ := hpx
    have hk : k < p*k := by
      have hkp : 0 < k := Nat.pos_of_mul_pos_left (by omega : 0 < p*k)
      exact lt_mul_of_one_lt_left hkp hp.one_lt
    have hkm : k%d=d-1 := by
      rw [Nat.mul_mod] at hx
      rcases hd with rfl | rfl
      · have : p%3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases e : p%3 <;> simp [e] at *
        omega
      · have : p%4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases e : p%4 <;> simp [e] at * <;> omega
    obtain ⟨q,hq,hqk,hqm⟩ := ih k hk hkm
    exact ⟨q,hq,dvd_mul_of_dvd_right hqk _,hqm⟩

private theorem fermat_exponent (C p : ℕ) (hp : p.Prime) :
    2^(C*p+2) ≡ 2^(C+2) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_add, pow_add, Nat.mul_comm C p, pow_mul, ZMod.pow_card]

/-- The three congruences at the power of two, m and q give the exact remainder. -/
private lemma congruent {h v m p d : ℕ} (hp : p.Prime) (hm : Odd m)
    (hpc : p.Coprime m) (hop : Odd p)
    (per : 2^(2^v*m*d) ≡ 1 [MOD m])
    (root : 2^(2^v*m*(d-1)+2) ≡ 2^v*h [MOD m])
    (pd : p%d = d-1) (cut : h < m*p)
    (hd : p ∣ 2^(2^v*m+2-v)-h) (hl : h < 2^(2^v*m+2-v)) :
    OeisA212844.a (2^v*m*p) = 2^v*h := by
  have hm1 := hm.pos
  have hv : v ≤ 2^v*m+2 := by
    have := Nat.le_mul_of_pos_right (2^v) hm1
    have := Nat.lt_two_pow_self (n:=v)
    omega
  have fac := Nat.mod_add_div p d
  rw [pd] at fac
  have hi : 2^(2^v*m*p+2) ≡ 2^v*h [MOD m] := by
    have t : 2^v*m*p+2=2^v*m*d*(p/d)+(2^v*m*(d-1)+2) := by
      linear_combination (2^v*m)*fac.symm
    rw [t,pow_add,pow_mul]
    exact (by simpa only [one_pow,one_mul] using (per.pow (p/d)).mul_right (2^(2^v*m*(d-1)+2)) :
      (2^(2^v*m*d))^(p/d)*2^(2^v*m*(d-1)+2) ≡ 2^(2^v*m*(d-1)+2) [MOD m]).trans root
  have hj : 2^(2^v*m*p+2) ≡ 2^v*h [MOD p] := by
    apply (fermat_exponent (2^v*m) p hp).trans
    have u := ((Nat.modEq_iff_dvd' hl.le).mpr hd).symm.mul_left (2^v)
    rwa [← pow_add,Nat.add_sub_of_le hv] at u
  have h2 : 2^(2^v*m*p+2) ≡ 2^v*h [MOD 2^v] := by
    have := Nat.le_mul_of_pos_right (2^v*m) hp.pos
    exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega : v ≤ 2^v*m*p+2))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  apply Nat.mod_eq_of_modEq
  · rw [mul_assoc] at hi hj h2 ⊢
    apply (Nat.modEq_and_modEq_iff_modEq_mul ((hm.mul hop).coprime_two_left.pow_left v)).mp
    exact ⟨h2,(Nat.modEq_and_modEq_iff_modEq_mul hpc.symm).mp ⟨hi,hj⟩⟩
  · rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left cut (by positivity)

private lemma gap {h v m : ℕ} (hm : Odd m) (sm : h < 2^(2^v+2-v)) :
    h < 2^(2^v*m+2-v) :=
  sm.trans_le (Nat.pow_le_pow_right (by decide) (by
    have := Nat.le_mul_of_pos_right (2^v) hm.pos
    omega))

private lemma odd_gap {h v m : ℕ} (hm : Odd m) (ho : Odd h) (sm : h < 2^(2^v+2-v)) :
    Odd (2^(2^v*m+2-v)-h) := by
  have e : 0 < 2^v*m+2-v := by
    have := Nat.le_mul_of_pos_right (2^v) hm.pos
    have := Nat.lt_two_pow_self (n := v)
    omega
  have he := dvd_pow_self (2:ℕ) e.ne'
  have hl := gap hm sm
  rw [Nat.odd_iff] at ho ⊢
  omega

/-- In the absence of a witness every forcing divisor has a small or shared prime. -/
private lemma forced {d h v m r : ℕ} (hd : d=3 ∨ d=4) (hm : Odd m) (ho : Odd h)
    (sm : h < 2^(2^v+2-v))
    (per : 2^(2^v*m*d) ≡ 1 [MOD m])
    (root : 2^(2^v*m*(d-1)+2) ≡ 2^v*h [MOD m])
    (dr : r ∣ 2^(2^v*m+2-v)-h) (rem : r%d = d-1)
    (bad : ¬ ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h) :
    ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ p%d=d-1 ∧ Odd p ∧ (p ∣ m ∨ m*p ≤ h) := by
  obtain ⟨p,hp,hpr,hpd⟩ := minus_prime hd rem
  have hop := (odd_gap hm ho sm).of_dvd_nat (hpr.trans dr)
  refine ⟨p,hp,hpr,hpd,hop,?_⟩
  by_contra! ha
  have he := congruent hp hm (hp.coprime_iff_not_dvd.mpr ha.1) hop per root hpd
    ha.2 (hpr.trans dr) (gap hm sm)
  have h1 := hm.pos
  have h2 := hp.pos
  exact bad ⟨2^v*m*p,Nat.succ_le_of_lt (by positivity), he⟩

/-- An odd multiplier leaves the residue of the shifted power unchanged modulo three. -/
private lemma shift_three {v m : ℕ} (hm : Odd m) :
    2^(2^v*m+2-v) ≡ 2^(2^v+2-v) [MOD 3] := by
  obtain ⟨j,hj⟩ := hm
  have h := Nat.lt_two_pow_self (n:=v)
  have eq : 2^v*m+2-v = 2^v+2-v+2*(2^v*j) := by
    rw [hj,mul_add,mul_one,← mul_assoc, mul_comm (2^v) 2,mul_assoc]
    omega
  rw [eq,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using
    ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (2^v*j)).mul_left (2^(2^v+2-v))

/-- Lift a pair of congruent bases by raising both to a prime power. -/
private lemma raise_block {x y q : ℕ} (h : x ≡ y [MOD q]) (r : ℕ) :
    x^(q^r) ≡ y^(q^r) [MOD q^r] := by
  induction r with
  | zero => simp; exact Nat.modEq_one
  | succ r ih =>
    have h1 := (h.pow (q^r)).symm
    have h2 := ih.symm
    rw [Nat.modEq_iff_dvd] at h1 h2
    have hh := mul_dvd_mul (dvd_geom_sum₂_self h1) h2
    rw [geom_sum₂_mul] at hh
    symm
    rw [Nat.modEq_iff_dvd, pow_succ, mul_comm (q^r),pow_mul,pow_mul]
    push_cast at hh ⊢
    simpa only [← pow_mul,mul_comm] using hh

/-- Lifting at every prime and recombining gives a congruence modulo m. -/
private lemma raise_all {x y m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → x ≡ y [MOD p]) :
    x^m ≡ y^m [MOD m] := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact Nat.modEq_one
  | prime_pow p r hp hr =>
    exact raise_block (h p hp (dvd_pow_self p hr.ne')) r
  | coprime a b ha hb co ia ib =>
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    constructor
    · rw [pow_mul,pow_mul]
      exact (ia (by omega) (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))).pow _
    · rw [mul_comm a b,pow_mul,pow_mul]
      exact (ib (by omega) (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))).pow _

/-- Replace the full power tests at m by local tests and a polynomial congruence. -/
private lemma transfer {B X m d : ℕ} (hm : Odd m) (hm1 : m%d = 1)
    (hx : X^d ≡ 4^d [MOD m])
    (hp : ∀ p : ℕ, p.Prime → p ∣ m →
       2^(B*d) ≡ 1 [MOD p] ∧ 2^(B*(d-1)+2) ≡ X [MOD p]) :
    2^(B*m*d) ≡ 1 [MOD m] ∧ 2^(B*m*(d-1)+2) ≡ X [MOD m] := by
  have per := raise_all hm.pos (fun p pr dv => (hp p pr dv).1)
  have lift := raise_all hm.pos (fun p pr dv => (hp p pr dv).2)
  constructor
  · rw [one_pow,← pow_mul,mul_right_comm B] at per
    exact per
  · have hm' : m = 1+d*(m/d) := by
      have := Nat.mod_add_div m d
      omega
    have red : X^m ≡ X*4^(d*(m/d)) [MOD m] := by
      conv_lhs => rw [hm',pow_add,pow_one,pow_mul]
      rw [pow_mul 4]
      exact (hx.pow _).mul_left X
    have eq : (2^(B*(d-1)+2))^m = 2^(B*m*(d-1)+2)*4^(d*(m/d)) := by
      rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add]
      congr 1
      linear_combination 2 * hm'
    rw [eq] at lift
    exact Nat.ModEq.cancel_right_of_coprime
      ((show Nat.Coprime 4 m from hm.coprime_two_left.pow_left 2).pow_left (d*(m/d))).symm
      (lift.trans red)

/-- An admissible cubic modulus must be small unless we have found a witness. -/
private lemma three_bound {v h m : ℕ} (hv : 2 ≤ v) (ho : Odd h)
    (sm : h < 2^(2^v+2-v)) (rem : (2^(2^v+2-v)-h)%3 = 2)
    (hm : Odd m) (h1 : m%3=1)
    (hx : (2^v*h)^3 ≡ 4^3 [MOD m])
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → p%3=1 ∧
        2^(2^v*3) ≡ 1 [MOD p] ∧ 2^(2^v*2+2) ≡ 2^v*h [MOD p])
    (bad : ¬ ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h) :
    11*m ≤ h ∨ (5*m ≤ h ∧ 2^v*h ≡ 4 [MOD 5]) := by
  obtain ⟨per,root⟩ := transfer (B:=2^v) hm h1 hx (fun p pr dvd => (hp p pr dvd).2)
  have rem' : (2^(2^v*m+2-v)-h)%3=2 :=
    Eq.trans (Nat.ModEq.sub_right (gap hm sm).le sm.le (shift_three hm)) rem
  obtain ⟨q,pr,dq,hq,oq,hs⟩ := forced (Or.inl rfl) hm ho sm per root (dvd_refl _) rem' bad
  have low : m*q ≤ h := hs.resolve_left (fun hd => by
    have := (hp q pr hd).1
    omega)
  by_cases large : 11 ≤ q
  · exact Or.inl ((Nat.mul_le_mul_right m large).trans (by rwa [mul_comm]))
  have : q = 5 := by
    rw [Nat.odd_iff] at oq
    omega
  subst q
  refine Or.inr ⟨by rwa [mul_comm],?_⟩
  have hh := ((Nat.modEq_iff_dvd' (gap hm sm).le).mpr dq).mul_left (2^v)
  have hm1 := hm.pos
  have hle : v ≤ 2^v*m+2 := by
    have := Nat.le_mul_of_pos_right (2^v) hm1
    have := Nat.lt_two_pow_self (n:=v)
    omega
  rw [← pow_add,Nat.add_sub_of_le hle] at hh
  apply hh.trans
  obtain ⟨j,hj⟩ := (dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) hv) m)
  rw [hj,pow_add,pow_mul]
  rw [show (2:ℕ)^2=4 by decide]
  simpa only [one_pow,one_mul] using
    ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j).mul_right 4

/-- All divisors in the required class share a factor with the excluded product. -/
private lemma sieve {v h m d r : ℕ} (hd : d = 3 ∨ d = 4) (ho : Odd h)
    (sm : h < 2^(2^v+2-v))
    (hm : Odd m) (per : 2^(2^v*m*d) ≡ 1 [MOD m])
    (root : 2^(2^v*m*(d-1)+2) ≡ 2^v*h [MOD m])
    (dr : r ∣ 2^(2^v*m+2-v)-h) (rem : r%d=d-1)
    (bad : ¬ ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h) :
    ¬ Nat.Coprime r (m*(h/m).factorial) := by
  obtain ⟨p,hp,dp,_,_,hs⟩ := forced hd hm ho sm per root dr rem bad
  apply Nat.Prime.not_coprime_iff_dvd.mpr
  refine ⟨p,hp,dp,?_⟩
  rcases hs with hdv | hle
  · exact dvd_mul_of_dvd_left hdv _
  · exact dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos
      ((Nat.le_div_iff_mul_le hm.pos).mpr (by rwa [mul_comm]))) _

private lemma seven {B X : ℕ} (j : ℕ) (h : 2^(B*3) ≡ 1 [MOD 7] ∧ 2^(B*2+2) ≡ X [MOD 7]) :
    ∀ p : ℕ, p.Prime → p ∣ 7^j →
      p%3=1 ∧ 2^(B*3) ≡ 1 [MOD p] ∧ 2^(B*2+2) ≡ X [MOD p] := by
  intro p hp hd
  have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
    (hp.dvd_of_dvd_pow hd)
  subst p
  exact ⟨rfl,h⟩

/-- The cubic bound at 7 to the ninth power. -/
theorem first_example : ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^5*401672763 := by
  by_contra bad
  have bound := three_bound (m:=7^9) (h:=401672763) (v:=5) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (seven 9 (by decide)) bad
  exact absurd bound (by decide)

/-- The cubic bound at 7 to the twentieth power. -/
theorem second_example : ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^6*801525706039994525 := by
  by_contra bad
  have bound := three_bound (m:=7^20) (h:=801525706039994525) (v:=6) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (seven 20 (by decide)) bad
  exact absurd bound (by decide)

/-- Check the power congruence by binary exponentiation. -/
private lemma fast {e x m : ℕ} (h : npowBinRec e (2 : ZMod m) = (x : ZMod m)) :
    2^e ≡ x [MOD m] := by
  have bin (k : ℕ) : npowBinRec k (2 : ZMod m) = 2^k := by
    induction k with
    | zero => simp [npowBinRec_zero]
    | succ k ih => rw [npowBinRec_succ,ih,pow_succ]
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  exact (bin _).symm.trans h

/-- A single residue modulo four times the excluded product certifies the index exists. -/
private lemma four_cert {v h m c : ℕ} (hm : Odd m) (ho : Odd h)
    (sm : h < 2^(2^v+2-v))
    (per : 2^(2^v*m*4) ≡ 1 [MOD m])
    (root : 2^(2^v*m*(4-1)+2) ≡ 2^v*h [MOD m])
    (hd : 2^(2^v*m+2-v) ≡ c+h [MOD 4*(m*(h/m).factorial)])
    (hr : c%4=3) (hc : Nat.Coprime c (m*(h/m).factorial)) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h := by
  by_contra bad
  have sub : 2^(2^v*m+2-v)-h ≡ c [MOD 4*(m*(h/m).factorial)] := by
    apply Nat.ModEq.add_right_cancel' h
    rwa [Nat.sub_add_cancel (gap hm sm).le]
  have rem : (2^(2^v*m+2-v)-h)%4 = 3 := Eq.trans (sub.of_dvd (dvd_mul_right _ _)) hr
  apply sieve (Or.inr rfl) ho sm hm per root (dvd_refl _) rem bad
  exact (sub.of_dvd (dvd_mul_left _ _)).gcd_eq.trans hc

set_option maxRecDepth 5000 in
/-- An example in the complementary class, forced by a prime 3 modulo 4. -/
theorem third_example : ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^6*576916580090572317 := by
  exact four_cert (m:=59649589127497217) (c:=40314154320852235411939)
    (by decide) (by decide) (by decide) (fast (by decide)) (fast (by decide))
    (fast (by decide)) (by decide) (by decide)

/-- The cubic case after imposing the local size obstruction. -/
def H1 : Prop :=
  ∀ h v : ℕ, Odd h → 13 ≤ h → 2 ≤ v → 300 < 2^v*h →
    let B := 2^v
    let T := 2^(B+2-v)
    let X := B*h
    h < T → (∀ p : ℕ, p.Prime → p ∣ T-h → p ≤ h) →
    (T-h)%3=2 →
    (∀ m : ℕ, Odd m → m%3=1 → X^3 ≡ 4^3 [MOD m] →
      (∀ p : ℕ, p.Prime → p ∣ m → p%3=1 ∧
        2^(B*3) ≡ 1 [MOD p] ∧ 2^(B*2+2) ≡ X [MOD p]) →
      11*m ≤ h ∨ (5*m ≤ h ∧ X ≡ 4 [MOD 5])) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = X

/-- The other two residues after the divisor tests for periods three and four. -/
def H2 : Prop :=
  ∀ h v : ℕ, Odd h → 13 ≤ h → 2 ≤ v → 300 < 2^v*h →
    let B := 2^v
    let T := 2^(B+2-v)
    let X := B*h
    h < T → (∀ p : ℕ, p.Prime → p ∣ T-h → p ≤ h) →
    (T-h)%3 ≠ 2 →
    (∀ d m : ℕ, (d=3 ∨ d=4) → Odd m →
      2^(B*m*d) ≡ 1 [MOD m] → 2^(B*m*(d-1)+2) ≡ X [MOD m] →
      ∀ r : ℕ, r ∣ 2^(B*m+2-v)-h → r%d=d-1 →
        ¬ Nat.Coprime r (m*(h/m).factorial)) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = X

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H2 := by
  intro cubic other h v ho hlo hv ht sm smooth
  have hv2 : 2 ≤ v := by
    by_contra! hsmall
    rw [show v=1 by omega] at sm
    norm_num at sm
    omega
  by_contra bad
  by_cases r : (2^(2^v+2-v)-h)%3=2
  · apply bad
    refine cubic h v ho hlo hv2 ht sm smooth r ?_
    intro m hm h1 hx hp
    exact three_bound hv2 ho sm r hm h1 hx hp bad
  · apply bad
    refine other h v ho hlo hv2 ht sm smooth r ?_
    intro d m hd hm per root u dr rem
    exact sieve hd ho sm hm per root dr rem bad
end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R4
