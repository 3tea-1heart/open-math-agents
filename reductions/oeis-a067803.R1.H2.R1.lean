import OMAReductions.R_oeis_a067803_R1

-- Reduction oeis-a067803.R1.H2.R1 of step oeis-a067803.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a067803_R1_H2_R1

open ArithmeticFunction Finset

/- Eliminate two primes simultaneously, even when they occur with
multiplicity. The parity lemmas adapted from #135533 provide primes
p = 3 mod 4 and q = 1 mod 4 with n = p*a and n+1 = q^2*b. Strip the
remaining powers of p and q from a and b, leaving u and v respectively.
All four inputs are strictly smaller than n.

Write S for the divisor sum. The geometric sums give
  S(n)   = p S(a) + S(u)
  S(n+1) = q^2 S(b) + (q+1) S(v).
Eliminating p gives A q^2 + C = B(q+1), with
  A = b(S(a)-a) - a S(b),   B = a S(v),   C = a S(u) + a - S(a).
Here A is odd and C is positive. Fixing the four smaller inputs leaves at
most two candidates, with no search over possible prime sizes.

For A positive, test the two signed square roots of B^2 + 4A(B-C).
The prime q must also pass A(q-1) < B. For A negative, put D = -A.
Then d = q+1 divides C-D and its cofactor is B + D(d-2). This is a
strictly increasing cofactor as d increases, so at most one d qualifies.
This branch additionally requires d S(v) < S(u). In either test q then
determines p by integer division. The two independent exclusions below
are the open inputs. Neither one uses divisor sums of the original pair. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/135533 (via LTS Wiki)
private theorem geom_dvd_even_length (p : ℕ) :
    ∀ k : ℕ, p + 1 ∣ ∑ i ∈ range (2 * k), p ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]
    apply dvd_add ih
    rw [pow_succ, show p ^ (2 * k) + p ^ (2 * k) * p = (p + 1) * p ^ (2 * k) by ring]
    exact dvd_mul_right _ _

private theorem sigma_component_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    (∑ i ∈ range (n.factorization p + 1), p ^ i) ∣ sigma 1 n := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one]
  exact Finset.dvd_prod_of_mem _ hp

private theorem add_one_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (he : Odd (n.factorization p)) : p + 1 ∣ sigma 1 n := by
  obtain ⟨k, hk⟩ := odd_iff_exists_bit1.mp he
  apply dvd_trans _ (sigma_component_dvd hn hp)
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  exact geom_dvd_even_length p (k + 1)

private theorem odd_component_even_exponent {n p : ℕ} (hn : n ≠ 0)
    (hs : Odd (sigma 1 n)) (hp : p ∈ n.primeFactors) (hpne : p ≠ 2) :
    Even (n.factorization p) := by
  by_contra he
  have hpo := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hpne)
  have hd : 2 ∣ p + 1 := by omega
  have hsig := hd.trans (add_one_dvd_sigma hn hp (Nat.not_even_iff_odd.mp he))
  have := Nat.odd_iff.mp hs
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/135533 (via LTS Wiki)
private theorem odd_witness {n : ℕ} (h : n % 4 = 3) :
    (∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (n.factorization p)) ∧ 4 ∣ sigma 1 n := by
  have hn : n ≠ 0 := by omega
  have choice : ∃ p ∈ n.primeFactors, p % 4 = 3 ∧ Odd (n.factorization p) := by
    by_contra H
    have hfact : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hn).symm
    have castFact : (n : ZMod 4) = ∏ p ∈ n.primeFactors, (p : ZMod 4) ^ n.factorization p := by
      simpa only [Nat.cast_prod, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 4)) hfact
    have hprod : (n : ZMod 4) = 1 := by
      rw [castFact]
      apply Finset.prod_eq_one
      intro p hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hodd : ¬ 2 ∣ p := fun hp2 => by
        have hn2 := hp2.trans hd
        omega
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod with hp1 | hp3
      · have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, hp1]; decide
        simp [hcast]
      · have he : Even (n.factorization p) := by
          by_contra hne
          exact H ⟨p, hp, hp3, Nat.not_even_iff_odd.mp hne⟩
        have hcast : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, hp3]; decide
        rw [hcast]
        exact he.neg_one_pow
    rw [← ZMod.natCast_mod n 4, h] at hprod
    exact (by decide : ((3 : ℕ) : ZMod 4) ≠ 1) hprod
  refine ⟨choice,?_⟩
  obtain ⟨p, hp, hm, he⟩ := choice
  exact (by omega : 4 ∣ p + 1).trans (add_one_dvd_sigma hn hp he)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/135533 (via LTS Wiki)
private theorem neg_one_geom_mod_four (k : ℕ) :
    (∑ i ∈ range (2 * k + 1), (-1 : ZMod 4) ^ i) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, add_assoc]
    have hpair : (-1 : ZMod 4) ^ (2 * k + 1) + (-1 : ZMod 4) ^ (2 * k + 1 + 1) = 0 := by
      rw [show (-1 : ZMod 4) ^ (2 * k + 1 + 1) =
        (-1 : ZMod 4) ^ (2 * k + 1) * (-1) by rw [pow_succ]]
      ring
    rw [hpair, add_zero]

private theorem two_geom_mod_four (k : ℕ) :
    (∑ i ∈ range (k + 2), (2 : ZMod 4) ^ i) = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 2 = k + 2 + 1 by omega, sum_range_succ, ih, pow_add,
      show (2 : ZMod 4) ^ 2 = 0 by decide, mul_zero, add_zero]

/-- An even input whose divisor sum is 1 mod 4 has a squared prime factor 1 mod 4. -/
private theorem prime_square_of_sigma_one {m : ℕ} (hm : m ≠ 0) (he : 2 ∣ m)
    (hmod : sigma 1 m % 4 = 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ^ 2 ∣ m := by
  have hsodd : Odd (sigma 1 m) := Nat.odd_iff.mpr (by omega)
  have htwo : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hm⟩
  have choice : ∃ p ∈ m.primeFactors, p % 4 = 1 := by
    by_contra! hnone
    have castSigma : (sigma 1 m : ZMod 4) =
        ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p + 1), (p : ZMod 4) ^ i := by
      simpa only [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, mul_one] using
        congrArg (fun z : ℕ => (z : ZMod 4)) (sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
          (k := 1) hm)
    have rest : (∏ p ∈ m.primeFactors.erase 2,
        ∑ i ∈ range (m.factorization p + 1), (p : ZMod 4) ^ i) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      have hpMem := Finset.mem_of_mem_erase hp
      have hpne : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hpOdd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hpMem).odd_of_ne_two hpne)
      have hpmod : p % 4 = 3 := by have := hnone p hpMem; omega
      have pCast : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod p 4, hpmod]; decide
      have hEven := Nat.even_iff.mp (odd_component_even_exponent hm hsodd hpMem hpne)
      rw [pCast, show m.factorization p = 2 * (m.factorization p / 2) by omega]
      exact neg_one_geom_mod_four _
    have h2exp : 1 ≤ m.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hm).mp he
    have two : (∑ i ∈ range (m.factorization 2 + 1), (2 : ZMod 4) ^ i) = 3 := by
      rw [show m.factorization 2 + 1 = (m.factorization 2 - 1) + 2 by omega]
      exact two_geom_mod_four _
    rw [← Finset.mul_prod_erase _ _ htwo, Nat.cast_two, two, rest, mul_one] at castSigma
    rw [← ZMod.natCast_mod (sigma 1 m) 4, hmod] at castSigma
    exact (by decide : ((1 : ℕ) : ZMod 4) ≠ 3) castSigma
  obtain ⟨p, hp, hpmod⟩ := choice
  have prime := Nat.prime_of_mem_primeFactors hp
  have hne : p ≠ 2 := by omega
  have heven := Nat.even_iff.mp (odd_component_even_exponent hm hsodd hp hne)
  have hpos := Finsupp.mem_support_iff.mp (show p ∈ m.factorization.support from hp)
  exact ⟨p, prime, hpmod, (prime.pow_dvd_iff_le_factorization hm).mpr (by omega)⟩


private lemma sigma_ge_self {a : ℕ} (h : 0 < a) : a ≤ sigma 1 a := by
  rw [sigma_one_apply]
  exact single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩)

-- Each multiplication by p adds the SAME correction S(u).
private lemma step_block {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (e : ℕ) :
    sigma 1 (p^(e+1)*u) = p * sigma 1 (p^e*u) + sigma 1 u := by
  have h := hp.coprime_iff_not_dvd.mpr hu
  rw [isMultiplicative_sigma.map_mul_of_coprime (h.pow_left _),
    isMultiplicative_sigma.map_mul_of_coprime (h.pow_left _),
    sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,sum_range_succ']
  simp only [pow_succ', ← Finset.mul_sum, pow_zero]
  ring


private lemma strip {n p t : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p^t ∣ n) :
    ∃ e u : ℕ, ¬ p ∣ u ∧ 0 < u ∧ n = p^t * (p^e*u) := by
  have h := (hp.pow_dvd_iff_le_factorization hn).mp hd
  let u := n / p ^ n.factorization p
  have hu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
  refine ⟨n.factorization p-t,u,hu,Nat.pos_of_ne_zero (fun h => hu (h.symm ▸ dvd_zero p)),?_⟩
  rw [← mul_assoc, ← pow_add,Nat.add_sub_of_le h]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

private lemma shift_pos {p u : ℕ} (hp : p.Prime) (hu : ¬ p ∣ u) (h : 0 < u) (e : ℕ) :
    sigma 1 (p^e*u) < (p^e*u)*sigma 1 u + p^e*u := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hu).pow_left _),
      sigma_one_apply_prime_pow hp]
  have bd : ∑ i ∈ range (e+1), p^i < 2*p^e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [sum_range_succ]
      have : 2*p^e ≤ p^(e+1) := by rw [pow_succ,mul_comm];exact Nat.mul_le_mul_left _ hp.two_le
      omega
  have pos : 0 < sigma 1 u := sigma_pos_iff.mpr h
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right bd pos) ?_
  by_cases E : u = 1
  · simp [E,two_mul]
  · have H : 2*p^e ≤ p^e*u := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul_right _ H).trans (Nat.le_add_right _ _)

-- Work over the integers to retain the sign of the leading coefficient.
private lemma quadratic {a b p q x y u v : ℤ}
    (hab : p*a+1=q^2*b) (hs : p*x+u=q^2*y+(q+1)*v+p*a) :
    (b*(x-a)-a*y)*q^2 + (a*u+a-x) = (a*v)*(q+1) := by
  linear_combination a*hs - (x-a)*hab

private lemma pos_cut {A B C q : ℤ} (h : A*q^2+C=B*(q+1)) (hc : 0 < C)
    (ha : 0 < A) (hq : 1 < q) : A*(q-1) < B := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ q+1 by omega)
  nlinarith only [h,hc,ha]

private lemma successor_rel {n p q a b u v : ℕ}
    (hp : p%4=3) (hq : q%4=1) (hm : n%4=3)
    (han : n=p*a) (hbn : n+1=q^2*b)
    (hx : sigma 1 n=p*sigma 1 a+sigma 1 u)
    (hy : sigma 1 (n+1)=q^2*sigma 1 b+(q+1)*sigma 1 v)
    (h4 : 4 ∣ sigma 1 n) (he : sigma 1 n=sigma 1 (n+1)+n) :
    a%4=1 ∧ b%4=0 ∧ Odd (sigma 1 b) ∧
      ((b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)) * q^2 +
       ((a:ℤ)*sigma 1 u+a-sigma 1 a) = ((a:ℤ)*sigma 1 v)*(q+1) := by
  have aq : a%4=1 := by
    rw [han,Nat.mul_mod,hp] at hm
    omega
  have qb : q^2%4=1 := by rw [pow_two,Nat.mul_mod,hq]
  have bq : b%4=0 := by
    have t : (n+1)%4=0 := by omega
    rw [hbn,Nat.mul_mod,qb,one_mul,Nat.mod_mod] at t
    exact t
  refine ⟨aq,bq,?_,?_⟩
  · have e : (q+1)%2=0 := by omega
    have r : q^2%2=1 := by omega
    have t : sigma 1 (n+1)%2=1 := by omega
    rw [hy,Nat.add_mod,Nat.mul_mod,Nat.mul_mod (q+1),e,r] at t
    exact Nat.odd_iff.mpr (by omega)
  · have ty : p*sigma 1 a+sigma 1 u=q^2*sigma 1 b+(q+1)*sigma 1 v+p*a := by
      rw [← hx,← hy,← han,he]
    exact quadratic (p:=p) (by exact_mod_cast (han ▸ hbn : p*a+1=q^2*b)) (by exact_mod_cast ty)

private lemma minus_cut {A a x u v q : ℤ}
    (ha : A < 0) (hp : 0 < a) (hx : a ≤ x) (hq : 0 < q)
    (h : A*q^2+(a*u+a-x)=a*v*(q+1)) : (q+1)*v < u := by
  have : A*q^2 < 0 := mul_neg_of_neg_of_pos ha (by positivity)
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h,this,hx]

private lemma discriminant {A B C q : ℤ} (ha : A ≠ 0) (h : A*q^2+C=B*(q+1)) :
    ∃ z : ℤ, z^2=B^2+4*A*(B-C) ∧ 2*A ∣ B+z ∧ (B+z)/(2*A) = q ∧
      (q+1)*(B-A*(q-1))=A+C := by
  refine ⟨2*A*q-B,?_,⟨q,by ring⟩,?_,?_⟩
  · linear_combination 4*A*h
  · rw [show B+(2*A*q-B) = 2*A*q by ring,Int.mul_ediv_cancel_left _ (by exact mul_ne_zero (by decide) ha)]
  · linear_combination -h

/-- Exclude primes reconstructed from the signed discriminant roots. -/
def H1 : Prop :=
  ∀ (a b u v : ℕ), a%4=1 → b%4=0 → 0 < b → Odd (sigma 1 b) →
    u ∣ a → v ∣ b →
    let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
    let B := (a:ℤ)*sigma 1 v
    let C := (a:ℤ)*sigma 1 u+a-sigma 1 a
    0 < A → ∀ z : ℤ, z^2 = B^2+4*A*(B-C) → 2*A ∣ B+z →
    let q := ((B+z)/(2*A)).toNat
    let p := (q^2*b-1)/a
    A*((q:ℤ)-1) < B → q.Prime → q%4=1 → ¬ q ∣ v → (∃ j : ℕ, b = q^j*v) →
    p*a+1 = q^2*b → p%4=3 → ¬ p ∣ u → (∃ i : ℕ, a = p^i*u) → ¬ p.Prime

/-- Exclude primes reconstructed from the increasing cofactor test. -/
def H2 : Prop :=
  ∀ (a b u v : ℕ), a%4=1 → b%4=0 → 0 < b → Odd (sigma 1 b) →
    u ∣ a → v ∣ b →
    let D := (a:ℤ)*sigma 1 b-b*((sigma 1 a:ℤ)-a)
    let B := (a:ℤ)*sigma 1 v
    let C := (a:ℤ)*sigma 1 u+a-sigma 1 a
    0 < D → ∀ d : ℕ, 1 < d → (d:ℤ) ∣ C-D →
    (C-D)/d = B+D*(d-2:ℤ) → d*sigma 1 v < sigma 1 u →
    let q := d-1
    let p := (q^2*b-1)/a
    q.Prime → q%4=1 → ¬ q ∣ v → (∃ j : ℕ, b = q^j*v) →
    p*a+1 = q^2*b → p%4=3 → ¬ p ∣ u → (∃ i : ℕ, a = p^i*u) → ¬ p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1.H2 := by
  intro plus minus n _ hm _ he
  have hn : n ≠ 0 := by omega
  obtain ⟨⟨p,pm,hp4,_⟩,h4⟩ := odd_witness hm
  have hp := Nat.prime_of_mem_primeFactors pm
  obtain ⟨q,hq,hq4,dq⟩ := prime_square_of_sigma_one (m:=n+1) (by omega) (by omega) (by omega)
  obtain ⟨i,u,hu,hu0,han⟩ := strip (t:=1) hn hp (by rw [pow_one];exact Nat.dvd_of_mem_primeFactors pm)
  obtain ⟨j,v,hv,hv0,hbn⟩ := strip (by omega : n+1 ≠ 0) hq dq
  rw [pow_one] at han
  let a := p^i*u
  let b := q^j*v
  have ha0 : 0 < a := by unfold a;exact Nat.mul_pos (pow_pos hp.pos _) hu0
  have hb0 : 0 < b := by unfold b;exact Nat.mul_pos (pow_pos hq.pos _) hv0
  have hx : sigma 1 n = p*sigma 1 a+sigma 1 u := by
    rw [han, ← mul_assoc,← pow_succ']
    exact step_block hp hu i
  have hy : sigma 1 (n+1) = q^2*sigma 1 b+(q+1)*sigma 1 v := by
    rw [hbn,← mul_assoc,← pow_add, Nat.add_comm 2 j,step_block hq hv,step_block hq hv]
    unfold b
    ring
  obtain ⟨ha,hb,ho,eq⟩ := successor_rel (a:=a) (b:=b) hp4 hq4 hm han hbn hx hy h4 he
  have huv : u ∣ a := dvd_mul_left _ _
  have hvb : v ∣ b := dvd_mul_left _ _
  have rel : p*a+1=q^2*b := by rw [← han,hbn]
  have pdef : (q^2*b-1)/a=p := Nat.div_eq_of_eq_mul_left ha0 (by omega)
  let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
  let B := (a:ℤ)*sigma 1 v
  let C := (a:ℤ)*sigma 1 u+a-sigma 1 a
  change A*(q:ℤ)^2+C=B*(q+1) at eq
  have ne : A ≠ 0 := by
    have ba : Even b := Nat.even_iff.mpr (by omega)
    have aa : Odd a := Nat.odd_iff.mpr (by omega)
    have h : Odd A := by
      unfold A
      exact ((show Even (b:ℤ) by exact_mod_cast ba).mul_right _).sub_odd
        (show Odd ((a:ℤ)*sigma 1 b) by exact_mod_cast aa.mul ho)
    obtain ⟨j,hj⟩ := h
    omega
  have hq1 : 1 < (q:ℤ) := by exact_mod_cast hq.one_lt
  obtain ⟨z,hz,dz,rq,fact⟩ := discriminant ne eq
  rcases lt_or_gt_of_ne ne with neg | pos
  · let D := (a:ℤ)*sigma 1 b-b*((sigma 1 a:ℤ)-a)
    have Dneg : D = -A := by unfold D A;ring
    have Dpos : 0 < D := by omega
    have f : C-D = (↑(q+1:ℕ):ℤ)*(B+D*((↑(q+1:ℕ):ℤ)-2)) := by
      rw [Dneg,Nat.cast_add,Nat.cast_one]
      linear_combination -fact
    have d0 : (↑(q+1:ℕ):ℤ) ≠ 0 := by positivity
    have small : (q+1)*sigma 1 v < sigma 1 u := by
      have lim := minus_cut neg (by exact_mod_cast ha0 : 0 < (a:ℤ))
        (by exact_mod_cast sigma_ge_self ha0 : (a:ℤ) ≤ sigma 1 a) (by omega : (0:ℤ)<q) eq
      exact_mod_cast lim
    have h := minus a b u v ha hb hb0 ho huv hvb Dpos (q+1) (by omega)
      ⟨_,f⟩ (by rw [show (a:ℤ)*sigma 1 u+a-sigma 1 a-((a:ℤ)*sigma 1 b-b*((sigma 1 a:ℤ)-a))= _ from f]
                exact Int.mul_ediv_cancel_left _ d0) small
    dsimp only at h
    rw [Nat.add_sub_cancel,pdef] at h
    exact h hq hq4 hv ⟨j,rfl⟩ rel hp4 hu ⟨i,rfl⟩ hp
  · have Cpos : 0 < C := by
      have h : (sigma 1 a:ℤ) < a*(sigma 1 u:ℤ)+a := by exact_mod_cast shift_pos hp hu hu0 i
      unfold C
      omega
    have h := plus a b u v ha hb hb0 ho huv hvb pos z hz dz
    have qdef : ((B+z)/(2*A)).toNat = q := by rw [rq,Int.toNat_natCast]
    dsimp only at h
    unfold B A at qdef
    rw [qdef,pdef] at h
    exact h (pos_cut eq Cpos pos hq1) hq hq4 hv ⟨j,rfl⟩ rel hp4 hu ⟨i,rfl⟩ hp

end OMA.R_oeis_a067803_R1_H2_R1
