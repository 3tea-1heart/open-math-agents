import OMAReductions.R_oeis_a067803_R1

-- Reduction oeis-a067803.R1.H1.R2 of step oeis-a067803.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a067803_R1_H1_R2

open ArithmeticFunction Finset

/-!
Write S for the divisor sum. The two tests below reconstruct the removed
primes from four smaller inputs a,b,u,v with u dividing a and v dividing b.
Neither test evaluates S on the original pair. The removed primes may occur
with multiplicity. After removing the remaining powers of p and q from a
and b, the coprime parts u,v determine the geometric-sum corrections.

Odd S(n). Write n = p²a and n+1 = qb. Here a is an odd square and every
odd prime of qb is 1 mod 4. For A = b(S(a)-a)-aS(b), elimination gives
    A p² + b S(u)(p+1) = S(b) + b S(v).
We can always arrange A ≠ 0. For fixed b, zero would prescribe (p+1)S(u).
Its ratio to S(n) has reduced numerator p+1 since S(p^(2k)) is 1 mod p+1.
Thus at most one p is bad, and the abundance bound supplies two. Test the
two signed square roots of the discriminant to recover p, then q.

Odd S(n+1). Write n = pa and n+1 = q²b, with b twice a square. All prime
factors of n are ±1 mod 8. Choose p with odd exponent. Complementary
divisors exclude 3 dividing n+1, and 2 is a nonsquare mod 3, so 3 does
not divide S(n). Hence p is 1 mod 3 and therefore 1 or 7 mod 24.
Now A is odd. With B = a S(v), C = a S(u)+a-S(a), elimination gives
    A q² + C = B(q+1).
The positive integer A+C has divisor d = q+1 with prescribed cofactor
B-A(d-2). Test these divisors to recover q, then p.

Both exclusions remain open. The checks below prove they suffice.
-/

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

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388245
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

private lemma large {n : ℕ} (h : 5*n+3 ≤ 2*sigma 1 n) : n ≠ 1 := by
  rintro rfl
  norm_num at h

private lemma two_primes {n : ℕ} (hn : n ≠ 0) (h : 5*n+3 ≤ 2*sigma 1 n) :
    ∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p ≠ r := by
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (large h)
  let u := n / p ^ n.factorization p
  have hu : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
  have hu1 : u ≠ 1 := by
    intro eq
    have hb := shift_pos hp hu (by omega) (n.factorization p)
    rw [show p^n.factorization p * u = n from Nat.ordProj_mul_ordCompl_eq_self _ _,eq] at hb
    simp at hb
    omega
  obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd hu1
  have du : u ∣ n := ⟨_,(mul_comm u _).trans (Nat.ordProj_mul_ordCompl_eq_self n p) |>.symm⟩
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩,r,Nat.mem_primeFactors.mpr
    ⟨hr,dr.trans du,hn⟩,fun eq => hu (eq.symm ▸ dr)⟩

private lemma component {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (he : Even (n.factorization p)) :
    ∃ x : ℕ, (p+1).Coprime x ∧ sigma 1 n = x*sigma 1 (n / p ^ n.factorization p) := by
  refine ⟨sigma 1 (p^n.factorization p),?_,?_⟩
  · obtain ⟨k,hk⟩ := even_iff_exists_two_mul.mp he
    rw [sigma_one_apply_prime_pow hp,hk,sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    obtain ⟨c, hc⟩ := geom_dvd_even_length p k
    rw [hc,show p*((p+1)*c)+1 = 1+(p*c)*(p+1) by ring,Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  · have cp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn)
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),
      Nat.ordProj_mul_ordCompl_eq_self]

-- Equal corrections force equal reduced numerators.
private lemma distinct {p r x y u v s : ℕ} (h : 0 < s)
    (hp : (p+1).Coprime x) (hr : (r+1).Coprime y) (hx : s=x*u) (hy : s=y*v)
    (eq : (p+1)*u=(r+1)*v) : p = r := by
  have mul : (p+1)*y=(r+1)*x := by
    apply Nat.eq_of_mul_eq_mul_right h
    calc
      _ = x*y*((p+1)*u) := by rw [hx]; ring
      _ = (r+1)*x*s := by rw [eq,hy];ring
  have d1 := hp.dvd_of_dvd_mul_right (show p+1 ∣ (r+1)*x from ⟨y,mul.symm⟩)
  have d2 := hr.dvd_of_dvd_mul_right (show r+1 ∣ (p+1)*y from ⟨x,mul⟩)
  exact Nat.succ.inj (Nat.dvd_antisymm d1 d2)

private lemma exponent {n p : ℕ} (hs : Odd (sigma 1 n)) (pm : p ∈ n.primeFactors)
    (h2 : p ≠ 2) : Even (n.factorization p) ∧ 2 ≤ n.factorization p := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp pm
  have hi := odd_component_even_exponent hn hs pm h2
  have hl : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using hd)
  exact ⟨hi,by obtain ⟨k,hk⟩ := hi;omega⟩

private lemma odd_ne_two {n p : ℕ} (hn : Odd n) (pm : p ∈ n.primeFactors) : p ≠ 2 := by
  have := Nat.dvd_of_mem_primeFactors pm
  have := Nat.odd_iff.mp hn
  rintro rfl
  omega

private lemma choose_prime {n b : ℕ} (hn : Odd n) (hs : Odd (sigma 1 n))
    (large : 5*n+3 ≤ 2*sigma 1 n) (hb : 0 < b) :
    ∃ p ∈ n.primeFactors, b*sigma 1 n ≠
      n*(b+sigma 1 b)+b*((p+1)*sigma 1 (n / p ^ n.factorization p)) := by
  have hn0 : 0 < n := by have := Nat.odd_iff.mp hn;omega
  obtain ⟨p,pm,r,rm,hpr⟩ := two_primes hn0.ne' large
  obtain ⟨x,hx,ex⟩ := component hn0.ne' (Nat.prime_of_mem_primeFactors pm)
    (exponent hs pm (odd_ne_two hn pm)).1
  obtain ⟨y,hy,ey⟩ := component hn0.ne' (Nat.prime_of_mem_primeFactors rm)
    (exponent hs rm (odd_ne_two hn rm)).1
  by_contra! H
  have he := (H p pm).symm.trans (H r rm)
  exact hpr (distinct (sigma_pos_iff.mpr hn0) hx hy ex ey
    (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)))

private lemma pair_three {m : ℕ} (hm : m%3=2) : 3 ∣ sigma 1 m := by
  have pair : 3 ∣ ∑ d ∈ m.divisors, (d+m/d) := by
    apply Finset.dvd_sum
    intro d hd
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have r : (d*(m/d))%3=2 := by rw [he,hm]
    rw [Nat.mul_mod] at r
    have : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
    rcases this with h|h|h <;> rw [h] at r <;> omega
  rw [sum_add_distrib,Nat.sum_div_divisors m (fun x => x)] at pair
  rw [sigma_one_apply]
  omega

private lemma successor_factor {n : ℕ} (hm : n%4=1) (big : 5*n+3 ≤ 2*sigma 1 n)
    (he : sigma 1 n=sigma 1 (n+1)+n) :
    ∃ q ∈ (n+1).primeFactors, 5 ≤ q ∧ ¬3 ∣ n+1 := by
  let m := (n+1)/2
  have hn := large big
  have h : n+1=2*m := by unfold m;omega
  have ho : ¬ 2 ∣ m := by omega
  have et : sigma 1 (n+1)=3*sigma 1 m := by
    rw [h,isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr ho),
      show sigma 1 2=3 from by
        norm_num [sigma_one_apply]]
  have h3 : ¬ 3 ∣ n+1 := by
    intro h3
    have := pair_three (m:=n) (by omega)
    omega
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have dq : q ∣ n+1 := d.trans ⟨2,by omega⟩
  have h2 : q ≠ 2 := by rintro rfl;contradiction
  have hq3 : q ≠ 3 := by rintro rfl;contradiction
  have := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dq,by omega⟩,by have := hq.two_le;omega,h3⟩

private lemma smaller_square {a : ℕ} (ha : Odd a) (hs : Odd (sigma 1 a)) :
    ∃ t : ℕ, a = t^2 := by
  have hn : a ≠ 0 := by have := Nat.odd_iff.mp ha;omega
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / 2),?_⟩
  have hfact : a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hn).symm
  rw [← Finset.prod_pow]
  refine hfact.trans (Finset.prod_congr rfl ?_)
  intro p pm
  obtain ⟨t,ht⟩ := odd_component_even_exponent hn hs pm (odd_ne_two ha pm)
  rw [← pow_mul,show a.factorization p / 2 * 2 = a.factorization p by omega]

private lemma half_square {b : ℕ} (hb : b%4=2) (hs : Odd (sigma 1 b)) :
    ∃ t : ℕ, b = 2*t^2 := by
  have h : b = 2*(b/2) := by omega
  have ho : Odd (b/2) := Nat.odd_iff.mpr (by omega)
  have hc : Nat.Coprime 2 (b/2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [h,isMultiplicative_sigma.map_mul_of_coprime hc] at hs
  obtain ⟨t,ht⟩ := smaller_square ho (Nat.odd_mul.mp hs).2
  exact ⟨t,by omega⟩

private lemma peel_two {n p : ℕ} (hs : Odd (sigma 1 n)) (pm : p ∈ n.primeFactors)
    (h2 : p ≠ 2) :
    ∃ a u : ℕ, 0 < a ∧ ¬p ∣ u ∧ (∃ i : ℕ, a=p^i*u) ∧ n=p^2*a ∧
    sigma 1 n = p^2*sigma 1 a+(p+1)*sigma 1 u ∧
    Odd (sigma 1 a) ∧ u = n / p ^ n.factorization p := by
  obtain ⟨hp,_,hn⟩ := Nat.mem_primeFactors.mp pm
  have h := (exponent hs pm h2).2
  let u := n / p ^ n.factorization p
  have hu : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
  let i := n.factorization p - 2
  let a := p^i*u
  have han : n=p^2*a := by
    unfold a
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h]
    exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have eq : sigma 1 n = p^2*sigma 1 a+(p+1)*sigma 1 u := by
    rw [han,← mul_assoc,← pow_add,Nat.add_comm 2 i,step_block hp hu,step_block hp hu]
    unfold a
    ring
  have hodd : Odd (sigma 1 a) := by
    have he : 2 ∣ (p+1)*sigma 1 u := dvd_mul_of_dvd_left
      (by have := Nat.odd_iff.mp (hp.odd_of_ne_two h2);omega) _
    have ho : Odd (p^2*sigma 1 a) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hs;omega)
    exact (Nat.odd_mul.mp ho).2
  exact ⟨a,u,Nat.pos_of_ne_zero (fun h => hn (by rw [han,h,mul_zero])),hu,
    ⟨i,rfl⟩,han,eq,hodd,rfl⟩

private lemma reconstruct {A B D p : ℤ} (ha : A ≠ 0) (h : A*p^2+B*(p+1)=D) :
    ∃ z : ℤ, z^2=B^2+4*A*(D-B) ∧ 2*A ∣ z-B ∧ (z-B)/(2*A) = p := by
  refine ⟨2*A*p+B,?_,⟨p,by ring⟩,?_⟩
  · linear_combination 4*A*h
  · rw [add_sub_cancel_right,Int.mul_ediv_cancel_left _ (mul_ne_zero (by decide) ha)]

private lemma first_poly {p q a b x y u v : ℤ}
    (hab : p^2*a+1=q*b) (hs : p^2*x+(p+1)*u=q*y+v+p^2*a) :
    (b*(x-a)-a*y)*p^2 + b*u*(p+1)=y+b*v := by
  linear_combination b*hs - y*hab

private lemma coeff_ne {a b p x y u : ℤ}
    (h : b*(p^2*x+(p+1)*u) ≠ p^2*a*(b+y)+b*((p+1)*u)) :
    b*(x-a)-a*y ≠ 0 := by
  intro hz
  apply h
  linear_combination p^2*hz

private lemma peel_one {n p : ℕ} (pm : p ∈ n.primeFactors) :
    ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ ¬p ∣ u ∧ (∃ i : ℕ, a=p^i*u) ∧ n=p*a ∧
    sigma 1 n = p*sigma 1 a+sigma 1 u := by
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp pm
  obtain ⟨i,u,hu,hu0,han⟩ := strip (t:=1) hn hp (by simpa using hd)
  rw [pow_one] at han
  refine ⟨p^i*u,u,Nat.mul_pos (pow_pos hp.pos _) hu0,hu0,hu,⟨i,rfl⟩,han,?_⟩
  rw [han,← mul_assoc,← pow_succ']
  exact step_block hp hu i

private lemma mod_four {b r : ℕ} (hr : Odd r) (h : (r*b)%4=2) : b%4=2 := by
  rw [Nat.mul_mod] at h
  have ho := Nat.odd_iff.mp hr
  rcases (show r%4=1 ∨ r%4=3 by omega) with he|he <;> rw [he] at h <;> omega

private lemma divisor_test {A B C q : ℤ} (h : A*q^2+C=B*(q+1)) (hc : 0 < C)
    (hb : 0 < B) (hq : 1 < q) :
    0 < A+C ∧ A+C = (q+1)*(B-A*(q-1)) := by
  have hf : A+C = (q+1)*(B-A*(q-1)) := by linear_combination h
  refine ⟨?_,hf⟩
  rcases le_or_gt A 0 with ha|ha
  · have h1 : A*(q-1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (by omega)
    rw [hf]
    exact mul_pos (by omega) (by omega)
  · omega

private lemma square_sieve {q t : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ t^2+1) :
    q%4=1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have h : IsSquare (-1 : ZMod q) := by
    refine ⟨t,?_⟩
    linear_combination -he
  have := ZMod.exists_sq_eq_neg_one_iff.mp h
  have := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  omega

private lemma twice_sieve {p n s : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hd : p ∣ n) (h : n+1=2*s^2) : p%8=1 ∨ p%8=7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff h2).mp
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hs : (n:ZMod p)+1=2*(s:ZMod p)^2 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      congrArg (fun k : ℕ => (k:ZMod p)) h
  rw [he] at hs
  refine ⟨2*(s:ZMod p),?_⟩
  linear_combination 2*hs

private lemma odd_power_prime {n : ℕ} (hn : Odd n) (hs : ¬ Odd (sigma 1 n)) :
    ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn;omega
  by_contra h
  apply hs
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0]
  simp only [mul_one]
  have hodd (p : ℕ) (pm : p ∈ n.primeFactors) :
      Odd (∑ i ∈ range (n.factorization p+1),p^i) := by
    have he : Even (n.factorization p) :=
      Nat.not_odd_iff_even.mp fun h1 => h ⟨p,pm,h1⟩
    obtain ⟨k,hk⟩ := even_iff_exists_two_mul.mp he
    have hp := (Nat.prime_of_mem_primeFactors pm).odd_of_ne_two (odd_ne_two hn pm)
    have d : 2 ∣ ∑ i ∈ range (2*k),p^i :=
      (show 2 ∣ p+1 by have := Nat.odd_iff.mp hp;omega).trans (geom_dvd_even_length p k)
    rw [hk,sum_range_succ]
    exact (even_iff_two_dvd.mpr d).add_odd hp.pow
  suffices ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      Odd (∏ p ∈ S, ∑ i ∈ range (n.factorization p+1),p^i) from this _ (by rfl)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro sub
    rw [prod_insert hp]
    exact (hodd p (sub (mem_insert_self _ _))).mul
      (ih ((Finset.subset_insert _ _).trans sub))

/-- Exclude the primes reconstructed via the signed discriminant roots. -/
def H1 : Prop :=
  ∀ (a b u v : ℕ), Odd a → (∃ t : ℕ, a=t^2) → b%4=2 → ¬3 ∣ b →
    (∀ r ∈ b.primeFactors, r ≠ 2 → r%4=1) →
    u ∣ a → v ∣ b →
    let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
    let B := (b:ℤ)*sigma 1 u
    let D := (sigma 1 b:ℤ)+b*(sigma 1 v:ℤ)
    A ≠ 0 → ∀ z : ℤ, z^2=B^2+4*A*(D-B) → 2*A ∣ z-B →
    let p := ((z-B)/(2*A)).toNat
    let q := (p^2*a+1)/b
    p.Prime → Odd p → ¬p ∣ u → (∃ i : ℕ, a=p^i*u) →
    p^2*a+1=q*b → 5 ≤ q → q%4=1 → ¬q ∣ v → (∃ j : ℕ, b=q^j*v) → ¬q.Prime

/-- Exclude the primes reconstructed via the positive divisor test. -/
def H2 : Prop :=
  ∀ (a b u v : ℕ), Odd a → b%4=2 → (∃ t : ℕ, b=2*t^2) → ¬3 ∣ b →
    (∀ r ∈ a.primeFactors, r%8=1 ∨ r%8=7) →
    u ∣ a → v ∣ b →
    let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
    let B := (a:ℤ)*sigma 1 v
    let C := (a:ℤ)*sigma 1 u+a-sigma 1 a
    Odd A → 0 < C → 0 < A+C → ∀ d : ℕ, 6 ≤ d → (d:ℤ) ∣ A+C →
    (A+C)/d = B-A*(d-2:ℤ) →
    let q := d-1
    let p := (q^2*b-1)/a
    q.Prime → ¬q ∣ v → (∃ j : ℕ, b=q^j*v) →
    p*a+1=q^2*b → (p%24=1 ∨ p%24=7) → ¬p ∣ u → (∃ i : ℕ, a=p^i*u) → ¬p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1.H1 := by
  intro first second n hn hm big he
  obtain ⟨q,qm,hq5,h3⟩ := successor_factor hm big he
  have hq := Nat.prime_of_mem_primeFactors qm
  have hqo := hq.odd_of_ne_two (by omega)
  have hm2 : (n+1)%4=2 := by omega
  by_cases hs : Odd (sigma 1 n)
  · obtain ⟨b,v,hb0,_,hv,hvb,hbn,hy⟩ := peel_one qm
    obtain ⟨p,pm,cut⟩ := choose_prime hn hs big hb0
    have hp := Nat.prime_of_mem_primeFactors pm
    have hpo := hp.odd_of_ne_two (odd_ne_two hn pm)
    obtain ⟨a,u,_,hu,hua,han,hx,ho,huval⟩ := peel_two hs pm (odd_ne_two hn pm)
    have ha := (Nat.odd_mul.mp (han ▸ hn : Odd (p^2*a))).2
    have hb := mod_four hqo (hbn ▸ hm2 : (q*b)%4=2)
    have n3 : ¬3 ∣ b := fun h => h3 (hbn.symm ▸ dvd_mul_of_dvd_right h q)
    have rela : p^2*a+1=q*b := by rw [← han,hbn]
    have rels : p^2*sigma 1 a+(p+1)*sigma 1 u=q*sigma 1 b+sigma 1 v+p^2*a := by
      rw [← hx,← hy,← han,he]
    let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
    let B := (b:ℤ)*sigma 1 u
    let D := (sigma 1 b:ℤ)+b*(sigma 1 v:ℤ)
    have ne : A ≠ 0 := by
      rw [← huval,hx,han] at cut
      exact coeff_ne (p:=p) (u:=sigma 1 u) (by exact_mod_cast cut)
    have eq : A*(p:ℤ)^2+B*(p+1)=D :=
      first_poly (q:=q) (by exact_mod_cast rela) (by exact_mod_cast rels)
    obtain ⟨z,hz,dz,ep⟩ := reconstruct ne eq
    have pdef : ((z-B)/(2*A)).toNat = p := by rw [ep,Int.toNat_natCast]
    have qdef : (p^2*a+1)/b=q := Nat.div_eq_of_eq_mul_left hb0 rela
    obtain ⟨t,ht⟩ := smaller_square ha ho
    have sq : n+1=(p*t)^2+1 := by rw [han,ht];ring
    have q4 := square_sieve hq (by omega) (sq ▸ Nat.dvd_of_mem_primeFactors qm : q ∣ (p*t)^2+1)
    have b4 : ∀ r ∈ b.primeFactors, r ≠ 2 → r%4=1 := by
      intro r rm hr
      apply square_sieve (Nat.prime_of_mem_primeFactors rm) hr (t:=p*t)
      rw [← sq,hbn]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors rm) _
    have h := first a b u v ha ⟨t,ht⟩ hb n3 b4
      (by obtain ⟨i,hi⟩ := hua;exact ⟨_,hi.trans (mul_comm _ _)⟩)
      (by obtain ⟨j,hj⟩ := hvb;exact ⟨_,hj.trans (mul_comm _ _)⟩) ne z hz dz
    dsimp only at h
    unfold B A at pdef
    rw [pdef,qdef] at h
    exact h hp hpo hu hua rela hq5 q4 hv hvb hq

  · have hsk : Odd (sigma 1 (n+1)) := by
      have h := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hs)
      apply Nat.odd_iff.mpr
      omega
    obtain ⟨p,pm,hodd⟩ := odd_power_prime hn hs
    have hp := Nat.prime_of_mem_primeFactors pm
    obtain ⟨a,u,ha0,hu0,hu,hua,han,hx⟩ := peel_one pm
    obtain ⟨b,v,hb0,hv,hvb,hbn,hy,ho,_⟩ := peel_two hsk qm (by omega)
    have ha := (Nat.odd_mul.mp (han ▸ hn : Odd (p*a))).2
    have hb := mod_four (show Odd (q^2) from hqo.pow) (hbn ▸ hm2 : (q^2*b)%4=2)
    have n3 : ¬3 ∣ b := fun h => h3 (hbn.symm ▸ dvd_mul_of_dvd_right h (q^2))
    have rela : p*a+1=q^2*b := by rw [← han,hbn]
    have rels : p*sigma 1 a+sigma 1 u=q^2*sigma 1 b+(q+1)*sigma 1 v+p*a := by
      rw [← hx,← hy,← han,he]
    let A := (b:ℤ)*((sigma 1 a:ℤ)-a)-a*(sigma 1 b:ℤ)
    let B := (a:ℤ)*sigma 1 v
    let C := (a:ℤ)*sigma 1 u+a-sigma 1 a
    have odd : Odd A := by
      have ba : Even b := Nat.even_iff.mpr (by omega)
      unfold A
      exact ((show Even (b:ℤ) by exact_mod_cast ba).mul_right _).sub_odd
        (show Odd ((a:ℤ)*sigma 1 b) by exact_mod_cast ha.mul ho)
    have hc : 0 < C := by
      have ht : sigma 1 a < a*sigma 1 u+a := by
        obtain ⟨i,hi⟩ := hua
        rw [hi]
        exact shift_pos hp hu hu0 i
      unfold C
      omega
    have hy0 : 0 < v := Nat.pos_of_ne_zero (fun h => hv (h.symm ▸ dvd_zero q))
    have hb1 : 0 < B := by
      unfold B
      exact_mod_cast Nat.mul_pos ha0 (show 0 < sigma 1 v from sigma_pos_iff.mpr hy0)
    have eq : A*(q:ℤ)^2+C=B*(q+1) :=
      quadratic (p:=p) (by exact_mod_cast rela) (by exact_mod_cast rels)
    obtain ⟨hAC,f⟩ := divisor_test eq hc hb1 (by omega)
    have df : A+C = (↑(q+1:ℕ):ℤ)*(B-A*((↑(q+1:ℕ):ℤ)-2)) := by
      rw [Nat.cast_add,Nat.cast_one,show (q:ℤ)+1-2=q-1 by ring]
      exact f
    have dd : (A+C)/(↑(q+1:ℕ):ℤ) = B-A*((↑(q+1:ℕ):ℤ)-2) := by
      rw [df,Int.mul_ediv_cancel_left _ (by positivity)]
    have pdef : (q^2*b-1)/a=p := Nat.div_eq_of_eq_mul_left ha0 (by omega)
    obtain ⟨t,ht⟩ := half_square hb ho
    have ss : n+1=2*(q*t)^2 := by rw [hbn,ht];ring
    have all8 : ∀ r ∈ n.primeFactors, r%8=1 ∨ r%8=7 := by
      intro r rm
      exact twice_sieve (Nat.prime_of_mem_primeFactors rm) (odd_ne_two hn rm)
        (Nat.dvd_of_mem_primeFactors rm) ss
    have nmod : ¬3 ∣ n := by
      intro hd
      have := all8 3 (Nat.mem_primeFactors.mpr ⟨by decide,hd,by omega⟩)
      omega
    have sk3 : 3 ∣ sigma 1 (n+1) := by
      have hh : ¬2 ∣ (q*t)^2 := by omega
      rw [ss,isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr hh),
        show sigma 1 2=3 from by norm_num [sigma_one_apply]]
      exact dvd_mul_right _ _
    have ns3 : ¬3 ∣ sigma 1 n := by omega
    have pr3 : p%3 ≠ 2 := by
      intro e
      exact ns3 ((by omega : 3 ∣ p+1).trans (add_one_dvd_sigma (by omega) pm hodd))
    have nd3 : ¬3 ∣ p := fun e => nmod (e.trans (Nat.dvd_of_mem_primeFactors pm))
    have p24 : p%24=1 ∨ p%24=7 := by have := all8 p pm;omega
    have a8 : ∀ r ∈ a.primeFactors, r%8=1 ∨ r%8=7 := by
      intro r rm
      have d : a ∣ n := ⟨p,by rw [han,mul_comm]⟩
      exact all8 r (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors rm,
        (Nat.dvd_of_mem_primeFactors rm).trans d,by omega⟩)
    have h := second a b u v ha hb ⟨t,ht⟩ n3 a8
      (by obtain ⟨i,hi⟩ := hua;exact ⟨_,hi.trans (mul_comm _ _)⟩)
      (by obtain ⟨j,hj⟩ := hvb;exact ⟨_,hj.trans (mul_comm _ _)⟩) odd hc hAC (q+1)
      (by omega) ⟨_,df⟩ dd
    dsimp only at h
    rw [Nat.add_sub_cancel,pdef] at h
    exact h hq hv hvb rela p24 hu hua hp

end OMA.R_oeis_a067803_R1_H1_R2
