import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

-- Reduction OeisA245212.conjecture.R1.H2.R2.H1.R1.H1.R1 of step OeisA245212.conjecture.R1.H2.R2.H1.R1.H1
-- Credit: @a458312

namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H1_R1

/- The case of two distinct primes has a finite test. For p ≤ q collect
terms of degree four in q and use the exact quotient for the sole possible q.
If k ≥ 320, a bound polynomial in k for both p and q contradicts 2^(k+1) ≤ F.
The number of prime factors is even by the inherited condition modulo 16. -/

/-- A positive integral root of this quartic is determined by the leading two coefficients. -/
lemma root_interval {q h b c : ℕ} (hq : 1 < q) (hb : 0 < b)
    (e : h*q^4 = b*(4*q^3+3*q^2+2*q+1) + c*(q^3+q^2+q+1)) :
    0 < h ∧ (q-1)*h < 4*b+c ∧ q = (4*b+c)/h+1 := by
  have hp : 0 < h := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at e
    exact (by positivity : 0 < b*(4*q^3+3*q^2+2*q+1) + c*(q^3+q^2+q+1)).ne e)
  have lower : (q-1)*h < 4*b+c := by
    apply (Nat.mul_lt_mul_right (show 0 < q^4 by positivity)).mp
    rw [mul_assoc, e]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [hr, Nat.add_sub_cancel_left]
    have gap : 0 < b*r^3 + 4*b*r^2 + 6*b*r + 4*b + c := by positivity
    linarith only [gap]
  have upper : (4*b+c)/h < q := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.mul_lt_mul_right (show 0 < q^3 by positivity)).mp
    have gap : 0 < b*(3*q^2+2*q+1) + c*(q^2+q+1) := by positivity
    linarith only [e,gap]
  have lo := (Nat.le_div_iff_mul_le hp).mpr lower.le
  exact ⟨hp,lower,by omega⟩

lemma quartic {q a b c : ℕ} (hq : 1 < q) (hb : 0 < b)
    (e : a*(5*q^4) =
      b*(1+2*q+3*q^2+4*q^3+5*q^4) + c*(1+q+q^2+q^3+q^4)) :
    let h := 5*a-(5*b+c)
    0 < h ∧ (q-1)*h < 4*b+c ∧ q = (4*b+c)/h+1 := by
  let z := b*(4*q^3+3*q^2+2*q+1) + c*(q^3+q^2+q+1)
  have hh : 5*a*q^4 = (5*b+c)*q^4 + z := by
    unfold z
    linarith only [e]
  apply root_interval hq hb
  rw [Nat.sub_mul, hh, Nat.add_sub_cancel_left]

lemma prime_bounds {p f s : ℕ} (h : 5 ≤ p) (e : f = 1+2*p+3*p^2+4*p^3+5*p^4)
    (g : s = 1+p+p^2+p^3+p^4) :
    0 < s ∧ s ≤ 2*p^4 ∧ 5*p^4 < f ∧ f ≤ 6*p^4 ∧ f ≤ 5*p^4+5*p^3 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  rw [e,g,hr]
  have z := Nat.zero_le r
  have z2 := Nat.zero_le (r^2)
  have z3 := Nat.zero_le (r^3)
  have z4 := Nat.zero_le (r^4)
  refine ⟨by positivity,?_,?_,?_,?_⟩ <;> linarith only [z,z2,z3,z4]

lemma left_small {u p q f g s t : ℕ} (hp : 5 ≤ p) (ho : p ≤ q)
    (sp : s ≤ 2*p^4) (sq : t ≤ 2*q^4)
    (fp : f ≤ 5*p^4+5*p^3) (fq : g ≤ 5*q^4+5*q^3)
    (gc : g ≤ 6*q^4) (fa : 5*p^4 ≤ f) (ga : 5*q^4 ≤ g)
    (h : 5*p^4*(5*q^4)-s*t < u*(f*g-5*p^4*(5*q^4))) :
    p < 4*u := by
  by_contra! hbig
  have hn := hbig.trans ho
  have bound : ∀ l r : ℕ, 4*u ≤ l → r ≤ 5*l^4+5*l^3 →
      4*u*r ≤ (4*u*5+5)*l^4 := by
    intro l r hl hr
    have h1 := Nat.mul_le_mul_left (4*u) hr
    have h2 := Nat.mul_le_mul_right (5*l^3) hl
    linarith only [h1,h2]
  have step1 := Nat.mul_le_mul_right g (bound p f hbig fp)
  have step2 := Nat.mul_le_mul_left (5*p^4) (bound q g hn fq)
  have step3 := Nat.mul_le_mul_left (5*p^4) gc
  have step4 := Nat.mul_le_mul sp sq
  have step5 := Nat.mul_le_mul fa ga
  have hq : 0 < q := by omega
  have fact : 0 < p^4*q^4 := by positivity
  have hst : s*t ≤ 5*p^4*(5*q^4) := by linarith only [step4,fact]
  rw [Nat.sub_lt_iff_lt_add hst, Nat.mul_sub] at h
  have fact' := Nat.sub_add_cancel (Nat.mul_le_mul_left u step5)
  linarith only [step1,step2,step3,step4,h,fact,fact']

lemma grows {u : ℕ} (hu : 321 ≤ u) : 25600^5*u^24 < 2^u := by
  induction u,hu using Nat.le_induction with
  | base => decide +kernel
  | succ u hu ih =>
    have step := Nat.pow_le_pow_left (show 321*(u+1) ≤ 322*u by omega) 24
    rw [mul_pow, mul_pow] at step
    have ratio : (322:ℕ)^24 ≤ 2*321^24 := by decide +kernel
    have hu' : (u+1)^24 ≤ 2*u^24 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (321:ℕ)^24 by positivity)
      exact step.trans (by
        have h := Nat.mul_le_mul_right (u^24) ratio
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
    have h := Nat.mul_le_mul_left (25600^5) hu'
    rw [pow_succ 2 u]
    linarith only [h,ih]

lemma denominator {k d a f s h : ℕ} (hd : 0 < d) (hs : s ≤ f)
    (defh : h = 5*(d*(k+1)*a)-(5*((d*k+1)*f)+(d-1)*s)) (hh : 0 < h) :
    d ≤ h + 5*f := by
  let z := 5*((k+1)*a)
  let w := 5*k*f+s
  have he : h + (5*f) + d*w = d*z + s := by
    have hp := hh
    rw [defh] at hp
    have hab : 5*((d*k+1)*f)+(d-1)*s ≤ 5*(d*(k+1)*a) := by omega
    have he := Nat.sub_add_cancel hab
    have hd' := congrArg (fun x => x*s) (Nat.sub_add_cancel hd)
    unfold z w
    linarith only [he,hd',defh]
  have hw : w < z := by
    by_contra! hle
    have e := Nat.mul_le_mul_left d hle
    omega
  have e := Nat.mul_le_mul_left d (show w+1 ≤ z from hw)
  rw [Nat.mul_add, mul_one] at e
  omega

lemma right_small {k d f s h q : ℕ} (hd : 0 < d) (hs : s ≤ f)
    (big : 10*f ≤ d) (he : d ≤ h + 5*f)
    (hq : (q-1)*h < 4*((d*k+1)*f)+(d-1)*s) :
    q ≤ 10*(k+1)*f := by
  have qh := Nat.mul_le_mul_left (q-1) (show d ≤ 2*h by omega)
  have f1 := Nat.mul_le_mul_right f (show d*k+1 ≤ d*(k+1) by
    rw [Nat.mul_add, mul_one]
    omega)
  have f2 := Nat.mul_le_mul (show d-1 ≤ d*(k+1) by
    rw [Nat.mul_add, mul_one]
    omega) hs
  have bound : q-1 < 10*(k+1)*f := by
    apply (Nat.mul_lt_mul_right hd).mp
    linarith only [qh,hq,f1,f2]
  omega

lemma exponent_small {k p q f g s : ℕ} (hp : p < 4*(k+1)) (hf : f ≤ 6*p^4)
    (hg : g ≤ 6*q^4) (hs : s ≤ f)
    (low : 2^(k+1) ≤ f*g)
    (den : 2^(k+1) ≤ 5*(2^(k+1)*(k+1)*(5*p^4))-
      (5*((2^(k+1)*k+1)*f)+(2^(k+1)-1)*s) + 5*f)
    (qsmall : (q-1)*(5*(2^(k+1)*(k+1)*(5*p^4))-
      (5*((2^(k+1)*k+1)*f)+(2^(k+1)-1)*s)) <
      4*((2^(k+1)*k+1)*f)+(2^(k+1)-1)*s) : k < 320 := by
  by_contra! h
  have hu : 321 ≤ k+1 := by omega
  have giant := grows hu
  have fbound : f ≤ 1536*(k+1)^4 := by
    have e := Nat.pow_le_pow_left hp.le 4
    linarith only [e,hf]
  have big : 10*f ≤ 2^(k+1) := by
    apply le_trans _ giant.le
    have z := Nat.pow_le_pow_right (show 0 < k+1 by omega) (show 4 ≤ 24 by decide)
    linarith only [fbound,z,Nat.zero_le ((k+1)^24)]
  have qlim := right_small (Nat.two_pow_pos _) hs big den qsmall
  have qc : q ≤ 25600*(k+1)^5 := by
    have r := Nat.mul_le_mul_left (10*(k+1)) fbound
    linarith only [qlim,r,Nat.zero_le ((k+1)^5)]
  have gc := hg.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left qc 4))
  have hi := Nat.mul_le_mul fbound gc
  have whole : f*g ≤ 25600^5*(k+1)^24 := by
    linarith only [hi,Nat.zero_le ((k+1)^24)]
  exact (not_lt.mpr (low.trans whole)) giant

lemma linear_moment {k d a f s : ℕ} (p : 0 < d) (hs : s ≤ a) (hf : a < f)
    (bal : d*(a-s-k*(f-a)) = a-s+(f-a)) :
    d ≤ f ∧ d*(k+1)*a = (d*k+1)*f + (d-1)*s := by
  have pos : 0 < a-s-k*(f-a) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at bal
    omega
  have u := Nat.sub_add_cancel hs
  have v := Nat.sub_add_cancel hf.le
  have w := Nat.sub_add_cancel (show k*(f-a) ≤ a-s by omega)
  have pd := Nat.sub_add_cancel (show 1 ≤ d from p)
  have hdf := Nat.mul_le_mul_left d (show 1 ≤ a-s-k*(f-a) from pos)
  rw [mul_one] at hdf
  refine ⟨by omega,?_⟩
  have e1 := congrArg (fun z : ℕ => d*z) u
  have e2 := congrArg (fun z : ℕ => d*k*z) v
  have e3 := congrArg (fun z : ℕ => d*z) w
  have e4 := congrArg (fun z : ℕ => z*s) pd
  linarith only [e1,e2,e3,e4,u,v,bal]

/- Residue filters remove inadmissible pairs before the integer division. -/
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
lemma finite_grid {k p q : ℕ} (hk : 4 ≤ k) (kb : k < 320) (hp : 5 ≤ p)
    (hk2 : k%2 = 0) (hk3 : k%3 ≠ 2) (hp2 : p%2 = 1) (hp3 : p%3 ≠ 0)
    (pb : p < 4*(k+1)) (ho : p ≤ q) :
    let d := 2^(k+1)
    let a := d*(k+1)*(5*p^4)
    let b := (d*k+1)*(1+2*p+3*p^2+4*p^3+5*p^4)
    let c := (d-1)*(1+p+p^2+p^3+p^4)
    let h := 5*a-(5*b+c)
    0 < h → q = (4*b+c)/h+1 →
    a*(5*q^4) ≠ b*(1+2*q+3*q^2+4*q^3+5*q^4) + c*(1+q+q^2+q^3+q^4) := by
  let check := fun k p : ℕ =>
    let d := 2^(k+1)
    let a := d*(k+1)*(5*p^4)
    let b := (d*k+1)*(1+2*p+3*p^2+4*p^3+5*p^4)
    let c := (d-1)*(1+p+p^2+p^3+p^4)
    let h := 5*a-(5*b+c)
    let t := (4*b+c)/h+1
    h == 0 || decide (t < p) ||
      a*(5*t^4) != b*(1+2*t+3*t^2+4*t^3+5*t^4) + c*(1+t+t^2+t^3+t^4)
  have hc : (List.range' 4 316).all (fun i =>
      (i%2 != 0 || i%3 == 2) ||
      (List.range' 5 (2*(i+1)-2) 2).all (fun j => j%3 == 0 || check i j)) = true := by
    unfold check
    decide +kernel
  have mk : k ∈ List.range' 4 316 :=
    List.mem_range'.mpr ⟨k-4,by omega,by omega⟩
  have mp : p ∈ List.range' 5 (2*(k+1)-2) 2 :=
    List.mem_range'.mpr ⟨(p-5)/2,by omega,by omega⟩
  have t := List.all_eq_true.mp hc k mk
  simp only [hk2, bne_self_eq_false, Bool.false_or, beq_eq_false_iff_ne.mpr hk3] at t
  have hm := List.all_eq_true.mp t p mp
  rw [beq_eq_false_iff_ne.mpr hp3, Bool.false_or] at hm
  dsimp only [check] at hm
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hm
  dsimp only
  intro hh he
  subst q
  exact hm.resolve_left (fun h => h.elim hh.ne' (Nat.not_lt.mpr ho))

lemma pair_impossible {p q k : ℕ}
    (hp : 5 ≤ p) (ho : p ≤ q)
    (hk : 4 ≤ k) (hk2 : k%2 = 0) (hk3 : k%3 ≠ 2) (hp2 : p%2 = 1) (hp3 : p%3 ≠ 0) :
    let a := 5*p^4*(5*q^4)
    let f := (1+2*p+3*p^2+4*p^3+5*p^4)*(1+2*q+3*q^2+4*q^3+5*q^4)
    let s := (1+p+p^2+p^3+p^4)*(1+q+q^2+q^3+q^4)
    k = (a-s)/(f-a) → 2^(k+1)*(a-s-k*(f-a)) ≠ a-s+(f-a) := by
  let f := 1+2*p+3*p^2+4*p^3+5*p^4
  let g := 1+2*q+3*q^2+4*q^3+5*q^4
  let s := 1+p+p^2+p^3+p^4
  let t := 1+q+q^2+q^3+q^4
  let d := 2^(k+1)
  let a := 5*p^4*(5*q^4)
  have hq := hp.trans ho
  obtain ⟨_,sp,fp,fb,fy⟩ := prime_bounds (f:=f) (s:=s) hp rfl rfl
  obtain ⟨_,sq,gq,gb,gy⟩ := prime_bounds (f:=g) (s:=t) hq rfl rfl
  have ps : s ≤ 5*p^4 := sp.trans (Nat.mul_le_mul_right _ (by decide))
  have qt : t ≤ 5*q^4 := sq.trans (Nat.mul_le_mul_right _ (by decide))
  have sf := ps.trans fp.le
  have hf : a < f*g := by
    exact (Nat.mul_lt_mul_of_pos_right fp (show 0 < 5*q^4 by positivity)).trans_le
      (Nat.mul_le_mul_left f gq.le)
  dsimp only
  intro hk' bal
  change k = (a-s*t)/(f*g-a) at hk'
  change d*(a-s*t-k*(f*g-a)) = a-s*t+(f*g-a) at bal
  have raw : a-s*t < (k+1)*(f*g-a) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < f*g-a)).mp (by omega)
  have pb := left_small hp ho sp sq fy gy gb fp.le gq.le raw
  have hd : 0 < d := Nat.two_pow_pos _
  obtain ⟨hl,he⟩ := linear_moment hd (Nat.mul_le_mul ps qt) hf bal
  let A := d*(k+1)*(5*p^4)
  let B := (d*k+1)*f
  let C := (d-1)*s
  have fq : 0 < f := (Nat.zero_le _).trans_lt fp
  have e : A*(5*q^4) =
      B*(1+2*q+3*q^2+4*q^3+5*q^4) + C*(1+q+q^2+q^3+q^4) := by
    change A*(5*q^4) = B*g + C*t
    unfold A B C
    simpa only [a,mul_assoc] using he
  obtain ⟨hh,hbound,unique⟩ := quartic (show 1 < q by omega) (show 0 < B by unfold B; positivity) e
  have den := denominator hd sf (a:=5*p^4) (k:=k) rfl hh
  have kb := exponent_small pb fb gb sf hl den hbound
  exact finite_grid hk kb hp hk2 hk3 hp2 hp3 pb ho hh unique e

lemma support_count {v : ℕ} (hs : Squarefree v) :
    (v^2).divisors.card = 3^v.primeFactors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ hs.ne_zero),
    Nat.primeFactors_pow _ (show 2 ≠ 0 by decide)]
  apply Eq.trans _ (show (∏ _p ∈ v.primeFactors, (3:ℕ)) = 3^v.primeFactors.card by simp)
  apply Finset.prod_congr rfl
  intro p hp
  have he := Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)
  simp [Nat.factorization_pow, he]

lemma many {v : ℕ} (hs : Squarefree v) (hv : 1 < v)
    (ht : (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16])
    (exclude : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≤ q → v ≠ p*q) :
    4 ≤ v.primeFactors.card ∧ Even v.primeFactors.card := by
  rw [support_count hs] at ht
  have h4 : 3^v.primeFactors.card ≡ 1 [MOD 4] := by
    refine (ht.of_dvd (show 4 ∣ 16 by decide)).trans ?_
    split <;> decide
  have ev : Even v.primeFactors.card := by
    by_contra hn
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp hn
    rw [hj,pow_succ,pow_mul] at h4
    have hc : (3^2)^j ≡ 1 [MOD 4] := by
      simpa only [one_pow] using (show 3^2 ≡ 1 [MOD 4] by decide).pow j
    exact (by decide : ¬ (1*3 : ℕ) ≡ 1 [MOD 4]) ((hc.mul_right 3).symm.trans h4)
  refine ⟨?_,ev⟩
  have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hv)
  by_contra! h
  obtain ⟨j,hj⟩ := ev
  have eq : v.primeFactors.card = 2 := by omega
  obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp eq
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors (n:=v) (by rw [he]; simp)
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors (n:=v) (by rw [he]; simp)
  have prod := Nat.prod_primeFactors_of_squarefree hs
  rw [he,Finset.prod_pair hpq] at prod
  rcases le_total p q with l|l
  · exact exclude p q hp hq l prod.symm
  · exact exclude q p hq hp l (prod.symm.trans (mul_comm p q))

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- The multiplicative moment expression also occurs in the reductions by
DomTheDeveloper and Anmol Sahu. The two 2-adic conditions are inherited.
Source: https://github.com/lefttosolve2/open-math-agents/blob/422a96c86056691d948539ce1c40a275e5a9d5be/reductions/OeisA245212.conjecture.R1.H2.R2.H1.R1.lean

Remove the prime 3 if present. The only possible exponents in that case would
be 1 and 2, which are ruled out at 5 and 3 respectively. If 3 is absent,
lifting the exponent for 4^t gives evenness and a further residue restriction. -/

set_option maxHeartbeats 8000000 in
lemma necessary {k v : ℕ} (hs : Squarefree v) (hv : 1 < v) (hk : 1 ≤ k)
    (ho : Odd v)
    (ht : (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16]) :
    let m := v^4
    let x := m*m.divisors.card-σ 1 m
    let y := (∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card
    k = x/y → 2^(k+1)*(x-k*y) = x+y →
    ¬3 ∣ v ∧ Even k ∧ 4 ≤ k ∧ 3 ∣ k+1+v ∧
      4 ≤ v.primeFactors.card ∧ Even v.primeFactors.card := by
  let weight (n : ℕ) := ∑ d ∈ n.divisors, d*d.divisors.card
  let A (v : ℕ) := v^4*(v^4).divisors.card
  let F (v : ℕ) := weight (v^4)
  let S (v : ℕ) := σ 1 (v^4)

  have weight_mul {a b : ℕ} (h : a.Coprime b) :
      weight (a*b) = weight a * weight b := by
    let W : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
    have hw : W.IsMultiplicative :=
      (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
    have hW (n : ℕ) : W n = weight n := by
      simp only [W, weight, mul_zeta_apply, pmul_apply, id_apply, sigma_zero_apply]
    simpa only [hW] using hw.map_mul_of_coprime h

  have prodA {a b : ℕ} (h : a.Coprime b) : A (a*b) = A a * A b := by
    unfold A
    rw [mul_pow, (h.pow 4 4).card_divisors_mul]
    ring

  have prodF {a b : ℕ} (h : a.Coprime b) : F (a*b) = F a * F b := by
    unfold F
    rw [mul_pow, weight_mul (h.pow 4 4)]

  have prodS {a b : ℕ} (h : a.Coprime b) : S (a*b) = S a * S b := by
    unfold S
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (h.pow 4 4)]

  have one : A 1 = 1 ∧ F 1 = 1 ∧ S 1 = 1 := by
    simp [A,F,S,weight]

  have at_prime {p : ℕ} (hp : p.Prime) :
      A p = 5*p^4 ∧ F p = 1+2*p+3*p^2+4*p^3+5*p^4 ∧ S p = 1+p+p^2+p^3+p^4 := by
    refine ⟨?_,?_,?_⟩
    · unfold A
      rw [Nat.divisors_prime_pow hp 4, card_map, card_range, mul_comm]
    · unfold F weight
      rw [Nat.sum_divisors_prime_pow hp]
      simp only [Nat.divisors_prime_pow hp, card_map, card_range]
      norm_num [Finset.sum_range_succ]
      ring
    · unfold S
      rw [sigma_apply_prime_pow hp]
      norm_num [Finset.sum_range_succ]

  have three : A 3 = 405 ∧ F 3 = 547 ∧ S 3 = 121 := by
    simpa using at_prime Nat.prime_three

  have induct_root {Q : ℕ → Prop} (oneCase : Q 1)
      (step : ∀ p x, Nat.Prime p → Nat.Coprime p x → Squarefree x →
        ¬3 ∣ p → ¬3 ∣ x → Q x → Q (p*x))
      (v : ℕ) (hs : Squarefree v) (hv : ¬3 ∣ v) : Q v := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      by_cases h : v = 1
      · exact h.symm ▸ oneCase
      obtain ⟨p,hp,x,rfl⟩ := Nat.exists_prime_and_dvd h
      have xpos : 0 < x := Nat.pos_of_ne_zero hs.of_mul_right.ne_zero
      have lt : x < p*x := by nlinarith [hp.two_le]
      have hn : ¬3 ∣ x := fun hd => hv (dvd_mul_of_dvd_right hd _)
      exact step p x hp (Nat.coprime_of_squarefree_mul hs) hs.of_mul_right
        (fun hd => hv (dvd_mul_of_dvd_left hd _)) hn (ih x lt hs.of_mul_right hn)

  have prime_mod_three {p : ℕ} (hp : p.Prime) (hn : ¬3 ∣ p) :
      ¬3 ∣ A p ∧ 3 ∣ F p ∧ ¬3 ∣ S p ∧ S p ≡ p * A p [MOD 3] := by
    obtain ⟨a,f,s⟩ := at_prime hp
    rw [a,f,s]
    simp only [Nat.dvd_iff_mod_eq_zero, Nat.ModEq] at hn ⊢
    have h : p%3 = 1 ∨ p%3 = 2 := by omega
    rcases h with h | h <;> simp only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, h]
      <;> decide

  have prime_mod_five {p : ℕ} (hp : p.Prime) (h : 5 ∣ S p) :
      5 ∣ F p ∧ ¬25 ∣ S p := by
    obtain ⟨_,f,s⟩ := at_prime hp
    rw [s] at h
    rw [f,s]
    have h25 : p ≡ p%25 [MOD 25] := Nat.mod_modEq _ _ |>.symm
    have h5 : p ≡ p%25 [MOD 5] := h25.of_dvd (by decide)
    have he : 1+p+p^2+p^3+p^4 ≡ 1+p%25+(p%25)^2+(p%25)^3+(p%25)^4 [MOD 25] :=
      ((((Nat.ModEq.refl 1).add h25).add (h25.pow 2)).add (h25.pow 3)).add (h25.pow 4)
    have hf : 1+2*p+3*p^2+4*p^3+5*p^4 ≡
        1+2*(p%25)+3*(p%25)^2+4*(p%25)^3+5*(p%25)^4 [MOD 5] :=
      ((((Nat.ModEq.refl 1).add (h5.mul_left 2)).add ((h5.pow 2).mul_left 3)).add
        ((h5.pow 3).mul_left 4)).add ((h5.pow 4).mul_left 5)
    rw [Nat.dvd_iff_mod_eq_zero, (he.of_dvd (show 5 ∣ 25 by decide) : (_:ℕ)%5 = _ %5)] at h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, (hf : (_:ℕ)%5 = _%5), (he : (_:ℕ)%25 = _%25)]
    generalize hx : p%25 = u at *
    have hu : u < 25 := by omega
    interval_cases u <;> first | decide | norm_num at h

  have root_data {v : ℕ} (hs : Squarefree v) (hv : ¬3 ∣ v) :
      0 < S v ∧ S v ≤ A v ∧ A v ≤ F v ∧ ¬3 ∣ A v ∧ ¬3 ∣ S v ∧
      S v ≡ v * A v [MOD 3] ∧ (1 < v → 3 ∣ F v ∧ A v < F v) := by
    refine induct_root (Q := fun v =>
        0 < S v ∧ S v ≤ A v ∧ A v ≤ F v ∧ ¬3 ∣ A v ∧ ¬3 ∣ S v ∧
        S v ≡ v * A v [MOD 3] ∧ (1 < v → 3 ∣ F v ∧ A v < F v)) ?_ ?_ v hs hv
    · simp [one.1,one.2.1,one.2.2, Nat.ModEq]
    · intro p x hp hc _ h3 _ ih
      obtain ⟨pos,le,gt,ha,hs',modS,_⟩ := ih
      obtain ⟨pa,pf,ps,modP⟩ := prime_mod_three hp h3
      have facts : 0 < S p ∧ S p ≤ A p ∧ A p < F p := by
        obtain ⟨a,f,s⟩ := at_prime hp
        rw [a,f,s]
        have h := hp.two_le
        obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h
        rw [hq]
        constructor
        · positivity
        constructor <;> linarith [Nat.zero_le q, Nat.zero_le (q^2), Nat.zero_le (q^3), Nat.zero_le (q^4)]
      have strict := Nat.mul_lt_mul_of_pos_right facts.2.2 (pos.trans_le le)
      have final := strict.trans_le (Nat.mul_le_mul_left _ gt)
      rw [prodA hc,prodF hc,prodS hc]
      refine ⟨Nat.mul_pos facts.1 pos, Nat.mul_le_mul facts.2.1 le, final.le,
        fun h => (Nat.prime_three.dvd_mul.mp h).elim pa ha,
        fun h => (Nat.prime_three.dvd_mul.mp h).elim ps hs', ?_,
        fun _ => ⟨dvd_mul_of_dvd_left pf _, final⟩⟩
      rw [mul_mul_mul_comm p x]
      exact modP.mul modS

  have no_five {w : ℕ} (hs : Squarefree w) (h3 : ¬3 ∣ w) (a b c : ℕ)
      (ha : 5 ∣ a) (hb : 5 ∣ b) (hc : ¬5 ∣ c) :
      a*A w ≠ b*F w + c*S w := by
    let Q := fun v : ℕ => ∀ r s t : ℕ, 5 ∣ r → 5 ∣ s → ¬5 ∣ t → r*A v ≠ s*F v + t*S v
    suffices Q w from this a b c ha hb hc
    refine induct_root (Q := Q) ?_ ?_ w hs h3
    · intro r s t hr hs' ht
      rw [one.1, one.2.1, one.2.2, mul_one, mul_one, mul_one]
      omega
    · intro p v hp hcop _ _ _ rec r s t hr hs' ht e
      rw [prodA hcop, prodF hcop, prodS hcop, (at_prime hp).1] at e
      by_cases h : 5 ∣ S p
      · obtain ⟨hf,hsum⟩ := prime_mod_five hp h
        obtain ⟨f,hf⟩ := hf
        obtain ⟨z,hz⟩ := h
        have hz' : ¬5 ∣ z := by
          intro hd
          obtain ⟨x,hx⟩ := hd
          apply hsum
          exact ⟨x, by rw [hz,hx]; ring⟩
        apply rec (r*p^4) (s*f) (t*z) (dvd_mul_of_dvd_left hr _) (dvd_mul_of_dvd_left hs' _)
          (fun hd => (Nat.prime_five.dvd_mul.mp hd).elim ht hz')
        rw [hf,hz] at e
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 by decide)
        calc
          _ = r*(5*p^4*A v) := by ring
          _ = _ := e
          _ = _ := by ring
      · apply rec (r*(5*p^4)) (s*F p) (t*S p) (dvd_mul_of_dvd_left hr _)
          (dvd_mul_of_dvd_left hs' _) (fun hd => (Nat.prime_five.dvd_mul.mp hd).elim ht h)
        simpa only [mul_assoc] using e

  have parity {k x y : ℕ} (hy : ¬3 ∣ y) (bal : 2^(k+1)*(x-k*y) = x+y) :
      Even k := by
    have yp : 0 < y := Nat.pos_of_ne_zero (fun e => hy (e ▸ dvd_zero 3))
    have hk : k*y < x := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h,mul_zero] at bal
      omega
    have eq : (2^(k+1)-1)*(x+y) = 2^(k+1)*(k+1)*y := by
      have mul := congrArg (fun z : ℕ => 2^(k+1)*z) (Nat.sub_add_cancel hk.le)
      simp only [mul_add, bal] at mul
      have t : 2^(k+1)-1+1 = 2^(k+1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
      nlinarith only [mul, congrArg (fun z : ℕ => z*(x+y)) t]
    by_contra hn
    obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp hn
    let t := j+1
    have tpos : 0 < t := by unfold t; omega
    have hkt : k+1 = 2*t := by unfold t; omega
    rw [hkt,pow_mul] at eq
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hp : (2:ℕ)^2 = 4 := by decide
    rw [hp] at eq
    have h4 : 1 < 4^t := Nat.one_lt_pow tpos.ne' (by decide)
    have he := congrArg (padicValNat 3) eq
    have lte : padicValNat 3 (4^t-1) = 1 + padicValNat 3 t := by
      have h := padicValNat.pow_sub_pow (x := 4) (y := 1) (p := 3) (by decide)
        (by decide) (by decide) (by decide) tpos.ne'
      rw [one_pow, show 4-1 = (3:ℕ) by decide, padicValNat_self] at h
      exact h
    have nu : ¬3 ∣ 4^t := fun h => (by decide : ¬3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow h)
    rw [padicValNat.mul (by omega : 4^t-1 ≠ 0) (by omega : x+y ≠ 0), lte,
        padicValNat.mul (by positivity) yp.ne', padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by decide) tpos.ne', padicValNat.eq_zero_of_not_dvd nu,
        padicValNat.eq_zero_of_not_dvd hy, padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ 2)] at he
    omega

  have residual {v k : ℕ} (hs : Squarefree v) (hv : ¬3 ∣ v) (one : 1 < v)
      (bal : 2^(k+1)*(A v-S v-k*(F v-A v)) = (A v-S v)+(F v-A v)) :
      Even k ∧ 3 ∣ k+1+v := by
    obtain ⟨_,sa,af,ha,_,modS,more⟩ := root_data hs hv
    obtain ⟨hf,lt⟩ := more one
    have hy : ¬3 ∣ F v - A v := by omega
    have ev := parity hy bal
    refine ⟨ev,?_⟩
    have P : 2^(k+1)%3 = 2 := by
      obtain ⟨a,ha⟩ := ev
      rw [ha, ← two_mul, pow_succ, pow_mul]
      have h : (2^2)^a ≡ 1 [MOD 3] := by
        simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow a
      exact h.mul_right 2
    have hlt : k*(F v-A v) < A v-S v := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h,mul_zero] at bal
      omega
    have ex := congrArg (fun z : ℕ => 2^(k+1)*z) (Nat.sub_add_cancel hlt.le)
    rw [mul_add,bal] at ex
    have rem := congrArg (fun z : ℕ => z%3) ex
    rw [Nat.add_mod, Nat.mul_mod, P, Nat.mul_mod (2^(k+1)), Nat.mul_mod k, P] at rem
    unfold Nat.ModEq at modS
    rw [Nat.mul_mod] at modS
    have aux : (F v - A v)%3 = 1 ∨ (F v - A v)%3 = 2 := by omega
    have aa : A v%3 = 1 ∨ A v%3 = 2 := by omega
    rcases aux with h|h <;> rw [h] at rem <;> rcases aa with e|e <;> rw [e] at modS <;> omega

  have small_cases {k a f s : ℕ} (pos : 0 < s) (sa : s ≤ a) (af : a ≤ f)
      (hs : ¬3 ∣ s) (hf : 3 ∣ f ∨ (a = 1 ∧ f = 1 ∧ s = 1)) (hk : 1 ≤ k)
      (bal : 2^(k+1)*(405*a-121*s-k*(547*f-405*a)) =
        (405*a-121*s)+(547*f-405*a)) :
      (8*405)*a = (5*547)*f + (3*121)*s := by
    by_cases ho : k = 1
    · subst k
      norm_num only [one_add_one_eq_two, Nat.reducePow, one_mul] at bal
      norm_num
      clear hs hf
      omega
    by_cases ht : k = 2
    · subst k
      norm_num only [Nat.reduceAdd, Nat.reducePow] at bal
      have e : 9720*a = 9299*f + 847*s := by
        clear hs hf
        omega
      rcases hf with ⟨z,hz⟩|⟨rfl,rfl,rfl⟩
      · have h : 3 ∣ 847*s := by
          have h1 : 3 ∣ 9299*f := dvd_mul_of_dvd_right ⟨z,hz⟩ _
          exact (Nat.dvd_add_iff_right h1).mpr (e ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ 9720) a)
        exact (hs ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))).elim
      · norm_num at e
    have hk3 : 3 ≤ k := by omega
    have step := Nat.mul_le_mul_right (547 * f - 405 * a) hk3
    have small : 405*a-121*s ≤ k*(547*f-405*a) := by omega
    rw [Nat.sub_eq_zero_of_le small,mul_zero] at bal
    omega

  have no_three {k w : ℕ} (hs : Squarefree w) (hc : Nat.Coprime 3 w) (hk : 1 ≤ k)
      (bal : 2^(k+1)*(A (3*w)-S (3*w)-k*(F (3*w)-A (3*w))) =
        (A (3*w)-S (3*w))+(F (3*w)-A (3*w))) : False := by
    have hn := Nat.prime_three.coprime_iff_not_dvd.mp hc
    obtain ⟨pos,sa,af,_,hs3,_,more⟩ := root_data hs hn
    rw [prodA hc,prodF hc,prodS hc,three.1,three.2.1,three.2.2] at bal
    apply no_five hs hn (8*405) (5*547) (3*121) (by decide) (by decide) (by decide)
    apply small_cases pos sa af hs3 _ hk bal
    by_cases hw : w = 1
    · right
      rw [hw]
      exact one
    · exact Or.inl (more (by have := hs.ne_zero; omega)).1

  dsimp only
  intro hdiv bal
  change k = (A v-S v)/(F v-A v) at hdiv
  change 2^(k+1)*(A v-S v-k*(F v-A v)) = (A v-S v)+(F v-A v) at bal
  have hn : ¬3 ∣ v := by
    rintro ⟨w,rfl⟩
    exact no_three hs.of_mul_right (Nat.coprime_of_squarefree_mul hs) hk bal
  obtain ⟨e,hd⟩ := residual hs hn hv bal
  have ev : k%2 = 0 := Nat.even_iff.mp e
  have h3 : k%3 ≠ 2 := by omega
  have bound : 4 ≤ k := by omega
  refine ⟨hn,e,bound,hd,many hs hv ht ?_⟩
  intro p q hp hq hpq eq
  subst v
  have hpo := Nat.odd_iff.mp (ho.of_dvd_nat (dvd_mul_right p q))
  have hp3 : p%3 ≠ 0 := by
    intro hr
    exact hn (dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr hr) _)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hc := Nat.coprime_of_squarefree_mul hs
  obtain ⟨pa,pf,ps⟩ := at_prime hp
  obtain ⟨qa,qf,qs⟩ := at_prime hq
  rw [prodA hc,prodF hc,prodS hc,pa,pf,ps,qa,qf,qs] at hdiv bal
  exact pair_impossible hp5 hpq bound ev h3 hpo hp3 hdiv bal


def H1 : Prop :=
  ∀ v : ℕ, Odd v → 1 < v → Squarefree v →
      4 ≤ v.primeFactors.card → Even v.primeFactors.card →
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
        (v^2).divisors.card ≡ 1 [MOD 2^s]) →
      (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16] →
      let m := v^4
      let A := m*m.divisors.card
      let F := ∑ d ∈ m.divisors, d*d.divisors.card
      let x := A-σ 1 m
      let y := F-A
      let k := x/y
      4 ≤ k → k % 6 = 0 → v % 3 = 2 → 2^(k+1)*(x-k*y) ≠ x+y

def H2 : Prop :=
  ∀ v : ℕ, Odd v → 1 < v → Squarefree v →
      4 ≤ v.primeFactors.card → Even v.primeFactors.card →
      (∀ s : ℕ, (∀ p : ℕ, p.Prime → p ∣ v^2 → p ≡ 1 [MOD 2^s]) →
        (v^2).divisors.card ≡ 1 [MOD 2^s]) →
      (v^2).divisors.card ≡ (if v%8=3 ∨ v%8=5 then 9 else 1) [MOD 16] →
      let m := v^4
      let A := m*m.divisors.card
      let F := ∑ d ∈ m.divisors, d*d.divisors.card
      let x := A-σ 1 m
      let y := F-A
      let k := x/y
      4 ≤ k → k % 6 = 4 → v % 3 = 1 → 2^(k+1)*(x-k*y) ≠ x+y

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro h₁ h₂ v ho hv hs hc ht
  dsimp only
  let m := v^4
  let x := m*m.divisors.card-σ 1 m
  let y := (∑ d ∈ m.divisors, d*d.divisors.card)-m*m.divisors.card
  let k := x/y
  intro hk he
  change 1 ≤ k at hk
  change 2^(k+1)*(x-k*y) = x+y at he
  obtain ⟨hn,⟨t,htk⟩,hl,hr,hc4,hce⟩ := necessary hs hv hk ho ht rfl he
  have split : (k % 6 = 0 ∧ v % 3 = 2) ∨ (k % 6 = 4 ∧ v % 3 = 1) := by
    omega
  rcases split with ⟨h0,hv2⟩ | ⟨h4,hv1⟩
  · exact h₁ v ho hv hs hc4 hce hc ht hl h0 hv2 he
  · exact h₂ v ho hv hs hc4 hce hc ht hl h4 hv1 he

end OMA.R_OeisA245212_conjecture_R1_H2_R2_H1_R1_H1_R1
