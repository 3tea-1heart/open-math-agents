import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
open scoped BigOperators

/-! The exact twenty-sixth affine anchor has a strengthened exponent
    budget with an additive initial-height deficit, uniformly in depth. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
open CollatzConjecture

private theorem halve (x : ℕ) : collatzStep (2*x) = x := by
  simp [collatzStep]

private theorem halvePow (e x : ℕ) : (collatzStep^[e]) (2^e*x) = x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_add_apply, Function.iterate_one]
    have he : 2^(e+1)*x = 2*(2^e*x) := by
      rw [pow_succ]
      ring
    rw [he, halve, ih]

-- One odd step and e halvings, uniformly for all q.
private theorem oddStep (x : ℕ) (h : x%2=1) : collatzStep x = 3*x+1 := by
  rw [collatzStep, if_neg]
  intro he
  have hh := Nat.even_iff.mp he
  omega

private theorem inverseEdge (e x y : ℕ) (hy : y%2=1)
    (h : 3*y+1=2^e*x) : (collatzStep^[e+1]) y=x := by
  rw [Function.iterate_add_apply,Function.iterate_one,oddStep y hy,h,halvePow]

private theorem arbitraryInverse (a e : ℕ→ℕ) (s T v : ℕ)
    (hs : (collatzStep^[T]) (a 0)=v)
    (hp : ∀ k<s,0<e k∧3*a (k+1)+1=2^(e k)*a k) :
    ∃ U : ℕ,(collatzStep^[U]) (a s)=v := by
  induction s with
  | zero => exact ⟨T,hs⟩
  | succ s ih =>
    obtain ⟨U,hreach⟩ := ih (fun k hk => hp k (by omega))
    obtain ⟨he,hR⟩ := hp s (by omega)
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e s≠0)
    have hdiv : 2 ∣ 2^(e s)*a s := by
      rw [hu,pow_succ]
      exact ⟨2^u*a s,by ring⟩
    have ho : a (s+1)%2=1 := by
      obtain ⟨z,hz⟩ := hdiv
      omega
    have hf : (collatzStep^[e s+1]) (a (s+1))=a s :=
      inverseEdge (e s) (a s) (a (s+1)) ho hR
    exact ⟨U+(e s+1),by rw [Function.iterate_add_apply,hf,hreach]⟩

private theorem stepBound (N x y e : ℕ)
    (hN : 0<N) (hmul : 2*N≤2^e*x)
    (h : 3*y+1=2^e*x) :
    (2*N-1)*(2^e*x) ≤ (6*N)*y := by
  have hL : 2*N-1+1=2*N := by omega
  have hle : (2*N-1)*(2^e*x)+2*N ≤ (6*N)*y+2*N := calc
    (2*N-1)*(2^e*x)+2*N ≤ (2*N-1)*(2^e*x)+2^e*x := Nat.add_le_add_left hmul _
    _ = (2*N-1+1)*(2^e*x) := by ring
    _ = (2*N)*(3*y+1) := by rw [hL,←h]
    _ = (6*N)*y+2*N := by ring
  omega

private theorem grow (N n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hN : 0<N) (hNn : N≤n) (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,2*N≤2^(e k)*a k ∧ 3*a (k+1)+1=2^(e k)*a k) :
    (2*N-1)^s*2^(∑ k ∈ Finset.range s, e k)*a 0 ≤ (6*N)^s*a s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hprev := ih (fun k hk => hpre k (by omega)) (fun k hk => hp k (by omega))
    obtain ⟨hmul,hh⟩ := hp s (by omega)
    have hstep := stepBound N (a s) (a (s+1)) (e s) hN hmul hh
    rw [Finset.sum_range_succ,pow_succ,pow_add,pow_succ]
    calc
      ((2*N-1)^s*(2*N-1))*(2^(∑ k ∈ Finset.range s,e k)*2^(e s))*a 0 =
          ((2*N-1)*2^(e s))*((2*N-1)^s*2^(∑ k ∈ Finset.range s,e k)*a 0) := by ring
      _ ≤ ((2*N-1)*2^(e s))*((6*N)^s*a s) := Nat.mul_le_mul_left _ hprev
      _ = (6*N)^s*((2*N-1)*(2^(e s)*a s)) := by ring
      _ ≤ (6*N)^s*((6*N)*a (s+1)) := Nat.mul_le_mul_left _ hstep
      _ = ((6*N)^s*(6*N))*a (s+1) := by ring


/-- Arbitrarily long first-descent inverse words have a strict additive
    exponent margin when the starting anchor is larger than the threshold.
    q gives precision, p the per-edge ceiling, and b the initial deficit. -/
private theorem exponent_sum_lt_of_margin
    (N n s p q b C D : ℕ) (a e : ℕ→ℕ)
    (hN : 0<N) (hNn : N≤n) (hs : 0<s) (hq : 0<q)
    (hD : 0<D)
    (hcoef : (6*N)^q < (2*N-1)^q*2^p)
    (hmargin : D^q*2^b ≤ C^q)
    (ha : C*n ≤ D*a 0)
    (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s,2*N≤2^(e k)*a k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    q*(∑ k ∈ Finset.range s, e k)+b < p*s := by
  let E := ∑ k ∈ Finset.range s,e k
  let A := (2*N-1)^s*2^E
  let B := (6*N)^s
  have hprod : A*a 0 ≤ B*a s := grow N n a e s hN hNn hpre hp
  have hB : 0<B := by dsimp [B]; positivity
  have hDB : 0<D*B := Nat.mul_pos hD hB
  have hlt : (C*A)*n < (D*B)*n := calc
    (C*A)*n = A*(C*n) := by ring
    _ ≤ A*(D*a 0) := Nat.mul_le_mul_left _ ha
    _ = D*(A*a 0) := by ring
    _ ≤ D*(B*a s) := Nat.mul_le_mul_left _ hprod
    _ = (D*B)*a s := by ring
    _ < (D*B)*n := Nat.mul_lt_mul_of_pos_left hm hDB
  have hcancel : C*A < D*B := by
    by_contra! hnot
    exact (not_lt_of_ge (Nat.mul_le_mul_right n hnot)) hlt
  have hpow : C^q*A^q < D^q*B^q := by
    simpa only [mul_pow] using Nat.pow_lt_pow_left hcancel (by omega : q≠0)
  have hlt2 : D^q*(2^b*A^q) < D^q*B^q := calc
    D^q*(2^b*A^q) = (D^q*2^b)*A^q := by ring
    _ ≤ C^q*A^q := Nat.mul_le_mul_right _ hmargin
    _ < D^q*B^q := hpow
  have hcancel2 : 2^b*A^q < B^q := by
    by_contra! hnot
    exact (not_lt_of_ge (Nat.mul_le_mul_left (D^q) hnot)) hlt2
  have hleft : (2*N-1)^(s*q)*2^(E*q+b) < (6*N)^(s*q) := by
    simpa only [A,B,mul_pow,←pow_mul,pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hcancel2
  have hright : (6*N)^(s*q)<(2*N-1)^(s*q)*2^(p*s) := by
    simpa only [mul_pow,←pow_mul,Nat.mul_comm q s] using Nat.pow_lt_pow_left hcoef (by omega : s≠0)
  have hresult := hleft.trans hright
  change q*E+b<p*s
  by_contra! hnot
  have hle : p*s≤E*q+b := by simpa only [Nat.mul_comm q E] using hnot
  have hpw : 2^(p*s)≤2^(E*q+b) := Nat.pow_le_pow_right (by decide) hle
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hpw)) hresult

/-- Any legal first-descending inverse word from an anchor at least 27/5
    times the threshold has the fixed 194/80-bit additive exponent deficit. -/
private theorem anchor_margin (n s : ℕ) (a e : ℕ→ℕ)
    (hn : 300<n) (hs : 0<s)
    (hanchor : 27*n≤5*a 0)
    (hpre : ∀ k<s,n≤a k)
    (hp : ∀ k<s, (k=0 ∨ 0<e k) ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    80*(∑ k ∈ Finset.range s,e k)+194 < 127*s := by
  apply exponent_sum_lt_of_margin 301 n s 127 80 194 27 5 a e
    (by decide) (by omega) hs (by decide) (by decide) (by decide) (by decide) hanchor hpre
  · intro k hk
    obtain ⟨he,hh⟩ := hp k hk
    refine ⟨?_,hh⟩
    rcases he with hz | hpos
    · subst k
      have hpow : 1≤2^(e 0) := by
        have hp0 : 0<2^(e 0) := by positivity
        omega
      have hm0 : a 0≤2^(e 0)*a 0 := by
        simpa using Nat.mul_le_mul_right (a 0) hpow
      exact (show 2*301≤a 0 by omega).trans hm0
    · have hpow : 2≤2^(e k) := by
        obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e k≠0)
        rw [hu,pow_succ]
        have hpos' : 0<2^u := by positivity
        omega
      exact (show 2*301≤2*n by omega).trans
        ((Nat.mul_le_mul_left 2 (hpre k hk)).trans (Nat.mul_le_mul_right (a k) hpow))
  · exact hm

private theorem affineTail26 (q : ℕ) :
    (collatzStep^[26]) (32768*q+17243)=177147*q+93230 := by
  have h0 : (collatzStep^[0]) (32768*q+17243)=32768*q+17243 := by simp
  have h1 : (collatzStep^[1]) (32768*q+17243)=98304*q+51730 := by
    rw [show (1:ℕ)=Nat.succ 0 by rfl,Function.iterate_succ_apply',h0]
    rw [oddStep _ (by omega : (32768*q+17243)%2=1)]
    omega
  have h2 : (collatzStep^[2]) (32768*q+17243)=49152*q+25865 := by
    rw [show (2:ℕ)=Nat.succ 1 by rfl,Function.iterate_succ_apply',h1]
    have he : Even (98304*q+51730) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h3 : (collatzStep^[3]) (32768*q+17243)=147456*q+77596 := by
    rw [show (3:ℕ)=Nat.succ 2 by rfl,Function.iterate_succ_apply',h2]
    rw [oddStep _ (by omega : (49152*q+25865)%2=1)]
    omega
  have h4 : (collatzStep^[4]) (32768*q+17243)=73728*q+38798 := by
    rw [show (4:ℕ)=Nat.succ 3 by rfl,Function.iterate_succ_apply',h3]
    have he : Even (147456*q+77596) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h5 : (collatzStep^[5]) (32768*q+17243)=36864*q+19399 := by
    rw [show (5:ℕ)=Nat.succ 4 by rfl,Function.iterate_succ_apply',h4]
    have he : Even (73728*q+38798) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h6 : (collatzStep^[6]) (32768*q+17243)=110592*q+58198 := by
    rw [show (6:ℕ)=Nat.succ 5 by rfl,Function.iterate_succ_apply',h5]
    rw [oddStep _ (by omega : (36864*q+19399)%2=1)]
    omega
  have h7 : (collatzStep^[7]) (32768*q+17243)=55296*q+29099 := by
    rw [show (7:ℕ)=Nat.succ 6 by rfl,Function.iterate_succ_apply',h6]
    have he : Even (110592*q+58198) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h8 : (collatzStep^[8]) (32768*q+17243)=165888*q+87298 := by
    rw [show (8:ℕ)=Nat.succ 7 by rfl,Function.iterate_succ_apply',h7]
    rw [oddStep _ (by omega : (55296*q+29099)%2=1)]
    omega
  have h9 : (collatzStep^[9]) (32768*q+17243)=82944*q+43649 := by
    rw [show (9:ℕ)=Nat.succ 8 by rfl,Function.iterate_succ_apply',h8]
    have he : Even (165888*q+87298) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h10 : (collatzStep^[10]) (32768*q+17243)=248832*q+130948 := by
    rw [show (10:ℕ)=Nat.succ 9 by rfl,Function.iterate_succ_apply',h9]
    rw [oddStep _ (by omega : (82944*q+43649)%2=1)]
    omega
  have h11 : (collatzStep^[11]) (32768*q+17243)=124416*q+65474 := by
    rw [show (11:ℕ)=Nat.succ 10 by rfl,Function.iterate_succ_apply',h10]
    have he : Even (248832*q+130948) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h12 : (collatzStep^[12]) (32768*q+17243)=62208*q+32737 := by
    rw [show (12:ℕ)=Nat.succ 11 by rfl,Function.iterate_succ_apply',h11]
    have he : Even (124416*q+65474) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h13 : (collatzStep^[13]) (32768*q+17243)=186624*q+98212 := by
    rw [show (13:ℕ)=Nat.succ 12 by rfl,Function.iterate_succ_apply',h12]
    rw [oddStep _ (by omega : (62208*q+32737)%2=1)]
    omega
  have h14 : (collatzStep^[14]) (32768*q+17243)=93312*q+49106 := by
    rw [show (14:ℕ)=Nat.succ 13 by rfl,Function.iterate_succ_apply',h13]
    have he : Even (186624*q+98212) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h15 : (collatzStep^[15]) (32768*q+17243)=46656*q+24553 := by
    rw [show (15:ℕ)=Nat.succ 14 by rfl,Function.iterate_succ_apply',h14]
    have he : Even (93312*q+49106) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h16 : (collatzStep^[16]) (32768*q+17243)=139968*q+73660 := by
    rw [show (16:ℕ)=Nat.succ 15 by rfl,Function.iterate_succ_apply',h15]
    rw [oddStep _ (by omega : (46656*q+24553)%2=1)]
    omega
  have h17 : (collatzStep^[17]) (32768*q+17243)=69984*q+36830 := by
    rw [show (17:ℕ)=Nat.succ 16 by rfl,Function.iterate_succ_apply',h16]
    have he : Even (139968*q+73660) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h18 : (collatzStep^[18]) (32768*q+17243)=34992*q+18415 := by
    rw [show (18:ℕ)=Nat.succ 17 by rfl,Function.iterate_succ_apply',h17]
    have he : Even (69984*q+36830) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h19 : (collatzStep^[19]) (32768*q+17243)=104976*q+55246 := by
    rw [show (19:ℕ)=Nat.succ 18 by rfl,Function.iterate_succ_apply',h18]
    rw [oddStep _ (by omega : (34992*q+18415)%2=1)]
    omega
  have h20 : (collatzStep^[20]) (32768*q+17243)=52488*q+27623 := by
    rw [show (20:ℕ)=Nat.succ 19 by rfl,Function.iterate_succ_apply',h19]
    have he : Even (104976*q+55246) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h21 : (collatzStep^[21]) (32768*q+17243)=157464*q+82870 := by
    rw [show (21:ℕ)=Nat.succ 20 by rfl,Function.iterate_succ_apply',h20]
    rw [oddStep _ (by omega : (52488*q+27623)%2=1)]
    omega
  have h22 : (collatzStep^[22]) (32768*q+17243)=78732*q+41435 := by
    rw [show (22:ℕ)=Nat.succ 21 by rfl,Function.iterate_succ_apply',h21]
    have he : Even (157464*q+82870) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h23 : (collatzStep^[23]) (32768*q+17243)=236196*q+124306 := by
    rw [show (23:ℕ)=Nat.succ 22 by rfl,Function.iterate_succ_apply',h22]
    rw [oddStep _ (by omega : (78732*q+41435)%2=1)]
    omega
  have h24 : (collatzStep^[24]) (32768*q+17243)=118098*q+62153 := by
    rw [show (24:ℕ)=Nat.succ 23 by rfl,Function.iterate_succ_apply',h23]
    have he : Even (236196*q+124306) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  have h25 : (collatzStep^[25]) (32768*q+17243)=354294*q+186460 := by
    rw [show (25:ℕ)=Nat.succ 24 by rfl,Function.iterate_succ_apply',h24]
    rw [oddStep _ (by omega : (118098*q+62153)%2=1)]
    omega
  have h26 : (collatzStep^[26]) (32768*q+17243)=177147*q+93230 := by
    rw [show (26:ℕ)=Nat.succ 25 by rfl,Function.iterate_succ_apply',h25]
    have he : Even (354294*q+186460) := Nat.even_iff.mpr (by omega)
    rw [collatzStep,if_pos he]
    omega
  exact h26


private theorem tailBound (n : ℕ) (hr : n%16384=859) (hrs : n%32768≠859) :
    27*n≤5*((collatzStep^[26]) n) := by
  have hr' : n%32768=17243 := by omega
  have hform : n=32768*(n/32768)+17243 := by omega
  conv_rhs => rw [hform,affineTail26]
  omega

private theorem firstDescent (n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hn : 300<n) (hstart : n ≤ a 0) (hanchor : 27*n≤5*a 0)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) (hu : a s%3≠0) :
    ∃ t ≤ s, 0<a t ∧ a t<n ∧ a t%3≠0 ∧ (∀ k<t,n ≤ a k) ∧
      80*(∑ k ∈ Finset.range t,e k)+194<127*t := by
  classical
  let hEx : ∃ k, a k<n := ⟨s,hm⟩
  let t := Nat.find hEx
  have ht : a t<n := Nat.find_spec hEx
  have hle : t ≤ s := Nat.find_min' hEx hm
  have hpre : ∀ k<t,n ≤ a k := by
    intro k hk
    exact Nat.le_of_not_gt (Nat.find_min hEx hk)
  have hpos : 0<t := by
    by_contra! hz
    have heq : t=0 := by omega
    exact (not_lt_of_ge hstart) (by simpa only [heq] using ht)
  have hpath : ∀ k<t,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k :=
    fun k hk => hp k (lt_of_lt_of_le hk hle)
  have hunit : a t%3≠0 := by
    by_cases hts : t=s
    · simpa only [hts] using hu
    · intro hz
      have hts' : t<s := lt_of_le_of_ne hle hts
      obtain ⟨_,heq⟩ := hp t hts'
      obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
      have hbad : 3*a (t+1)+1=3*(2^(e t)*q) := by rw [heq,hq]; ring
      omega
  have hpositive : 0<a t := Nat.pos_of_ne_zero (fun hz => hunit (by simp [hz]))
  exact ⟨t,hle,hpositive,ht,hunit,hpre,anchor_margin n t a e hn hpos hanchor hpre (fun k hk => ⟨Or.inr (hpath k hk).1,(hpath k hk).2⟩) ht⟩

private theorem tailDichotomy (n : ℕ) (hn:300<n) (hr : n%16384=859) (hrs : n%32768≠859) :
    (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m) ∨
    (∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(collatzStep^[26]) n→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→80*(∑ k ∈ Finset.range t,f k)+194<127*t→(c t=0∨n≤c t∨c t%3=0)) := by
  classical
  have htail := tailBound n hr hrs
  by_cases hw : ∃ (c f:ℕ→ℕ) (t:ℕ),c 0=(collatzStep^[26]) n∧(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨c,f,t,hc0,hchain,hpos,hlt,h3⟩ := hw
    have hanchor : 27*n≤5*c 0 := by rw [hc0]; exact htail
    have hseed : n≤c 0 := by omega
    obtain ⟨u,hu,hup,hus,hu3,hupre,hucap⟩ := firstDescent n c f t hn hseed hanchor hchain hlt h3
    have hstart : (collatzStep^[0]) (c 0)=(collatzStep^[26]) n := hc0
    obtain ⟨V,hV⟩ := arbitraryInverse c f u 0 ((collatzStep^[26]) n) hstart
      (fun k hk => hchain k (lt_of_lt_of_le hk hu))
    exact Or.inl ⟨c u,26,V,hup,hus,hu3,hV.symm⟩
  · right
    intro c f t hc0 hchain hpre hcap
    by_cases hz : c t=0
    · exact Or.inl hz
    by_cases hge : n≤c t
    · exact Or.inr (Or.inl hge)
    by_cases hdiv : c t%3=0
    · exact Or.inr (Or.inr hdiv)
    exact False.elim (hw ⟨c,f,t,hc0,hchain,Nat.pos_of_ne_zero hz,lt_of_not_ge hge,hdiv⟩)


def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(collatzStep^[26]) n→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→80*(∑ k ∈ Finset.range t,f k)+194<127*t→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987≠935822163443→n%7625597484987=3477687991772→((collatzStep^[26]) n)%2=0→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(collatzStep^[26]) n→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→80*(∑ k ∈ Finset.range t,f k)+194<127*t→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987≠935822163443→n%7625597484987=3477687991772→((collatzStep^[26]) n)%2≠0→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hold9 hnext1 ha0 hban hnext2 hlast g hfail
  rcases tailDichotomy n hn hr hrs with hw | hguard
  · exact Or.inr hw
  · by_cases hs : ((collatzStep^[26]) n)%2=0
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hlast hs hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hlast hs hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
