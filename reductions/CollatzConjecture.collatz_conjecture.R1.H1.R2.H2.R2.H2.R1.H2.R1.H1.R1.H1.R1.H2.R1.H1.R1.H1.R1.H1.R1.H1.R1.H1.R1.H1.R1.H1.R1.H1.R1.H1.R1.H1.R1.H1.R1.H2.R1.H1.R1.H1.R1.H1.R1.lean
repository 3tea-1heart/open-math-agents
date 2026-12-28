import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @TheBeems
-- Expand the terminal exponent after any existing long restart path; refine next ternary digit.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private theorem affineEdge (e a b c d q : ℕ)
    (ha : a % 2 = 0) (hb : b % 2 = 1)
    (hc : 3*a = 2^e*c) (hd : 3*b+1 = 2^e*d) :
    (collatzStep^[e+1]) (a*q+b) = c*q+d := by
  have hp : (a*q+b)%2 = 1 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hb]
    simp
  have ho : ¬ Even (a*q+b) := by
    intro hh
    have hz := Nat.even_iff.mp hh
    omega
  have hcalc : 3*(a*q+b)+1 = 2^e*(c*q+d) := by
    calc
      3*(a*q+b)+1 = (3*a)*q+(3*b+1) := by ring
      _ = 2^e*c*q+2^e*d := by rw [hc,hd]
      _ = 2^e*(c*q+d) := by ring
  rw [Function.iterate_add_apply, Function.iterate_one,
    collatzStep, if_neg ho, hcalc, halvePow]

private theorem fourCases (a : ℕ) (h : a < 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

private theorem oddStep (x : ℕ) (h : x%2=1) : collatzStep x = 3*x+1 := by
  rw [collatzStep, if_neg]
  intro he
  have hh := Nat.even_iff.mp he
  omega

private theorem inverseEdge (e x y : ℕ) (hy : y%2=1)
    (h : 3*y+1=2^e*x) : (collatzStep^[e+1]) y=x := by
  rw [Function.iterate_add_apply,Function.iterate_one,oddStep y hy,h,halvePow]

private theorem fEdge (x y : ℕ) (hx : x%2=1) (h : 3*y=16*x+3) :
    y%2=1 ∧ (collatzStep^[6]) y=collatzStep x := by
  have hy : y%2=1 := by omega
  have hL : (collatzStep^[3]) (4*x+1)=3*x+1 :=
    inverseEdge 2 (3*x+1) (4*x+1) (by omega) (by norm_num; ring)
  have hR : (collatzStep^[3]) y=4*x+1 :=
    inverseEdge 2 (4*x+1) y hy (by norm_num; omega)
  refine ⟨hy,?_⟩
  rw [show (6:ℕ)=3+3 by decide,Function.iterate_add_apply,hR,hL,oddStep x hx]


private theorem initialN (q : ℕ) :
    (collatzStep^[2]) (6377292*q+5580779) = 9565938*q+8371169 := by
  exact affineEdge 1 6377292 5580779 9565938 8371169 q (by decide) (by decide) (by decide) (by decide)

private theorem initialX (q : ℕ) :
    (collatzStep^[33]) (6291456*q+5505663) = 9565938*q+8371169 := by
  rw [show (33:ℕ)=31+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 6291456 5505663 9437184 8258495 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (31:ℕ)=29+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 9437184 8258495 14155776 12387743 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (29:ℕ)=27+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 14155776 12387743 21233664 18581615 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (27:ℕ)=25+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 21233664 18581615 31850496 27872423 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (25:ℕ)=23+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 31850496 27872423 47775744 41808635 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (23:ℕ)=21+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 47775744 41808635 71663616 62712953 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (21:ℕ)=18+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 71663616 62712953 53747712 47034715 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=16+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 53747712 47034715 80621568 70552073 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (16:ℕ)=13+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 80621568 70552073 60466176 52914055 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 60466176 52914055 90699264 79371083 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide,
    Function.iterate_add_apply,affineEdge 1 90699264 79371083 136048896 119056625 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide,
    Function.iterate_add_apply,affineEdge 2 136048896 119056625 102036672 89292469 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 102036672 89292469 9565938 8371169 q (by decide) (by decide) (by decide) (by decide)

private theorem initialBridge (n : ℕ) (hb : n%4=3) (hr : n%1594323=797810) :
    let x := (524288*n-409969)/531441
    x%2=1 ∧ (collatzStep^[33]) x=(collatzStep^[2]) n := by
  let k := n/1594323
  have hk : n=1594323*k+797810 := by
    calc
      n = n%1594323+1594323*(n/1594323) := (Nat.mod_add_div n 1594323).symm
      _ = 1594323*k+797810 := by rw [hr, Nat.add_comm]
  have hh : (1594323*k+797810)%4=3 := by rw [←hk]; exact hb
  rw [Nat.add_mod,Nat.mul_mod] at hh
  have hlt : k%4<4 := Nat.mod_lt _ (by decide)
  have hkmod : k%4=3 := by
    rcases fourCases (k%4) hlt with hc | hc | hc | hc
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · norm_num [hc] at hh
    · exact hc
  let q := k/4
  have hq : k=4*q+3 := by
    calc
      k = k%4+4*(k/4) := (Nat.mod_add_div k 4).symm
      _ = 4*q+3 := by rw [hkmod,Nat.add_comm]
  have hn : n=6377292*q+5580779 := by
    calc
      n = 1594323*k+797810 := hk
      _ = 1594323*(4*q+3)+797810 := by rw [hq]
      _ = 6377292*q+5580779 := by ring
  change ((524288*n-409969)/531441)%2=1 ∧ (collatzStep^[33]) ((524288*n-409969)/531441)=(collatzStep^[2]) n
  have hraw : 524288*n=531441*(6291456*q+5505663)+409969 := by rw [hn]; ring
  have hsub : 524288*n-409969=531441*(6291456*q+5505663) := by rw [hraw]; simp
  have hx : (524288*n-409969)/531441=6291456*q+5505663 := by rw [hsub]; simp
  rw [hx]
  refine ⟨by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [initialX,hn,initialN]


-- The arbitrary-length deterministic affine F/G word.
private theorem arbitraryFG (a : ℕ → ℕ) (j v : ℕ)
    (ho : a 0%2=1) (hs : (collatzStep^[33]) (a 0)=v)
    (hp : ∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) :
    a j%2=1 ∧ ∃ T : ℕ, 0 < T ∧ (collatzStep^[T]) (a j)=v := by
  induction j with
  | zero => exact ⟨ho,33,by decide,hs⟩
  | succ j ih =>
    obtain ⟨hodd,T,hpos,hreach⟩ := ih (fun k hk => hp k (by omega))
    rcases hp j (by omega) with hf | hg
    · obtain ⟨hy,he⟩ := fEdge (a j) (a (j+1)) hodd hf
      refine ⟨hy,T+5,by omega,?_⟩
      rw [show T+5=(T-1)+6 by omega,Function.iterate_add_apply,he]
      change (collatzStep^[T-1]) ((collatzStep^[1]) (a j))=v
      rw [←Function.iterate_add_apply,show T-1+1=T by omega,hreach]
    · have hy : a (j+1)%2=1 := by omega
      have he : (collatzStep^[2]) (a (j+1))=a j :=
        inverseEdge 1 (a j) (a (j+1)) hy (by norm_num; omega)
      exact ⟨hy,T+2,by omega,by rw [Function.iterate_add_apply,he,hreach]⟩

private theorem root41ArbitraryFG (n : ℕ) (a : ℕ → ℕ) (j : ℕ)
    (hb : n%4=3) (hr : n%1594323=797810)
    (hseed : a 0=(524288*n-409969)/531441)
    (hp : ∀ k < j, 3*a (k+1)=16*a k+3 ∨ 3*a (k+1)+1=2*a k) :
    a j%2=1 ∧ ∃ T : ℕ, 0 < T ∧ (collatzStep^[T]) (a j)=(collatzStep^[2]) n := by
  obtain ⟨hodd,hstart⟩ := initialBridge n hb hr
  exact arbitraryFG a j ((collatzStep^[2]) n) (by rw [hseed];exact hodd)
    (by rw [hseed];exact hstart) hp


-- One ordinary R2 inverse after the F/G path, followed by any finite R1 word.
private theorem terminalReach (a b : ℕ → ℕ) (j t T v E : ℕ)
    (he : 0<E) (hs : (collatzStep^[T]) (a j)=v) (hR : 3*b 0+1=2^E*a j)
    (hp : ∀ k < t, 3*b (k+1)+1=2*b k) :
    (collatzStep^[T+(E+1)+2*t]) (b t)=v := by
  have hp2 : 2 ∣ 2^E*a j := by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : E≠0)
    rw [hk,pow_succ]
    exact ⟨2^k*a j,by ring⟩
  have hb : b 0%2=1 := by
    obtain ⟨z,hz⟩:=hp2
    omega
  have hr : (collatzStep^[E+1]) (b 0)=a j :=
    inverseEdge E (a j) (b 0) hb hR
  induction t with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Function.iterate_add_apply,hr,hs]
  | succ t ih =>
    have hstep := hp t (by omega)
    have hb' : b (t+1)%2=1 := by omega
    have hr' : (collatzStep^[2]) (b (t+1))=b t :=
      inverseEdge 1 (b t) (b (t+1)) hb' (by norm_num; exact hstep)
    rw [show T+(E+1)+2*(t+1)=T+(E+1)+2*t+2 by omega,Function.iterate_add_apply,hr']
    exact ih (fun k hk => hp k (by omega))

-- Full inverse run followed by a forward-tail restart. Every positive e and t is allowed.
private theorem longBlockArithmetic (p y t : ℕ) (hp : p%2=0)
    (h : 3^(t+2)*y+13*3^(t+1)=2^(t+4)*(p+2)) :
    ∃ a : ℕ→ℕ, 3*a 0+1=p ∧ (∀ j<t,3*a (j+1)+1=2*a j) ∧
      3*y=16*a t+3 ∧ a 0%2=1 ∧ a t%2=1 := by
  have hd : 3^(t+1) ∣ 2^(t+4)*(p+2) := by
    refine ⟨3*y+13,?_⟩
    rw [←h,show t+2=(t+1)+1 by omega,pow_succ]
    ring
  have hcop : Nat.Coprime (3^(t+1)) (2^(t+4)) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨c,hc⟩ := hcop.dvd_of_dvd_mul_left hd
  have hcpos : 0<c := by
    by_contra! hz
    have hc0 : c=0 := by omega
    rw [hc0,Nat.mul_zero] at hc
    omega
  have hcancel : 3*y+13=2^(t+4)*c := by
    apply Nat.mul_left_cancel (pow_pos (by decide : 0<(3:ℕ)) (t+1))
    calc
      3^(t+1)*(3*y+13) = 3^(t+2)*y+13*3^(t+1) := by rw [show t+2=(t+1)+1 by omega,pow_succ]; ring
      _ = 2^(t+4)*(p+2) := h
      _ = 3^(t+1)*(2^(t+4)*c) := by rw [hc]; ring
  let a := fun j : ℕ => 2^j*3^(t-j)*c-1
  have ha : ∀ j, a j+1=2^j*3^(t-j)*c := by
    intro j
    have hpos : 0<2^j*3^(t-j)*c := mul_pos (mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) hcpos
    dsimp [a]
    omega
  have hR : 3*a 0+1=p := by
    have h0 : a 0+1=3^t*c := by simpa using ha 0
    have hp2 : p+2=3*(3^t*c) := by rw [hc,pow_succ]; ring
    omega
  have hG : ∀ j<t,3*a (j+1)+1=2*a j := by
    intro j hj
    have h0:=ha j
    have h1:=ha (j+1)
    rw [show t-j=t-(j+1)+1 by omega,pow_succ] at h0
    rw [pow_succ (2:ℕ) j] at h1
    have he : 3*(a (j+1)+1)=2*(a j+1) := by rw [h0,h1]; ring
    omega
  have hF : 3*y=16*a t+3 := by
    have hlast : a t+1=2^t*c := by simpa using ha t
    have hc' : 3*y+13=16*(2^t*c) := by rw [hcancel,pow_add]; norm_num; ring
    omega
  have hodd0 : a 0%2=1 := by omega
  have hodd : ∀ j≤t,a j%2=1 := by
    intro j hj
    cases j with
    | zero => exact hodd0
    | succ k => have hk:=hG k (by omega); omega
  exact ⟨a,hR,hG,hF,hodd0,hodd t (by omega)⟩

private theorem longBlockEdge (e t x y : ℕ) (he : 0<e)
    (h : 3^(t+2)*y+13*3^(t+1)=2^(t+4)*(2^e*x+2)) :
    y%2=1 ∧ (collatzStep^[e+6+2*t]) y=x := by
  let p := 2^e*x
  obtain ⟨e',he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  have hp2 : p=2*(2^e'*x) := by dsimp [p]; rw [he',pow_succ]; ring
  have hpe : p%2=0 := by rw [hp2]; simp
  obtain ⟨a,hR,hG,hF,ho,hot⟩ := longBlockArithmetic p y t hpe (by simpa [p] using h)
  have hreach : ∀ j≤t,(collatzStep^[e+1+2*j]) (a j)=x := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using inverseEdge e x (a 0) ho (by simpa [p] using hR)
    | succ j ih =>
      intro hj
      have hjg:=hG j (by omega)
      have hjodd : a (j+1)%2=1 := by omega
      have he := inverseEdge 1 (a j) (a (j+1)) hjodd (by norm_num; exact hjg)
      rw [show e+1+2*(j+1)=e+1+2*j+2 by omega,Function.iterate_add_apply,he]
      exact ih (by omega)
  obtain ⟨hy,hf⟩ := fEdge (a t) y hot hF
  refine ⟨hy,?_⟩
  rw [show e+6+2*t=(e+1+2*t-1)+6 by omega,Function.iterate_add_apply,hf]
  change (collatzStep^[e+1+2*t-1]) ((collatzStep^[1]) (a t))=x
  rw [←Function.iterate_add_apply,show e+1+2*t-1+1=e+1+2*t by omega,hreach t (by omega)]

private theorem extendedRestartChain (b e d : ℕ→ℕ) (s T v : ℕ)
    (ho : b 0%2=1) (ht : 0<T) (hs : (collatzStep^[T]) (b 0)=v)
    (hp : ∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2))) :
    b s%2=1 ∧ ∃ U : ℕ,0<U ∧ (collatzStep^[U]) (b s)=v := by
  induction s with
  | zero => exact ⟨ho,T,ht,hs⟩
  | succ s ih =>
    obtain ⟨hodd,U,hU,hreach⟩ := ih (fun k hk => hp k (by omega))
    rcases hp s (by omega) with hF | hG | ⟨he,hd,hL⟩
    · obtain ⟨hy,hf⟩ := fEdge (b s) (b (s+1)) hodd hF
      refine ⟨hy,U+5,by omega,?_⟩
      rw [show U+5=(U-1)+6 by omega,Function.iterate_add_apply,hf]
      change (collatzStep^[U-1]) ((collatzStep^[1]) (b s))=v
      rw [←Function.iterate_add_apply,show U-1+1=U by omega,hreach]
    · have hy : b (s+1)%2=1 := by omega
      have hg := inverseEdge 1 (b s) (b (s+1)) hy (by norm_num; exact hG)
      refine ⟨hy,U+2,by omega,?_⟩
      rw [Function.iterate_add_apply,hg,hreach]
    · obtain ⟨hy,hm⟩ := longBlockEdge (e s) (d s) (b s) (b (s+1)) he hL
      exact ⟨hy,U+(e s+6+2*d s),by omega,by rw [Function.iterate_add_apply,hm,hreach]⟩


private theorem extendedNone (n : ℕ) (hw : ¬ (∃ (b c e d : ℕ→ℕ) (s t E : ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))∧0<E∧3*c 0+1=2^E*b s∧(∀ k<t,3*c (k+1)+1=2*c k)∧0<c t∧c t<n∧c t%3≠0)) : (∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0)) := by
  intro b c e d s t E hs hblock he hR hG
  by_cases h0 : c t=0
  · exact Or.inl h0
  by_cases hle : n≤c t
  · exact Or.inr (Or.inl hle)
  by_cases h3 : c t%3=0
  · exact Or.inr (Or.inr h3)
  exact False.elim (hw ⟨b,c,e,d,s,t,E,hs,hblock,he,hR,hG,Nat.pos_of_ne_zero h0,lt_of_not_ge hle,h3⟩)

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443≠88533554000→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge holdR2 g hfail
  classical
  by_cases hw : ∃ (b c e d : ℕ→ℕ) (s t E : ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))∧0<E∧3*c 0+1=2^E*b s∧(∀ k<t,3*c (k+1)+1=2*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨b,c,e,d,s,t,E,hs,hblock,he,hR,hG,hpos,hlt,h3⟩ := hw
    have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
    obtain ⟨hodd,hstart⟩ := initialBridge n h4 hregion
    obtain ⟨_,U,_,hchain⟩ := extendedRestartChain b e d s 33 ((collatzStep^[2]) n)
      (by rw [hs];exact hodd) (by decide) (by rw [hs];exact hstart) hblock
    have hterm := terminalReach b c s t U ((collatzStep^[2]) n) E he hchain hR hG
    exact Or.inr ⟨c t,2,U+(E+1)+2*t,hpos,hlt,h3,hterm.symm⟩
  · have hrestart := extendedNone n hw
    by_cases hnew : n%847288609443=88533554000
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart hnew hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart hnew hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
