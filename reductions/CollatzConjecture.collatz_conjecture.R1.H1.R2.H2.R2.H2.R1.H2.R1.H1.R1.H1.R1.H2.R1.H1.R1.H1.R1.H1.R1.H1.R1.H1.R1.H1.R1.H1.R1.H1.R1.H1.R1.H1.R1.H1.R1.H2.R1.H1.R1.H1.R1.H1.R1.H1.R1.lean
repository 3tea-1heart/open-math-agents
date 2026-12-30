import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Refinement of the first Collatz residual by arbitrary inverse chains and an exact ternary exclusion. -/

-- Credit: @TheBeems
-- Extend the terminal mechanism to arbitrary guarded inverse chains from the first later shared-tail state.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

-- The first two ordinary steps from an odd number give the next
-- halved odd-step value. The shared tail is therefore 31 steps later.
private theorem laterBridge (x U v : ℕ) (ho : x%2=1) (hU : 2≤U)
    (hs : (collatzStep^[U]) x=v) :
    (collatzStep^[U-2]) ((3*x+1)/2)=v := by
  have htwo : 3*x+1=2*((3*x+1)/2) := by omega
  have hy : (collatzStep^[2]) x=(3*x+1)/2 := by
    calc
      (collatzStep^[2]) x = collatzStep (collatzStep x) := by
        rw [show (2:ℕ)=1+1 by decide,Function.iterate_add_apply,
          Function.iterate_one]
      _ = collatzStep (3*x+1) := congrArg collatzStep (oddStep x ho)
      _ = collatzStep (2*((3*x+1)/2)) := congrArg collatzStep htwo
      _ = (3*x+1)/2 := halve _
  calc
    (collatzStep^[U-2]) ((3*x+1)/2) = (collatzStep^[U-2]) ((collatzStep^[2]) x) :=
      congrArg (collatzStep^[U-2]) hy.symm
    _ = (collatzStep^[(U-2)+2]) x := by rw [Function.iterate_add_apply]
    _ = v := by rw [Nat.sub_add_cancel hU]; exact hs

-- Every guarded inverse step has an odd, hence positive output.
private theorem positiveInverseOdd (e x y : ℕ) (he : 0<e)
    (h : 3*y+1=2^e*x) : y%2=1 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  have heq : 3*y+1=2*(2^k*x) := by
    calc
      _ = 2^e*x := h
      _ = _ := by rw [hk,pow_succ]; ring
  omega

-- Arbitrary finite guarded inverse chains after an existing shared-tail state.
private theorem arbitraryInverseReach (a e : ℕ→ℕ) (t U v : ℕ)
    (hs : (collatzStep^[U]) (a 0)=v)
    (hp : ∀ k<t,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k) :
    ∃ V : ℕ, (collatzStep^[V]) (a t)=v := by
  induction t with
  | zero => exact ⟨U,hs⟩
  | succ t ih =>
    obtain ⟨V,hV⟩ := ih (fun k hk => hp k (by omega))
    obtain ⟨he,hstep⟩ := hp t (by omega)
    have hy := positiveInverseOdd (e t) (a t) (a (t+1)) he hstep
    have hedge := inverseEdge (e t) (a t) (a (t+1)) hy hstep
    exact ⟨V+(e t+1),by rw [Function.iterate_add_apply,hedge,hV]⟩

-- Exact affine coefficient identities avoid reducing large numerals
-- inside the match-expression path proof.
private theorem forcedAffineF (u a b c d : ℕ)
    (ha : 3*c=16*a) (hb : 3*d=16*b+3) :
    3*(c*u+d)=16*(a*u+b)+3 := by
  calc
    3*(c*u+d)=(3*c)*u+3*d := by ring
    _=(16*a)*u+(16*b+3) := by rw [ha,hb]
    _=16*(a*u+b)+3 := by ring

private theorem forcedAffineG (u a b c d : ℕ)
    (ha : 3*c=2*a) (hb : 3*d+1=2*b) :
    3*(c*u+d)+1=2*(a*u+b) := by
  calc
    3*(c*u+d)+1=(3*c)*u+(3*d+1) := by ring
    _=(2*a)*u+2*b := by rw [ha,hb]
    _=2*(a*u+b) := by ring

private theorem forcedAffineM2 (u a b c d : ℕ)
    (ha : 27*c=128*a) (hb : 27*d+53=128*b) :
    27*(c*u+d)+53=2^(2+5)*(a*u+b) := by
  calc
    27*(c*u+d)+53=(27*c)*u+(27*d+53) := by ring
    _=(128*a)*u+128*b := by rw [ha,hb]
    _=128*(a*u+b) := by ring
    _=2^(2+5)*(a*u+b) := by norm_num

-- The inherited old eight-choice no-stop guard excludes this exact next
-- ternary digit. The whole nine-edge path is affine in the CRT parameter.
private theorem noStopForcesDigit (n : ℕ)
    (hstop : ¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)) :
    n%2541865828329≠88533554000 := by
  intro hn
  let q := n/2541865828329
  have hq : n=2541865828329*q+88533554000 := by
    calc
      n=n%2541865828329+2541865828329*(n/2541865828329) :=
        (Nat.mod_add_div n 2541865828329).symm
      _=2541865828329*q+88533554000 := by rw [hn,Nat.add_comm]
  let u := 524288*q+18261
  have hraw : 524288*n=531441*(4782969*u+128082)+409969 := by
    rw [hq]
    dsimp [u]
    ring
  have hsub : 524288*n-409969=531441*(4782969*u+128082) := by
    rw [hraw]
    simp
  have hx : (524288*n-409969)/531441=4782969*u+128082 := by
    rw [hsub]
    simp
  let b : ℕ→ℕ := fun j => match j with
    | 0 => 4782969*u+128082
    | 1 => 25509168*u+683105
    | 2 => 17006112*u+455403
    | 3 => 90699264*u+2428817
    | 4 => 60466176*u+1619211
    | 5 => 322486272*u+8635793
    | 6 => 214990848*u+5757195
    | 7 => 1146617856*u+30705041
    | 8 => 764411904*u+20470027
    | 9 => 3623878656*u+97043089
    | _ => 0
  let e : ℕ→ℕ := fun _ => 2
  apply hstop
  refine ⟨b,e,9,?_,?_,?_⟩
  · simpa [b] using hx.symm
  · intro k hk
    have hs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left
      exact forcedAffineF u 4782969 128082 25509168 683105 (by decide) (by decide)
    · right; left
      exact forcedAffineG u 25509168 683105 17006112 455403 (by decide) (by decide)
    · left
      exact forcedAffineF u 17006112 455403 90699264 2428817 (by decide) (by decide)
    · right; left
      exact forcedAffineG u 90699264 2428817 60466176 1619211 (by decide) (by decide)
    · left
      exact forcedAffineF u 60466176 1619211 322486272 8635793 (by decide) (by decide)
    · right; left
      exact forcedAffineG u 322486272 8635793 214990848 5757195 (by decide) (by decide)
    · left
      exact forcedAffineF u 214990848 5757195 1146617856 30705041 (by decide) (by decide)
    · right; left
      exact forcedAffineG u 1146617856 30705041 764411904 20470027 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      exact forcedAffineM2 u 764411904 20470027 3623878656 97043089 (by decide) (by decide)
  · change (3623878656*u+97043089)%27=13
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num

-- Isolate the tiny three-way residue calculation from the long
-- inherited theorem context. Avoid calling omega over all guard hypotheses.
private theorem smallThreeCases (k : ℕ) (hk : k<3) :
    k=0 ∨ k=1 ∨ k=2 := by omega

private theorem remainingDigit (n : ℕ)
    (h25 : n%847288609443=88533554000)
    (h0 : n%2541865828329≠88533554000) :
    n%2541865828329=935822163443 ∨ n%2541865828329=1783110772886 := by
  let r := n%2541865828329
  change r=935822163443 ∨ r=1783110772886
  have hsmall : r%847288609443=88533554000 :=
    (Nat.mod_mod_of_dvd n (by decide : 847288609443 ∣ 2541865828329)).trans h25
  have hlt : r<2541865828329 := Nat.mod_lt _ (by decide)
  have hq : r/847288609443<3 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<847288609443)).2
    exact hlt
  have hdecomp : r=847288609443*(r/847288609443)+88533554000 := by
    calc
      r=r%847288609443+847288609443*(r/847288609443) :=
        (Nat.mod_add_div r 847288609443).symm
      _=_ := by rw [hsmall,Nat.add_comm]
  rcases smallThreeCases _ hq with hz | ho | ht
  · exfalso
    apply h0
    change r=88533554000
    calc
      r=847288609443*(r/847288609443)+88533554000 := hdecomp
      _=_ := by norm_num [hz]
  · left
    calc
      r=847288609443*(r/847288609443)+88533554000 := hdecomp
      _=_ := by norm_num [ho]
  · right
    calc
      r=847288609443*(r/847288609443)+88533554000 := hdecomp
      _=_ := by norm_num [ht]

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=1783110772886→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 g hfail
  classical
  by_cases hw : ∃ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2∧(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨c,f,t,hc0,hchain,hpos,hlt,h3⟩ := hw
    have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
    obtain ⟨hodd,hstart⟩ := initialBridge n h4 hregion
    have hlater := laterBridge ((524288*n-409969)/531441) 33 ((collatzStep^[2]) n) hodd (by decide) hstart
    obtain ⟨V,hV⟩ := arbitraryInverseReach c f t 31 ((collatzStep^[2]) n)
      (by rw [hc0]; exact hlater) hchain
    exact Or.inr ⟨c t,2,V,hpos,hlt,h3,hV.symm⟩
  · have hnnew : (∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0)) := by
      intro c f t hc0 hchain
      by_cases hz : c t=0
      · exact Or.inl hz
      by_cases hge : n≤c t
      · exact Or.inr (Or.inl hge)
      by_cases hdiv : c t%3=0
      · exact Or.inr (Or.inr hdiv)
      exact False.elim (hw ⟨c,f,t,hc0,hchain,Nat.pos_of_ne_zero hz,lt_of_not_ge hge,hdiv⟩)
    have hnext := noStopForcesDigit n hbridge
    have hcases := remainingDigit n holdR2 hnext
    rcases hcases with hnext1 | hnext2
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext2 hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
