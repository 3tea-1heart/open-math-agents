import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

private theorem baseReplay (q : ℕ) : (collatzStep^[30]) (1572864*q+360063) = 3188646*q+729953 := by
  rw [show (30:ℕ)=28+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (28:ℕ)=26+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (26:ℕ)=24+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (24:ℕ)=22+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 5308416 1215215 7962624 1822823 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (22:ℕ)=20+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 7962624 1822823 11943936 2734235 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (20:ℕ)=18+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 11943936 2734235 17915904 4101353 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (18:ℕ)=15+(2+1) by decide, Function.iterate_add_apply, affineEdge 2 17915904 4101353 13436928 3076015 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (15:ℕ)=13+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 13436928 3076015 20155392 4614023 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (13:ℕ)=11+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 20155392 4614023 30233088 6921035 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (11:ℕ)=9+(1+1) by decide, Function.iterate_add_apply, affineEdge 1 30233088 6921035 45349632 10381553 q (by decide) (by decide) (by decide) (by decide)]
  rw [show (9:ℕ)=6+(2+1) by decide, Function.iterate_add_apply, affineEdge 2 45349632 10381553 34012224 7786165 q (by decide) (by decide) (by decide) (by decide)]
  exact affineEdge 5 34012224 7786165 3188646 729953 q (by decide) (by decide) (by decide) (by decide)

private theorem edge (x y e : ℕ) (hx : x%2=1) (h : 3*x+1=2^e*y) :
    (collatzStep^[e+1]) x = y := by
  have ho : ¬ Even x := by
    intro hh
    have := Nat.even_iff.mp hh
    omega
  rw [Function.iterate_add_apply, Function.iterate_one, collatzStep, if_neg ho, h, halvePow]

private theorem later3 (q : ℕ) :
    let b := 3^3*(1572864*q+360063+1)/2^3-1
    0<b ∧ b%2=1 ∧ (collatzStep^[24]) b=3188646*q+729953 := by
  have hraw : 3^3*(1572864*q+360063+1)=2^3*(5308416*q+1215215+1) := by norm_num; ring
  have hc : 3^3*(1572864*q+360063+1)/2^3-1=5308416*q+1215215 := by
    rw [hraw,Nat.mul_div_cancel_left _ (by decide : 0<2^3)]
    omega
  have hpre : (collatzStep^[6]) (1572864*q+360063)=5308416*q+1215215 := by
    rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (4:ℕ)=2+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
    exact affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [hc]
  refine ⟨by omega,by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [←hpre,←Function.iterate_add_apply,show (24:ℕ)+6=30 by decide,baseReplay]

private theorem later4 (q : ℕ) :
    let b := 3^4*(1572864*q+360063+1)/2^4-1
    0<b ∧ b%2=1 ∧ (collatzStep^[22]) b=3188646*q+729953 := by
  have hraw : 3^4*(1572864*q+360063+1)=2^4*(7962624*q+1822823+1) := by norm_num; ring
  have hc : 3^4*(1572864*q+360063+1)/2^4-1=7962624*q+1822823 := by
    rw [hraw,Nat.mul_div_cancel_left _ (by decide : 0<2^4)]
    omega
  have hpre : (collatzStep^[8]) (1572864*q+360063)=7962624*q+1822823 := by
    rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (4:ℕ)=2+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)]
    exact affineEdge 1 5308416 1215215 7962624 1822823 q (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [hc]
  refine ⟨by omega,by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [←hpre,←Function.iterate_add_apply,show (22:ℕ)+8=30 by decide,baseReplay]

private theorem later5 (q : ℕ) :
    let b := 3^5*(1572864*q+360063+1)/2^5-1
    0<b ∧ b%2=1 ∧ (collatzStep^[20]) b=3188646*q+729953 := by
  have hraw : 3^5*(1572864*q+360063+1)=2^5*(11943936*q+2734235+1) := by norm_num; ring
  have hc : 3^5*(1572864*q+360063+1)/2^5-1=11943936*q+2734235 := by
    rw [hraw,Nat.mul_div_cancel_left _ (by decide : 0<2^5)]
    omega
  have hpre : (collatzStep^[10]) (1572864*q+360063)=11943936*q+2734235 := by
    rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (4:ℕ)=2+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 5308416 1215215 7962624 1822823 q (by decide) (by decide) (by decide) (by decide)]
    exact affineEdge 1 7962624 1822823 11943936 2734235 q (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [hc]
  refine ⟨by omega,by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [←hpre,←Function.iterate_add_apply,show (20:ℕ)+10=30 by decide,baseReplay]

private theorem later6 (q : ℕ) :
    let b := 3^6*(1572864*q+360063+1)/2^6-1
    0<b ∧ b%2=1 ∧ (collatzStep^[18]) b=3188646*q+729953 := by
  have hraw : 3^6*(1572864*q+360063+1)=2^6*(17915904*q+4101353+1) := by norm_num; ring
  have hc : 3^6*(1572864*q+360063+1)/2^6-1=17915904*q+4101353 := by
    rw [hraw,Nat.mul_div_cancel_left _ (by decide : 0<2^6)]
    omega
  have hpre : (collatzStep^[12]) (1572864*q+360063)=17915904*q+4101353 := by
    rw [show (12:ℕ)=10+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 1572864 360063 2359296 540095 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (10:ℕ)=8+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 2359296 540095 3538944 810143 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (8:ℕ)=6+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 3538944 810143 5308416 1215215 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (6:ℕ)=4+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 5308416 1215215 7962624 1822823 q (by decide) (by decide) (by decide) (by decide)]
    rw [show (4:ℕ)=2+(1+1) by decide,Function.iterate_add_apply,affineEdge 1 7962624 1822823 11943936 2734235 q (by decide) (by decide) (by decide) (by decide)]
    exact affineEdge 1 11943936 2734235 17915904 4101353 q (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [hc]
  refine ⟨by omega,by rw [Nat.add_mod,Nat.mul_mod]; norm_num,?_⟩
  rw [←hpre,←Function.iterate_add_apply,show (18:ℕ)+12=30 by decide,baseReplay]

private theorem restartLater (n j : ℕ) (hb : n%4=3) (hr : n%531441=486635) (hlo : 3≤j) (hhi : j≤6) :
    let a := (131072*n-142459)/177147
    let b := (3^j*(a+1))/2^j-1
    0<b ∧ b%2=1 ∧ (collatzStep^[30-2*j]) b=(collatzStep^[2]) n := by
  let q0 := n/531441
  have hn0 : n=531441*q0+486635 := by
    calc
      n=n%531441+531441*(n/531441) := (Nat.mod_add_div n 531441).symm
      _=531441*q0+486635 := by rw [hr,Nat.add_comm]
  have hq0 : q0%4=0 := by
    rw [hn0,Nat.add_mod,Nat.mul_mod] at hb
    have hlt : q0%4<4 := Nat.mod_lt _ (by decide)
    have hcases : q0%4=0 ∨ q0%4=1 ∨ q0%4=2 ∨ q0%4=3 := by omega
    rcases hcases with hh | hh | hh | hh
    · exact hh
    · norm_num [hh] at hb
    · norm_num [hh] at hb
    · norm_num [hh] at hb
  let q := q0/4
  have hq : q0=4*q := by
    calc
      q0=q0%4+4*(q0/4) := (Nat.mod_add_div q0 4).symm
      _=4*q := by rw [hq0,zero_add]
  have hn' : n=2125764*q+486635 := by rw [hn0,hq]; ring
  let a := (131072*n-142459)/177147
  have ha : a=1572864*q+360063 := by
    have heq : 131072*n=177147*(1572864*q+360063)+142459 := by rw [hn']; ring
    dsimp [a]
    rw [heq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < 177147)]

  change 0<3^j*(a+1)/2^j-1 ∧ (3^j*(a+1)/2^j-1)%2=1 ∧ (collatzStep^[30-2*j]) (3^j*(a+1)/2^j-1)=(collatzStep^[2]) n
  rw [ha,hn',affineEdge 1 2125764 486635 3188646 729953 q (by decide) (by decide) (by decide) (by decide)]
  have hj : j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hj with rfl|rfl|rfl|rfl
  · exact later3 q
  · exact later4 q
  · exact later5 q
  · exact later6 q

private def invData (w : List ℕ) : ℕ×ℕ :=
  w.foldr (fun (e:ℕ) (p:ℕ×ℕ) => (e+p.1,2^p.1+3*p.2)) (0,0)

private theorem pow2_mod3 (E : ℕ) : 2^E%3=1∨2^E%3=2 := by
  induction E with
  | zero => decide
  | succ E ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h
    · right;norm_num [h]
    · left;norm_num [h]

private theorem inverse_head (e E D b m V : ℕ) (he : 0<e) (hb : 0<b)
    (h : 3^(D+1)*m+(2^E+3*V)=2^(e+E)*b) :
    ∃ y:ℕ,0<y ∧ y%2=1 ∧ 3*y+1=2^e*b ∧ 3^D*m+V=2^E*y := by
  have hmul : 3*(3^D*m+V)+2^E=2^E*(2^e*b) := by
    calc
      3*(3^D*m+V)+2^E=(3^D*3)*m+(2^E+3*V) := by ring
      _=(2^e*2^E)*b := by simpa only [pow_succ,pow_add] using h
      _=2^E*(2^e*b) := by ring
  have hm : (2^E*(2^e*b))%3=2^E%3 := by rw [←hmul];simp [Nat.add_mod,Nat.mul_mod]
  rw [Nat.mul_mod] at hm
  have hlt : (2^e*b)%3<3 := Nat.mod_lt _ (by decide)
  have hcases : (2^e*b)%3=0∨(2^e*b)%3=1∨(2^e*b)%3=2 := by omega
  have hres : (2^e*b)%3=1 := by
    rcases pow2_mod3 E with hE|hE
    · rcases hcases with h0|h1|h2
      · norm_num [hE,h0] at hm
      · exact h1
      · norm_num [hE,h2] at hm
    · rcases hcases with h0|h1|h2
      · norm_num [hE,h0] at hm
      · exact h1
      · norm_num [hE,h2] at hm
  let y := (2^e*b)/3
  have hy : 3*y+1=2^e*b := by
    have hdiv := Nat.mod_add_div (2^e*b) 3
    rw [hres] at hdiv
    omega
  have hp : 2≤2^e*b := by
    have hpow : 2≤2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤e)
    exact Nat.mul_le_mul hpow (Nat.succ_le_of_lt hb)
  have hyo : y%2=1 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
    have hh : 2^e*b=2*(2^l*b) := by rw [hl,pow_succ];ring
    rw [hh] at hy
    omega
  have htail : 3^D*m+V=2^E*y := by
    rw [←hy] at hmul
    have hmul' : 2^E*(3*y+1)=3*(2^E*y)+2^E := by ring
    rw [hmul'] at hmul
    omega
  exact ⟨y,by omega,hyo,hy,htail⟩

private theorem inverse_word (w : List ℕ) (b m : ℕ) (hb : 0<b) (hbo : b%2=1)
    (hpos : ∀ e∈w,0<e)
    (hdesc : 3^w.length*m+(invData w).2=2^(invData w).1*b) :
    0 < m ∧ m%2=1 ∧ (collatzStep^[w.length+(invData w).1]) m=b := by
  induction w generalizing b m with
  | nil =>
    have hm : m=b := by simpa [invData] using hdesc
    subst m
    exact ⟨hb,hbo,by simp [invData]⟩
  | cons e w ih =>
    let p := invData w
    have hdesc' : 3^(w.length+1)*m+(2^p.1+3*p.2)=2^(e+p.1)*b := by
      simpa [invData,List.foldr_cons,p] using hdesc
    obtain ⟨y,hy,hyo,hrel,htail⟩ := inverse_head e p.1 w.length b m p.2 (hpos e (by simp)) hb hdesc'
    obtain ⟨hm,hmo,hrep⟩ := ih y m hy hyo (fun f hf=>hpos f (by simp [hf])) htail
    have hedge := edge y b e hyo hrel
    refine ⟨hm,hmo,?_⟩
    change (collatzStep^[w.length+1+(e+p.1)]) m=b
    rw [show w.length+1+(e+p.1)=e+1+(w.length+p.1) by omega,Function.iterate_add_apply,hrep,hedge]

private theorem descriptor_smaller (w : List ℕ) (b m n : ℕ)
    (hdesc : 3^w.length*m+(invData w).2=2^(invData w).1*b)
    (hsize : 2^(invData w).1*b<3^w.length*n+(invData w).2) : m<n := by
  rw [←hdesc] at hsize
  have h : 3^w.length*m<3^w.length*n := by omega
  exact Nat.lt_of_mul_lt_mul_left h

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323≠486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→((131072*n-142459)/177147)%81=3→¬(∃ w:List ℕ,3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=> (e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=(9*((131072*n-142459)/177147)+5)/4;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→((131072*n-142459)/177147)%243=3→¬(∃ j : ℕ, 3 ≤ j ∧ j ≤ 6 ∧ ∃ w : List ℕ, 3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=>(e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=3^j*(((131072*n-142459)/177147)+1)/2^j-1;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243≠41→n%243=149→n%531441∉[132341,309488]→n%531441=486635→n%129140163∉[4738163,90831605]→n%4782969≠1549517→n%4782969≠3143840→n%129140163≠47784884→n%1594323≠1018076→let a:ℕ:=(131072*n-142459)/177147;let f:ℕ→ℕ:=fun x=>16*(x/3)+1;¬(∃ k t z:ℕ,0<k∧0<t∧0<z∧z%2=0∧(∀ j<k,(f^[j]) a%3=0)∧(f^[k]) a+1=3^t*z∧131072*16^k*2^t≤177147*3^(k+t)∧(2^t*z-1)%3≠0)→n%1594323≠486635→¬(∃ N:ℕ,∃ a:ℕ→ℕ,∃ w:ℕ→ℝ,0<N∧a 0=(131072*n-142459)/177147∧w 0=1∧(∀ i,0<w i)∧(∀ i<N,(∃ r c:ℕ,a i=3^r*c∧a (i+1)=4^(r+1)*c+1∧w (i+1)*(4:ℝ)^(r+1)=w i*(3:ℝ)^r)∨∃ e:ℕ,0<e∧3*a (i+1)+1=2^e*a i∧w (i+1)*(2:ℝ)^e=3*w i)∧0<a N∧a N%3≠0∧5*(a 0:ℝ)+3<(∑ i∈Finset.range N,w i)+w N*(5*(n:ℝ)+3))→((131072*n-142459)/177147)%81=3→¬(∃ w:List ℕ,3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=> (e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=(9*((131072*n-142459)/177147)+5)/4;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→((131072*n-142459)/177147)%243≠3→¬(∃ j : ℕ, 3 ≤ j ∧ j ≤ 6 ∧ ∃ w : List ℕ, 3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=w.foldr (fun (e:ℕ) (q:ℕ×ℕ)=>(e+q.1,2^q.1+3*q.2)) (0,0);let b:ℕ:=3^j*(((131072*n-142459)/177147)+1)/2^j-1;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2))→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch a f hold hbranch2 hweighted hr hprior g hfail
  have h4 : n%4=3 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 4608)).symm.trans (by rw [h0] <;> decide)
  by_cases hcert : ∃ j : ℕ, 3 ≤ j ∧ j ≤ 6 ∧ ∃ w : List ℕ, 3 ≤ w.headD 0 ∧ (∀ e ∈ w, 0 < e) ∧ (let p:=invData w;let b:ℕ:=3^j*(((131072*n-142459)/177147)+1)/2^j-1;∃ m : ℕ, 0 < m ∧ m%3 ≠ 0 ∧ 3^w.length*m+p.2=2^p.1*b ∧ 2^p.1*b<3^w.length*n+p.2)
  · obtain ⟨j,hlo,hhi,w,_,hpos,m,hm,hcop,hdesc,hsize⟩ := hcert
    let b:ℕ := 3^j*(((131072*n-142459)/177147)+1)/2^j-1
    obtain ⟨hbpos,hbo,hreach⟩ := restartLater n j h4 hbad hlo hhi
    change 0<b at hbpos
    change b%2=1 at hbo
    change (collatzStep^[30-2*j]) b=(collatzStep^[2]) n at hreach
    have hsmall : m<n := descriptor_smaller w b m n hdesc hsize
    obtain ⟨_,_,hre⟩ := inverse_word w b m hbpos hbo hpos hdesc
    refine Or.inr ⟨m,2,30-2*j+(w.length+(invData w).1),hm,hsmall,hcop,?_⟩
    rw [Function.iterate_add_apply,hre,hreach]
  · by_cases hs : ((131072*n-142459)/177147)%243=3
    · exact h1 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch hold hbranch2 hweighted hr hprior hs hcert hfail
    · exact h2 n hn h0 h27 ha hb hc hd h41 h149 h531 hbad h129 hcut hcut2 hx hbranch hold hbranch2 hweighted hr hprior hs hcert hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
