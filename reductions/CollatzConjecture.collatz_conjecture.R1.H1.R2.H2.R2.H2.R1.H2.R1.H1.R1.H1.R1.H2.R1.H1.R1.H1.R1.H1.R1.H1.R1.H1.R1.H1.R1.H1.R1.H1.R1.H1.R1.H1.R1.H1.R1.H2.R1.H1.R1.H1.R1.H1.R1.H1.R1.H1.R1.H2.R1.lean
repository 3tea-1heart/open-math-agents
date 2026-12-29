import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
open scoped BigOperators

/-! First-descending inverse witnesses from the ninth ordinary iterate with a linear exponent budget. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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




private theorem stepBound (n x y e : ℕ)
    (hn : 300<n) (hx : n ≤ x) (he : 0<e)
    (h : 3*y+1=2^e*x) :
    50*2^e*x ≤ 151*y := by
  have hpow : 2 ≤ 2^e := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
    rw [hu,pow_succ]
    have hpos : 0<2^u := by positivity
    omega
  have hmul : 2*n ≤ 2^e*x :=
    (Nat.mul_le_mul_left 2 hx).trans (Nat.mul_le_mul_right x hpow)
  have hy : 50 ≤ y := by omega
  calc
    50*2^e*x = 50*(3*y+1) := by rw [h]; ring
    _ ≤ 151*y := by omega

private theorem grow (n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hn : 300<n) (hpre : ∀ k<s,n ≤ a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k) :
    50^s*2^(∑ k ∈ Finset.range s, e k)*a 0 ≤ 151^s*a s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hprev := ih (fun k hk => hpre k (by omega)) (fun k hk => hp k (by omega))
    obtain ⟨he,hh⟩ := hp s (by omega)
    have hs := stepBound n (a s) (a (s+1)) (e s) hn (hpre s (by omega)) he hh
    rw [Finset.sum_range_succ,pow_succ,pow_add,pow_succ]
    calc
      (50^s*50)*(2^(∑ k ∈ Finset.range s, e k)*2^(e s))*a 0 =
          (50*2^(e s))*(50^s*2^(∑ k ∈ Finset.range s, e k)*a 0) := by ring
      _ ≤ (50*2^(e s))*(151^s*a s) := Nat.mul_le_mul_left _ hprev
      _ = 151^s*(50*2^(e s)*a s) := by ring
      _ ≤ 151^s*(151*a (s+1)) := Nat.mul_le_mul_left _ hs
      _ = (151^s*151)*a (s+1) := by ring

/-- All first-descent positive inverse words on an odd seed satisfy the
    linear total-exponent budget; no upper bound on their length is assumed. -/
private theorem exponent_sum_lt (n s : ℕ) (a e : ℕ→ℕ)
    (hn : 300<n) (hs : 0<s)
    (hpre : ∀ k<s,n ≤ a k)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) :
    5*(∑ k ∈ Finset.range s, e k)<8*s := by
  classical
  let E := ∑ k ∈ Finset.range s, e k
  have hprod : 50^s*2^E*a 0 ≤ 151^s*a s := grow n a e s hn hpre hp
  have hsmall : a s<a 0 := lt_of_lt_of_le hm (hpre 0 hs)
  have hlt : 50^s*2^E<151^s := by
    by_contra! hge
    have hbad : 151^s*a 0 ≤ 50^s*2^E*a 0 := Nat.mul_le_mul_right _ hge
    have hcontra : 151^s*a s < 151^s*a 0 :=
      Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
    exact (not_lt_of_ge (hbad.trans hprod)) hcontra
  have hleft : 50^(s*5)*2^(E*5) < 151^(s*5) := by
    have hl5 : (50^s*2^E)^5 < (151^s)^5 := by gcongr
    simpa only [mul_pow,←pow_mul] using hl5
  have hright : 151^(s*5)<50^(s*5)*2^(8*s) := by
    have hnum : 151^5<50^5*2^8 := by decide
    have hpw : (151^5)^s < (50^5*2^8)^s := by gcongr
    simpa only [mul_pow,←pow_mul,Nat.mul_comm 5 s] using hpw
  have hresult := hleft.trans hright
  change 5*E<8*s
  by_contra! hnot
  have hle : 8*s ≤ E*5 := by omega
  have hpw : 2^(8*s) ≤ 2^(E*5) := by gcongr <;> decide
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hpw)) hresult


private theorem ninthTail (n : ℕ) (h32:n%32=27) :
    (collatzStep^[9]) n=(81*n+85)/32 := by
  have ho0 : n%2=1 := by omega
  have ho1 : ((3*n+1)/2)%2=1 := by omega
  have ho2 : ((9*n+5)/8)%2=1 := by omega
  have ho3 : ((27*n+23)/16)%2=1 := by omega
  have h1 : 3*n+1=2^1*((3*n+1)/2) := by change 3*n+1=2*((3*n+1)/2); omega
  have h2 : 3*((3*n+1)/2)+1=2^2*((9*n+5)/8) := by change 3*((3*n+1)/2)+1=4*((9*n+5)/8); omega
  have h3 : 3*((9*n+5)/8)+1=2^1*((27*n+23)/16) := by change 3*((9*n+5)/8)+1=2*((27*n+23)/16); omega
  have h4 : 3*((27*n+23)/16)+1=2^1*((81*n+85)/32) := by change 3*((27*n+23)/16)+1=2*((81*n+85)/32); omega
  have e1 : (collatzStep^[2]) n=(3*n+1)/2 := inverseEdge 1 _ _ ho0 h1
  have e2 : (collatzStep^[3]) ((3*n+1)/2)=(9*n+5)/8 := inverseEdge 2 _ _ ho1 h2
  have e3 : (collatzStep^[2]) ((9*n+5)/8)=(27*n+23)/16 := inverseEdge 1 _ _ ho2 h3
  have e4 : (collatzStep^[2]) ((27*n+23)/16)=(81*n+85)/32 := inverseEdge 1 _ _ ho3 h4
  rw [show (9:ℕ)=7+2 by decide,Function.iterate_add_apply,e1,
    show (7:ℕ)=4+3 by decide,Function.iterate_add_apply,e2,
    show (4:ℕ)=2+2 by decide,Function.iterate_add_apply,e3,e4]

private theorem firstDescent (n : ℕ) (a e : ℕ→ℕ) (s : ℕ)
    (hn : 300<n) (hstart : n ≤ a 0)
    (hp : ∀ k<s,0<e k ∧ 3*a (k+1)+1=2^(e k)*a k)
    (hm : a s<n) (hu : a s%3≠0) :
    ∃ t ≤ s, 0<a t ∧ a t<n ∧ a t%3≠0 ∧ (∀ k<t,n ≤ a k) ∧
      5*(∑ k ∈ Finset.range t,e k)<8*t := by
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
  exact ⟨t,hle,hpositive,ht,hunit,hpre,exponent_sum_lt n t a e hn hpos hpre hpath ht⟩

private theorem ninthDichotomy (n : ℕ) (hn : 300<n) (hr:n%16384=859) :
    (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m) ∨
    (∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(81*n+85)/32→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n ≤ c k)→5*(∑ k ∈ Finset.range t,f k)<8*t→(c t=0∨n ≤ c t∨c t%3=0)) := by
  classical
  have h32 : n%32=27 := (Nat.mod_mod_of_dvd n (by decide : 32 ∣ 16384)).symm.trans (by rw [hr])
  have htail := ninthTail n h32
  by_cases hw : ∃ (c f:ℕ→ℕ) (t:ℕ),c 0=(81*n+85)/32∧(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨c,f,t,hc0,hchain,hpos,hlt,h3⟩ := hw
    have hseed : n ≤ c 0 := by rw [hc0]; omega
    obtain ⟨u,hu,hup,hus,hu3,hupre,hucap⟩ := firstDescent n c f t hn hseed hchain hlt h3
    have hstart : (collatzStep^[0]) (c 0)=(81*n+85)/32 := hc0
    obtain ⟨V,hV⟩ := arbitraryInverse c f u 0 ((81*n+85)/32) hstart
      (fun k hk => hchain k (lt_of_lt_of_le hk hu))
    exact Or.inl ⟨c u,9,V,hup,hus,hu3,htail.trans hV.symm⟩
  · right
    intro c f t hc0 hchain hpre hcap
    by_cases hz : c t=0
    · exact Or.inl hz
    by_cases hge : n ≤ c t
    · exact Or.inr (Or.inl hge)
    by_cases hdiv : c t%3=0
    · exact Or.inr (Or.inr hdiv)
    exact False.elim (hw ⟨c,f,t,hc0,hchain,Nat.pos_of_ne_zero hz,lt_of_not_ge hge,hdiv⟩)

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(81*n+85)/32→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→5*(∑ k ∈ Finset.range t,f k)<8*t→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987≠935822163443→n%7625597484987=3477687991772→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(81*n+85)/32→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(∀ k<t,n≤c k)→5*(∑ k ∈ Finset.range t,f k)<8*t→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987≠935822163443→n%7625597484987≠3477687991772→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 ha0 hban hnext2 g hfail
  rcases ninthDichotomy n hn hr with hw | hguard
  · exact Or.inr hw
  · by_cases hs : n%7625597484987=3477687991772
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hs hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hs hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
