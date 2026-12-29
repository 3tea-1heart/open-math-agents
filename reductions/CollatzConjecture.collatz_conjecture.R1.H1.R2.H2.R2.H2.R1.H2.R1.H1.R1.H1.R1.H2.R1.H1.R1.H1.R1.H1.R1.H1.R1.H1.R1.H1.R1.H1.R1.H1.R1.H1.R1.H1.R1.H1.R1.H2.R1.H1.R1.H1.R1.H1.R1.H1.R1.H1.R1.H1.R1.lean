import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Extend to the later odd anchor at five ordinary Collatz steps. -/
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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



private theorem commonTailEight (n : ℕ) (h8 : n%8=3) :
    (collatzStep^[5]) n=(9*n+5)/8 := by
  have hodd : n%2=1 := by omega
  have hyodd : ((3*n+1)/2)%2=1 := by omega
  have hfirst : 3*n+1=2^1*((3*n+1)/2) := by change 3*n+1=2*((3*n+1)/2); omega
  have hsecond : 3*((3*n+1)/2)+1=2^2*((9*n+5)/8) := by change 3*((3*n+1)/2)+1=4*((9*n+5)/8); omega
  have hstep1 : (collatzStep^[2]) n=(3*n+1)/2 := inverseEdge 1 ((3*n+1)/2) n hodd hfirst
  have hstep2 : (collatzStep^[3]) ((3*n+1)/2)=(9*n+5)/8 := inverseEdge 2 ((9*n+5)/8) ((3*n+1)/2) hyodd hsecond
  calc
    (collatzStep^[5]) n = (collatzStep^[3]) ((collatzStep^[2]) n) := by rw [show (5:ℕ)=3+2 by decide,Function.iterate_add_apply]
    _ = (9*n+5)/8 := by rw [hstep1,hstep2]

private theorem commonTail (n : ℕ) (h0 : n%4608=347) :
    (collatzStep^[5]) n=(9*n+5)/8 := by
  exact commonTailEight n ((Nat.mod_mod_of_dvd n (by decide : 8 ∣ 4608)).symm.trans (by rw [h0]))

-- The witness-or-exclusion dichotomy is elaborated with only its relevant local
-- assumptions, rather than asking arithmetic tactics to scan the parent context.
private theorem commonTailDichotomy (n : ℕ) (h0 : n%4608=347) :
    (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m) ∨
    (∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(9*n+5)/8→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0)) := by
  classical
  by_cases hw : ∃ (c f:ℕ→ℕ) (t:ℕ),c 0=(9*n+5)/8∧(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)∧0<c t∧c t<n∧c t%3≠0
  · obtain ⟨c,f,t,hc0,hchain,hpos,hlt,h3⟩ := hw
    have hstart : (collatzStep^[0]) (c 0)=(9*n+5)/8 := hc0
    obtain ⟨V,hV⟩ := arbitraryInverse c f t 0 ((9*n+5)/8) hstart hchain
    exact Or.inl ⟨c t,5,V,hpos,hlt,h3,(commonTail n h0).trans hV.symm⟩
  · right
    intro c f t hc0 hchain
    by_cases hz : c t=0
    · exact Or.inl hz
    by_cases hge : n≤c t
    · exact Or.inr (Or.inl hge)
    by_cases hdiv : c t%3=0
    · exact Or.inr (Or.inr hdiv)
    exact False.elim (hw ⟨c,f,t,hc0,hchain,Nat.pos_of_ne_zero hz,lt_of_not_ge hge,hdiv⟩)


def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(9*n+5)/8→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987=935822163443→n%22876792454961=935822163443→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(9*n+5)/8→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987=935822163443→n%22876792454961≠935822163443→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 ha0 hban hnext2 g hfail
  rcases commonTailDichotomy n h0 with hw | hguard
  · exact Or.inr hw
  · by_cases hs : n%22876792454961=935822163443
    · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hs hfail
    · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hguard hnext1 ha0 hban hnext2 hs hfail

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
