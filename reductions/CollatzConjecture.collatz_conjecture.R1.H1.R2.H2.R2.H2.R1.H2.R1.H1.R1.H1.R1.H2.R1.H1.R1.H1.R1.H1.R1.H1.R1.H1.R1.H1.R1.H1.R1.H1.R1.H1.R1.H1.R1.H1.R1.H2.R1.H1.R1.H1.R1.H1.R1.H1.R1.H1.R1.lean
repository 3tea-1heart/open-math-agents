import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib


/-! Affine old-menu continuations exclude three nested ternary cylinders. -/
-- Reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @TheBeems

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open CollatzConjecture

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

private theorem forcedAffineM (e u a b c d : ℕ)
    (ha : 27*c=2^(e+5)*a) (hb : 27*d+53=2^(e+5)*b) :
    27*(c*u+d)+53=2^(e+5)*(a*u+b) := by
  calc
    27*(c*u+d)+53=(27*c)*u+(27*d+53) := by ring
    _=(2^(e+5)*a)*u+2^(e+5)*b := by rw [ha,hb]
    _=2^(e+5)*(a*u+b) := by ring

private theorem forbidden0 (n : ℕ)
    (hstop : ¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)) :
    n%68630377364883≠13645151305088 := by
  intro hn
  let q := n/68630377364883
  have hq : n=68630377364883*q+13645151305088 := by
    calc
      n=n%68630377364883+68630377364883*(n/68630377364883) := (Nat.mod_add_div n 68630377364883).symm
      _=68630377364883*q+13645151305088 := by rw [hn,Nat.add_comm]
  have hraw : 524288*n=531441*(67706637778944*q+13461492597375)+409969 := by
    rw [hq]
    ring
  have hsub : 524288*n-409969=531441*(67706637778944*q+13461492597375) := by
    rw [hraw]
    simp
  have hx : (524288*n-409969)/531441=67706637778944*q+13461492597375 := by
    rw [hsub]
    simp
  let b : ℕ→ℕ := fun t => match t with
    | 0 => 67706637778944*q+13461492597375
    | 1 => 361102068154368*q+71794627186001
    | 2 => 240734712102912*q+47863084790667
    | 3 => 1283918464548864*q+255269785550225
    | 4 => 855945643032576*q+170179857033483
    | 5 => 4565043429507072*q+907625904178577
    | 6 => 3043362286338048*q+605083936119051
    | 7 => 16231265527136256*q+3227114325968273
    | 8 => 10820843684757504*q+2151409550645515
    | 9 => 51298814505517056*q+10199274906763921
    | 10 => 15564440312192434176*q+3094535556896668177
    | _ => 0
  let e : ℕ→ℕ := fun t => if t=9 then 8 else 2
  apply hstop
  refine ⟨b,e,10,?_,?_,?_⟩
  · simpa [b] using hx.symm
  · intro t ht
    have hs : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left
      exact forcedAffineF q 67706637778944 13461492597375 361102068154368 71794627186001 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 361102068154368 71794627186001 240734712102912 47863084790667 (by decide) (by decide)
    · left
      exact forcedAffineF q 240734712102912 47863084790667 1283918464548864 255269785550225 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 1283918464548864 255269785550225 855945643032576 170179857033483 (by decide) (by decide)
    · left
      exact forcedAffineF q 855945643032576 170179857033483 4565043429507072 907625904178577 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 4565043429507072 907625904178577 3043362286338048 605083936119051 (by decide) (by decide)
    · left
      exact forcedAffineF q 3043362286338048 605083936119051 16231265527136256 3227114325968273 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 16231265527136256 3227114325968273 10820843684757504 2151409550645515 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(51298814505517056*q+10199274906763921)+53=2^(2+5)*(10820843684757504*q+2151409550645515)
      exact forcedAffineM 2 q 10820843684757504 2151409550645515 51298814505517056 10199274906763921 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(15564440312192434176*q+3094535556896668177)+53=2^(8+5)*(51298814505517056*q+10199274906763921)
      exact forcedAffineM 8 q 51298814505517056 10199274906763921 15564440312192434176 3094535556896668177 (by decide) (by decide)
  · change (15564440312192434176*q+3094535556896668177)%27=13
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num

private theorem forbidden1 (n : ℕ)
    (hstop : ¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)) :
    n%205891132094649≠72108065356655 := by
  intro hn
  let q := n/205891132094649
  have hq : n=205891132094649*q+72108065356655 := by
    calc
      n=n%205891132094649+205891132094649*(n/205891132094649) := (Nat.mod_add_div n 205891132094649).symm
      _=205891132094649*q+72108065356655 := by rw [hn,Nat.add_comm]
  have hraw : 524288*n=531441*(203119913336832*q+71137517372031)+409969 := by
    rw [hq]
    ring
  have hsub : 524288*n-409969=531441*(203119913336832*q+71137517372031) := by
    rw [hraw]
    simp
  have hx : (524288*n-409969)/531441=203119913336832*q+71137517372031 := by
    rw [hsub]
    simp
  let b : ℕ→ℕ := fun t => match t with
    | 0 => 203119913336832*q+71137517372031
    | 1 => 1083306204463104*q+379400092650833
    | 2 => 722204136308736*q+252933395100555
    | 3 => 3851755393646592*q+1348978107202961
    | 4 => 2567836929097728*q+899318738135307
    | 5 => 13695130288521216*q+4796366603388305
    | 6 => 9130086859014144*q+3197577735592203
    | 7 => 48693796581408768*q+17053747923158417
    | 8 => 32462531054272512*q+11369165282105611
    | 9 => 153896443516551168*q+53898265041093265
    | 10 => 46693320936577302528*q+16353132859875408401
    | 11 => 31128880624384868352*q+10902088573250272267
    | _ => 0
  let e : ℕ→ℕ := fun t => if t=9 then 8 else 2
  apply hstop
  refine ⟨b,e,11,?_,?_,?_⟩
  · simpa [b] using hx.symm
  · intro t ht
    have hs : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left
      exact forcedAffineF q 203119913336832 71137517372031 1083306204463104 379400092650833 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 1083306204463104 379400092650833 722204136308736 252933395100555 (by decide) (by decide)
    · left
      exact forcedAffineF q 722204136308736 252933395100555 3851755393646592 1348978107202961 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 3851755393646592 1348978107202961 2567836929097728 899318738135307 (by decide) (by decide)
    · left
      exact forcedAffineF q 2567836929097728 899318738135307 13695130288521216 4796366603388305 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 13695130288521216 4796366603388305 9130086859014144 3197577735592203 (by decide) (by decide)
    · left
      exact forcedAffineF q 9130086859014144 3197577735592203 48693796581408768 17053747923158417 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 48693796581408768 17053747923158417 32462531054272512 11369165282105611 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(153896443516551168*q+53898265041093265)+53=2^(2+5)*(32462531054272512*q+11369165282105611)
      exact forcedAffineM 2 q 32462531054272512 11369165282105611 153896443516551168 53898265041093265 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(46693320936577302528*q+16353132859875408401)+53=2^(8+5)*(153896443516551168*q+53898265041093265)
      exact forcedAffineM 8 q 153896443516551168 53898265041093265 46693320936577302528 16353132859875408401 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 46693320936577302528 16353132859875408401 31128880624384868352 10902088573250272267 (by decide) (by decide)
  · change (31128880624384868352*q+10902088573250272267)%27=13
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num

private theorem forbidden2 (n : ℕ)
    (hstop : ¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)) :
    n%205891132094649≠107694186953261 := by
  intro hn
  let q := n/205891132094649
  have hq : n=205891132094649*q+107694186953261 := by
    calc
      n=n%205891132094649+205891132094649*(n/205891132094649) := (Nat.mod_add_div n 205891132094649).symm
      _=205891132094649*q+107694186953261 := by rw [hn,Nat.add_comm]
  have hraw : 524288*n=531441*(203119913336832*q+106244662887039)+409969 := by
    rw [hq]
    ring
  have hsub : 524288*n-409969=531441*(203119913336832*q+106244662887039) := by
    rw [hraw]
    simp
  have hx : (524288*n-409969)/531441=203119913336832*q+106244662887039 := by
    rw [hsub]
    simp
  let b : ℕ→ℕ := fun t => match t with
    | 0 => 203119913336832*q+106244662887039
    | 1 => 1083306204463104*q+566638202064209
    | 2 => 722204136308736*q+377758801376139
    | 3 => 3851755393646592*q+2014713607339409
    | 4 => 2567836929097728*q+1343142404892939
    | 5 => 13695130288521216*q+7163426159429009
    | 6 => 9130086859014144*q+4775617439619339
    | 7 => 48693796581408768*q+25469959677969809
    | 8 => 32462531054272512*q+16979973118646539
    | 9 => 153896443516551168*q+80497650340250257
    | 10 => 46693320936577302528*q+24423583392123337233
    | 11 => 249031044995078946816*q+130259111424657798577
    | _ => 0
  let e : ℕ→ℕ := fun t => if t=9 then 8 else 2
  apply hstop
  refine ⟨b,e,11,?_,?_,?_⟩
  · simpa [b] using hx.symm
  · intro t ht
    have hs : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left
      exact forcedAffineF q 203119913336832 106244662887039 1083306204463104 566638202064209 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 1083306204463104 566638202064209 722204136308736 377758801376139 (by decide) (by decide)
    · left
      exact forcedAffineF q 722204136308736 377758801376139 3851755393646592 2014713607339409 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 3851755393646592 2014713607339409 2567836929097728 1343142404892939 (by decide) (by decide)
    · left
      exact forcedAffineF q 2567836929097728 1343142404892939 13695130288521216 7163426159429009 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 13695130288521216 7163426159429009 9130086859014144 4775617439619339 (by decide) (by decide)
    · left
      exact forcedAffineF q 9130086859014144 4775617439619339 48693796581408768 25469959677969809 (by decide) (by decide)
    · right; left
      exact forcedAffineG q 48693796581408768 25469959677969809 32462531054272512 16979973118646539 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(153896443516551168*q+80497650340250257)+53=2^(2+5)*(32462531054272512*q+16979973118646539)
      exact forcedAffineM 2 q 32462531054272512 16979973118646539 153896443516551168 80497650340250257 (by decide) (by decide)
    · right; right
      refine ⟨by decide,?_⟩
      change 27*(46693320936577302528*q+24423583392123337233)+53=2^(8+5)*(153896443516551168*q+80497650340250257)
      exact forcedAffineM 8 q 153896443516551168 80497650340250257 46693320936577302528 24423583392123337233 (by decide) (by decide)
    · left
      exact forcedAffineF q 46693320936577302528 24423583392123337233 249031044995078946816 130259111424657798577 (by decide) (by decide)
  · change (249031044995078946816*q+130259111424657798577)%27=13
    rw [Nat.add_mod,Nat.mul_mod]
    norm_num

def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987=935822163443→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608=347→n%27=14→n%73728∉[347,4955,9563,14171,18779,23387,27995,37211,46427,55643,60251,64859]→n%147456∉[32603]→n%294912∉[41819,272219]→n%2187∉[797,68]→n%243=41→n%1594323∉[266369,1329251]→n%1594323=797810→n%282429536481∉[85356068261,179499247088]→n%4782969=797810→n%282429536481∉[38211937151,132355115978]→n%129140163=72542345→n%68630377364883∉[18468148972649,41344941427610]→n%3486784401=1363943975→n%16677181699666569∉[15292692555074276,4174571421963230]→n%2048=859→(∀ (a : ℕ → ℕ) (j t m : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 9*a (k+1) = 32*a k+3) → (3 ∣ a j) → (3^(t+1)*(m+1) = 2^t*(16*a j+6)) → (m = 0 ∨ n ≤ m ∨ m%3 = 0))→n%16384=859→(∀ (a : ℕ → ℕ) (j : ℕ), a 0 = (524288*n-409969)/531441 → (∀ k < j, 3*a (k+1) = 16*a k+3 ∨ 3*a (k+1)+1 = 2*a k) → (a j = 0 ∨ n ≤ a j ∨ a j%3 = 0))→n%32768≠859→n%94143178827=88533554000→n%282429536481=88533554000→¬(∃ (b e:ℕ→ℕ) (s:ℕ),b 0=(524288*n-409969)/531441∧(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (e k∈[2,4,6,8,10,12,16,18]∧27*b (k+1)+53=2^(e k+5)*b k))∧b s%27=13)→(∀ (b c e d:ℕ→ℕ) (s t E:ℕ),b 0=(524288*n-409969)/531441→(∀ k<s,3*b (k+1)=16*b k+3 ∨ 3*b (k+1)+1=2*b k ∨ (0<e k∧0<d k∧3^(d k+2)*b (k+1)+13*3^(d k+1)=2^(d k+4)*(2^(e k)*b k+2)))→0<E→3*c 0+1=2^E*b s→(∀ k<t,3*c (k+1)+1=2*c k)→(c t=0∨n≤c t∨c t%3=0))→n%847288609443=88533554000→(∀ (c f:ℕ→ℕ) (t:ℕ),c 0=(3*((524288*n-409969)/531441)+1)/2→(∀ k<t,0<f k∧3*c (k+1)+1=2^(f k)*c k)→(c t=0∨n≤c t∨c t%3=0))→n%2541865828329=935822163443→n%68630377364883≠13645151305088→n%205891132094649∉[72108065356655,107694186953261]→n%7625597484987≠935822163443→ let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 g hfail
  have ha0 := forbidden0 n hbridge
  have ha1 := forbidden1 n hbridge
  have ha2 := forbidden2 n hbridge
  have hban : n%205891132094649∉[72108065356655,107694186953261] := by
    simp [ha1,ha2]
  by_cases hs : n%7625597484987=935822163443
  · exact h1 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 ha0 hban hs hfail
  · exact h2 n hn h0 h27 ha hb hc hd hx hold hregion hprev hcut hcutprev hcut2 hcut2prev hcut3 hcut3prev hsplit hrepeat hr hnone hrs hsplit3 hsplit4 hbridge hrestart holdR2 hnnew hnext1 ha0 hban hs hfail


end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
