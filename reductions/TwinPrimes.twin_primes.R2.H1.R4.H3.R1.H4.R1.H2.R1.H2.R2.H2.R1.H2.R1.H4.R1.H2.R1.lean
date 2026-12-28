import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open _root_.Nat renaming primeFactors → pf
open Filter Finset Real
open scoped Classical BigOperators Topology Interval
open Real renaming log → ℓ
open Real renaming exp → ξ
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1

private theorem push_bound (Q:Finset ℕ)(B:(ℝ×ℝ)→Finset ℕ)(a b c:ℕ→ℝ)(k:ℝ)
    (hs:∀ n,a n≤b n+k*c n) (T:List (ℝ×ℝ)) :
    let F(h:ℕ→ℝ):=∑q∈Q,T.foldr (fun p g n=>∑r∈B p,g (n*r)) h q
    F a≤F b+k*F c := by
  intro F
  let L(T:List (ℝ×ℝ))(h:ℕ→ℝ) := T.foldr (fun p g n=>∑r∈B p,g (n*r)) h
  have H : ∀ T n,L T a n≤L T b n+k*L T c n := by
    intro T
    induction T with
    | nil => exact hs
    | cons p T ih =>
      intro n
      change (∑r∈B p,L T a (n*r))≤(∑r∈B p,L T b (n*r))+k*(∑r∈B p,L T c (n*r))
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      exact sum_le_sum fun r _ => ih (n*r)
  change (∑q∈Q,L T a q)≤(∑q∈Q,L T b q)+k*(∑q∈Q,L T c q)
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact sum_le_sum fun q _ => H T q

private theorem sum_pos_fold (Q:Finset ℕ)(B:(ℝ×ℝ)→Finset ℕ)(T:List (ℝ×ℝ)) :
    0≤∑q∈Q,T.foldr (fun p g n=>∑r∈B p,g (n*r)) (fun m:ℕ=>1/(m:ℝ)) q := by
  have h : ∀ T:List (ℝ×ℝ),∀ n:ℕ,0≤T.foldr (fun p g n=>∑r∈B p,g (n*r)) (fun m:ℕ=>1/(m:ℝ)) n := by
    intro T
    induction T with
    | nil =>
      intro n
      change 0≤(1:ℝ)/(n:ℝ)
      exact div_nonneg zero_le_one (Nat.cast_nonneg n)
    | cons p T ih => intro n; exact sum_nonneg fun r _ => ih (n*r)
  exact sum_nonneg fun q _ => h T q

def H1 : Prop :=
  ∀ u>(0:ℝ),∀ e>(0:ℝ),∀ᶠ x:ℝ in atTop,∀ w z:ℝ,x^u≤w→∀ n:ℕ,
  let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
  let W:=B w
  let y:=x^(u/2)
  (∑p∈(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Pr with n∣p+2,let m:=(p+2)/n;
   if O m (W.prod id)∧(∃ r:ℕ,y<r∧r^2∣m) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)
  ≤(e*(x/(log x)^2))*(1/(n:ℝ))

def H2 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  let A(b:Bool):ℝ:=if b then 0 else 2*ξ γ;let U:ℕ→Bool→ℝ→ℝ:=Nat.rec (fun b _=>A b) (fun _ f b x=>A b+∫ t in (2:ℝ)..max 2 x,f (!b) (t-1)/max 1 (t-1))
  (let G(b:Bool)(s:ℝ):=if b then U ⌈s⌉₊ false s/s-1 else 1-U ⌈s⌉₊ true s/s
   (∀b s,1≤ s→0≤G b s)∧∃C>0,∀S:BoundingSieve,let P:=pf S.prodPrimes
   ∀K:ℝ,2≤K→(∀x y:ℝ,2≤x→x≤y→(∏p∈P.filter (fun p:ℕ=>x≤↑p∧↑p<y),(1-S.nu p)⁻¹)≤ℓ y/ℓ x*(1+K/ℓ x))→∀D z:ℝ,1<z→z≤D→(∀p∈P,↑p<z)→let t:=ℓ ↑⌈D⌉₊;let s:=t/ℓ z
   2≤ s→s^13≤t→ξ 1≤t→∀b:Bool,let V:=∏p∈P,(1-S.nu p);let E:=ξ (sqrt K)*t^(-(1/3:ℝ))
   |(∑u∈P.powerset,(if ↑(u.prod id)<D∧(∀p∈u,let v:=u.filter (p≤·);
   v.card%2=(if b then 1 else 0)→↑(v.prod id)*↑p^2<D)
   then (-1:ℝ)^u.card else 0)*∏p∈u,S.nu p)-V|≤V*min (G b s+C*ξ (-s)*E) (C*ξ (-s)*(1+E)))→(∀t<(1/2:ℝ),∀A≥(1:ℝ),∃c>(0:ℝ),∀x≥(3:ℝ),(∑q∈Icc 1 ⌊x^t⌋₊,⨆a:(ZMod q)ˣ,|({p:ℕ|Pr p∧(p:ZMod q)=a∧p≤x}.ncard:ℝ)-(pc ⌊x⌋₊:ℝ)/φ q|)≤c*x/(ℓ x)^A)→∀a b:ℝ,2/7≤a→a<b→b≤1/3-1/50000→b-a≤1e-8→let d:=4/7-1/50000-b
   let J(x y:ℝ):=(Ioc ⌊x⌋₊ ⌊y⌋₊).filter Pr;let P x:=J x (2*x);let Q x:=J (x^a) (x^b)
   let L(T:List (ℝ×ℝ)):=d-(T.map Prod.snd).sum
   let A(T:List (ℝ×ℝ)):=T.length≤160∧1/(8*2^T.length)≤L T∧(∀p∈T,1/2^170≤p.1∧p.1≤p.2∧p.2-p.1≤1/2^200)∧∀S p R,T=S++(p::R)→2*p.2≤L S
   let B(z:ℝ):=(range (⌊z⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧↑p<z
   let F(T:List (ℝ×ℝ))(x:ℝ)(h:ℕ→ℝ):=∑q∈Q x,T.foldr (fun p g n=>∑r∈B (x^p.2)\B (x^p.1),g (n*r)) h q
   let M (T:List (ℝ×ℝ))(x:ℝ):=4*(∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/(↑p-1)^2 else 1)*(x/(ℓ x)^2)/L T*F T x (fun q=>1/(q:ℝ))
   let V(t:ℝ):=ξ (-γ)*(U ⌈t⌉₊ false t/t)
   ∀T,∀s S e:ℝ,A T→9/4≤ s→s≤S→S≤4→0<e→∀ᶠ x:ℝ in atTop,let w:=x^(L T/S);let z:=x^(L T/s);let H:=S/s
   let G (i:ℕ):=1+(H-1)*i/32
   let W:=B w
   (F T x fun n=>∑p∈P x with n∣p+2,let m:=(p+2)/n;if O m (W.prod id)∧¬(∃r:ℕ,x^((L T/S)/2)<r∧r^2∣m) then ((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0)≤2*((S/(2*(6099979/10500000))*(∑i∈range 32,V (9999/10000*((5/2*s-1)*H/G (i+1)-2))*(∫ v in G i..G (i+1),ℓ v*ℓ (H/v)/v^2))+e)*M T x)

def H3 : Prop :=
  1≤4*(∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro bad good hz hRows
  specialize good hRows
  try dsimp only
  intro rr bv a b ha hab hb hn
  try dsimp only
  intro T s S e hT hs hsS hS he
  let L := 4/7-1/50000-b-(T.map Prod.snd).sum
  have hl : 0<L := lt_of_lt_of_le (by positivity) hT.2.1
  have hSpos : 0<S := by linarith only [hs,hsS]
  let u := L/S
  let δ := e/L
  have hu : 0<u := div_pos hl hSpos
  have hδ : 0<δ := div_pos he hl
  have hh := good rr bv a b ha hab hb hn T s S (e/2) hT hs hsS hS (half_pos he)
  filter_upwards [hh,bad u hu δ hδ,eventually_ge_atTop (1:ℝ)] with x hg hbad hx
  let w:=x^u
  let z:=x^(L/s)
  let y:=x^(u/2)
  let B(v:ℝ):=(range (⌊v⌋₊+1)).filter fun p:ℕ=>Pr p∧2<p∧(p:ℝ)<v
  let W:=B w
  let P:=(Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Pr
  let Q:=(Ioc ⌊x^a⌋₊ ⌊x^b⌋₊).filter Pr
  let G(p:ℝ×ℝ):=B (x^p.2)\B (x^p.1)
  let badp(m:ℕ):Prop:=∃r:ℕ,y<r∧r^2∣m
  let E(m:ℕ):ℝ:=((((B z\W).filter fun q=>q∣m).card-2:ℕ):ℝ)
  let K(n:ℕ):=P.filter (fun p=>n∣p+2)
  let allc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id) then E m else 0
  let gc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id)∧¬badp m then E m else 0
  let bc(n:ℕ):=∑p∈K n,let m:=(p+2)/n; if O m (W.prod id)∧badp m then E m else 0
  let X:=x/(log x)^2
  have splitc(n:ℕ):allc n=gc n+bc n := by
    dsimp only [allc,gc,bc]
    rw [←Finset.sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases c:O ((p+2)/n) (W.prod id) <;> by_cases d:badp ((p+2)/n) <;> simp [c,d]
  have point(n:ℕ) : allc n≤gc n+(δ*X)*(1/(n:ℝ)) := by
    rw [splitc]
    have hbn := hbad w z le_rfl n
    change bc n≤(δ*X)*(1/(n:ℝ)) at hbn
    exact add_le_add (le_refl (gc n)) hbn
  let F (f:ℕ→ℝ) : ℝ :=
    ∑q∈Q,T.foldr (fun p g n=>∑r∈G p,g (n*r)) f q
  let R : ℝ := F (fun n:ℕ=>1/(n:ℝ))
  have fin : F allc≤F gc+(δ*X)*R :=
    push_bound Q G allc gc (fun n:ℕ=>1/(n:ℝ)) (δ*X) point T
  have hR : 0≤R := sum_pos_fold Q G T
  have hX : 0≤X := div_nonneg (zero_le_one.trans hx) (sq_nonneg _)
  let C : ℝ := 4*(∏' p:ℕ,if Pr p∧2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1)
  have pay : (δ*X)*R≤C*((δ*X)*R) := by
    have hr := mul_le_mul_of_nonneg_right hz (mul_nonneg (mul_nonneg hδ.le hX) hR)
    simpa only [one_mul] using hr
  have hδeq : δ=e/L := rfl
  have payScale (c x l r ε:ℝ) : c*((ε/l*x)*r)=ε*(c*x/l*r) := by ring
  have hpay : C*((δ*X)*R)=e*(C*X/L*R) := by
    rw [hδeq]
    exact payScale C X L R e
  change F gc≤_ at hg
  change F allc≤_
  have hsum := add_le_add hg pay
  refine fin.trans (hsum.trans (le_of_eq ?_))
  rw [hpay]
  dsimp only [C,X,L,R,F,Q,G,B]
  have balance (k m ε:ℝ) : 2*(k+ε/2)*m+ε*m=2*(k+ε)*m := by ring
  first
  | exact balance _ _ e
  | ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1
