import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform ComplexConjugate
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
def H1 : Prop :=
  ∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ)

def H2 : Prop :=
  (∃ C>(0:ℝ),∀ (q:ℕ)[NeZero q](d:ℤ)(x y:ℝ),x≤y→y-x≤q→
  ‖∑ i∈Ioc ⌊x⌋ ⌊y⌋,let u:ZMod q:=i
    if IsUnit u then ZMod.stdAddChar ((d:ZMod q)*u⁻¹) else 0‖≤C*sqrt (q.gcd d.natAbs)*(q:ℝ)^(1/2+1/1000:ℝ))→
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ),
  (∀ r∈U,0<r∧(r:ℝ)≤x^L)→(∀ r∈U,|g r|≤1)→(∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  ∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^(2*N+145:ℕ)

def H3 : Prop :=
  ∀ N:ℕ,∃ D>0,∀ᶠ x:ℝ in atTop,∀ v:ℝ,1/3≤v→v≤1/2→
  ∀ (U:Finset ℕ)(g:ℕ→ℝ)(C:ℝ),0≤C→
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let M:=x^(1-v);let Q:=x^(v-(1/2000000000:ℝ));
  let s:ContDiffBump (3/2:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩;
  let E(B:Finset ℕ)(h:ℕ→ℝ):=∑ q∈(Icc 1 ⌊Q⌋₊).filter (fun q=>q.Coprime 2),(q:ℝ)*
  ∑ m∈Icc 0 ⌈3*M⌉₊,s ((m:ℝ)/M)*
  (∑ n∈B,∑ r∈U,h n*g r*(if r.Coprime 2 then p q r n (m*n) else 0))^2;
  (∀ (B:Finset ℕ)(h:ℕ→ℝ),B⊆J→(∀ n∈B,|h n|≤1)→
  E B h≤C*x*x^v/(log x)^(2*N+145:ℕ))→
  let W:ℝ:=((1+log (2*x))*(log x)^2)^12;
  ∀ (V T B:Finset ℕ)(w α β:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤Q)→(∀ q∈V,|w q|≤1)→
  (∀ m∈T,M≤(m:ℝ)∧(m:ℝ)≤2*M)→B⊆J→
  (∀ m∈T,|α m|≤W)→(∀ n∈B,|β n|≤W)→
  |∑ m∈T,∑ n∈B,α m*β n*(∑ q∈V,∑ r∈U,w q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n (m*n) else 0))|≤D*sqrt (C+1)*x/(log x)^N

def H4 : Prop :=
  ∀ᶠ x:ℝ in atTop,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  ∀ (o:Fin 6)(b:List (Finset ℕ))(lab:List Bool),
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let β(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  ∀ (u:Bool)(m:ℕ),0 < m→(m:ℝ)≤2*x→m.Coprime P→|β u m|≤((1+log (2*x))*(log x)^2)^12

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hInterval hEnergy hReturn hAll hRows _centered η hη N
  obtain ⟨C,hC,hEnergy⟩ := hEnergy hInterval hRows η hη N
  obtain ⟨D,hD,hReturn⟩ := hReturn N
  refine ⟨D*sqrt (C+1),by positivity,?_⟩
  filter_upwards [hEnergy,hReturn,hAll,eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1] with x hEnergy hReturn hAll hx hLog
  dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg hDenseSize hRough o b lab T hb hl hT
  have he := hEnergy t v L ht ht' htv hL hLex hv hLow hWidth U g hU hg hRough hDenseSize
  have hv₀ : 1/3≤v := by linarith only [ht,htv]
  let f := w
  let z:=x^(1/log (log x))
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
    (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let J₁:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P∧Squarefree n)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b
  let α(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  have hsupp : J.filter Squarefree = J₁ := by
    ext n
    simp only [J,J₁,mem_filter]
    tauto
  have hAxis (n : ℕ) (u : Bool) (hn : 0<n) (hnx : (n:ℝ)≤2*x) (hnP : n.Coprime P) :
      |α u n|≤((1+log (2*x))*(log x)^2)^12 := by
    exact hAll o b lab u n hn hnx hnP
  have hPow (r : ℝ) (hr : r ≤ 1) : x^r ≤ x := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hx]) hr
  have hα (m : ℕ) (hm : m∈T) : |α true m| ≤ ((1+log (2*x))*(log x)^2)^12 := by
    obtain ⟨hlo,hhi,hcop⟩ := hT m hm
    exact hAxis m true (Nat.cast_pos.mp ((rpow_pos_of_pos (by linarith only [hx]) _).trans_le hlo))
      (hhi.trans (mul_le_mul_of_nonneg_left (hPow _ (by linarith only [hv₀])) (by norm_num))) hcop
  have hβ (n : ℕ) (hn : n∈J.filter Squarefree) : |α false n| ≤ ((1+log (2*x))*(log x)^2)^12 := by
    obtain ⟨hI,_,hhi,hcop⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact hAxis n false (mem_Icc.mp hI).1
      (hhi.trans (mul_le_mul_of_nonneg_left (hPow _ (by linarith only [hv])) (by norm_num))) hcop
  have hPad : ((1:ℝ)/2000000/500)/2 = (1:ℝ)/2000000000 := by norm_num
  have hV' (q : ℕ) (hq : q∈V) : 0<q ∧ (q:ℝ)≤x^(v-(1/2000000000:ℝ)) := by
    simpa only [← hPad] using hV q hq
  have hIncluded : J.filter Squarefree ⊆ J₁ := fun _ hn => hsupp ▸ hn
  have h₂ := hReturn v hv₀ hv U g C hC.le he V T (J.filter Squarefree) f (α true) (α false) hV' hw
    (fun m hm => ⟨(hT m hm).1,(hT m hm).2.1⟩) hIncluded hα hβ
  exact h₂
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
end
