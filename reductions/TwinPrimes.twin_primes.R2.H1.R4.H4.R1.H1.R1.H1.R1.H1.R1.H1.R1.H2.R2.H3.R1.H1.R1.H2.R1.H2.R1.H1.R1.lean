import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib
/-! Three proved components and one dense, unproved component of 182.upper.
    Standalone for source review; replace only the parent header/target once
    a real reduction exposes that exact proposition at its verified path.
    The local combinatorial argument is adapted from pre29 #161 and #185. -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius FourierTransform
open scoped Classical
open InversePhase renaming rowCost → ρ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  (∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,x^e<(r:ℝ))→
  (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N

def H2 : Prop :=
  ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let e:ℝ:=(1-2*v)/2+1/8000000000;
  (∀ r∈U,(r:ℝ)≤x^e)→
  (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N

def H3 : Prop :=
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
  ∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N

def H4 : Prop :=
  ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
  (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
  let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) k-p q r n k-D q k/(r:ℝ) else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
  (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
  (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hDense hSmall hHarm hRemainder hRows
  specialize hDense hRows
  intro sw
  have hDense := hDense sw
  have hOuter := hHarm sw
  have hPlain :
      ∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
        let κ:ℝ:=1/2000000;let d:=κ/500;
        ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
        4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
        ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
        (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
        (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
        (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
        let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
        (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0);
        let K'(n k:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0);
        ∀ o:Fin 6,
        let z:=x^(1/log (log x));
        let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
        let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
        let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
        ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ),
        (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→
        (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
        let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
        let W:=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b;
        let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
        |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' n (m*n)|≤C*x/(log x)^N := by
    intro η hη N
    obtain ⟨A₀,hA₀,hSmall⟩ := hSmall η hη N
    obtain ⟨C,hC,hDense⟩ := hDense η hη N
    refine ⟨A₀+C,by positivity,?_⟩
    filter_upwards [hSmall,hDense] with x hSmall hDense
    dsimp only
    intro t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg hRough o b lab T hb hl hT
    let e : ℝ := (1-2*v)/2+1/8000000000
    let U₁ := U.filter (fun r : ℕ => (r:ℝ)≤x^e)
    let U₂ := U.filter (fun r : ℕ => x^e<(r:ℝ))
    have hU₁ (r : ℕ) (hr : r∈U₁) := hU r (mem_filter.mp hr).1
    have hU₂ (r : ℕ) (hr : r∈U₂) := hU r (mem_filter.mp hr).1
    have hg₁ (r : ℕ) (hr : r∈U₁) := hg r (mem_filter.mp hr).1
    have hg₂ (r : ℕ) (hr : r∈U₂) := hg r (mem_filter.mp hr).1
    have hs := hSmall t v L ht ht' htv hL hLex hv hLow hWidth V U₁ w g hV hU₁ hw hg₁
      (fun r hr => (mem_filter.mp hr).2) hRough o b lab T hb hl hT
    have h₂ := hDense t v L ht ht' htv hL hLex hv hLow hWidth V U₂ w g hV hU₂ hw hg₂
      (fun r hr => (mem_filter.mp hr).2) hRough o b lab T hb hl hT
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
    let F (S : Finset ℕ) := ∑ m∈T,∑ n∈J.filter Squarefree,(α true) m*(α false) n*
      (∑ q∈V,∑ r∈S,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n (m*n) else 0))
    change |F U| ≤ (A₀+C)*x/(log x)^N
    change |F U₁| ≤ A₀*x/(log x)^N at hs
    change |F U₂| ≤ C*x/(log x)^N at h₂
    have hInner (n k : ℕ) :
        (∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0)) =
          (∑ q∈V,∑ r∈U₁,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0)) +
          (∑ q∈V,∑ r∈U₂,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      simpa only [U₁,U₂,not_le] using (sum_filter_add_sum_filter_not U (fun r:ℕ=>(r:ℝ)≤x^e) _).symm
    have hSum : F U=F U₁+F U₂ := by
      unfold F
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [← mul_add,hInner n (m*n)]
    rw [hSum]
    exact (abs_add_le _ _).trans ((add_le_add hs h₂).trans_eq (by ring))
  intro η hη N
  obtain ⟨C,hC,hPlain⟩ := hPlain η hη N
  obtain ⟨E,hE,hOuter⟩ := hOuter N
  obtain ⟨J,hJ,hRemainder⟩ := hRemainder η hη N
  refine ⟨C+E+J,by positivity,?_⟩
  filter_upwards [hPlain,hOuter,hRemainder] with x hPlain hOuter hRemainder
  intro κ dκ t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg hRough D K' o z P b lab T hb hl hT
  have h₁ := hPlain t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg hRough o b lab T hb hl hT
  have h₂ := hOuter t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg o b lab T hb hl hT
  have h₃ := hRemainder t v L ht ht' htv hL hLex hv hLow hWidth V U w g hV hU hw hg hRough o b lab T hb hl hT
  let f := w
  let p(q r n k:ℕ):ℝ:=(if q*r∣k+2 then 1 else 0)-
    (if n.Coprime r then (r:ℝ)⁻¹ else 0)*(if q∣k+2 then 1 else 0)
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]
  let J₀:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let W:List (ArithmeticFunction ℝ):=A.zipWith (fun (f:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b
  let α(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  let F (K : ℕ → ℕ → ℝ) := ∑ m∈T,∑ n∈J₀.filter Squarefree,α true m*α false n*K n (m*n)
  let K₁ (n k:ℕ) := ∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then p q r n k else 0)
  let K₂ (n k:ℕ) := ∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D q k/(r:ℝ) else 0)
  let K₃ (n k:ℕ) := ∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) k-p q r n k-D q k/(r:ℝ) else 0)
  change |F (fun _ k => K' k)| ≤ _
  change |F K₁| ≤ _ at h₁
  change |F K₂| ≤ _ at h₂
  change |F K₃| ≤ _ at h₃
  have hK (n k : ℕ) : K' k = K₁ n k + K₂ n k + K₃ n k := by
    unfold K' K₁ K₂ K₃
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
    by_cases hd : Int.gcd (-2) (q*r:ℕ)=1
    · simp only [if_pos hd]
      ring
    · simp only [if_neg hd,mul_zero,add_zero]
  have hF : F (fun _ k => K' k) = F K₁ + F K₂ + F K₃ := by
    unfold F
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [hK n (m*n)]
    ring
  rw [hF]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
end
