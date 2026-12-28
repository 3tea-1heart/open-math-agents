import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1
import Mathlib
noncomputable section
open _root_.Nat renaming log → nl
open List renaming replicate → rp
open List (cons)
open Finset renaming range → rg
open ArithmeticFunction renaming log → al
open Set renaming Icc → Jx
open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

open scoped Classical
open InversePhase renaming rowCost → ρ, taylorCost → σ
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1
def H1 : Prop :=
(∀e>(0:ℝ),∀k,∃N,∀b,Nat.find (ρ e k b)≤N)→
  (∀ A≥(1:ℝ),∃ C>0,∀ᶠ x:ℝ in atTop,∀ u v:ℝ,x≤u→u≤v→v≤2*x→∀ q r:ℕ,0<q → r.Coprime q→|∑ p∈(Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime,((if p%q=r%q then (1:ℝ) else 0)-(if p.Coprime q then 1 else 0)/q.totient)|≤C*x/(log x)^A) →
∀ η>(0:ℝ),∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→ 4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→ ∀ (V U:Finset ℕ)(f g:ℕ→ℝ), (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→ (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→ (∀ r,g r≠0→∀ p∈r.primeFactors,x^η≤(p:ℝ))→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
  ∀ o:Fin 6,
  let z:=x^(1/log (log x));
  let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
  ∀ (b:List (Finset ℕ))(lab:List Bool)(T:Finset ℕ), (∀ B∈b,∃ l h:ℕ,B=Ioc l h)→lab.length=2*(o.val+1)→ (∀ m∈T,x^(1-v)≤(m:ℝ)∧(m:ℝ)≤2*x^(1-v)∧m.Coprime P)→
  let J:=(Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let A:=List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log];
  let W:=A.zipWith (fun (g:ArithmeticFunction ℝ) B=>⟨fun n=>if n∈B∧n.Coprime P then g n else 0,by split_ifs <;> simp⟩) b;
  let f(u:Bool):ArithmeticFunction ℝ:=(((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod;
  |∑ m∈T,∑ n∈(J.filter Squarefree),f true m*f false n*K' (m*n)|≤C*x/(log x)^N

def H2 : Prop :=
∀ N:ℕ,∃ C>0,∀ᶠ x:ℝ in atTop,
  let κ:ℝ:=1/2000000;let d:=κ/500;
  ∀ t v L:ℝ,1/3≤t→t≤2/5-1/100000000→t+19*κ/1000≤v→0≤L→L≤(2-t)/3-κ-v+d→v≤1/2→
  4/9-κ/2≤v→¬(v≤1-(2-t)/3-d)→
  ∀ (V U:Finset ℕ)(f g:ℕ→ℝ),
  (∀ q∈V,0<q∧(q:ℝ)≤x^(v-d/2))→(∀ r∈U,0<r∧(r:ℝ)≤x^L)→
  (∀ q∈V,|f q|≤1)→(∀ r∈U,|g r|≤1)→
  let D(q n:ℕ):ℝ:=(if q∣n+2 then 1 else 0)-(if n.Coprime q then (q.totient:ℝ)⁻¹ else 0);
  let K'(n:ℕ):=∑ q∈V,∑ r∈U,f q*g r*(if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0);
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
  |∑ m∈T,∑ n∈(J.filter (fun n=>¬Squarefree n)),f true m*f false n*K' (m*n)|≤C*x/(log x)^N

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  dsimp only [H1,H2,OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1.H2]
  intro hs hn hRows hprime η hη N
  specialize hs hRows
  obtain ⟨C,hC,hc⟩ := hs hprime η hη N
  obtain ⟨E,hE,he⟩ := hn N
  refine ⟨C+E,add_pos hC hE,?_⟩
  filter_upwards [hc,he] with x hc he
  try dsimp only
  intro t v L ht ht' htv hL hLex hv hLow hWidth V U w g
    hV hU hw hg hRough o b lab T hb hl hT
  let D(q n:ℕ):ℝ := (if q∣n+2 then 1 else 0) -
    (if n.Coprime q then (q.totient:ℝ)⁻¹ else 0)
  let K(n:ℕ) := ∑ q∈V,∑ r∈U,w q*g r*
    (if Int.gcd (-2) (q*r:ℕ)=1 then D (q*r) n else 0)
  let z := x^(1/log (log x))
  let P := ((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id
  let J := (Icc 1 ⌊2*x^v⌋₊).filter (fun n:ℕ=>x^v<(n:ℝ)∧(n:ℝ)≤2*x^v∧n.Coprime P)
  let G : ArithmeticFunction ℝ :=
    ⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩
  let A := List.replicate (o.val+1) G ++ List.replicate o.val (ζ:ArithmeticFunction ℝ)
    ++ [ArithmeticFunction.log]
  let W : List (ArithmeticFunction ℝ) := A.zipWith (fun (f:ArithmeticFunction ℝ) B =>
    ⟨fun n=>if n∈B∧n.Coprime P then f n else 0,by split_ifs <;> simp⟩) b
  let F(u:Bool) : ArithmeticFunction ℝ := (((W.zip lab).filter (fun p=>p.2==u)).map Prod.fst).prod
  have h₁ := hc t v L ht ht' htv hL hLex hv hLow hWidth V U w g
    hV hU hw hg hRough o b lab T hb hl hT
  have h₂ := he t v L ht ht' htv hL hLex hv hLow hWidth V U w g
    hV hU hw hg o b lab T hb hl hT
  let Y (S : Finset ℕ) := ∑ m∈T,∑ n∈S,F true m*F false n*K (m*n)
  change |Y (J.filter Squarefree)|≤C*x/(log x)^N at h₁
  change |Y (J.filter fun n=>¬Squarefree n)|≤E*x/(log x)^N at h₂
  change |Y J|≤(C+E)*x/(log x)^N
  have split : Y J = Y (J.filter Squarefree) + Y (J.filter fun n=>¬Squarefree n) := by
    unfold Y
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => (sum_filter_add_sum_filter_not _ _ _).symm
  rw [split]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1
end
