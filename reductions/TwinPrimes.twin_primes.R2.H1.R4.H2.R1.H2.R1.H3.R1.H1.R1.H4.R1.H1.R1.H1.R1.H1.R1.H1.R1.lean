import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Recover a smooth Fejér band from a unit-weight or finite character estimate. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

private theorem centerFactor {ι : Type} (Q : Finset ι) (P : ι → Prop)
    [DecidablePred P] (A w l b : ℂ) (g k : ι → ℂ) :
    A*(w*∑ c∈Q,if P c then l*g c*k c else 0)*b =
      l*b*(A*(w*∑ c∈Q,if P c then g c*k c else 0)) := by
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

def H1 : Prop :=
  ∀ n:ℕ,0<n→∀ ψ:ℝ→ℂ,ContDiff ℝ ∞ ψ→ψ 0=0→(∀ y,‖ψ y‖≤1)→(∀ y,2< |y|→ψ y=0)→∃ j:ℕ,∀ᶠ x:ℝ in atTop,let D:=x^(2/(n:ℝ));let E:=D^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(N R q H θ C W:ℝ),
 let J:=Ico A (A+Z)
 let Y(i:ℤ):=ψ (i/H)
 let B:=4*N*R
 let r:=N/q
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→0<H→(Z:ℝ)/H≤6→(∀ i∉J,Y i=0)→(|θ-round θ| *Z)^2≤D→0<N→1/2≤R→1≤q→q≤N→16≤B→N≤x→R≤x→E≤L→(L:ℝ)≤x→E^48*Z*r≤L→E^196*Z^2*L*r^2≤B^2→E^197*Z^2*r^9≤L*B^2→E^781*Z^8*L^3*r^13≤B^8→C∈Set.Icc (N*R*L) (8*(N*R*L))→W∈Set.Icc 1 r→∀ u:ℕ→ℂ,(∀ s∈S,‖u s‖≤1)→
 ∀ d∈Icc 1 ⌊5/4*W⌋₊,
 let C₀:=C/d;let W₀:=W/d
 let R₀:=⌊C₀/(64*((j:ℝ)+1)*B)⌋₊
 let k₀:=⌊5/4*W₀⌋₊
 let F₀:=(Icc (-(k₀:ℤ)) (k₀:ℤ)).filter (fun f=>W₀≤(f.natAbs:ℝ))
 let Q₀:=Icc ⌈C₀/2⌉₊ ⌊4*C₀⌋₊
 let v(i:ℤ):=Y i*fourierChar (θ*i)
 let w(s:ℕ):=if d.Coprime s then u s else 0
 let s:=smoothTransition;let g(x:ℝ):=s (2*x-1)*s ((4-x)/2)/4
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
    (Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4));
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let G(h:ℤ):ℂ:=∑ p∈U,((C₀/R₀/C₀:ℝ):ℂ)*
  ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
   ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
    (g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (s (5*z-4)-s (5*(z/(5/4))-4):ℝ)
 64*((j:ℝ)+1)*B≤C₀→∀ i:ℕ,4/5*(5/4:ℝ)^i<((j+1)*R₀:ℕ)→
 let Z₀:=3*((j+1)*R₀)
 ∀ [NeZero Z₀],
 let M:=E^23*(E^48)⁻¹*B^2*L^3/d
 (∀ l:ℤ→ℂ,(∀ h∈K i,‖l h‖≤1)→‖∑ h∈K i,l h*b i h*G h‖≤M) ∨
 (∀ z:ZMod Z₀,‖∑ h∈K i,ZMod.stdAddChar (((-h:ℤ):ZMod Z₀)*z)*b i h*G h‖≤
    (1+(z.valMinAbs.natAbs:ℝ))^(2*j)*(M/(1+6*((j:ℝ)+1))^(2*j)))

def H2 : Prop :=
  ∀ (r R i:ℕ)(G:ℤ→ℂ)(M:ℝ),0≤M→4/5*(5/4:ℝ)^i<((r+1)*R:ℕ)→
 let Q:=3*((r+1)*R)
 ∀ [NeZero Q],
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
    (Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4));
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 ((∀ l:ℤ→ℂ,(∀ h∈K i,‖l h‖≤1)→‖∑ h∈K i,l h*b i h*G h‖≤M) ∨
 (∀ z:ZMod Q,‖∑ h∈K i,ZMod.stdAddChar (((-h:ℤ):ZMod Q)*z)*b i h*G h‖≤
    (1+(z.valMinAbs.natAbs:ℝ))^(2*r)*(M/(1+6*((r:ℝ)+1))^(2*r))))→‖∑ h∈K i,β (r+1) h*b i h*G h‖≤M

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hBand hInterp n hn ψ hψ hzero hnorm hsupport
  obtain ⟨j,hj⟩ := hBand n hn ψ hψ hzero hnorm hsupport
  refine ⟨j,?_⟩
  filter_upwards [hj] with x hj
  intro D E L Z A a S N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNX hRX hE hLX h₁ h₂ h₃ h₄
  intro hC hW u hu d hd C₀ W₀ R₀ k₀ F₀ Q₀ v w g β K a₀ U k G b hcut i hi
  have hM : 0 ≤ E^23*(E^48)⁻¹*B^2*L^3/d := by positivity
  have hDepth : 0 < R₀ := by
    by_contra! hh
    have hzero : R₀ = 0 := by omega
    have hpos : 0 < 4/5*(5/4:ℝ)^i := by positivity
    exact hpos.not_gt (by simpa only [hzero,mul_zero,Nat.cast_zero] using hi)
  haveI : NeZero (3*((j+1)*R₀)) := ⟨(by positivity : 0 < 3*((j+1)*R₀)).ne'⟩
  let Freq(h:ℤ):ℂ:=∑ p∈U,((C₀/R₀/C₀:ℝ):ℂ)*
    ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
     ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
      (g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
  have hs := hj L Z A a S N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB
    hNX hRX hE hLX h₁ h₂ h₃ h₄ hC hW u hu d hd hcut i hi
  have ht := hInterp j R₀ i Freq _ hM hi hs
  refine (le_of_eq ?_).trans ht
  apply congrArg norm
  rw [sum_comm (s := U) (t := K i)]
  unfold Freq G
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  exact centerFactor _ _ _ _ _ _ _ _

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
