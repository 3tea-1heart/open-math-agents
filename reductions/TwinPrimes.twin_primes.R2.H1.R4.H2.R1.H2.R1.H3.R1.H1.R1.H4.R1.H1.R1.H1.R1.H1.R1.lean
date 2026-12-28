import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Restrict one smooth band using the support of its autocorrelation. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

private theorem coefficientOutside (R : ℕ) (β : ℕ → ℤ → ℂ)
    (hzero : ∀ h, β 0 h = if h=0 then (R:ℂ) else 0)
    (hstep : ∀ n h, β (n+1) h = (R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,β n (h-((i:ℤ)-j)))
    (n : ℕ) (h : ℤ) (hh : h ∉ Icc (-((n*R:ℕ):ℤ)) ((n*R:ℕ):ℤ)) : β n h = 0 := by
  induction n generalizing h with
  | zero =>
    rw [hzero,if_neg]
    rintro rfl
    exact hh (by simp)
  | succ n ih =>
    rw [hstep]
    refine (congrArg (fun z : ℂ => (R:ℂ)⁻¹^2*z) (sum_eq_zero fun i hi =>
      sum_eq_zero fun j hj => ih _ ?_)).trans (mul_zero _)
    intro hin
    apply hh
    rw [mem_Icc] at hin ⊢
    rw [mem_range] at hi hj
    simp only [Nat.succ_mul,Nat.cast_add]
    omega

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1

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
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R₀:ℂ) else 0)
  (fun _ v k=>(R₀:ℂ)⁻¹^2*∑ i∈range R₀,∑ j∈range R₀,v (k-((i:ℤ)-j)))
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
    (Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4));
 let a₀(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢF₀)).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧a₀ p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let G(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C₀/R₀/C₀:ℝ):ℂ)*
  ((w p.1.1*conj (w p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
   ∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
    β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 64*((j:ℝ)+1)*B≤C₀→∀ i:ℕ,4/5*(5/4:ℝ)^i<((j+1)*R₀:ℕ)→
 ‖∑ p∈U,∑ h∈K i,G p h*b i h‖≤E^23*(E^48)⁻¹*B^2*L^3/d

def H2 : Prop :=
  ∀ {P:Type}(S:Finset P)(A:P→ℤ→ℂ)(M i:ℕ),
  let I:=Icc (-(M:ℤ)) (M:ℤ);let K:=I.erase 0;
  let W:=(5/4:ℝ)^i;
  let U:=(Icc (-((⌊5/4*W⌋₊:ℕ):ℤ)) ((⌊5/4*W⌋₊:ℕ):ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/W∈Set.Icc (4/5:ℝ) (5/4));
  let b(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/W;
    (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ);
  (∀ f∈S,∀ h∉I,A f h=0)→
  (∑ f∈S,∑ h∈K,A f h*b h) = ∑ f∈S,∑ h∈U,A f h*b h

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro hBound hSum n hn ψ hψ hzero hnorm hsupport
  obtain ⟨j,hj⟩ := hBound n hn ψ hψ hzero hnorm hsupport
  refine ⟨j,?_⟩
  filter_upwards [hj] with x hj
  intro D E L Z A a S N R q H θ C W J Y B r
  intro hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB hNX hRX hE hLX h₁ h₂ h₃ h₄
  intro hC hW u hu d hd C₀ W₀ R₀ k₀ F₀ Q₀ v w g β K a₀ U k G b hcut i hi
  have hs := hj L Z A a S N R q H θ C W hL hZ hA hA' hS hS' ha hH hH' hY hθ hN hR hq hqN hB
    hNX hRX hE hLX h₁ h₂ h₃ h₄ hC hW u hu d hd hcut i hi
  have h := hSum U G ((j+1)*R₀) i
  have hz (p : (ℕ×ℕ)×(ℤ×ℤ)×ℤ) (_ : p ∈ U) (h : ℤ)
      (hh : h ∉ Icc (-(((j+1)*R₀:ℕ):ℤ)) (((j+1)*R₀:ℕ):ℤ)) : G p h = 0 := by
    have hβ := coefficientOutside R₀ β (fun _ => rfl) (fun _ _ => rfl) (j+1) h hh
    have hzero : (∑ c∈Q₀,if c.Coprime (p.1.1*p.1.2) then
        β (j+1) h*(g ((c:ℝ)/C₀):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (a*a₀ p) else 0) = 0 := by
      refine sum_eq_zero fun c _ => ?_
      split_ifs <;> simp only [hβ,zero_mul]
    simp only [G,hzero,mul_zero]
  exact (congrArg norm (h hz)).le.trans hs

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
