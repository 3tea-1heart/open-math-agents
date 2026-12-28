import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n:ℕ,0<n→∃ r:ℕ,∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
 ∀ (L Z:ℕ)(A a:ℤ)(S:Finset ℕ)(B C W:ℝ)(u:ℕ→ℂ)(v:ℤ→ℂ),
 let J:=Ico A (A+Z)
 8≤L→1≤Z→ -↑Z≤A→A≤0→S.card≤L→(∀ s∈S,L≤ s∧s≤2*L)→a.natAbs=2→
 16≤B→B≤4*x^2→E≤L→(L:ℝ)≤x→E^48*Z*W≤L→E^196*Z^2*L*W^2≤B^2→E^96*Z^2*W≤B→
 C∈Set.Icc (B*L/4) (2*B*L)→1≤W→(∀ s∈S,‖u s‖≤1)→(∀ i∈J,‖v i‖≤1)→v 0=0→
 let R:=⌊C/(64*((r:ℝ)+1)*B)⌋₊
 let P:=⌊5/4*W⌋₊
 let F:=(Icc (-(P:ℤ)) (P:ℤ)).filter (fun f=>W≤(f.natAbs:ℝ))
 let Q:=Icc ⌈C/2⌉₊ ⌊4*C⌋₊
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
    (Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4));
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let G(f:ℤ)(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ)(h:ℤ):ℂ:=((C/R/C:ℝ):ℂ)*
  ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ)
 ∀ i:ℕ,4/5*(5/4:ℝ)^i<((r+1)*R:ℕ)→
 ‖∑ f∈F,∑ p∈U,∑ h∈K i,G f p h*b i h‖≤E^17*B^2*L^3*(E^48)⁻¹

def H2 : Prop :=
  ∀ {P Q:Type}(S:Finset P)(T:Finset Q)(A:P→Q→ℤ→ℂ)(M i:ℕ),
  let I:=Icc (-(M:ℤ)) (M:ℤ);let K:=I.erase 0;
  let W:=(5/4:ℝ)^i;
  let U:=(Icc (-((⌊5/4*W⌋₊:ℕ):ℤ)) ((⌊5/4*W⌋₊:ℕ):ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/W∈Set.Icc (4/5:ℝ) (5/4));
  let b(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/W;
    (smoothTransition (5*z-4)-smoothTransition (5*(z/(5/4))-4):ℝ);
  (∀ f∈S,∀ p∈T,∀ h∉I,A f p h=0)→
  (∑ f∈S,∑ p∈T,∑ h∈K,A f p h*b h) = ∑ f∈S,∑ p∈T,∑ h∈U,A f p h*b h

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hBound hSum n hn
  obtain ⟨r,hr⟩ := hBound n hn
  refine ⟨r,?_⟩
  filter_upwards [hr] with x hr
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β K d U k G b i hi
  have hs := hr L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀ i hi
  have h := hSum F U G ((r+1)*R) i
  have hz (f : ℤ) (_ : f ∈ F) (p : (ℕ×ℕ)×(ℤ×ℤ)×ℤ) (_ : p ∈ U) (h : ℤ)
      (hh : h ∉ Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)) : G f p h = 0 := by
    have hβ := coefficientOutside R β (fun _ => rfl) (fun _ _ => rfl) (r+1) h hh
    have hzero : (∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
        β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0) = 0 := by
      refine sum_eq_zero fun c _ => ?_
      split_ifs <;> simp only [hβ,zero_mul]
    simp only [G,hzero,mul_zero]
  exact (congrArg norm (h hz)).le.trans hs

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
