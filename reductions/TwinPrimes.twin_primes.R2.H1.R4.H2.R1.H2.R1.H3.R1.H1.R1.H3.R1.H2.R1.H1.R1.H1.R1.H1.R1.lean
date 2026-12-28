import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Recover a smooth Fejér band from a unit-weight or finite character estimate. -/
open Filter Finset Real
open scoped BigOperators Classical ComplexConjugate Topology ContDiff

namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

private theorem centerFactor {ι : Type} (Q : Finset ι) (P : ι → Prop)
    [DecidablePred P] (A w l b : ℂ) (g k : ι → ℂ) :
    A*(w*∑ c∈Q,if P c then l*g c*k c else 0)*b =
      l*b*(A*(w*∑ c∈Q,if P c then g c*k c else 0)) := by
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> ring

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
 let s:=smoothTransition;let g(x:ℝ):=s (2*x-1)*s ((4-x)/2)/4
 let K(i:ℕ):=let w:=(5/4:ℝ)^i;let m:=⌊5/4*w⌋₊;
    (Icc (-(m:ℤ)) (m:ℤ)).filter (fun h:ℤ=>(h.natAbs:ℝ)/w∈Set.Icc (4/5:ℝ) (5/4));
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let G(h:ℤ):ℂ:=∑ f∈F,∑ p∈U,((C/R/C:ℝ):ℂ)*
  ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   (g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
 let b(i:ℕ)(h:ℤ):ℂ:=let z:ℝ:=h.natAbs/(5/4:ℝ)^i;
  (s (5*z-4)-s (5*(z/(5/4))-4):ℝ)
 ∀ i:ℕ,4/5*(5/4:ℝ)^i<((r+1)*R:ℕ)→
 let Z₀:=3*((r+1)*R)
 ∀ [NeZero Z₀],
 let M:=E^17*B^2*L^3*(E^48)⁻¹
 (∀ l:ℤ→ℂ,(∀ h∈K i,‖l h‖≤1)→‖∑ h∈K i,l h*b i h*G h‖≤M) ∨
 (∀ z:ZMod Z₀,‖∑ h∈K i,ZMod.stdAddChar (((-h:ℤ):ZMod Z₀)*z)*b i h*G h‖≤
    (1+(z.valMinAbs.natAbs:ℝ))^(2*r)*(M/(1+6*((r:ℝ)+1))^(2*r)))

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
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hBand hInterp n hn
  obtain ⟨r,hr⟩ := hBand n hn
  refine ⟨r,?_⟩
  filter_upwards [hr] with x hr
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β K d U k G b i hi
  have hM : 0 ≤ E^17*B^2*L^3*(E^48)⁻¹ := by positivity
  have hDepth : 0 < R := by
    by_contra! hh
    have hzero : R = 0 := by omega
    have hpos : 0 < 4/5*(5/4:ℝ)^i := by positivity
    exact hpos.not_gt (by simpa only [hzero,mul_zero,Nat.cast_zero] using hi)
  haveI : NeZero (3*((r+1)*R)) := ⟨(by positivity : 0 < 3*((r+1)*R)).ne'⟩
  let Freq(h:ℤ):ℂ:=∑ f∈F,∑ p∈U,((C/R/C:ℝ):ℂ)*
    ((u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
    ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
     (g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0)
  have hs := hr L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀ i hi
  have ht := hInterp r R i Freq _ hM hi hs
  refine (le_of_eq ?_).trans ht
  apply congrArg norm
  have hswap : (∑ f∈F,∑ p∈U,∑ h∈K i,G f p h*b i h) =
      ∑ h∈K i,∑ f∈F,∑ p∈U,G f p h*b i h := by
    calc
      _ = ∑ f∈F,∑ h∈K i,∑ p∈U,G f p h*b i h := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  rw [hswap]
  unfold Freq G
  refine sum_congr rfl fun h _ => ?_
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  exact centerFactor _ _ _ _ _ _ _ _

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
