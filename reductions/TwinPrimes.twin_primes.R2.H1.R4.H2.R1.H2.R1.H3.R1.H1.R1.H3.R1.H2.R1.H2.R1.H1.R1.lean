import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Apply finite completion once the short-period and divisor bounds are known. -/
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open scoped Interval
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (a:ℤ)(S Q:Finset ℕ)(J T F:Finset ℤ)(r R L P M:ℕ)(C:ℝ)(u:ℕ→ℂ)(v:ℤ→ℂ),
 let g(x:ℝ):=smoothTransition (2*x-1)*smoothTransition ((4-x)/2)/4
 let β:ℕ→ℤ→ℂ:=Nat.rec (fun k=>if k=0 then (R:ℂ) else 0)
  (fun _ v k=>(R:ℂ)⁻¹^2*∑ i∈range R,∑ j∈range R,v (k-((i:ℤ)-j)))
 let K:=(Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)).erase 0
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let V(f:ℤ)(c:ℕ):ℝ:=if h:c=0 then 0 else letI:NeZero c:=⟨h⟩
 ∑ b∈T,if IsUnit (b:ZMod c) then
  ‖∑ s∈S,∑ i∈J,if s.Coprime a.natAbs∧c.Coprime s then
   conj (u s)*v i*ZMod.stdAddChar ((a:ZMod c)*(i:ZMod c)*(f:ZMod c)*((b:ZMod c)*(s:ZMod c))⁻¹)
   else 0‖^2 else 0
 let k(c q:ℕ)(t h d:ℤ):ℂ:=if hc:c=0 then 0 else letI:NeZero c:=⟨hc⟩
 ∑ x:ZMod c,if IsUnit x then
  ZMod.stdAddChar ((t:ZMod c)*(h:ZMod c)*(q:ZMod c)⁻¹*x+(d:ZMod c)*x⁻¹) else 0
 let U₀:ℂ:=∑ f∈F,((C/R/C:ℝ):ℂ)*∑ p∈U,∑ h∈K,
  (u p.1.1*conj (u p.1.2)*(v p.2.1.1*conj (v p.2.1.2)))*
  ∑ c∈Q,if c.Coprime (p.1.1*p.1.2) then
   β (r+1) h*(g ((c:ℝ)/C):ℂ)*k c (p.1.1*p.1.2) p.2.2 h (f*a*d p) else 0
 a≠0→(∀ s∈S,0<s)→(∀ f∈F,f≠0)→0<L→Q⊆Icc L P→0<R→0<C→
 (∀ c∈Q,∀ t∈T,8*π*R*|(t:ℝ)|≤c)→(r+1)*R<L→
 (∀ f∈F,∀ s∈S,∀ i∈J,((f*i).natAbs*s).divisors.card≤M)→
 (∀ f∈F,∀ p∈U,(f*a*d p).natAbs.divisors.card≤M)→
 (∀ s∈S,‖u s‖≤1)→(∀ i∈J,‖v i‖≤1)→v 0=0→
 (∑ f∈F,∑ c∈Q,g ((c:ℝ)/C)*V f c)≤
 (4:ℝ)^(r+1)*((C/R)*((S.card:ℝ)*J.card*M*F.card*Q.card+
 (S.card:ℝ)^2*J.card^2*F.card*((P:ℝ)/L*M))+‖U₀‖)

def H2 : Prop :=
  ∀ n:ℕ,0<n→∀ r:ℕ,∀ᶠ x:ℝ in atTop,let E:=(x^(2/(n:ℝ)))^2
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
 let K:=(Icc (-(((r+1)*R:ℕ):ℤ)) (((r+1)*R:ℕ):ℤ)).erase 0
 let d(p:(ℕ×ℕ)×(ℤ×ℤ)×ℤ):ℤ:=p.2.1.1*p.1.1-p.2.1.2*p.1.2
 let U:=((S×ˢS)×ˢ((J×ˢJ)×ˢ({1}:Finset ℤ))).filter (fun p=>
  (p.1.1*p.1.2).Coprime a.natAbs∧d p≠0)
 let l:=⌈C/2⌉₊;let t:=⌊4*C⌋₊;let M:=⌊E⌋₊
 let G:ℝ:=(C/R)*((S.card:ℝ)*J.card*M*F.card*Q.card+(S.card:ℝ)^2*J.card^2*F.card*((t:ℝ)/l*M))
 0<l∧0<R∧(r+1)*R<l∧(∀ c∈Q,8*π*R*B≤c)∧
 (∀ f∈F,∀ s∈S,∀ i∈J,((f*i).natAbs*s).divisors.card≤M)∧
 (∀ f∈F,∀ p∈U,(f*a*d p).natAbs.divisors.card≤M)∧G≤E^3*B^2*L^3*(E^48)⁻¹

section
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro hFinite hScale n hn r
  filter_upwards [hScale n hn r] with x hs
  intro E L Z A a S B C W u v J hL hZ hA hA' hS hS' ha hB hBX hE hLX hD hstep hcut hC hW hu hv hv₀
  intro R P F Q g β K d U k U₀ T hT V
  obtain ⟨hl,hR,hal,hwidth,hd,hOff,hfee⟩ := hs L Z A a S B C W u v hL hZ hA hA' hS hS' ha hB hBX
    hE hLX hD hstep hcut hC hW hu hv hv₀
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hm (s : ℕ) (hh : s ∈ S) := (show 0<L by omega).trans_le (hS' s hh).1
  have hf (f : ℤ) (hh : f ∈ F) : f ≠ 0 := by
    intro hz
    have hh' := (mem_filter.mp hh).2
    rw [hz,Int.natAbs_zero,Nat.cast_zero] at hh'
    linarith only [hW,hh']
  have hb : 0 < B := (by norm_num : (0:ℝ)<16).trans_le hB
  have hL₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hc : 0 < C := (div_pos (mul_pos hb hL₀) (by norm_num)).trans_le hC.1
  have ht (c : ℕ) (hc : c ∈ Q) (t : ℤ) (ht : t ∈ T) : 8*π*R*|(t:ℝ)| ≤ c :=
    (mul_le_mul_of_nonneg_left (hT t ht) (by positivity)).trans (hwidth c hc)
  have h := hFinite a S Q J T F r R ⌈C/2⌉₊ ⌊4*C⌋₊ ⌊E⌋₊ C u v ha' hm hf hl
    (show Q ⊆ Icc ⌈C/2⌉₊ ⌊4*C⌋₊ from Subset.rfl) hR hc ht hal hd hOff hu hv hv₀
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hfee le_rfl) (by positivity))
end
end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
