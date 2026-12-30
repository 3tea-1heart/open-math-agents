import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
namespace OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

private theorem strip_diagonal (Q:Finset ℕ)(I J:ℕ)(X:ℕ→ℕ→ℕ→ℂ)(D:ℕ→ℕ→ℂ) :
    (∑ q∈Q,‖∑ i∈range I,∑ j∈range J,(X q i j-D i j)‖) ≤
    (∑ q∈Q,‖∑ i∈range I,∑ j∈range J,X q i j‖)+(Q.card:ℝ)*‖∑ i∈range I,∑ j∈range J,D i j‖ := by
  simp only [sum_sub_distrib]
  calc
    _ ≤ ∑ q∈Q,(‖∑ i∈range I,∑ j∈range J,X q i j‖+‖∑ i∈range I,∑ j∈range J,D i j‖) :=
      sum_le_sum fun _ _ => norm_sub_le _ _
    _ = _ := by simp [sum_add_distrib,nsmul_eq_mul]


def H1 : Prop :=
  let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
 let G (q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
 let μ (q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
 let U (q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
 let F (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
 (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
 let R (q:ℕ)(n:ℤ)(f:ℝ→ℝ)(Y:ℝ)(z:ℍ):=F q (-n) (fun x=>f (Y*x)/sqrt Y) z
 let gram (q:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):=∫ z,R q n f Y z*conj (R q j g Y z) ∂μ q
 let ρ (x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
 (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
 let h (x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let M (Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,‖∑ i∈range I,∑ j∈range I,gram q (A+i) (A+j) Y ρ ρ‖
 ∃ C≥(0:ℝ),∀ (P L Y V Z E F:ℝ)(Q:Finset ℕ)(A B:ℤ)(I J:ℕ),
 0<P→P≤L→1≤Y→Y≤V→1≤Z→Z≤V→0≤E→0≤F→(∀ q∈Q,L≤(q:ℝ))→(Q.card:ℝ)≤2*L→
 (I:ℝ)≤2*P→(J:ℝ)≤2*P→
 (∀ i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
 (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
 M Z Q A I≤E→M Z Q B J≤F→∀ t s:ℝ,t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 (∑ q∈Q,‖∑ i∈range I,∑ j∈range J,
 gram q (A+i) (B+j) Y (fun x=>h x t) (fun x=>h x s)‖)
 ≤C*(1+log V)^2*(L*P+sqrt ((V/Z)*E*F))

def H2 : Prop :=
  let h (x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
 let D (t s:ℝ):ℂ:=∫ x in Set.Ioi (0:ℝ),((h x t*h x s/x^2:ℝ):ℂ)
 ∃ K≥(0:ℝ),∀ (A B:ℤ)(I J:ℕ)(t s:ℝ),t∈Set.Icc 0 64→s∈Set.Icc 0 64→
 ‖∑ i∈range I,∑ j∈range J,if A+(i:ℤ)=B+(j:ℤ) then D t s else 0‖≤(I:ℝ)*K

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro per diag
  obtain ⟨C,hC,hper⟩ := per
  obtain ⟨K,hK,hdiag⟩ := diag
  refine ⟨C+4*K,by positivity,?_⟩
  intro P L Y V Z E F Q A B I J hP hPL hY hYV hZ hZV hE hF hL hQ hI hJ hi hj he hf t s ht hs
  have hp := hper P L Y V Z E F Q A B I J hP hPL hY hYV hZ hZV hE hF hL hQ hI hJ hi hj he hf t s ht hs
  have hd := hdiag A B I J t s ht hs
  let v := (1+log V)^2*(L*P+sqrt ((V/Z)*E*F))
  have hl : 0<L := hP.trans_le hPL
  have hlog := Real.log_nonneg (hY.trans hYV)
  have hscale : 1≤(1+log V)^2 := by nlinarith only [hlog,sq_nonneg (log V)]
  have hrt := Real.sqrt_nonneg ((V/Z)*E*F)
  have hbuf : L*P≤v := (le_add_of_nonneg_right hrt).trans
    (le_mul_of_one_le_left (by positivity) hscale)
  have hc : (Q.card:ℝ)*(I:ℝ)*K≤4*K*v := calc
    _ ≤ (2*L)*(2*P)*K := mul_le_mul_of_nonneg_right
      (mul_le_mul hQ hI (Nat.cast_nonneg _) (by positivity)) hK
    _ = 4*K*(L*P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbuf (by positivity)
  apply (strip_diagonal Q I J _ _).trans
  apply (add_le_add hp (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))).trans
  calc
    _ = C*v+(Q.card:ℝ)*(I:ℝ)*K := by dsimp only [v];ring
    _ ≤ C*v+4*K*v := add_le_add le_rfl hc
    _ = _ := by dsimp only [v];ring

end OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
