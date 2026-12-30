import OMAReductions.R_wp_zauner_s_conjecture_R2_H2_R1
/-!
-- Source: https://github.com/marozols/SIC-existence (commit 91e3a43, Apache-2.0)
-- Credit: Maris Ozols; @laurilehtinen (Lean 4.33.1 2-round skeleton split R)
-/

-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.lean ===
section -- SICs.SpecialFunctions.Mellin.DigammaRemainder
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology
namespace SIC
public def digammaRemainderSum (t:ℝ):ℂ :=
  ∑' n:ℕ,(Complex.digamma (((n+1:ℕ):ℂ)*t) -
    Complex.log (((n+1:ℕ):ℂ)*t)+(((n+1:ℕ):ℂ)*t)⁻¹ / 2)
public def digammaRemainderMellinTransform (s:ℂ):ℂ :=
  riemannZeta s*digammaMellinTransform s
end SIC
end
end
section -- SICs.SpecialFunctions.Mellin.TrigammaRemainder
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
public def trigammaRemainderSum (t:ℝ):ℂ :=
  ∑' n:ℕ,(deriv Complex.digamma (((n+1:ℕ):ℂ)*t) -
    (((n+1:ℕ):ℂ)*t)⁻¹)
public def trigammaRemainderMellinTransform (s:ℂ):ℂ :=
  riemannZeta (2 - s)*riemannZeta s*Complex.Gamma s*Complex.Gamma (2 - s)
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Coefficients
noncomputable section
open Complex Real Set Filter
namespace SIC
public noncomputable def barnesGamma21 (omega₁ omega₂:ℂ):ℂ :=
  -((omega₁ ^ 2)⁻¹*∑' n:ℕ,
      (deriv Complex.digamma (((n+1:ℕ):ℂ)*omega₂ / omega₁) -
        omega₁ / (((n+1:ℕ):ℂ)*omega₂)) +
    π ^ 2 / (6*omega₁ ^ 2) - Complex.log omega₂ / (omega₁*omega₂) +
    (Real.eulerMascheroniConstant:ℂ) / (omega₁*omega₂))
public noncomputable def barnesGamma22 (omega₁ omega₂:ℂ):ℂ :=
  -(omega₁⁻¹*∑' n:ℕ,
      (Complex.digamma (((n+1:ℕ):ℂ)*omega₂ / omega₁) -
        Complex.log (((n+1:ℕ):ℂ)*omega₂ / omega₁) +
        omega₁ / (2*((n+1:ℕ):ℂ)*omega₂)) +
    (omega₁⁻¹+omega₂⁻¹)*Complex.log omega₁ / 2 -
    ((Real.eulerMascheroniConstant:ℂ) - (Real.log (2*π):ℂ)) / (2*omega₁) +
    (omega₁ - omega₂) / (2*omega₁*omega₂)*Complex.log (omega₂ / omega₁) -
    (Real.eulerMascheroniConstant:ℂ) / 2*(omega₁⁻¹+omega₂⁻¹))
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Product
noncomputable section
open Complex Real
namespace SIC
public def BarnesDoubleGammaIndex:={p:ℕ × ℕ // p ≠ (0,0)}
public def barnesDoubleGammaIndexSwap:BarnesDoubleGammaIndex ≃ BarnesDoubleGammaIndex :=
  Equiv.subtypeEquiv (Equiv.prodComm ℕ ℕ) (by
    intro p
    simp [Prod.ext_iff,and_comm])
noncomputable local instance:DecidableEq BarnesDoubleGammaIndex:=Classical.decEq _
public def barnesDoubleGammaIndexVector (p:BarnesDoubleGammaIndex):Fin 2 -> ℤ :=
  ![(p.1.2:ℤ),(p.1.1:ℤ)]
public def barnesDoubleGammaLatticePoint (omega₁ omega₂:ℂ)
    (p:BarnesDoubleGammaIndex):ℂ :=
  (p.1.1:ℂ)*omega₁+(p.1.2:ℂ)*omega₂
public noncomputable def barnesGenusTwoFactor (w:ℂ):ℂ :=
  (1+w)*Complex.exp (-w+w ^ 2 / 2)
public noncomputable def barnesDoubleGammaInvFactor (z omega₁ omega₂:ℂ)
    (p:BarnesDoubleGammaIndex):ℂ :=
  let a:=barnesDoubleGammaLatticePoint omega₁ omega₂ p
  (1+z / a)*Complex.exp (-z / a+z ^ 2 / (2*a ^ 2))
public noncomputable def barnesDoubleGammaInv (z omega₁ omega₂:ℂ):ℂ :=
  z*Complex.exp
      (barnesGamma22 omega₁ omega₂*z +
        z ^ 2 / 2*barnesGamma21 omega₁ omega₂) *
    ∏' p:BarnesDoubleGammaIndex,barnesDoubleGammaInvFactor z omega₁ omega₂ p
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Continuity
noncomputable section
open Complex Set Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Rows
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Normalization
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
public def barnesDoubleGammaRowsEquiv:ℕ ⊕ (ℕ × ℕ) ≃ BarnesDoubleGammaIndex where
  toFun
    | .inl m => ⟨(m+1,0),by simp⟩
    | .inr p => ⟨(p.2,p.1+1),by simp⟩
  invFun p:=if p.1.2=0 then Sum.inl (p.1.1 - 1)
    else Sum.inr (p.1.2 - 1,p.1.1)
  left_inv:=by
    rintro (m | ⟨n,m⟩) <;> simp
  right_inv:=by
    intro p
    dsimp only
    split_ifs with hn
    · apply Subtype.ext
      apply Prod.ext
      · have hm:p.1.1 ≠ 0:=fun hm => p.2 (Prod.ext hm hn)
        exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm)
      · exact hn.symm
    · apply Subtype.ext
      change (p.1.1,p.1.2 - 1+1)=p.1
      exact Prod.ext rfl (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn))
public def barnesDoubleGammaPositiveRow (p:ℕ × ℕ):BarnesDoubleGammaIndex :=
  barnesDoubleGammaRowsEquiv (Sum.inr p)
public def barnesDoubleGammaNormalizedRow (z tau:ℂ) (n:ℕ):ℂ :=
  Complex.Gamma (((n+1:ℕ):ℂ)*tau) /
      Complex.Gamma (((n+1:ℕ):ℂ)*tau+z) *
    Complex.exp (z*Complex.log (((n+1:ℕ):ℂ)*tau) +
      (z ^ 2 - z) / (2*((n+1:ℕ):ℂ)*tau))
public def barnesDoubleGammaRowCorrection (z tau:ℂ) (n:ℕ):ℂ :=
  z*(Complex.digamma (((n+1:ℕ):ℂ)*tau) -
      Complex.log (((n+1:ℕ):ℂ)*tau) +
      1 / (2*((n+1:ℕ):ℂ)*tau)) +
    z ^ 2 / 2*(deriv Complex.digamma (((n+1:ℕ):ℂ)*tau) -
      1 / (((n+1:ℕ):ℂ)*tau))
end SIC
end
end
section -- SICs.SpecialFunctions.BarnesDoubleGamma.Difference
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.Gamma
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
public noncomputable def barnesDoubleSineGamma (z omega₁ omega₂:ℂ):ℂ :=
  barnesDoubleGammaInv z omega₁ omega₂ /
    barnesDoubleGammaInv (omega₁+omega₂ - z) omega₁ omega₂
public noncomputable def shintaniDoubleSineGamma (z tau:ℂ):ℂ :=
  barnesDoubleSineGamma z 1 tau
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Divisor
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.QProducts
noncomputable section
open Complex Real Set
namespace SIC
public noncomputable def shintaniF1 (z tau:ℂ):ℂ :=
  qPochhammer z tau
public noncomputable def shintaniF2 (z tau:ℂ):ℂ :=
  qPochhammer ((z - 1) / tau) (-1 / tau)
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.ShintaniProduct
noncomputable section
open Complex Real Set
namespace SIC
public noncomputable def shintaniDoubleSineProductPhase (z tau:ℂ):ℂ :=
  π*I / 2*(z ^ 2 / tau - (1+tau⁻¹)*z)
public noncomputable def shintaniFTilde (z tau:ℂ):ℂ :=
  (shintaniF1 z tau / shintaniF2 z tau) *
    Complex.exp (shintaniDoubleSineProductPhase z tau)
public noncomputable def shintaniDoubleSineProduct (z tau:ℂ):ℂ :=
  Complex.sqrt I*Complex.exp (π*I / 12*(tau+tau⁻¹)) *
    (shintaniF1 z tau / shintaniF2 z tau) *
  Complex.exp (shintaniDoubleSineProductPhase z tau)
public noncomputable def sigmaSKoppExpArg (z tau:ℂ):ℂ :=
  faddeevSExpArg (z - 1) tau
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.Comparison
noncomputable section
open Complex Real Filter Topology
namespace SIC
public def shintaniGammaSide (z tau:ℂ):ℂ :=
  barnesDoubleGammaInv z 1 tau*shintaniF2 z tau
public def shintaniProductSide (z tau:ℂ):ℂ :=
  barnesDoubleGammaInv (1+tau - z) 1 tau *
    (Complex.sqrt I*Complex.exp (π*I / 12*(tau+tau⁻¹))*shintaniF1 z tau *
      Complex.exp (shintaniDoubleSineProductPhase z tau))
public def shintaniQuotient (tau:ℂ):ℂ -> ℂ :=
  removableQuotient (fun z => shintaniGammaSide z tau) (fun z => shintaniProductSide z tau)
    {z | shintaniProductSide z tau=0}
end SIC
end
end
section -- SICs.Analysis.HolomorphicParametricIntegral
noncomputable section
open Complex Filter Topology MeasureTheory Set Metric
namespace SIC
end SIC
end
end
section -- SICs.Analysis.Sectors
noncomputable section
open Complex Filter Set
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.Analysis.HyperbolicBounds
noncomputable section
open Complex
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.ComplexIntegral
noncomputable section
open Complex Real MeasureTheory Set
namespace SIC
public noncomputable def doubleSineComplexKernel (z tau:ℂ) (t:ℝ):ℂ :=
  (Complex.sinh ((tau+1 - 2*z)*t) /
      (Complex.sinh (tau*t)*Complex.sinh t) -
    (tau+1 - 2*z) / (tau*t)) / t
public noncomputable def doubleSineComplexLogIntegral (z tau:ℂ):ℂ :=
  ∫ t in Ioi (0:ℝ),doubleSineComplexKernel z tau t
public noncomputable def doubleSineComplexIntegral (z tau:ℂ):ℂ :=
  Complex.exp (-doubleSineComplexLogIntegral z tau / 2)
end SIC
end
end
section -- SICs.Analysis.IdentityTheorem
open Filter Topology Set MeasureTheory
namespace SIC
end SIC
end
section -- SICs.SpecialFunctions.DoubleSine.ShiftIntegral
noncomputable section
open Complex Real MeasureTheory Set Filter Topology Metric
namespace SIC
public def doubleSineShiftKernel (tau beta:ℂ) (t:ℝ):ℂ :=
  (1 / (tau*t) - Complex.cosh (beta*t) / Complex.sinh (tau*t)) / t
public def doubleSineShiftLogIntegral (tau beta:ℂ):ℂ :=
  ∫ t in Ioi (0:ℝ),doubleSineShiftKernel tau beta t
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.ComplexShifts
noncomputable section
open Complex Real MeasureTheory Set
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.DoubleSine.IntegralRepresentation
noncomputable section
open Complex Real Filter Topology
namespace SIC
public def integralGammaQuotient (tau z:ℂ):ℂ :=
  doubleSineComplexIntegral z tau / shintaniDoubleSineGamma z tau
end SIC
end
end
section -- SICs.Cocycle.BoundaryComparison
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
public noncomputable def sigmaSComplexIntegralBase (z tau:ℂ):ℂ :=
  Complex.exp (faddeevSExpArg z tau) /
    doubleSineComplexIntegral (z+1) tau
end SIC
end
end
section -- SICs.Cocycle.Word.UpperHalfPlane
noncomputable section
open Complex Real ModularGroup
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Cocycle.ModularBoundary
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Cocycle.Conjugation
noncomputable section
open Complex Filter
open scoped MatrixGroups
namespace SIC
public def reflectionMatrix:Matrix (Fin (2)) (Fin (2)) (ℤ):=!![-1,0;0,1]
theorem det_reflectionMatrix:reflectionMatrix.det=-1:=by
  simp [reflectionMatrix,Matrix.det_fin_two]
theorem coe_mul_mul_inv_mul (A R:SL(2,ℤ)) :
    ((R*A*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))*R =
      R*(A:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  rw [<- Matrix.SpecialLinearGroup.coe_mul,<- Matrix.SpecialLinearGroup.coe_mul,
    mul_assoc,inv_mul_cancel,mul_one]
theorem mul_mul_inv_mem_gammaSubgroup_ratVecAction {r:Fin 2 -> ℚ} {A:SL(2,ℤ)}
    (hA:A ∈ gammaSubgroup r) (R:SL(2,ℤ)) :
    R*A*R⁻¹ ∈ gammaSubgroup (ratVecAction (R:Matrix (Fin (2)) (Fin (2)) (ℤ)) r) :=
  mem_gammaSubgroup_ratVecAction_of_mul_eq hA (coe_mul_mul_inv_mul A R)
public def rightReflectionFactor (R:Matrix (Fin (2)) (Fin (2)) (ℤ)) (hR:R.det=-1) :
    SL(2,ℤ):=by
  refine ⟨R*reflectionMatrix,?_⟩
  rw [Matrix.det_mul,hR,det_reflectionMatrix]
  norm_num
public def reflectionConjugate (A:SL(2,ℤ)):SL(2,ℤ):=by
  refine ⟨reflectionMatrix*(A:Matrix (Fin (2)) (Fin (2)) (ℤ))*reflectionMatrix,?_⟩
  rw [Matrix.det_mul,Matrix.det_mul,det_reflectionMatrix,A.2]
  norm_num
end SIC
end
end
section -- SICs.SL2Z.HJExpansion
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
public noncomputable def hjLetter (β:ℝ):ℤ:=⌈β⌉
public noncomputable def hjRotate (β:ℝ):ℝ:=((hjLetter β:ℝ) - β)⁻¹
public noncomputable def hjPeriod (β:ℝ) (n:ℕ):ℝ:=hjRotate^[n] β
public noncomputable def hjLetters (β:ℝ):ℕ -> List ℤ
  | 0 => []
  | n+1 => hjLetter β :: hjLetters (hjRotate β) n
public noncomputable def hjCycleMatrix (β:ℝ):ℕ -> SL(2,ℤ)
  | 0 => 1
  | n+1 => T ^ hjLetter β*S*hjCycleMatrix (hjRotate β) n
@[simp] theorem hjCycleMatrix_zero (β:ℝ):hjCycleMatrix β 0=1:=rfl
theorem hjCycleMatrix_succ (β:ℝ) (n:ℕ) :
    hjCycleMatrix β (n+1)=T ^ hjLetter β*S*hjCycleMatrix (hjRotate β) n:=rfl
public def IsHJCompanion (β:ℝ) (x:ℕ -> ℝ):Prop :=
  ∀ n,x (n+1) ≠ 0 /\ x n=(hjLetter (hjPeriod β n):ℝ) - 1 / x (n+1)
public noncomputable def hjCompanion (β x₀:ℝ):ℕ -> ℝ
  | 0 => x₀
  | n+1 => ((hjLetter (hjPeriod β n):ℝ) - hjCompanion β x₀ n)⁻¹
public noncomputable def hjGamma (β:ℝ) (N:ℕ):ℝ :=
  ∑ n ∈ Finset.range N,(hjPeriod β n - 3+(hjPeriod β n)⁻¹)
end SIC
end
section -- SICs.SL2Z.HJStabilizer
open scoped MatrixGroups
namespace SIC
public def rowValue (v:Fin 2 -> ℤ) (τ:ℝ):ℝ:=(v 0:ℝ)*τ+(v 1:ℝ)
public noncomputable def sailVertex (β:ℝ) (n:ℕ):Fin 2 -> ℤ :=
  (((hjCycleMatrix β n)⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) 1
end SIC
end
section -- SICs.Cocycle.FixedPointCocycle
noncomputable section
open Complex Filter
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SL2Z.RademacherWord
namespace SIC
open ModularGroup
open scoped MatrixGroups
end SIC
end
section -- SICs.SL2Z.ThetaCharacter
noncomputable section
open scoped MatrixGroups
open Complex Real
namespace SIC
public def etaMultiplierExponent (M:SL(2,ℤ)):ℚ :=
  if M 1 0=0 then
    rademacherInvariant M / 12+((Int.sign (M 1 1):ℚ) - 1) / 4
  else
    (rademacherInvariant M+3*(Int.sign (M 1 0*(M 0 0+M 1 1)):ℚ) -
      3*(Int.sign (M 1 0):ℚ)) / 12
public def etaMultiplierSq (M:SL(2,ℤ)):ℂ :=
  Complex.exp (2*π*I*(etaMultiplierExponent M:ℂ))
public def etaMultiplier (M:SL(2,ℤ)):ℂ :=
  Complex.exp (π*I / 12*((rademacherInvariant M:ℚ):ℂ))
public def thetaCharacterExponent (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℚ :=
  (((M 1 0:ℚ) - M 1 1+1)*r 0+(-(M 0 0:ℚ)+M 0 1+1)*r 1
      - (M 1 0:ℚ)*M 1 1*r 0 ^ 2+2*((M 0 0:ℚ) - 1)*M 1 1*r 0*r 1
      - ((M 0 0:ℚ) - 2)*M 0 1*r 1 ^ 2) / 2
public def thetaCharacter (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ :=
  Complex.exp (2*π*I*(thetaCharacterExponent r M:ℂ))
theorem thetaCharacter_ne_zero (r:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) :
    thetaCharacter r M ≠ 0 :=
  Complex.exp_ne_zero _
theorem thetaCharacterNumerator_even (a b c d k₁ k₂:ℤ)
    (hdet:a*d - b*c=1) :
    Even (c*d*k₁ ^ 2 - 2*b*c*k₁*k₂+a*b*k₂ ^ 2
      - (d - 1 - c)*k₁ - (a - 1 - b)*k₂):=by
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hdetmod:(a:ZMod 2)*d - b*c=1:=by
    rw [<- Int.cast_mul,<- Int.cast_mul,<- Int.cast_sub,hdet]
    norm_num
  have hmod:∀ a b c d k₁ k₂:ZMod 2,a*d - b*c=1 ->
      c*d*k₁ ^ 2 - 2*b*c*k₁*k₂+a*b*k₂ ^ 2 -
        (d - 1 - c)*k₁ - (a - 1 - b)*k₂=0:=by decide
  push_cast
  exact hmod _ _ _ _ _ _ hdetmod
theorem thetaCharacterExponent_eq_sub_correction {r:Fin 2 -> ℚ}
    {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {k₁ k₂:ℤ}
    (hdet:(M 0 0:ℚ)*M 1 1 - M 0 1*M 1 0=1)
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂) :
    thetaCharacterExponent r M =
      ((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2 -
        ((M 1 0*M 1 1*k₁ ^ 2 - 2*M 0 1*M 1 0*k₁*k₂
          + M 0 0*M 0 1*k₂ ^ 2 - (M 1 1 - 1 - M 1 0)*k₁
          - (M 0 0 - 1 - M 0 1)*k₂:ℤ):ℚ) / 2:=by
  unfold thetaCharacterExponent
  push_cast
  linear_combination
    -(-M 0 1*k₂*r 1+M 0 1*r 1 ^ 2 - M 1 0*k₁*r 0
      + M 1 0*r 0 ^ 2 - r 0*r 1+r 0+r 1) / 2*hdet +
    -(M 0 1*M 1 0 ^ 2*r 0+M 0 1*M 1 0*M 1 1*r 1
      - 2*M 0 1*M 1 0*k₂+M 1 0*M 1 1*k₁
      - M 1 0*M 1 1*r 0+M 1 0*r 0+M 1 0 - M 1 1 - k₂ - r 1) / 2*hk₁ +
    (M 0 0*M 0 1*M 1 0*r 0 - M 0 0*M 0 1*k₂
      + M 0 0*M 0 1*r 1+M 0 0*r 0+M 0 0
      + M 0 1 ^ 2*M 1 0*r 1 - 2*M 0 1*M 1 0*r 0
      - M 0 1 - 2*r 0) / 2*hk₂
theorem thetaCharacterExponent_eq_add_intCast {r:Fin 2 -> ℚ} (M:SL(2,ℤ)) {k₁ k₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂) :
    ∃ j:ℤ,thetaCharacterExponent r M =
      ((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2+j:=by
  have hdetInt:=det_fin_two_cast_eq_one (R:=ℤ) M
  have hdet':=det_fin_two_cast_eq_one (R:=ℚ) M
  let N:ℤ:=M 1 0*M 1 1*k₁ ^ 2 - 2*M 0 1*M 1 0*k₁*k₂
    + M 0 0*M 0 1*k₂ ^ 2 - (M 1 1 - 1 - M 1 0)*k₁
    - (M 0 0 - 1 - M 0 1)*k₂
  have hEven:Even N:=thetaCharacterNumerator_even _ _ _ _ _ _ hdetInt
  obtain ⟨n,hn⟩:=hEven
  have hN:N=2*n:=by linear_combination hn
  refine ⟨-n,?_⟩
  have hpoly:thetaCharacterExponent r M =
      ((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2 - (N:ℚ) / 2:=by
    simpa only [N] using thetaCharacterExponent_eq_sub_correction hdet' hk₁ hk₂
  rw [hpoly,hN]
  push_cast
  ring
theorem thetaCharacter_eq_exp {r:Fin 2 -> ℚ} (M:SL(2,ℤ)) {k₁ k₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂) :
    thetaCharacter r M =
      Complex.exp (2*π*I *
        ((((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2:ℚ):ℂ)):=by
  obtain ⟨j,hj⟩:=thetaCharacterExponent_eq_add_intCast M hk₁ hk₂
  unfold thetaCharacter
  rw [hj]
  apply exp_two_pi_I_eq_of_sub_intCast _ _ j
  push_cast
  ring
theorem exists_thetaCharacter_witnesses {r:Fin 2 -> ℚ} {M:SL(2,ℤ)}
    (hM:M ∈ gammaSubgroup r) :
    ∃ k₁ k₂:ℤ,
      ((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁ /\
      (M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂:=by
  obtain ⟨k₁,h₁⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 0
  obtain ⟨k₂,h₂⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup hM 1
  refine ⟨k₁,k₂,?_,?_⟩ <;>
    simp only [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.map_apply] at h₁ h₂ <;>
    linarith
theorem thetaPhase_add_int (q:ℚ) (n:ℤ) :
    Complex.exp (2*π*I*(((q+n:ℚ):ℂ))) =
      Complex.exp (2*π*I*(q:ℂ)):=by
  exact exp_two_pi_I_eq_of_sub_intCast _ _ n (by push_cast;ring)
theorem thetaPhase_even {n:ℤ} (hn:Even n) :
    Complex.exp (2*π*I*(((n:ℚ) / 2:ℚ):ℂ))=1:=by
  obtain ⟨j,rfl⟩:=hn
  calc
    _=Complex.exp (2*π*I*(0:ℂ)) :=
      exp_two_pi_I_eq_of_sub_intCast _ _ j (by push_cast;ring)
    _=1:=by simp
theorem thetaPhase_add (q t:ℚ) :
    Complex.exp (2*π*I*(((q+t:ℚ):ℂ))) =
      Complex.exp (2*π*I*(q:ℂ)) *
        Complex.exp (2*π*I*(t:ℂ)):=by
  rw [show 2*(π:ℂ)*I*(((q+t:ℚ):ℂ)) =
      2*π*I*(q:ℂ)+2*π*I*(t:ℂ) by push_cast;ring,
    Complex.exp_add]
theorem thetaCharacter_cross_term {r s:Fin 2 -> ℚ} (M:SL(2,ℤ))
    {k₁ k₂ l₁ l₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂)
    (hl₁:((M 0 0:ℚ) - 1)*s 0+(M 0 1:ℚ)*s 1=l₁)
    (hl₂:(M 1 0:ℚ)*s 0+((M 1 1:ℚ) - 1)*s 1=l₂) :
    (l₁:ℚ)*r 1 - l₂*r 0 - k₁*s 1+k₂*s 0 =
      (k₁:ℚ)*l₂ - k₂*l₁:=by
  have hdet:=det_fin_two_cast_eq_one (R:=ℚ) M
  rw [<- hk₁,<- hk₂,<- hl₁,<- hl₂]
  linear_combination -(r 0*s 1 - r 1*s 0)*hdet
theorem thetaCharacter_add_exponent {r s:Fin 2 -> ℚ} (M:SL(2,ℤ))
    {k₁ k₂ l₁ l₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂)
    (hl₁:((M 0 0:ℚ) - 1)*s 0+(M 0 1:ℚ)*s 1=l₁)
    (hl₂:(M 1 0:ℚ)*s 0+((M 1 1:ℚ) - 1)*s 1=l₂) :
    (((k₁+l₁:ℤ):ℚ)+(k₂+l₂:ℤ) +
      (k₁+l₁:ℤ)*(k₂+l₂:ℤ)+(k₁+l₁:ℤ)*(r+s) 1 -
      (k₂+l₂:ℤ)*(r+s) 0) / 2 =
      ((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2 +
      ((l₁:ℚ)+l₂+l₁*l₂+l₁*s 1 - l₂*s 0) / 2 +
      ((k₁:ℚ)*s 1 - k₂*s 0)+(k₁*l₂:ℤ):=by
  have hcross:=thetaCharacter_cross_term M hk₁ hk₂ hl₁ hl₂
  simp only [Pi.add_apply]
  push_cast
  linear_combination hcross / 2
theorem thetaCharacter_integral_numerator_even (a b c d m n k₁ k₂:ℤ)
    (hdet:a*d - b*c=1)
    (hk₁:(a - 1)*m+b*n=k₁)
    (hk₂:c*m+(d - 1)*n=k₂) :
    Even (k₁+k₂+k₁*k₂+k₁*n - k₂*m):=by
  rw [<- hk₁,<- hk₂]
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have hdetmod:(a:ZMod 2)*d - b*c=1:=by
    rw [<- Int.cast_mul,<- Int.cast_mul,<- Int.cast_sub,hdet]
    norm_num
  have hmod:∀ a b c d m n:ZMod 2,a*d - b*c=1 ->
      ((a - 1)*m+b*n)+(c*m+(d - 1)*n) +
        ((a - 1)*m+b*n)*(c*m+(d - 1)*n) +
        ((a - 1)*m+b*n)*n - (c*m+(d - 1)*n)*m=0:=by decide
  push_cast
  exact hmod _ _ _ _ _ _ hdetmod
theorem thetaCharacter_of_isIntegralIndex {r:Fin 2 -> ℚ} (M:SL(2,ℤ))
    (hr:IsIntegralIndex r):thetaCharacter r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=1:=by
  obtain ⟨m,hm⟩:=hr 0
  obtain ⟨n,hn⟩:=hr 1
  let k₁:ℤ:=(M 0 0 - 1)*m+M 0 1*n
  let k₂:ℤ:=M 1 0*m+(M 1 1 - 1)*n
  have hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁:=by
    rw [hm,hn]
    dsimp [k₁]
    push_cast
    ring
  have hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂:=by
    rw [hm,hn]
    dsimp [k₂]
    push_cast
    ring
  have hdet:=det_fin_two_cast_eq_one (R:=ℤ) M
  have hz:Even (k₁+k₂+k₁*k₂+k₁*n - k₂*m) :=
    thetaCharacter_integral_numerator_even _ _ _ _ _ _ _ _ hdet rfl rfl
  rw [thetaCharacter_eq_exp M hk₁ hk₂]
  have hexp:(((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2:ℚ) =
      (((k₁+k₂+k₁*k₂+k₁*n - k₂*m:ℤ):ℚ) / 2):=by
    rw [hm,hn]
    push_cast
    ring
  rw [hexp]
  exact thetaPhase_even hz
theorem thetaCharacter_add {r s:Fin 2 -> ℚ} (M:SL(2,ℤ)) {k₁ k₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂)
    (hs:M ∈ gammaSubgroup s) :
    thetaCharacter (r+s) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      thetaCharacter r (M:Matrix (Fin (2)) (Fin (2)) (ℤ))*thetaCharacter s (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) *
        Complex.exp (2*π*I*(((k₁:ℚ)*s 1 - (k₂:ℚ)*s 0:ℚ):ℂ)):=by
  obtain ⟨l₁,l₂,hl₁,hl₂⟩:=exists_thetaCharacter_witnesses hs
  have hsum₁:((M 0 0:ℚ) - 1)*(r+s) 0+(M 0 1:ℚ)*(r+s) 1 =
      (k₁+l₁:ℤ):=by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₁+hl₁
  have hsum₂:(M 1 0:ℚ)*(r+s) 0+((M 1 1:ℚ) - 1)*(r+s) 1 =
      (k₂+l₂:ℤ):=by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₂+hl₂
  rw [thetaCharacter_eq_exp M hsum₁ hsum₂,thetaCharacter_eq_exp M hk₁ hk₂,
    thetaCharacter_eq_exp M hl₁ hl₂]
  rw [thetaCharacter_add_exponent M hk₁ hk₂ hl₁ hl₂]
  rw [thetaPhase_add_int,thetaPhase_add,thetaPhase_add]
theorem thetaCharacter_add_of_isIntegralIndex {r e:Fin 2 -> ℚ} (M:SL(2,ℤ))
    (hM:M ∈ gammaSubgroup r) (he:IsIntegralIndex e) :
    thetaCharacter (r+e) (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=thetaCharacter r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  obtain ⟨k₁,k₂,hk₁,hk₂⟩:=exists_thetaCharacter_witnesses hM
  obtain ⟨m,hm⟩:=he 0
  obtain ⟨n,hn⟩:=he 1
  have heM:M ∈ gammaSubgroup e :=
    mem_gammaSubgroup_of_isIntegralIndex
      (isIntegralIndex_sub (isIntegralIndex_ratVecAction M he) he)
  have hphase:Complex.exp (2*π*I *
      (((k₁:ℚ)*e 1 - (k₂:ℚ)*e 0:ℚ):ℂ))=1:=by
    rw [hm,hn]
    calc
      _=Complex.exp (2*π*I*(0:ℂ)) :=
        exp_two_pi_I_eq_of_sub_intCast _ _ (k₁*n - k₂*m) (by push_cast;ring)
      _=1:=by simp
  rw [thetaCharacter_add M hk₁ hk₂ heM,thetaCharacter_of_isIntegralIndex M he,
    mul_one,hphase,mul_one]
theorem thetaCharacter_neg {r:Fin 2 -> ℚ} (M:SL(2,ℤ)) (hr:M ∈ gammaSubgroup r) :
    thetaCharacter (-r) (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=thetaCharacter r (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  obtain ⟨k₁,k₂,hk₁,hk₂⟩:=exists_thetaCharacter_witnesses hr
  have hn₁:((M 0 0:ℚ) - 1)*(-r) 0+(M 0 1:ℚ)*(-r) 1=(-k₁:ℤ):=by
    simp only [Pi.neg_apply,Int.cast_neg]
    linear_combination -hk₁
  have hn₂:(M 1 0:ℚ)*(-r) 0+((M 1 1:ℚ) - 1)*(-r) 1=(-k₂:ℤ):=by
    simp only [Pi.neg_apply,Int.cast_neg]
    linear_combination -hk₂
  rw [thetaCharacter_eq_exp M hn₁ hn₂,thetaCharacter_eq_exp M hk₁ hk₂]
  have hq:((((-k₁:ℤ):ℚ)+(-k₂:ℤ)+(-k₁:ℤ)*(-k₂:ℤ) +
      (-k₁:ℤ)*(-r) 1 - (-k₂:ℤ)*(-r) 0) / 2:ℚ) =
      (((k₁:ℚ)+k₂+k₁*k₂+k₁*r 1 - k₂*r 0) / 2:ℚ) +
        (-(k₁+k₂):ℤ):=by
    simp only [Pi.neg_apply]
    push_cast
    ring
  rw [hq,thetaPhase_add_int]
public def thetaBicharacter (r s:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):ℂ :=
  thetaCharacter (r+s) M / (thetaCharacter r M*thetaCharacter s M)
theorem thetaBicharacter_eq_exp {r s:Fin 2 -> ℚ} (M:SL(2,ℤ)) {k₁ k₂:ℤ}
    (hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=k₁)
    (hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=k₂)
    (hs:M ∈ gammaSubgroup s) :
    thetaBicharacter r s (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      Complex.exp (2*π*I*(((k₁:ℚ)*s 1 - (k₂:ℚ)*s 0:ℚ):ℂ)):=by
  rw [thetaBicharacter,thetaCharacter_add M hk₁ hk₂ hs]
  exact mul_div_cancel_left₀ _
    (mul_ne_zero (thetaCharacter_ne_zero _ _) (thetaCharacter_ne_zero _ _))
theorem thetaBicharacter_comm (r s:Fin 2 -> ℚ) (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) :
    thetaBicharacter r s M=thetaBicharacter s r M:=by
  simp only [thetaBicharacter,add_comm r s,mul_comm]
theorem thetaBicharacter_zero_left (s:Fin 2 -> ℚ) (M:SL(2,ℤ)) :
    thetaBicharacter 0 s (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=1:=by
  simp [thetaBicharacter,thetaCharacter_of_isIntegralIndex M
    (show IsIntegralIndex (0:Fin 2 -> ℚ) from by
      intro i
      exact ⟨0,by simp⟩),thetaCharacter_ne_zero]
theorem thetaBicharacter_add_left {r r' s:Fin 2 -> ℚ} (M:SL(2,ℤ))
    (hr:M ∈ gammaSubgroup r) (hr':M ∈ gammaSubgroup r') (hs:M ∈ gammaSubgroup s) :
    thetaBicharacter (r+r') s (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      thetaBicharacter r s (M:Matrix (Fin (2)) (Fin (2)) (ℤ))*thetaBicharacter r' s (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  obtain ⟨k₁,k₂,hk₁,hk₂⟩:=exists_thetaCharacter_witnesses hr
  obtain ⟨l₁,l₂,hl₁,hl₂⟩:=exists_thetaCharacter_witnesses hr'
  have hsum₁:((M 0 0:ℚ) - 1)*(r+r') 0+(M 0 1:ℚ)*(r+r') 1 =
      (k₁+l₁:ℤ):=by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₁+hl₁
  have hsum₂:(M 1 0:ℚ)*(r+r') 0+((M 1 1:ℚ) - 1)*(r+r') 1 =
      (k₂+l₂:ℤ):=by
    simp only [Pi.add_apply]
    push_cast
    linear_combination hk₂+hl₂
  rw [thetaBicharacter_eq_exp M hsum₁ hsum₂ hs,
    thetaBicharacter_eq_exp M hk₁ hk₂ hs,
    thetaBicharacter_eq_exp M hl₁ hl₂ hs]
  have hq:((k₁+l₁:ℤ):ℚ)*s 1 - ((k₂+l₂:ℤ):ℚ)*s 0 =
      ((k₁:ℚ)*s 1 - k₂*s 0)+((l₁:ℚ)*s 1 - l₂*s 0):=by
    push_cast
    ring
  rw [hq,thetaPhase_add]
theorem thetaBicharacter_add_of_isIntegralIndex_left {r e s:Fin 2 -> ℚ} (M:SL(2,ℤ))
    (hr:M ∈ gammaSubgroup r) (hs:M ∈ gammaSubgroup s) (he:IsIntegralIndex e) :
    thetaBicharacter (r+e) s (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=thetaBicharacter r s (M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
  have heM:M ∈ gammaSubgroup e :=
    mem_gammaSubgroup_of_isIntegralIndex
      (isIntegralIndex_sub (isIntegralIndex_ratVecAction M he) he)
  have hzero:thetaBicharacter e s (M:Matrix (Fin (2)) (Fin (2)) (ℤ))=1:=by
    unfold thetaBicharacter
    rw [show e+s=s+e by abel,thetaCharacter_add_of_isIntegralIndex M hs he,
      thetaCharacter_of_isIntegralIndex M he,one_mul]
    exact div_self (thetaCharacter_ne_zero s M)
  rw [thetaBicharacter_add_left M hr heM hs,hzero,mul_one]
end SIC
end
end
section -- SICs.Cocycle.FixedPointCharacter
noncomputable section
open scoped MatrixGroups
namespace SIC
theorem quadratic_of_flt_eq_self {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {τ:ℝ}
    (hden:fltDenominator M τ ≠ 0) (hfix:flt M τ=τ) :
    (M 1 0:ℝ)*τ ^ 2+((M 1 1:ℝ) - M 0 0)*τ - M 0 1=0:=by
  have hj0:(M 1 0:ℝ)*τ+(M 1 1:ℝ) ≠ 0:=by simpa only [fltDenominator] using hden
  have hnum:(M 0 0:ℝ)*τ+(M 0 1:ℝ)=τ*((M 1 0:ℝ)*τ+(M 1 1:ℝ)):=by
    unfold flt at hfix
    rw [div_eq_iff hj0] at hfix
    exact hfix
  linear_combination -hnum
end SIC
end
end
section -- SICs.Dilogarithm.MetricGroup
namespace SIC
public structure MetricGroup (G:Type*) [AddCommGroup G] [Fintype G] (k:Type*) [Field k] where
  gaussian:G -> k
  gaussian_ne_zero (x:G):gaussian x ≠ 0
  gaussian_neg (x:G):gaussian (-x)=gaussian x
  bichar_add_right' (x y z:G) :
    gaussian (x+(y+z)) / (gaussian x*gaussian (y+z)) =
      gaussian (x+y) / (gaussian x*gaussian y)*(gaussian (x+z) / (gaussian x*gaussian z))
  nondegenerate (x:G):(∀ y,gaussian (x+y) / (gaussian x*gaussian y)=1) -> x=0
  sqrtCard:k
  sqrtCard_sq:sqrtCard ^ 2=Fintype.card G
  sqrtCard_ne_zero:sqrtCard ≠ 0
namespace MetricGroup
variable {G:Type*} [AddCommGroup G] [Fintype G] {k:Type*} [Field k] (M:MetricGroup G k)
public def bichar (x y:G):k :=
  M.gaussian (x+y) / (M.gaussian x*M.gaussian y)
@[simp]
theorem gaussian_zero:M.gaussian 0=1:=by
  have h:=M.bichar_add_right' (0:G) 0 0
  simp only [add_zero] at h
  have hn:=M.gaussian_ne_zero (0:G)
  field_simp at h
  exact h
theorem gaussian_add (x y:G) :
    M.gaussian (x+y)=M.gaussian x*M.gaussian y*M.bichar x y:=by
  rw [bichar,mul_div_cancel₀ _ (mul_ne_zero (M.gaussian_ne_zero x)
    (M.gaussian_ne_zero y))]
theorem bichar_comm (x y:G):M.bichar x y=M.bichar y x:=by
  simp only [bichar,add_comm x y,mul_comm (M.gaussian x) (M.gaussian y)]
theorem bichar_ne_zero (x y:G):M.bichar x y ≠ 0:=by
  exact div_ne_zero (M.gaussian_ne_zero (x+y))
    (mul_ne_zero (M.gaussian_ne_zero x) (M.gaussian_ne_zero y))
theorem bichar_add_right (x y z:G):M.bichar x (y+z)=M.bichar x y*M.bichar x z:=by
  exact M.bichar_add_right' x y z
theorem bichar_add_left (x y z:G):M.bichar (x+y) z=M.bichar x z*M.bichar y z:=by
  rw [M.bichar_comm,M.bichar_add_right,M.bichar_comm z x,M.bichar_comm z y]
@[simp]
theorem bichar_zero_right (x:G):M.bichar x 0=1:=by
  simp [bichar,M.gaussian_ne_zero]
@[simp]
theorem bichar_zero_left (y:G):M.bichar 0 y=1:=by
  rw [M.bichar_comm,M.bichar_zero_right]
theorem bichar_neg_right (x y:G):M.bichar x (-y)=(M.bichar x y)⁻¹:=by
  have h:=M.bichar_add_right x y (-y)
  simp only [add_neg_cancel,M.bichar_zero_right] at h
  exact eq_inv_of_mul_eq_one_right h.symm
theorem bichar_neg_left (x y:G):M.bichar (-x) y=(M.bichar x y)⁻¹:=by
  rw [M.bichar_comm,M.bichar_neg_right,M.bichar_comm]
public def bicharAddChar (x:G):AddChar G k where
  toFun:=M.bichar x
  map_zero_eq_one':=M.bichar_zero_right x
  map_add_eq_mul':=M.bichar_add_right x
@[simp]
theorem bicharAddChar_apply (x y:G):M.bicharAddChar x y=M.bichar x y:=rfl
theorem sum_bichar [DecidableEq G] (x:G) :
    ∑ y,M.bichar x y=if x=0 then (Fintype.card G:k) else 0:=by
  split_ifs with hx
  · subst x
    simp
  · have hchar:M.bicharAddChar x ≠ 1:=by
      intro h
      apply hx
      apply M.nondegenerate
      intro y
      exact congrArg (fun ψ:AddChar G k => ψ y) h
    simpa only [bicharAddChar_apply] using AddChar.sum_eq_zero_of_ne_one hchar
public def orthogonal (H:AddSubgroup G):AddSubgroup G where
  carrier:={g | ∀ h ∈ H,M.bichar g h=1}
  zero_mem':=by
    intro h _
    exact M.bichar_zero_left h
  add_mem':=by
    intro a b ha hb h hh
    rw [M.bichar_add_left,ha h hh,hb h hh,one_mul]
  neg_mem':=by
    intro a ha h hh
    rw [M.bichar_neg_left,ha h hh,inv_one]
public def fourier (f:G -> k) (y:G):k :=
  M.sqrtCard⁻¹*∑ x,f x*M.bichar x (-y)
public def gaussSum:k :=
  M.sqrtCard⁻¹*∑ x,(M.gaussian x)⁻¹
public def weil (f:G -> k) (x:G):k :=
  (M.gaussian x)⁻¹*M.fourier f x
public def weilKernel (x t:G):k :=
  M.gaussian t*(M.gaussian (x+t))⁻¹
end MetricGroup
end SIC
end
section -- SICs.SL2Z.TorsionCharacteristics
noncomputable section
open scoped MatrixGroups
namespace SIC
public def zmodCharacteristic (N:ℕ) (m:Fin 2 -> ZMod N):Fin 2 -> ℚ :=
  fun i => ((m i).val:ℚ) / N
@[simp]
theorem zmodCharacteristic_zero (N:ℕ):zmodCharacteristic N 0=0:=by
  ext i
  simp [zmodCharacteristic]
theorem exists_div_sub_div_eq_intCast_iff (N:ℕ) [NeZero N] (a b:ℤ) :
    (∃ t:ℤ,(a:ℚ) / N - (b:ℚ) / N=t) <->
      (a:ZMod N)=(b:ZMod N):=by
  have hn:(N:ℚ) ≠ 0:=by exact_mod_cast (NeZero.ne N)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,dvd_sub_comm]
  simp_rw [<- sub_div,div_eq_iff hn,dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,by exact_mod_cast ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,by exact_mod_cast ht⟩
theorem isIntegralIndex_zmodCharacteristic_add_sub (N:ℕ) [NeZero N] (m m':Fin 2 -> ZMod N) :
    IsIntegralIndex
      (zmodCharacteristic N (m+m') - (zmodCharacteristic N m+zmodCharacteristic N m')):=by
  intro i
  have hc:(((m+m') i).val:ZMod N) =
      ((m i).val:ZMod N)+((m' i).val:ZMod N):=by
    simp only [Pi.add_apply,ZMod.natCast_zmod_val]
  obtain ⟨t,ht⟩:=(exists_div_sub_div_eq_intCast_iff N
    (((m+m') i).val:ℤ) (((m i).val:ℤ)+(m' i).val)).mpr (by
      simpa only [Int.cast_add,Int.cast_natCast] using hc)
  exact ⟨t,by simpa [zmodCharacteristic,Pi.sub_apply,Pi.add_apply,
    Int.cast_add,Nat.cast_add,add_div] using ht⟩
theorem isIntegralIndex_zmodCharacteristic_neg_add (N:ℕ) [NeZero N] (m:Fin 2 -> ZMod N) :
    IsIntegralIndex (zmodCharacteristic N (-m)+zmodCharacteristic N m):=by
  intro i
  have hc:(((-m) i).val:ZMod N)=-((m i).val:ZMod N):=by
    simp only [Pi.neg_apply,ZMod.natCast_zmod_val]
  obtain ⟨t,ht⟩:=(exists_div_sub_div_eq_intCast_iff N
    (((-m) i).val:ℤ) (-((m i).val:ℤ))).mpr (by
      simpa only [Int.cast_neg,Int.cast_natCast] using hc)
  exact ⟨t,by simpa [zmodCharacteristic,Pi.add_apply,neg_div,sub_neg_eq_add] using ht⟩
theorem isIntegralIndex_zmodCharacteristic_intCast_sub (N:ℕ) [NeZero N] (k:Fin 2 -> ℤ) :
    IsIntegralIndex
      (zmodCharacteristic N (fun i => (k i:ZMod N)) - fun i => (k i:ℚ) / N):=by
  intro i
  have hc:(((k i:ZMod N).val:ℤ):ZMod N)=(k i:ZMod N):=by
    simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨t,ht⟩:=(exists_div_sub_div_eq_intCast_iff N
    (((k i:ZMod N).val:ℤ)) (k i)).mpr hc
  exact ⟨t,by simpa [zmodCharacteristic,Pi.sub_apply] using ht⟩
theorem eq_of_isIntegralIndex_zmodCharacteristic_sub (N:ℕ) [NeZero N] {m m':Fin 2 -> ZMod N}
    (h:IsIntegralIndex (zmodCharacteristic N m' - zmodCharacteristic N m)):m'=m:=by
  funext i
  obtain ⟨t,ht⟩:=h i
  have hc:=(exists_div_sub_div_eq_intCast_iff N
    (((m' i).val:ℤ)) (((m i).val:ℤ))).mp (by
      exact ⟨t,by simpa [zmodCharacteristic,Pi.sub_apply] using ht⟩)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hc
theorem isIntegralIndex_zmodCharacteristic_iff (N:ℕ) [NeZero N] (m:Fin 2 -> ZMod N) :
    IsIntegralIndex (zmodCharacteristic N m) <-> m=0:=by
  constructor
  · intro h
    apply eq_of_isIntegralIndex_zmodCharacteristic_sub N
    simpa using h
  · intro h
    rw [h,zmodCharacteristic_zero]
    intro i
    exact ⟨0,rfl⟩
theorem mulVec_residue_lift (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) (N:ℕ) [NeZero N]
    (m:Fin 2 -> ZMod N) (i:Fin 2) :
    ((A i 0*(m 0).val+A i 1*(m 1).val:ℤ):ZMod N) =
        (A.map (Int.castRingHom (ZMod N))).mulVec m i /\
      ((A i 0*(m 0).val+A i 1*(m 1).val:ℤ):ℚ) / N =
        ∑ j,(A i j:ℚ)*zmodCharacteristic N m j:=by
  constructor
  · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply]
  · simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Fin.sum_univ_two,zmodCharacteristic]
    ring
public def fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (N:ℕ):AddSubgroup (Fin 2 -> ZMod N) :=
  (LinearMap.ker (Matrix.mulVecLin ((M - 1).map (Int.castRingHom (ZMod N))))).toAddSubgroup
theorem mem_fixedCharacteristics_iff_mulVec (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (N:ℕ) (m:Fin 2 -> ZMod N) :
    m ∈ fixedCharacteristics M N <->
      Matrix.mulVec ((M - 1).map (Int.castRingHom (ZMod N))) m=0:=by
  simp only [fixedCharacteristics,Submodule.mem_toAddSubgroup,LinearMap.mem_ker,
    Matrix.mulVecLin_apply]
public def fixedCharacteristics_congrModulus (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) {N N':ℕ} (h:N=N') :
    fixedCharacteristics M N ≃+ fixedCharacteristics M N':=by
  cases h
  exact AddEquiv.refl _
theorem mulVec_row_eq_zero_iff_integral (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) (N:ℕ) [NeZero N]
    (m:Fin 2 -> ZMod N) (i:Fin 2) :
    Matrix.mulVec (A.map (Int.castRingHom (ZMod N))) m i=0 <->
      ∃ t:ℤ,∑ j,(A i j:ℚ)*zmodCharacteristic N m j=(t:ℚ):=by
  let a:ℤ:=A i 0*(m 0).val+A i 1*(m 1).val
  obtain ⟨hc,hq⟩:=mulVec_residue_lift A N m i
  rw [<- hc,<- hq]
  constructor
  · intro h
    change ((a:ℤ):ZMod N)=0 at h
    obtain ⟨t,ht⟩:=(exists_div_sub_div_eq_intCast_iff N a 0).mpr
      (by simpa only [Int.cast_zero] using h)
    exact ⟨t,by simpa only [Int.cast_zero,Nat.cast_zero,zero_div,sub_zero] using ht⟩
  · rintro ⟨t,ht⟩
    change ((a:ℤ):ZMod N)=0
    simpa only [Int.cast_zero] using (exists_div_sub_div_eq_intCast_iff N a 0).mp
      ⟨t,by simpa only [Int.cast_zero,Nat.cast_zero,zero_div,sub_zero] using ht⟩
theorem mem_fixedCharacteristics_iff (M:SL(2,ℤ)) (N:ℕ) [NeZero N] (m:Fin 2 -> ZMod N) :
    m ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N <-> M ∈ gammaSubgroup (zmodCharacteristic N m):=by
  rw [mem_fixedCharacteristics_iff_mulVec]
  constructor
  · intro h i
    have hi:=congrFun h i
    obtain ⟨t,ht⟩ :=
      (mulVec_row_eq_zero_iff_integral ((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) N m i).mp hi
    refine ⟨t,?_⟩
    simpa [Matrix.sub_apply,Matrix.one_apply] using ht
  · intro h
    funext i
    obtain ⟨t,ht⟩:=h i
    apply (mulVec_row_eq_zero_iff_integral ((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) N m i).mpr
    exact ⟨t,by simpa [Matrix.sub_apply,Matrix.one_apply] using ht⟩
public noncomputable instance fixedCharacteristics.instFintype (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (N:ℕ) [NeZero N] :
    Fintype (fixedCharacteristics M N) :=
  Fintype.ofFinite _
public def fixedGaussian (M:SL(2,ℤ)) (N:ℕ) (x:Fin 2 -> ZMod N):ℂ :=
  thetaCharacter (zmodCharacteristic N x) M
public def fixedBicharacter (M:SL(2,ℤ)) (N:ℕ) (x y:Fin 2 -> ZMod N):ℂ :=
  thetaBicharacter (zmodCharacteristic N x) (zmodCharacteristic N y) M
theorem fixedGaussian_ne_zero (M:SL(2,ℤ)) (N:ℕ) (x:Fin 2 -> ZMod N) :
    fixedGaussian M N x ≠ 0 :=
  thetaCharacter_ne_zero _ _
theorem fixedCharacteristics_lift_add (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x y:Fin 2 -> ZMod N}
    (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hy:y ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    M ∈ gammaSubgroup (zmodCharacteristic N x+zmodCharacteristic N y) /\
      IsIntegralIndex (zmodCharacteristic N (x+y) -
        (zmodCharacteristic N x+zmodCharacteristic N y)):=by
  have ht:=(mem_fixedCharacteristics_iff M N _).mp (AddSubgroup.add_mem _ hx hy)
  have he:=isIntegralIndex_zmodCharacteristic_add_sub N x y
  have hrev:IsIntegralIndex
      (zmodCharacteristic N x+zmodCharacteristic N y - zmodCharacteristic N (x+y)):=by
    simpa only [neg_sub] using (isIntegralIndex_neg_iff _).mpr he
  exact ⟨mem_gammaSubgroup_of_isIntegralIndex_sub hrev ht,he⟩
theorem fixedGaussian_add (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x y:Fin 2 -> ZMod N}
    (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hy:y ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedGaussian M N (x+y) =
      fixedGaussian M N x*fixedGaussian M N y*fixedBicharacter M N x y:=by
  let r:=zmodCharacteristic N x
  let s:=zmodCharacteristic N y
  let t:=zmodCharacteristic N (x+y)
  obtain ⟨hrs,he⟩:=fixedCharacteristics_lift_add M N hx hy
  have hindex:(r+s)+(t - (r+s))=t:=by abel
  have hperiod:=thetaCharacter_add_of_isIntegralIndex M hrs he
  rw [hindex] at hperiod
  change thetaCharacter t _=thetaCharacter r _*thetaCharacter s _ *
    thetaBicharacter r s _
  rw [hperiod]
  simp only [thetaBicharacter]
  exact (mul_div_cancel₀ _
    (mul_ne_zero (thetaCharacter_ne_zero _ _) (thetaCharacter_ne_zero _ _))).symm
theorem fixedGaussian_neg (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x:Fin 2 -> ZMod N} (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedGaussian M N (-x)=fixedGaussian M N x:=by
  let r:=zmodCharacteristic N x
  let s:=zmodCharacteristic N (-x)
  have hr:M ∈ gammaSubgroup r:=(mem_fixedCharacteristics_iff M N x).mp hx
  have he:IsIntegralIndex (s+r):=isIntegralIndex_zmodCharacteristic_neg_add N x
  have he':IsIntegralIndex (s - -r):=by simpa only [sub_neg_eq_add] using he
  have hindex:-r+(s - -r)=s:=by abel
  change thetaCharacter s _=thetaCharacter r _
  rw [<- hindex,thetaCharacter_add_of_isIntegralIndex M (neg_mem_gammaSubgroup hr) he',
    thetaCharacter_neg M hr]
theorem fixedBicharacter_comm (M:SL(2,ℤ)) (N:ℕ)
    (x y:Fin 2 -> ZMod N) :
    fixedBicharacter M N x y=fixedBicharacter M N y x :=
  thetaBicharacter_comm _ _ _
@[simp]
theorem fixedBicharacter_zero_left (M:SL(2,ℤ)) (N:ℕ)
    (y:Fin 2 -> ZMod N):fixedBicharacter M N 0 y=1:=by
  simp only [fixedBicharacter,zmodCharacteristic_zero]
  exact thetaBicharacter_zero_left _ M
theorem fixedBicharacter_add_left (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x x' y:Fin 2 -> ZMod N}
    (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hx':x' ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hy:y ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedBicharacter M N (x+x') y =
      fixedBicharacter M N x y*fixedBicharacter M N x' y:=by
  let r:=zmodCharacteristic N x
  let r':=zmodCharacteristic N x'
  let s:=zmodCharacteristic N y
  let t:=zmodCharacteristic N (x+x')
  have hr:M ∈ gammaSubgroup r:=(mem_fixedCharacteristics_iff M N _).mp hx
  have hr':M ∈ gammaSubgroup r':=(mem_fixedCharacteristics_iff M N _).mp hx'
  have hs:M ∈ gammaSubgroup s:=(mem_fixedCharacteristics_iff M N _).mp hy
  obtain ⟨hrr',he⟩:=fixedCharacteristics_lift_add M N hx hx'
  have hindex:(r+r')+(t - (r+r'))=t:=by abel
  have hperiod:=thetaBicharacter_add_of_isIntegralIndex_left M hrr' hs he
  rw [hindex] at hperiod
  change thetaBicharacter t s _=thetaBicharacter r s _*thetaBicharacter r' s _
  rw [hperiod]
  exact thetaBicharacter_add_left M hr hr' hs
theorem fixedBicharacter_add_right (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x u v:Fin 2 -> ZMod N}
    (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hu:u ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hv:v ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedBicharacter M N x (u+v) =
      fixedBicharacter M N x u*fixedBicharacter M N x v:=by
  rw [fixedBicharacter_comm M N x (u+v),
    fixedBicharacter_add_left M N hu hv hx,
    fixedBicharacter_comm M N u x,fixedBicharacter_comm M N v x]
public def residueMulVec (R:SL(2,ℤ)) (N:ℕ) (x:Fin 2 -> ZMod N):Fin 2 -> ZMod N :=
  ((R:Matrix (Fin (2)) (Fin (2)) (ℤ)).map (Int.castRingHom (ZMod N))).mulVec x
theorem residueMulVec_add (R:SL(2,ℤ)) (N:ℕ) (x y:Fin 2 -> ZMod N) :
    residueMulVec R N (x+y)=residueMulVec R N x+residueMulVec R N y :=
  Matrix.mulVec_add _ x y
theorem residueMulVec_mul (R S:SL(2,ℤ)) (N:ℕ) (x:Fin 2 -> ZMod N) :
    residueMulVec (R*S) N x=residueMulVec R N (residueMulVec S N x):=by
  unfold residueMulVec
  rw [Matrix.SpecialLinearGroup.coe_mul]
  have hmap:(((R:Matrix (Fin (2)) (Fin (2)) (ℤ))*(S:Matrix (Fin (2)) (Fin (2)) (ℤ))).map
      (Int.castRingHom (ZMod N))) =
        (R:Matrix (Fin (2)) (Fin (2)) (ℤ)).map (Int.castRingHom (ZMod N)) *
          (S:Matrix (Fin (2)) (Fin (2)) (ℤ)).map (Int.castRingHom (ZMod N)):=by
    exact Matrix.map_mul
  rw [hmap]
  exact (Matrix.mulVec_mulVec x _ _).symm
theorem residueMulVec_mem_fixedCharacteristics_conj (R M:SL(2,ℤ)) (N:ℕ)
    {x:Fin 2 -> ZMod N} (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    residueMulVec R N x ∈ fixedCharacteristics ((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) N:=by
  let f:=Int.castRingHom (ZMod N)
  have hRM:(R*M*R⁻¹)*R=R*M:=by simp [mul_assoc]
  have hcoe:((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ))*(R:Matrix (Fin (2)) (Fin (2)) (ℤ)) =
      (R:Matrix (Fin (2)) (Fin (2)) (ℤ))*(M:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
    exact congrArg (fun A:SL(2,ℤ) => (A:Matrix (Fin (2)) (Fin (2)) (ℤ))) hRM
  have hmatrixInt :
      ((((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1)*(R:Matrix (Fin (2)) (Fin (2)) (ℤ))) =
        (R:Matrix (Fin (2)) (Fin (2)) (ℤ))*((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1):=by
    simp only [sub_mul,mul_sub,one_mul,mul_one,hcoe]
  have hmatrix :
      (((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).map f*(R:Matrix (Fin (2)) (Fin (2)) (ℤ)).map f =
        (R:Matrix (Fin (2)) (Fin (2)) (ℤ)).map f*((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).map f:=by
    simpa only [Matrix.map_mul] using
      congrArg (fun A:Matrix (Fin (2)) (Fin (2)) (ℤ) => A.map f) hmatrixInt
  rw [mem_fixedCharacteristics_iff_mulVec] at hx ⊢
  change ((((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).map f).mulVec
    (((R:Matrix (Fin (2)) (Fin (2)) (ℤ)).map f).mulVec x)=0
  rw [Matrix.mulVec_mulVec,hmatrix,<- Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
public def fixedCharacteristics_conjAddEquiv (M R:SL(2,ℤ)) (N:ℕ) :
    fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N ≃+
      fixedCharacteristics ((R*M*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) N where
  toFun x:=⟨residueMulVec R N x,
    residueMulVec_mem_fixedCharacteristics_conj R M N x.property⟩
  invFun y:=⟨residueMulVec R⁻¹ N y,by
    have hy:=residueMulVec_mem_fixedCharacteristics_conj R⁻¹ (R*M*R⁻¹) N y.property
    have hc:R⁻¹*(R*M*R⁻¹)*(R⁻¹)⁻¹=M:=by group
    simpa only [hc] using hy⟩
  left_inv x:=by
    apply Subtype.ext
    change residueMulVec R⁻¹ N (residueMulVec R N x)=x
    rw [<- residueMulVec_mul,inv_mul_cancel]
    simp [residueMulVec]
  right_inv y:=by
    apply Subtype.ext
    change residueMulVec R N (residueMulVec R⁻¹ N y)=y
    rw [<- residueMulVec_mul,mul_inv_cancel]
    simp [residueMulVec]
  map_add' x y:=by
    apply Subtype.ext
    exact residueMulVec_add R N x y
public def latticeCharacteristic (M:SL(2,ℤ)) (N:ℕ) (k:Fin 2 -> ℤ):Fin 2 -> ZMod N :=
  fun i => (((-((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).adjugate).mulVec k) i:ZMod N)
theorem latticeCharacteristic_mem (M:SL(2,ℤ)) (N:ℕ) (k:Fin 2 -> ℤ)
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) :
    latticeCharacteristic M N k ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N:=by
  let A:Matrix (Fin (2)) (Fin (2)) (ℤ):=(M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1
  have hA:A*(-A.adjugate)=(N:ℤ) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
    rw [mul_neg,Matrix.mul_adjugate,hdet]
    simp
  have hvec:A.mulVec ((-A.adjugate).mulVec k)=(N:ℤ) • k:=by
    rw [Matrix.mulVec_mulVec,hA,Matrix.smul_mulVec,Matrix.one_mulVec]
  rw [mem_fixedCharacteristics_iff_mulVec]
  funext i
  change ((A.map (Int.castRingHom (ZMod N))).mulVec
    (fun j => (((-A.adjugate).mulVec k) j:ZMod N))) i=0
  calc
    _=((Int.castRingHom (ZMod N)) (A.mulVec ((-A.adjugate).mulVec k) i)):=by
      simpa only [Function.comp_def,Int.coe_castRingHom] using
        (RingHom.map_mulVec (Int.castRingHom (ZMod N)) A ((-A.adjugate).mulVec k) i).symm
    _=0:=by rw [hvec];simp [Pi.smul_apply]
theorem thetaBicharacter_div_natCast (M:SL(2,ℤ)) (d:ℕ) [NeZero d]
    {r:Fin 2 -> ℚ} {k:Fin 2 -> ℤ}
    (hk:∀ i,ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r i - r i=(k i:ℚ))
    (p:Fin 2 -> ℤ)
    (hp:M ∈ gammaSubgroup (fun i => (p i:ℚ) / d)) :
    thetaBicharacter r (fun i => (p i:ℚ) / d) M =
      Complex.exp (2*Real.pi*Complex.I *
        ((((p 1*k 0 - p 0*k 1:ℤ):ℚ) / d:ℚ):ℂ)):=by
  have hk₁:((M 0 0:ℚ) - 1)*r 0+(M 0 1:ℚ)*r 1=(k 0:ℚ):=by
    have h:=hk 0
    simp [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h ⊢
    linear_combination h
  have hk₂:(M 1 0:ℚ)*r 0+((M 1 1:ℚ) - 1)*r 1=(k 1:ℚ):=by
    have h:=hk 1
    simp [ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h ⊢
    linear_combination h
  rw [thetaBicharacter_eq_exp M hk₁ hk₂ hp]
  congr 1
  push_cast
  ring
end SIC
end
end
section -- SICs.SL2Z.CharacteristicDuality
noncomputable section
open scoped MatrixGroups
namespace SIC
public def latticeCharacteristicLift (M:SL(2,ℤ)) (N:ℕ) (k:Fin 2 -> ℤ):Fin 2 -> ℚ :=
  fun i => (((-((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).adjugate).mulVec k) i:ℚ) / N
theorem ratVecAction_latticeCharacteristicLift_sub (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) (k:Fin 2 -> ℤ) :
    ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (latticeCharacteristicLift M N k) -
      latticeCharacteristicLift M N k=fun i => (k i:ℚ):=by
  have hn:(N:ℚ) ≠ 0:=by exact_mod_cast (NeZero.ne N)
  rw [Matrix.det_fin_two] at hdet
  have hdetQ :
      (((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) 0 0:ℚ)*(((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) 1 1:ℚ) -
        (((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) 0 1:ℚ)*(((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1) 1 0:ℚ) =
          -(N:ℚ):=by exact_mod_cast hdet
  simp [Matrix.sub_apply] at hdetQ
  funext i
  fin_cases i <;>
    simp [ratVecAction,latticeCharacteristicLift,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,Matrix.adjugate_fin_two] <;>
    field_simp
  · linear_combination -(k 0:ℚ)*hdetQ
  · linear_combination -(k 1:ℚ)*hdetQ
theorem isIntegralIndex_latticeCharacteristic_sub_lift
    (M:SL(2,ℤ)) (N:ℕ) [NeZero N] (k:Fin 2 -> ℤ) :
    IsIntegralIndex (zmodCharacteristic N (latticeCharacteristic M N k) -
      latticeCharacteristicLift M N k):=by
  change IsIntegralIndex
    (zmodCharacteristic N (fun i =>
      (((-((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).adjugate).mulVec k) i:ZMod N)) -
        fun i => (((-((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).adjugate).mulVec k) i:ℚ) / N)
  exact isIntegralIndex_zmodCharacteristic_intCast_sub N
    ((-((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).adjugate).mulVec k)
theorem latticeCharacteristicLift_eq_of_action (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) {r:Fin 2 -> ℚ}
    {k:Fin 2 -> ℤ}
    (hk:ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) r - r=fun i => (k i:ℚ)) :
    latticeCharacteristicLift M N k=r:=by
  let A:=(((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).map (Int.castRingHom ℚ))
  have hA:A.det ≠ 0:=by
    dsimp only [A]
    have hmap:(((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).map (Int.castRingHom ℚ)).det =
        ((((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det:ℤ):ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) ((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1)).symm
    rw [hmap,hdet]
    have hnQ:(N:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact neg_ne_zero.mpr hnQ
  apply Matrix.mulVec_injective_of_det_ne_zero hA
  have hAeq:A=(M:Matrix (Fin (2)) (Fin (2)) (ℤ)).map (Int.castRingHom ℚ) - 1:=by
    ext i j
    simp [A,Matrix.sub_apply,Matrix.one_apply]
  rw [hAeq]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec]
  simpa only [ratVecAction,Int.coe_castRingHom] using
    (ratVecAction_latticeCharacteristicLift_sub M N hdet k).trans hk.symm
theorem exists_latticeCharacteristic_eq (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ))
    {x:Fin 2 -> ZMod N} (hx:x ∈ fixedCharacteristics M N) :
    ∃ k:Fin 2 -> ℤ,latticeCharacteristic M N k=x:=by
  have hgamma:=(mem_fixedCharacteristics_iff M N x).mp hx
  choose k hk using ratVecAction_sub_intVec_of_mem_gammaSubgroup hgamma
  have hk':ratVecAction (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (zmodCharacteristic N x) -
      zmodCharacteristic N x=fun i => (k i:ℚ):=by
    funext i
    exact hk i
  refine ⟨k,eq_of_isIntegralIndex_zmodCharacteristic_sub N ?_⟩
  have hint:=isIntegralIndex_latticeCharacteristic_sub_lift M N k
  rw [latticeCharacteristicLift_eq_of_action M N hdet hk'] at hint
  exact hint
theorem fixedBicharacter_latticeCharacteristic_left (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) (k:Fin 2 -> ℤ)
    {x:Fin 2 -> ZMod N} (hx:x ∈ fixedCharacteristics M N) :
    fixedBicharacter M N (latticeCharacteristic M N k) x =
      Complex.exp (2*Real.pi*Complex.I *
        (((k 0:ℚ)*zmodCharacteristic N x 1 -
          (k 1:ℚ)*zmodCharacteristic N x 0:ℚ):ℂ)):=by
  let r:=latticeCharacteristicLift M N k
  let s:=zmodCharacteristic N x
  have ha:=ratVecAction_latticeCharacteristicLift_sub M N hdet k
  have hr:M ∈ gammaSubgroup r:=mem_gammaSubgroup_of_isIntegralIndex (by
    rw [ha]
    intro i
    exact ⟨k i,rfl⟩)
  have hs:M ∈ gammaSubgroup s:=(mem_fixedCharacteristics_iff M N x).mp hx
  have he:=isIntegralIndex_latticeCharacteristic_sub_lift M N k
  have hp:=thetaBicharacter_add_of_isIntegralIndex_left M hr hs he
  rw [show r+(zmodCharacteristic N (latticeCharacteristic M N k) - r) =
    zmodCharacteristic N (latticeCharacteristic M N k) by abel] at hp
  unfold fixedBicharacter
  rw [hp]
  let p:Fin 2 -> ℤ:=fun i => (x i).val
  have hs_eq:zmodCharacteristic N x=fun i => (p i:ℚ) / N:=by
    ext i
    simp [p,zmodCharacteristic]
  have hdiv:=thetaBicharacter_div_natCast M N
    (fun i => congrFun ha i) p (hs_eq ▸ hs)
  dsimp only [r,s]
  rw [hs_eq,hdiv]
  congr 1
  push_cast
  simp only [p]
  ring
theorem fixedBicharacter_eq_one_forall_iff (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ))
    {x:Fin 2 -> ZMod N} (hx:x ∈ fixedCharacteristics M N) :
    (∀ y:fixedCharacteristics M N,fixedBicharacter M N y x=1) <-> x=0:=by
  constructor
  · intro h
    have h0:=h ⟨latticeCharacteristic M N ![0,-1],
      latticeCharacteristic_mem M N ![0,-1] hdet⟩
    have h1:=h ⟨latticeCharacteristic M N ![1,0],
      latticeCharacteristic_mem M N ![1,0] hdet⟩
    rw [fixedBicharacter_latticeCharacteristic_left M N hdet ![0,-1] hx] at h0
    rw [fixedBicharacter_latticeCharacteristic_left M N hdet ![1,0] hx] at h1
    have h0':Complex.exp (2*Real.pi*Complex.I *
        ((zmodCharacteristic N x 0:ℚ):ℂ))=1:=by simpa using h0
    have h1':Complex.exp (2*Real.pi*Complex.I *
        ((zmodCharacteristic N x 1:ℚ):ℂ))=1:=by simpa using h1
    obtain ⟨n0,hn0⟩:=(exp_two_pi_I_ratCast_eq_one_iff _).mp h0'
    obtain ⟨n1,hn1⟩:=(exp_two_pi_I_ratCast_eq_one_iff _).mp h1'
    apply (isIntegralIndex_zmodCharacteristic_iff N x).mp
    intro i
    fin_cases i
    · exact ⟨n0,hn0⟩
    · exact ⟨n1,hn1⟩
  · rintro rfl y
    rw [fixedBicharacter_comm]
    exact fixedBicharacter_zero_left M N y
public def latticeCharacteristicHom (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) :
    (Fin 2 -> ℤ) →+ fixedCharacteristics M N where
  toFun k:=⟨latticeCharacteristic M N k,latticeCharacteristic_mem M N k hdet⟩
  map_zero':=by
    apply Subtype.ext
    funext i
    simp [latticeCharacteristic]
  map_add' k l:=by
    apply Subtype.ext
    funext i
    simp [latticeCharacteristic,Matrix.mulVec_add]
theorem latticeCharacteristicHom_ker (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) :
    (latticeCharacteristicHom M N hdet).ker =
      (Matrix.toLin' ((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1)).range.toAddSubgroup:=by
  let A:Matrix (Fin (2)) (Fin (2)) (ℤ):=(M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1
  have hn:(N:ℤ) ≠ 0:=by exact_mod_cast (NeZero.ne N)
  have hmul:A*(-A.adjugate)=(N:ℤ) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
    rw [mul_neg,Matrix.mul_adjugate,hdet]
    simp
  have hmul':(-A.adjugate)*A=(N:ℤ) • (1:Matrix (Fin (2)) (Fin (2)) (ℤ)):=by
    rw [neg_mul,Matrix.adjugate_mul,hdet]
    simp
  ext k
  simp only [AddMonoidHom.mem_ker,Submodule.mem_toAddSubgroup,LinearMap.mem_range,
    Subtype.ext_iff,Matrix.toLin'_apply]
  change latticeCharacteristic M N k=0 <-> ∃ t:Fin 2 -> ℤ,A.mulVec t=k
  constructor
  · intro hk
    have hk':∀ i,(((-A.adjugate).mulVec k) i:ZMod N)=0:=by
      intro i
      simpa [latticeCharacteristic,A] using congrFun hk i
    have hdiv:∀ i,∃ t:ℤ,((-A.adjugate).mulVec k) i=(N:ℤ)*t:=by
      intro i
      obtain ⟨t,ht⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (hk' i)
      exact ⟨t,by simpa [mul_comm] using ht⟩
    choose t ht using hdiv
    refine ⟨t,?_⟩
    have hv:(-A.adjugate).mulVec k=(N:ℤ) • t:=by
      funext i
      simpa [Pi.smul_apply] using ht i
    have haction:A.mulVec ((-A.adjugate).mulVec k)=(N:ℤ) • k:=by
      rw [Matrix.mulVec_mulVec,hmul,Matrix.smul_mulVec,Matrix.one_mulVec]
    have hscaled:(N:ℤ) • A.mulVec t=(N:ℤ) • k:=by
      calc
        (N:ℤ) • A.mulVec t=A.mulVec ((N:ℤ) • t) :=
          (Matrix.mulVec_smul A (N:ℤ) t).symm
        _=A.mulVec ((-A.adjugate).mulVec k):=by rw [hv]
        _=(N:ℤ) • k:=haction
    funext i
    exact mul_left_cancel₀ hn (by simpa [Pi.smul_apply] using congrFun hscaled i)
  · rintro ⟨t,rfl⟩
    have haction:(-A.adjugate).mulVec (A.mulVec t)=(N:ℤ) • t:=by
      rw [Matrix.mulVec_mulVec,hmul',Matrix.smul_mulVec,Matrix.one_mulVec]
    change (fun i => (((-A.adjugate).mulVec (A.mulVec t)) i:ZMod N))=0
    rw [haction]
    funext i
    simp [Pi.smul_apply]
theorem card_fixedCharacteristics (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) :
    Fintype.card (fixedCharacteristics M N)=N:=by
  let A:Matrix (Fin (2)) (Fin (2)) (ℤ):=(M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1
  have hA:A.det ≠ 0:=by
    rw [hdet]
    exact neg_ne_zero.mpr (by exact_mod_cast (NeZero.ne N))
  have hcols:LinearIndependent ℤ A.col :=
    Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_det_ne_zero hA)
  let B:Submodule ℤ (Fin 2 -> ℤ):=Submodule.span ℤ (Set.range A.col)
  let bB:Module.Basis (Fin 2) ℤ B:=Module.Basis.span hcols
  have hbdet:(Pi.basisFun ℤ (Fin 2)).det (fun i => (bB i:Fin 2 -> ℤ))=A.det:=by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply,Pi.basisFun_repr]
    simp [bB,B]
  have hsurj:Function.Surjective (latticeCharacteristicHom M N hdet):=by
    intro x
    obtain ⟨k,hk⟩:=exists_latticeCharacteristic_eq M N hdet x.property
    exact ⟨k,Subtype.ext hk⟩
  calc
    Fintype.card (fixedCharacteristics M N)=Nat.card (fixedCharacteristics M N) :=
      Nat.card_eq_fintype_card.symm
    _=Nat.card (latticeCharacteristicHom M N hdet).range:=by
      rw [(AddMonoidHom.range_eq_top).mpr hsurj,AddSubgroup.card_top]
    _=(latticeCharacteristicHom M N hdet).ker.index :=
      (AddSubgroup.index_ker _).symm
    _=((Matrix.toLin' A).range.toAddSubgroup).index:=by
      rw [latticeCharacteristicHom_ker]
    _=B.toAddSubgroup.index:=by rw [Matrix.range_toLin' A]
    _=((Pi.basisFun ℤ (Fin 2)).det (fun i => (bB i:Fin 2 -> ℤ))).natAbs :=
      AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 2)) B.toAddSubgroup bB
    _=N:=by rw [hbdet,hdet,Int.natAbs_neg,Int.natAbs_natCast]
end SIC
end
end
section -- SICs.Dilogarithm.Group
noncomputable section
open scoped MatrixGroups
namespace SIC
public structure IsAttractiveFixedPoint (A:SL(2,ℤ)) (τ:ℝ):Prop where
  irrational:Irrational τ
  flt_eq:flt (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ
  one_lt_fltDenominator:1 < fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
  lowerLeft_pos:0 < (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0
namespace IsAttractiveFixedPoint
variable {A:SL(2,ℤ)} {τ:ℝ}
theorem fltDenominator_pos (h:IsAttractiveFixedPoint A τ) :
    0 < fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ :=
  zero_lt_one.trans h.one_lt_fltDenominator
theorem fltDenominator_sq (h:IsAttractiveFixedPoint A τ) :
    fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ^ 2 -
      ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ)*fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+1 =
        0:=by
  have hquad:=quadratic_of_flt_eq_self h.fltDenominator_pos.ne' h.flt_eq
  have hdetZ:(A:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdetZ
  have hdet:(A 0 0:ℝ)*A 1 1 - (A 0 1:ℝ)*A 1 0=1:=by
    exact_mod_cast hdetZ
  unfold fltDenominator
  linear_combination (A 1 0:ℝ)*hquad - hdet
theorem trace_eq (h:IsAttractiveFixedPoint A τ) :
    ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ) =
      fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+(fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)⁻¹:=by
  have hne:=h.fltDenominator_pos.ne'
  have hinv:=mul_inv_cancel₀ hne
  have hroot:=h.fltDenominator_sq
  apply (mul_right_cancel₀ hne)
  nlinarith
theorem two_lt_trace (h:IsAttractiveFixedPoint A τ) :
    2 < (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:=by
  let ε:=fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
  have hε:1 < ε:=h.one_lt_fltDenominator
  have hεpos:0 < ε:=zero_lt_one.trans hε
  have hεsq:0 < (ε - 1) ^ 2:=sq_pos_of_pos (sub_pos.mpr hε)
  have hεeq:ε+ε⁻¹ - 2=(ε - 1) ^ 2 / ε:=by
    field_simp
    ring
  have hreal:(2:ℝ) < ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ):=by
    rw [h.trace_eq,<- sub_pos,hεeq]
    exact div_pos hεsq hεpos
  exact_mod_cast hreal
end IsAttractiveFixedPoint
public def finiteDilogOrder (A:SL(2,ℤ)):ℕ :=
  ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1 - 2).toNat
theorem finiteDilogOrder_conj (A R:SL(2,ℤ)) :
    finiteDilogOrder (R*A*R⁻¹)=finiteDilogOrder A:=by
  have htr:((R*A*R⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)).trace =
      (A:Matrix (Fin (2)) (Fin (2)) (ℤ)).trace:=by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc,<- Matrix.SpecialLinearGroup.coe_mul,
      <- Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel]
    simp
  unfold finiteDilogOrder
  congr 1
  simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_two] using htr
theorem finiteDilogOrder_pos {A:SL(2,ℤ)} {τ:ℝ} (h:IsAttractiveFixedPoint A τ) :
    0 < finiteDilogOrder A:=by
  have htrace:=h.two_lt_trace
  unfold finiteDilogOrder
  omega
theorem finiteDilogOrder_neZero {A:SL(2,ℤ)} {τ:ℝ} (h:IsAttractiveFixedPoint A τ) :
    NeZero (finiteDilogOrder A) :=
  ⟨(finiteDilogOrder_pos h).ne'⟩
theorem cast_finiteDilogOrder {A:SL(2,ℤ)} {τ:ℝ} (h:IsAttractiveFixedPoint A τ) :
    (finiteDilogOrder A:ℤ)=(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(A:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1 - 2:=by
  have htrace:=h.two_lt_trace
  change ((A 0 0+A 1 1 - 2:ℤ).toNat:ℤ)=A 0 0+A 1 1 - 2
  exact Int.toNat_of_nonneg (by omega:0 <= A 0 0+A 1 1 - 2)
theorem det_sub_one_eq_neg_finiteDilogOrder {A:SL(2,ℤ)} {τ:ℝ}
    (h:IsAttractiveFixedPoint A τ) :
    ((A:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(finiteDilogOrder A:ℤ):=by
  have hdet:(A:Matrix (Fin (2)) (Fin (2)) (ℤ)).det=1:=Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply,Matrix.one_apply]
  norm_num
  rw [cast_finiteDilogOrder h]
  nlinarith
public abbrev finiteDilogGroup (A:SL(2,ℤ)):AddSubgroup (Fin 2 -> ZMod (finiteDilogOrder A)) :=
  fixedCharacteristics (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) (finiteDilogOrder A)
public def finiteDilogGroup_conjAddEquiv (A R:SL(2,ℤ)) :
    finiteDilogGroup A ≃+ finiteDilogGroup (R*A*R⁻¹) :=
  (fixedCharacteristics_conjAddEquiv A R (finiteDilogOrder A)).trans
    (fixedCharacteristics_congrModulus _ (finiteDilogOrder_conj A R).symm)
theorem mem_finiteDilogGroup_iff {A:SL(2,ℤ)} {τ:ℝ} (h:IsAttractiveFixedPoint A τ)
    (x:Fin 2 -> ZMod (finiteDilogOrder A)) :
    x ∈ finiteDilogGroup A <->
      A ∈ gammaSubgroup (zmodCharacteristic (finiteDilogOrder A) x):=by
  have:NeZero (finiteDilogOrder A):=finiteDilogOrder_neZero h
  exact mem_fixedCharacteristics_iff A (finiteDilogOrder A) x
theorem fixedBicharacter_eq_gaussian_div (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    {x y:Fin 2 -> ZMod N}
    (hx:x ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hy:y ∈ fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedGaussian M N (x+y) / (fixedGaussian M N x*fixedGaussian M N y) =
      fixedBicharacter M N x y:=by
  rw [fixedGaussian_add M N hx hy]
  exact mul_div_cancel_left₀ _
    (mul_ne_zero (fixedGaussian_ne_zero M N x) (fixedGaussian_ne_zero M N y))
theorem fixedBicharacter_add_right_div (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (x y z:fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    fixedGaussian M N (x+(y+z)) / (fixedGaussian M N x*fixedGaussian M N (y+z)) =
      fixedGaussian M N (x+y) / (fixedGaussian M N x*fixedGaussian M N y) *
        (fixedGaussian M N (x+z) / (fixedGaussian M N x*fixedGaussian M N z)):=by
  rw [fixedBicharacter_eq_gaussian_div M N x.property
      (AddSubgroup.add_mem _ y.property z.property),
    fixedBicharacter_eq_gaussian_div M N x.property y.property,
    fixedBicharacter_eq_gaussian_div M N x.property z.property]
  exact fixedBicharacter_add_right M N x.property y.property z.property
theorem fixedBicharacter_nondegenerate_div (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ))
    (x:fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N)
    (hx:∀ y:fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N,
      fixedGaussian M N (x+y) / (fixedGaussian M N x*fixedGaussian M N y)=1) :
    x=0:=by
  apply Subtype.ext
  apply (fixedBicharacter_eq_one_forall_iff M N hdet x.property).mp
  intro y
  rw [fixedBicharacter_comm]
  exact (fixedBicharacter_eq_gaussian_div M N x.property y.property).symm.trans (hx y)
public def fixedMetricGroup (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) :
    MetricGroup (fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) ℂ where
  gaussian x:=fixedGaussian M N x
  gaussian_ne_zero x:=fixedGaussian_ne_zero M N x
  gaussian_neg x:=fixedGaussian_neg M N x.property
  bichar_add_right' x y z:=fixedBicharacter_add_right_div M N x y z
  nondegenerate x hx:=fixedBicharacter_nondegenerate_div M N hdet x hx
  sqrtCard:=(Real.sqrt N:ℂ)
  sqrtCard_sq:=by
    rw [<- Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg N),card_fixedCharacteristics M N hdet]
    norm_cast
  sqrtCard_ne_zero:=by
    exact_mod_cast (Real.sqrt_ne_zero').mpr (Nat.cast_pos.mpr (NeZero.pos N))
@[simp]
theorem fixedMetricGroup_gaussian (M:SL(2,ℤ)) (N:ℕ) [NeZero N]
    (hdet:((M:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1).det=-(N:ℤ)) (x:fixedCharacteristics (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) N) :
    (fixedMetricGroup M N hdet).gaussian x=fixedGaussian M N x :=
  rfl
end SIC
end
end
section -- SICs.SL2Z.RademacherConjugation
noncomputable section
open scoped MatrixGroups
namespace SIC
end SIC
end
end


-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.H2.R1.lean ===
section -- SICs.Dilogarithm.Values
noncomputable section
open scoped MatrixGroups
namespace SIC
open scoped Classical in
public def finiteDilogValue (A:SL(2,ℤ)) (τ:ℝ) (r:Fin 2 -> ℚ):ℂ :=
  if IsIntegralIndex r then ((Real.sqrt (fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ):ℝ):ℂ)
  else etaMultiplier A / sfModularCocycleReal' r A τ
open scoped Classical in
public def finiteDilogValueMinus (A:SL(2,ℤ)) (τ:ℝ) (r:Fin 2 -> ℚ):ℂ :=
  if IsIntegralIndex r then (((Real.sqrt (fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))⁻¹:ℝ):ℂ)
  else etaMultiplier A / sfModularCocycleReal' r A τ
variable {A:SL(2,ℤ)} {τ:ℝ}
public def finiteDilogE (A:SL(2,ℤ)) (τ:ℝ) (x:Fin 2 -> ZMod (finiteDilogOrder A)):ℂ :=
  finiteDilogValue A τ (zmodCharacteristic (finiteDilogOrder A) x)
public def finiteDilogEMinus (A:SL(2,ℤ)) (τ:ℝ) (x:Fin 2 -> ZMod (finiteDilogOrder A)):ℂ :=
  finiteDilogValueMinus A τ (zmodCharacteristic (finiteDilogOrder A) x)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Group
noncomputable section
open scoped MatrixGroups
namespace SIC
public abbrev principalDilogGroup (d:ℕ):AddSubgroup (Fin 2 -> ZMod (principalDilogOrder d)) :=
  fixedCharacteristics (principalA d) (principalDilogOrder d)
public def principalDilogTorsion (d:ℕ) (p:IntPhaseSpace):Fin 2 -> ZMod (principalDilogOrder d) :=
  fun i => ((d*(d - 3):ℕ):ZMod (principalDilogOrder d))*(p i:ZMod (principalDilogOrder d))
public def principalDilogTorsionMod (d:ℕ) [NeZero d] (c:PhaseSpaceMod d) :
    Fin 2 -> ZMod (principalDilogOrder d) :=
  principalDilogTorsion d ((canonicalPhaseSpaceTransversal d).repr c)
public def principalDilogGenerator (d:ℕ):Fin 2 -> ZMod (principalDilogOrder d) :=
  fun _ => ((d ^ 2:ℕ):ZMod (principalDilogOrder d))
public abbrev principalDilogGaussian (d:ℕ) (x:Fin 2 -> ZMod (principalDilogOrder d)):ℂ :=
  fixedGaussian (principalA d) (principalDilogOrder d) x
public abbrev principalDilogBicharacter (d:ℕ) (x y:Fin 2 -> ZMod (principalDilogOrder d)):ℂ :=
  fixedBicharacter (principalA d) (principalDilogOrder d) x y
public abbrev principalDilogMetricGroup (d:ℕ) (hd:3 < d) [NeZero (principalDilogOrder d)] :
    MetricGroup (principalDilogGroup d) ℂ :=
  fixedMetricGroup (principalA d) (principalDilogOrder d) (det_principalA_sub_one d hd)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Values
noncomputable section
open scoped MatrixGroups
namespace SIC
open scoped Classical in
public def principalDilogValue (d:ℕ) (r:Fin 2 -> ℚ):ℂ :=
  if IsIntegralIndex r then ((Real.sqrt (principalJacobiFactor d):ℝ):ℂ)
  else etaMultiplier (principalA d) / sfModularCocycleReal' r (principalA d) (principalRoot d)
open scoped Classical in
public def principalDilogValueMinus (d:ℕ) (r:Fin 2 -> ℚ):ℂ :=
  if IsIntegralIndex r then (((Real.sqrt (principalJacobiFactor d))⁻¹:ℝ):ℂ)
  else etaMultiplier (principalA d) / sfModularCocycleReal' r (principalA d) (principalRoot d)
public def principalDilogE (d:ℕ) (x:Fin 2 -> ZMod (principalDilogOrder d)):ℂ :=
  principalDilogValue d (zmodCharacteristic (principalDilogOrder d) x)
public def principalDilogEMinus (d:ℕ) (x:Fin 2 -> ZMod (principalDilogOrder d)):ℂ :=
  principalDilogValueMinus d (zmodCharacteristic (principalDilogOrder d) x)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.GhostOverlap
noncomputable section
open scoped MatrixGroups
namespace SIC
public def principalDilogBridgePhase (d:ℕ) [NeZero d] (p:IntPhaseSpace):ℂ :=
  (-1:ℂ) ^ sfSignExp d p*displacementPhase d ^ (-(principalOneSICForm d).eval (p 0) (p 1))
end SIC
end
end
section -- SICs.Dilogarithm.FiniteQuantum
namespace SIC
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k:Type*} [Field k]
public structure FiniteQuantumDilog (M:MetricGroup G k) where
  toFun:G -> k
  reflection (x:G) :
    toFun x*toFun (-x)=(M.gaussian x)⁻¹+M.sqrtCard*toFun 0*(if x=0 then 1 else 0)
  product (x y:G) :
    M.sqrtCard⁻¹*∑ t,toFun t*M.gaussian t*toFun (x - t)*M.bichar t y =
      M.gaussian (x+y)*toFun (-x - y)*toFun x*toFun y -
        (Fintype.card G:k)*toFun 0*((if x=0 then 1 else 0)*(if y=0 then 1 else 0))
theorem reflection_sum (M:MetricGroup G k) (E:G -> k)
    (hrefl:∀ x,E x*E (-x)=(M.gaussian x)⁻¹ +
      M.sqrtCard*E 0*(if x=0 then 1 else 0)) :
    (∑ t,E t*M.gaussian t*E (-t)) =
      (Fintype.card G:k)+M.sqrtCard*E 0:=by
  have hsummand (t:G):E t*M.gaussian t*E (-t) =
      1+M.sqrtCard*E 0*(if t=0 then 1 else 0):=by
    calc
      _=M.gaussian t*(E t*E (-t)):=by ring
      _=M.gaussian t*((M.gaussian t)⁻¹ +
          M.sqrtCard*E 0*(if t=0 then 1 else 0)):=by rw [hrefl]
      _=_:=by
        by_cases ht:t=0
        · subst t
          simp [M.gaussian_zero]
        · simp [ht,M.gaussian_ne_zero t]
  simp_rw [hsummand]
  rw [Finset.sum_add_distrib]
  simp
namespace FiniteQuantumDilog
variable {M:MetricGroup G k}
public instance:CoeFun (FiniteQuantumDilog M) (fun _ => G -> k) :=
  ⟨toFun⟩
variable (E:FiniteQuantumDilog M)
theorem zero_sq:E 0 ^ 2=M.sqrtCard*E 0+1:=by
  simpa only [neg_zero,M.gaussian_zero,inv_one,ite_true,mul_one,pow_two,
    mul_comm (1:k) (M.sqrtCard*E 0),add_comm] using E.reflection 0
theorem mul_neg_of_ne_zero {x:G} (hx:x ≠ 0):E x*E (-x)=(M.gaussian x)⁻¹:=by
  simpa [hx] using E.reflection x
theorem ne_zero (x:G):E x ≠ 0:=by
  by_cases hx:x=0
  · subst x
    intro h
    have hsq:=E.zero_sq
    simp [h] at hsq
  · intro h
    have hr:=E.mul_neg_of_ne_zero hx
    rw [h,zero_mul] at hr
    exact (inv_ne_zero (M.gaussian_ne_zero x)) hr.symm
public def multiplier:k :=
  M.fourier E 0 / E 0
end FiniteQuantumDilog
omit [DecidableEq G] in
theorem fiveTerm_E_ne_zero (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹) (x:G):E x ≠ 0:=by
  intro h
  have hr:=hrefl x
  rw [h,zero_mul] at hr
  exact (inv_ne_zero (M.gaussian_ne_zero x)) hr.symm
omit [DecidableEq G] in
theorem fiveTerm_inv_Fm_neg (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹) (x:G) :
    (Fm (-x))⁻¹=M.gaussian x*E x:=by
  apply inv_eq_of_mul_eq_one_right
  calc
    Fm (-x)*(M.gaussian x*E x)=M.gaussian x*(E x*Fm (-x)):=by ring
    _=1:=by rw [hrefl,mul_inv_cancel₀ (M.gaussian_ne_zero x)]
theorem fiveTerm_ratio (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (hFm:∀ x,x ≠ 0 -> Fm x=E x) (x:G) :
    E x / Fm x=if x=0 then E 0 ^ 2 else 1:=by
  by_cases hx:x=0
  · subst x
    simp only [ite_true]
    have hi:=fiveTerm_inv_Fm_neg M hrefl (0:G)
    simp only [neg_zero,M.gaussian_zero,one_mul] at hi
    rw [div_eq_mul_inv,hi]
    ring
  · rw [if_neg hx,hFm x hx,div_self (fiveTerm_E_ne_zero M hrefl x)]
omit [DecidableEq G] in
theorem MetricGroup.fiveTerm_zero_right (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹) (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1) {u:G} (hu:u ≠ 0) :
    M.sqrtCard⁻¹*∑ x,M.bichar x u*(E x / Fm x)=E u / (Fm u*Fm 0):=by
  classical
  have hsum:(∑ x,M.bichar x u*(E x / Fm x))=E 0 ^ 2 - 1:=by
    calc
      _=∑ x:G,(M.bichar x u+if x=0 then E 0 ^ 2 - 1 else 0):=by
        apply Finset.sum_congr rfl
        intro x _
        rw [fiveTerm_ratio M hrefl hFm x]
        by_cases hx:x=0
        · subst x
          simp [M.bichar_zero_left]
        · simp [hx]
      _=(∑ x:G,M.bichar x u)+(E 0 ^ 2 - 1):=by
        rw [Finset.sum_add_distrib]
        simp
      _=_:=by
        have hchar:=M.sum_bichar u
        rw [if_neg hu] at hchar
        have hcomm:(∑ x:G,M.bichar x u)=∑ x:G,M.bichar u x:=by
          apply Finset.sum_congr rfl
          intro x _
          exact M.bichar_comm x u
        rw [hcomm,hchar]
        simp
  have hi:=fiveTerm_inv_Fm_neg M hrefl (0:G)
  simp only [neg_zero,M.gaussian_zero,one_mul] at hi
  calc
    _=E 0:=by
      rw [hsum,hzero]
      field_simp [M.sqrtCard_ne_zero]
      ring
    _=E u / (Fm u*Fm 0):=by
      rw [hFm u hu,div_mul_eq_div_mul_one_div,
        div_self (fiveTerm_E_ne_zero M hrefl u),one_mul]
      simpa only [one_div] using hi.symm
theorem fiveTerm_reflection (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1) (x:G) :
    E x*E (-x)=(M.gaussian x)⁻¹ +
      M.sqrtCard*E 0*(if x=0 then 1 else 0):=by
  by_cases hx:x=0
  · subst x
    simpa [M.gaussian_zero,pow_two,add_comm] using hzero
  · have hneg:-x ≠ 0:=neg_ne_zero.mpr hx
    simpa [hx,hFm (-x) hneg] using hrefl x
omit [DecidableEq G] in
theorem fiveTerm_product_summand (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (x y t:G) :
    M.bichar t (x+y)*(E t / Fm (t+-y)) =
      M.gaussian y*(E t*M.gaussian t*E (y - t)*M.bichar t x):=by
  have ht:t+-y=-(y - t):=by abel
  have hg:M.gaussian (y - t) =
      M.gaussian y*M.gaussian t*(M.bichar t y)⁻¹:=by
    rw [show y - t=y+-t by abel,M.gaussian_add y (-t),
      M.gaussian_neg t,M.bichar_neg_right y t,M.bichar_comm y t]
  rw [ht,div_eq_mul_inv,fiveTerm_inv_Fm_neg M hrefl (y - t),hg,
    M.bichar_add_right t x y]
  field_simp [M.bichar_ne_zero t y]
omit [DecidableEq G] in
theorem fiveTerm_product_quotient (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (x y:G) :
    E x / (Fm (x+y)*Fm (-y)) =
      M.gaussian y*(M.gaussian (x+y)*E (-x - y)*E x*E y):=by
  have hsum:(Fm (x+y))⁻¹=M.gaussian (x+y)*E (-x - y):=by
    have h:=fiveTerm_inv_Fm_neg M hrefl (-(x+y))
    simp only [neg_neg,M.gaussian_neg] at h
    convert (postTransparency:=.default) h using 1
    abel_nf
  have hy:=fiveTerm_inv_Fm_neg M hrefl y
  rw [div_eq_mul_inv,mul_inv_rev,hsum,hy]
  ring
omit [DecidableEq G] in
theorem fiveTerm_nonzero_pair (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1)
    (hfive:∀ u v,v ≠ 0 ->
      M.sqrtCard⁻¹*∑ x,M.bichar x u*(E x / Fm (x+v))=E (u+v) / (Fm u*Fm v))
    {u v:G} (hpair:(u,v) ≠ (0,0)) :
    M.sqrtCard⁻¹*∑ x,M.bichar x u*(E x / Fm (x+v)) =
      E (u+v) / (Fm u*Fm v):=by
  by_cases hv:v=0
  · subst v
    have hu:u ≠ 0:=by
      intro h
      exact hpair (by simp [h])
    simpa using M.fiveTerm_zero_right hrefl hFm hzero hu
  · exact hfive u v hv
omit [DecidableEq G] in
theorem fiveTerm_product_nonzero (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1)
    (hfive:∀ u v,v ≠ 0 ->
      M.sqrtCard⁻¹*∑ x,M.bichar x u*(E x / Fm (x+v))=E (u+v) / (Fm u*Fm v))
    {x y:G} (hpair:(x,y) ≠ (0,0)) :
    M.sqrtCard⁻¹*∑ t,E t*M.gaussian t*E (x - t)*M.bichar t y =
      M.gaussian (x+y)*E (-x - y)*E x*E y:=by
  have hpair':(x+y,-x) ≠ (0,0):=by
    intro h
    have hx:x=0:=neg_eq_zero.mp (congrArg Prod.snd h)
    have hy:y=0:=by simpa [hx] using congrArg Prod.fst h
    exact hpair (by simp [hx,hy])
  have h:=fiveTerm_nonzero_pair M hrefl hFm hzero hfive hpair'
  have hsum:(∑ t,M.bichar t (x+y)*(E t / Fm (t+-x))) =
      M.gaussian x*∑ t,E t*M.gaussian t*E (x - t)*M.bichar t y:=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by
      simpa only [add_comm y x] using fiveTerm_product_summand M hrefl y x t)
  have hq:E y / (Fm (x+y)*Fm (-x)) =
      M.gaussian x*(M.gaussian (x+y)*E (-x - y)*E x*E y):=by
    calc
      _=E y / (Fm (y+x)*Fm (-x)):=by rw [add_comm x y]
      _=M.gaussian x*(M.gaussian (y+x)*E (-y - x)*E y*E x) :=
        fiveTerm_product_quotient M hrefl y x
      _=_:=by
        rw [add_comm y x,show -y - x=-x - y by abel]
        ring
  rw [show x+y+-x=y by abel,hsum,hq] at h
  apply mul_left_cancel₀ (M.gaussian_ne_zero x)
  calc
    M.gaussian x*(M.sqrtCard⁻¹ *
        ∑ t,E t*M.gaussian t*E (x - t)*M.bichar t y) =
      M.sqrtCard⁻¹*(M.gaussian x *
        ∑ t,E t*M.gaussian t*E (x - t)*M.bichar t y):=by ring
    _=_:=h
omit [DecidableEq G] in
theorem fiveTerm_product_zero (M:MetricGroup G k) {E Fm:G -> k}
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹)
    (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1) :
    M.sqrtCard⁻¹*∑ t,E t*M.gaussian t*E (-t)*M.bichar t 0 =
      E 0 ^ 3 - (Fintype.card G:k)*E 0:=by
  classical
  have hsum:(∑ t,E t*M.gaussian t*E (-t)*M.bichar t 0) =
      (Fintype.card G:k)+M.sqrtCard*E 0:=by
    simp only [M.bichar_zero_right,mul_one]
    exact reflection_sum M E (fiveTerm_reflection M hrefl hFm hzero)
  have hright:E 0 ^ 3 - (Fintype.card G:k)*E 0=E 0+M.sqrtCard:=by
    rw [<- M.sqrtCard_sq]
    calc
      E 0 ^ 3 - M.sqrtCard ^ 2*E 0 =
          (E 0+M.sqrtCard)*(E 0 ^ 2 - M.sqrtCard*E 0 - 1) +
            E 0+M.sqrtCard:=by ring
      _=_:=by rw [hzero];ring
  rw [hsum,hright,<- M.sqrtCard_sq]
  field_simp [M.sqrtCard_ne_zero]
  ring
public def FiniteQuantumDilog.ofFiveTerm (M:MetricGroup G k) (E Fm:G -> k)
    (hrefl:∀ x,E x*Fm (-x)=(M.gaussian x)⁻¹) (hFm:∀ x,x ≠ 0 -> Fm x=E x)
    (hzero:E 0 ^ 2=M.sqrtCard*E 0+1)
    (hfive:∀ u v,v ≠ 0 ->
      M.sqrtCard⁻¹*∑ x,M.bichar x u*(E x / Fm (x+v))=E (u+v) / (Fm u*Fm v)) :
    FiniteQuantumDilog M where
  toFun:=E
  reflection:=fiveTerm_reflection M hrefl hFm hzero
  product:=by
    intro x y
    by_cases hpair:(x,y)=(0,0)
    · have hx:x=0:=congrArg Prod.fst hpair
      have hy:y=0:=congrArg Prod.snd hpair
      subst x
      subst y
      simpa only [zero_add,zero_sub,neg_zero,M.gaussian_zero,one_mul,
        ite_true,mul_one,pow_three'] using fiveTerm_product_zero M hrefl hFm hzero
    · have hdelta:(if x=0 then (1:k) else 0) *
          (if y=0 then 1 else 0)=0:=by
        by_cases hx:x=0
        · have hy:y ≠ 0:=by
            intro hy
            exact hpair (by simp [hx,hy])
          simp [hx,hy]
        · simp [hx]
      simpa only [hdelta,mul_zero,sub_zero] using
        fiveTerm_product_nonzero M hrefl hFm hzero hfive hpair
end SIC
end
section -- SICs.Principal.Dilogarithm.ExactSequence
noncomputable section
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Analysis.CompactConvergence
noncomputable section
open Filter Topology MeasureTheory Set
namespace SIC
end SIC
end
end
section -- SICs.Analysis.ImproperConvergence
noncomputable section
open Filter Topology MeasureTheory Set
namespace SIC
public def twoSidedExponentialMajorant
    (A Cneg κneg Rneg Cpos κpos Rpos:ℝ) (t:ℝ):ℝ :=
  if t <= -Rneg then max Cneg 0*Real.exp (κneg*t)
  else if Rpos < t then max Cpos 0*Real.exp (-κpos*t)
  else A
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.Generator
noncomputable section
open Complex Real Filter
namespace SIC
public def faddeevS (z τ:ℂ):ℂ :=
  shintaniDoubleSineGamma (z+1) τ*Complex.exp (-faddeevSExpArg z τ)
public def FaddeevSRegularPath (τ:ℂ) (r:ℤ) (arg:ℤ -> ℂ):Prop :=
  ∀ j ∈ Set.uIcc (0:ℤ) r,barnesDoubleGammaInv (τ - arg j) 1 τ ≠ 0
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.Divisor
noncomputable section
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Basic
noncomputable section
open Topology
namespace SIC
public def principalFaddeev (d:ℕ) (m n:ℤ) (z:ℂ):ℂ :=
  faddeevS (z / (principalRoot d:ℂ) ^ 2 - n) (principalRoot d) *
    faddeevS (z / (principalRoot d:ℂ)) (principalRoot d) *
    faddeevS (z+m*(principalRoot d:ℂ)) (principalRoot d)
public structure PrincipalFaddeevGammaRegular (d:ℕ) (m n:ℤ) (z:ℂ):Prop where
  first:barnesDoubleGammaInv ((principalRoot d:ℂ) -
    (z / (principalRoot d:ℂ) ^ 2 - n)) 1 (principalRoot d) ≠ 0
  middle:barnesDoubleGammaInv ((principalRoot d:ℂ) -
    z / (principalRoot d:ℂ)) 1 (principalRoot d) ≠ 0
  last:barnesDoubleGammaInv ((principalRoot d:ℂ) -
    (z+m*(principalRoot d:ℂ))) 1 (principalRoot d) ≠ 0
section PrincipalFaddeevPaths
variable (d:ℕ)
end PrincipalFaddeevPaths
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Divisor
noncomputable section
open Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.Modular
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
public def faddeevModularUHP (γ:SL(2,ℤ)) (m n:ℤ) (z τ:ℂ):ℂ :=
  qPochhammer (z+m*τ) τ /
    qPochhammer (z / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+n*flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
public def faddeevModularUHPPole (γ:SL(2,ℤ)) (τ:ℂ) (k:ℤ) (j:ℕ):ℂ :=
  fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*((k:ℂ) - j*flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
public def faddeevModularUHPIndex (γ:SL(2,ℤ)) (m k:ℤ) (j:ℕ):ℤ :=
  k*γ 1 0 - (j:ℤ)*γ 0 0+m
public def faddeevModularUHPPoles (γ:SL(2,ℤ)) (n:ℤ) (τ:ℂ):Set ℂ :=
  {u | qPochhammer (u / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)=0 /\
    qPochhammer (u+n*τ) τ ≠ 0}
public def faddeevModularUHPZeros (γ:SL(2,ℤ)) (n:ℤ) (τ:ℂ):Set ℂ :=
  {u | qPochhammer (u+n*τ) τ=0 /\
    qPochhammer (u / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ≠ 0}
public noncomputable def faddeevModularUHPOriginValue (γ:SL(2,ℤ)) (τ:ℂ):ℂ :=
  fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
    (qPochhammer τ τ /
      qPochhammer (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.Word
noncomputable section
open ModularGroup MatrixGroups Filter
open scoped MatrixGroups Topology
namespace SIC
public def faddeevWord:List ℤ -> ℤ -> ℤ -> ℂ -> ℂ -> ℂ
  | [],_,_,_,_ => 1
  | [_],m,n,z,τ => faddeevS (z+m*τ - n) τ
  | _ :: b :: bs,m,n,z,τ =>
      faddeevS (z / fltDenominator (letterWord (b :: bs):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - n)
          (flt (letterWord (b :: bs):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
        faddeevWord (b :: bs) m 0 z τ
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Boundary
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFaddeevComplex (d:ℕ) (m n:ℤ) (z τ:ℂ):ℂ :=
  let τ₁:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
  let τ₂:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ₁
  faddeevS (z / τ / τ₁ - n) τ₂ *
    faddeevS (z / τ) τ₁*faddeevS (z+m*τ) τ
public structure PrincipalFaddeevPeriodsSlitPlane (d:ℕ) (τ:ℂ):Prop where
  base:τ ∈ Complex.slitPlane
  once:flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ∈ Complex.slitPlane
  twice:flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ∈ Complex.slitPlane
public structure PrincipalFaddeevComplexGammaRegular
    (d:ℕ) (m n:ℤ) (z τ:ℂ):Prop where
  first:barnesDoubleGammaInv
    (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) -
      (z / τ / flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - n)) 1
    (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)) ≠ 0
  middle:barnesDoubleGammaInv
    (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - z / τ) 1
    (flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ≠ 0
  last:barnesDoubleGammaInv (τ - (z+m*τ)) 1 τ ≠ 0
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Reflection
noncomputable section
namespace SIC
public def principalFaddeevReflectionExponent (d:ℕ) (m n:ℤ) (z:ℂ):ℂ :=
  -(1 / 2:ℂ) *
    ((d:ℂ)*((d:ℂ) - 2)*z ^ 2 / (principalRoot d:ℂ) ^ 3 +
      (2*(m:ℂ)+1 - (2*(n:ℂ)+1) / (principalRoot d:ℂ) ^ 3)*z +
      ((m:ℂ) ^ 2+m - (n:ℂ) ^ 2 - n)*(principalRoot d:ℂ))
section PrincipalReflection
variable (d:ℕ)
public def principalFaddeevReflectionTerm (d:ℕ) (w:ℂ):ℂ :=
  w ^ 2 / (principalRoot d:ℂ) +
    (1 - (principalRoot d:ℂ)⁻¹)*w +
    ((principalRoot d:ℂ)+(principalRoot d:ℂ)⁻¹) / 6 - 1 / 2
end PrincipalReflection
end SIC
end
end
section -- SICs.Analysis.StripContour
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.Analysis.FourierContourShift
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.Basic
noncomputable section
open Complex MeasureTheory Set
namespace SIC
public noncomputable def hyperbolicGammaLogIntegrand (a₁ a₂:ℝ) (z:ℂ) (y:ℝ):ℂ :=
  (Complex.sin (2*y*z) / (2*Complex.sinh (a₁*y)*Complex.sinh (a₂*y)) -
    z / (a₁*a₂*y)) / y
public noncomputable def hyperbolicGammaLog (a₁ a₂:ℝ) (z:ℂ):ℂ :=
  ∫ y in Ioi (0:ℝ),hyperbolicGammaLogIntegrand a₁ a₂ z y
public noncomputable def hyperbolicGammaLogRemainder (a₁ a₂:ℝ) (z:ℂ):ℂ :=
  hyperbolicGammaLog a₁ a₂ z+Real.pi*z ^ 2 / (2*a₁*a₂) +
    Real.pi / 24*(a₁ / a₂+a₂ / a₁)
public noncomputable def doubleSineComplexLogRemainder (z τ:ℂ):ℂ :=
  I / 2*doubleSineComplexLogIntegral ((τ+1) / 2+I*z) τ +
    Real.pi*z ^ 2 / (2*τ)+Real.pi / 24*(τ+τ⁻¹)
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.ComplexPeriodComparison
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
public noncomputable def complexComparisonKernel (a₁ a₂:ℂ) (a b:ℝ) (α β:ℂ)
    (y:ℂ):ℂ :=
  1 / (2*y) *
    (a₁*a₂ / (Complex.sinh (a₁*y)*Complex.sinh (a₂*y)) -
      α*(a:ℂ) ^ 2 / Complex.sinh (a*y) ^ 2 -
      β*(b:ℂ) ^ 2 / Complex.sinh (b*y) ^ 2)
public def sinhQuadraticCoeff (c:ℂ):ℂ:=c ^ 2 / 6
public def complexComparisonQ (R:ℂ -> ℂ) (c y:ℂ):ℂ :=
  c ^ 4*R (c*y)
public def complexComparisonS (R:ℂ -> ℂ) (c y:ℂ):ℂ :=
  1+sinhQuadraticCoeff c*y ^ 2+complexComparisonQ R c y*y ^ 4
public def complexComparisonPairQuadraticCoeff (p q:ℂ):ℂ :=
  sinhQuadraticCoeff p+sinhQuadraticCoeff q
public def complexComparisonPairRemainder (R:ℂ -> ℂ) (p q y:ℂ):ℂ :=
  complexComparisonQ R p y+complexComparisonQ R q y +
    sinhQuadraticCoeff p*sinhQuadraticCoeff q +
    y ^ 2*(sinhQuadraticCoeff p*complexComparisonQ R q y +
      sinhQuadraticCoeff q*complexComparisonQ R p y) +
    y ^ 4*(complexComparisonQ R p y*complexComparisonQ R q y)
public def complexComparisonFourRemainder (R:ℂ -> ℂ)
    (p q r s y:ℂ):ℂ :=
  let B₁:=complexComparisonPairQuadraticCoeff p q
  let B₂:=complexComparisonPairQuadraticCoeff r s
  let P₁:=complexComparisonPairRemainder R p q y
  let P₂:=complexComparisonPairRemainder R r s y
  P₁+P₂+B₁*B₂+y ^ 2*(B₁*P₂+B₂*P₁)+y ^ 4*(P₁*P₂)
public def complexComparisonRemainder (R:ℂ -> ℂ) (a₁ a₂:ℂ) (a b:ℝ)
    (α β y:ℂ):ℂ :=
  complexComparisonFourRemainder R a a b b y -
    α*complexComparisonFourRemainder R a₁ a₂ b b y -
    β*complexComparisonFourRemainder R a₁ a₂ a a y
public noncomputable def complexComparisonIntegral
    (τ:ℂ) (a b:ℝ) (α β z:ℂ):ℂ :=
  ∫ t in Ioi (0:ℝ),
    complexComparisonKernel τ 1 a b α β t*Complex.sin (2*t*z)
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.Comparison
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
public noncomputable def hyperbolicComparisonPeriod (a₁ a₂:ℝ):ℝ :=
  Real.sqrt ((a₁ ^ 2+a₂ ^ 2) / 2)
public noncomputable def hyperbolicComparisonKernel (a₁ a₂:ℝ) (y:ℂ):ℂ :=
  1 / (2*y)*(a₁*a₂ / (Complex.sinh (a₁*y)*Complex.sinh (a₂*y)) -
    (hyperbolicComparisonPeriod a₁ a₂:ℂ) ^ 2 /
      Complex.sinh (hyperbolicComparisonPeriod a₁ a₂*y) ^ 2)
public def comparisonExpConstant (b:ℝ):ℝ:=2 / (1 - Real.exp (-2*b))
public noncomputable def hyperbolicComparisonIntegral (a₁ a₂:ℝ) (z:ℂ):ℂ :=
  ∫ y in Ioi (0:ℝ),hyperbolicComparisonKernel a₁ a₂ y*Complex.sin (2*y*z)
end SIC
end
end
section -- SICs.Analysis.HyperbolicIntegrals
noncomputable section
open Real MeasureTheory Set
open scoped Filter Topology Pointwise
namespace SIC
public def hyperbolicSubAntiderivative (a y:ℝ):ℝ :=
  -a*(Real.cosh (a*y) / Real.sinh (a*y))+1 / y
public def cosineSeriesTerm (v:ℝ) (n:ℕ) (y:ℝ):ℝ :=
  4*((n:ℝ)+1)*Real.exp (-(2*((n:ℝ)+1)*y)) *
    (1 - Real.cos (2*y*v))
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.EqualPeriods
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped Real
namespace SIC
public noncomputable def hyperbolicGammaTail (w:ℂ):ℂ :=
  ∫ s in Ioi (0:ℝ),(w+s)*Complex.exp (-(w+s)) / Complex.sinh (w+s)
public def equalPeriodRealKernel (a x y:ℝ):ℝ :=
  (Real.sin (2*y*x) / (2*Real.sinh (a*y) ^ 2) - x / (a ^ 2*y)) / y
public def equalPeriodDerivativeKernel (a x y:ℝ):ℝ :=
  Real.cos (2*y*x) / Real.sinh (a*y) ^ 2 - 1 / (a ^ 2*y ^ 2)
public def equalPeriodDerivativeMajorant (a M y:ℝ):ℝ :=
  |(a ^ 2 / Real.sinh (a*y) ^ 2 - 1 / y ^ 2) / a ^ 2| +
    2*M ^ 2*(y ^ 2 / Real.sinh (a*y) ^ 2)
public def equalPeriodCumulative (a x:ℝ):ℝ :=
  -π*x ^ 2 / (2*a ^ 2) -
    (1 / π)*∫ t in (0:ℝ)..(π*x / a),
      t*Real.exp (-t) / Real.sinh t
public def equalPeriodHalfStrip (a:ℝ):Set ℂ :=
  ({w:ℂ | 0 < w.re} ∩ {w:ℂ | -a < w.im}) ∩ {w:ℂ | w.im < a}
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.Asymptotics
noncomputable section
open Complex
namespace SIC
end SIC
end
end
section -- SICs.Analysis.NearOne
open Complex Filter Topology
namespace SIC
end SIC
end
section -- SICs.SpecialFunctions.QPochhammer.Bounds
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.Asymptotics
noncomputable section
open Complex Filter Asymptotics Set
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Asymptotics
noncomputable section
open Complex Filter
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.Kernel
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
public def principalFiveTermPhase (d:ℕ) (ℓ:ℤ) (w:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  (((d:ℂ)*((d:ℂ) - 2)*z+(principalRoot d:ℂ) ^ 3*m)*w) /
    (principalRoot d:ℂ) ^ 3+ℓ*(z+m*(principalRoot d:ℂ))
public def principalFiveTermKernel (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (m:ℤ)
    (z:ℂ):ℂ :=
  principalFaddeev d (m+1) 0 z /
    principalFaddeev d (m+p) 0 (z+y) *
      Complex.exp (2*Real.pi*I*principalFiveTermPhase d ℓ w m z)
public def principalFiveTermIntegralSum (d:ℕ) (ℓ p:ℤ) (w y:ℝ)
    (x:Fin ((principalA d) 1 0).toNat -> ℝ):ℂ :=
  ∑ m:Fin ((principalA d) 1 0).toNat,
    I*(∫ t:ℝ,principalFiveTermKernel d ℓ p w y ((m:ℕ):ℤ)
      ((x m:ℂ)+t*I))
public def principalFiveTermUpperRate (d:ℕ) (ℓ:ℤ) (w:ℝ):ℝ :=
  (d:ℝ)*((d:ℝ) - 2)*w / (principalRoot d) ^ 3+ℓ
public def principalFiveTermLowerRate (d:ℕ) (ℓ p:ℤ) (w y:ℝ):ℝ :=
  (d:ℝ)*((d:ℝ) - 2)*(w+y) / (principalRoot d) ^ 3+ℓ+p - 1
public def principalFiveTermReflectedPhase (d:ℕ) (ℓ p m:ℤ) (w y:ℝ)
    (z:ℂ):ℂ :=
  principalFaddeevReflectionExponent d (-(m+1)) 0 (-z) -
    principalFaddeevReflectionExponent d (-(m+p)) 0 (-(z+y)) +
      principalFiveTermPhase d ℓ w m z
public def principalFiveTermNormalizedProduct (d:ℕ) (m:ℤ) (z:ℂ):ℂ :=
  principalFaddeev d m 0 z /
    Complex.exp (2*Real.pi*I *
      principalFaddeevReflectionExponent d (-m) 0 (-z))
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Kernel
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
public abbrev FiveTermIndex (γ:SL(2,ℤ)):=Fin (γ 1 0).toNat
public def fiveTermKernelUHP (γ:SL(2,ℤ)) (ℓ p:ℤ) (w y τ:ℂ) (m:ℤ) (z:ℂ):ℂ :=
  faddeevModularUHP γ (m+1) 0 z τ / faddeevModularUHP γ (m+p) 0 (z+y) τ *
    Complex.exp (2*π*I *
      ((((γ 1 0:ℤ):ℂ)*z+fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*m)*w /
          fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ*(z+m*τ)))
public def fiveTermIntegralSumUHP (γ:SL(2,ℤ)) (ℓ p:ℤ)
    (y τ:ℂ) (x:FiveTermIndex γ -> ℝ) (w:ℂ):ℂ :=
  ∑ m:FiveTermIndex γ,I*(∫ t:ℝ,
    fiveTermKernelUHP γ ℓ p w y τ ((m:ℕ):ℤ) ((x m:ℂ)+t*I))
theorem fiveTermIntegralSumUHP_def (γ:SL(2,ℤ)) (ℓ p:ℤ)
    (y τ:ℂ) (x:FiveTermIndex γ -> ℝ) (w:ℂ) :
    fiveTermIntegralSumUHP γ ℓ p y τ x w =
      ∑ m:FiveTermIndex γ,I*(∫ t:ℝ,
        fiveTermKernelUHP γ ℓ p w y τ ((m:ℕ):ℤ) ((x m:ℂ)+t*I)) :=
  rfl
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.Boundary
noncomputable section
open Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups
namespace SIC
public def principalFiveTermKernelComplex (d:ℕ) (ℓ p:ℤ) (w y τ:ℂ)
    (m:ℤ) (z:ℂ):ℂ :=
  principalFaddeevComplex d (m+1) 0 z τ /
    principalFaddeevComplex d (m+p) 0 (z+y) τ *
      Complex.exp (2*Real.pi*I *
        (((((principalA d) 1 0:ℤ):ℂ)*z +
              fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*m)*w /
            fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ*(z+m*τ)))
end SIC
end
end
section -- SICs.SpecialFunctions.HyperbolicGamma.ComplexPeriodComparisonBounds
noncomputable section
open Complex Real Set
open scoped Topology
namespace SIC
end SIC
end
end


-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
section -- SICs.SpecialFunctions.HyperbolicGamma.ComplexPeriodAsymptotics
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
public noncomputable def complexComparisonAlpha (a b:ℝ) (τ:ℂ):ℂ :=
  ((b:ℂ) ^ 2 - (τ ^ 2+1) / 2) / ((b:ℂ) ^ 2 - (a:ℂ) ^ 2)
public noncomputable def complexComparisonBeta (a b:ℝ) (τ:ℂ):ℂ :=
  ((τ ^ 2+1) / 2 - (a:ℂ) ^ 2) / ((b:ℂ) ^ 2 - (a:ℂ) ^ 2)
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.ComplexPeriodAsymptotics
noncomputable section
open Complex Real Set Filter
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.ComplexPeriodAsymptotics
noncomputable section
open Complex
open scoped Topology MatrixGroups
namespace SIC
public def principalFaddeevLowerExponentComplex (d:ℕ) (m n:ℤ) (z τ:ℂ):ℂ :=
  let τ₁:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
  let τ₂:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ₁
  let P:=fun v t:ℂ => v ^ 2 / t - (1 - t⁻¹)*v+(t+t⁻¹) / 6 - 1 / 2
  (-Real.pi*I)*(P (z / τ / τ₁ - n) τ₂+P (z / τ) τ₁+P (z+m*τ) τ)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ComplexPhase
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFiveTermPhaseComplex (d:ℕ) (ℓ:ℤ) (w:ℂ) (m:ℤ)
    (z τ:ℂ):ℂ :=
  2*Real.pi*I *
    (((((principalA d) 1 0:ℤ):ℂ)*z +
          fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*m)*w /
        fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ*(z+m*τ))
public def principalFiveTermReflectedPhaseComplex (d:ℕ) (ℓ p m:ℤ) (w y z τ:ℂ):ℂ :=
  principalFaddeevLowerExponentComplex d (m+1) 0 z τ -
    principalFaddeevLowerExponentComplex d (m+p) 0 (z+y) τ +
      principalFiveTermPhaseComplex d ℓ w m z τ
public def principalFiveTermPhaseCoeffComplex (d:ℕ) (ℓ:ℤ) (w τ:ℂ):ℂ :=
  2*Real.pi*I *
    ((((principalA d) 1 0:ℤ):ℂ)*w /
      fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ)
public def principalFiveTermReflectedPhaseCoeffComplex (d:ℕ) (ℓ p:ℤ)
    (w y τ:ℂ):ℂ :=
  2*Real.pi*I *
    ((((principalA d) 1 0:ℤ):ℂ)*(w+y) /
      fltDenominator (principalA d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ+p - 1)
public def principalFaddeevLowerQuadraticCoeffComplex (d:ℕ) (τ:ℂ):ℂ :=
  let τ₁:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
  let τ₂:=flt (principalU d:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ₁
  (1 / τ / τ₁) ^ 2 / τ₂+(1 / τ) ^ 2 / τ₁+1 / τ
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ComplexBounds
noncomputable section
open Complex
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ImproperBoundary
noncomputable section
open Complex Filter Topology MeasureTheory
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.ParameterDomain
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermParameterStrip (γ:SL(2,ℤ)) (ℓ p:ℤ) (y τ:ℂ):Set ℂ :=
  {w | 0 < ((((γ 1 0:ℤ):ℂ)*w /
      fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ)).re /\
    ((((γ 1 0:ℤ):ℂ)*(w+y) /
      fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ+p - 1)).re < 0}
public def fiveTermUpperRate (γ:SL(2,ℤ)) (ℓ:ℤ) (w τ:ℝ):ℝ :=
  (γ 1 0:ℝ)*w / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ
public def fiveTermLowerRate (γ:SL(2,ℤ)) (ℓ p:ℤ) (w y τ:ℝ):ℝ :=
  (γ 1 0:ℝ)*(w+y) / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ+p - 1
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ParameterDomain
noncomputable section
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.ClosedForm
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermClosedFormUHP (γ:SL(2,ℤ)) (ℓ p:ℤ) (y τ w:ℂ):ℂ :=
  faddeevModularUHPOriginValue γ τ *
    (faddeevModularUHP γ (p+ℓ) 0 (w+y) τ /
      (faddeevModularUHP γ p 0 y τ*faddeevModularUHP γ ℓ 1 w τ))
public def fiveTermClosedFormUHPContinued (γ:SL(2,ℤ)) (ℓ p:ℤ) (y τ w:ℂ):ℂ :=
  toMeromorphicNFAt (fiveTermClosedFormUHP γ ℓ p y τ) w w
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.ContourGeometry
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Theta
noncomputable section
open Complex Real Filter
open scoped Topology
namespace SIC
public def qTheta (z τ:ℂ):ℂ :=
  qPochhammer z τ*qPochhammer (τ - z) τ
public def qThetaGrowth (u τ:ℂ):ℝ :=
  π*u.im ^ 2 / τ.im - π*u.im
public def qThetaNormalizedNorm (u τ:ℂ):ℝ :=
  ‖qTheta u τ‖*Real.exp (-qThetaGrowth u τ)
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Growth
noncomputable section
open Complex Real
namespace SIC
public def qPochhammerGrowth (u τ:ℂ):ℝ :=
  π*min u.im 0 ^ 2 / τ.im - π*min u.im 0
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.ThetaModular
noncomputable section
open Complex Real Filter
open scoped MatrixGroups Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.ModularGrowth
noncomputable section
open Complex Real
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Bounds
noncomputable section
open Complex Real Filter
open scoped MatrixGroups Topology
namespace SIC
public def fiveTermGrowthExponent (γ:SL(2,ℤ)) (ℓ p m:ℤ)
    (w y τ z:ℂ):ℝ :=
  -2*π*((((γ 1 0:ℤ):ℂ)*w /
    fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ)*z).im +
    qPochhammerGrowth (z+((m+1:ℤ):ℂ)*τ) τ -
    qPochhammerGrowth (z / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) +
    qPochhammerGrowth ((z+y) / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
      (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) -
    qPochhammerGrowth (z+y+((m+p:ℤ):ℂ)*τ) τ
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.Binomial
noncomputable section
open Complex Real
namespace SIC
public def qBinomialProd (b q:ℂ) (n:ℕ):ℂ :=
  ∏ j ∈ Finset.range n,(1 - b*q ^ j)
public def qBinomialCoeff (a q:ℂ) (n:ℕ):ℂ :=
  qBinomialProd a q n / qBinomialProd q q n
public def qBinomialSeries (a q x:ℂ):ℂ :=
  ∑' n:ℕ,qBinomialCoeff a q n*x ^ n
end SIC
end
end
section -- SICs.SpecialFunctions.QPochhammer.ResidueSeries
noncomputable section
open Complex Real
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Residues
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermResidueUHP (γ:SL(2,ℤ)) (ℓ p:ℤ) (w y τ:ℂ) (N:ℤ) (j:ℕ):ℂ :=
  fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ *
      (qPochhammer (((N:ℂ)+1)*τ) τ / qPochhammer ((p:ℂ)*τ+y+N*τ) τ) *
      (qPochhammer (y / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - j*flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
          (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) /
        (qPochhammerFin (j:ℤ) (-(j:ℂ)*flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) *
          qPochhammer (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) (flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))) *
      Complex.exp (2*π*I *
        ((N:ℂ)*((ℓ:ℂ)*τ+w)+(j:ℂ)*(w / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))) /
    (-2*π*I)
public def fiveTermPoles (γ:SL(2,ℤ)) (m:ℤ):Set (ℤ × ℕ) :=
  {kj | 0 <= faddeevModularUHPIndex γ m kj.1 kj.2}
lemma fiveTermIndex_division (γ:SL(2,ℤ)) (hc:0 < γ 1 0)
    (N j:ℕ) :
    faddeevModularUHPIndex γ
      (((((N:ℤ)+(j:ℤ)*γ 0 0) % γ 1 0).toNat:ℕ):ℤ)
      (((N:ℤ)+(j:ℤ)*γ 0 0) / γ 1 0) j=N:=by
  have hrem:0 <= ((N:ℤ)+(j:ℤ)*γ 0 0) % γ 1 0 :=
    Int.emod_nonneg _ (ne_of_gt hc)
  have hdiv:=Int.emod_add_mul_ediv ((N:ℤ)+(j:ℤ)*γ 0 0) (γ 1 0)
  dsimp [faddeevModularUHPIndex]
  rw [Int.toNat_of_nonneg hrem]
  linear_combination hdiv
lemma fiveTermIndex_inverse (γ:SL(2,ℤ)) (hc:0 < γ 1 0)
    (m:Fin (γ 1 0).toNat) (k:ℤ) (j:ℕ)
    (hN:0 <= faddeevModularUHPIndex γ ((m:ℕ):ℤ) k j) :
    (((faddeevModularUHPIndex γ ((m:ℕ):ℤ) k j).toNat:ℤ) +
      (j:ℤ)*γ 0 0) / γ 1 0=k /\
    (((faddeevModularUHPIndex γ ((m:ℕ):ℤ) k j).toNat:ℤ) +
      (j:ℤ)*γ 0 0) % γ 1 0=m:=by
  apply (Int.ediv_emod_unique hc).2
  refine ⟨?_,by exact_mod_cast Nat.zero_le m.val,?_⟩
  · rw [Int.toNat_of_nonneg hN]
    dsimp [faddeevModularUHPIndex]
    ring
  · have hcNat:((γ 1 0).toNat:ℤ)=γ 1 0 :=
      Int.toNat_of_nonneg (le_of_lt hc)
    have hmLt:((m:ℕ):ℤ) < ((γ 1 0).toNat:ℤ):=by
      exact_mod_cast m.isLt
    exact lt_of_lt_of_eq hmLt hcNat
public def fiveTermPoleEquiv (γ:SL(2,ℤ)) (hc:0 < γ 1 0) :
    (Σ m:Fin (γ 1 0).toNat,fiveTermPoles γ ((m:ℕ):ℤ)) ≃ ℕ × ℕ where
  toFun x:=((faddeevModularUHPIndex γ ((x.1:ℕ):ℤ) x.2.1.1 x.2.1.2).toNat,x.2.1.2)
  invFun Nj :=
    ⟨⟨((Nj.1+(Nj.2:ℤ)*γ 0 0) % γ 1 0).toNat,by
        exact (Int.toNat_lt_toNat hc).2 (Int.emod_lt_of_pos _ hc)⟩,
      ⟨((Nj.1+(Nj.2:ℤ)*γ 0 0) / γ 1 0,Nj.2),by
        change 0 <= faddeevModularUHPIndex γ
          (((((Nj.1:ℤ)+(Nj.2:ℤ)*γ 0 0) % γ 1 0).toNat:ℕ):ℤ)
          (((Nj.1:ℤ)+(Nj.2:ℤ)*γ 0 0) / γ 1 0) Nj.2
        rw [fiveTermIndex_division γ hc]
        exact_mod_cast Nat.zero_le Nj.1⟩⟩
  left_inv:=by
    intro x
    rcases x with ⟨m,⟨⟨k,j⟩,hN⟩⟩
    obtain ⟨hk,hm⟩:=fiveTermIndex_inverse γ hc m k j hN
    apply Sigma.subtype_ext
    · apply Fin.ext
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hm
    · simp only [hk]
  right_inv:=by
    intro Nj
    rcases Nj with ⟨N,j⟩
    simp only [fiveTermIndex_division γ hc,Int.toNat_natCast]
public def fiveTermResidueSumUHP (γ:SL(2,ℤ)) (ℓ p:ℤ) (w y τ:ℂ)
    (F:FiveTermIndex γ -> Finset (ℤ × ℕ)):ℂ :=
  ∑ m:FiveTermIndex γ,∑ kj ∈ F m,
    fiveTermResidueUHP γ ℓ p w y τ
      (faddeevModularUHPIndex γ ((m:ℕ):ℤ) kj.1 kj.2) kj.2
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Rectangle
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.CrossedPoles
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Integrability
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Holomorphy
noncomputable section
open Complex Real Filter MeasureTheory Set Metric
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.ContourLimits
noncomputable section
open Complex Real MeasureTheory Filter
open scoped MatrixGroups
open scoped Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Integral
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped MatrixGroups Topology
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Continuation
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermCorrectedIntegralSumUHP
    (γ:SL(2,ℤ)) (ℓ p:ℤ) (y τ:ℂ)
    (x:FiveTermIndex γ -> ℝ)
    (F:FiveTermIndex γ -> Finset (ℤ × ℕ)) (w:ℂ):ℂ :=
  fiveTermIntegralSumUHP γ ℓ p y τ x w -
    2*π*I*fiveTermResidueSumUHP γ ℓ p w y τ F
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.IntegralIdentity
noncomputable section
open Complex Filter Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Continuation
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFaddeevContinued (d:ℕ) (m n:ℤ) (z:ℂ):ℂ :=
  toMeromorphicNFAt (principalFaddeev d m n) z z
end SIC
end
end
section -- SICs.Cocycle.SigmaS.Faddeev
noncomputable section
open Complex Real
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.Cocycle
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.FiniteParameters
noncomputable section
open Complex
namespace SIC
public def principalFiveTermLatticeArgument (d:ℕ) (u₁ u₂:ℤ):ℝ :=
  ((u₁:ℝ)*principalRoot d+u₂) / ((principalRoot d ^ 3)⁻¹ - 1)
public def principalFiveTermLatticeIndex (d:ℕ) (u₁ u₂:ℤ):ℤ :=
  u₁+((d:ℤ) - 2)*u₂
public def principalFiveTermUpperIndexBound (d:ℕ):ℤ :=
  (d:ℤ)*((d:ℤ) - 3)
public def principalFiveTermLatticeRate (d:ℕ) (u₁ u₂:ℤ):ℝ :=
  ((d:ℝ)*u₁+(d:ℝ)*((d:ℝ) - 2)*u₂) /
    (principalRoot d ^ 3 - 1)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.UnitAction
noncomputable section
open scoped MatrixGroups
namespace SIC
public abbrev principalDilogUAction (d:ℕ) (x:Fin 2 -> ZMod (principalDilogOrder d)) :
    Fin 2 -> ZMod (principalDilogOrder d) :=
  residueMulVec (principalU d) (principalDilogOrder d) x
public abbrev principalDilogOfLattice (d:ℕ) (k:IntPhaseSpace) :
    Fin 2 -> ZMod (principalDilogOrder d) :=
  latticeCharacteristic (principalA d) (principalDilogOrder d) k
public def principalDilogDualVectorConj (d:ℕ) (p:IntPhaseSpace) :
    Fin 2 -> ZMod (principalDilogOrder d) :=
  principalDilogOfLattice d ![-(p 0+p 1),p 0]
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.FiniteCharacteristics
noncomputable section
open scoped MatrixGroups
namespace SIC
public abbrev principalFiveTermCharacteristicResidue (d:ℕ) (u₁ u₂:ℤ) :
    Fin 2 -> ZMod (principalDilogOrder d) :=
  principalDilogOfLattice d ![-u₂,u₁]
public def principalFiveTermRationalCharacteristic (d:ℕ) (u₁ u₂:ℤ):Fin 2 -> ℚ :=
  latticeCharacteristicLift (principalA d) (principalDilogOrder d) ![-u₂,u₁]
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.LatticeValues
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFiveTermDiagonalRatio (d:ℕ) (j:ℤ) (w:ℂ):ℂ :=
  if 0 <= j then
    ∏ i ∈ Finset.range j.toNat,
      (1 - Complex.exp (2*Real.pi*I *
          (w / (principalRoot d:ℂ) ^ 3+i*(principalRoot d:ℂ)))) /
        (1 - Complex.exp (2*Real.pi*I*(w+i*(principalRoot d:ℂ))))
  else
    ∏ i ∈ Finset.range (-j).toNat,
      (1 - Complex.exp (2*Real.pi*I*(w - ((i:ℂ)+1)*(principalRoot d:ℂ)))) /
        (1 - Complex.exp (2*Real.pi*I *
          (w / (principalRoot d:ℂ) ^ 3 - ((i:ℂ)+1)*(principalRoot d:ℂ))))
public def principalDiagonalNumerator (d:ℕ) (i:ℤ) (w:ℂ):ℂ :=
  1 - Complex.exp (2*Real.pi*I *
    (w / (principalRoot d:ℂ) ^ 3+i*(principalRoot d:ℂ)))
public def principalDiagonalDenominator (d:ℕ) (i:ℤ) (w:ℂ):ℂ :=
  1 - Complex.exp (2*Real.pi*I*(w+i*(principalRoot d:ℂ)))
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.FiveTerm.Algebra
open scoped BigOperators
namespace SIC.FiniteFiveTerm
end SIC.FiniteFiveTerm
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ResidueKernel
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFiveTermPoleFactor (d:ℕ) (m:ℤ) (z:ℂ):ℂ :=
  Complex.exp (2*Real.pi*I*(z / (principalRoot d:ℂ) ^ 3)) -
    Complex.exp (2*Real.pi*I*(z+m*(principalRoot d:ℂ)))
public def principalFiveTermResidueKernel (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  principalFiveTermKernel d ℓ p w y m z *
    (1 - Complex.exp (2*Real.pi*I*(z+m*(principalRoot d:ℂ)))) /
      principalFiveTermPoleFactor d m z
public def principalFiveTermKernelResidue (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  (principalRoot d:ℂ) ^ 3 / (2*Real.pi*I*(1 - (principalRoot d:ℂ) ^ 3)) *
    Complex.exp (2*Real.pi*I *
      (-z / (principalRoot d:ℂ) ^ 3+principalFiveTermPhase d ℓ w m z)) *
    (principalFaddeevContinued d m 0 z /
      principalFaddeevContinued d (m+p) 0 (z+y))
end SIC
end
end


-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.Telescoping
noncomputable section
open Complex Filter Topology MeasureTheory
open scoped MatrixGroups
namespace SIC
public def principalFiveTermBracket (d:ℕ) (p:ℤ) (y:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  (1 - Complex.exp (2*Real.pi*I*(z / (principalRoot d:ℂ) ^ 3))) *
      (1 - Complex.exp (2*Real.pi*I*(z+y+(m+p)*(principalRoot d:ℂ)))) /
    ((1 - Complex.exp (2*Real.pi*I*(z+m*(principalRoot d:ℂ)))) *
      (1 - Complex.exp (2*Real.pi*I*((z+y) / (principalRoot d:ℂ) ^ 3))))
public def principalFiveTermDifferenceKernel (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  (1 - Complex.exp (2*Real.pi*I*((y:ℂ)+p*(principalRoot d:ℂ)))) *
    (principalFaddeev d (m+1) 0 z / principalFaddeev d (m+p) 1 (z+y)) *
      Complex.exp (2*Real.pi*I*principalFiveTermPhase d ℓ w m z)
public def principalFiveTermResidueSum (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (z:ℂ):ℂ :=
  ∑ m:FiveTermIndex (principalA d),
    principalFiveTermResidueKernel d ℓ p w y ((m:ℕ):ℤ)
      (z - ((m:ℕ):ℂ)*(principalRoot d:ℂ) ^ 3 / ((principalA d) 1 0:ℂ))
public def principalFiveTermDifferenceSum (d:ℕ) (ℓ p:ℤ) (w y:ℝ) (z:ℂ):ℂ :=
  ∑ m:FiveTermIndex (principalA d),
    principalFiveTermDifferenceKernel d ℓ p w y ((m:ℕ):ℤ)
      (z - ((m:ℕ):ℂ)*(principalRoot d:ℂ) ^ 3 / ((principalA d) 1 0:ℂ))
public def principalFiveTermReindex (d:ℕ) (hd:3 < d) :
    FiveTermIndex (principalA d) ≃ FiveTermIndex (principalA d) :=
  letI:NeZero ((principalA d) 1 0).toNat :=
    ⟨by have:=principalA_lowerLeft_pos d hd;omega⟩
  Equiv.addRight ⟨((principalA d) 0 0 - 1).toNat % ((principalA d) 1 0).toNat,
    Nat.mod_lt _ (by have:=principalA_lowerLeft_pos d hd;omega)⟩
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ResidueStripBounds
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public structure IsPrincipalFiveTermResidueCrossing (d:ℕ) (m:ℤ) (y x:ℝ):Prop where
  lattice:IsRegularPeriodLatticeCrossing (principalRoot d) y x
  pole:∀ k:ℤ,x ≠ principalFiveTermLatticeArgument d m k
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ClosedForm
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
public def principalFiveTermClosedFormComplex
    (d:ℕ) (ℓ p:ℤ) (w y τ:ℂ):ℂ :=
  principalFaddeevComplex d 0 0 0 τ *
    (principalFaddeevComplex d (p+ℓ) 0 (w+y) τ /
      (principalFaddeevComplex d p 0 y τ *
        principalFaddeevComplex d ℓ 1 w τ))
public def principalFiveTermClosedForm (d:ℕ) (ℓ p:ℤ) (w y:ℂ):ℂ :=
  principalFaddeev d 0 0 0 *
    (principalFaddeev d (p+ℓ) 0 (w+y) /
      (principalFaddeev d p 0 y*principalFaddeev d ℓ 1 w))
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ShiftedIdentity
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
namespace SIC
public def principalFiveTermShiftedParameter (d:ℕ) (y:ℝ):ℝ :=
  y+(((principalA d) 0 0:ℝ)*principalRoot d ^ 3 - 1) / ((principalA d) 1 0:ℝ)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.CrossedIdentity
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ClassWindow
noncomputable section
namespace SIC
public def principalFiveTermWindow (d:ℕ) (a:ℤ):Finset (ℤ × ℤ) :=
  ((Finset.Ico (0:ℤ) ((d:ℤ)*((d:ℤ) - 2))) ×ˢ
      (Finset.Icc (-(|a|+(d:ℤ)*((d:ℤ) - 2)+principalFiveTermUpperIndexBound d))
        (|a|+(d:ℤ)*((d:ℤ) - 2)+principalFiveTermUpperIndexBound d))).filter
    (fun x => a <= principalFiveTermLatticeIndex d x.1 x.2 /\
      principalFiveTermLatticeIndex d x.1 x.2 < a+principalFiveTermUpperIndexBound d)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.ResidueStrip
noncomputable section
open Complex Filter Set
open scoped Topology
namespace SIC
public def principalFiveTermStripPolePosition (d:ℕ) (m k:ℤ):ℂ :=
  (principalFiveTermLatticeArgument d m k +
    (m:ℝ)*principalRoot d ^ 3 / ((principalA d) 1 0:ℝ):ℝ)
public def principalFiveTermWindowResidueFiber (d:ℕ) (a ℓ p:ℤ) (w y:ℝ)
    (m:FiveTermIndex (principalA d)) (s:ℂ):ℂ :=
  ∑ mk ∈ principalFiveTermWindow d a with
    mk.1=((m:ℕ):ℤ) /\ principalFiveTermStripPolePosition d mk.1 mk.2=s,
    principalFiveTermKernelResidue d ℓ p w y mk.1
      (principalFiveTermLatticeArgument d mk.1 mk.2)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Faddeev.FiveTerm.CrossedStrip
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def crossedKernelPoleSet (d:ℕ) (v₁ v₂:ℤ):Finset ℂ :=
  (principalFiveTermWindow d
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)).image
      (fun mk => principalFiveTermStripPolePosition d mk.1 mk.2)
public def crossedProductPoleSet (d:ℕ) (F:Finset ℤ):Finset ℂ :=
  (F.filter (0 < ·)).image (fun (j:ℤ) =>
    (((principalRoot d ^ 3 - 1) / ((principalA d) 1 0:ℝ) +
      (j:ℝ) / ((principalA d) 1 0:ℝ)):ℂ))
public abbrev crossedResidueFiber (d:ℕ) (ℓ v₁ v₂:ℤ) (w:ℝ)
    (m:FiveTermIndex (principalA d)) (s:ℂ):ℂ :=
  principalFiveTermWindowResidueFiber d
    (-principalFiveTermUpperIndexBound d - principalFiveTermLatticeIndex d v₁ v₂)
    ℓ v₁ w (principalFiveTermLatticeArgument d v₁ v₂) m s
public def crossedResidueAtPosition (d:ℕ) (ℓ v₁ v₂:ℤ)
    (w:ℝ) (s:ℂ):ℂ:=by
  classical
  exact ∑ m:FiveTermIndex (principalA d),
    if h:∃ k:ℤ,s=principalFiveTermStripPolePosition d ((m:ℕ):ℤ) k then
      principalFiveTermKernelResidue d ℓ v₁ w
        (principalFiveTermLatticeArgument d v₁ v₂) ((m:ℕ):ℤ)
        (s - ((m:ℕ):ℂ)*(principalRoot d:ℂ) ^ 3 /
          ((principalA d) 1 0:ℂ))
    else 0
end SIC
end
end
section -- SICs.Principal.Dilogarithm.FiveTerm
noncomputable section
open Complex MeasureTheory
namespace SIC
public def principalFiveTermBadPoint (d:ℕ) (y y':ℝ)
    (q:FiveTermIndex (principalA d) × (Fin 4 × (ℤ × ℤ))):ℝ :=
  let s:=((q.1:ℕ):ℝ)*principalRoot d ^ 3 / ((principalA d) 1 0:ℝ)
  let z:=(q.2.2.1:ℝ)+(q.2.2.2:ℝ)*principalRoot d
  if q.2.1=0 then s+z else
    if q.2.1=1 then s+z - y else
      if q.2.1=2 then s+z - y' else
        s+principalFiveTermLatticeArgument d ((q.1:ℕ):ℤ) q.2.2.1
public def principalFiveTermCrossingAvoids (d:ℕ) (y y' x:ℝ):Prop :=
  ∀ m:FiveTermIndex (principalA d),
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*principalRoot d ^ 3 /
      ((principalA d) 1 0:ℝ) ≠ (n:ℝ)+(k:ℝ)*principalRoot d) /\
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*principalRoot d ^ 3 /
      ((principalA d) 1 0:ℝ)+y ≠ (n:ℝ)+(k:ℝ)*principalRoot d) /\
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*principalRoot d ^ 3 /
      ((principalA d) 1 0:ℝ)+y' ≠ (n:ℝ)+(k:ℝ)*principalRoot d) /\
    (∀ k:ℤ,x - ((m:ℕ):ℝ)*principalRoot d ^ 3 /
      ((principalA d) 1 0:ℝ) ≠
        principalFiveTermLatticeArgument d ((m:ℕ):ℤ) k)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.Pentagon
noncomputable section
namespace SIC
end SIC
end
end
section -- SICs.Principal.Dilogarithm.TorsionConvolution
noncomputable section
open scoped MatrixGroups
namespace SIC
public def principalDilogTorsionConvolution (d:ℕ) [NeZero d] (p:IntPhaseSpace)
    (w:Fin 2 -> ZMod (principalDilogOrder d)):ℂ :=
  (1 / (d:ℂ))*∑ c:PhaseSpaceMod d,
    principalDilogE d (principalDilogTorsionMod d c) *
      principalDilogGaussian d (principalDilogTorsionMod d c) *
      principalDilogE d (principalDilogTorsion d p - principalDilogTorsionMod d c) *
      principalDilogBicharacter d w (principalDilogTorsionMod d c)
end SIC
end
end
section -- SICs.Principal.Dilogarithm.TwistedConvolution
noncomputable section
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Cocycle.HJCycleData
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
public def hjReduceChar (r:Fin 2 -> ℚ):Fin 2 -> ℚ :=
  fun i => Int.fract (r i) - (if i=0 then 1 else 0)
public noncomputable def hjChar (r:Fin 2 -> ℚ) (β:ℝ) (n:ℕ):Fin 2 -> ℚ :=
  hjReduceChar
    (ratVecAction (((hjCycleMatrix β n)⁻¹:SL(2,ℤ)):Matrix (Fin (2)) (Fin (2)) (ℤ)) r)
public noncomputable def hjShintaniArg (r:Fin 2 -> ℚ) (β:ℝ) (n:ℕ):ℝ :=
  fracSymplecticFormRat (hjChar r β n) (hjPeriod β n)
public noncomputable def hjShintaniArgCompanion (r:Fin 2 -> ℚ) (β:ℝ) (x:ℕ -> ℝ) (n:ℕ):ℝ :=
  fracSymplecticFormRat (hjChar r β n) (x n)
public noncomputable def hjLambda (r:Fin 2 -> ℚ) (β:ℝ) (N:ℕ):ℝ :=
  ∑ n ∈ Finset.range N,
    (hjPeriod β n - hjShintaniArg r β n)*(1 - hjShintaniArg r β n) / hjPeriod β n
public noncomputable def hjLambdaCorrection (r:Fin 2 -> ℚ) (β:ℝ) (n:ℕ):ℝ :=
  if hjChar r β n 0=-1 then 1 - 2*(hjChar r β n 1:ℝ) else 0
end SIC
end
section -- SICs.Cocycle.HJCycleProduct
noncomputable section
open ModularGroup MatrixGroups Complex Real
open scoped MatrixGroups
namespace SIC
public def starkTangedalYamamoto (r:Fin 2 -> ℚ) (β:ℝ) (N:ℕ):ℝ :=
  ∏ n ∈ Finset.range N,doubleSine' (hjShintaniArg r β n) (hjPeriod β n)
public def starkTangedalYamamotoConj (r:Fin 2 -> ℚ) (β:ℝ) (x:ℕ -> ℝ) (N:ℕ):ℝ :=
  ∏ n ∈ Finset.range N,doubleSine' (hjShintaniArgCompanion r β x n) (x n)
end SIC
end
end
section -- SICs.Quadratic.ReducedForms
namespace SIC
namespace BinaryQF
public def IsHJReduced (Q:BinaryQF):Prop:=0 < Q.a /\ 0 < Q.c /\ Q.a+Q.b+Q.c < 0
public noncomputable def hjRotateForm (Q:BinaryQF):BinaryQF where
  a:=Q.eval (hjLetter Q.rootPlus) 1
  b:=-(2*Q.a*hjLetter Q.rootPlus+Q.b)
  c:=Q.a
end BinaryQF
end SIC
end
section -- SICs.Quadratic.ElementForms
noncomputable section
open NumberField
namespace SIC
namespace BinaryQF
public def ofTraceNorm (t n:ℚ):BinaryQF where
  a:=t.den*n.den
  b:=-(t.num*n.den)
  c:=n.num*t.den
end BinaryQF
variable {K:Type*} [Field K] [NumberField K]
public def elementForm (β:K):BinaryQF :=
  BinaryQF.ofTraceNorm (Algebra.trace ℚ K β) (Algebra.norm ℚ β)
namespace RealQuadraticFieldData
variable [NumberField.IsTotallyReal K] (F:RealQuadraticFieldData K)
end RealQuadraticFieldData
end SIC
end
end
section -- SICs.Quadratic.CycleUnit
open MatrixGroups
namespace SIC.BinaryQF
end SIC.BinaryQF
end
section -- SICs.Quadratic.HJReduction
noncomputable section
open scoped MatrixGroups
namespace SIC
section Element
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
end Element
end SIC
end
end
section -- SICs.Cocycle.FixedPointReduction
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K}
end SIC
end
end
section -- SICs.Quadratic.LatticeUnits
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K]
theorem mem_span_pair_iff_exists_fracSymplecticFormRat (α β x:K) :
    x ∈ Submodule.span ℤ {α*β,α} <->
      ∃ v:Fin 2 -> ℚ,IsIntegralIndex v /\ x=α*fracSymplecticFormRat v β:=by
  constructor
  · intro hx
    obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp hx
    refine ⟨![(-b:ℚ),(a:ℚ)],?_,?_⟩
    · exact isIntegralIndex_of_coords ⟨-b,by simp⟩ ⟨a,by simp⟩
    · rw [<- hab]
      simp [fracSymplecticFormRat,zsmul_eq_mul]
      ring
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨b,hb⟩:=hv 0
    obtain ⟨a,ha⟩:=hv 1
    apply Submodule.mem_span_pair.mpr
    refine ⟨a,-b,?_⟩
    simp [fracSymplecticFormRat,ha,hb,zsmul_eq_mul]
    ring
theorem mul_mem_span_pair_iff {α:K} (hα:α ≠ 0) (β y:K) :
    α*y ∈ Submodule.span ℤ {α*β,α} <-> y ∈ Submodule.span ℤ {β,1}:=by
  constructor
  · intro h
    obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp h
    apply Submodule.mem_span_pair.mpr
    refine ⟨a,b,mul_left_cancel₀ hα ?_⟩
    calc
      α*(a • β+b • (1:K))=a • (α*β)+b • α:=by
        simp [zsmul_eq_mul]
        ring
      _=α*y:=hab
  · intro h
    obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp h
    apply Submodule.mem_span_pair.mpr
    refine ⟨a,b,?_⟩
    rw [<- hab]
    simp [zsmul_eq_mul]
    ring
theorem exists_fracSymplecticFormRat_eq [CharZero K] (hfin:Module.finrank ℚ K=2)
    {f:K →+* ℝ} {β:K} (hβ:Irrational (f β)) (x:K) :
    ∃ r:Fin 2 -> ℚ,x=fracSymplecticFormRat r β:=by
  have hli:LinearIndependent ℚ ![(1:K),β]:=by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [Rat.smul_def] at hab
    have hab':=congrArg f hab
    simp only [map_add,map_mul,map_ratCast,map_zero,mul_one] at hab'
    have hrel:(b:ℝ)*f β=((-a:ℚ):ℝ):=by
      rw [Rat.cast_neg]
      linarith
    obtain ⟨hb,ha⟩:=ratCast_eq_zero_of_irrational_mul hβ hrel
    exact ⟨by simpa using ha,hb⟩
  have hspan:Submodule.span ℚ ({(1:K),β}:Set K)=⊤:=by
    rw [<- show Set.range ![(1:K),β]=({(1:K),β}:Set K) by
      ext y
      simp [Set.range,Fin.exists_fin_two,eq_comm]]
    exact hli.span_eq_top_of_card_eq_finrank (by simpa using hfin.symm)
  have hx:x ∈ Submodule.span ℚ ({(1:K),β}:Set K):=by rw [hspan];trivial
  obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp hx
  refine ⟨![-a,b],?_⟩
  rw [<- hab]
  simp [fracSymplecticFormRat,Rat.smul_def]
  ring
public def IsPairMap (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) (β η γ:K):Prop :=
  (M 0 0:K)*β+(M 0 1:K)=η*γ /\ fltDenominator M β=η
theorem IsPairMap.first_row {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {β η γ:K}
    (h:IsPairMap M β η γ):(M 0 0:K)*β+(M 0 1:K)=η*γ:=h.1
theorem IsPairMap.denominator_eq {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {β η γ:K}
    (h:IsPairMap M β η γ):fltDenominator M β=η:=h.2
theorem IsPairMap.intro {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {β η γ:K}
    (h0:(M 0 0:K)*β+(M 0 1:K)=η*γ) (h1:fltDenominator M β=η) :
    IsPairMap M β η γ:=⟨h0,h1⟩
theorem IsPairMap.flt_eq {M:Matrix (Fin (2)) (Fin (2)) (ℤ)} {β η γ:K} (h:IsPairMap M β η γ)
    (hη:η ≠ 0):flt M β=γ:=by
  have hden:(M 1 0:K)*β+(M 1 1:K)=η:=h.denominator_eq
  rw [flt,h.first_row,hden]
  exact mul_div_cancel_left₀ γ hη
theorem exists_matrix_of_mul_mem_span {x β:K} (hxβ:x*β ∈ Submodule.span ℤ {β,1})
    (hx:x ∈ Submodule.span ℤ {β,1}) :
    ∃ M:Matrix (Fin (2)) (Fin (2)) (ℤ),
      x=fltDenominator M β /\ x*β=(M 0 0:K)*β+(M 0 1:K):=by
  obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp hxβ
  obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp hx
  refine ⟨!![a,b;c,d],?_,?_⟩
  · rw [<- hcd]
    simp [fltDenominator,zsmul_eq_mul]
  · rw [<- hab]
    simp [zsmul_eq_mul]
theorem det_eq_mul_of_fltDenominator_eq {f g:K →+* ℝ} {M:Matrix (Fin (2)) (Fin (2)) (ℤ)}
    {x β:K} (hβ:f β ≠ g β) (hx:x=fltDenominator M β)
    (hxβ:x*β=(M 0 0:K)*β+(M 0 1:K)):(M.det:ℝ)=f x*g x:=by
  have hxf:f x=(M 1 0:ℝ)*f β+M 1 1:=by
    simpa [fltDenominator] using congrArg f hx
  have hxg:g x=(M 1 0:ℝ)*g β+M 1 1:=by
    simpa [fltDenominator] using congrArg g hx
  have hxfβ:f x*f β=(M 0 0:ℝ)*f β+M 0 1:=by
    simpa using congrArg f hxβ
  have hxgβ:g x*g β=(M 0 0:ℝ)*g β+M 0 1:=by
    simpa using congrArg g hxβ
  have hcross :
      ((M 0 0:ℝ)*f β+M 0 1)*((M 1 0:ℝ)*g β+M 1 1) -
          ((M 0 0:ℝ)*g β+M 0 1)*((M 1 0:ℝ)*f β+M 1 1) =
        f x*g x*(f β - g β):=by
    rw [<- hxfβ,<- hxg,<- hxgβ,<- hxf]
    ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr hβ)
  rw [mul_comm (f β - g β),mul_comm (f β - g β)]
  rw [Matrix.det_fin_two]
  push_cast
  calc
    ((M 0 0:ℝ)*M 1 1 - (M 0 1:ℝ)*M 1 0)*(f β - g β) =
        ((M 0 0:ℝ)*f β+M 0 1)*((M 1 0:ℝ)*g β+M 1 1) -
          ((M 0 0:ℝ)*g β+M 0 1)*((M 1 0:ℝ)*f β+M 1 1):=by ring
    _=f x*g x*(f β - g β):=hcross
end SIC
end


-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
section -- SICs.Dilogarithm.Pseudolattice.Basic
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
public structure PseudolatticeBasis (F:RealQuadraticFieldData K) where
  tau:K
  scale:K
  other_lt:realEmbeddingAt K F.otherPlace tau < realEmbeddingAt K F.place tau
  scale_pos:F.IsTotallyPositive scale
namespace PseudolatticeBasis
variable {F:RealQuadraticFieldData K} (B:PseudolatticeBasis F)
public def submodule:Submodule ℤ K :=
  Submodule.span ℤ {B.scale*B.tau,B.scale}
public def beta:ℝ:=realEmbeddingAt K F.place B.tau
theorem scale_ne_zero:B.scale ≠ 0:=by
  exact B.scale_pos.ne_zero
theorem beta_irrational:Irrational B.beta:=by
  exact irrational_realEmbeddingAt_of_ne B.other_lt.ne'
theorem mem_submodule_iff (x:K) :
    x ∈ B.submodule <->
      ∃ v:Fin 2 -> ℚ,IsIntegralIndex v /\ x=B.scale*fracSymplecticFormRat v B.tau:=by
  exact mem_span_pair_iff_exists_fracSymplecticFormRat B.scale B.tau x
public def characteristic (x:K):Fin 2 -> ℚ :=
  Classical.choose
    (exists_fracSymplecticFormRat_eq F.finrank_eq_two B.beta_irrational (x / B.scale))
theorem fracSymplecticFormRat_characteristic (x:K) :
    fracSymplecticFormRat (B.characteristic x) B.tau=x / B.scale:=by
  exact (Classical.choose_spec
    (exists_fracSymplecticFormRat_eq F.finrank_eq_two B.beta_irrational
      (x / B.scale))).symm
theorem characteristic_eq_of_eq {x:K} {r:Fin 2 -> ℚ}
    (hr:fracSymplecticFormRat r B.tau=x / B.scale):B.characteristic x=r:=by
  have hpair:=(B.fracSymplecticFormRat_characteristic x).trans hr.symm
  have hreal:=congrArg (realEmbeddingAt K F.place) hpair
  simp only [map_fracSymplecticFormRat] at hreal
  have hrel :
      (((B.characteristic x 1 - r 1):ℚ):ℝ)*B.beta =
        (((B.characteristic x 0 - r 0):ℚ):ℝ):=by
    simp only [fracSymplecticFormRat,beta] at hreal ⊢
    push_cast
    linarith
  obtain ⟨h1,h0⟩:=ratCast_eq_zero_of_irrational_mul B.beta_irrational hrel
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
theorem characteristic_scale_fracSymplecticFormRat (s:Fin 2 -> ℚ) :
    B.characteristic (B.scale*fracSymplecticFormRat s B.tau)=s:=by
  apply B.characteristic_eq_of_eq
  simp [B.scale_ne_zero]
theorem characteristic_sub (x y:K) :
    B.characteristic (x - y)=B.characteristic x - B.characteristic y:=by
  apply B.characteristic_eq_of_eq
  rw [fracSymplecticFormRat_sub,B.fracSymplecticFormRat_characteristic,
    B.fracSymplecticFormRat_characteristic,sub_div]
theorem characteristic_add (x y:K) :
    B.characteristic (x+y)=B.characteristic x+B.characteristic y:=by
  apply B.characteristic_eq_of_eq
  rw [fracSymplecticFormRat_add,B.fracSymplecticFormRat_characteristic,
    B.fracSymplecticFormRat_characteristic,add_div]
theorem isIntegralIndex_characteristic_iff (x:K) :
    IsIntegralIndex (B.characteristic x) <-> x ∈ B.submodule:=by
  rw [B.mem_submodule_iff]
  constructor
  · intro hx
    exact ⟨B.characteristic x,hx,by
      rw [B.fracSymplecticFormRat_characteristic,mul_div_cancel₀ x B.scale_ne_zero]⟩
  · rintro ⟨v,hv,hval⟩
    convert (postTransparency:=.default) hv using 1
    apply B.characteristic_eq_of_eq
    rw [hval,mul_div_cancel_left₀ _ B.scale_ne_zero]
public structure IsPeriod (ε:K):Prop where
  mul_tau_mem:ε*B.tau ∈ Submodule.span ℤ {B.tau,1}
  mem:ε ∈ Submodule.span ℤ {B.tau,1}
  norm_one:Algebra.norm ℚ ε=1
  one_lt:1 < realEmbeddingAt K F.place ε
namespace IsPeriod
variable {B} {ε:K} (h:B.IsPeriod ε)
include h
theorem ne_zero:ε ≠ 0:=by
  intro he
  have:=h.one_lt
  simp [he] at this
  linarith
theorem other_eq_inv :
    realEmbeddingAt K F.otherPlace ε=(realEmbeddingAt K F.place ε)⁻¹:=by
  have hf:realEmbeddingAt K F.place ε ≠ 0:=ne_of_gt (zero_lt_one.trans h.one_lt)
  apply mul_left_cancel₀ hf
  rw [mul_inv_cancel₀ hf]
  simpa [h.norm_one] using F.mul_realEmbeddingAt_otherPlace_eq_norm ε
theorem mul_mem {x:K} (hx:x ∈ B.submodule):ε*x ∈ B.submodule:=by
  have hx':x / B.scale ∈ Submodule.span ℤ {B.tau,1} :=
    (mul_mem_span_pair_iff B.scale_ne_zero B.tau (x / B.scale)).mp
      (by simpa [PseudolatticeBasis.submodule,mul_div_cancel₀ x B.scale_ne_zero] using hx)
  obtain ⟨a,b,hab⟩:=Submodule.mem_span_pair.mp hx'
  have hprod:ε*(x / B.scale) ∈ Submodule.span ℤ {B.tau,1}:=by
    rw [<- hab]
    convert (postTransparency:=.default) (Submodule.span ℤ {B.tau,1}).add_mem
      ((Submodule.span ℤ {B.tau,1}).smul_mem a h.mul_tau_mem)
      ((Submodule.span ℤ {B.tau,1}).smul_mem b h.mem) using 1;
      simp [zsmul_eq_mul];ring
  have:=(mul_mem_span_pair_iff B.scale_ne_zero B.tau (ε*(x / B.scale))).mpr hprod
  convert (postTransparency:=.default) this using 1
  field_simp [B.scale_ne_zero]
theorem exists_matrix:∃ M:SL(2,ℤ),IsPairMap (M:Matrix (Fin (2)) (Fin (2)) (ℤ)) B.tau ε B.tau:=by
  obtain ⟨M,hden,hfirst⟩:=exists_matrix_of_mul_mem_span h.mul_tau_mem h.mem
  have hdetR:(M.det:ℝ)=1:=by
    rw [det_eq_mul_of_fltDenominator_eq B.other_lt.ne' hden hfirst,
      F.mul_realEmbeddingAt_otherPlace_eq_norm,h.norm_one]
    norm_num
  have hdet:M.det=1:=by exact_mod_cast hdetR
  exact ⟨⟨M,hdet⟩,IsPairMap.intro hfirst.symm hden.symm⟩
public def matrix:SL(2,ℤ):=Classical.choose h.exists_matrix
theorem isPairMap_matrix:IsPairMap (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) B.tau ε B.tau :=
  Classical.choose_spec h.exists_matrix
theorem fltDenominator_matrix :
    fltDenominator (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) B.beta=realEmbeddingAt K F.place ε:=by
  rw [beta,<- map_fltDenominator,h.isPairMap_matrix.denominator_eq]
theorem flt_matrix:flt (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) B.beta=B.beta:=by
  rw [beta,<- map_flt,h.isPairMap_matrix.flt_eq h.ne_zero]
theorem lowerLeft_pos:0 < (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:=by
  have hfirst :
      ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ)*B.beta +
        ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ)=realEmbeddingAt K F.place ε:=by
    simpa [fltDenominator] using h.fltDenominator_matrix
  have hsecond :
      ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ)*realEmbeddingAt K F.otherPlace B.tau +
        ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℝ)=realEmbeddingAt K F.otherPlace ε:=by
    have hmap:=congrArg (realEmbeddingAt K F.otherPlace)
      h.isPairMap_matrix.denominator_eq
    simpa [map_fltDenominator,fltDenominator] using hmap
  have hother:realEmbeddingAt K F.otherPlace ε < 1:=by
    rw [h.other_eq_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans h.one_lt)).mpr h.one_lt
  have hdiff:0 < ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ) *
      (B.beta - realEmbeddingAt K F.otherPlace B.tau):=by
    nlinarith [h.one_lt]
  have hc:0 < ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 0:ℝ) :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr B.other_lt)).mp hdiff
  exact_mod_cast hc
theorem isAttractiveFixedPoint:IsAttractiveFixedPoint h.matrix B.beta:=by
  exact ⟨B.beta_irrational,h.flt_matrix,
    h.fltDenominator_matrix.symm ▸ h.one_lt,h.lowerLeft_pos⟩
theorem inv_eq_matrix_trace :
    ε⁻¹=(((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1:ℤ):K) - ε:=by
  let M:Matrix (Fin (2)) (Fin (2)) (ℤ):=h.matrix
  have hden:ε=(M 1 0:K)*B.tau+(M 1 1:K):=by
    simpa [M,fltDenominator] using h.isPairMap_matrix.denominator_eq.symm
  have hfirst:(M 0 0:K)*B.tau+(M 0 1:K)=ε*B.tau :=
    h.isPairMap_matrix.first_row
  have hdet:(M 0 0:K)*(M 1 1:K) - (M 0 1:K)*(M 1 0:K)=1:=by
    have hd:M.det=1:=h.matrix.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hquad:ε ^ 2 - ((M 0 0+M 1 1:ℤ):K)*ε+1=0:=by
    push_cast
    linear_combination (ε - (M 0 0:K))*hden - (M 1 0:K)*hfirst - hdet
  change ε⁻¹=((M 0 0+M 1 1:ℤ):K) - ε
  apply mul_left_cancel₀ h.ne_zero
  rw [mul_inv_cancel₀ h.ne_zero]
  linear_combination hquad
theorem inv_mul_mem {x:K} (hx:x ∈ B.submodule):ε⁻¹*x ∈ B.submodule:=by
  have hmul:=h.mul_mem hx
  have htrace:=B.submodule.smul_mem
    ((h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 0 0+(h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) 1 1) hx
  convert (postTransparency:=.default) B.submodule.sub_mem htrace hmul using 1
  simp [h.inv_eq_matrix_trace,zsmul_eq_mul,sub_mul]
theorem characteristic_inv_mul (x:K) :
    B.characteristic (ε⁻¹*x)=ratVecAction (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) (B.characteristic x):=by
  have htrans:=fracSymplecticFormRat_ratVecAction (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ))
    (B.characteristic x) B.tau (by
      rw [h.isPairMap_matrix.denominator_eq]
      exact h.ne_zero)
  rw [h.isPairMap_matrix.flt_eq h.ne_zero,h.isPairMap_matrix.denominator_eq,
    h.matrix.det_coe,Int.cast_one,one_mul,
    B.fracSymplecticFormRat_characteristic] at htrans
  apply B.characteristic_eq_of_eq
  rw [htrans]
  field_simp [h.ne_zero,B.scale_ne_zero]
theorem mem_gammaSubgroup_characteristic_iff (x:K) :
    h.matrix ∈ gammaSubgroup (B.characteristic x) <-> (ε - 1)*x ∈ B.submodule:=by
  have hchar:B.characteristic ((ε⁻¹ - 1)*x) =
      ratVecAction (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) (B.characteristic x) - B.characteristic x:=by
    rw [sub_mul,one_mul,B.characteristic_sub,h.characteristic_inv_mul]
  have hgroup:h.matrix ∈ gammaSubgroup (B.characteristic x) <->
      (ε⁻¹ - 1)*x ∈ B.submodule:=by
    rw [<- B.isIntegralIndex_characteristic_iff,hchar]
    constructor
    · intro hm i
      obtain ⟨m,hi⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup hm i
      exact ⟨m,by simpa using hi⟩
    · exact mem_gammaSubgroup_of_isIntegralIndex
  rw [hgroup]
  constructor
  · intro hx
    have hm:=h.mul_mem hx
    have heq:ε*((ε⁻¹ - 1)*x)=-((ε - 1)*x):=by
      field_simp [h.ne_zero]
      ring
    rw [heq] at hm
    exact B.submodule.neg_mem_iff.mp hm
  · intro hx
    have hm:=h.inv_mul_mem hx
    have heq:ε⁻¹*((ε - 1)*x)=-((ε⁻¹ - 1)*x):=by
      field_simp [h.ne_zero]
      ring
    rw [heq] at hm
    exact B.submodule.neg_mem_iff.mp hm
end IsPeriod
variable {A:SL(2,ℤ)} {τ:K}
theorem isPairMap_of_isAttractiveFixedPoint
    (hA:IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    IsPairMap (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ (fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) τ:=by
  have hfix:flt (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ=τ :=
    (realEmbeddingAt K F.place).injective (by
      rw [map_flt]
      exact hA.flt_eq)
  have hden:fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0:=by
    intro hz
    have hr:=hA.one_lt_fltDenominator
    rw [<- map_fltDenominator,hz,map_zero] at hr
    norm_num at hr
  apply IsPairMap.intro
  · have:=(div_eq_iff hden).mp hfix
    simpa [flt,fltDenominator,mul_comm] using this
  · rfl
theorem realEmbeddingAt_ne_other_of_isAttractiveFixedPoint
    (hA:IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    realEmbeddingAt K F.place τ ≠ realEmbeddingAt K F.otherPlace τ:=by
  intro heq
  have htrace:=F.add_realEmbeddingAt_otherPlace_eq_trace τ
  rw [<- heq] at htrace
  have hrat:realEmbeddingAt K F.place τ=((Algebra.trace ℚ K τ / 2:ℚ):ℝ):=by
    push_cast
    linarith
  exact hA.irrational ⟨_,hrat.symm⟩
public def ofAttractiveFixedPoint (hA:IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    PseudolatticeBasis F where
  tau:=τ
  scale:=1
  other_lt:=by
    let ε:K:=fltDenominator (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
    have hpair:IsPairMap (A:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ε τ :=
      isPairMap_of_isAttractiveFixedPoint hA
    have hprod:realEmbeddingAt K F.place ε*realEmbeddingAt K F.otherPlace ε=1:=by
      have hdet:=det_eq_mul_of_fltDenominator_eq
        (realEmbeddingAt_ne_other_of_isAttractiveFixedPoint hA)
        hpair.denominator_eq.symm hpair.first_row.symm
      rw [Matrix.SpecialLinearGroup.det_coe] at hdet
      norm_num at hdet
      exact hdet.symm
    have hfirst:1 < realEmbeddingAt K F.place ε:=by
      simpa [ε,map_fltDenominator] using hA.one_lt_fltDenominator
    have hother:realEmbeddingAt K F.otherPlace ε =
        (realEmbeddingAt K F.place ε)⁻¹:=by
      apply mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans hfirst))
      rw [mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans hfirst))]
      exact hprod
    have hsecond_lt:realEmbeddingAt K F.otherPlace ε < 1:=by
      rw [hother]
      exact (inv_lt_one₀ (zero_lt_one.trans hfirst)).mpr hfirst
    have hfirst_eq:realEmbeddingAt K F.place ε =
        (A 1 0:ℝ)*realEmbeddingAt K F.place τ+A 1 1:=by
      simp [ε,fltDenominator]
    have hsecond_eq:realEmbeddingAt K F.otherPlace ε =
        (A 1 0:ℝ)*realEmbeddingAt K F.otherPlace τ+A 1 1:=by
      simp [ε,fltDenominator]
    have hc:(0:ℝ) < A 1 0:=by exact_mod_cast hA.lowerLeft_pos
    have hdiff:0 < (A 1 0:ℝ) *
        (realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ):=by
      nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hc).mp hdiff)
  scale_pos:=by
    exact ⟨by simp,by simp⟩
end PseudolatticeBasis
variable {F:RealQuadraticFieldData K} {B:PseudolatticeBasis F} {ε:K}
public def pseudolatticeDilog (h:B.IsPeriod ε) (x:K):ℂ :=
  finiteDilogValue h.matrix B.beta (B.characteristic x)
public def pseudolatticeGaussian (h:B.IsPeriod ε) (x:K):ℂ :=
  thetaCharacter (B.characteristic x) (h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ))
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.Homothety
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K}
namespace PseudolatticeBasis
variable (B:PseudolatticeBasis F)
public def smul (c:K) (hc:F.IsTotallyPositive c):PseudolatticeBasis F where
  tau:=B.tau
  scale:=c*B.scale
  other_lt:=B.other_lt
  scale_pos:=hc.mul B.scale_pos
variable {B}
theorem IsPeriod.smul {ε:K} (h:B.IsPeriod ε) (c:K) (hc:F.IsTotallyPositive c) :
    (B.smul c hc).IsPeriod ε :=
  ⟨h.mul_tau_mem,h.mem,h.norm_one,h.one_lt⟩
end PseudolatticeBasis
namespace PseudolatticeBasis
end PseudolatticeBasis
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.Conjugation
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K} {B:PseudolatticeBasis F} {ε:K}
end SIC
end
end
section -- SICs.Cocycle.Word.Faddeev
noncomputable section
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordBoundary
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
public def FaddeevWordPeriodsSlitPlane (bs:List ℤ) (τ:ℂ):Prop :=
  ∀ w ∈ bs.tail.tails,fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ≠ 0 /\
    flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ ∈ Complex.slitPlane
public def FaddeevWordGammaRegular:List ℤ -> ℤ -> ℤ -> ℂ -> ℂ -> Prop
  | [],_,_,_,_ => True
  | [_],m,n,z,τ => barnesDoubleGammaInv (τ - (z+m*τ - n)) 1 τ ≠ 0
  | _ :: b :: bs,m,n,z,τ =>
      barnesDoubleGammaInv (flt (letterWord (b :: bs):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ -
          (z / fltDenominator (letterWord (b :: bs):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - n)) 1
          (flt (letterWord (b :: bs):Matrix (Fin (2)) (Fin (2)) (ℤ)) τ) ≠ 0 /\
        FaddeevWordGammaRegular (b :: bs) m 0 z τ
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordDivisor
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordContinuation
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
public def faddeevWordContinued (bs:List ℤ) (m n:ℤ) (z τ:ℂ):ℂ :=
  toMeromorphicNFAt (fun w => faddeevWord bs m n w τ) z z
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordShift
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordLatticeValues
noncomputable section
open Complex Filter Topology
open scoped MatrixGroups
namespace SIC
public def faddeevWordDiagonalRatio (ε τ:ℂ) (j:ℤ) (w:ℂ):ℂ :=
  if 0 <= j then
    ∏ i ∈ Finset.range j.toNat,
      (1 - Complex.exp (2*Real.pi*I*(w / ε+i*τ))) /
        (1 - Complex.exp (2*Real.pi*I*(w+i*τ)))
  else
    ∏ i ∈ Finset.range (-j).toNat,
      (1 - Complex.exp (2*Real.pi*I*(w - ((i:ℂ)+1)*τ))) /
        (1 - Complex.exp (2*Real.pi*I*(w / ε - ((i:ℂ)+1)*τ)))
public def wordDiagonalNumerator (ε τ:ℂ) (i:ℤ) (w:ℂ):ℂ :=
  1 - Complex.exp (2*Real.pi*I*(w / ε+i*τ))
public def wordDiagonalDenominator (τ:ℂ) (i:ℤ) (w:ℂ):ℂ :=
  1 - Complex.exp (2*Real.pi*I*(w+i*τ))
end SIC
end
end
section -- SICs.Dilogarithm.FaddeevWord
noncomputable section
open Filter Topology
open scoped MatrixGroups
namespace SIC
variable {bs:List ℤ} {τ:ℝ}
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordReflection
noncomputable section
open ModularGroup
open scoped MatrixGroups
namespace SIC
public def faddeevReflectionExponent (γ:SL(2,ℤ)) (m n:ℤ) (z τ:ℂ):ℂ :=
  -(1 / 2:ℂ) *
    ((γ 1 0:ℂ)*z ^ 2 / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ +
      (2*(m:ℂ)+1 - (2*(n:ℂ)+1) / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)*z +
      ((m:ℂ) ^ 2+m+1 / 6)*τ - ((n:ℂ) ^ 2+n+1 / 6)*flt (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)
public def reflectionQuadratic (A B C D m n z τ:ℂ):ℂ :=
  -(C*z ^ 2 / (C*τ+D) +
      (2*m+1 - (2*n+1) / (C*τ+D))*z +
      (m ^ 2+m+1 / 6)*τ -
      (n ^ 2+n+1 / 6)*((A*τ+B) / (C*τ+D)))
public def reflectionPairBracket (x τ:ℂ):ℂ :=
  -(x ^ 2 / τ+(1 - τ⁻¹)*x+(τ+τ⁻¹) / 6 - 1 / 2)
public def reflectionWordKernel (w:List ℤ) (m n:ℤ) (z τ:ℂ):ℂ :=
  Complex.exp (2*Real.pi*Complex.I *
      faddeevReflectionExponent (letterWord w) m n z τ) *
    Complex.exp (-(Real.pi:ℂ)*Complex.I *
      (((w.sum:ℤ):ℂ) - 3*w.length) / 6)
public def reflectionFirstPair (w:List ℤ) (n:ℤ) (z τ:ℂ):ℂ :=
  Complex.exp ((Real.pi:ℂ)*Complex.I *
    reflectionPairBracket
      (z / fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - n)
      (flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ))
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordAsymptotics
noncomputable section
open Complex Real Set Filter
open scoped MatrixGroups
namespace SIC
public def FaddeevWordPeriodsPos (bs:List ℤ) (τ:ℝ):Prop :=
  ∀ w ∈ bs.tail.tails,0 < fltDenominator (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /\
    0 < flt (letterWord w:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ
theorem FaddeevWordPeriodsPos.fltDenominator_pos {bs:List ℤ} {τ:ℝ}
    (h:FaddeevWordPeriodsPos bs τ) (hbs:bs ≠ []) :
    0 < fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ:=by
  obtain ⟨a,w,rfl⟩:=List.exists_cons_of_ne_nil hbs
  have hw:=h w (by simp)
  rw [fltDenominator_letterWord_cons a w hw.1.ne']
  exact mul_pos hw.2 hw.1
public def wordFactorLowerNormalizer (x t:ℂ):ℂ :=
  Complex.exp (-Real.pi*I *
    (x ^ 2 / t - (1 - t⁻¹)*x+(t+t⁻¹) / 6 - 1 / 2))
public def wordLowerAsymptote (bs:List ℤ) (m n:ℤ) (z τ:ℂ):ℂ :=
  (-1:ℂ) ^ (m+n)*reflectionWordKernel bs (-m) (-n) (-z) τ
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.Kernel
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermWordKernel (bs:List ℤ) (ℓ p:ℤ) (w y τ:ℂ) (m:ℤ) (z:ℂ):ℂ :=
  faddeevWord bs (m+1) 0 z τ / faddeevWord bs (m+p) 0 (z+y) τ *
    Complex.exp (2*Real.pi*I *
      ((((letterWord bs 1 0:ℤ):ℂ)*z+fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*m) *
          w / fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ*(z+m*τ)))
public def fiveTermWordIntegralSum (bs:List ℤ) (ℓ p:ℤ) (w y τ:ℂ)
    (x:FiveTermIndex (letterWord bs) -> ℝ):ℂ :=
  ∑ m:FiveTermIndex (letterWord bs),
    I*∫ t:ℝ,fiveTermWordKernel bs ℓ p w y τ ((m:ℕ):ℤ) ((x m:ℂ)+t*I)
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Parameters
noncomputable section
open Complex
open scoped MatrixGroups
namespace SIC
public structure IsLetterWordFixedPoint (bs:List ℤ) (τ:ℝ):Prop where
  ne_nil:bs ≠ []
  two_le:∀ b ∈ bs.tail,2 ≤ b
  fixedPoint:IsAttractiveFixedPoint (letterWord bs) τ
public def fiveTermLatticeArgument (γ:SL(2,ℤ)) (τ:ℝ) (u₁ u₂:ℤ):ℝ :=
  ((u₁:ℝ)*τ+u₂) / ((fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ)⁻¹ - 1)
public def fiveTermLatticeIndex (γ:SL(2,ℤ)) (u₁ u₂:ℤ):ℤ :=
  (1 - γ 1 1)*u₁+γ 1 0*u₂
public abbrev fiveTermCharacteristicResidue (γ:SL(2,ℤ)) (u₁ u₂:ℤ) :
    Fin 2 -> ZMod (finiteDilogOrder γ) :=
  latticeCharacteristic γ (finiteDilogOrder γ) ![-u₂,u₁]
public def fiveTermRationalCharacteristic (γ:SL(2,ℤ)) (u₁ u₂:ℤ):Fin 2 -> ℚ :=
  latticeCharacteristicLift γ (finiteDilogOrder γ) ![-u₂,u₁]
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.ResidueKernel
noncomputable section
open Complex Filter
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermPoleFactor (γ:SL(2,ℤ)) (τ:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  Complex.exp (2*Real.pi*I*(z / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ))) -
    Complex.exp (2*Real.pi*I*(z+m*(τ:ℂ)))
public def fiveTermWordResidueKernel (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  fiveTermWordKernel bs ℓ p w y τ m z *
    (1 - Complex.exp (2*Real.pi*I*(z+m*(τ:ℂ)))) /
      fiveTermPoleFactor (letterWord bs) τ m z
public def fiveTermWordKernelResidue (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ) (m:ℤ) (z:ℂ):ℂ :=
  fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
      (2*Real.pi*I*(1 - fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ))) *
    Complex.exp (2*Real.pi*I *
      (-z / fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) +
        ((((letterWord bs 1 0:ℤ):ℂ)*z +
            fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)*m)*w /
          fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)+ℓ*(z+m*(τ:ℂ))))) *
    (faddeevWordContinued bs m 0 z τ / faddeevWordContinued bs (m+p) 0 (z+y) τ)
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Telescoping
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology MatrixGroups Fin.IntCast
namespace SIC
public def fiveTermBracket (γ:SL(2,ℤ)) (τ:ℝ) (p:ℤ) (y:ℂ) (m:ℤ) (z:ℂ):ℂ :=
  (1 - Complex.exp (2*Real.pi*I*(z / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)))) *
      (1 - Complex.exp (2*Real.pi*I*(z+y+(m+p)*(τ:ℂ)))) /
    ((1 - Complex.exp (2*Real.pi*I*(z+m*(τ:ℂ)))) *
      (1 - Complex.exp (2*Real.pi*I*((z+y) / fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)))))
public def fiveTermWordDifferenceKernel (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ) (m:ℤ) (z:ℂ) :
    ℂ :=
  (1 - Complex.exp (2*Real.pi*I*(y+p*(τ:ℂ)))) *
    (faddeevWord bs (m+1) 0 z τ / faddeevWord bs (m+p) 1 (z+y) τ) *
      Complex.exp (2*Real.pi*I *
        ((((letterWord bs 1 0:ℤ):ℂ)*z +
            fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)*m)*w /
          fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)+ℓ*(z+m*(τ:ℂ))))
public def fiveTermWordResidueSum (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ) (z:ℂ):ℂ :=
  ∑ m:FiveTermIndex (letterWord bs),
    fiveTermWordResidueKernel bs ℓ p w y τ ((m:ℕ):ℤ)
      (z - ((m:ℕ):ℂ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
        ((letterWord bs 1 0:ℤ):ℂ))
public def fiveTermWordDifferenceSum (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ) (z:ℂ):ℂ :=
  ∑ m:FiveTermIndex (letterWord bs),
    fiveTermWordDifferenceKernel bs ℓ p w y τ ((m:ℕ):ℤ)
      (z - ((m:ℕ):ℂ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
        ((letterWord bs 1 0:ℤ):ℂ))
public def wordPhase (bs:List ℤ) (ℓ m:ℤ) (w:ℂ) (τ:ℝ) (z:ℂ):ℂ :=
  ((((letterWord bs 1 0:ℤ):ℂ)*z +
      fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)*m)*w /
    fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)+ℓ*(z+m*(τ:ℂ)))
public def wordContourShift (bs:List ℤ) (τ:ℝ) (M:ℤ):ℂ :=
  ((letterWord bs 0 0:ℤ):ℂ)*(τ:ℂ)+((letterWord bs 0 1:ℤ):ℂ) -
    M*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ)
public def wordReindex {bs:List ℤ} {τ:ℝ} (h:IsLetterWordFixedPoint bs τ) :
    FiveTermIndex (letterWord bs) ≃ FiveTermIndex (letterWord bs) :=
  letI:NeZero (letterWord bs 1 0).toNat :=
    ⟨by have:=h.fixedPoint.lowerLeft_pos;omega⟩
  Equiv.addRight (((letterWord bs 0 0 - 1:ℤ):FiveTermIndex (letterWord bs)))
public def wordCommonResidue (bs:List ℤ) (ℓ p:ℤ) (w y:ℂ) (τ:ℝ)
    (m:FiveTermIndex (letterWord bs)) (z:ℂ):ℂ :=
  fiveTermWordResidueKernel bs ℓ p w y τ ((m:ℕ):ℤ)
    (z - ((m:ℕ):ℂ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
      ((letterWord bs 1 0:ℤ):ℂ))
public def wordCommonBracket (bs:List ℤ) (p:ℤ) (y:ℂ) (τ:ℝ)
    (m:FiveTermIndex (letterWord bs)) (z:ℂ):ℂ :=
  fiveTermBracket (letterWord bs) τ p y ((m:ℕ):ℤ)
    (z - ((m:ℕ):ℂ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
      ((letterWord bs 1 0:ℤ):ℂ))
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.Bounds
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermWordPhase (bs:List ℤ) (ℓ:ℤ) (w:ℂ) (m:ℤ)
    (z τ:ℂ):ℂ :=
  2*Real.pi*I *
    ((((letterWord bs 1 0:ℤ):ℂ)*z +
        fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ*m)*w /
      fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ*(z+m*τ))
public def fiveTermWordPhaseCoeff (bs:List ℤ) (ℓ:ℤ) (w τ:ℂ):ℂ :=
  2*Real.pi*I *
    (((letterWord bs 1 0:ℤ):ℂ)*w /
      fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ)
public def fiveTermWordReflectedPhase (bs:List ℤ) (ℓ p m:ℤ)
    (w y z τ:ℂ):ℂ :=
  2*Real.pi*I *
      (faddeevReflectionExponent (letterWord bs) (-(m+1)) 0 (-z) τ -
        faddeevReflectionExponent (letterWord bs) (-(m+p)) 0 (-(z+y)) τ) +
    fiveTermWordPhase bs ℓ w m z τ
public def fiveTermWordReflectedPhaseCoeff (bs:List ℤ) (ℓ p:ℤ)
    (w y τ:ℂ):ℂ :=
  2*Real.pi*I *
    (((letterWord bs 1 0:ℤ):ℂ)*(w+y) /
      fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ+ℓ+p - 1)
public def fiveTermWordReflectionFactor (bs:List ℤ) (k:ℤ) (z τ:ℂ):ℂ :=
  (-1:ℂ) ^ k*Complex.exp (2*Real.pi*I *
      faddeevReflectionExponent (letterWord bs) (-k) 0 (-z) τ) *
    Complex.exp (-(Real.pi:ℂ)*I *
      (((bs.sum:ℤ):ℂ) - 3*bs.length) / 6)
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.ResidueBounds
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public structure IsFiveTermResidueCrossing (γ:SL(2,ℤ)) (τ:ℝ) (m:ℤ) (y x:ℝ):Prop where
  lattice:IsRegularPeriodLatticeCrossing τ y x
  pole:∀ k:ℤ,x ≠ fiveTermLatticeArgument γ τ m k
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.ClosedForm
noncomputable section
open Complex Filter Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermWordClosedForm (bs:List ℤ) (ℓ p:ℤ) (w y τ:ℂ):ℂ :=
  faddeevWord bs 0 0 0 τ *
    (faddeevWord bs (p+ℓ) 0 (w+y) τ /
      (faddeevWord bs p 0 y τ*faddeevWord bs ℓ 1 w τ))
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Shifted
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermShiftedParameter (γ:SL(2,ℤ)) (τ y:ℝ):ℝ :=
  y+((γ 0 0:ℝ)*τ+γ 0 1)
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.Boundary
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.Improper
noncomputable section
open Complex Filter Topology MeasureTheory Set
open scoped MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.SpecialFunctions.Faddeev.WordFiveTerm.Identity
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.CrossedIdentity
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.ClassWindow
noncomputable section
open scoped MatrixGroups
namespace SIC
public def fiveTermWindow (γ:SL(2,ℤ)) (a:ℤ):Finset (ℤ × ℤ) :=
  ((Finset.Ico (0:ℤ) (γ 1 0)) ×ˢ
      (Finset.Icc (-(|a|+|1 - γ 1 1| * γ 1 0+finiteDilogOrder γ))
        (|a|+|1 - γ 1 1| * γ 1 0+finiteDilogOrder γ))).filter
    (fun x => a <= fiveTermLatticeIndex γ x.1 x.2 /\
      fiveTermLatticeIndex γ x.1 x.2 < a+finiteDilogOrder γ)
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Strip
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermStripPolePosition (γ:SL(2,ℤ)) (τ:ℝ) (m k:ℤ):ℂ :=
  (fiveTermLatticeArgument γ τ m k +
    (m:ℝ)*fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ / (γ 1 0:ℝ):ℝ)
public def fiveTermWindowResidueFiber (bs:List ℤ) (τ:ℝ) (a ℓ p:ℤ) (w y:ℝ)
    (m:FiveTermIndex (letterWord bs)) (s:ℂ):ℂ :=
  ∑ mk ∈ fiveTermWindow (letterWord bs) a with
    mk.1=((m:ℕ):ℤ) /\
      fiveTermStripPolePosition (letterWord bs) τ mk.1 mk.2=s,
    fiveTermWordKernelResidue bs ℓ p w y τ mk.1
      (fiveTermLatticeArgument (letterWord bs) τ mk.1 mk.2)
end SIC
end
end


-- === SRC: wp-zauner-s-conjecture.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
section -- SICs.Dilogarithm.FiveTerm.CrossedStrip
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def wordCrossedKernelPoleSet (γ:SL(2,ℤ)) (τ:ℝ)
    (v₁ v₂:ℤ):Finset ℂ :=
  (fiveTermWindow γ (-(finiteDilogOrder γ:ℤ) - fiveTermLatticeIndex γ v₁ v₂)).image
    (fun mk => fiveTermStripPolePosition γ τ mk.1 mk.2)
public def wordCrossedProductPoleSet (γ:SL(2,ℤ)) (τ:ℝ)
    (F:Finset ℤ):Finset ℂ :=
  (F.filter (0 < ·)).image (fun (j:ℤ) =>
    (((fltDenominator (γ:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ - 1) / (γ 1 0:ℝ) +
      (j:ℝ) / (γ 1 0:ℝ)):ℂ))
public abbrev wordCrossedResidueFiber (bs:List ℤ) (τ:ℝ)
    (ℓ v₁ v₂:ℤ) (w:ℝ) (m:FiveTermIndex (letterWord bs)) (s:ℂ):ℂ :=
  fiveTermWindowResidueFiber bs τ
    (-(finiteDilogOrder (letterWord bs):ℤ) -
      fiveTermLatticeIndex (letterWord bs) v₁ v₂)
    ℓ v₁ w (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) m s
public def wordCrossedResidueAtPosition (bs:List ℤ) (τ:ℝ)
    (ℓ v₁ v₂:ℤ) (w:ℝ) (s:ℂ):ℂ:=by
  classical
  exact ∑ m:FiveTermIndex (letterWord bs),
    if h:∃ k:ℤ,
      s=fiveTermStripPolePosition (letterWord bs) τ ((m:ℕ):ℤ) k then
      fiveTermWordKernelResidue bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ ((m:ℕ):ℤ)
        (s - ((m:ℕ):ℂ) *
          fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) (τ:ℂ) /
            (letterWord bs 1 0:ℂ))
    else 0
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Relation
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
public def fiveTermWordBadPoint (bs:List ℤ) (τ y y':ℝ)
    (q:FiveTermIndex (letterWord bs) × (Fin 4 × (ℤ × ℤ))):ℝ :=
  let s:=((q.1:ℕ):ℝ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
    (letterWord bs 1 0:ℝ)
  let z:=(q.2.2.1:ℝ)+(q.2.2.2:ℝ)*τ
  if q.2.1=0 then s+z else
    if q.2.1=1 then s+z - y else
      if q.2.1=2 then s+z - y' else
        s+fiveTermLatticeArgument (letterWord bs) τ ((q.1:ℕ):ℤ) q.2.2.1
public def fiveTermWordCrossingAvoids (bs:List ℤ) (τ y y' x:ℝ):Prop :=
  ∀ m:FiveTermIndex (letterWord bs),
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
      (letterWord bs 1 0:ℝ) ≠ (n:ℝ)+(k:ℝ)*τ) /\
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
      (letterWord bs 1 0:ℝ)+y ≠ (n:ℝ)+(k:ℝ)*τ) /\
    (∀ n k:ℤ,x - ((m:ℕ):ℝ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
      (letterWord bs 1 0:ℝ)+y' ≠ (n:ℝ)+(k:ℝ)*τ) /\
    (∀ k:ℤ,x - ((m:ℕ):ℝ)*fltDenominator (letterWord bs:Matrix (Fin (2)) (Fin (2)) (ℤ)) τ /
      (letterWord bs 1 0:ℝ) ≠
        fiveTermLatticeArgument (letterWord bs) τ ((m:ℕ):ℤ) k)
end SIC
end
end
section -- SICs.Dilogarithm.FiveTerm.Conjugation
noncomputable section
open Complex
open scoped MatrixGroups
namespace SIC
public def FiniteDilogFiveTerm (A:SL(2,ℤ)) (τ:ℝ) [NeZero (finiteDilogOrder A)]:Prop :=
  ∀ u ∈ finiteDilogGroup A,∀ v ∈ finiteDilogGroup A,(u,v) ≠ (0,0) ->
    (1 / (Real.sqrt (finiteDilogOrder A):ℂ)) *
        ∑ x:finiteDilogGroup A,
          fixedBicharacter A (finiteDilogOrder A) x u *
            (finiteDilogE A τ x / finiteDilogEMinus A τ (x+v)) =
      finiteDilogE A τ (u+v) / (finiteDilogEMinus A τ u*finiteDilogEMinus A τ v)
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.Group
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K} {B:PseudolatticeBasis F} {ε:K}
namespace PseudolatticeBasis.IsPeriod
variable (h:B.IsPeriod ε)
public def residue (x:K):Fin 2 -> ZMod (finiteDilogOrder h.matrix) :=
  fun i => ((⌊(finiteDilogOrder h.matrix:ℚ)*B.characteristic x i⌋:ℤ):ZMod _)
theorem isIntegralIndex_order_mul_characteristic {x:K} (hx:(ε - 1)*x ∈ B.submodule) :
    IsIntegralIndex (fun i => (finiteDilogOrder h.matrix:ℚ)*B.characteristic x i):=by
  let M:Matrix (Fin (2)) (Fin (2)) (ℤ):=(h.matrix:Matrix (Fin (2)) (Fin (2)) (ℤ)) - 1
  let r:=B.characteristic x
  obtain ⟨k₀,hk₀⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) 0
  obtain ⟨k₁,hk₁⟩:=ratVecAction_sub_intVec_of_mem_gammaSubgroup
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) 1
  have h₀:(M 0 0:ℚ)*r 0+(M 0 1:ℚ)*r 1=k₀:=by
    simp only [M,r,ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.map_apply,Matrix.sub_apply,Matrix.one_apply] at hk₀ ⊢
    push_cast at hk₀ ⊢
    linear_combination hk₀
  have h₁:(M 1 0:ℚ)*r 0+(M 1 1:ℚ)*r 1=k₁:=by
    simp only [M,r,ratVecAction,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.map_apply,Matrix.sub_apply,Matrix.one_apply] at hk₁ ⊢
    push_cast at hk₁ ⊢
    linear_combination hk₁
  have hdet:(M 0 0:ℚ)*M 1 1 - (M 0 1:ℚ)*M 1 0 =
      -(finiteDilogOrder h.matrix:ℚ):=by
    have hd:=det_sub_one_eq_neg_finiteDilogOrder h.isAttractiveFixedPoint
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  intro i
  fin_cases i
  · refine ⟨-(M 1 1*k₀)+M 0 1*k₁,?_⟩
    dsimp only
    push_cast
    linear_combination (M 0 1:ℚ)*h₁ - (M 1 1:ℚ)*h₀+r 0*hdet
  · refine ⟨M 1 0*k₀ - M 0 0*k₁,?_⟩
    dsimp only
    push_cast
    linear_combination (M 1 0:ℚ)*h₀ - (M 0 0:ℚ)*h₁+r 1*hdet
theorem isIntegralIndex_zmodCharacteristic_residue_sub {x:K}
    (hx:(ε - 1)*x ∈ B.submodule) :
    IsIntegralIndex
      (zmodCharacteristic (finiteDilogOrder h.matrix) (h.residue x) - B.characteristic x):=by
  let N:=finiteDilogOrder h.matrix
  have:NeZero N:=finiteDilogOrder_neZero h.isAttractiveFixedPoint
  choose k hk using h.isIntegralIndex_order_mul_characteristic hx
  have hres:h.residue x=fun i => (k i:ZMod N):=by
    funext i
    simp only [residue]
    have hki:=hk i
    change (N:ℚ)*B.characteristic x i=(k i:ℚ) at hki
    rw [hki,Int.floor_intCast]
  have hq:(fun i => (k i:ℚ) / N)=B.characteristic x:=by
    funext i
    have hn:(N:ℚ) ≠ 0:=by exact_mod_cast (NeZero.ne N)
    have hki:=hk i
    change (N:ℚ)*B.characteristic x i=(k i:ℚ) at hki
    simp only [<- hki]
    field_simp
  simpa only [hres,hq] using isIntegralIndex_zmodCharacteristic_intCast_sub N k
theorem residue_mem {x:K} (hx:(ε - 1)*x ∈ B.submodule) :
    h.residue x ∈ finiteDilogGroup h.matrix:=by
  apply (mem_finiteDilogGroup_iff h.isAttractiveFixedPoint _).mpr
  exact mem_gammaSubgroup_of_isIntegralIndex_sub
    (h.isIntegralIndex_zmodCharacteristic_residue_sub hx)
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx)
theorem residue_add {x y:K} (hx:(ε - 1)*x ∈ B.submodule) (hy:(ε - 1)*y ∈ B.submodule) :
    h.residue (x+y)=h.residue x+h.residue y:=by
  funext i
  obtain ⟨a,ha⟩:=h.isIntegralIndex_order_mul_characteristic hx i
  obtain ⟨b,hb⟩:=h.isIntegralIndex_order_mul_characteristic hy i
  change (finiteDilogOrder h.matrix:ℚ)*B.characteristic x i=(a:ℚ) at ha
  change (finiteDilogOrder h.matrix:ℚ)*B.characteristic y i=(b:ℚ) at hb
  simp only [residue,Pi.add_apply,B.characteristic_add,mul_add]
  rw [ha,hb,<- Int.cast_add,Int.floor_intCast]
  simp
theorem residue_eq_zero_iff {x:K} (hx:(ε - 1)*x ∈ B.submodule) :
    h.residue x=0 <-> x ∈ B.submodule:=by
  rw [<- B.isIntegralIndex_characteristic_iff]
  have:NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  exact ((isIntegralIndex_zmodCharacteristic_iff _ (h.residue x)).symm).trans
    (isIntegralIndex_iff_of_isIntegralIndex_sub
      (h.isIntegralIndex_zmodCharacteristic_residue_sub hx))
theorem exists_residue_eq {y:Fin 2 -> ZMod (finiteDilogOrder h.matrix)}
    (hy:y ∈ finiteDilogGroup h.matrix) :
    ∃ x:K,(ε - 1)*x ∈ B.submodule /\ h.residue x=y:=by
  let r:=zmodCharacteristic (finiteDilogOrder h.matrix) y
  let x:=B.scale*fracSymplecticFormRat r B.tau
  have hc:B.characteristic x=r:=B.characteristic_scale_fracSymplecticFormRat r
  have hx:(ε - 1)*x ∈ B.submodule:=by
    apply (h.mem_gammaSubgroup_characteristic_iff x).mp
    rw [hc]
    exact (mem_finiteDilogGroup_iff h.isAttractiveFixedPoint y).mp hy
  refine ⟨x,hx,?_⟩
  have:NeZero (finiteDilogOrder h.matrix) :=
    finiteDilogOrder_neZero h.isAttractiveFixedPoint
  apply eq_of_isIntegralIndex_zmodCharacteristic_sub (finiteDilogOrder h.matrix)
  simpa only [hc,r] using h.isIntegralIndex_zmodCharacteristic_residue_sub hx
end PseudolatticeBasis.IsPeriod
variable (h:B.IsPeriod ε)
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.GroupMaps
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K}
namespace PseudolatticeBasis
public def torsionLattice (B:PseudolatticeBasis F) (ε:K):Submodule ℤ K :=
  B.submodule.comap (LinearMap.mulLeft ℤ (ε - 1))
theorem torsionLattice_mono {B B':PseudolatticeBasis F} {ε:K}
    (hle:B.submodule <= B'.submodule):B.torsionLattice ε <= B'.torsionLattice ε:=by
  exact Submodule.comap_mono hle
theorem mul_mem_torsionLattice {B B₀:PseudolatticeBasis F} {ε α:K}
    (hI:∀ y,y ∈ B.submodule <-> ∃ z ∈ B₀.submodule,y=α*z) {x:K}
    (hx:x ∈ B₀.torsionLattice ε):α*x ∈ B.torsionLattice ε:=by
  apply (hI _).2
  refine ⟨(ε - 1)*x,hx,?_⟩
  change (ε - 1)*(α*x)=α*((ε - 1)*x)
  ring
public def torsionMulEquiv {B B₀:PseudolatticeBasis F} {ε α:K} (hα:α ≠ 0)
    (hI:∀ y,y ∈ B.submodule <-> ∃ z ∈ B₀.submodule,y=α*z) :
    B₀.torsionLattice ε ≃+ B.torsionLattice ε:=by
  have hback {y:K} (hy:y ∈ B.torsionLattice ε) :
      α⁻¹*y ∈ B₀.torsionLattice ε:=by
    obtain ⟨z,hz,heq⟩:=(hI _).1 hy
    change (ε - 1)*y=α*z at heq
    change (ε - 1)*(α⁻¹*y) ∈ B₀.submodule
    have heq':(ε - 1)*(α⁻¹*y)=z:=by
      calc
        (ε - 1)*(α⁻¹*y)=α⁻¹*((ε - 1)*y):=by ring
        _=z:=by rw [heq];simp [hα]
    rw [heq']
    exact hz
  refine {
    toFun:=fun x => ⟨α*x,mul_mem_torsionLattice hI x.2⟩
    invFun:=fun y => ⟨α⁻¹*y,hback y.2⟩
    left_inv:=?_
    right_inv:=?_
    map_add':=?_
  }
  · intro x
    apply Subtype.ext
    change α⁻¹*(α*(x:K))=x
    simp [hα]
  · intro y
    apply Subtype.ext
    change α*(α⁻¹*(y:K))=y
    simp [hα]
  · intro x y
    apply Subtype.ext
    exact mul_add α (x:K) y
namespace IsPeriod
variable {B:PseudolatticeBasis F} {ε:K} (h:B.IsPeriod ε)
public def residueHom:B.torsionLattice ε →+ finiteDilogGroup h.matrix :=
  AddMonoidHom.mk' (fun x => ⟨h.residue x,h.residue_mem x.2⟩) (fun x y => by
    apply Subtype.ext
    exact h.residue_add x.2 y.2)
theorem residueHom_surjective:Function.Surjective h.residueHom:=by
  intro y
  obtain ⟨x,hx,hxy⟩:=h.exists_residue_eq y.2
  exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
theorem residueHom_eq_zero_iff (x:B.torsionLattice ε) :
    h.residueHom x=0 <-> (x:K) ∈ B.submodule:=by
  rw [<- h.residue_eq_zero_iff x.2]
  exact Subtype.ext_iff
public def descendResidueHom {G:Type*} [AddGroup G] (f:B.torsionLattice ε →+ G)
    (hf:∀ x:B.torsionLattice ε,(x:K) ∈ B.submodule -> f x=0) :
    finiteDilogGroup h.matrix →+ G :=
  h.residueHom.liftOfSurjective h.residueHom_surjective ⟨f,by
    intro x hx
    exact AddMonoidHom.mem_ker.mpr
      (hf x ((h.residueHom_eq_zero_iff x).mp (AddMonoidHom.mem_ker.mp hx)))⟩
theorem descendResidueHom_apply {G:Type*} [AddGroup G]
    (f:B.torsionLattice ε →+ G)
    (hf:∀ x:B.torsionLattice ε,(x:K) ∈ B.submodule -> f x=0)
    (x:B.torsionLattice ε):h.descendResidueHom f hf (h.residueHom x)=f x:=by
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
public def residueEquiv {B₀:PseudolatticeBasis F} (h₀:B₀.IsPeriod ε)
    (e:B₀.torsionLattice ε ≃+ B.torsionLattice ε)
    (he:∀ x:B₀.torsionLattice ε,
      (x:K) ∈ B₀.submodule <-> ((e x:B.torsionLattice ε):K) ∈ B.submodule) :
    finiteDilogGroup h₀.matrix ≃+ finiteDilogGroup h.matrix:=by
  let f:=h₀.descendResidueHom (h.residueHom.comp e.toAddMonoidHom)
    (fun x hx => (h.residueHom_eq_zero_iff (e x)).2 ((he x).1 hx))
  let g:=h.descendResidueHom (h₀.residueHom.comp e.symm.toAddMonoidHom)
    (fun y hy => (h₀.residueHom_eq_zero_iff (e.symm y)).2 <|
      (he (e.symm y)).2 (by simpa using hy))
  refine {
    toFun:=f
    invFun:=g
    left_inv:=?_
    right_inv:=?_
    map_add':=f.map_add
  }
  · intro a
    obtain ⟨x,rfl⟩:=h₀.residueHom_surjective a
    rw [show f (h₀.residueHom x)=h.residueHom (e x) from
      h₀.descendResidueHom_apply _ _ x]
    rw [show g (h.residueHom (e x))=h₀.residueHom (e.symm (e x)) from
      h.descendResidueHom_apply _ _ (e x),e.symm_apply_apply]
  · intro a
    obtain ⟨y,rfl⟩:=h.residueHom_surjective a
    rw [show g (h.residueHom y)=h₀.residueHom (e.symm y) from
      h.descendResidueHom_apply _ _ y]
    rw [show f (h₀.residueHom (e.symm y))=h.residueHom (e (e.symm y)) from
      h₀.descendResidueHom_apply _ _ (e.symm y),e.apply_symm_apply]
public def inclusionHom {B':PseudolatticeBasis F} (h':B'.IsPeriod ε)
    (hle:B.submodule <= B'.submodule):finiteDilogGroup h.matrix →+ finiteDilogGroup h'.matrix :=
  h.descendResidueHom
    (h'.residueHom.comp (Submodule.inclusion (torsionLattice_mono hle)).toAddMonoidHom)
    (fun x hx => (h'.residueHom_eq_zero_iff
      (Submodule.inclusion (torsionLattice_mono hle) x)).2 (hle hx))
public def smulEquiv {B₀:PseudolatticeBasis F} (h₀:B₀.IsPeriod ε) {α:K} (hα:α ≠ 0)
    (hI:∀ y,y ∈ B.submodule <-> ∃ z ∈ B₀.submodule,y=α*z) :
    finiteDilogGroup h₀.matrix ≃+ finiteDilogGroup h.matrix:=by
  apply h.residueEquiv h₀ (torsionMulEquiv hα hI)
  intro x
  change (x:K) ∈ B₀.submodule <-> α*(x:K) ∈ B.submodule
  constructor
  · intro hx
    exact (hI _).2 ⟨x,hx,rfl⟩
  · intro hx
    obtain ⟨z,hz,heq⟩:=(hI _).1 hx
    have hzx:z=(x:K):=by
      apply mul_left_cancel₀ hα
      exact heq.symm
    rwa [hzx] at hz
public def inducedChar (Ψ:AddChar K ℂ) (hΨ:∀ x ∈ B.submodule,Ψ x=1) :
    AddChar (finiteDilogGroup h.matrix) ℂ :=
  (Units.coeHom ℂ).compAddChar
    (AddChar.toAddMonoidHomEquiv.symm <|
      h.descendResidueHom
        ((AddChar.toMonoidHomEquiv.symm Ψ.toMonoidHom.toHomUnits).toAddMonoidHom.comp
          (Submodule.subtype (B.torsionLattice ε)).toAddMonoidHom)
        (fun x hx => by
          change Ψ.toMonoidHom.toHomUnits (Multiplicative.ofAdd (x:K))=(1:ℂˣ)
          apply Units.ext
          exact hΨ x hx))
end IsPeriod
end PseudolatticeBasis
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.FiveTerm
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K} {B:PseudolatticeBasis F} {ε:K}
namespace PseudolatticeBasis.IsPeriod
end PseudolatticeBasis.IsPeriod
end SIC
end
end
section -- SICs.Dilogarithm.Pseudolattice.UnitCircle
noncomputable section
open scoped MatrixGroups ComplexConjugate
namespace SIC
section MetricGroup
variable {G:Type*} [AddCommGroup G] [Fintype G]
variable [DecidableEq G]
namespace FiniteQuantumDilog
variable {M:MetricGroup G ℂ} (E:FiniteQuantumDilog M)
end FiniteQuantumDilog
end MetricGroup
variable {K:Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F:RealQuadraticFieldData K} {B:PseudolatticeBasis F} {ε:K}
end SIC
end
end
section -- SICs.ClassField.Density.EulerProduct
namespace SIC
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Ideal NumberField.InfinitePlace NumberField.Units nonZeroDivisors
open Filter Finset Asymptotics
open scoped Topology
variable (K:Type*) [Field K] [NumberField K]
variable {P:Type*}
public def supported (F:Finset P):Set (Multiset P) :=
  {m | ∀ p ∈ m,p ∈ F}
public def splitAt [DecidableEq P] (F:Finset P) (p:P) (hp:p ∉ F) :
    supported (insert p F) ≃ ℕ × supported F where
  toFun m:=(m.1.count p,⟨m.1.filter (p ≠ ·),by
    intro q hq
    obtain ⟨hm,hne⟩:=Multiset.mem_filter.mp hq
    exact (Finset.mem_insert.mp (m.2 q hm)).resolve_left (fun h => hne h.symm)⟩)
  invFun x:=⟨Multiset.replicate x.1 p+x.2.1,by
    intro q hq
    obtain hq | hq:=Multiset.mem_add.mp hq
    · have:q=p:=(Multiset.mem_replicate.mp hq).2
      simp [this]
    · exact Finset.mem_insert_of_mem (x.2.2 q hq)⟩
  left_inv:=by
    intro m
    apply Subtype.ext
    change Multiset.replicate (Multiset.count p m.1) p +
      Multiset.filter (p ≠ ·) m.1=m.1
    rw [<- Multiset.filter_eq m.1 p]
    exact Multiset.filter_add_not (Eq p) m.1
  right_inv:=by
    intro x
    apply Prod.ext
    · simp [Multiset.count_add,Multiset.count_eq_zero.mpr (by
        intro h
        exact hp (x.2.2 p h))]
    · apply Subtype.ext
      change Multiset.filter (p ≠ ·) (Multiset.replicate x.1 p+x.2.1)=x.2.1
      rw [Multiset.filter_add]
      have hrest:Multiset.filter (p ≠ ·) x.2.1=x.2.1:=by
        apply Multiset.filter_eq_self.mpr
        intro q hq hqp
        exact hp (hqp ▸ x.2.2 q hq)
      have hrep:Multiset.filter (p ≠ ·) (Multiset.replicate x.1 p)=0:=by
        rw [<- Multiset.filter_false (Multiset.replicate x.1 p)]
        apply Multiset.filter_congr
        intro a ha
        simp [(Multiset.mem_replicate.mp ha).2]
      simp only [hrep,hrest,zero_add]
public def weight (w:P -> ℝ) (m:Multiset P):ℝ:=(m.map w).prod
public def primeProd (m:Multiset (HeightOneSpectrum (𝓞 K))):Ideal (𝓞 K) :=
  (m.map fun p => p.asIdeal).prod
theorem primeProd_factors (m:Multiset (HeightOneSpectrum (𝓞 K))) :
    normalizedFactors (primeProd K m)=m.map fun p => p.asIdeal:=by
  unfold primeProd
  apply normalizedFactors_prod_of_prime
  intro p hp
  obtain ⟨v,_,rfl⟩:=Multiset.mem_map.mp hp
  exact v.prime
omit [NumberField K] in
theorem primeProd_ne_zero (m:Multiset (HeightOneSpectrum (𝓞 K))) :
    primeProd K m ≠ 0:=by
  unfold primeProd
  apply Multiset.prod_ne_zero
  simp [HeightOneSpectrum.ne_bot]
theorem primeProd_injective:Function.Injective (primeProd K):=by
  intro m n h
  have h':Multiset.map (fun p:HeightOneSpectrum (𝓞 K) => p.asIdeal) m =
      Multiset.map (fun p:HeightOneSpectrum (𝓞 K) => p.asIdeal) n:=by
    rw [<- primeProd_factors K m,<- primeProd_factors K n,h]
  exact Multiset.map_injective HeightOneSpectrum.asIdeal_injective h'
public noncomputable def primeMultisetOfIdeal (I:{I:Ideal (𝓞 K) // I ≠ 0}) :
    Multiset (HeightOneSpectrum (𝓞 K)) :=
  (normalizedFactors I.1).pmap
    (fun _ hp => HeightOneSpectrum.ofPrime hp)
    (fun p hp => prime_of_normalized_factor p hp)
theorem primeMultisetOfIdeal_map (I:{I:Ideal (𝓞 K) // I ≠ 0}) :
    (primeMultisetOfIdeal K I).map (fun p => p.asIdeal)=normalizedFactors I.1:=by
  unfold primeMultisetOfIdeal
  rw [Multiset.map_pmap]
  simp [HeightOneSpectrum.ofPrime,Multiset.pmap_eq_map]
theorem primeProd_primeMultisetOfIdeal (I:{I:Ideal (𝓞 K) // I ≠ 0}) :
    primeProd K (primeMultisetOfIdeal K I)=I.1:=by
  unfold primeProd
  rw [primeMultisetOfIdeal_map,Ideal.prod_normalizedFactors_eq_self I.2]
public noncomputable def primeEquiv:Multiset (HeightOneSpectrum (𝓞 K)) ≃
    {I:Ideal (𝓞 K) // I ≠ 0} where
  toFun m:=⟨primeProd K m,primeProd_ne_zero K m⟩
  invFun:=primeMultisetOfIdeal K
  left_inv:=by
    intro m
    apply primeProd_injective K
    exact primeProd_primeMultisetOfIdeal K ⟨primeProd K m,primeProd_ne_zero K m⟩
  right_inv:=by
    intro I
    apply Subtype.ext
    exact primeProd_primeMultisetOfIdeal K I
end SIC
end
section -- SICs.ClassField.Density.PrimeSum
namespace SIC
open NumberField IsDedekindDomain Filter Topology Asymptotics
variable {K:Type*} [Field K] [NumberField K]
public def HasPrimeDensity (T:Set (HeightOneSpectrum (𝓞 K))) (δ:ℝ):Prop :=
  (fun s:ℝ => T.primeIdealZetaSum s - δ*Real.log (1 / (s - 1))) =O[𝓝[>] 1]
    fun _ => (1:ℝ)
public noncomputable def rationalPrimeBelow (𝔭:HeightOneSpectrum (𝓞 K)):Nat.Primes:=by
  letI:(𝔭.asIdeal).IsPrime:=𝔭.isPrime
  letI:NeZero 𝔭.asIdeal:=⟨𝔭.ne_bot⟩
  exact ⟨Ideal.absNorm (𝔭.asIdeal.under ℤ),Nat.absNorm_under_prime 𝔭.asIdeal⟩
end SIC
end
section -- SICs.ClassField.Completion.Basic
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
namespace FinitePlace
section Density
variable {K:Type*} [Field K] [NumberField K] (v:HeightOneSpectrum (𝓞 K))
theorem funext_completion {F:Type*} [TopologicalSpace F] [T2Space F]
    {f g:v.adicCompletion K -> F} (hf:Continuous f) (hg:Continuous g)
    (h:∀ x:K,f (algebraMap K (v.adicCompletion K) x) =
      g (algebraMap K (v.adicCompletion K) x)):f=g:=by
  apply (HeightOneSpectrum.denseRange_algebraMap K v).equalizer hf hg
  funext x
  exact h x
theorem exists_global_integral_approx
    (v:HeightOneSpectrum (𝓞 K)) (x:K)
    (hx:‖NumberField.FinitePlace.embedding v x‖ <= 1) :
    ∃ c:𝓞 K,
      ‖NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K c - x)‖ <
        (Ideal.absNorm v.asIdeal:ℝ)⁻¹:=by
  have hv:v.valuation K x <= 1:=by
    rw [NumberField.FinitePlace.norm_embedding,HeightOneSpectrum.adicAbv_def] at hx
    have hn:(WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
      (v.valuation K x)) <= 1:=by exact_mod_cast hx
    exact (WithZeroMulInt.toNNReal_le_one_iff
      (HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp hn
  let γ:(WithZero (Multiplicative ℤ))ˣ :=
    Units.mk0 (WithZero.exp (-(1:ℤ))) WithZero.exp_ne_zero
  obtain ⟨c,hc⟩:=v.exists_valuation_sub_lt_of_integer hv γ
  refine ⟨c,?_⟩
  rw [NumberField.FinitePlace.norm_embedding,HeightOneSpectrum.adicAbv_def]
  have hmono:=(WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)) hc
  have ht:(WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (-(1:ℤ))):ℝ)=(Ideal.absNorm v.asIdeal:ℝ)⁻¹:=by
    rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
      WithZero.exp_ne_zero]
    change ((Ideal.absNorm v.asIdeal:NNReal) ^ (-(1:ℤ)):ℝ)=_
    simp
  rw [show (γ:WithZero (Multiplicative ℤ))=WithZero.exp (-(1:ℤ)) from rfl] at hmono
  exact ht ▸ (by exact_mod_cast hmono)
theorem exists_integral_approx
    (v:HeightOneSpectrum (𝓞 K)) {a:v.adicCompletion K} (ha:‖a‖ <= 1) :
    ∃ c:𝓞 K,
      ‖a - (algebraMap (𝓞 K) (v.adicCompletion K)) c‖ <
        (Ideal.absNorm v.asIdeal:ℝ)⁻¹:=by
  let t:ℝ:=(Ideal.absNorm v.asIdeal:ℝ)⁻¹
  have ht0:0 < t:=inv_pos.mpr (by
    exact_mod_cast (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)))
  have ht1:t < 1:=by
    dsimp [t]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  obtain ⟨x:K,hx⟩:=(v.denseRange_algebraMap K).exists_dist_lt a ht0
  have hx':‖a - NumberField.FinitePlace.embedding v x‖ < t:=by
    change ‖a - (algebraMap K (v.adicCompletion K)) x‖ < t
    simpa only [dist_eq_norm] using hx
  have hx1:‖NumberField.FinitePlace.embedding v x‖ <= 1:=by
    have h:=IsUltrametricDist.norm_add_le_max a
      (-(a - NumberField.FinitePlace.embedding v x))
    have heq:a+-(a - NumberField.FinitePlace.embedding v x) =
        NumberField.FinitePlace.embedding v x:=by abel
    rw [heq,norm_neg] at h
    exact h.trans (max_le ha (hx'.le.trans ht1.le))
  obtain ⟨c,hcx⟩:=exists_global_integral_approx v x hx1
  refine ⟨c,?_⟩
  have hcmap:NumberField.FinitePlace.embedding v (algebraMap (𝓞 K) K c) =
      (algebraMap (𝓞 K) (v.adicCompletion K)) c :=
    (IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) c).symm
  have hxc:‖NumberField.FinitePlace.embedding v x -
      algebraMap (𝓞 K) (v.adicCompletion K) c‖ < t:=by
    rw [<- hcmap]
    simpa only [map_sub,norm_sub_rev] using hcx
  simpa only [dist_eq_norm] using
    (IsUltrametricDist.dist_triangle_max a (NumberField.FinitePlace.embedding v x)
      (algebraMap (𝓞 K) (v.adicCompletion K) c)).trans_lt (max_lt hx' hxc)
end Density
end FinitePlace
namespace FinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v:HeightOneSpectrum (𝓞 K)) (w:HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
public def completionMap:v.adicCompletion K →+* w.adicCompletion L:=by
  exact
    ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
      (UniformSpace.Completion.mapRingHom
        (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
        (v.uniformContinuous_algebraMap_liesOver K L w).continuous)).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom
theorem continuous_completionMap:Continuous (completionMap v w):=by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v)
theorem completionMap_coe (x:WithVal (v.valuation K)) :
    completionMap v w (x:v.adicCompletion K) =
      ((algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)) x :
        WithVal (w.valuation L)):w.adicCompletion L):=by
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.mapRingHom_coe _ x
theorem completionMap_algebraMap (x:K) :
    completionMap v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x):=by
  change completionMap v w (x:v.adicCompletion K) =
    (algebraMap K L x:w.adicCompletion L)
  rw [show (x:v.adicCompletion K)=((WithVal.toVal (v.valuation K) x :
    WithVal (v.valuation K)):v.adicCompletion K) from rfl,completionMap_coe]
  rfl
theorem completionMap_norm (x:v.adicCompletion K) :
    ‖completionMap v w x‖ =
      ‖x‖ ^ (w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
        w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)):=by
  let e:=w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) *
    w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K)
  have heq :
      (fun y:v.adicCompletion K ↦ ‖completionMap v w y‖) =
      (fun y:v.adicCompletion K ↦ ‖y‖ ^ e):=by
    apply SIC.FinitePlace.funext_completion v
    · exact continuous_norm.comp (continuous_completionMap v w)
    · exact continuous_norm.pow e
    · intro a
      rw [completionMap_algebraMap]
      exact NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
        (K:=K) (L:=L) v w a
  exact congrFun heq x
noncomputable scoped instance instAlgebraAdicCompletion :
    Algebra (v.adicCompletion K) (w.adicCompletion L):=by
  exact (completionMap v w).toAlgebra
scoped instance instIsScalarTowerAdicCompletion :
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L):=by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  symm
  exact completionMap_algebraMap v w x
scoped instance instContinuousSMulAdicCompletion :
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L):=by
  constructor
  exact (continuous_completionMap v w).comp continuous_fst |>.mul continuous_snd
public instance instCharZeroAdicCompletion
    {K:Type*} [Field K] [NumberField K] (v:HeightOneSpectrum (𝓞 K)) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
public noncomputable instance instNontriviallyNormedFieldAdicCompletion
    {K:Type*} [Field K] [NumberField K] (v:HeightOneSpectrum (𝓞 K)) :
    NontriviallyNormedField (v.adicCompletion K):=by
  apply NontriviallyNormedField.ofNormNeOne
  obtain ⟨x,hx⟩:=Submodule.nonzero_mem_of_bot_lt
    (bot_lt_iff_ne_bot.mpr v.ne_bot)
  refine ⟨NumberField.FinitePlace.embedding v (algebraMap (RingOfIntegers K) K x),?_,?_⟩
  · intro hzero
    apply hx
    apply Subtype.ext
    apply IsFractionRing.injective (RingOfIntegers K) K
    apply (NumberField.FinitePlace.embedding v).injective
    simpa using hzero
  · exact ne_of_lt ((NumberField.FinitePlace.norm_lt_one_iff_mem K v x).2 x.property)
variable {M:Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M]
  (u:HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver w.asIdeal]
theorem completionMap_trans :
    letI:u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    (completionMap (K:=L) (L:=M) w u).comp
        (completionMap (K:=K) (L:=L) v w) =
      completionMap (K:=K) (L:=M) v u:=by
  let _:u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  apply RingHom.ext
  intro x
  have heq :
      (fun y ↦ completionMap (K:=L) (L:=M) w u
        (completionMap (K:=K) (L:=L) v w y)) =
      (fun y ↦ completionMap (K:=K) (L:=M) v u y):=by
    apply funext_completion v
    · exact (continuous_completionMap w u).comp (continuous_completionMap v w)
    · exact continuous_completionMap v u
    · intro a
      rw [completionMap_algebraMap,completionMap_algebraMap,
        completionMap_algebraMap,IsScalarTower.algebraMap_apply K L M]
  exact congrFun heq x
scoped instance instIsScalarTowerAdicCompletionTower :
    letI:u.asIdeal.LiesOver v.asIdeal :=
      Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
    IsScalarTower (v.adicCompletion K) (w.adicCompletion L) (u.adicCompletion M):=by
  let _:u.asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans u.asIdeal w.asIdeal v.asIdeal
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrFun (congrArg DFunLike.coe (completionMap_trans v w u)).symm x
end FinitePlace
namespace FinitePlace
variable (K:Type*) [Field K] [NumberField K]
public instance instProperSpaceAdicCompletion (w:HeightOneSpectrum (𝓞 K)) :
    ProperSpace (w.adicCompletion K):=by
  let v:HeightOneSpectrum (𝓞 ℚ):=w.under (𝓞 ℚ)
  let _:w.asIdeal.LiesOver v.asIdeal:=Ideal.over_under w.asIdeal
  let _:LocallyCompactSpace (v.adicCompletion ℚ):=by
    let:Algebra ℚ (v.adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph
      |>.locallyCompactSpace_iff.mpr inferInstance
  let _:LocallyCompactSpace (w.adicCompletion K) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete
      (v.adicCompletion ℚ) (w.adicCompletion K)
  exact ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _
end FinitePlace
namespace InfinitePlace
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v:NumberField.InfinitePlace K) (w:NumberField.InfinitePlace L) [w.LiesOver v]
omit [NumberField K] [NumberField L] in
public instance instIsScalarTowerCompletion:IsScalarTower K L w.Completion :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
omit [NumberField K] in
theorem funext_completion {F:Type*} [TopologicalSpace F] [T2Space F]
    {f g:v.Completion -> F} (hf:Continuous f) (hg:Continuous g)
    (h:∀ x:K,f (algebraMap K v.Completion x)=g (algebraMap K v.Completion x)) :
    f=g:=by
  apply (denseRange_coe v).equalizer hf hg
  funext x
  exact h x.ofAbs
omit [NumberField K] [NumberField L] in
theorem completionMap_isometry :
    Isometry (NumberField.LiesOver.completionMap (v:=v) (w:=w)):=by
  exact (isometryEquivCompletion w).symm.isometry.comp
    ((Isometry.isometry_mapRingHom
      (NumberField.InfinitePlace.LiesOver.isometry_algebraMap w v)).comp
        (isometryEquivCompletion v).isometry)
public noncomputable instance instNontriviallyNormedFieldCompletion
    {K:Type*} [Field K] (v:NumberField.InfinitePlace K) :
    NontriviallyNormedField v.Completion:=by
  apply NontriviallyNormedField.ofNormNeOne
  refine ⟨2,?_,?_⟩
  · intro hzero
    have hzero':=congrArg (extensionEmbedding v) hzero
    have hzero'':(2:ℂ)=0:=by
      simpa only [map_ofNat,map_zero] using hzero'
    exact (by norm_num:(2:ℂ) ≠ 0) hzero''
  · have h :=
      (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) (2:v.Completion)
    have hvnorm:‖(2:v.Completion)‖=2:=by
      calc
        ‖(2:v.Completion)‖=‖extensionEmbedding v (2:v.Completion)‖:=h.symm
        _=‖(2:ℂ)‖:=by rw [map_ofNat]
        _=2:=by norm_num
    rw [hvnorm]
    norm_num
noncomputable scoped instance instNormedAlgebraCompletion :
    NormedAlgebra v.Completion w.Completion:=by
  refine
    { toAlgebra:=inferInstance
      norm_smul_le:=?_ }
  intro r x
  change ‖NumberField.LiesOver.completionMap r*x‖ <= ‖r‖*‖x‖
  rw [norm_mul,(completionMap_isometry v w).norm_map_of_map_zero (map_zero _)]
noncomputable scoped instance instModuleFiniteCompletion :
    Module.Finite v.Completion w.Completion:=by
  rcases w.isUnramified_or_isRamified K with hw | hw
  · exact Module.finite_of_finrank_eq_succ (by simpa using hw.finrank_eq_one v)
  · exact Module.finite_of_finrank_eq_succ (by simpa using hw.finrank_eq_two v)
variable {M:Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M] (u:NumberField.InfinitePlace M) [u.LiesOver w] [u.LiesOver v]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem completionMap_trans :
    (NumberField.LiesOver.completionMap (v:=w) (w:=u)).comp
        (NumberField.LiesOver.completionMap (v:=v) (w:=w)) =
      NumberField.LiesOver.completionMap (v:=v) (w:=u):=by
  apply RingHom.ext
  intro x
  have heq :
      (fun y:v.Completion ↦ NumberField.LiesOver.completionMap
          (NumberField.LiesOver.completionMap (v:=v) (w:=w) y)) =
        (fun y:v.Completion ↦ NumberField.LiesOver.completionMap (v:=v) (w:=u) y):=by
    apply funext_completion v
    · exact NumberField.LiesOver.continuous_completionMap.comp
        NumberField.LiesOver.continuous_completionMap
    · exact NumberField.LiesOver.continuous_completionMap
    · intro y
      have hglobal:(algebraMap L u.Completion) ((algebraMap K L) y) =
          (algebraMap K u.Completion) y:=by
        rw [IsScalarTower.algebraMap_apply L M u.Completion,
          <- IsScalarTower.algebraMap_apply K L M,
          <- IsScalarTower.algebraMap_apply K M u.Completion]
      change (algebraMap w.Completion u.Completion)
          ((algebraMap v.Completion w.Completion) ((algebraMap K v.Completion) y)) =
        (algebraMap v.Completion u.Completion) ((algebraMap K v.Completion) y)
      rw [<- IsScalarTower.algebraMap_apply K v.Completion w.Completion y,
        IsScalarTower.algebraMap_apply K L w.Completion y,
        <- IsScalarTower.algebraMap_apply L w.Completion u.Completion (algebraMap K L y),
        hglobal,
        <- IsScalarTower.algebraMap_apply K v.Completion u.Completion y]
  exact congrFun heq x
omit [NumberField K] [NumberField L] [NumberField M] in
scoped instance instIsScalarTowerCompletionTower :
    IsScalarTower v.Completion w.Completion u.Completion:=by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact congrFun (congrArg DFunLike.coe (completionMap_trans v w u)).symm x
end InfinitePlace
end SIC
end
end
section -- SICs.FieldTheory.BaseChange
noncomputable section
open scoped TensorProduct
namespace SIC
section Map
variable {K A L:Type*} [CommRing K] [CommRing A] [Algebra K A] [CommRing L] [Algebra K L]
  {ι:Type*} {E:ι -> Type*} [∀ i,CommRing (E i)] [∀ i,Algebra A (E i)]
  [∀ i,Algebra K (E i)] [∀ i,IsScalarTower K A (E i)]
public def baseChangePi (f:∀ i,L →ₐ[K] E i):A ⊗[K] L →ₐ[A] ∀ i,E i :=
  Algebra.TensorProduct.lift (Algebra.ofId A _) (AlgHom.pi f) fun _ _ ↦ Commute.all _ _
@[simp]
theorem baseChangePi_tmul (f:∀ i,L →ₐ[K] E i) (a:A) (x:L) (i:ι) :
    baseChangePi f (a ⊗ₜ x) i=algebraMap A (E i) a*f i x:=by
  simp [baseChangePi,Algebra.TensorProduct.lift_tmul]
end Map
theorem surjective_of_denseRange_tmul {K A L B:Type*} [CommRing K] [NontriviallyNormedField A]
    [CompleteSpace A] [Algebra K A] [AddCommGroup L] [Module K L] [Module.Finite K L]
    [AddCommGroup B] [Module A B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [ContinuousSMul A B] [T2Space B] (Φ:A ⊗[K] L →ₗ[A] B)
    (h:DenseRange fun x:L ↦ Φ ((1:A) ⊗ₜ x)) :
    Function.Surjective Φ:=by
  have:FiniteDimensional A (A ⊗[K] L):=inferInstance
  rw [<- Set.range_eq_univ,<- Φ.coe_range,<- Φ.range.closed_of_finiteDimensional.closure_eq]
  apply DenseRange.closure_range
  exact h.mono (by
    rintro _ ⟨x,rfl⟩
    exact ⟨(1:A) ⊗ₜ x,rfl⟩)
theorem unitsMap_norm_algebraMap {k E:Type*} [Field k] [Field E] [Algebra k E]
    [FiniteDimensional k E] (x:kˣ) :
    Units.map (Algebra.norm k:E →* k) (Units.map (algebraMap k E) x) =
      x ^ Module.finrank k E:=by
  apply Units.ext
  exact Algebra.norm_algebraMap (S:=E) (x:k)
section Norm
universe u v
variable {K A L:Type*} [Field K] [Field A] [Algebra K A] [Field L] [Algebra K L]
theorem finrank_eq_sum_of_algEquiv [FiniteDimensional K L] {ι:Type*} [Fintype ι]
    {E:ι -> Type*} [∀ i,Field (E i)] [∀ i,Algebra A (E i)]
    [∀ i,FiniteDimensional A (E i)]
    (e:A ⊗[K] L ≃ₐ[A] ∀ i,E i) :
    Module.finrank K L=∑ i,Module.finrank A (E i):=by
  rw [<- Module.finrank_baseChange (R:=A) (S:=K) (M':=L),
    e.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
end Norm
end SIC
end
end
section -- SICs.ClassField.Completion.Norm
noncomputable section
namespace SIC
open IsDedekindDomain NumberField
namespace FinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v:HeightOneSpectrum (𝓞 K)) (w:HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]
public def localNorm:(w.adicCompletion L)ˣ →* (v.adicCompletion K)ˣ:=by
  exact Units.map (Algebra.norm (v.adicCompletion K))
variable {M:Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M]
  (u:HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver w.asIdeal]
end FinitePlace
namespace InfinitePlace
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
  (v:NumberField.InfinitePlace K) (w:NumberField.InfinitePlace L) [w.LiesOver v]
public def localNorm:w.Completionˣ →* v.Completionˣ:=by
  exact Units.map (Algebra.norm v.Completion)
omit [NumberField K] [NumberField L] in
@[simp]
theorem localNorm_val (x:w.Completionˣ) :
    ((localNorm v w x:v.Completionˣ):v.Completion) =
      Algebra.norm v.Completion (x:w.Completion):=by
  rfl
omit [NumberField K] [NumberField L] in
@[simp]
theorem localNorm_principal (x:v.Completionˣ) :
    localNorm v w
        (Units.map (NumberField.LiesOver.completionMap (v:=v) (w:=w)) x) =
      x ^ Module.finrank v.Completion w.Completion :=
  unitsMap_norm_algebraMap x
variable {M:Type*} [Field M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  [NumberField M] (u:NumberField.InfinitePlace M) [u.LiesOver w] [u.LiesOver v]
omit [NumberField K] [NumberField L] [NumberField M] in
@[simp]
theorem localNorm_trans (x:u.Completionˣ) :
    localNorm v w (localNorm w u x)=localNorm v u x:=by
  apply Units.ext
  change Algebra.norm v.Completion
      (Algebra.norm w.Completion (x:u.Completion)) =
    Algebra.norm v.Completion (x:u.Completion)
  exact Algebra.norm_norm
end InfinitePlace
end SIC
end
end
section -- SICs.DedekindDomain.Ideals
namespace SIC
section CoprimeModulus
variable {R:Type*} [CommRing R] {m:Ideal R}
end CoprimeModulus
variable {R:Type*} [CommRing R] [IsDedekindDomain R]
open IsDedekindDomain
open NumberField
variable {K:Type*} [Field K] [NumberField K]
open IsDedekindDomain
end SIC
end
section -- SICs.ClassField.Completion.PlacesAbove
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
namespace FinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
public abbrev PrimeAbove (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  v.asIdeal.primesOver (NumberField.RingOfIntegers L)
public def PrimeAbove.place (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:PrimeAbove (L:=L) v) :
    HeightOneSpectrum (NumberField.RingOfIntegers L) where
  asIdeal:=w.1
  isPrime:=w.2.1
  ne_bot:=Ideal.ne_bot_of_mem_primesOver v.ne_bot w.2
public instance PrimeAbove.place_liesOver
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:PrimeAbove (L:=L) v) :
    (PrimeAbove.place v w).asIdeal.LiesOver v.asIdeal :=
  w.2.2
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.place_injective (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Function.Injective (PrimeAbove.place (L:=L) v):=by
  intro w₁ w₂ h
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h
public def PrimeAbove.mk (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    PrimeAbove (L:=L) v :=
  ⟨w.asIdeal,w.isPrime,inferInstance⟩
omit [NumberField K] [NumberField L] in
@[simp]
theorem PrimeAbove.place_mk (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    PrimeAbove.place v (PrimeAbove.mk v w)=w :=
  rfl
public def below (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    HeightOneSpectrum (NumberField.RingOfIntegers K) :=
  w.under (NumberField.RingOfIntegers K)
omit [NumberField K] in
@[simp] theorem below_self (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    below (K:=K) v=v:=by
  apply HeightOneSpectrum.ext
  change v.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K))=v.asIdeal
  rw [Algebra.algebraMap_self,Ideal.comap_id]
public instance liesOver_below (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    w.asIdeal.LiesOver (below (K:=K) w).asIdeal :=
  ⟨rfl⟩
omit [NumberField K] [NumberField L] in
theorem below_eq_of_liesOver (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:HeightOneSpectrum (NumberField.RingOfIntegers L)) [w.asIdeal.LiesOver v.asIdeal] :
    below (K:=K) w=v:=by
  apply HeightOneSpectrum.ext
  exact (Ideal.LiesOver.over (P:=w.asIdeal) (p:=v.asIdeal)).symm
omit [NumberField K] [NumberField L] in
@[simp]
theorem PrimeAbove.below_place
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w:PrimeAbove (L:=L) v) :
    below (K:=K) (L:=L) (PrimeAbove.place v w)=v:=by
  exact below_eq_of_liesOver v (PrimeAbove.place v w)
public def PrimeAbove.equivFiber (v:HeightOneSpectrum (𝓞 K)) :
    PrimeAbove (L:=L) v ≃
      {w:HeightOneSpectrum (𝓞 L) | below (K:=K) w=v} where
  toFun w:=⟨PrimeAbove.place v w,PrimeAbove.below_place v w⟩
  invFun w:=by
    haveI:w.1.asIdeal.LiesOver v.asIdeal :=
      ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩
    exact PrimeAbove.mk v w.1
  left_inv w:=by
    apply Subtype.ext
    rfl
  right_inv w:=by
    apply Subtype.ext
    rfl
theorem tendsto_below_cofinite :
    Filter.Tendsto (below (K:=K) (L:=L)) Filter.cofinite Filter.cofinite:=by
  apply Filter.Tendsto.cofinite_of_finite_preimage_singleton
  intro v
  let f:((below (K:=K) (L:=L)) ⁻¹' {v}) -> PrimeAbove (L:=L) v :=
    (PrimeAbove.equivFiber (L:=L) v).symm
  exact Finite.of_injective f (PrimeAbove.equivFiber (L:=L) v).symm.injective
public def placesAbove (S:Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)):=by
  classical
  letI:Filter.TendstoCofinite (below (K:=K) (L:=L)) :=
    ⟨tendsto_below_cofinite⟩
  exact (Filter.TendstoCofinite.finite_preimage
    (below (K:=K) (L:=L)) S.finite_toSet).toFinset
theorem finite_ramified :
    {w:HeightOneSpectrum (NumberField.RingOfIntegers L) |
      w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) ≠ 1}.Finite:=by
  apply (Ideal.finite_factors
    (differentIdeal_ne_bot:differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥)).subset
  intro w hw
  by_contra hd
  have hu:Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
    (not_dvd_differentIdeal_iff).mp hd
  exact hw (@Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    (𝓞 K) (𝓞 L) _ _ _ w.asIdeal w.isPrime hu _)
variable (K L) in
public noncomputable def ramifiedSet:Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)):=by
  classical
  exact ((finite_ramified (K:=K) (L:=L)).image (below (K:=K) (L:=L))).toFinset
theorem mem_ramifiedSet {v:HeightOneSpectrum (NumberField.RingOfIntegers K)} :
    v ∈ ramifiedSet K L <-> ∃ w:HeightOneSpectrum (NumberField.RingOfIntegers L),
      below (K:=K) w=v /\ w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K) ≠ 1:=by
  classical
  simp only [ramifiedSet,Set.Finite.mem_toFinset,Set.mem_image,Set.mem_ofPred_eq]
  exact exists_congr fun _ ↦ and_comm
theorem ramificationIdx_eq_one_of_notMem_ramifiedSet
    (w:HeightOneSpectrum (NumberField.RingOfIntegers L))
    (hw:below (K:=K) w ∉ ramifiedSet K L) :
    w.asIdeal.ramificationIdx (NumberField.RingOfIntegers K)=1:=by
  by_contra h
  exact hw (mem_ramifiedSet.mpr ⟨w,rfl,h⟩)
section Tower
variable {M:Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem below_below (u:HeightOneSpectrum (NumberField.RingOfIntegers M)) :
    below (K:=K) (below (K:=L) u)=below (K:=K) u:=by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under u.asIdeal
public def PrimeAbove.sigmaEquiv (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (Σ w:PrimeAbove (L:=L) v,
        PrimeAbove (K:=L) (L:=M) (PrimeAbove.place v w)) ≃
      PrimeAbove (L:=M) v where
  toFun p:=⟨p.2.1,p.2.2.1,by
    let _:p.2.1.LiesOver p.1.1:=p.2.2.2
    let _:p.1.1.LiesOver v.asIdeal:=p.1.2.2
    exact Ideal.LiesOver.trans p.2.1 p.1.1 v.asIdeal⟩
  invFun u:=⟨⟨u.1.under (NumberField.RingOfIntegers L),by
      let _:u.1.IsPrime:=u.2.1
      refine ⟨Ideal.IsPrime.under _ u.1,?_⟩
      constructor
      rw [Ideal.under_under]
      exact u.2.2.over⟩,
    ⟨u.1,u.2.1,by
      exact ⟨rfl⟩⟩⟩
  left_inv p:=by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact p.2.2.2.over.symm
    · rfl
  right_inv u:=by
    apply Subtype.ext
    rfl
end Tower
end FinitePlace
namespace InfinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
  [NumberField K] [NumberField L]
public abbrev PlaceAbove (v:NumberField.InfinitePlace K) :=
  ↥(v.placesOver L)
public instance PlaceAbove.liesOver (v:NumberField.InfinitePlace K)
    (w:PlaceAbove (L:=L) v):w.1.LiesOver v:=by
  exact w.2
public noncomputable instance PlaceAbove.fintype (v:NumberField.InfinitePlace K) :
    Fintype (PlaceAbove (L:=L) v):=by
  classical
  exact Subtype.fintype _
public instance PlaceAbove.nonempty (v:NumberField.InfinitePlace K) :
    Nonempty (PlaceAbove (L:=L) v):=by
  obtain ⟨w,hw⟩:=NumberField.InfinitePlace.comap_surjective (K:=L) v
  exact ⟨⟨w,by
    rw [<- hw]
    constructor
    ext x
    rfl⟩⟩
public def below (w:NumberField.InfinitePlace L):NumberField.InfinitePlace K :=
  w.comap (algebraMap K L)
omit [NumberField K] [NumberField L] in
public instance liesOver_below (w:NumberField.InfinitePlace L) :
    w.LiesOver (below (K:=K) w):=by
  constructor
  ext x
  rfl
omit [NumberField K] [NumberField L] in
theorem below_eq_of_liesOver (v:NumberField.InfinitePlace K)
    (w:NumberField.InfinitePlace L) [w.LiesOver v] :
    below (K:=K) w=v:=by
  exact NumberField.InfinitePlace.LiesOver.comap_eq w v
section Tower
variable {M:Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem below_below (u:NumberField.InfinitePlace M) :
    below (K:=K) (below (K:=L) u)=below (K:=K) u:=by
  change (u.comap (algebraMap L M)).comap (algebraMap K L) =
    u.comap (algebraMap K M)
  rw [<- NumberField.InfinitePlace.comap_comp,<- IsScalarTower.algebraMap_eq]
omit [NumberField K] [NumberField L] [NumberField M] in
theorem liesOver_trans (v:NumberField.InfinitePlace K) (w:NumberField.InfinitePlace L)
    (u:NumberField.InfinitePlace M) [w.LiesOver v] [u.LiesOver w]:u.LiesOver v:=by
  have h:below (K:=K) u=v:=by
    calc
      below (K:=K) u=below (K:=K) (below (K:=L) u) :=
        (below_below u).symm
      _=v:=by rw [below_eq_of_liesOver w u,below_eq_of_liesOver v w]
  rw [<- h]
  infer_instance
public def PlaceAbove.sigmaEquiv (v:NumberField.InfinitePlace K) :
    (Σ w:PlaceAbove (L:=L) v,PlaceAbove (K:=L) (L:=M) w.1) ≃
      PlaceAbove (L:=M) v where
  toFun p:=⟨p.2.1,liesOver_trans v p.1.1 p.2.1⟩
  invFun u:=⟨⟨below (K:=L) u.1,by
      let _:u.1.LiesOver v:=u.2
      have h:below (K:=K) (below (K:=L) u.1)=v:=by
        calc
          below (K:=K) (below (K:=L) u.1)=below (K:=K) u.1 :=
            below_below u.1
          _=v:=below_eq_of_liesOver v u.1
      exact ⟨congrArg Subtype.val h⟩⟩,
    ⟨u.1,liesOver_below u.1⟩⟩
  left_inv p:=by
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact below_eq_of_liesOver p.1.1 p.2.1
    · rfl
  right_inv u:=by
    apply Subtype.ext
    rfl
end Tower
end InfinitePlace
end SIC
end
end
section -- SICs.ClassField.Completion.FiniteConjugation
noncomputable section
open IsDedekindDomain NumberField WithZero Multiplicative
open scoped SIC.FinitePlace WithZeroTopology
namespace SIC
namespace FinitePlace
section Places
variable {L L' L'':Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L'']
public def mapEquiv (σ:L ≃+* L'):HeightOneSpectrum (𝓞 L) ≃ HeightOneSpectrum (𝓞 L') :=
  HeightOneSpectrum.equivOfRingEquiv (NumberField.RingOfIntegers.mapRingEquiv σ)
omit [NumberField L] [NumberField L'] in
theorem mapEquiv_asIdeal (σ:L ≃+* L') (w:HeightOneSpectrum (𝓞 L)) :
    (mapEquiv σ w).asIdeal=w.asIdeal.map (NumberField.RingOfIntegers.mapRingEquiv σ):=by
  change Ideal.comap (NumberField.RingOfIntegers.mapRingEquiv σ).symm w.asIdeal=_
  exact (Ideal.map_comap_of_equiv (NumberField.RingOfIntegers.mapRingEquiv σ)).symm
omit [NumberField L] [NumberField L'] in
@[simp]
theorem mapEquiv_symm (σ:L ≃+* L'):(mapEquiv σ).symm=mapEquiv σ.symm:=by
  apply Equiv.ext
  intro w
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] [NumberField L'] [NumberField L''] in
theorem mapEquiv_trans (σ:L ≃+* L') (τ:L' ≃+* L'') (w:HeightOneSpectrum (𝓞 L)) :
    mapEquiv (σ.trans τ) w=mapEquiv τ (mapEquiv σ w):=by
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] in
@[simp]
theorem mapEquiv_refl (w:HeightOneSpectrum (𝓞 L)):mapEquiv (RingEquiv.refl L) w=w:=by
  apply HeightOneSpectrum.ext
  rfl
omit [NumberField L] [NumberField L'] in
theorem multiplicity_mapEquiv (σ:L ≃+* L') (I J:Ideal (𝓞 L)) :
    multiplicity (I.map (NumberField.RingOfIntegers.mapRingEquiv σ))
      (J.map (NumberField.RingOfIntegers.mapRingEquiv σ))=multiplicity I J:=by
  let e:=NumberField.RingOfIntegers.mapRingEquiv σ
  let f:Ideal (𝓞 L) ≃* Ideal (𝓞 L') :=
    { e.idealComapOrderIso.symm.toEquiv with
      map_mul':=Ideal.map_mul e }
  exact multiplicity_map_eq f
theorem intValuation_mapEquiv (σ:L ≃+* L') (w:HeightOneSpectrum (𝓞 L))
    (r:𝓞 L) :
    (mapEquiv σ w).intValuation (NumberField.RingOfIntegers.mapRingEquiv σ r) =
      w.intValuation r:=by
  let e:=NumberField.RingOfIntegers.mapRingEquiv σ
  by_cases hr:r=0
  · subst r
    simp
  have hr':e r ≠ 0:=by simpa using hr
  rw [(mapEquiv σ w).intValuation_eq_exp_neg_multiplicity hr',
    w.intValuation_eq_exp_neg_multiplicity hr]
  congr 1
  have hs:Ideal.span {e r}=(Ideal.span {r}).map e:=by
    simp only [Ideal.map_span,Set.image_singleton]
  rw [mapEquiv_asIdeal,hs]
  rw [multiplicity_mapEquiv]
theorem valuation_mapEquiv (σ:L ≃+* L') (w:HeightOneSpectrum (𝓞 L)) (x:L) :
    (mapEquiv σ w).valuation L' (σ x)=w.valuation L x:=by
  obtain ⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀ σ,Valuation.map_div,Valuation.map_div]
  rw [<- NumberField.RingOfIntegers.mapRingEquiv_apply σ a,
    <- NumberField.RingOfIntegers.mapRingEquiv_apply σ b,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  rw [intValuation_mapEquiv,intValuation_mapEquiv]
end Places
section Completion
variable {L L' L'':Type*} [Field L] [Field L'] [Field L''] [NumberField L] [NumberField L']
  [NumberField L''] (σ:L ≃+* L') (w:HeightOneSpectrum (𝓞 L))
  (w':HeightOneSpectrum (𝓞 L')) (h:mapEquiv σ w=w')
theorem continuous_congr_of_valuation_eq {F F':Type*} [Field F] [Field F']
    (v:Valuation F ℤᵐ⁰) (v':Valuation F' ℤᵐ⁰) (e:F ≃+* F')
    (he:∀ x,v' (e x)=v x):Continuous (WithVal.congr v v' e):=by
  let f:=WithVal.congr v v' e
  have hf (z:WithVal v):(Valued.v (f z):ℤᵐ⁰)=Valued.v z:=he z.ofVal
  refine (uniformContinuous_of_continuousAt_zero f ?_).continuous
  simp_rw [ContinuousAt,map_zero,(Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _),true_and,forall_const]
  intro γ
  obtain ⟨y,hy⟩ :=
    (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v:Valuation (WithVal v') ℤᵐ⁰))) γ.1
  let x:=f.symm y
  have hxy:(Valued.v x:ℤᵐ⁰)=Valued.v y:=by
    simpa [x] using (hf (f.symm y)).symm
  have hy0:(Valued.v y:ℤᵐ⁰) ≠ 0:=by
    intro hy0
    have h0:Valued.v.restrict y=0 :=
      ((Valued.v:Valuation (WithVal v') ℤᵐ⁰).restrict_eq_zero_iff).2 hy0
    exact γ.ne_zero (hy.symm.trans h0)
  have hx0:Valued.v.restrict x ≠ 0:=by
    intro h0
    exact hy0 (hxy ▸ ((Valued.v:Valuation (WithVal v) ℤᵐ⁰).restrict_eq_zero_iff).1 h0)
  refine ⟨Units.mk0 (Valued.v.restrict x) hx0,?_⟩
  intro z hz
  change Valued.v.restrict (f z) < γ.1
  rw [<- hy]
  apply ((Valued.v:Valuation (WithVal v') ℤᵐ⁰).restrict_lt_iff).2
  have hz':(Valued.v z:ℤᵐ⁰) < Valued.v x:=by
    exact ((Valued.v:Valuation (WithVal v) ℤᵐ⁰).restrict_lt_iff).1 hz
  rw [hf z,<- hxy]
  exact hz'
include h in
theorem continuous_withValCongr :
    Continuous (WithVal.congr (w.valuation L) (w'.valuation L') σ):=by
  apply continuous_congr_of_valuation_eq
  intro x
  rw [<- h]
  exact valuation_mapEquiv σ w x
include h in
theorem continuous_withValCongr_symm :
    Continuous (WithVal.congr (w.valuation L) (w'.valuation L') σ).symm:=by
  change Continuous (WithVal.congr (w'.valuation L') (w.valuation L) σ.symm)
  apply continuous_congr_of_valuation_eq
  intro x
  have heq:mapEquiv σ.symm w'=w:=by
    rw [<- h,<- mapEquiv_symm,Equiv.symm_apply_apply]
  rw [<- heq]
  exact valuation_mapEquiv σ.symm w' x
public def completionEquiv:w.adicCompletion L ≃+* w'.adicCompletion L' :=
  ((HeightOneSpectrum.adicCompletion.equiv L w).trans
    (UniformSpace.Completion.mapRingEquiv _ (continuous_withValCongr σ w w' h)
      (continuous_withValCongr_symm σ w w' h))).trans
    (HeightOneSpectrum.adicCompletion.equiv L' w').symm
theorem continuous_completionEquiv:Continuous (completionEquiv σ w w' h):=by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L' w').comp <|
    UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion L w)
@[simp]
theorem completionEquiv_algebraMap (x:L) :
    completionEquiv σ w w' h (algebraMap L (w.adicCompletion L) x) =
      algebraMap L' (w'.adicCompletion L') (σ x):=by
  apply HeightOneSpectrum.adicCompletion.ext
  change (UniformSpace.Completion.mapRingHom
    (WithVal.congr (w.valuation L) (w'.valuation L') σ).toRingHom
    (continuous_withValCongr σ w w' h)) (x:(w.valuation L).Completion) =
      (σ x:(w'.valuation L').Completion)
  exact UniformSpace.Completion.mapRingHom_coe _ _
theorem completionEquiv_trans (τ:L' ≃+* L'') (w'':HeightOneSpectrum (𝓞 L''))
    (h':mapEquiv τ w'=w'') :
    (completionEquiv σ w w' h).trans (completionEquiv τ w' w'' h') =
      completionEquiv (σ.trans τ) w w'' (by rw [mapEquiv_trans,h,h']):=by
  apply RingEquiv.ext
  intro x
  have heq :
      (fun y:w.adicCompletion L =>
        completionEquiv τ w' w'' h' (completionEquiv σ w w' h y)) =
      (fun y => completionEquiv (σ.trans τ) w w'' (by rw [mapEquiv_trans,h,h']) y):=by
    apply SIC.FinitePlace.funext_completion w
    · exact (continuous_completionEquiv τ w' w'' h').comp
        (continuous_completionEquiv σ w w' h)
    · exact continuous_completionEquiv (σ.trans τ) w w'' _
    · intro a
      simp only [completionEquiv_algebraMap]
      rfl
  exact congrFun heq x
@[simp]
theorem completionEquiv_refl :
    completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w)=RingEquiv.refl _:=by
  apply RingEquiv.ext
  intro x
  have heq :
      (fun y:w.adicCompletion L =>
        completionEquiv (RingEquiv.refl L) w w (mapEquiv_refl w) y)=id:=by
    apply SIC.FinitePlace.funext_completion w
    · exact continuous_completionEquiv (RingEquiv.refl L) w w _
    · exact continuous_id
    · intro a
      simp only [completionEquiv_algebraMap,RingEquiv.refl_apply,
        id_eq]
  exact congrFun heq x
end Completion
section Algebra
variable {K L L':Type*} [Field K] [Field L] [Field L'] [NumberField K] [NumberField L]
  [NumberField L'] [Algebra K L] [Algebra K L'] (σ:L ≃ₐ[K] L')
  (v:HeightOneSpectrum (𝓞 K))
omit [NumberField K] [NumberField L] [NumberField L'] in
theorem liesOver_mapEquiv (w:HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    (mapEquiv σ.toRingEquiv w).asIdeal.LiesOver v.asIdeal:=by
  exact Ideal.LiesOver.of_eq_map_equiv v.asIdeal
    (NumberField.RingOfIntegers.mapAlgEquiv σ) (mapEquiv_asIdeal σ.toRingEquiv w)
public def PrimeAbove.mapEquiv:PrimeAbove (L:=L) v ≃ PrimeAbove (L:=L') v where
  toFun w :=
    haveI:=liesOver_mapEquiv σ v (PrimeAbove.place v w)
    PrimeAbove.mk v (FinitePlace.mapEquiv σ.toRingEquiv (PrimeAbove.place v w))
  invFun w' :=
    haveI:=liesOver_mapEquiv σ.symm v (PrimeAbove.place v w')
    PrimeAbove.mk v (FinitePlace.mapEquiv σ.symm.toRingEquiv (PrimeAbove.place v w'))
  left_inv w:=by
    apply (PrimeAbove.place_injective v)
    simpa only [PrimeAbove.place_mk,AlgEquiv.symm_toRingEquiv,<- mapEquiv_symm] using
      (FinitePlace.mapEquiv σ.toRingEquiv).symm_apply_apply (PrimeAbove.place v w)
  right_inv w':=by
    apply (PrimeAbove.place_injective v)
    simpa only [PrimeAbove.place_mk,AlgEquiv.symm_toRingEquiv,<- mapEquiv_symm] using
      (FinitePlace.mapEquiv σ.toRingEquiv).apply_symm_apply (PrimeAbove.place v w')
variable (w:HeightOneSpectrum (𝓞 L)) (w':HeightOneSpectrum (𝓞 L'))
  [w.asIdeal.LiesOver v.asIdeal] [w'.asIdeal.LiesOver v.asIdeal]
  (h:FinitePlace.mapEquiv σ.toRingEquiv w=w')
@[simp]
theorem completionEquiv_completionMap (a:v.adicCompletion K) :
    completionEquiv σ.toRingEquiv w w' h (completionMap v w a)=completionMap v w' a:=by
  have heq :
      (fun y:v.adicCompletion K =>
        completionEquiv σ.toRingEquiv w w' h (completionMap v w y)) =
      (fun y => completionMap v w' y):=by
    apply SIC.FinitePlace.funext_completion v
    · exact (continuous_completionEquiv σ.toRingEquiv w w' h).comp
        (continuous_completionMap v w)
    · exact continuous_completionMap v w'
    · intro x
      simp only [completionMap_algebraMap,
        completionEquiv_algebraMap]
      exact congrArg (algebraMap L' (w'.adicCompletion L')) (σ.commutes x)
  exact congrFun heq a
public def completionAlgEquiv:w.adicCompletion L ≃ₐ[v.adicCompletion K] w'.adicCompletion L' :=
  AlgEquiv.ofRingEquiv (f:=completionEquiv σ.toRingEquiv w w' h)
    (completionEquiv_completionMap σ v w w' h)
end Algebra
section Action
variable {K L:Type*} [Field K] [Field L] [Algebra K L]
public instance instMulActionHeightOneSpectrum:MulAction (L ≃ₐ[K] L) (HeightOneSpectrum (𝓞 L)) where
  smul σ w:=mapEquiv σ.toRingEquiv w
  one_smul w:=by
    apply HeightOneSpectrum.ext
    rfl
  mul_smul σ τ w:=by
    apply HeightOneSpectrum.ext
    rfl
theorem smul_def (σ:L ≃ₐ[K] L) (w:HeightOneSpectrum (𝓞 L)) :
    σ • w=mapEquiv σ.toRingEquiv w :=
  rfl
open scoped Pointwise in
@[simp] theorem asIdeal_smul (σ:L ≃ₐ[K] L) (w:HeightOneSpectrum (𝓞 L)) :
    (σ • w).asIdeal=σ • w.asIdeal:=by
  rw [smul_def,mapEquiv_asIdeal,Ideal.pointwise_smul_def]
  rfl
public instance liesOver_smul (v:HeightOneSpectrum (𝓞 K)) (σ:L ≃ₐ[K] L)
    (w:HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    (σ • w).asIdeal.LiesOver v.asIdeal :=
  liesOver_mapEquiv σ v w
theorem completionEquiv_mul [NumberField L] (σ τ:L ≃ₐ[K] L)
    {w w' w'':HeightOneSpectrum (𝓞 L)} (hτ:τ • w=w') (hσ:σ • w'=w'')
    (y:w.adicCompletion L) :
    completionEquiv (σ*τ).toRingEquiv w w'' (by rw [<- smul_def,mul_smul,hτ,hσ]) y =
      completionEquiv σ.toRingEquiv w' w'' hσ (completionEquiv τ.toRingEquiv w w' hτ y):=by
  have heq:=completionEquiv_trans τ.toRingEquiv w w' hτ σ.toRingEquiv w'' hσ
  have hmul:(σ*τ).toRingEquiv=τ.toRingEquiv.trans σ.toRingEquiv:=by
    ext a
    rfl
  simpa only [hmul,RingEquiv.trans_apply] using
    congrArg (fun e:w.adicCompletion L ≃+* w''.adicCompletion L ↦ e y) heq.symm
variable [NumberField K] [NumberField L] (v:HeightOneSpectrum (𝓞 K))
public instance PrimeAbove.mulAction:MulAction (L ≃ₐ[K] L) (PrimeAbove (L:=L) v) where
  smul σ w:=PrimeAbove.mapEquiv σ v w
  one_smul w:=by
    apply PrimeAbove.place_injective v
    change FinitePlace.mapEquiv (1:L ≃ₐ[K] L).toRingEquiv
      (PrimeAbove.place v w)=_
    exact mapEquiv_refl (PrimeAbove.place v w)
  mul_smul σ τ w:=by
    apply PrimeAbove.place_injective v
    change FinitePlace.mapEquiv (σ*τ).toRingEquiv (PrimeAbove.place v w) =
      FinitePlace.mapEquiv σ.toRingEquiv
        (FinitePlace.mapEquiv τ.toRingEquiv (PrimeAbove.place v w))
    exact mapEquiv_trans τ.toRingEquiv σ.toRingEquiv (PrimeAbove.place v w)
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.place_smul (σ:L ≃ₐ[K] L) (w:PrimeAbove (L:=L) v) :
    PrimeAbove.place v (σ • w)=σ • PrimeAbove.place v w:=by
  rfl
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.mapEquiv_place_eq_of_smul_eq (σ:L ≃ₐ[K] L)
    (w w':PrimeAbove (L:=L) v) (h:σ • w=w') :
    FinitePlace.mapEquiv σ.toRingEquiv (PrimeAbove.place v w)=PrimeAbove.place v w':=by
  simpa only [PrimeAbove.place_smul,smul_def] using congrArg (PrimeAbove.place v) h
end Action
section Ramification
variable {F E L:Type*} [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]
variable [NumberField L]
variable [NumberField E]
end Ramification
end FinitePlace
end SIC
end
end
section -- SICs.ClassField.Ramification.Basic
noncomputable section
open NumberField
namespace SIC
universe u
variable {K:Type u} [Field K] [NumberField K]
theorem inertia_eq_bot_of_ramificationIdx_eq_one {L:Type*} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {p:Ideal (𝓞 K)} (hp:p ≠ ⊥) (𝔓:Ideal (𝓞 L)) [𝔓.IsPrime]
    [𝔓.LiesOver p] (h:𝔓.ramificationIdx (𝓞 K)=1):𝔓.inertia (L ≃ₐ[K] L)=⊥:=by
  have:p.IsPrime:=Ideal.isPrime_of_liesOver 𝔓 p
  have:p.IsMaximal:=Ideal.isMaximal_of_isPrime_of_ne_bot p hp
  have:Finite ((𝓞 K) ⧸ p):=inferInstance
  have:Finite p.ResidueField:=inferInstance
  have:PerfectField p.ResidueField:=PerfectField.ofFinite
  apply Subgroup.eq_bot_of_card_eq
  calc
    Nat.card ↑(𝔓.inertia (L ≃ₐ[K] L))=p.ramificationIdxIn (𝓞 L) :=
      Ideal.card_inertia_eq_ramificationIdxIn p 𝔓
    _=𝔓.ramificationIdx (𝓞 K) :=
      Ideal.ramificationIdxIn_eq_ramificationIdx p 𝔓 (L ≃ₐ[K] L)
    _=1:=h
end SIC
end
end
section -- SICs.ClassField.Frobenius.Basic
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain
namespace SIC
universe u v
public def IsFrobeniusAt
    (K:Type u) (H:Type v) [Field K] [NumberField K] [Field H]
    [Algebra K H] (g:H ≃ₐ[K] H)
    (p:Ideal (NumberField.RingOfIntegers K))
    (P:Ideal (NumberField.RingOfIntegers H)):Prop :=
  P.IsPrime /\ Ideal.comap (algebraMap _ _) P=p /\
    ∀ x:NumberField.RingOfIntegers H,
      NumberField.RingOfIntegers.mapRingEquiv g.toRingEquiv x - x ^ Ideal.absNorm p ∈ P
theorem IsFrobeniusAt.liesOver {K H:Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g:H ≃ₐ[K] H} {p:Ideal (𝓞 K)} {Q:Ideal (𝓞 H)}
    (hg:IsFrobeniusAt K H g p Q):Q.LiesOver p:=⟨hg.2.1.symm⟩
theorem IsFrobeniusAt.intro {K H:Type*} [Field K] [NumberField K] [Field H]
    [Algebra K H] {g:H ≃ₐ[K] H} {p:Ideal (𝓞 K)} {Q:Ideal (𝓞 H)}
    (hprime:Q.IsPrime) (hover:Q.LiesOver p)
    (hsub:∀ x:𝓞 H,
      RingOfIntegers.mapRingEquiv g.toRingEquiv x - x ^ Ideal.absNorm p ∈ Q) :
    IsFrobeniusAt K H g p Q:=⟨hprime,hover.1.symm,hsub⟩
variable {K:Type u} [Field K] [NumberField K] {H:Type v} [Field H] [NumberField H]
  [Algebra K H]
public def decompositionResidueEquiv [IsGalois K H] (p:Ideal (𝓞 K)) (Q:Ideal (𝓞 H))
    [Q.IsPrime] [Q.LiesOver p] (hp:p ≠ ⊥) (hunr:Q.ramificationIdx (𝓞 K)=1) :
    MulAction.stabilizer (H ≃ₐ[K] H) Q ≃* ((𝓞 H) ⧸ Q) ≃ₐ[(𝓞 K) ⧸ p] ((𝓞 H) ⧸ Q) :=
  MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom Q p (H ≃ₐ[K] H)) ⟨by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply (Subgroup.map_eq_bot_iff_of_injective _
      (MulAction.stabilizer (H ≃ₐ[K] H) Q).subtype_injective).mp
    rw [Ideal.Quotient.map_ker_stabilizer_subtype]
    exact inertia_eq_bot_of_ramificationIdx_eq_one hp Q hunr,
    Ideal.Quotient.stabilizerHom_surjective (H ≃ₐ[K] H) p Q⟩
variable {F E L:Type*} [Field F] [Field E] [Field L] [NumberField E] [NumberField L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L] [Normal F E]
omit [NumberField E] [NumberField L] in
public def conjugateOver (τ:L ≃ₐ[F] L) (g:L ≃ₐ[E] L):L ≃ₐ[E] L :=
  AlgEquiv.ofRingEquiv
    (f:=τ.toRingEquiv.symm.trans (g.toRingEquiv.trans τ.toRingEquiv)) (by
      intro x
      let σ:=τ.restrictNormal E
      obtain ⟨y,rfl⟩:=σ.surjective x
      change τ (g (τ.symm (algebraMap E L (σ y))))=algebraMap E L (σ y)
      rw [AlgEquiv.restrictNormal_commutes τ E y,τ.symm_apply_apply,
        g.commutes])
end SIC
end
end
section -- SICs.ClassField.Frobenius.Tower
noncomputable section
open scoped Pointwise
open NumberField
namespace SIC
universe u v
variable {K:Type u} [Field K] [NumberField K] {H:Type v} [Field H] [NumberField H]
  [Algebra K H]
end SIC
end
end
section -- SICs.ClassField.Splitting.PrimeCount
namespace SIC
open NumberField IsDedekindDomain
namespace FinitePlace
variable {K:Type*} [Field K] [NumberField K] (L:Type*) [Field L] [NumberField L] [Algebra K L]
public def SplitsCompletely (v:HeightOneSpectrum (𝓞 K)):Prop :=
  (v.asIdeal.primesOver (𝓞 L)).ncard=Module.finrank K L
variable {L}
theorem splitsCompletely_iff [IsGalois K L] (v:HeightOneSpectrum (𝓞 K))
    (w:HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    SplitsCompletely L v <->
      w.asIdeal.ramificationIdx (𝓞 K)=1 /\ w.asIdeal.inertiaDeg (𝓞 K)=1:=by
  have hfund:=Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (L ≃ₐ[K] L),
    IsGalois.card_aut_eq_finrank K L] at hfund
  have hn:0 < Module.finrank K L:=Module.finrank_pos
  constructor
  · intro hs
    unfold SplitsCompletely at hs
    rw [<- hs] at hfund hn
    have hprod:w.asIdeal.ramificationIdx (𝓞 K) *
        w.asIdeal.inertiaDeg (𝓞 K)=1:=by
      apply Nat.eq_of_mul_eq_mul_left hn
      simpa only [mul_one] using hfund
    constructor
    · exact Nat.eq_one_of_mul_eq_one_left (by simpa [mul_comm] using hprod)
    · exact Nat.eq_one_of_mul_eq_one_left hprod
  · rintro ⟨he,hf⟩
    unfold SplitsCompletely
    simpa only [he,hf,one_mul,mul_one] using hfund
theorem SplitsCompletely.absNorm_eq [IsGalois K L] {v:HeightOneSpectrum (𝓞 K)}
    (hv:SplitsCompletely L v) (w:HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] :
    Ideal.absNorm w.asIdeal=Ideal.absNorm v.asIdeal:=by
  have hf:=((splitsCompletely_iff v w).mp hv).2
  simpa only [hf,pow_one] using (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
end FinitePlace
variable {K:Type*} [Field K] [NumberField K] {L:Type*} [Field L] [NumberField L] [Algebra K L]
end SIC
end
section -- SICs.ClassField.Density.Splitting
namespace SIC
open NumberField IsDedekindDomain Filter Topology Asymptotics
variable {K:Type*} [Field K] [NumberField K] (L:Type*) [Field L] [NumberField L]
  [Algebra K L]
theorem degreeOne_below (w:HeightOneSpectrum (𝓞 L))
    (hw:(Ideal.absNorm w.asIdeal).Prime) :
    (Ideal.absNorm (FinitePlace.below (K:=K) w).asIdeal).Prime /\
      w.asIdeal.inertiaDeg (𝓞 K)=1:=by
  have hnorm:=Ideal.absNorm_pow_inertiaDeg
    (FinitePlace.below (K:=K) w).asIdeal w.asIdeal
  have hpow:(Ideal.absNorm (FinitePlace.below (K:=K) w).asIdeal ^
      w.asIdeal.inertiaDeg (𝓞 K)).Prime:=by
    rw [hnorm]
    exact hw
  have hf:=Nat.Prime.eq_one_of_pow hpow
  have heq:Ideal.absNorm (FinitePlace.below (K:=K) w).asIdeal =
      Ideal.absNorm w.asIdeal:=by simpa [hf] using hnorm
  exact ⟨heq.symm ▸ hw,hf⟩
theorem degreeOne_above_split [IsGalois K L] (v:HeightOneSpectrum (𝓞 K))
    (w:HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (hv:(Ideal.absNorm v.asIdeal).Prime) (hsplit:FinitePlace.SplitsCompletely L v) :
    (Ideal.absNorm w.asIdeal).Prime:=by
  rw [hsplit.absNorm_eq w]
  exact hv
public noncomputable def degreeOneUnramifiedEquiv [IsGalois K L] :
    (Σ v:{v:HeightOneSpectrum (𝓞 K) |
          (Ideal.absNorm v.asIdeal).Prime /\ FinitePlace.SplitsCompletely L v /\
            v ∉ FinitePlace.ramifiedSet K L},
        {w:HeightOneSpectrum (𝓞 L) | FinitePlace.below (K:=K) w=v.1}) ≃
      {w:HeightOneSpectrum (𝓞 L) |
        (Ideal.absNorm w.asIdeal).Prime /\
          FinitePlace.below (K:=K) w ∉ FinitePlace.ramifiedSet K L}:=by
  refine Equiv.sigmaSubtypeFiberEquivSubtype
    (f:=FinitePlace.below (K:=K) (L:=L)) ?_
  intro w
  constructor
  · intro hw
    have hdegree:=degreeOne_below (K:=K) L w hw.1
    have hsplit:FinitePlace.SplitsCompletely L (FinitePlace.below (K:=K) w) :=
      (FinitePlace.splitsCompletely_iff (FinitePlace.below (K:=K) w) w).2
        ⟨FinitePlace.ramificationIdx_eq_one_of_notMem_ramifiedSet (K:=K) w hw.2,
          hdegree.2⟩
    exact ⟨hdegree.1,hsplit,hw.2⟩
  · intro hv
    have hdegree:=degreeOne_above_split (K:=K) L
      (FinitePlace.below (K:=K) w) w hv.1 hv.2.1
    exact ⟨hdegree,hv.2.2⟩
end SIC
end
section -- SICs.ClassField.Frobenius.DegreeOne
namespace SIC
open NumberField IsDedekindDomain
variable {K:Type*} [Field K] [NumberField K] {L:Type*} [Field L] [NumberField L]
  [Algebra K L]
public def badConjugatePrimes (z:𝓞 L):Set (HeightOneSpectrum (𝓞 L)) :=
  {w | ∃ g:L ≃ₐ[K] L,RingOfIntegers.mapRingEquiv g.toRingEquiv z ≠ z /\
    RingOfIntegers.mapRingEquiv g.toRingEquiv z - z ∈ w.asIdeal}
end SIC
end
section -- SICs.ClassField.Completion.WeakApproximation
noncomputable section
open IsDedekindDomain NumberField
namespace SIC
theorem denseRange_normedExtensions {K:Type*} [Field K] {ι:Type*} [Finite ι]
    (v:ι -> AbsoluteValue K ℝ) (L:ι -> Type*) [∀ i,NormedRing (L i)]
    [∀ i,Algebra K (L i)] (hnontrivial:∀ i,(v i).IsNontrivial)
    (hpair:Pairwise fun i j ↦ ¬(v i).IsEquiv (v j))
    (hnorm:∀ i x,‖algebraMap K (L i) x‖=v i x)
    (hdense:∀ i,DenseRange (algebraMap K (L i))) :
    DenseRange (algebraMap K (∀ i,L i)):=by
  have hdense' (i:ι):DenseRange (algebraMap (WithAbs (v i)) (L i)):=by
    refine DenseRange.of_comp (g:=algebraMap K (WithAbs (v i))) ?_
    simpa [Function.comp_def,WithAbs.algebraMap_left_apply,
      WithAbs.algebraMap_right_apply] using hdense i
  have hcontinuous (i:ι):Continuous (algebraMap (WithAbs (v i)) (L i)):=by
    apply Isometry.continuous
    apply (AddMonoidHomClass.isometry_iff_norm _).2
    intro x
    simpa only [WithAbs.algebraMap_left_apply,WithAbs.norm_eq_apply_ofAbs] using
      hnorm i x.ofAbs
  have h:=(DenseRange.piMap hdense').comp
    (AbsoluteValue.denseRange_algebraMap_pi hnontrivial hpair)
    (Continuous.piMap hcontinuous)
  exact h
namespace FinitePlace
variable {K:Type*} [Field K] [NumberField K]
lemma adicAbv_isNontrivial (v:HeightOneSpectrum (𝓞 K)) :
    (HeightOneSpectrum.adicAbv K v).IsNontrivial:=by
  have hne:¬v.asIdeal <= (⊥:Ideal (𝓞 K)):=by
    intro h
    exact v.ne_bot (le_antisymm h bot_le)
  obtain ⟨x,hx,hx0⟩:=SetLike.not_le_iff_exists.mp hne
  refine ⟨algebraMap (𝓞 K) K x,?_,?_⟩
  · exact (FaithfulSMul.algebraMap_eq_zero_iff (𝓞 K) K).not.mpr (by simpa using hx0)
  · have hlt:HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K x) < 1:=by
      rw [<- NumberField.FinitePlace.norm_embedding]
      exact (FinitePlace.norm_lt_one_iff_mem K v x).2 hx
    exact ne_of_lt hlt
lemma adicAbv_not_isEquiv {v₁ v₂:HeightOneSpectrum (𝓞 K)} (h:v₁ ≠ v₂) :
    ¬(HeightOneSpectrum.adicAbv K v₁).IsEquiv (HeightOneSpectrum.adicAbv K v₂):=by
  have hne:¬v₁.asIdeal <= v₂.asIdeal:=by
    intro hle
    exact h (HeightOneSpectrum.ext (v₁.isMaximal.eq_of_le v₂.isMaximal.ne_top hle))
  obtain ⟨x,hx₁,hx₂⟩:=SetLike.not_le_iff_exists.mp hne
  have hlt:HeightOneSpectrum.adicAbv K v₁ (algebraMap (𝓞 K) K x) < 1:=by
    rw [<- NumberField.FinitePlace.norm_embedding]
    exact (FinitePlace.norm_lt_one_iff_mem K v₁ x).2 hx₁
  have heq:HeightOneSpectrum.adicAbv K v₂ (algebraMap (𝓞 K) K x)=1:=by
    rw [<- NumberField.FinitePlace.norm_embedding]
    exact (FinitePlace.norm_eq_one_iff_notMem K v₂ x).2 hx₂
  exact fun hequiv => (heq ▸ (hequiv.lt_one_iff.mp hlt)).false
theorem denseRange_algebraMap_pi {ι:Type*} [Finite ι]
    (v:ι -> HeightOneSpectrum (𝓞 K)) (hv:Function.Injective v) :
    DenseRange (algebraMap K (∀ i,(v i).adicCompletion K)):=by
  exact denseRange_normedExtensions (fun i => HeightOneSpectrum.adicAbv K (v i))
    (fun i => (v i).adicCompletion K) (fun i => adicAbv_isNontrivial (v i))
    (fun _ _ hij => adicAbv_not_isEquiv (hv.ne hij))
    (fun i x => NumberField.FinitePlace.norm_embedding (v i) x)
    (fun i => HeightOneSpectrum.denseRange_algebraMap (K:=K) (v:=v i))
end FinitePlace
end SIC
end
end
section -- SICs.ClassField.Ideles.Basic
noncomputable section
open scoped NumberField NumberField.AdeleRing RestrictedProduct
open IsDedekindDomain NumberField
namespace SIC
public abbrev InfiniteLocalIdele (K:Type*) [Field K] :=
  (v:InfinitePlace K) -> v.Completionˣ
public abbrev FiniteLocalIdele (K:Type*) [Field K] [NumberField K] :=
  Πʳ v:HeightOneSpectrum (NumberField.RingOfIntegers K),
    [(v.adicCompletion K)ˣ,
      (Submonoid.ofClass (v.adicCompletionIntegers K)).units]
public instance IdeleClassGroup.instIsMulCommutative (K:Type*) [Field K] [NumberField K] :
    IsMulCommutative (NumberField.IdeleClassGroup (𝓞 K) K) :=
  ⟨⟨fun a b ↦ mul_comm a b⟩⟩
namespace IdeleGroup
variable (K:Type*) [Field K] [NumberField K]
public def componentsEquiv :
    NumberField.IdeleGroup (𝓞 K) K ≃*
      InfiniteLocalIdele K × FiniteLocalIdele K :=
  MulEquiv.prodUnits.trans <|
    MulEquiv.prodCongr MulEquiv.piUnits
      (_root_.RestrictedProduct.unitsEquiv
        (fun v:HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K))
public def infiniteComponent (v:InfinitePlace K) :
    NumberField.IdeleGroup (𝓞 K) K →* v.Completionˣ :=
  (Pi.evalMonoidHom (fun v:InfinitePlace K ↦ v.Completionˣ) v).comp <|
    (MonoidHom.fst _ _).comp (componentsEquiv K).toMonoidHom
public def finiteComponent (v:HeightOneSpectrum (𝓞 K)) :
    NumberField.IdeleGroup (𝓞 K) K →* (v.adicCompletion K)ˣ :=
  (_root_.RestrictedProduct.evalMonoidHom
    (fun v:HeightOneSpectrum (𝓞 K) ↦ (v.adicCompletion K)ˣ) v).comp <|
      (MonoidHom.snd _ _).comp (componentsEquiv K).toMonoidHom
@[simp]
theorem infiniteComponent_apply
    (v:InfinitePlace K) (x:NumberField.IdeleGroup (𝓞 K) K) :
    infiniteComponent K v x=(componentsEquiv K x).1 v:=rfl
end IdeleGroup
namespace IdeleClassGroup
variable {K:Type*} [Field K] [NumberField K]
end IdeleClassGroup
namespace IdeleGroup
variable (K:Type*) [Field K] [NumberField K]
end IdeleGroup
namespace IdeleGroup
variable {K L M:Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M]
public def mapComponents (f:InfiniteLocalIdele K →* InfiniteLocalIdele L)
    (g:FiniteLocalIdele K →* FiniteLocalIdele L) :
    NumberField.IdeleGroup (𝓞 K) K →* NumberField.IdeleGroup (𝓞 L) L :=
  (componentsEquiv L).symm.toMonoidHom.comp <|
    (f.prodMap g).comp (componentsEquiv K).toMonoidHom
end IdeleGroup
end SIC
end
end
section -- SICs.RestrictedProductUnits
noncomputable section
open Filter Set Topology
open scoped RestrictedProduct
namespace SIC
namespace RestrictedProduct
variable {ι:Type*} (R:ι -> Type*) [∀ i,Monoid (R i)]
  (B:∀ i,Submonoid (R i)) [∀ i,TopologicalSpace (R i)]
public abbrev Base (𝓕:Filter ι):=Πʳ i,[R i,B i]_[𝓕]
public abbrev LocalUnits (𝓕:Filter ι) :=
  Πʳ i,[(R i)ˣ,(Submonoid.ofClass (B i)).units]_[𝓕]
public def inclusionHom {𝓕 𝓖:Filter ι} (h:𝓕 <= 𝓖) :
    Base R B 𝓖 →* Base R B 𝓕 where
  toFun:=_root_.RestrictedProduct.inclusion R (fun i ↦ (B i:Set (R i))) h
  map_one':=rfl
  map_mul' _ _:=rfl
theorem unitsEquiv_continuous_principal (T:Set ι) :
    Continuous
      (_root_.RestrictedProduct.unitsEquiv R :
        (Base R B (𝓟 T))ˣ -> LocalUnits R B (𝓟 T)):=by
  rw [_root_.RestrictedProduct.continuous_rng_of_principal_iff_forall]
  intro i
  apply Units.continuous_iff.mpr
  constructor
  · simpa [Function.comp_def] using
      (_root_.RestrictedProduct.continuous_eval i).comp
        (Units.continuous_val:Continuous (Units.val :
          (Base R B (𝓟 T))ˣ -> Base R B (𝓟 T)))
  · change Continuous (fun x:(Base R B (𝓟 T))ˣ ↦ (x.inv:Base R B (𝓟 T)) i)
    simpa [Function.comp_def] using
      (_root_.RestrictedProduct.continuous_eval i).comp
        (Units.continuous_coe_inv :
          Continuous (fun u:(Base R B (𝓟 T))ˣ ↦ (↑u⁻¹:Base R B (𝓟 T))))
theorem unitsEquiv_symm_continuous_principal (T:Set ι) :
    Continuous
      ((_root_.RestrictedProduct.unitsEquiv R :
        (Base R B (𝓟 T))ˣ ≃* LocalUnits R B (𝓟 T)).symm):=by
  apply Units.continuous_iff.mpr
  constructor
  · rw [_root_.RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro i
    change Continuous (fun x:LocalUnits R B (𝓟 T) ↦ (x i).val)
    simpa [Function.comp_def] using
      (Units.continuous_val:Continuous (Units.val:(R i)ˣ -> R i)).comp
        (_root_.RestrictedProduct.continuous_eval i :
          Continuous (fun x:LocalUnits R B (𝓟 T) ↦ x i))
  · rw [_root_.RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro i
    change Continuous (fun x:LocalUnits R B (𝓟 T) ↦ (x i).inv)
    simpa [Function.comp_def] using
      (Units.continuous_coe_inv:Continuous (fun u:(R i)ˣ ↦ (↑u⁻¹:R i))).comp
        (_root_.RestrictedProduct.continuous_eval i :
          Continuous (fun x:LocalUnits R B (𝓟 T) ↦ x i))
public def unitInclusionHom (T:Set ι) (hT:cofinite <= 𝓟 T) :
    (Base R B (𝓟 T))ˣ →* (Base R B cofinite)ˣ :=
  Units.map (inclusionHom R B hT)
omit [∀ i,TopologicalSpace (R i)] in
theorem exists_unitInclusion_eq (x:(Base R B cofinite)ˣ) :
    ∃ (T:Set ι) (hT:cofinite ≤ 𝓟 T) (y:(Base R B (𝓟 T))ˣ),
      unitInclusionHom R B T hT y=x:=by
  let T:Set ι:={i | x.val i ∈ B i /\ x.inv i ∈ B i}
  have hT_mem:T ∈ cofinite:=x.val.2.and x.inv.2
  have hT:cofinite <= 𝓟 T:=le_principal_iff.mpr hT_mem
  let yval:Base R B (𝓟 T) :=
    ⟨x.val.1,(show ∀ i ∈ T,x.val i ∈ B i from fun _ hi ↦ hi.1)⟩
  let yinv:Base R B (𝓟 T) :=
    ⟨x.inv.1,(show ∀ i ∈ T,x.inv i ∈ B i from fun _ hi ↦ hi.2)⟩
  let y:(Base R B (𝓟 T))ˣ :=
    ⟨yval,yinv,
      by
        ext i
        change x.val.1 i*x.inv.1 i=(1:Base R B cofinite).1 i
        exact congrArg (fun z:Base R B cofinite ↦ z.1 i) x.val_inv,
      by
        ext i
        change x.inv.1 i*x.val.1 i=(1:Base R B cofinite).1 i
        exact congrArg (fun z:Base R B cofinite ↦ z.1 i) x.inv_val⟩
  exact ⟨T,hT,y,by ext i;rfl⟩
theorem unitInclusion_isOpenEmbedding
    [hBopen:Fact (∀ i,IsOpen (B i:Set (R i)))]
    (T:Set ι) (hT:cofinite <= 𝓟 T) :
    IsOpenEmbedding (unitInclusionHom R B T hT):=by
  have hbase:IsOpenEmbedding (inclusionHom R B hT) :=
    _root_.RestrictedProduct.isOpenEmbedding_inclusion_principal hBopen.out hT
  exact .of_isEmbedding_isOpenMap hbase.isEmbedding.units_map
    (Units.isOpenMap_map hbase.injective hbase.isOpenMap)
theorem continuous_units_of_continuous_principal
    [Fact (∀ i,IsOpen (B i:Set (R i)))]
    {X:Type*} [TopologicalSpace X] {f:(Base R B cofinite)ˣ -> X}
    (hf:∀ (T:Set ι) (hT:cofinite ≤ 𝓟 T),
      Continuous (f ∘ unitInclusionHom R B T hT)) :
    Continuous f:=by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨T,hT,y,hy⟩:=exists_unitInclusion_eq R B x
  have hchart:=unitInclusion_isOpenEmbedding R B T hT
  rw [<- hy]
  exact hchart.continuousAt_iff.mp (hf T hT).continuousAt
theorem unitsEquiv_continuous_cofinite
    [Fact (∀ i,IsOpen (B i:Set (R i)))] :
    Continuous
      (_root_.RestrictedProduct.unitsEquiv R :
        (Base R B cofinite)ˣ -> LocalUnits R B cofinite):=by
  apply continuous_units_of_continuous_principal R B
  intro T hT
  have hlocal:Continuous
      (_root_.RestrictedProduct.inclusion (fun i ↦ (R i)ˣ)
        (fun i ↦ ((Submonoid.ofClass (B i)).units:Set (R i)ˣ)) hT ∘
          (_root_.RestrictedProduct.unitsEquiv R :
            (Base R B (𝓟 T))ˣ -> LocalUnits R B (𝓟 T))) :=
    (_root_.RestrictedProduct.continuous_inclusion hT).comp
      (unitsEquiv_continuous_principal R B T)
  exact hlocal
theorem unitsEquiv_symm_continuous_cofinite
    [Fact (∀ i,IsOpen (B i:Set (R i)))] :
    Continuous
      ((_root_.RestrictedProduct.unitsEquiv R :
        (Base R B cofinite)ˣ ≃* LocalUnits R B cofinite).symm):=by
  rw [_root_.RestrictedProduct.continuous_dom]
  intro T hT
  have hlocal:Continuous
      (unitInclusionHom R B T hT ∘
        (_root_.RestrictedProduct.unitsEquiv R :
          (Base R B (𝓟 T))ˣ ≃* LocalUnits R B (𝓟 T)).symm) :=
    (unitInclusion_isOpenEmbedding R B T hT).continuous.comp
      (unitsEquiv_symm_continuous_principal R B T)
  exact hlocal
public def unitsContinuousMulEquiv [Fact (∀ i,IsOpen (B i:Set (R i)))] :
    (Πʳ i,[R i,B i])ˣ ≃ₜ*
      Πʳ i,[(R i)ˣ,(Submonoid.ofClass (B i)).units]:=by
  exact
    { __:=_root_.RestrictedProduct.unitsEquiv R
      continuous_toFun:=unitsEquiv_continuous_cofinite R B
      continuous_invFun:=unitsEquiv_symm_continuous_cofinite R B }
variable {S:ι -> Type*} {G:ι -> Type*} [∀ i,SetLike (S i) (G i)]
  (A:∀ i,S i) [∀ i,One (G i)] [∀ i,OneMemClass (S i) (G i)]
  [∀ i,TopologicalSpace (G i)] [DecidableEq ι]
end RestrictedProduct
end SIC
end
end
section -- SICs.ClassField.Ideles.Topology
noncomputable section
open Filter Set Topology
open scoped RestrictedProduct
namespace SIC
namespace FiniteAdeleRing
open NumberField IsDedekindDomain
section FiniteAdeleTopology
variable (R K:Type*) [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
public def unitsContinuousEquiv :
    (IsDedekindDomain.FiniteAdeleRing R K)ˣ ≃ₜ*
      Πʳ v:HeightOneSpectrum R,
        [(v.adicCompletion K)ˣ,
          (Submonoid.ofClass (v.adicCompletionIntegers K)).units]:=by
  letI:Fact (∀ v:HeightOneSpectrum R,
      IsOpen (v.adicCompletionIntegers K:Set (v.adicCompletion K))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  letI:Fact (∀ v:HeightOneSpectrum R,
      IsOpen (Submonoid.ofClass (v.adicCompletionIntegers K) :
        Set (v.adicCompletion K))) :=
    ⟨fun v ↦ (inferInstance:Fact (∀ w:HeightOneSpectrum R,
      IsOpen (w.adicCompletionIntegers K:Set (w.adicCompletion K)))).out v⟩
  change
    (Πʳ v:HeightOneSpectrum R,
      [v.adicCompletion K,v.adicCompletionIntegers K])ˣ ≃ₜ*
        Πʳ v:HeightOneSpectrum R,
          [(v.adicCompletion K)ˣ,
            (Submonoid.ofClass (v.adicCompletionIntegers K)).units]
  exact SIC.RestrictedProduct.unitsContinuousMulEquiv
    (fun v:HeightOneSpectrum R ↦ v.adicCompletion K)
    (fun v:HeightOneSpectrum R ↦ Submonoid.ofClass (v.adicCompletionIntegers K))
end FiniteAdeleTopology
end FiniteAdeleRing
namespace IdeleGroup
open NumberField IsDedekindDomain
public instance instIsTopologicalGroupFiniteLocalIdele
    (K:Type*) [Field K] [NumberField K]:IsTopologicalGroup (FiniteLocalIdele K):=by
  let:Fact (∀ v:HeightOneSpectrum (𝓞 K),
      IsOpen ((Submonoid.ofClass (v.adicCompletionIntegers K)).units :
        Set (v.adicCompletion K)ˣ)) :=
    ⟨fun v => Submonoid.isOpen_units (Valued.isOpen_valuationSubring (v.adicCompletion K))⟩
  infer_instance
public def componentsContinuousEquiv
    (K:Type*) [Field K] [NumberField K] :
    NumberField.IdeleGroup (𝓞 K) K ≃ₜ*
      InfiniteLocalIdele K × FiniteLocalIdele K:=by
  refine
    { __:=componentsEquiv K
      continuous_toFun:=?_
      continuous_invFun:=?_ }
  · exact
      ((ContinuousMulEquiv.piUnits (M:=fun v:NumberField.InfinitePlace K ↦
          v.Completion)).continuous.prodMap
        (FiniteAdeleRing.unitsContinuousEquiv (𝓞 K) K).continuous).comp
        (Homeomorph.prodUnits (α:=NumberField.InfiniteAdeleRing K)
          (β:=IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).continuous
  · exact
      (Homeomorph.prodUnits (α:=NumberField.InfiniteAdeleRing K)
        (β:=IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)).symm.continuous.comp
        ((ContinuousMulEquiv.piUnits (M:=fun v:NumberField.InfinitePlace K ↦
          v.Completion)).symm.continuous.prodMap
          (FiniteAdeleRing.unitsContinuousEquiv (𝓞 K) K).symm.continuous)
end IdeleGroup
namespace IdeleGroup
open NumberField IsDedekindDomain
variable {K L M:Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M]
end IdeleGroup
end SIC
end
end
section -- SICs.ClassField.Local.UnitGroups
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField WithZero
namespace SIC
universe u
namespace FinitePlace
variable {K:Type u} [Field K] [NumberField K]
public abbrev completionIntegers
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :=
  v.adicCompletionIntegers K
public abbrev unitGroup
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Subgroup (v.adicCompletion K)ˣ :=
  (Submonoid.ofClass (v.adicCompletionIntegers K)).units
theorem mem_unitGroup_iff_valued
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x:(v.adicCompletion K)ˣ) :
    x ∈ unitGroup v <-> Valued.v (x:v.adicCompletion K)=1:=by
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
public def completionIntegersMulEquiv
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (Submonoid.ofClass (completionIntegers v)) ≃* completionIntegers v where
  toFun x:=⟨x.1,x.2⟩
  invFun x:=⟨x.1,x.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
  map_mul' _ _:=rfl
public def unitGroupEquivIntegersUnits
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    unitGroup v ≃* (completionIntegers v)ˣ :=
  (Submonoid.ofClass (completionIntegers v)).unitsEquivUnitsType.trans
    (Units.mapEquiv (completionIntegersMulEquiv v))
public def unitReduction
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) (n:ℕ) :
    unitGroup v →*
      ((completionIntegers v) ⧸
        ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n))ˣ :=
  (Units.map (Ideal.Quotient.mk
    ((IsLocalRing.maximalIdeal (completionIntegers v)) ^ n)).toMonoidHom).comp
      (unitGroupEquivIntegersUnits v).toMonoidHom
public def higherUnitGroup
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) (n:ℕ) :
    Subgroup (v.adicCompletion K)ˣ :=
  (unitReduction v n).ker.map (unitGroup v).subtype
public def integralUniformizer (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    NumberField.RingOfIntegers K :=
  (v.intValuation_exists_uniformizer).choose
theorem valued_integralUniformizer
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    v.intValuation (integralUniformizer v)=WithZero.exp (-1:ℤ) :=
  (v.intValuation_exists_uniformizer).choose_spec
public def uniformizer (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (v.adicCompletion K)ˣ:=by
  have hπ:(integralUniformizer v:K) ≠ 0:=by
    intro hz
    have hz':integralUniformizer v=0 :=
      RingOfIntegers.coe_injective (by simpa using hz)
    have hv:=valued_integralUniformizer v
    rw [hz',map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  exact Units.mk0 (algebraMap K (v.adicCompletion K) (integralUniformizer v:K))
    ((algebraMap K (v.adicCompletion K)).injective.ne hπ)
@[simp]
theorem valued_uniformizer (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Valued.v (uniformizer v:v.adicCompletion K)=WithZero.exp (-1:ℤ):=by
  change Valued.v ((integralUniformizer v:K):v.adicCompletion K)=_
  rw [v.valuedAdicCompletion_eq_valuation',v.valuation_of_algebraMap]
  exact valued_integralUniformizer v
theorem mul_zpow_uniformizer_mem_unitGroup
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x y:(v.adicCompletion K)ˣ)
    (hy:Valued.v (y:v.adicCompletion K)=WithZero.exp (-1:ℤ)) :
    x*y ^ WithZero.log (Valued.v (x:v.adicCompletion K)) ∈ unitGroup v:=by
  let k:ℤ:=WithZero.log (Valued.v (x:v.adicCompletion K))
  have hx0:Valued.v (x:v.adicCompletion K) ≠ 0:=by
    simp [Units.ne_zero x]
  have hxval:Valued.v (x:v.adicCompletion K)=WithZero.exp k :=
    (WithZero.exp_log hx0).symm
  apply (mem_unitGroup_iff_valued v _).mpr
  rw [Units.val_mul,Units.val_zpow_eq_zpow_val,map_mul,map_zpow₀,hxval,hy,
    <- WithZero.exp_zsmul,<- WithZero.exp_add]
  simp [k]
section Valuation
variable {L:Type*} [Field L] [NumberField L] (w:HeightOneSpectrum (𝓞 L))
public def unitsValuation:(w.adicCompletion L)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Valued.v:Valuation (w.adicCompletion L) ℤᵐ⁰).toMonoidWithZeroHom.toMonoidHom)
@[simp]
theorem coe_unitsValuation (x:(w.adicCompletion L)ˣ) :
    ((unitsValuation w x:Multiplicative ℤ):ℤᵐ⁰)=Valued.v (x:w.adicCompletion L):=by
  exact WithZero.coe_unitsWithZeroEquiv_eq_units_val _
theorem unitsValuation_eq_one_iff {x:(w.adicCompletion L)ˣ} :
    unitsValuation w x=1 <-> x ∈ unitGroup w:=by
  rw [mem_unitGroup_iff_valued,<- coe_unitsValuation]
  exact WithZero.coe_injective.eq_iff.symm
theorem unitsValuation_uniformizer
    (v:HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    unitsValuation v (uniformizer v)=Multiplicative.ofAdd (-1:ℤ):=by
  apply WithZero.coe_injective
  rw [coe_unitsValuation,valued_uniformizer]
  rfl
public def unitsEquivUnitGroupProd (v:HeightOneSpectrum (𝓞 L)) :
    (v.adicCompletion L)ˣ ≃* unitGroup v × Multiplicative ℤ:=by
  let π:=(uniformizer v)⁻¹
  have hπ:unitsValuation v π=Multiplicative.ofAdd (1:ℤ):=by
    dsimp [π]
    rw [map_inv,unitsValuation_uniformizer]
    rfl
  let f:=(unitGroup v).subtype.coprod (zpowersHom _ π)
  have hf (x:unitGroup v × Multiplicative ℤ) :
      unitsValuation v (f x)=x.2:=by
    change unitsValuation v (x.1*π ^ x.2.toAdd)=x.2
    rw [map_mul,map_zpow,(unitsValuation_eq_one_iff v).mpr x.1.property,hπ,one_mul]
    change Multiplicative.ofAdd (x.2.toAdd*1)=x.2
    rw [mul_one]
    rfl
  exact (MulEquiv.ofBijective f ⟨by
    intro x y hxy
    have hval:x.2=y.2:=by rw [<- hf x,<- hf y,hxy]
    apply Prod.ext _ hval
    apply Subtype.ext
    apply mul_right_cancel (b:=π ^ x.2.toAdd)
    change (x.1:(v.adicCompletion L)ˣ)*π ^ x.2.toAdd =
      y.1*π ^ y.2.toAdd at hxy
    simpa only [hval] using hxy,by
    intro x
    let m:=unitsValuation v x
    have hmem:x / π ^ m.toAdd ∈ unitGroup v:=by
      convert (postTransparency:=.default) mul_zpow_uniformizer_mem_unitGroup v x (uniformizer v) (valued_uniformizer v) using 1
      have hm:WithZero.log (Valued.v (x:v.adicCompletion L))=m.toAdd:=by
        rw [<- coe_unitsValuation]
        exact WithZero.log_exp _
      simp [π,div_eq_mul_inv,hm]
    refine ⟨(⟨x / π ^ m.toAdd,hmem⟩,m),?_⟩
    change x / π ^ m.toAdd*π ^ m.toAdd=x
    exact div_mul_cancel x _⟩).symm
end Valuation
end FinitePlace
end SIC
end
end
section -- SICs.ClassField.Ideles.Approximation
noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField
namespace SIC
universe u
namespace IdeleGroup
variable {K:Type*} [Field K] [NumberField K]
public def selectedComponents (S:Finset (HeightOneSpectrum (𝓞 K))) :
    NumberField.IdeleGroup (𝓞 K) K →*
      InfiniteLocalIdele K × (∀ v:S,(v.1.adicCompletion K)ˣ) :=
  (MonoidHom.pi (infiniteComponent K)).prod
    (MonoidHom.pi (fun v:S => finiteComponent K v.1))
public def selectedSection (S:Finset (HeightOneSpectrum (𝓞 K)))
    (x:InfiniteLocalIdele K × (∀ v:S,(v.1.adicCompletion K)ˣ)) :
    NumberField.IdeleGroup (𝓞 K) K:=by
  classical
  exact (componentsContinuousEquiv K).symm
    (x.1,∏ v:S,_root_.RestrictedProduct.mulSingle
      (fun w:HeightOneSpectrum (𝓞 K) =>
        FinitePlace.unitGroup w) v.1 (x.2 v))
public def awaySubgroup (S:Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (NumberField.IdeleGroup (𝓞 K) K) :=
  (selectedComponents S).ker
end IdeleGroup
end SIC
end
end
section -- SICs.ClassField.Completion.FiniteBaseChange
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct SIC.FinitePlace
namespace SIC
namespace FinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  (v:HeightOneSpectrum (𝓞 K))
public def baseChangeAlgHom :
    v.adicCompletion K ⊗[K] L →ₐ[v.adicCompletion K]
      ∀ w:PrimeAbove (L:=L) v,(PrimeAbove.place v w).adicCompletion L :=
  baseChangePi fun w ↦ IsScalarTower.toAlgHom K L ((PrimeAbove.place v w).adicCompletion L)
@[simp]
theorem baseChangeAlgHom_tmul (a:v.adicCompletion K) (x:L) (w:PrimeAbove (L:=L) v) :
    baseChangeAlgHom v (a ⊗ₜ x) w =
      algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) a *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L) x:=by
  exact baseChangePi_tmul _ a x w
theorem baseChangeAlgHom_surjective:Function.Surjective (baseChangeAlgHom (L:=L) v):=by
  apply surjective_of_denseRange_tmul (baseChangeAlgHom (L:=L) v).toLinearMap
  convert (postTransparency:=.default) denseRange_algebraMap_pi (PrimeAbove.place (L:=L) v)
    (PrimeAbove.place_injective v) using 1
  ext x w
  simp
theorem mem_pow_of_norm {L:Type*} [Field L] [NumberField L]
    (w:HeightOneSpectrum (𝓞 L)) (y:𝓞 L) (n:ℕ)
    (h:‖NumberField.FinitePlace.embedding w (algebraMap (𝓞 L) L y)‖ <=
      (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
        (WithZero.exp (-(n:ℤ))):ℝ)):y ∈ w.asIdeal ^ n:=by
  rw [NumberField.FinitePlace.norm_embedding_int] at h
  apply (w.intValuation_le_pow_iff_mem y n).mp
  apply (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal w)).le_iff_le.mp
  exact_mod_cast h
theorem mem_map_of_norm (v:HeightOneSpectrum (𝓞 K)) (y:𝓞 L)
    (h:∀ w:SIC.FinitePlace.PrimeAbove (L:=L) v,
      ‖NumberField.FinitePlace.embedding (SIC.FinitePlace.PrimeAbove.place v w)
        (algebraMap (𝓞 L) L y)‖ <=
      (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
        (WithZero.exp (-(w.1.ramificationIdx (𝓞 K):ℤ))):ℝ)) :
    y ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal:=by
  have hfactor:Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal =
      ∏ w:SIC.FinitePlace.PrimeAbove (L:=L) v,
        w.1 ^ w.1.ramificationIdx (𝓞 K):=by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow v.ne_bot]
    exact (Finset.prod_set_coe (v.asIdeal.primesOver (𝓞 L))).symm
  rw [hfactor]
  have hprod:=IsDedekindDomain.HeightOneSpectrum.inf_pow_eq_prod
    (s:=Finset.univ)
    (f:=SIC.FinitePlace.PrimeAbove.place (L:=L) v)
    (e:=fun w:SIC.FinitePlace.PrimeAbove (L:=L) v => w.1.ramificationIdx (𝓞 K))
    (by intro i hi j hj hij;exact (SIC.FinitePlace.PrimeAbove.place_injective v).ne hij)
  change (Finset.univ.inf fun i:SIC.FinitePlace.PrimeAbove (L:=L) v =>
    i.1 ^ i.1.ramificationIdx (𝓞 K)) =
    ∏ i:SIC.FinitePlace.PrimeAbove (L:=L) v,
      i.1 ^ i.1.ramificationIdx (𝓞 K) at hprod
  rw [<- hprod]
  simp only [Finset.inf_eq_iInf,Finset.mem_univ,iInf_true]
  rw [Submodule.mem_iInf]
  intro w
  exact mem_pow_of_norm (SIC.FinitePlace.PrimeAbove.place v w) y _ (h w)
theorem threshold_eq (v:HeightOneSpectrum (𝓞 K))
    (w:SIC.FinitePlace.PrimeAbove (L:=L) v) :
    ((Ideal.absNorm v.asIdeal:ℝ)⁻¹) ^
      (w.1.ramificationIdx (𝓞 K)*w.1.inertiaDeg (𝓞 K)) =
    (WithZeroMulInt.toNNReal
      (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
      (WithZero.exp (-(w.1.ramificationIdx (𝓞 K):ℤ))):ℝ):=by
  rw [WithZeroMulInt.toNNReal_neg_apply
    (HeightOneSpectrum.absNorm_ne_zero (SIC.FinitePlace.PrimeAbove.place v w))
    WithZero.exp_ne_zero]
  change _=((Ideal.absNorm w.1:ℝ) ^
    (-(w.1.ramificationIdx (𝓞 K):ℤ)))
  rw [zpow_neg,zpow_natCast]
  rw [<- inv_pow,mul_comm,pow_mul]
  congr 1
  rw [inv_pow,<- Nat.cast_pow,Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1]
local instance {R:Type*} [CommRing R] (I:Ideal R) [I.IsMaximal]:Field (R ⧸ I):=Ideal.Quotient.field I
public abbrev ResidueIndex (v:HeightOneSpectrum (𝓞 K)) :=
  Module.Free.ChooseBasisIndex (𝓞 K ⧸ v.asIdeal)
    (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal)
public noncomputable def residueBasis (v:HeightOneSpectrum (𝓞 K)) :
    Module.Basis (ResidueIndex (L:=L) v) (𝓞 K ⧸ v.asIdeal)
      (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal) :=
  Module.Free.chooseBasis _ _
public noncomputable def residueLift (v:HeightOneSpectrum (𝓞 K))
    (i:ResidueIndex (L:=L) v):𝓞 L :=
  (Ideal.Quotient.mk_surjective (residueBasis v i)).choose
theorem residueLift_mk (v:HeightOneSpectrum (𝓞 K))
    (i:ResidueIndex (L:=L) v) :
    Ideal.Quotient.mk (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal)
      (residueLift v i)=residueBasis v i :=
  (Ideal.Quotient.mk_surjective (residueBasis v i)).choose_spec
theorem finrank_residueQuotient
    (v:HeightOneSpectrum (𝓞 K)) :
    Module.finrank (𝓞 K ⧸ v.asIdeal)
      (𝓞 L ⧸ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal) =
    Module.finrank K L:=by
  let p:=v.asIdeal
  let q:=Ideal.map (algebraMap (𝓞 K) (𝓞 L)) p
  let eκ:(𝓞 K ⧸ p) ≃ₐ[𝓞 K] p.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom (𝓞 K) (𝓞 K ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField
  let e:(𝓞 L ⧸ q) ≃+* p.Fiber (𝓞 L) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝓞 L) p).toRingEquiv.trans
      (((Algebra.TensorProduct.congr (AlgEquiv.refl:𝓞 L ≃ₐ[𝓞 K] 𝓞 L) eκ).trans
        (Algebra.TensorProduct.comm (𝓞 K) (𝓞 L) p.ResidueField)).toRingEquiv)
  have he_mk (x:𝓞 L):e (Ideal.Quotient.mk q x) =
      (1:p.ResidueField) ⊗ₜ[𝓞 K] x:=by
    change (Algebra.TensorProduct.comm (𝓞 K) (𝓞 L) p.ResidueField)
      ((Algebra.TensorProduct.map (AlgHom.id (𝓞 K) (𝓞 L)) (eκ:(𝓞 K ⧸ p) →ₐ[𝓞 K] p.ResidueField))
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝓞 L) p)
          (Ideal.Quotient.mk q x)))=_
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
      Algebra.TensorProduct.map_tmul,AlgHom.id_apply,map_one,
      Algebra.TensorProduct.comm_tmul]
  have heq:Module.finrank (𝓞 K ⧸ p) (𝓞 L ⧸ q) =
      Module.finrank p.ResidueField (p.Fiber (𝓞 L)):=by
    apply Algebra.finrank_eq_of_equiv_equiv eκ.toRingEquiv e
    apply RingHom.ext
    intro x
    obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective x
    have hquot:(algebraMap (𝓞 K ⧸ p) (𝓞 L ⧸ q)) (Ideal.Quotient.mk p r) =
        Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) r):=rfl
    simp only [RingHom.comp_apply]
    rw [hquot]
    change (algebraMap p.ResidueField (p.Fiber (𝓞 L)))
      (eκ (Ideal.Quotient.mk p r))=e (Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) r))
    rw [he_mk]
    change eκ (Ideal.Quotient.mk p r) ⊗ₜ[𝓞 K] (1:𝓞 L) =
      (1:p.ResidueField) ⊗ₜ[𝓞 K] ((algebraMap (𝓞 K) (𝓞 L)) r)
    rw [show eκ (Ideal.Quotient.mk p r)=algebraMap (𝓞 K) p.ResidueField r from rfl]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
  rw [heq,Ideal.finrank_fiber_eq_finrank]
  exact (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm
theorem lifted_sum_at_place (v:HeightOneSpectrum (𝓞 K))
    (a:ResidueIndex (L:=L) v -> v.adicCompletion K)
    (c:ResidueIndex (L:=L) v -> 𝓞 K)
    (hrel:∀ w:PrimeAbove (L:=L) v,
      ∑ i,algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i))=0)
    (w:PrimeAbove (L:=L) v) :
    algebraMap L ((PrimeAbove.place v w).adicCompletion L)
      (algebraMap (𝓞 L) L (∑ i,c i • residueLift v i)) =
    ∑ i,algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i) *
      algebraMap L ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 L) L (residueLift v i)):=by
  have hbase:algebraMap L ((PrimeAbove.place v w).adicCompletion L)
      (algebraMap (𝓞 L) L (∑ i,c i • residueLift v i)) =
    ∑ i,algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i)) *
      algebraMap L ((PrimeAbove.place v w).adicCompletion L)
        (algebraMap (𝓞 L) L (residueLift v i)):=by
    simp only [map_sum,Algebra.smul_def,map_mul]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    rw [<- IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      <- IsScalarTower.algebraMap_apply K L ((PrimeAbove.place v w).adicCompletion L),
      IsScalarTower.algebraMap_apply K (v.adicCompletion K)
        ((PrimeAbove.place v w).adicCompletion L),
      <- IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
  rw [hbase]
  simp only [map_sub,sub_mul,Finset.sum_sub_distrib,hrel w,sub_zero]
theorem lifted_sum_mem_map
    (v:HeightOneSpectrum (𝓞 K))
    (a:ResidueIndex (L:=L) v -> v.adicCompletion K)
    (c:ResidueIndex (L:=L) v -> 𝓞 K)
    (hc:∀ i,‖a i - algebraMap (𝓞 K) (v.adicCompletion K) (c i)‖ <
      (Ideal.absNorm v.asIdeal:ℝ)⁻¹)
    (hrel:∀ w:PrimeAbove (L:=L) v,
      ∑ i,algebraMap (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i))=0) :
    (∑ i,c i • residueLift v i) ∈
      Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal:=by
  apply mem_map_of_norm v (∑ i,c i • residueLift v i)
  intro w
  let E:=(SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L
  let e:=w.1.ramificationIdx (𝓞 K)
  let f:=w.1.inertiaDeg (𝓞 K)
  let t:ℝ:=(Ideal.absNorm v.asIdeal:ℝ)⁻¹
  change ‖algebraMap L E (algebraMap (𝓞 L) L (∑ i,c i • residueLift v i))‖ ≤ _
  rw [lifted_sum_at_place v a c hrel w]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (by positivity)
  intro i hi
  have hdiff:‖algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i‖ < t:=by
    simpa only [norm_sub_rev] using hc i
  have hmap :
      ‖algebraMap (v.adicCompletion K) E
          (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i)‖ <= t ^ (e*f):=by
    change ‖SIC.FinitePlace.completionMap v
      (SIC.FinitePlace.PrimeAbove.place v w) _‖ <= _
    rw [SIC.FinitePlace.completionMap_norm]
    change ‖algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i‖ ^ (e*f) <=
      t ^ (e*f)
    exact pow_le_pow_left₀ (norm_nonneg _) hdiff.le _
  have hb:‖algebraMap L E
      (algebraMap (𝓞 L) L (residueLift v i))‖ <= 1 :=
    NumberField.FinitePlace.norm_le_one L (SIC.FinitePlace.PrimeAbove.place v w)
      (residueLift v i)
  calc
    ‖algebraMap (v.adicCompletion K) E
        (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i) *
      algebraMap L E (algebraMap (𝓞 L) L (residueLift v i))‖ =
        ‖algebraMap (v.adicCompletion K) E
          (algebraMap (𝓞 K) (v.adicCompletion K) (c i) - a i)‖ *
        ‖algebraMap L E (algebraMap (𝓞 L) L (residueLift v i))‖:=norm_mul _ _
    _ <= t ^ (e*f)*1:=by gcongr
    _=_:=by simpa only [mul_one] using threshold_eq v w
theorem no_integral_relation
    (v:HeightOneSpectrum (𝓞 K))
    (a:ResidueIndex (L:=L) v -> v.adicCompletion K)
    (ha:∀ i,‖a i‖ ≤ 1) (j:ResidueIndex (L:=L) v) (haj:a j=1)
    (hrel:∀ w:SIC.FinitePlace.PrimeAbove (L:=L) v,
      ∑ i,algebraMap (v.adicCompletion K)
        ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L) (a i) *
        algebraMap L ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v i))=0):False:=by
  classical
  choose c hc using fun i => exists_integral_approx v (ha i)
  let y:𝓞 L:=∑ i,c i • residueLift v i
  have hyP:y ∈ Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal:=by
    simpa only [y] using lifted_sum_mem_map v a c hc hrel
  let q:=Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal
  have hy0:Ideal.Quotient.mk q y=0:=(Ideal.Quotient.eq_zero_iff_mem).mpr hyP
  have hres:(∑ i,(Ideal.Quotient.mk v.asIdeal (c i)) • residueBasis v i)=0:=by
    calc
      (∑ i,(Ideal.Quotient.mk v.asIdeal (c i)) • residueBasis v i) =
        Ideal.Quotient.mk q y:=by
          simp only [y,map_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [<- residueLift_mk v i]
          change (Ideal.Quotient.mk v.asIdeal (c i)) •
            (Ideal.Quotient.mk q (residueLift v i)) =
            Ideal.Quotient.mk q ((algebraMap (𝓞 K) (𝓞 L)) (c i)*residueLift v i)
          exact Ideal.Quotient.mk_smul_mk_quotient_map_quotient (c i) (residueLift v i)
      _=0:=hy0
  have hc0:Ideal.Quotient.mk v.asIdeal (c j)=0 :=
    (Fintype.linearIndependent_iff.mp (residueBasis v).linearIndependent) _ hres j
  have hcP:c j ∈ v.asIdeal:=(Ideal.Quotient.eq_zero_iff_mem).mp hc0
  have hcn:‖algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ < 1 :=
    (NumberField.FinitePlace.norm_lt_one_iff_mem K v (c j)).mpr hcP
  have happroxj:‖(1:v.adicCompletion K) -
      algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ <
      (Ideal.absNorm v.asIdeal:ℝ)⁻¹:=by simpa only [haj] using hc j
  have ht1:(Ideal.absNorm v.asIdeal:ℝ)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have hcontra:=IsUltrametricDist.norm_add_le_max
    ((1:v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) (c j))
    (algebraMap (𝓞 K) (v.adicCompletion K) (c j))
  have hlt:max
      ‖(1:v.adicCompletion K) - algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖
      ‖algebraMap (𝓞 K) (v.adicCompletion K) (c j)‖ < 1 :=
    max_lt (happroxj.trans ht1) hcn
  simp only [sub_add_cancel,norm_one] at hcontra
  exact (not_lt_of_ge hcontra) hlt
theorem localLI
    (v:HeightOneSpectrum (𝓞 K)) :
    LinearIndependent (v.adicCompletion K)
      (fun i:ResidueIndex (L:=L) v =>
        SIC.FinitePlace.baseChangeAlgHom v
          ((1:v.adicCompletion K) ⊗ₜ[K] (algebraMap (𝓞 L) L (residueLift v i)))):=by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  by_contra hgi
  let s:Finset (ResidueIndex (L:=L) v):=Finset.univ.filter (fun j => g j ≠ 0)
  have hs:s.Nonempty:=⟨i,by simp [s,hgi]⟩
  obtain ⟨j,hj,hmax⟩:=s.exists_max_image (fun k => ‖g k‖) hs
  have hgj:g j ≠ 0:=(Finset.mem_filter.mp hj).2
  let a k:=g k / g j
  have ha k:‖a k‖ <= 1:=by
    by_cases hgk:g k=0
    · simp [a,hgk]
    · have hk:k ∈ s:=by simp [s,hgk]
      have hle:=hmax k hk
      dsimp [a]
      rw [norm_div]
      exact (div_le_one (norm_pos_iff.mpr hgj)).mpr hle
  have haj:a j=1:=div_self hgj
  have hsum':∑ k,a k • SIC.FinitePlace.baseChangeAlgHom v
          ((1:v.adicCompletion K) ⊗ₜ[K] (algebraMap (𝓞 L) L (residueLift v k)))=0:=by
    have h:=congrArg (fun z => (g j)⁻¹ • z) hsum
    simpa only [Finset.smul_sum,smul_smul,inv_mul_eq_div,inv_smul_smul,smul_zero,a]
      using h
  have hrel (w:SIC.FinitePlace.PrimeAbove (L:=L) v) :
      ∑ k,algebraMap (v.adicCompletion K)
          ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L) (a k) *
        algebraMap L ((SIC.FinitePlace.PrimeAbove.place v w).adicCompletion L)
          (algebraMap (𝓞 L) L (residueLift v k))=0:=by
    have hw:=congrArg (fun z => z w) hsum'
    simpa [SIC.FinitePlace.baseChangeAlgHom_tmul,Pi.mul_apply,Algebra.smul_def] using hw
  exact (no_integral_relation v a ha j haj hrel).elim
theorem residueLift_linearIndependent
    (v:HeightOneSpectrum (𝓞 K)) :
    LinearIndependent K (fun i:ResidueIndex (L:=L) v =>
      algebraMap (𝓞 L) L (residueLift v i)):=by
  let f:L →ₗ[K] (∀ w:PrimeAbove (L:=L) v,
      (PrimeAbove.place v w).adicCompletion L) :=
    ((baseChangeAlgHom v).restrictScalars K).toLinearMap.comp
      Algebra.TensorProduct.includeRight.toLinearMap
  apply LinearIndependent.of_comp f
  exact (localLI (L:=L) v).restrict_scalars' K
theorem residueIndex_card
    (v:HeightOneSpectrum (𝓞 K)) :
    Fintype.card (ResidueIndex (L:=L) v)=Module.finrank K L:=by
  rw [<- Module.finrank_eq_card_basis (residueBasis v)]
  exact finrank_residueQuotient v
public noncomputable def liftedBasis
    (v:HeightOneSpectrum (𝓞 K)):Module.Basis (ResidueIndex (L:=L) v) K L:=by
  letI:Fintype (ResidueIndex (L:=L) v):=Fintype.ofFinite _
  exact basisOfLinearIndependentOfCardEqFinrank'
    (fun i => algebraMap (𝓞 L) L (residueLift v i))
    (residueLift_linearIndependent v) (residueIndex_card v)
theorem baseChangeAlgHom_injective:Function.Injective (baseChangeAlgHom (L:=L) v):=by
  let b:=liftedBasis (L:=L) v
  let bt:=Algebra.TensorProduct.basis (v.adicCompletion K) b
  apply LinearMap.injective_of_linearIndependent (f:=(baseChangeAlgHom (L:=L) v).toLinearMap)
    bt.span_eq
  convert (postTransparency:=.default) localLI (L:=L) v using 1
  funext i
  change baseChangeAlgHom v (bt i)=_
  rw [Algebra.TensorProduct.basis_apply]
  simp [b,liftedBasis]
public def baseChangeEquiv :
    v.adicCompletion K ⊗[K] L ≃ₐ[v.adicCompletion K]
      ∀ w:PrimeAbove (L:=L) v,(PrimeAbove.place v w).adicCompletion L :=
  AlgEquiv.ofBijective (baseChangeAlgHom v)
    ⟨baseChangeAlgHom_injective v,baseChangeAlgHom_surjective v⟩
theorem sum_finrank_primeAbove :
    ∑ w:PrimeAbove (L:=L) v,
        Module.finrank (v.adicCompletion K) ((PrimeAbove.place v w).adicCompletion L) =
      Module.finrank K L:=by
  exact (finrank_eq_sum_of_algEquiv (baseChangeEquiv v)).symm
end FinitePlace
end SIC
end
end
section -- SICs.FieldTheory.GaloisDescent
namespace SIC
section Galois
variable {F E H:Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Group H]
theorem bijective_of_injective_of_card_eq_finrank (φ:H →* (E ≃ₐ[F] E))
    (hφ:Function.Injective φ) (hcard:Nat.card H=Module.finrank F E) :
    Function.Bijective φ:=by
  have hle:Nat.card (E ≃ₐ[F] E) <= Nat.card H:=by
    rw [hcard]
    exact (Nat.card_le_card_of_injective _ AlgEquiv.coe_toAlgHom_injective).trans
      (card_algHom_le_finrank F E E)
  exact hφ.bijective_of_nat_card_le hle
theorem isGalois_of_injective_of_card_eq_finrank (φ:H →* (E ≃ₐ[F] E))
    (hφ:Function.Injective φ) (hcard:Nat.card H=Module.finrank F E):IsGalois F E:=by
  apply IsGalois.of_card_aut_eq_finrank F E
  exact (Nat.card_eq_of_bijective φ
    (bijective_of_injective_of_card_eq_finrank φ hφ hcard)).symm.trans hcard
end Galois
section Units
variable {F E:Type*} [Field F] [Field E] [Algebra F E]
variable [FiniteDimensional F E]
end Units
end SIC
end
section -- SICs.OrbitStabilizer
namespace SIC
theorem eq_card_stabilizer_of_sum_eq_card {G X ι:Type*} [Group G] [MulAction G X]
    [Fintype ι] (p:ι -> X) (hp:Function.Injective p)
    (horbit:∀ i,MulAction.orbit G (p i)=Set.range p) (f:ι -> ℕ) (hf:∀ i j,f i=f j)
    (hsum:∑ i,f i=Nat.card G) (i:ι) :
    f i=Nat.card (MulAction.stabilizer G (p i)):=by
  have hindex:(MulAction.stabilizer G (p i)).index=Fintype.card ι:=by
    rw [MulAction.index_stabilizer,horbit i,Set.ncard_range_of_injective hp]
    simp
  have hsum':Fintype.card ι*f i=Nat.card G:=by
    simpa [Finset.sum_const_nat (s:=Finset.univ) (m:=f i)
      (fun j _ ↦ hf j i)] using hsum
  have hcard:=(MulAction.stabilizer G (p i)).card_mul_index
  rw [hindex] at hcard
  rw [mul_comm] at hsum'
  exact Nat.mul_right_cancel (Fintype.card_pos_iff.mpr ⟨i⟩) (hsum'.trans hcard.symm)
public def stabilizerEquivSmulEq {G X:Type*} [Group G] [MulAction G X] {x x':X} (τ:G)
    (hτ:τ • x'=x):MulAction.stabilizer G x' ≃ {σ:G // σ • x'=x} where
  toFun δ:=⟨τ*δ,by rw [mul_smul,MulAction.mem_stabilizer_iff.mp δ.2,hτ]⟩
  invFun σ:=⟨τ⁻¹*σ,by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul,σ.2,<- hτ,inv_smul_smul]⟩
  left_inv δ:=by
    apply Subtype.ext
    simp
  right_inv σ:=by
    apply Subtype.ext
    simp
end SIC
end
section -- SICs.RepresentationTheory.PermutedFamily
noncomputable section
namespace SIC.Representation
variable (k G ι:Type*) [CommRing k] [Group G] [MulAction G ι]
  (V:ι -> Type*) [∀ i,AddCommGroup (V i)] [∀ i,Module k (V i)]
public structure PermutedFamily where
  map:∀ (g:G) (i j:ι),g • i=j -> V i ≃ₗ[k] V j
  map_one:∀ i,map 1 i i (one_smul G i)=LinearEquiv.refl k (V i)
  map_mul:∀ (g h:G) (i j l:ι) (hij:h • i=j) (hjl:g • j=l),
    map (g*h) i l ((mul_smul g h i).trans (by rw [hij,hjl])) =
      (map h i j hij).trans (map g j l hjl)
variable {k G ι V}
namespace PermutedFamily
variable (F:PermutedFamily k G ι V)
lemma map_apply_congr (g:G) {a b c:ι} (hab:a=b)
    (ha:g • a=c) (hb:g • b=c) (x:∀ i,V i) :
    F.map g a c ha (x a)=F.map g b c hb (x b):=by
  cases hab
  rfl
public def sections (F:PermutedFamily k G ι V):_root_.Representation k G (∀ i,V i):=by
  refine {
    toFun:=fun g => LinearMap.pi fun j =>
      (F.map g (g⁻¹ • j) j (smul_inv_smul g j)).toLinearMap.comp
        (LinearMap.proj (g⁻¹ • j))
    map_one':=?_
    map_mul':=?_
  }
  · ext x j
    change (F.map 1 (1⁻¹ • j) j (smul_inv_smul 1 j)) (x (1⁻¹ • j))=x j
    convert (postTransparency:=.default) congrArg (fun e:V j ≃ₗ[k] V j => e (x j)) (F.map_one j) using 1
    exact F.map_apply_congr 1 (by simp) _ _ x
  · intro g h
    ext x j
    have hi:(g*h)⁻¹ • j=h⁻¹ • g⁻¹ • j:=by
      rw [mul_inv_rev,mul_smul]
    have hij:h • (h⁻¹ • g⁻¹ • j)=g⁻¹ • j:=smul_inv_smul h (g⁻¹ • j)
    have hjl:g • (g⁻¹ • j)=j:=smul_inv_smul g j
    have hm:=F.map_mul g h (h⁻¹ • g⁻¹ • j) (g⁻¹ • j) j hij hjl
    change (F.map (g*h) ((g*h)⁻¹ • j) j (smul_inv_smul (g*h) j))
        (x ((g*h)⁻¹ • j)) =
      (F.map g (g⁻¹ • j) j (smul_inv_smul g j))
        ((F.map h (h⁻¹ • g⁻¹ • j) (g⁻¹ • j) (smul_inv_smul h (g⁻¹ • j)))
          (x (h⁻¹ • g⁻¹ • j)))
    convert (postTransparency:=.default) congrArg (fun e:V (h⁻¹ • g⁻¹ • j) ≃ₗ[k] V j =>
      e (x (h⁻¹ • g⁻¹ • j))) hm using 1
    exact F.map_apply_congr (g*h) hi _ _ x
@[simp] theorem sections_apply (g:G) (x:∀ i,V i) (j:ι) :
    F.sections g x j=F.map g (g⁻¹ • j) j (smul_inv_smul g j) (x (g⁻¹ • j)):=rfl
public def fiber (F:PermutedFamily k G ι V) (i:ι) :
    _root_.Representation k (MulAction.stabilizer G i) (V i):=by
  refine {
    toFun:=fun s => (F.map s.1 i i (MulAction.mem_stabilizer_iff.mp s.2)).toLinearMap
    map_one':=?_
    map_mul':=?_
  }
  · ext x
    change (F.map (1:G) i i (one_smul G i)) x=x
    exact congrArg (fun e:V i ≃ₗ[k] V i => e x) (F.map_one i)
  · intro s t
    ext x
    have hs:(s:G) • i=i:=MulAction.mem_stabilizer_iff.mp s.2
    have ht:(t:G) • i=i:=MulAction.mem_stabilizer_iff.mp t.2
    have hm:=F.map_mul (s:G) (t:G) i i i ht hs
    change (F.map ((s*t:MulAction.stabilizer G i):G) i i
        (MulAction.mem_stabilizer_iff.mp (s*t).2)) x =
      (F.map (s:G) i i hs) ((F.map (t:G) i i ht) x)
    simpa only [Subgroup.coe_mul,LinearEquiv.trans_apply] using
      congrArg (fun e:V i ≃ₗ[k] V i => e x) hm
@[simp] theorem fiber_apply (i:ι) (s:MulAction.stabilizer G i) (x:V i) :
    F.fiber i s x=F.map s.1 i i (MulAction.mem_stabilizer_iff.mp s.2) x:=rfl
theorem sections_apply_image (g:G) (a b:ι) (hab:g • a=b)
    (x:∀ j,V j):F.sections g x b=F.map g a b hab (x a):=by
  rw [F.sections_apply]
  apply F.map_apply_congr
  rw [<- hab,inv_smul_smul]
theorem sections_stabilizer_apply (i:ι) (s:MulAction.stabilizer G i)
    (x:∀ j,V j):F.sections (s:G) x i=F.fiber i s (x i):=by
  simpa only [F.fiber_apply] using
    F.sections_apply_image (s:G) i i (MulAction.mem_stabilizer_iff.mp s.2) x
public def toCoind (i:ι):(∀ j,V j) →ₗ[k]
    _root_.Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i):=by
  refine {
    toFun:=fun x => ⟨fun g => F.sections g x i,?_⟩
    map_add':=?_
    map_smul':=?_
  }
  · intro s g
    change F.sections ((s:G)*g) x i=F.fiber i s (F.sections g x i)
    rw [_root_.map_mul (F.sections) (s:G) g,Module.End.mul_apply]
    exact F.sections_stabilizer_apply i s (F.sections g x)
  · intro x y
    ext g
    exact congrArg (fun z => z i) (map_add (F.sections g) x y)
  · intro a x
    ext g
    exact congrArg (fun z => z i) (map_smul (F.sections g) a x)
public def representative (i:ι) (htrans:∀ j,∃ g:G,g • i=j) (j:ι):G :=
  Classical.choose (htrans j)
lemma representative_spec (i:ι) (htrans:∀ j,∃ g:G,g • i=j)
    (j:ι):representative i htrans j • i=j:=Classical.choose_spec (htrans j)
public def fromCoind (i:ι) (htrans:∀ j,∃ g:G,g • i=j)
    (f:_root_.Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i))
    (j:ι):V j :=
  F.map (representative i htrans j) i j (representative_spec i htrans j)
    (f.1 (representative i htrans j)⁻¹)
lemma fromCoind_toCoind (i:ι) (htrans:∀ j,∃ g:G,g • i=j)
    (x:∀ j,V j):F.fromCoind i htrans (F.toCoind i x)=x:=by
  funext j
  let g:=representative i htrans j
  have hg:g • i=j:=representative_spec i htrans j
  change (F.map g i j hg) (F.sections g⁻¹ x i)=x j
  calc
    _=F.sections g (F.sections g⁻¹ x) j :=
      (F.sections_apply_image g i j hg (F.sections g⁻¹ x)).symm
    _=x j:=congrFun (_root_.Representation.self_inv_apply F.sections g x) j
lemma toCoind_fromCoind (i:ι) (htrans:∀ j,∃ g:G,g • i=j)
    (f:_root_.Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i)) :
    F.toCoind i (F.fromCoind i htrans f)=f:=by
  ext g
  let j:=g⁻¹ • i
  let r:=representative i htrans j
  have hr:r • i=j:=representative_spec i htrans j
  have hg:g • j=i:=smul_inv_smul g i
  let s:MulAction.stabilizer G i:=⟨g*r,by
    change (g*r) • i=i
    rw [mul_smul,hr,hg]⟩
  have hcov:f.1 g=F.fiber i s (f.1 r⁻¹):=by
    have h:=f.2 s r⁻¹
    simpa [s,mul_assoc] using h
  have hm:=F.map_mul g r i j i hr hg
  change F.sections g (F.fromCoind i htrans f) i=f.1 g
  rw [F.sections_apply_image g j i hg]
  change (F.map g j i hg) ((F.map r i j hr) (f.1 r⁻¹))=f.1 g
  have hcomp:(F.map g j i hg) ((F.map r i j hr) (f.1 r⁻¹)) =
      F.fiber i s (f.1 r⁻¹):=by
    simpa only [F.fiber_apply,LinearEquiv.trans_apply] using
      (congrArg (fun e:V i ≃ₗ[k] V i => e (f.1 r⁻¹)) hm).symm
  exact hcomp.trans hcov.symm
public def coindEquiv (i:ι) (htrans:∀ j,∃ g:G,g • i=j) :
    (F.sections).Equiv
      (_root_.Representation.coind (MulAction.stabilizer G i).subtype (F.fiber i)):=by
  let e:(∀ j,V j) ≃ₗ[k]
      _root_.Representation.coindV (MulAction.stabilizer G i).subtype (F.fiber i) :=
    { F.toCoind i with
      invFun:=F.fromCoind i htrans
      left_inv:=F.fromCoind_toCoind i htrans
      right_inv:=F.toCoind_fromCoind i htrans }
  refine _root_.Representation.Equiv.mk e ?_
  intro g
  ext x h
  change F.sections h (F.sections g x) i=F.sections (h*g) x i
  rw [_root_.map_mul]
  rfl
end PermutedFamily
end SIC.Representation
end
end
section -- SICs.FieldTheory.PermutedAlgebraFamily
noncomputable section
namespace SIC
public structure PermutedAlgebraFamily (K F E:Type*) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E]
    (ι:Type*) [MulAction (E ≃ₐ[K] E) ι] (C:ι -> Type*) [∀ i,Field (C i)]
    [∀ i,Algebra K (C i)] [∀ i,Algebra F (C i)] [∀ i,Algebra E (C i)]
    [∀ i,IsScalarTower K F (C i)]
    [∀ i,IsScalarTower K E (C i)] where
  map:∀ (σ:E ≃ₐ[K] E) (i j:ι),σ • i=j -> C i ≃ₐ[F] C j
  map_one:∀ i,map 1 i i (one_smul _ i)=AlgEquiv.refl
  map_mul:∀ σ τ i j l (hij:τ • i=j) (hjl:σ • j=l),
    map (σ*τ) i l ((mul_smul σ τ i).trans (by rw [hij,hjl])) =
      (map τ i j hij).trans (map σ j l hjl)
  map_algebraMap:∀ σ i j h (x:E),map σ i j h (algebraMap E (C i) x) =
    algebraMap E (C j) (σ x)
namespace PermutedAlgebraFamily
variable {K F E ι:Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  [MulAction (E ≃ₐ[K] E) ι] {C:ι -> Type*} [∀ i,Field (C i)]
  [∀ i,Algebra K (C i)] [∀ i,Algebra F (C i)] [∀ i,Algebra E (C i)]
  [∀ i,IsScalarTower K F (C i)]
  [∀ i,IsScalarTower K E (C i)] (A:PermutedAlgebraFamily K F E ι C)
public def fiber (i:ι):MulAction.stabilizer (E ≃ₐ[K] E) i →* (C i ≃ₐ[F] C i) where
  toFun σ:=A.map σ i i (MulAction.mem_stabilizer_iff.mp σ.2)
  map_one':=A.map_one i
  map_mul' σ τ:=A.map_mul σ τ i i i
    (MulAction.mem_stabilizer_iff.mp τ.2) (MulAction.mem_stabilizer_iff.mp σ.2)
@[simp] theorem fiber_algebraMap (i:ι)
    (σ:MulAction.stabilizer (E ≃ₐ[K] E) i) (x:E) :
    A.fiber i σ (algebraMap E (C i) x)=algebraMap E (C i) ((σ:E ≃ₐ[K] E) x) :=
  A.map_algebraMap σ i i (MulAction.mem_stabilizer_iff.mp σ.2) x
theorem fiber_injective (i:ι):Function.Injective (A.fiber i):=by
  intro σ τ h
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (algebraMap E (C i)).injective
  rw [<- A.fiber_algebraMap i σ x,<- A.fiber_algebraMap i τ x,h]
section Galois
variable [FiniteDimensional K E] [IsGalois K E] [Fintype ι]
include A
theorem finrank_eq_card_stabilizer (htrans:∀ i j:ι,∃ σ:E ≃ₐ[K] E,σ • i=j)
    (hsum:∑ i,Module.finrank F (C i)=Module.finrank K E) (i:ι) :
    Module.finrank F (C i)=Nat.card (MulAction.stabilizer (E ≃ₐ[K] E) i):=by
  apply eq_card_stabilizer_of_sum_eq_card (fun i:ι => i) (fun _ _ h => h)
    (fun j => by
      ext k
      constructor
      · intro _
        exact ⟨k,rfl⟩
      · rintro ⟨k,rfl⟩
        obtain ⟨σ,hσ⟩:=htrans j k
        exact MulAction.mem_orbit_iff.mpr ⟨σ,hσ⟩)
    (fun i => Module.finrank F (C i))
    (fun j k => by
      obtain ⟨σ,hσ⟩:=htrans j k
      exact (A.map σ j k hσ).toLinearEquiv.finrank_eq)
    (hsum.trans (IsGalois.card_aut_eq_finrank K E).symm) i
variable [∀ i,FiniteDimensional F (C i)]
theorem fiber_bijective (htrans:∀ i j:ι,∃ σ:E ≃ₐ[K] E,σ • i=j)
    (hsum:∑ i,Module.finrank F (C i)=Module.finrank K E) (i:ι) :
    Function.Bijective (A.fiber i) :=
  bijective_of_injective_of_card_eq_finrank (A.fiber i) (A.fiber_injective i)
    (A.finrank_eq_card_stabilizer htrans hsum i).symm
public def decompositionEquiv (htrans:∀ i j:ι,∃ σ:E ≃ₐ[K] E,σ • i=j)
    (hsum:∑ i,Module.finrank F (C i)=Module.finrank K E) (i:ι) :
    MulAction.stabilizer (E ≃ₐ[K] E) i ≃* (C i ≃ₐ[F] C i) :=
  MulEquiv.ofBijective (A.fiber i) (A.fiber_bijective htrans hsum i)
theorem isGalois (htrans:∀ i j:ι,∃ σ:E ≃ₐ[K] E,σ • i=j)
    (hsum:∑ i,Module.finrank F (C i)=Module.finrank K E) (i:ι) :
    IsGalois F (C i) :=
  isGalois_of_injective_of_card_eq_finrank (A.fiber i) (A.fiber_injective i)
    (A.finrank_eq_card_stabilizer htrans hsum i).symm
end Galois
public def toPermutedFamily:Representation.PermutedFamily ℤ (E ≃ₐ[K] E) ι
    (fun i => Additive (C i)ˣ) where
  map σ i j h:=(Units.mapEquiv (A.map σ i j h).toMulEquiv).toAdditive.toIntLinearEquiv
  map_one:=by
    intro i
    ext x
    exact congrArg (fun e:C i ≃ₐ[F] C i => e (x.toMul:C i)) (A.map_one i)
  map_mul:=by
    intro σ τ i j l hij hjl
    ext x
    exact congrArg (fun e:C i ≃ₐ[F] C l => e (x.toMul:C i))
      (A.map_mul σ τ i j l hij hjl)
public def toPermutedFamilyOfSubgroup (U:∀ i,Subgroup (C i)ˣ)
    (hU:∀ σ i j (h:σ • i=j) (x:(C i)ˣ),
      x ∈ U i <-> Units.map (A.map σ i j h) x ∈ U j) :
    Representation.PermutedFamily ℤ (E ≃ₐ[K] E) ι (fun i => Additive (U i)) where
  map σ i j h:=by
    let e:=Units.mapEquiv (A.map σ i j h).toMulEquiv
    have hmap:(U i).map e.toMonoidHom=U j:=by
      ext x
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (hU σ i j h y).mp hy
      · intro hx
        refine ⟨e.symm x,(hU σ i j h (e.symm x)).mpr ?_,e.apply_symm_apply x⟩
        change e (e.symm x) ∈ U j
        simpa only [e.apply_symm_apply] using hx
    exact ((e.subgroupMap (U i)).trans (MulEquiv.subgroupCongr hmap)).toAdditive.toIntLinearEquiv
  map_one:=by
    intro i
    ext x
    exact congrArg (fun e:C i ≃ₐ[F] C i => e (x.toMul.1:C i)) (A.map_one i)
  map_mul:=by
    intro σ τ i j l hij hjl
    ext x
    exact congrArg (fun e:C i ≃ₐ[F] C l => e (x.toMul.1:C i))
      (A.map_mul σ τ i j l hij hjl)
variable [FiniteDimensional K E] [IsGalois K E] [Fintype ι]
  [∀ i,FiniteDimensional F (C i)]
end PermutedAlgebraFamily
end SIC
end
end
section -- SICs.ClassField.Completion.FiniteDecomposition
noncomputable section
open IsDedekindDomain NumberField
open scoped SIC.FinitePlace Pointwise
namespace SIC
namespace FinitePlace
variable {K L:Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v:HeightOneSpectrum (𝓞 K)) (w:HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
public def completionFamily:PermutedAlgebraFamily K (v.adicCompletion K) L
    (PrimeAbove (L:=L) v) (fun i => (PrimeAbove.place v i).adicCompletion L) where
  map σ i j h:=completionAlgEquiv σ v (PrimeAbove.place v i) (PrimeAbove.place v j)
    (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ i j h)
  map_one:=by
    intro i
    apply AlgEquiv.ext
    intro x
    change completionEquiv (RingEquiv.refl L) (PrimeAbove.place v i)
      (PrimeAbove.place v i) (mapEquiv_refl _) x=x
    rw [completionEquiv_refl]
    rfl
  map_mul:=by
    intro σ τ i j l hij hjl
    apply AlgEquiv.ext
    intro x
    exact completionEquiv_mul σ τ
      (PrimeAbove.mapEquiv_place_eq_of_smul_eq v τ i j hij)
      (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ j l hjl) x
  map_algebraMap:=by
    intro σ i j h x
    exact completionEquiv_algebraMap σ.toRingEquiv (PrimeAbove.place v i)
      (PrimeAbove.place v j) (PrimeAbove.mapEquiv_place_eq_of_smul_eq v σ i j h) x
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.stabilizer_eq (i:PrimeAbove (L:=L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) i =
      MulAction.stabilizer (L ≃ₐ[K] L) (PrimeAbove.place v i):=by
  ext σ
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    simpa only [PrimeAbove.place_smul] using congrArg (PrimeAbove.place v) h
  · intro h
    apply PrimeAbove.place_injective v
    simpa only [PrimeAbove.place_smul] using h
omit [NumberField K] [NumberField L] in
theorem PrimeAbove.stabilizer_mk :
    MulAction.stabilizer (L ≃ₐ[K] L) (PrimeAbove.mk v w) =
      MulAction.stabilizer (L ≃ₐ[K] L) w:=by
  simpa only [PrimeAbove.place_mk] using
    (PrimeAbove.stabilizer_eq v (PrimeAbove.mk v w))
public def decompositionHom :
    MulAction.stabilizer (L ≃ₐ[K] L) w →*
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  ((completionFamily (L:=L) v).fiber (PrimeAbove.mk v w)).comp
    (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm).toMonoidHom
variable [IsGalois K L]
theorem exists_smul_eq (w':HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver v.asIdeal] :
    ∃ σ:L ≃ₐ[K] L,σ • w=w':=by
  obtain ⟨σ,hσ⟩:=Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal w'.asIdeal
    (L ≃ₐ[K] L)
  exact ⟨σ,HeightOneSpectrum.ext (by rw [SIC.FinitePlace.asIdeal_smul,hσ])⟩
theorem PrimeAbove.exists_smul_eq
    (i j:PrimeAbove (L:=L) v):∃ σ:L ≃ₐ[K] L,σ • i=j:=by
  obtain ⟨σ,hσ⟩:=SIC.FinitePlace.exists_smul_eq v (PrimeAbove.place v i)
    (PrimeAbove.place v j)
  exact ⟨σ,(PrimeAbove.place_injective v) (by
    simpa only [PrimeAbove.place_smul] using hσ)⟩
theorem finrank_eq_card_stabilizer :
    Module.finrank (v.adicCompletion K) (w.adicCompletion L) =
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) w):=by
  have h:=(completionFamily (L:=L) v).finrank_eq_card_stabilizer
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
  rw [PrimeAbove.stabilizer_eq v (PrimeAbove.mk v w)] at h
  exact h
public def decompositionEquiv :
    MulAction.stabilizer (L ≃ₐ[K] L) w ≃*
      (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) :=
  (MulEquiv.subgroupCongr (PrimeAbove.stabilizer_mk v w).symm).trans
    ((completionFamily (L:=L) v).decompositionEquiv
      (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w))
public instance isGalois_adicCompletion:IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
  (completionFamily (L:=L) v).isGalois
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) (PrimeAbove.mk v w)
public def PrimeAbove.decompositionEquiv (w:PrimeAbove (L:=L) v) :
    MulAction.stabilizer (L ≃ₐ[K] L) w ≃*
      ((PrimeAbove.place v w).adicCompletion L ≃ₐ[v.adicCompletion K]
        (PrimeAbove.place v w).adicCompletion L) :=
  (completionFamily (L:=L) v).decompositionEquiv
    (PrimeAbove.exists_smul_eq v) (sum_finrank_primeAbove v) w
public instance PrimeAbove.isCyclic [IsCyclic (L ≃ₐ[K] L)]
    (w:PrimeAbove (L:=L) v) :
    IsCyclic ((PrimeAbove.place v w).adicCompletion L ≃ₐ[v.adicCompletion K]
      (PrimeAbove.place v w).adicCompletion L) :=
  isCyclic_of_surjective (PrimeAbove.decompositionEquiv v w).toMonoidHom
    (PrimeAbove.decompositionEquiv v w).surjective
end FinitePlace
end SIC
end
end
section -- SICs.ClassField.Completion.InfiniteBaseChange
noncomputable section
open NumberField
open scoped TensorProduct NumberField.LiesOver SIC.InfinitePlace
namespace SIC
namespace InfinitePlace
variable {K L:Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  (v:NumberField.InfinitePlace K)
public def baseChangeAlgHom :
    v.Completion ⊗[K] L →ₐ[v.Completion] ∀ w:PlaceAbove (L:=L) v,w.1.Completion :=
  baseChangePi fun w ↦ IsScalarTower.toAlgHom K L w.1.Completion
omit [NumberField K] [NumberField L] in
@[simp]
theorem baseChangeAlgHom_tmul (a:v.Completion) (x:L) (w:PlaceAbove (L:=L) v) :
    baseChangeAlgHom v (a ⊗ₜ x) w =
      algebraMap v.Completion w.1.Completion a*algebraMap L w.1.Completion x:=by
  exact baseChangePi_tmul _ a x w
theorem sum_finrank_placeAbove :
    ∑ w:PlaceAbove (L:=L) v,Module.finrank v.Completion w.1.Completion =
      Module.finrank K L:=by
  classical
  calc
    _=∑ w:PlaceAbove (L:=L) v,v.inertiaDeg w.1:=by
      apply Finset.sum_congr rfl
      intro w _
      exact (NumberField.InfinitePlace.inertiaDeg_eq_finrank v w.1).symm
    _=Module.finrank K L:=by
      change (∑ w:↥(v.placesOver L),v.inertiaDeg w.1)=_
      rw [Finset.sum_set_coe]
      exact NumberField.InfinitePlace.sum_inertiaDeg_eq_finrank K L v
theorem baseChangeAlgHom_surjective:Function.Surjective (baseChangeAlgHom (L:=L) v):=by
  classical
  let proj:((w:NumberField.InfinitePlace L) -> w.Completion) ->
      (w:PlaceAbove (L:=L) v) -> w.1.Completion:=fun f w ↦ f w.1
  have hproj_cont:Continuous proj:=continuous_pi fun w ↦ continuous_apply w.1
  have hproj_surj:Function.Surjective proj:=by
    intro y
    refine ⟨fun w ↦ if h:w.LiesOver v then y ⟨w,h⟩ else 0,?_⟩
    funext ⟨w,hw⟩
    change w.LiesOver v at hw
    simp [proj,hw]
  have hdense_global:DenseRange
      (algebraMap L (NumberField.InfiniteAdeleRing L)) :=
    NumberField.InfiniteAdeleRing.denseRange_algebraMap L
  have hdense:DenseRange (fun x:L ↦
      fun w:PlaceAbove (L:=L) v ↦ algebraMap L w.1.Completion x):=by
    exact hproj_surj.denseRange.comp hdense_global hproj_cont
  change Function.Surjective (baseChangeAlgHom v).toLinearMap
  refine surjective_of_denseRange_tmul (K:=K) (A:=v.Completion) (L:=L)
    (B:=∀ w:PlaceAbove (L:=L) v,w.1.Completion)
    (baseChangeAlgHom v).toLinearMap ?_
  have hfun:(fun x:L => (baseChangeAlgHom (L:=L) v).toLinearMap (1 ⊗ₜ[K] x)) =
      (fun x:L => fun w:PlaceAbove (L:=L) v => algebraMap L w.1.Completion x):=by
    funext x w;simp [baseChangeAlgHom]
  rwa [hfun]
theorem baseChangeAlgHom_injective:Function.Injective (baseChangeAlgHom (L:=L) v):=by
  have hdim:Module.finrank v.Completion (v.Completion ⊗[K] L) =
      Module.finrank v.Completion (∀ w:PlaceAbove (L:=L) v,w.1.Completion):=by
    calc
      Module.finrank v.Completion (v.Completion ⊗[K] L)=Module.finrank K L :=
        Module.finrank_baseChange
      _=∑ w:PlaceAbove (L:=L) v,Module.finrank v.Completion w.1.Completion :=
        (sum_finrank_placeAbove v).symm
      _=Module.finrank v.Completion (∀ w:PlaceAbove (L:=L) v,w.1.Completion) :=
        (Module.finrank_pi_fintype v.Completion).symm
  change Function.Injective (baseChangeAlgHom v).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2
    (baseChangeAlgHom_surjective v)
public def baseChangeEquiv :
    v.Completion ⊗[K] L ≃ₐ[v.Completion] ∀ w:PlaceAbove (L:=L) v,w.1.Completion :=
  AlgEquiv.ofBijective (baseChangeAlgHom v)
    ⟨baseChangeAlgHom_injective v,baseChangeAlgHom_surjective v⟩
end InfinitePlace
end SIC
end
end


section
open scoped Classical NumberField.LiesOver MatrixGroups SIC.FinitePlace Pointwise
public class ZaunerCut0 : Prop where
  t0 : ∀ (A B C D F U V W E : Complex), Ne (HSub.hSub A B) (0 : Complex) → Ne (HSub.hSub (1 : Complex) B) (0 : Complex) → Ne (HSub.hSub (1 : Complex) F) (0 : Complex) → Ne V (0 : Complex) → Eq W (HMul.hMul (HSub.hSub (1 : Complex) F) V) → Eq D (HMul.hMul B C) → Eq F (HMul.hMul A C) → Eq (HMul.hMul (HDiv.hDiv (HMul.hMul (HMul.hMul (HDiv.hDiv U V) E) (HSub.hSub (1 : Complex) B)) (HSub.hSub A B)) (HSub.hSub (1 : Complex) (HDiv.hDiv (HMul.hMul (HSub.hSub (1 : Complex) A) (HSub.hSub (1 : Complex) D)) (HMul.hMul (HSub.hSub (1 : Complex) B) (HSub.hSub (1 : Complex) F))))) (HMul.hMul (HMul.hMul (HSub.hSub (1 : Complex) C) (HDiv.hDiv U W)) E)
  t1 : ∀ (P M N D U V V₀ : Complex), Eq (HDiv.hDiv P V) (HDiv.hDiv (1 : Complex) V₀) → Eq (HMul.hMul P (HMul.hMul (HDiv.hDiv M N) (HDiv.hDiv D (HMul.hMul V U)))) (HMul.hMul (HDiv.hDiv M N) (HDiv.hDiv D (HMul.hMul V₀ U)))
  t2 : ∀ {ι : Type 0} [inst : Fintype ι] (F : Finset Int) (G : ι → Finset (Prod Int Nat)) (B : ι → Prod Int Nat → Complex), (∀ (j : Int), Membership.mem F j → LE.le (0 : Int) j) → (∀ (m : ι) (kj : Prod Int Nat), Membership.mem (G m) kj → Membership.mem F (Nat.cast (Prod.snd kj))) → Eq (Finset.sum F fun (j : Int) => Finset.sum Finset.univ fun (m : ι) => Finset.sum (G m) fun (kj : Prod Int Nat) => ite (Eq (Prod.snd kj) (Int.toNat j)) (B m kj) (0 : Complex)) (Finset.sum Finset.univ fun (m : ι) => Finset.sum (G m) fun (kj : Prod Int Nat) => B m kj)
  t3 : ∀ {ι : Type 0} [inst : Fintype ι] (e : Equiv ι ι) (f b g : ι → Complex), (∀ (i : ι), Eq (HMul.hMul (f i) (HSub.hSub (1 : Complex) (b i))) (g i)) → Eq (HSub.hSub (Finset.sum Finset.univ fun (i : ι) => f i) (Finset.sum Finset.univ fun (i : ι) => HMul.hMul (f (DFunLike.coe e i)) (b (DFunLike.coe e i)))) (Finset.sum Finset.univ fun (i : ι) => g i)
  t4 : ∀ (ρ ε c d z w s₀ s₁ m k u : Complex), Ne ε (0 : Complex) → Eq (HSub.hSub (HDiv.hDiv z ε) z) (HAdd.hAdd (HMul.hMul m ρ) k) → Eq w (HSub.hSub (HMul.hMul s₁ ρ) s₀) → Eq u (HAdd.hAdd (HMul.hMul c s₀) (HMul.hMul (HSub.hSub d (1 : Complex)) s₁)) → Eq ε (HAdd.hAdd (HMul.hMul c ρ) d) → Eq (HAdd.hAdd (HAdd.hAdd (HDiv.hDiv (Neg.neg z) ε) (HDiv.hDiv (HMul.hMul (HAdd.hAdd (HMul.hMul c z) (HMul.hMul ε m)) w) ε)) (HMul.hMul (HAdd.hAdd u (1 : Complex)) (HAdd.hAdd z (HMul.hMul m ρ)))) (HSub.hSub (HSub.hSub (HMul.hMul (Neg.neg k) s₁) (HMul.hMul m s₀)) (HMul.hMul k (HAdd.hAdd u (1 : Complex))))
  t5 : ∀ (A B D F Q U V U1 V1 U11 V11 E : Complex), Ne Q (0 : Complex) → Ne (HSub.hSub A B) (0 : Complex) → Ne (HSub.hSub (1 : Complex) B) (0 : Complex) → Ne (HSub.hSub (1 : Complex) F) (0 : Complex) → Ne V (0 : Complex) → Eq U (HMul.hMul U1 (HSub.hSub (1 : Complex) B)) → Eq V (HMul.hMul V1 (HSub.hSub (1 : Complex) D)) → Eq U11 (HMul.hMul (HSub.hSub (1 : Complex) A) U1) → Eq V11 (HMul.hMul (HSub.hSub (1 : Complex) F) V1) → Eq (HDiv.hDiv (HMul.hMul (HDiv.hDiv U11 V11) (HMul.hMul Q E)) (HMul.hMul Q (HSub.hSub A B))) (HMul.hMul (HDiv.hDiv (HMul.hMul (HDiv.hDiv U V) E) (HSub.hSub A B)) (HDiv.hDiv (HMul.hMul (HSub.hSub (1 : Complex) A) (HSub.hSub (1 : Complex) D)) (HMul.hMul (HSub.hSub (1 : Complex) B) (HSub.hSub (1 : Complex) F))))
  t6 : ∀ (G : Finset (Prod Int Nat)) (j k : Int), Membership.mem G { fst := k, snd := Int.toNat j } → (∀ (kj : Prod Int Nat), Membership.mem G kj → Eq (Prod.snd kj) (Int.toNat j) → Eq kj { fst := k, snd := Int.toNat j }) → ∀ (B : Prod Int Nat → Complex), Eq (Finset.sum G fun (kj : Prod Int Nat) => ite (Eq (Prod.snd kj) (Int.toNat j)) (B kj) (0 : Complex)) (B { fst := k, snd := Int.toNat j })
  t7 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M) (x : G), Eq (SIC.MetricGroup.fourier M (SIC.FiniteQuantumDilog.toFun E) x) (HMul.hMul (HMul.hMul (SIC.FiniteQuantumDilog.multiplier E) (SIC.MetricGroup.gaussian M x)) (SIC.FiniteQuantumDilog.toFun E x))
  t8 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M) (x : G), Eq (Inv.inv (SIC.FiniteQuantumDilog.toFun E x)) (HSub.hSub (HMul.hMul (SIC.MetricGroup.gaussian M x) (SIC.FiniteQuantumDilog.toFun E (Neg.neg x))) (HMul.hMul (SIC.MetricGroup.sqrtCard M) (ite (Eq x (0 : G)) (1 : k) (0 : k))))
  t9 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M) {x : G}, Ne x (0 : G) → Eq (HMul.hMul (SIC.FiniteQuantumDilog.toFun E x) (SIC.FiniteQuantumDilog.toFun E (Neg.neg x))) (Inv.inv (SIC.MetricGroup.gaussian M x))
  t10 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M), Eq (HPow.hPow (SIC.FiniteQuantumDilog.multiplier E) (3 : Nat)) (SIC.MetricGroup.gaussSum M)
  t11 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M) (x : G), Ne (SIC.FiniteQuantumDilog.toFun E x) (0 : k)
  t12 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (self : SIC.FiniteQuantumDilog M) (x y : G), Eq (HMul.hMul (Inv.inv (SIC.MetricGroup.sqrtCard M)) (Finset.sum Finset.univ fun (t : G) => HMul.hMul (HMul.hMul (HMul.hMul (SIC.FiniteQuantumDilog.toFun self t) (SIC.MetricGroup.gaussian M t)) (SIC.FiniteQuantumDilog.toFun self (HSub.hSub x t))) (SIC.MetricGroup.bichar M t y))) (HSub.hSub (HMul.hMul (HMul.hMul (HMul.hMul (SIC.MetricGroup.gaussian M (HAdd.hAdd x y)) (SIC.FiniteQuantumDilog.toFun self (HSub.hSub (Neg.neg x) y))) (SIC.FiniteQuantumDilog.toFun self x)) (SIC.FiniteQuantumDilog.toFun self y)) (HMul.hMul (HMul.hMul (Nat.cast (Fintype.card G)) (SIC.FiniteQuantumDilog.toFun self (0 : G))) (HMul.hMul (ite (Eq x (0 : G)) (1 : k) (0 : k)) (ite (Eq y (0 : G)) (1 : k) (0 : k)))))
  t13 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] [inst_2 : DecidableEq G] {k : Type 0} [inst_3 : Field k] {M : SIC.MetricGroup G k} (E : SIC.FiniteQuantumDilog M), Eq (HPow.hPow (SIC.FiniteQuantumDilog.toFun E (0 : G)) (2 : Nat)) (HAdd.hAdd (HMul.hMul (SIC.MetricGroup.sqrtCard M) (SIC.FiniteQuantumDilog.toFun E (0 : G))) (1 : k))
  t14 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → Eq (HPow.hPow (HSub.hSub (SIC.fltDenominator (Subtype.val A) τ) (1 : Real)) (2 : Nat)) (HMul.hMul (Nat.cast (SIC.finiteDilogOrder A)) (SIC.fltDenominator (Subtype.val A) τ))
  t15 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → LT.lt (0 : Int) (HAdd.hAdd (Subtype.val A (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) (Subtype.val A (1 : Fin (2 : Nat)) (1 : Fin (2 : Nat))))
  t16 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → ∀ (n : Nat), Eq (SIC.fltDenominator (Subtype.val (SIC.hjCycleMatrix β n)) (x n)) (Finset.prod (Finset.range n) fun (i : Nat) => x (HAdd.hAdd i (1 : Nat)))
  t17 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → ∀ {ℓ : Nat}, Eq (x ℓ) (x (0 : Nat)) → Eq (SIC.fltDenominator (Subtype.val (SIC.hjCycleMatrix β ℓ)) (x (0 : Nat))) (Finset.prod (Finset.range ℓ) fun (i : Nat) => x (HAdd.hAdd i (1 : Nat)))
  t18 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → ∀ (n : Nat), Eq (SIC.flt (Subtype.val (SIC.hjCycleMatrix β n)) (x n)) (x (0 : Nat))
  t19 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → ∀ (n : Nat), Eq (SIC.flt (Subtype.val (Inv.inv (self := Matrix.SpecialLinearGroup.instGroup.toInv) (SIC.hjCycleMatrix β n))) (x (0 : Nat))) (x n)
  t20 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → ∀ {ℓ : Nat}, Eq (x ℓ) (x (0 : Nat)) → Eq (SIC.flt (Subtype.val (SIC.hjCycleMatrix β ℓ)) (x (0 : Nat))) (x (0 : Nat))
  t21 : ∀ {β : Real} {x : Nat → Real}, SIC.IsHJCompanion β x → SIC.IsHJCompanion (SIC.hjRotate β) fun (n : Nat) => x (HAdd.hAdd n (1 : Nat))
  t22 : ∀ {f g : Complex → Complex} {z : Complex} {S : Set Complex}, MeromorphicAt f z → MeromorphicAt g z → Set.Countable S → (∀ (w : Complex), Not (Membership.mem S w) → Eq (f w) (g w)) → Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) f g
  t23 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (n : Nat) (x y : G), Eq (SIC.MetricGroup.bichar M (HSMul.hSMul n x) y) (HPow.hPow (SIC.MetricGroup.bichar M x y) n)
  t24 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (n : Nat) (x y : G), Eq (SIC.MetricGroup.bichar M x (HSMul.hSMul n y)) (HPow.hPow (SIC.MetricGroup.bichar M x y) n)
  t25 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (x y : G), Eq (HPow.hPow (SIC.MetricGroup.bichar M x y) (Fintype.card G)) (1 : k)
  t26 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (H : AddSubgroup G) (z : G), Eq (HMul.hMul (Nat.cast (Nat.card (Subtype fun (x : G) => Membership.mem H x))) (Finset.sum (Finset.filter (fun (u : G) => Membership.mem (SIC.MetricGroup.orthogonal M H) u) Finset.univ) fun (u : G) => SIC.MetricGroup.bichar M z u)) (ite (Membership.mem H z) (Nat.cast (Fintype.card G)) (0 : k))
  t27 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (f g : G → k) (y : G), Eq (SIC.MetricGroup.fourier M (fun (t : G) => HAdd.hAdd (f t) (g t)) y) (HAdd.hAdd (SIC.MetricGroup.fourier M f y) (SIC.MetricGroup.fourier M g y))
  t28 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (f : G → k) (y : G), Eq (SIC.MetricGroup.fourier M (fun (x : G) => f (Neg.neg x)) y) (SIC.MetricGroup.fourier M f (Neg.neg y))
  t29 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (c : k) (f : G → k) (x : G), Eq (SIC.MetricGroup.fourier M (fun (z : G) => HMul.hMul c (f z)) x) (HMul.hMul c (SIC.MetricGroup.fourier M f x))
  t30 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) [inst_3 : DecidableEq G] (c : k) (y : G), Eq (SIC.MetricGroup.fourier M (fun (x : G) => c) y) (HMul.hMul (HMul.hMul (SIC.MetricGroup.sqrtCard M) c) (ite (Eq y (0 : G)) (1 : k) (0 : k)))
  t31 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) [inst_3 : DecidableEq G] (x y : G), Eq (SIC.MetricGroup.fourier M (fun (t : G) => ite (Eq (HAdd.hAdd t x) (0 : G)) (1 : k) (0 : k)) y) (HMul.hMul (Inv.inv (SIC.MetricGroup.sqrtCard M)) (SIC.MetricGroup.bichar M x y))
  t32 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (f : G → k) (y : G), Eq (SIC.MetricGroup.fourier M (SIC.MetricGroup.fourier M f) y) (f (Neg.neg y))
  t33 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (f g : G → k) (y : G), Eq (SIC.MetricGroup.fourier M (fun (t : G) => HSub.hSub (f t) (g t)) y) (HSub.hSub (SIC.MetricGroup.fourier M f y) (SIC.MetricGroup.fourier M g y))
  t34 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (x : G), Eq (HPow.hPow (SIC.MetricGroup.gaussian M x) (HMul.hMul (2 : Nat) (Fintype.card G))) (1 : k)
  t35 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] (M : SIC.MetricGroup G Complex), Eq (SIC.MetricGroup.sqrtCard M) (Complex.ofReal (Real.sqrt (Nat.cast (Fintype.card G)))) → Eq (Norm.norm (SIC.MetricGroup.gaussSum M)) (1 : Real)
  t36 : ∀ {G : Type 0} [inst : AddCommGroup G] [inst_1 : Fintype G] {k : Type 0} [inst_2 : Field k] (M : SIC.MetricGroup G k) (H : AddSubgroup G), (∀ (y : G), Membership.mem H y → (∀ (x : G), Membership.mem H x → Eq (SIC.MetricGroup.bichar M x y) (1 : k)) → Eq y (0 : G)) → Eq (HMul.hMul (Finset.sum Finset.univ fun (x : Subtype fun (x : G) => Membership.mem H x) => Inv.inv (SIC.MetricGroup.gaussian M (Subtype.val x))) (Finset.sum Finset.univ fun (x : Subtype fun (x : G) => Membership.mem H x) => SIC.MetricGroup.gaussian M (Subtype.val x))) (Nat.cast (Nat.card (Subtype fun (x : G) => Membership.mem H x)))
  t37 : ∀ {d : Nat} {m n : Int} {z : Complex}, SIC.PrincipalFaddeevGammaRegular d m n z → Ne (SIC.barnesDoubleGammaInv (HSub.hSub (Complex.ofReal (SIC.principalRoot d)) (HAdd.hAdd z (HMul.hMul (Int.cast m) (Complex.ofReal (SIC.principalRoot d))))) (1 : Complex) (Complex.ofReal (SIC.principalRoot d))) (0 : Complex)
  t38 : ∀ {S : Set Complex}, Set.Countable S → ∀ (z : Complex), Filter.Frequently (fun (w : Complex) => Not (Membership.mem S w)) (nhdsWithin z (Compl.compl (Singleton.singleton z)))
  t39 : ∀ (z : Complex) (y K s : Real), LE.le (1 : Real) s → LE.le (abs (Complex.re z)) (HMul.hMul K s) → LE.le (abs (Complex.re (HAdd.hAdd z (Complex.ofReal y)))) (HMul.hMul (HAdd.hAdd (Max.max K (0 : Real)) (abs y)) s)
  t40 : ∀ (z : Complex) (y K s : Real), LE.le (0 : Real) s → LE.le (abs (Complex.re z)) (HMul.hMul K s) → LE.le (abs (Complex.re z)) (HMul.hMul (HAdd.hAdd (Max.max K (0 : Real)) (abs y)) s)
  t41 : ∀ {f g : Complex → Complex}, (∀ (z : Complex), Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) f g) → ∀ (a b : Complex), Ne a (0 : Complex) → Filter.Eventually (fun (t : Real) => Eq (f (HAdd.hAdd (HMul.hMul a (Complex.ofReal t)) b)) (g (HAdd.hAdd (HMul.hMul a (Complex.ofReal t)) b))) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)
  t42 : ∀ (bs : List Int), Ne bs List.nil → ∀ (m n : Int) (τ a b : Complex), LT.lt (0 : Real) (Complex.im τ) → Ne a (0 : Complex) → Filter.Eventually (fun (t : Real) => Eq (SIC.faddeevModularUHP (SIC.letterWord bs) m n (HAdd.hAdd (HMul.hMul a (Complex.ofReal t)) b) τ) (SIC.faddeevWord bs m n (HAdd.hAdd (HMul.hMul a (Complex.ofReal t)) b) τ)) (MeasureTheory.ae MeasureTheory.MeasureSpace.volume)
  t43 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (m n : Int) (z τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Not (SIC.IsPeriodLatticePoint τ z) → AnalyticAt Complex (fun (w : Complex) => SIC.faddeevModularUHP γ m n w τ) z
  t44 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → Ne (SIC.barnesDoubleGammaInv (HSub.hSub τ z) (1 : Complex) τ) (0 : Complex) → AnalyticAt Complex (fun (w : Complex) => SIC.faddeevS w τ) z
  t45 : ∀ (d : Nat) (m n : Int) (z τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Ne (SIC.principalFaddeevComplex d m n z τ) (0 : Complex) → AnalyticAt Complex (fun (v : Complex) => SIC.principalFaddeevComplex d m n v τ) z
  t46 : ∀ (z tau : Complex), Membership.mem Complex.slitPlane tau → LE.le (0 : Real) (Complex.re tau) → LT.lt (0 : Real) (Complex.re z) → Ne (SIC.barnesDoubleGammaInv z (1 : Complex) tau) (0 : Complex)
  t47 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ [inst : NeZero (SIC.principalDilogOrder d)], Eq (Fintype.card (Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) => Membership.mem (SIC.principalDilogGroup d) x)) (SIC.principalDilogOrder d)
  t48 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → Eq (Nat.cast (SIC.finiteDilogOrder A)) (HSub.hSub (HAdd.hAdd (SIC.fltDenominator (Subtype.val A) τ) (Inv.inv (SIC.fltDenominator (Subtype.val A) τ))) (2 : Real))
  t49 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (Nat.cast (SIC.principalDilogOrder d)) (HMul.hMul (HPow.hPow (Nat.cast d) (2 : Nat)) (HSub.hSub (Nat.cast d) (3 : Real)))
  t50 : ∀ {z tau : Complex}, Membership.mem Complex.slitPlane tau → ContinuousAt (fun (p : Prod Complex Complex) => SIC.barnesDoubleGammaInv (Prod.fst p) (1 : Complex) (Prod.snd p)) { fst := z, snd := tau }
  t51 : ∀ {z τ : Complex}, Membership.mem Complex.slitPlane τ → Ne (SIC.barnesDoubleGammaInv (HSub.hSub τ z) (1 : Complex) τ) (0 : Complex) → ContinuousAt (fun (p : Prod Complex Complex) => SIC.faddeevS (Prod.fst p) (Prod.snd p)) { fst := z, snd := τ }
  t52 : ∀ {τ : Complex}, LT.lt (0 : Real) (Complex.re τ) → ContinuousAt (fun (z : Complex) => SIC.faddeevS z τ) (0 : Complex)
  t53 : ∀ (γ : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int) (ℓ m : Int) (w z τ : Complex), Ne (SIC.fltDenominator γ τ) (0 : Complex) → ContinuousAt (fun (q : Prod Complex Complex) => Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HAdd.hAdd (HDiv.hDiv (HMul.hMul (HAdd.hAdd (HMul.hMul (Int.cast (γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))) (Prod.fst q)) (HMul.hMul (SIC.fltDenominator γ (Prod.snd q)) (Int.cast m))) w) (SIC.fltDenominator γ (Prod.snd q))) (HMul.hMul (Int.cast ℓ) (HAdd.hAdd (Prod.fst q) (HMul.hMul (Int.cast m) (Prod.snd q))))))) { fst := z, snd := τ }
  t54 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), SIC.PrincipalFaddeevGammaRegular d m n z → ContinuousAt (fun (p : Prod Complex Complex) => SIC.principalFaddeevComplex d m n (Prod.fst p) (Prod.snd p)) { fst := z, snd := Complex.ofReal (SIC.principalRoot d) }
  t55 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → ContinuousAt (fun (p : Prod Complex Complex) => SIC.principalFaddeevComplex d m n (Prod.fst p) (Prod.snd p)) { fst := z, snd := Complex.ofReal (SIC.principalRoot d) }
  t56 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p m : Int) (w y x : Real), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (Complex.ofReal x)) → Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (HAdd.hAdd (Complex.ofReal x) (Complex.ofReal y))) → Continuous fun (t : Real) => SIC.principalFiveTermKernel d ℓ p w y m (HAdd.hAdd (Complex.ofReal x) (HMul.hMul (Complex.ofReal t) Complex.I))
  t57 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Eq (HPow.hPow (SIC.etaMultiplierSq M) (Rat.den (SIC.etaMultiplierExponent M))) (1 : Complex)
  t58 : ∀ (U M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Eq (SIC.etaMultiplier (HMul.hMul (HMul.hMul U M) (Inv.inv U))) (SIC.etaMultiplier M)
  t59 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m k j : Int), Eq (HMul.hMul (SIC.etaMultiplier (SIC.principalA d)) (SIC.principalFaddeevContinued d (HAdd.hAdd m j) j (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k)))) (ite (LE.le (HMul.hMul (SIC.principalFiveTermUpperIndexBound d) j) (SIC.principalFiveTermLatticeIndex d m k)) (SIC.principalDilogE d (SIC.principalFiveTermCharacteristicResidue d m k)) (SIC.principalDilogEMinus d (SIC.principalFiveTermCharacteristicResidue d m k)))
  t60 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Ne (SIC.etaMultiplier M) (0 : Complex)
  t61 : ∀ {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, LT.lt (0 : Int) (HAdd.hAdd (Subtype.val M (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) (Subtype.val M (1 : Fin (2 : Nat)) (1 : Fin (2 : Nat)))) → Eq (HPow.hPow (SIC.etaMultiplier M) (2 : Nat)) (SIC.etaMultiplierSq M)
  t62 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), SIC.PrincipalFaddeevGammaRegular d m n z → Filter.Eventually (fun (τ : Complex) => AnalyticAt Complex (fun (v : Complex) => SIC.principalFaddeevComplex d m n v τ) z) (nhds (Complex.ofReal (SIC.principalRoot d)))
  t63 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (y : Real), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (Complex.ofReal y)) → Filter.Eventually (fun (τ : Complex) => Eq (SIC.faddeevModularUHP (SIC.principalA d) m n (Complex.ofReal y) τ) (SIC.principalFaddeevComplex d m n (Complex.ofReal y) τ)) (nhdsWithin (Complex.ofReal (SIC.principalRoot d)) (Set.ofPred fun (τ : Complex) => LT.lt (0 : Real) (Complex.im τ)))
  t64 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), LT.lt (0 : Int) (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) → ∀ (ℓ p : Int) (w : Complex) (y τ₀ : Real), Irrational τ₀ → LT.lt (0 : Real) (Complex.re (SIC.fltDenominator (Subtype.val γ) (Complex.ofReal τ₀))) → Not (SIC.IsPeriodLatticePoint (Complex.ofReal τ₀) (Complex.ofReal y)) → Membership.mem (SIC.fiveTermParameterStrip γ ℓ p (Complex.ofReal y) (Complex.ofReal τ₀)) w → ∀ (x : SIC.FiveTermIndex γ → Real), (∀ (m : SIC.FiveTermIndex γ), Not (SIC.IsPeriodLatticePoint (Complex.ofReal τ₀) (Complex.ofReal (x m)))) → (∀ (m : SIC.FiveTermIndex γ), LT.lt (HSub.hSub (HDiv.hDiv (HSub.hSub (HMul.hMul (Neg.neg (Int.cast (HAdd.hAdd (Nat.cast (Fin.val m)) p))) (Complex.re (SIC.fltDenominator (Subtype.val γ) (Complex.ofReal τ₀)))) (1 : Real)) (Int.cast (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))))) y) (x m)) → ∀ (F : SIC.FiveTermIndex γ → Finset (Prod Int Nat)), (∀ (m : SIC.FiveTermIndex γ) (kj : Prod Int Nat), Iff (Membership.mem (F m) kj) (And (LE.le (0 : Int) (SIC.faddeevModularUHPIndex γ (Nat.cast (Fin.val m)) (Prod.fst kj) (Prod.snd kj))) (LT.lt (Complex.re (SIC.faddeevModularUHPPole γ (Complex.ofReal τ₀) (Prod.fst kj) (Prod.snd kj))) (x m)))) → Filter.Eventually (fun (r : Real) => Filter.Eventually (fun (τ : Complex) => Eq (SIC.fiveTermIntegralSumUHP γ ℓ p (Complex.ofReal y) τ x w) (HAdd.hAdd (SIC.fiveTermClosedFormUHPContinued γ ℓ p (Complex.ofReal y) τ w) (Finset.sum Finset.univ fun (m : SIC.FiveTermIndex γ) => Finset.sum (F m) fun (kj : Prod Int Nat) => SIC.rectBoundaryIntegral (SIC.fiveTermKernelUHP γ ℓ p w (Complex.ofReal y) τ (Nat.cast (Fin.val m))) (HSub.hSub (SIC.faddeevModularUHPPole γ (Complex.ofReal τ₀) (Prod.fst kj) (Prod.snd kj)) (HAdd.hAdd (Complex.ofReal r) (HMul.hMul (Complex.ofReal r) Complex.I))) (HAdd.hAdd (SIC.faddeevModularUHPPole γ (Complex.ofReal τ₀) (Prod.fst kj) (Prod.snd kj)) (HAdd.hAdd (Complex.ofReal r) (HMul.hMul (Complex.ofReal r) Complex.I)))))) (nhdsWithin (Complex.ofReal τ₀) (Set.ofPred fun (τ : Complex) => LT.lt (0 : Real) (Complex.im τ)))) (nhdsWithin (0 : Real) (Set.Ioi (0 : Real)))
  t65 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → Filter.Eventually (fun (q : Prod Complex Complex) => Ne (SIC.principalFaddeevComplex d m n (Prod.fst q) (Prod.snd q)) (0 : Complex)) (nhds { fst := z, snd := Complex.ofReal (SIC.principalRoot d) })
  t66 : ∀ (d : Nat), LT.lt (3 : Nat) d → Filter.Eventually (fun (τ : Complex) => And (LT.lt (0 : Real) (Complex.re τ)) (And (LT.lt (0 : Real) (Complex.re (SIC.flt (Subtype.val (SIC.principalU d)) τ))) (LT.lt (0 : Real) (Complex.re (SIC.flt (Subtype.val (SIC.principalU d)) (SIC.flt (Subtype.val (SIC.principalU d)) τ)))))) (nhds (Complex.ofReal (SIC.principalRoot d)))
  t67 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Filter.Eventually (fun (ζ : Complex) => Ne (SIC.principalFaddeev d m n ζ) (0 : Complex)) (nhdsWithin z (Compl.compl (Singleton.singleton z)))
  t68 : ∀ {τ₀ ε : Real}, LT.lt (0 : Real) ε → ∀ (f : Complex → Real → Complex) (P : Real → Prop) (M : Real → Real), (∀ (τ : Complex), LE.le (Norm.norm (HSub.hSub τ (Complex.ofReal τ₀))) ε → ∀ (t : Real), P t → LE.le (Norm.norm (f τ t)) (M t)) → Filter.Eventually (fun (τ : Complex) => ∀ (t : Real), P t → LE.le (Norm.norm (f τ t)) (M t)) (nhdsWithin (Complex.ofReal τ₀) (Set.ofPred fun (q : Complex) => LT.lt (0 : Real) (Complex.im q)))
  t69 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)}, Membership.mem (SIC.principalDilogGroup d) x → Exists fun (u₁ : Int) => Exists fun (u₂ : Int) => Eq (SIC.principalFiveTermCharacteristicResidue d u₁ u₂) x
  t70 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), LT.lt (0 : Int) (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) → ∀ (m : Int) (τ : Complex), LT.lt (0 : Real) (Complex.re (SIC.fltDenominator (Subtype.val γ) τ)) → ∀ (x : Real), Exists fun (F : Finset (Prod Int Nat)) => ∀ (kj : Prod Int Nat), Iff (Membership.mem F kj) (And (LE.le (0 : Int) (SIC.faddeevModularUHPIndex γ m (Prod.fst kj) (Prod.snd kj))) (LT.lt (Complex.re (SIC.faddeevModularUHPPole γ τ (Prod.fst kj) (Prod.snd kj))) x))
  t71 : ∀ (f : Complex → Complex) (a b s σ C κ R : Real), Eq (HPow.hPow σ (2 : Nat)) (1 : Real) → LT.lt (0 : Real) κ → (∀ (z : Complex), LE.le (abs (Complex.re z)) (HMul.hMul σ (Complex.im z)) → LE.le R (HMul.hMul σ (Complex.im z)) → LE.le (Norm.norm (f z)) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) (HMul.hMul σ (Complex.im z)))))) → Exists fun (g : Real → Real) => And (Filter.Tendsto g Filter.atTop (nhds (0 : Real))) (Filter.Eventually (fun (Y : Real) => ∀ (t : Real), Membership.mem (Set.uIcc a b) t → LE.le (Norm.norm (f (HSub.hSub (HAdd.hAdd (Complex.ofReal t) (HMul.hMul (HMul.hMul (Complex.ofReal σ) (Complex.ofReal Y)) Complex.I)) (Complex.ofReal s)))) (g Y)) Filter.atTop)
  t72 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)}, Membership.mem (SIC.finiteDilogGroup A) x → Exists fun (k : Fin (2 : Nat) → Int) => Eq (SIC.latticeCharacteristic A (SIC.finiteDilogOrder A) k) x
  t73 : ∀ {q₀ : Complex} {A B : Complex → Complex}, ContinuousAt A q₀ → ContinuousAt B q₀ → LT.lt (0 : Real) (Complex.im (A q₀)) → ∀ (x : Real), Exists fun (ε : Real) => Exists fun (C : Real) => Exists fun (κ : Real) => And (LT.lt (0 : Real) ε) (And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (∀ (q : Complex), LE.le (Norm.norm (HSub.hSub q q₀)) ε → ∀ (t : Real), LE.le (0 : Real) t → LE.le (Norm.norm (Complex.exp (HAdd.hAdd (HMul.hMul (A q) (HAdd.hAdd (Complex.ofReal x) (HMul.hMul (Complex.ofReal t) Complex.I))) (B q)))) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) t))))))
  t74 : ∀ {q₀ : Complex} {A B : Complex → Complex}, ContinuousAt A q₀ → ContinuousAt B q₀ → LT.lt (Complex.im (A q₀)) (0 : Real) → ∀ (x : Real), Exists fun (ε : Real) => Exists fun (C : Real) => Exists fun (κ : Real) => And (LT.lt (0 : Real) ε) (And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (∀ (q : Complex), LE.le (Norm.norm (HSub.hSub q q₀)) ε → ∀ (t : Real), LE.le t (0 : Real) → LE.le (Norm.norm (Complex.exp (HAdd.hAdd (HMul.hMul (A q) (HAdd.hAdd (Complex.ofReal x) (HMul.hMul (Complex.ofReal t) Complex.I))) (B q)))) (HMul.hMul C (Real.exp (HMul.hMul κ t))))))
  t75 : ∀ {q₀ : Complex} {a b t : Complex → Complex} {a₀ t₀ : Real}, ContinuousAt a q₀ → ContinuousAt b q₀ → ContinuousAt t q₀ → Eq (a q₀) (Complex.ofReal a₀) → Eq (t q₀) (Complex.ofReal t₀) → LT.lt (0 : Real) a₀ → LT.lt (0 : Real) t₀ → ∀ (K : Real), Exists fun (ε : Real) => Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (R : Real) => And (LT.lt (0 : Real) ε) (And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (And (LT.lt (0 : Real) R) (∀ (q z : Complex), LE.le (Norm.norm (HSub.hSub q q₀)) ε → LE.le (abs (Complex.re z)) (HMul.hMul K (Neg.neg (Complex.im z))) → LE.le R (Neg.neg (Complex.im z)) → LE.le (Norm.norm (HSub.hSub (HDiv.hDiv (SIC.faddeevS (HAdd.hAdd (HMul.hMul (a q) z) (b q)) (t q)) (Complex.exp (HMul.hMul (HMul.hMul (Neg.neg (Complex.ofReal Real.pi)) Complex.I) (HSub.hSub (HAdd.hAdd (HSub.hSub (HDiv.hDiv (HPow.hPow (HAdd.hAdd (HMul.hMul (a q) z) (b q)) (2 : Nat)) (t q)) (HMul.hMul (HSub.hSub (1 : Complex) (Inv.inv (t q))) (HAdd.hAdd (HMul.hMul (a q) z) (b q)))) (HDiv.hDiv (HAdd.hAdd (t q) (Inv.inv (t q))) (6 : Complex))) (1 / 2 : Complex))))) (1 : Complex))) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) (Neg.neg (Complex.im z)))))))))
  t76 : ∀ {q₀ : Complex} {a b t : Complex → Complex} {a₀ t₀ : Real}, ContinuousAt a q₀ → ContinuousAt b q₀ → ContinuousAt t q₀ → Eq (a q₀) (Complex.ofReal a₀) → Eq (t q₀) (Complex.ofReal t₀) → LT.lt (0 : Real) a₀ → LT.lt (0 : Real) t₀ → ∀ (K : Real), Exists fun (ε : Real) => Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (R : Real) => And (LT.lt (0 : Real) ε) (And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (And (LT.lt (0 : Real) R) (∀ (q z : Complex), LE.le (Norm.norm (HSub.hSub q q₀)) ε → LE.le (abs (Complex.re z)) (HMul.hMul K (Complex.im z)) → LE.le R (Complex.im z) → LE.le (Norm.norm (HSub.hSub (SIC.faddeevS (HAdd.hAdd (HMul.hMul (a q) z) (b q)) (t q)) (1 : Complex))) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) (Complex.im z))))))))
  t77 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (K : Real), Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (R : Real) => And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (And (LT.lt (0 : Real) R) (∀ (z : Complex), LE.le (abs (Complex.re z)) (HMul.hMul K (Neg.neg (Complex.im z))) → LE.le R (Neg.neg (Complex.im z)) → LE.le (Norm.norm (HSub.hSub (HDiv.hDiv (SIC.principalFaddeev d m n z) (Complex.exp (SIC.principalFaddeevLowerExponentComplex d m n z (Complex.ofReal (SIC.principalRoot d))))) (1 : Complex))) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) (Neg.neg (Complex.im z))))))))
  t78 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (K : Real), Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (R : Real) => And (LT.lt (0 : Real) C) (And (LT.lt (0 : Real) κ) (And (LT.lt (0 : Real) R) (∀ (z : Complex), LE.le (abs (Complex.re z)) (HMul.hMul K (Complex.im z)) → LE.le R (Complex.im z) → LE.le (Norm.norm (HSub.hSub (SIC.principalFaddeev d m n z) (1 : Complex))) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) (Complex.im z)))))))
  t79 : ∀ {β : Real}, Irrational β → LT.lt (1 : Real) β → ∀ {x : Nat → Real}, SIC.IsHJCompanion β x → (∀ (n : Nat), And (LT.lt (0 : Real) (x n)) (LT.lt (x n) (1 : Real))) → Membership.mem (Function.periodicPts SIC.hjRotate) β → Eq (x (Function.minimalPeriod SIC.hjRotate β)) (x (0 : Nat)) → ∀ {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, Eq (SIC.flt (Subtype.val M) β) β → Eq (SIC.flt (Subtype.val M) (x (0 : Nat))) (x (0 : Nat)) → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) β) → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) (x (0 : Nat))) → Exists fun (m : Int) => Eq M (HPow.hPow (SIC.hjCycleMatrix β (Function.minimalPeriod SIC.hjRotate β)) m)
  t80 : ∀ (r t : Real), LT.lt (1 : Real) r → LE.le t (Neg.neg (HDiv.hDiv (Real.log (2 : Real)) (HDiv.hDiv (HMul.hMul (HMul.hMul (2 : Real) Real.pi) (HSub.hSub r (1 : Real))) r))) → LE.le (Real.exp (HDiv.hDiv (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) t) r)) (HDiv.hDiv (Real.exp (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) t)) (2 : Real))
  t81 : ∀ (r t : Real), LT.lt (1 : Real) r → LE.le (HDiv.hDiv (Real.log (2 : Real)) (HDiv.hDiv (HMul.hMul (HMul.hMul (2 : Real) Real.pi) (HSub.hSub r (1 : Real))) r)) t → LE.le (Real.exp (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) t)) (HDiv.hDiv (Real.exp (HDiv.hDiv (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) t) r)) (2 : Real))
  t82 : ∀ (ρ ε : Real) (d c H V m p j k l : Int), Irrational ρ → LT.lt (0 : Int) c → LT.lt (0 : Int) H → LT.lt (0 : Int) V → LE.le (0 : Int) j → Eq ε (HSub.hSub (HAdd.hAdd (HMul.hMul (Int.cast c) ρ) (1 : Real)) (Int.cast d)) → Eq (HSub.hSub (HSub.hSub (HDiv.hDiv (Int.cast j) (Int.cast c)) (HDiv.hDiv (HMul.hMul (Int.cast (HAdd.hAdd m p)) ε) (Int.cast c))) (HDiv.hDiv (HMul.hMul (HSub.hSub ε (1 : Real)) (Int.cast V)) (HMul.hMul (Int.cast c) (Int.cast H)))) (HAdd.hAdd (HMul.hMul (Int.cast k) ρ) (Int.cast l)) → LT.lt (HSub.hSub (HMul.hMul (HSub.hSub (1 : Int) d) k) (HMul.hMul c l)) (0 : Int)
  t83 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Complex), Ne (SIC.fltDenominator (Subtype.val γ) τ) (0 : Complex) → ∀ (k : Int) (j : Nat), Eq (SIC.faddeevModularUHPPole γ τ k j) (HAdd.hAdd (HMul.hMul (Int.cast (HSub.hSub (HMul.hMul k (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))) (HMul.hMul (Nat.cast j) (Subtype.val γ (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))))) τ) (Int.cast (HSub.hSub (HMul.hMul k (Subtype.val γ (1 : Fin (2 : Nat)) (1 : Fin (2 : Nat)))) (HMul.hMul (Nat.cast j) (Subtype.val γ (0 : Fin (2 : Nat)) (1 : Fin (2 : Nat)))))))
  t84 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Complex), Ne (SIC.fltDenominator (Subtype.val γ) τ) (0 : Complex) → ∀ (m k : Int) (j : Nat), Eq (HAdd.hAdd (HMul.hMul (Int.cast (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))) (SIC.faddeevModularUHPPole γ τ k j)) (HMul.hMul (SIC.fltDenominator (Subtype.val γ) τ) (Int.cast m))) (HAdd.hAdd (HMul.hMul (SIC.fltDenominator (Subtype.val γ) τ) (Int.cast (SIC.faddeevModularUHPIndex γ m k j))) (Nat.cast j))
  t85 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ₀ : Real), Irrational τ₀ → Ne (SIC.fltDenominator (Subtype.val γ) (Complex.ofReal τ₀)) (0 : Complex) → Function.Injective fun (kj : Prod Int Nat) => SIC.faddeevModularUHPPole γ (Complex.ofReal τ₀) (Prod.fst kj) (Prod.snd kj)
  t86 : ∀ (bs : List Int), Ne bs List.nil → ∀ (m n : Int) (z τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (fun (w : Complex) => SIC.faddeevModularUHP (SIC.letterWord bs) m n w τ) fun (w : Complex) => SIC.faddeevWord bs m n w τ
  t87 : ∀ (d : Nat) (m n : Int) (z τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (fun (w : Complex) => SIC.faddeevModularUHP (SIC.principalA d) m n w τ) fun (w : Complex) => SIC.principalFaddeevComplex d m n w τ
  t88 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → Ne (SIC.barnesDoubleGammaInv (HSub.hSub (HSub.hSub τ z) (1 : Complex)) (1 : Complex) τ) (0 : Complex) → Eq (HMul.hMul (SIC.faddeevS (HAdd.hAdd z (1 : Complex)) τ) (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HDiv.hDiv (HAdd.hAdd z (1 : Complex)) τ))))) (SIC.faddeevS z τ)
  t89 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → Ne (SIC.barnesDoubleGammaInv (Neg.neg z) (1 : Complex) τ) (0 : Complex) → Eq (HMul.hMul (SIC.faddeevS (HAdd.hAdd z τ) τ) (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) z)))) (SIC.faddeevS z τ)
  t90 : ∀ {z τ : Complex}, Ne (SIC.faddeevS z τ) (0 : Complex) → Ne (SIC.barnesDoubleGammaInv (HSub.hSub τ z) (1 : Complex) τ) (0 : Complex)
  t91 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → Not (SIC.IsPeriodLatticePoint τ z) → Ne (SIC.barnesDoubleGammaInv (HSub.hSub τ z) (1 : Complex) τ) (0 : Complex)
  t92 : ∀ (z τ : Real), LT.lt (0 : Real) τ → LT.lt (-1 : Real) z → LT.lt z τ → Eq (SIC.faddeevS (Complex.ofReal z) (Complex.ofReal τ)) (Inv.inv (SIC.sigmaSBase z τ))
  t93 : ∀ (z τ : Real), LT.lt (0 : Real) τ → SIC.SigmaSLatticeFree τ z → Eq (SIC.faddeevS (Complex.ofReal z) (Complex.ofReal τ)) (Inv.inv (SIC.sigmaSHonest z τ))
  t94 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → Not (SIC.IsPeriodLatticePoint τ z) → Ne (SIC.faddeevS z τ) (0 : Complex)
  t95 : ∀ (u v σ τ : Complex) (k l r : Int), Membership.mem Complex.slitPlane σ → Membership.mem Complex.slitPlane τ → Eq (HAdd.hAdd σ (HDiv.hDiv (1 : Complex) τ)) (Int.cast l) → Eq (HSub.hSub u (HDiv.hDiv v τ)) (Int.cast k) → Ne (SIC.barnesDoubleGammaInv (HSub.hSub σ (HAdd.hAdd u (HMul.hMul (Int.cast (Max.max r (0 : Int))) σ))) (1 : Complex) σ) (0 : Complex) → Ne (SIC.barnesDoubleGammaInv (HSub.hSub τ (HSub.hSub v (Int.cast (Min.min r (0 : Int))))) (1 : Complex) τ) (0 : Complex) → Eq (HMul.hMul (SIC.faddeevS (HAdd.hAdd u (HMul.hMul (Int.cast r) σ)) σ) (SIC.faddeevS (HSub.hSub v (Int.cast r)) τ)) (HMul.hMul (SIC.faddeevS u σ) (SIC.faddeevS v τ))
  t96 : ∀ (a b : Int) (bs : List Int) (m n : Int) (z τ : Complex), Eq (SIC.faddeevWord (List.cons a (List.cons b bs)) m n z τ) (HMul.hMul (SIC.faddeevS (HSub.hSub (HDiv.hDiv z (SIC.fltDenominator (Subtype.val (SIC.letterWord (List.cons b bs))) τ)) (Int.cast n)) (SIC.flt (Subtype.val (SIC.letterWord (List.cons b bs))) τ)) (SIC.faddeevWord (List.cons b bs) m (0 : Int) z τ))
  t97 : ∀ (b m n : Int) (z τ : Complex), Eq (SIC.faddeevWord (List.cons b List.nil) m n z τ) (SIC.faddeevS (HSub.hSub (HAdd.hAdd z (HMul.hMul (Int.cast m) τ)) (Int.cast n)) τ)
  t98 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val R) τ) → ∀ (x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x), Eq (SIC.finiteDilogEMinus (HMul.hMul (HMul.hMul R A) (Inv.inv R)) (SIC.flt (Subtype.val R) τ) (Subtype.val (DFunLike.coe (SIC.finiteDilogGroup_conjAddEquiv A R) x))) (SIC.finiteDilogEMinus A τ (Subtype.val x))
  t99 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)}, Ne x (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) → Eq (SIC.finiteDilogEMinus A τ x) (SIC.finiteDilogE A τ x)
  t100 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real), Eq (SIC.finiteDilogEMinus A τ (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A))) (Complex.ofReal (Inv.inv (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ))))
  t101 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val R) τ) → ∀ (x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x), Eq (SIC.finiteDilogE (HMul.hMul (HMul.hMul R A) (Inv.inv R)) (SIC.flt (Subtype.val R) τ) (Subtype.val (DFunLike.coe (SIC.finiteDilogGroup_conjAddEquiv A R) x))) (SIC.finiteDilogE A τ (Subtype.val x))
  t102 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)}, Membership.mem (SIC.finiteDilogGroup A) x → Eq (HMul.hMul (SIC.finiteDilogE A τ x) (SIC.finiteDilogEMinus A τ (Neg.neg x))) (Inv.inv (SIC.fixedGaussian A (SIC.finiteDilogOrder A) x))
  t103 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)}, Membership.mem (SIC.finiteDilogGroup A) x → Ne (SIC.finiteDilogE A τ x) (0 : Complex)
  t104 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real), Eq (SIC.finiteDilogE A τ (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A))) (Complex.ofReal (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ)))
  t105 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → Eq (HPow.hPow (SIC.finiteDilogE A τ (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A))) (2 : Nat)) (HAdd.hAdd (HMul.hMul (Complex.ofReal (Real.sqrt (Nat.cast (SIC.finiteDilogOrder A)))) (SIC.finiteDilogE A τ (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)))) (1 : Complex))
  t106 : ∀ (A R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) [NeZero (SIC.finiteDilogOrder A)] (x y : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x), Eq (SIC.fixedBicharacter (HMul.hMul (HMul.hMul R A) (Inv.inv R)) (SIC.finiteDilogOrder (HMul.hMul (HMul.hMul R A) (Inv.inv R))) (Subtype.val (DFunLike.coe (SIC.finiteDilogGroup_conjAddEquiv A R) x)) (Subtype.val (DFunLike.coe (SIC.finiteDilogGroup_conjAddEquiv A R) y))) (SIC.fixedBicharacter A (SIC.finiteDilogOrder A) (Subtype.val x) (Subtype.val y))
  t107 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {r r' : Fin (2 : Nat) → Rat}, Membership.mem (SIC.gammaSubgroup r) A → SIC.IsIntegralIndex (HSub.hSub r' r) → Eq (SIC.finiteDilogValueMinus A τ r') (SIC.finiteDilogValueMinus A τ r)
  t108 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real) {r : Fin (2 : Nat) → Rat}, SIC.IsIntegralIndex r → Eq (SIC.finiteDilogValueMinus A τ r) (Complex.ofReal (Inv.inv (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ))))
  t109 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real) {r : Fin (2 : Nat) → Rat}, Not (SIC.IsIntegralIndex r) → Eq (SIC.finiteDilogValueMinus A τ r) (SIC.finiteDilogValue A τ r)
  t110 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {r r' : Fin (2 : Nat) → Rat}, Membership.mem (SIC.gammaSubgroup r) A → SIC.IsIntegralIndex (HSub.hSub r' r) → Eq (SIC.finiteDilogValue A τ r') (SIC.finiteDilogValue A τ r)
  t111 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {r : Fin (2 : Nat) → Rat}, Membership.mem (SIC.gammaSubgroup r) A → Eq (HMul.hMul (SIC.finiteDilogValue A τ r) (SIC.finiteDilogValueMinus A τ (Neg.neg r))) (Inv.inv (SIC.thetaCharacter r (Subtype.val A)))
  t112 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ {r : Fin (2 : Nat) → Rat}, Membership.mem (SIC.gammaSubgroup r) A → Ne (SIC.finiteDilogValue A τ r) (0 : Complex)
  t113 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real) {r : Fin (2 : Nat) → Rat}, SIC.IsIntegralIndex r → Eq (SIC.finiteDilogValue A τ r) (Complex.ofReal (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ)))
  t114 : ∀ (A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Real) {r : Fin (2 : Nat) → Rat}, Not (SIC.IsIntegralIndex r) → Eq (SIC.finiteDilogValue A τ r) (HDiv.hDiv (SIC.etaMultiplier A) (SIC.sfModularCocycleReal' r A τ))
  t115 : ∀ (d : Nat), Eq (SIC.finiteDilogValue (SIC.principalA d) (SIC.principalRoot d)) (SIC.principalDilogValue d)
  t116 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (ℓ p : Int) (y τ w : Complex) {f : Complex → Complex}, AnalyticAt Complex f w → Filter.EventuallyEq (nhdsWithin w (Compl.compl (Singleton.singleton w))) (SIC.fiveTermClosedFormUHP γ ℓ p y τ) f → Eq (SIC.fiveTermClosedFormUHPContinued γ ℓ p y τ w) (f w)
  t117 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (p : Int) (y τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Not (SIC.IsPeriodLatticePoint τ y) → Eq (SIC.fiveTermClosedFormUHPContinued γ (1 : Int) p y τ (0 : Complex)) (HDiv.hDiv (HMul.hMul (SIC.fltDenominator (Subtype.val γ) τ) (SIC.faddeevModularUHP γ (HAdd.hAdd p (1 : Int)) (0 : Int) y τ)) (SIC.faddeevModularUHP γ p (0 : Int) y τ))
  t118 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (N : Nat) [NeZero N] {x y : Fin (2 : Nat) → ZMod N}, Membership.mem (SIC.fixedCharacteristics (Subtype.val M) N) x → Membership.mem (SIC.fixedCharacteristics (Subtype.val M) N) y → ∀ (n : Nat), Eq (SIC.fixedBicharacter M N (HSMul.hSMul n x) y) (HPow.hPow (SIC.fixedBicharacter M N x y) n)
  t119 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (N : Nat), Eq (SIC.fixedGaussian M N (0 : Fin (2 : Nat) → ZMod N)) (1 : Complex)
  t120 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (N : Nat) [inst : NeZero N] (hdet : Eq (Matrix.det (HSub.hSub (Subtype.val M) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int))) (Neg.neg (Nat.cast N))) (x y : Subtype fun (x : Fin (2 : Nat) → ZMod N) => Membership.mem (SIC.fixedCharacteristics (Subtype.val M) N) x), Eq (SIC.MetricGroup.bichar (SIC.fixedMetricGroup M N hdet) x y) (SIC.fixedBicharacter M N (Subtype.val x) (Subtype.val y))
  t121 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (N : Nat) [inst : NeZero N] (hdet : Eq (Matrix.det (HSub.hSub (Subtype.val M) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int))) (Neg.neg (Nat.cast N))), Eq (SIC.MetricGroup.sqrtCard (SIC.fixedMetricGroup M N hdet)) (Complex.ofReal (Real.sqrt (Nat.cast N)))
  t122 : ∀ {x : Real}, Irrational x → ∀ (N : Nat), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val (Inv.inv (self := Matrix.SpecialLinearGroup.instGroup.toInv) (SIC.hjCycleMatrix x N))) x)
  t123 : ∀ {β : Real}, Irrational β → ∀ {ℓ : Nat}, Eq (SIC.hjPeriod β ℓ) β → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val (SIC.hjCycleMatrix β ℓ)) β)
  t124 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) {β : Real}, Ne (SIC.fltDenominator (Subtype.val R) β) (0 : Real) → Ne (SIC.fltDenominator (Subtype.val A) β) (0 : Real) → Eq (SIC.flt (Subtype.val A) β) β → Eq (SIC.fltDenominator (Subtype.val (HMul.hMul (HMul.hMul R A) (Inv.inv R))) (SIC.flt (Subtype.val R) β)) (SIC.fltDenominator (Subtype.val A) β)
  t125 : ∀ {K : Type 0} [inst : DivisionRing K] (τ : K), Eq (SIC.fltDenominator SIC.reflectionMatrix τ) (1 : K)
  t126 : ∀ {β : Real}, Irrational β → ∀ {ℓ : Nat}, Eq (SIC.hjPeriod β ℓ) β → Eq (SIC.flt (Subtype.val (SIC.hjCycleMatrix β ℓ)) β) β
  t127 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) {β : Real}, Ne (SIC.fltDenominator (Subtype.val R) β) (0 : Real) → Ne (SIC.fltDenominator (Subtype.val A) β) (0 : Real) → Eq (SIC.flt (Subtype.val A) β) β → Eq (SIC.flt (Subtype.val (HMul.hMul (HMul.hMul R A) (Inv.inv R))) (SIC.flt (Subtype.val R) β)) (SIC.flt (Subtype.val R) β)
  t128 : ∀ {K : Type 0} [inst : DivisionRing K] (τ : K), Eq (SIC.flt SIC.reflectionMatrix τ) (Neg.neg τ)
  t129 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Eq (SIC.fracSymplecticFormRat (SIC.principalFiveTermRationalCharacteristic d u₁ u₂) (SIC.principalRoot d)) (SIC.principalFiveTermLatticeArgument d u₁ u₂)
  t130 : ∀ {β x₀ : Real}, Irrational x₀ → ∀ (n : Nat), Eq (SIC.hjCompanion β x₀ n) (SIC.flt (Subtype.val (Inv.inv (self := Matrix.SpecialLinearGroup.instGroup.toInv) (SIC.hjCycleMatrix β n))) x₀)
  t131 : ∀ (β x₀ : Real) (n : Nat), Eq (SIC.hjCompanion β x₀ (HAdd.hAdd n (1 : Nat))) (Inv.inv (HSub.hSub (Int.cast (SIC.hjLetter (SIC.hjPeriod β n))) (SIC.hjCompanion β x₀ n)))
  t132 : ∀ (β : Real) (n : Nat), Eq (SIC.hjCycleMatrix β n) (SIC.letterWord (SIC.hjLetters β n))
  t133 : ∀ {β : Real} {ℓ : Nat}, Eq (SIC.hjPeriod β ℓ) β → ∀ (k : Nat), Eq (SIC.hjCycleMatrix β (HMul.hMul ℓ k)) (HPow.hPow (SIC.hjCycleMatrix β ℓ) k)
  t134 : ∀ (β : Real) (n : Nat), Eq (SIC.hjCycleMatrix β (HAdd.hAdd n (1 : Nat))) (HMul.hMul (HMul.hMul (HPow.hPow ModularGroup.T (SIC.hjLetter β)) ModularGroup.S) (SIC.hjCycleMatrix (SIC.hjRotate β) n))
  t135 : ∀ (β : Real) (n : Nat), Eq (SIC.hjCycleMatrix β (HAdd.hAdd n (1 : Nat))) (HMul.hMul (SIC.hjCycleMatrix β n) (HMul.hMul (HPow.hPow ModularGroup.T (SIC.hjLetter (SIC.hjPeriod β n))) ModularGroup.S))
  t136 : ∀ (β : Real), Eq (SIC.hjCycleMatrix β (0 : Nat)) (1 : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int)
  t137 : ∀ {β : Real}, Irrational β → ∀ {N : Nat}, Eq (SIC.hjPeriod β N) β → ∀ (h0 : LE.le (0 : Int) (Subtype.val (SIC.hjCycleMatrix β N) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))), Eq (SIC.hjGamma β N) (Int.cast (SIC.wordRademacher (SIC.hjCycleMatrix β N) h0))
  t138 : ∀ (β : Real), LT.lt (HSub.hSub (Int.cast (SIC.hjLetter β)) β) (1 : Real)
  t139 : ∀ {β : Real}, Irrational β → LT.lt (0 : Real) (HSub.hSub (Int.cast (SIC.hjLetter β)) β)
  t140 : ∀ (β : Real) (n : Nat), Eq (List.length (SIC.hjLetters β n)) n
  t141 : ∀ {β : Real} {ℓ : Nat}, Eq (SIC.hjPeriod β ℓ) β → ∀ (n : Nat), Eq (SIC.hjPeriod β (HAdd.hAdd ℓ n)) (SIC.hjPeriod β n)
  t142 : ∀ (β : Real), Eq (SIC.hjPeriod β (Function.minimalPeriod SIC.hjRotate β)) β
  t143 : ∀ {β : Real} {ℓ : Nat}, Eq (SIC.hjPeriod β ℓ) β → ∀ (k : Nat), Eq (SIC.hjPeriod β (HMul.hMul ℓ k)) β
  t144 : ∀ (β : Real) (n : Nat), Eq (SIC.hjPeriod β (HAdd.hAdd n (1 : Nat))) (SIC.hjRotate (SIC.hjPeriod β n))
  t145 : ∀ (β : Real) (n : Nat), Eq (SIC.hjPeriod β (HAdd.hAdd n (1 : Nat))) (SIC.hjPeriod (SIC.hjRotate β) n)
  t146 : ∀ (β : Real), Eq (SIC.hjPeriod β (0 : Nat)) β
  t147 : ∀ {β : Real}, Irrational β → ∀ (n : Nat), Eq (SIC.hjStep (SIC.hjCycleMatrix β (HAdd.hAdd n (1 : Nat)))) { fst := SIC.hjLetter β, snd := SIC.hjCycleMatrix (SIC.hjRotate β) n }
  t148 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ₀ : Real) (k : Int) (j : Nat), Eq (Complex.im (SIC.faddeevModularUHPPole γ (Complex.ofReal τ₀) k j)) (0 : Real)
  t149 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p m : Int) (w y x : Real), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (Complex.ofReal x)) → Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (HAdd.hAdd (Complex.ofReal x) (Complex.ofReal y))) → LT.lt (0 : Real) (SIC.principalFiveTermUpperRate d ℓ w) → LT.lt (SIC.principalFiveTermLowerRate d ℓ p w y) (0 : Real) → MeasureTheory.Integrable (fun (t : Real) => SIC.principalFiveTermKernel d ℓ p w y m (HAdd.hAdd (Complex.ofReal x) (HMul.hMul (Complex.ofReal t) Complex.I))) MeasureTheory.MeasureSpace.volume
  t150 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (q : SIC.IntPhaseSpace), Eq (Inv.inv (SIC.principalDilogValue d (SIC.shiftRationalPoint d q))) (HMul.hMul (SIC.thetaCharacter (SIC.shiftRationalPoint d q) (Subtype.val (SIC.principalA d))) (SIC.principalDilogValueMinus d (SIC.shiftRationalPoint d (Neg.neg q))))
  t151 : ∀ {β x₀ : Real}, Irrational x₀ → ∀ (n : Nat), Irrational (SIC.hjCompanion β x₀ n)
  t152 : ∀ {β : Real}, Irrational β → ∀ (n : Nat), Irrational (SIC.hjPeriod β n)
  t153 : ∀ {β : Real}, Irrational β → Irrational (SIC.hjRotate β)
  t154 : ∀ {β : Real}, Irrational β → SIC.IsHJCompanion β (SIC.hjPeriod β)
  t155 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Complex), Ne (SIC.fltDenominator (Subtype.val γ) τ) (0 : Complex) → ∀ (k : Int) (j : Nat), SIC.IsPeriodLatticePoint τ (SIC.faddeevModularUHPPole γ τ k j)
  t156 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (N : Nat) [NeZero N], Eq (Matrix.det (HSub.hSub (Subtype.val M) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int))) (Neg.neg (Nat.cast N)) → ∀ (k : Fin (2 : Nat) → Int), Iff (Eq (SIC.latticeCharacteristic M N k) (0 : Fin (2 : Nat) → ZMod N)) (Exists fun (t : Fin (2 : Nat) → Int) => Eq (Matrix.mulVec (HSub.hSub (Subtype.val M) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int)) t) k)
  t157 : ∀ {β : Real}, Irrational β → ∀ (n : Nat), LE.le (0 : Int) (Subtype.val (SIC.hjCycleMatrix β n) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))
  t158 : ∀ {β : Real}, Irrational β → ∀ {n : Nat}, Ne n (0 : Nat) → LT.lt (0 : Int) (Subtype.val (SIC.hjCycleMatrix β n) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))
  t159 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (ℓ p : Int) (w y τ : Complex), LT.lt (0 : Real) (Complex.im τ) → ∀ (m : Int), Measurable (SIC.fiveTermKernelUHP γ ℓ p w y τ m)
  t160 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (ℓ p : Int) (w y τ : Real), Iff (Membership.mem (SIC.fiveTermParameterStrip γ ℓ p (Complex.ofReal y) (Complex.ofReal τ)) (Complex.ofReal w)) (And (LT.lt (0 : Real) (SIC.fiveTermUpperRate γ ℓ w τ)) (LT.lt (SIC.fiveTermLowerRate γ ℓ p w y τ) (0 : Real)))
  t161 : ∀ (z τ : Complex), Membership.mem Complex.slitPlane τ → MeromorphicAt (fun (w : Complex) => SIC.faddeevS w τ) z
  t162 : ∀ (τ : Complex), Membership.mem Complex.slitPlane τ → ∀ (q c z : Complex), MeromorphicAt (fun (w : Complex) => SIC.faddeevS (HAdd.hAdd (HDiv.hDiv w q) c) τ) z
  t163 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), MeromorphicAt (SIC.principalFaddeev d m n) z
  t164 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p m : Int) (w y : Real) (z : Complex), MeromorphicAt (SIC.principalFiveTermKernel d ℓ p w y m) z
  t165 : ∀ (τ q c z : Complex), Ne q (0 : Complex) → Eq (meromorphicOrderAt (fun (w : Complex) => SIC.faddeevS (HAdd.hAdd (HDiv.hDiv w q) c) τ) z) (meromorphicOrderAt (fun (w : Complex) => SIC.faddeevS w τ) (HAdd.hAdd (HDiv.hDiv z q) c))
  t166 : ∀ (τ : Real), LT.lt (0 : Real) τ → Irrational τ → ∀ (k l : Int), Eq (meromorphicOrderAt (fun (w : Complex) => SIC.faddeevS w (Complex.ofReal τ)) (HAdd.hAdd (HMul.hMul (Int.cast k) (Complex.ofReal τ)) (Int.cast l))) (WithTop.some (HSub.hSub (ite (LE.le k (0 : Int)) (1 : Int) (0 : Int)) (ite (LE.le (0 : Int) l) (1 : Int) (0 : Int))))
  t167 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → Eq (meromorphicOrderAt (SIC.principalFaddeev d m n) z) (0 : WithTop Int)
  t168 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), LE.le (WithTop.some (-1 : Int)) (meromorphicOrderAt (SIC.principalFaddeev d m n) z)
  t169 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n k l : Int), Iff (LT.lt (meromorphicOrderAt (SIC.principalFaddeev d m n) (HAdd.hAdd (HMul.hMul (Int.cast k) (Complex.ofReal (SIC.principalRoot d))) (Int.cast l))) (0 : WithTop Int)) (And (LT.lt (0 : Int) (HAdd.hAdd k m)) (LE.le (HAdd.hAdd (HSub.hSub (HMul.hMul (HSub.hSub (1 : Int) (Nat.cast d)) k) (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) l)) n) (0 : Int)))
  t170 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n k l : Int), Iff (LT.lt (0 : WithTop Int) (meromorphicOrderAt (SIC.principalFaddeev d m n) (HAdd.hAdd (HMul.hMul (Int.cast k) (Complex.ofReal (SIC.principalRoot d))) (Int.cast l)))) (And (LE.le (HAdd.hAdd k m) (0 : Int)) (LT.lt (0 : Int) (HAdd.hAdd (HSub.hSub (HMul.hMul (HSub.hSub (1 : Int) (Nat.cast d)) k) (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) l)) n)))
  t171 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p m : Int) (w y : Real) (z : Complex), Eq (meromorphicOrderAt (SIC.principalFiveTermKernel d ℓ p w y m) z) (HSub.hSub (meromorphicOrderAt (SIC.principalFaddeev d (HAdd.hAdd m (1 : Int)) (0 : Int)) z) (meromorphicOrderAt (fun (ζ : Complex) => SIC.principalFaddeev d (HAdd.hAdd m p) (0 : Int) (HAdd.hAdd ζ (Complex.ofReal y))) z))
  t172 : ∀ {r : Fin (2 : Nat) → Rat} {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, Membership.mem (SIC.gammaSubgroup r) A → ∀ (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Membership.mem (SIC.gammaSubgroup (SIC.ratVecAction (Subtype.val R) r)) (HMul.hMul (HMul.hMul R A) (Inv.inv R))
  t173 : ∀ {R : Type 0} [inst : NormedDivisionRing R] (u v : R) {C₁ κ₁ C₂ κ₂ s : Real}, LE.le (HMul.hMul (2 : Real) C₁) (HMul.hMul κ₁ s) → LE.le (HMul.hMul (2 : Real) C₂) (HMul.hMul κ₂ s) → LE.le (Norm.norm (HSub.hSub u (1 : R))) (HMul.hMul C₁ (Real.exp (HMul.hMul (Neg.neg κ₁) s))) → LE.le (Norm.norm (HSub.hSub v (1 : R))) (HMul.hMul C₂ (Real.exp (HMul.hMul (Neg.neg κ₂) s))) → LE.le (Norm.norm (HDiv.hDiv u v)) (3 : Real)
  t174 : ∀ (d : Nat) (ℓ m : Int) (w : Real) (z : Complex), Eq (Norm.norm (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (SIC.principalFiveTermPhase d ℓ w m z)))) (Real.exp (HMul.hMul (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) (SIC.principalFiveTermUpperRate d ℓ w)) (Complex.im z)))
  t175 : ∀ (v : Complex), Eq (Norm.norm (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) v))) (Real.exp (HMul.hMul (HMul.hMul (-2 : Real) Real.pi) (Complex.im v)))
  t176 : ∀ (g : SIC.ComplexGaloisAutomorphism) (r : Fin (2 : Nat) → Rat) (M : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int), Eq (Norm.norm (DFunLike.coe g (SIC.thetaCharacter r M))) (1 : Real)
  t177 : ∀ {R : Type 0} [inst : SeminormedRing R] (u v : R) {A B p q y : Real}, LE.le (0 : Real) p → LE.le (0 : Real) y → LE.le (Norm.norm (HSub.hSub u (1 : R))) (HMul.hMul A (Real.exp (HMul.hMul (Neg.neg p) y))) → LE.le (Norm.norm (HSub.hSub v (1 : R))) (HMul.hMul B (Real.exp (HMul.hMul (Neg.neg q) y))) → LE.le (Norm.norm (HSub.hSub (HMul.hMul u v) (1 : R))) (HMul.hMul (HAdd.hAdd (HMul.hMul (HAdd.hAdd (1 : Real) A) B) A) (Real.exp (HMul.hMul (Neg.neg (Min.min p q)) y)))
  t178 : ∀ (a b : Complex), LT.lt (0 : Real) (Norm.norm a) → LE.le (Norm.norm b) (1 : Real) → LE.le (Norm.norm b) (HDiv.hDiv (Norm.norm a) (2 : Real)) → LE.le (Norm.norm (HDiv.hDiv (HSub.hSub (1 : Complex) b) (HSub.hSub a b))) (HDiv.hDiv (4 : Real) (Norm.norm a))
  t179 : ∀ (a b : Complex), LE.le (1 : Real) (Norm.norm b) → LE.le (Norm.norm a) (HDiv.hDiv (Norm.norm b) (2 : Real)) → LE.le (Norm.norm (HDiv.hDiv (HSub.hSub (1 : Complex) b) (HSub.hSub a b))) (4 : Real)
  t180 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Iff (Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (Complex.ofReal (SIC.principalFiveTermLatticeArgument d u₁ u₂)))) (Ne (SIC.principalFiveTermCharacteristicResidue d u₁ u₂) (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)))
  t181 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (Complex.ofReal (Real.sqrt (Nat.cast (SIC.principalDilogOrder d)))) (HMul.hMul (Nat.cast d) (Complex.ofReal (Real.sqrt (HSub.hSub (Nat.cast d) (3 : Real)))))
  t182 : ∀ {β : Real}, Irrational β → LT.lt (1 : Real) β → ∀ {ℓ : Nat}, LT.lt (0 : Nat) ℓ → Eq (SIC.hjPeriod β ℓ) β → LT.lt (1 : Real) (SIC.fltDenominator (Subtype.val (SIC.hjCycleMatrix β ℓ)) β)
  t183 : ∀ {β : Real}, Irrational β → LT.lt (1 : Real) β → ∀ (n : Nat), LT.lt (1 : Real) (SIC.hjPeriod β n)
  t184 : ∀ {β : Real}, Irrational β → ∀ (n : Nat), LT.lt (1 : Real) (SIC.hjPeriod β (HAdd.hAdd n (1 : Nat)))
  t185 : ∀ {β : Real}, Irrational β → LT.lt (1 : Real) (SIC.hjRotate β)
  t186 : ∀ (d : SIC.RankOneDimension) (k q : SIC.IntPhaseSpace), Eq (SIC.principalDilogBicharacter (Subtype.val d) (SIC.principalDilogOfLattice (Subtype.val d) k) (SIC.principalDilogTorsion (Subtype.val d) q)) (HPow.hPow (SIC.standardRoot (Subtype.val d)) (SIC.intSymplecticForm q k))
  t187 : ∀ (d : Nat) [inst : NeZero d] (p q : SIC.IntPhaseSpace), Eq (HMul.hMul (HPow.hPow (SIC.displacementPhase d) (SIC.intSymplecticForm p q)) (HDiv.hDiv (SIC.principalDilogBridgePhase d q) (SIC.principalDilogBridgePhase d (HSub.hSub q p)))) (HMul.hMul (Neg.neg (Inv.inv (SIC.principalDilogBridgePhase d (Neg.neg p)))) (HPow.hPow (SIC.standardRoot d) (Neg.neg (HAdd.hAdd (HAdd.hAdd (HMul.hMul (p (0 : Fin (2 : Nat))) (q (0 : Fin (2 : Nat)))) (HMul.hMul (p (1 : Fin (2 : Nat))) (q (1 : Fin (2 : Nat))))) (HMul.hMul (p (0 : Fin (2 : Nat))) (q (1 : Fin (2 : Nat))))))))
  t188 : ∀ (d : Nat) [inst : NeZero d] (p : SIC.IntPhaseSpace), Ne (SIC.principalDilogBridgePhase d p) (0 : Complex)
  t189 : ∀ (d : SIC.RankOneDimension) (p : SIC.IntPhaseSpace), Eq (SIC.intPhaseSpaceMod (Subtype.val d) p) (0 : SIC.PhaseSpaceMod (Subtype.val d)) → Eq (SIC.principalDilogBridgePhase (Subtype.val d) p) (-1 : Complex)
  t190 : ∀ (d : Nat) [inst : NeZero d] (p : SIC.IntPhaseSpace), Eq (HPow.hPow (SIC.principalDilogBridgePhase d p) (2 : Nat)) (Inv.inv (SIC.thetaCharacter (SIC.shiftRationalPoint d p) (Subtype.val (SIC.principalA d))))
  t191 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)}, Ne x (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) → Eq (SIC.principalDilogEMinus d x) (SIC.principalDilogE d x)
  t192 : ∀ (d : Nat), Eq (SIC.principalDilogEMinus d (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))) (Complex.ofReal (Inv.inv (Real.sqrt (SIC.principalJacobiFactor d))))
  t193 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Ne (SIC.principalFiveTermCharacteristicResidue d u₁ u₂) (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) → Eq (SIC.principalDilogE d (SIC.principalFiveTermCharacteristicResidue d u₁ u₂)) (HMul.hMul (SIC.etaMultiplier (SIC.principalA d)) (SIC.principalFaddeev d u₁ (0 : Int) (Complex.ofReal (SIC.principalFiveTermLatticeArgument d u₁ u₂))))
  t194 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace) (j : Nat), Eq (SIC.principalDilogE d (HAdd.hAdd (SIC.principalDilogDualVectorConj d p) (HSMul.hSMul j (SIC.principalDilogGenerator d)))) (SIC.principalDilogE d (HAdd.hAdd (HAdd.hAdd (SIC.principalDilogTorsion d p) (SIC.principalDilogDualVectorConj d p)) (HSMul.hSMul j (SIC.principalDilogGenerator d))))
  t195 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)}, Membership.mem (SIC.principalDilogGroup d) x → Ne x (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) → Eq (HMul.hMul (HMul.hMul (SIC.principalDilogE d x) (SIC.principalDilogGaussian d x)) (SIC.principalDilogE d (Neg.neg x))) (1 : Complex)
  t196 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)}, Membership.mem (SIC.principalDilogGroup d) x → Eq (HMul.hMul (SIC.principalDilogE d x) (SIC.principalDilogEMinus d (Neg.neg x))) (Inv.inv (SIC.principalDilogGaussian d x))
  t197 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)}, Membership.mem (SIC.principalDilogGroup d) x → Ne (SIC.principalDilogE d x) (0 : Complex)
  t198 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace), Eq (SIC.principalDilogE d (SIC.principalDilogTorsion d p)) (SIC.principalDilogValue d (SIC.shiftRationalPoint d p))
  t199 : ∀ (d : Nat), Eq (SIC.principalDilogE d (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))) (Complex.ofReal (Real.sqrt (SIC.principalJacobiFactor d)))
  t200 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (HPow.hPow (SIC.principalDilogE d (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))) (2 : Nat)) (HAdd.hAdd (HMul.hMul (Complex.ofReal (Real.sqrt (Nat.cast (SIC.principalDilogOrder d)))) (SIC.principalDilogE d (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)))) (1 : Complex))
  t201 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace), Eq (SIC.principalDilogGaussian d (SIC.principalDilogTorsion d p)) (SIC.thetaCharacter (SIC.shiftRationalPoint d p) (Subtype.val (SIC.principalA d)))
  t202 : ∀ (d : Nat), LT.lt (3 : Nat) d → Membership.mem (SIC.principalDilogGroup d) (SIC.principalDilogGenerator d)
  t203 : ∀ (d : Nat) (k : SIC.IntPhaseSpace), Eq (SIC.principalDilogOfLattice d k) (Matrix.vecCons (Int.cast (HSub.hSub (HMul.hMul (Nat.cast d) (k (0 : Fin (2 : Nat)))) (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) (k (1 : Fin (2 : Nat)))))) (Matrix.vecCons (Int.cast (HSub.hSub (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) (k (0 : Fin (2 : Nat)))) (HMul.hMul (HMul.hMul (Nat.cast d) (HAdd.hAdd (HSub.hSub (HPow.hPow (Nat.cast d) (2 : Nat)) (HMul.hMul (3 : Int) (Nat.cast d))) (1 : Int))) (k (1 : Fin (2 : Nat)))))) Matrix.vecEmpty))
  t204 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (k : SIC.IntPhaseSpace), Membership.mem (SIC.principalDilogGroup d) (SIC.principalDilogOfLattice d k)
  t205 : ∀ (d : Nat), LT.lt (3 : Nat) d → NeZero (SIC.principalDilogOrder d)
  t206 : ∀ (d : Nat), LT.lt (3 : Nat) d → LT.lt (0 : Nat) (SIC.principalDilogOrder d)
  t207 : ∀ (d : SIC.RankOneDimension), Function.Injective (SIC.principalDilogTorsionMod (Subtype.val d))
  t208 : ∀ (d : SIC.RankOneDimension) (c : SIC.PhaseSpaceMod (Subtype.val d)), Membership.mem (SIC.principalDilogGroup (Subtype.val d)) (SIC.principalDilogTorsionMod (Subtype.val d) c)
  t209 : ∀ (d : Nat) [inst : NeZero d], Eq (SIC.principalDilogTorsionMod d (0 : SIC.PhaseSpaceMod d)) (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))
  t210 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace), Ne (SIC.intPhaseSpaceMod d p) (0 : SIC.PhaseSpaceMod d) → ∀ (j : Nat), Ne (HAdd.hAdd (HAdd.hAdd (SIC.principalDilogTorsion d p) (SIC.principalDilogDualVectorConj d p)) (HSMul.hSMul j (SIC.principalDilogGenerator d))) (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))
  t211 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace), Iff (Eq (SIC.principalDilogTorsion d p) (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d))) (Eq (SIC.intPhaseSpaceMod d p) (0 : SIC.PhaseSpaceMod d))
  t212 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (p : SIC.IntPhaseSpace), Membership.mem (SIC.principalDilogGroup d) (SIC.principalDilogTorsion d p)
  t213 : ∀ (d : Nat) (p q : SIC.IntPhaseSpace), Eq (SIC.principalDilogTorsion d (HSub.hSub p q)) (HSub.hSub (SIC.principalDilogTorsion d p) (SIC.principalDilogTorsion d q))
  t214 : ∀ (d : Nat) {r : Fin (2 : Nat) → Rat}, SIC.IsIntegralIndex r → Eq (SIC.principalDilogValueMinus d r) (Complex.ofReal (Inv.inv (Real.sqrt (SIC.principalJacobiFactor d))))
  t215 : ∀ (d : Nat) {r : Fin (2 : Nat) → Rat}, Not (SIC.IsIntegralIndex r) → Eq (SIC.principalDilogValueMinus d r) (SIC.principalDilogValue d r)
  t216 : ∀ (d : SIC.RankOneDimension) (p : SIC.IntPhaseSpace), Eq (HMul.hMul (SIC.principalDilogValue (Subtype.val d) (SIC.shiftRationalPoint (Subtype.val d) p)) (SIC.principalPhasedGhostOverlap d p)) (SIC.principalDilogBridgePhase (Subtype.val d) p)
  t217 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {r : Fin (2 : Nat) → Rat}, Membership.mem (SIC.gammaSubgroup r) (SIC.principalA d) → Ne (SIC.principalDilogValue d r) (0 : Complex)
  t218 : ∀ (d : Nat) {r : Fin (2 : Nat) → Rat}, SIC.IsIntegralIndex r → Eq (SIC.principalDilogValue d r) (Complex.ofReal (Real.sqrt (SIC.principalJacobiFactor d)))
  t219 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ {p p' : SIC.IntPhaseSpace}, Eq (SIC.intPhaseSpaceMod d p') (SIC.intPhaseSpaceMod d p) → Eq (SIC.principalDilogValue d (SIC.shiftRationalPoint d p')) (SIC.principalDilogValue d (SIC.shiftRationalPoint d p))
  t220 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Eq (SIC.principalFaddeevComplex d m n z (Complex.ofReal (SIC.principalRoot d))) (SIC.principalFaddeev d m n z)
  t221 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → Eq (SIC.principalFaddeevContinued d m n z) (SIC.principalFaddeev d m n z)
  t222 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → SIC.PrincipalFaddeevGammaRegular d m n z
  t223 : ∀ (d : Nat), LT.lt (3 : Nat) d → SIC.PrincipalFaddeevGammaRegular d (0 : Int) (0 : Int) (0 : Complex)
  t224 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n K L : Int) (z : Complex), Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (fun (w : Complex) => SIC.principalFaddeev d m n (HAdd.hAdd w (HAdd.hAdd (HMul.hMul (Int.cast K) (Complex.ofReal (SIC.principalRoot d))) (Int.cast L)))) fun (w : Complex) => SIC.principalFaddeev d (HAdd.hAdd m K) (HSub.hSub (HAdd.hAdd n (HMul.hMul K (HSub.hSub (1 : Int) (Nat.cast d)))) (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) L)) w
  t225 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n K L : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → Eq (SIC.principalFaddeev d m n (HAdd.hAdd z (HAdd.hAdd (HMul.hMul (Int.cast K) (Complex.ofReal (SIC.principalRoot d))) (Int.cast L)))) (SIC.principalFaddeev d (HAdd.hAdd m K) (HSub.hSub (HAdd.hAdd n (HMul.hMul K (HSub.hSub (1 : Int) (Nat.cast d)))) (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Int))) L)) z)
  t226 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Ne (SIC.barnesDoubleGammaInv (Neg.neg (HAdd.hAdd z (HMul.hMul (Int.cast m) (Complex.ofReal (SIC.principalRoot d))))) (1 : Complex) (Complex.ofReal (SIC.principalRoot d))) (0 : Complex) → Eq (HMul.hMul (SIC.principalFaddeev d (HAdd.hAdd m (1 : Int)) n z) (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HAdd.hAdd z (HMul.hMul (Int.cast m) (Complex.ofReal (SIC.principalRoot d)))))))) (SIC.principalFaddeev d m n z)
  t227 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (fun (w : Complex) => HMul.hMul (SIC.principalFaddeev d (HAdd.hAdd m (1 : Int)) n w) (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HAdd.hAdd w (HMul.hMul (Int.cast m) (Complex.ofReal (SIC.principalRoot d)))))))) fun (w : Complex) => SIC.principalFaddeev d m n w
  t228 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (fun (w : Complex) => SIC.principalFaddeev d m (HAdd.hAdd n (1 : Int)) w) fun (w : Complex) => HMul.hMul (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HAdd.hAdd (HDiv.hDiv w (Complex.ofReal (SIC.principalJacobiFactor d))) (HMul.hMul (Int.cast n) (Complex.ofReal (SIC.principalRoot d))))))) (SIC.principalFaddeev d m n w)
  t229 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m n : Int) (z : Complex), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) z) → Ne (SIC.principalFaddeev d m n z) (0 : Complex)
  t230 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (SIC.principalFaddeev d (0 : Int) (0 : Int) (0 : Complex)) (HDiv.hDiv (Complex.ofReal (Real.sqrt (HPow.hPow (SIC.principalRoot d) (3 : Nat)))) (SIC.etaMultiplier (SIC.principalA d)))
  t231 : ∀ (d : Nat) (u₁ u₂ v₁ v₂ : Int), Eq (SIC.principalFiveTermCharacteristicResidue d (HAdd.hAdd u₁ v₁) (HAdd.hAdd u₂ v₂)) (HAdd.hAdd (SIC.principalFiveTermCharacteristicResidue d u₁ u₂) (SIC.principalFiveTermCharacteristicResidue d v₁ v₂))
  t232 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Membership.mem (SIC.principalDilogGroup d) (SIC.principalFiveTermCharacteristicResidue d u₁ u₂)
  t233 : ∀ (d : Nat) (m k m' k' : Int), Eq (SIC.principalFiveTermCharacteristicResidue d (HSub.hSub m m') (HSub.hSub k k')) (HSub.hSub (SIC.principalFiveTermCharacteristicResidue d m k) (SIC.principalFiveTermCharacteristicResidue d m' k'))
  t234 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ k : Int), Eq (SIC.principalFiveTermCharacteristicResidue d (HSub.hSub u₁ (HMul.hMul (Nat.cast d) k)) (HAdd.hAdd u₂ (HMul.hMul (Nat.cast d) k))) (SIC.principalFiveTermCharacteristicResidue d u₁ u₂)
  t235 : ∀ (d : Nat) (ℓ p : Int) (w y : Real) (x : Fin (Int.toNat (Subtype.val (SIC.principalA d) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))) → Real), Eq (SIC.principalFiveTermIntegralSum d ℓ p w y x) (Finset.sum Finset.univ fun (m : Fin (Int.toNat (Subtype.val (SIC.principalA d) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))))) => HMul.hMul Complex.I (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (t : Real) => SIC.principalFiveTermKernel d ℓ p w y (Nat.cast (Fin.val m)) (HAdd.hAdd (Complex.ofReal (x m)) (HMul.hMul (Complex.ofReal t) Complex.I))))
  t236 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p : Int) (w y : Real), Not (SIC.IsPeriodLatticePoint (Complex.ofReal (SIC.principalRoot d)) (Complex.ofReal y)) → ∀ (C : Complex), Filter.Tendsto (fun (τ : Complex) => SIC.fiveTermClosedFormUHPContinued (SIC.principalA d) ℓ p (Complex.ofReal y) τ (Complex.ofReal w)) (nhdsWithin (Complex.ofReal (SIC.principalRoot d)) (Set.ofPred fun (τ : Complex) => LT.lt (0 : Real) (Complex.im τ))) (nhds C) → ∀ (x : SIC.FiveTermIndex (SIC.principalA d) → Real), (∀ (m : SIC.FiveTermIndex (SIC.principalA d)), LT.lt (HSub.hSub (HDiv.hDiv (HSub.hSub (HMul.hMul (Neg.neg (Int.cast (HAdd.hAdd (Nat.cast (Fin.val m)) p))) (HPow.hPow (SIC.principalRoot d) (3 : Nat))) (1 : Real)) (Int.cast (Subtype.val (SIC.principalA d) (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))))) y) (x m)) → (∀ (m : SIC.FiveTermIndex (SIC.principalA d)), SIC.IsRegularPeriodLatticeCrossing (SIC.principalRoot d) y (x m)) → LT.lt (0 : Real) (SIC.principalFiveTermUpperRate d ℓ w) → LT.lt (SIC.principalFiveTermLowerRate d ℓ p w y) (0 : Real) → ∀ (F : SIC.FiveTermIndex (SIC.principalA d) → Finset (Prod Int Nat)), (∀ (m : SIC.FiveTermIndex (SIC.principalA d)) (kj : Prod Int Nat), Iff (Membership.mem (F m) kj) (And (LE.le (0 : Int) (SIC.faddeevModularUHPIndex (SIC.principalA d) (Nat.cast (Fin.val m)) (Prod.fst kj) (Prod.snd kj))) (LT.lt (Complex.re (SIC.faddeevModularUHPPole (SIC.principalA d) (Complex.ofReal (SIC.principalRoot d)) (Prod.fst kj) (Prod.snd kj))) (x m)))) → Filter.Eventually (fun (r : Real) => SIC.IsRegularPeriodLatticeCrossing (SIC.principalRoot d) y r → SIC.IsRegularPeriodLatticeCrossing (SIC.principalRoot d) y (Neg.neg r) → Eq (SIC.principalFiveTermIntegralSum d ℓ p w y x) (HAdd.hAdd C (Finset.sum Finset.univ fun (m : SIC.FiveTermIndex (SIC.principalA d)) => Finset.sum (F m) fun (kj : Prod Int Nat) => SIC.rectBoundaryIntegral (SIC.principalFiveTermKernel d ℓ p w y (Nat.cast (Fin.val m))) (HSub.hSub (SIC.faddeevModularUHPPole (SIC.principalA d) (Complex.ofReal (SIC.principalRoot d)) (Prod.fst kj) (Prod.snd kj)) (HAdd.hAdd (Complex.ofReal r) (HMul.hMul (Complex.ofReal r) Complex.I))) (HAdd.hAdd (SIC.faddeevModularUHPPole (SIC.principalA d) (Complex.ofReal (SIC.principalRoot d)) (Prod.fst kj) (Prod.snd kj)) (HAdd.hAdd (Complex.ofReal r) (HMul.hMul (Complex.ofReal r) Complex.I)))))) (nhdsWithin (0 : Real) (Set.Ioi (0 : Real)))
  t237 : ∀ (d : Nat) (ℓ p m : Int) (w y τ z : Complex), Eq (SIC.principalFiveTermKernelComplex d ℓ p w y τ m z) (HMul.hMul (HDiv.hDiv (HDiv.hDiv (SIC.principalFaddeevComplex d (HAdd.hAdd m (1 : Int)) (0 : Int) z τ) (Complex.exp (SIC.principalFaddeevLowerExponentComplex d (HAdd.hAdd m (1 : Int)) (0 : Int) z τ))) (HDiv.hDiv (SIC.principalFaddeevComplex d (HAdd.hAdd m p) (0 : Int) (HAdd.hAdd z y) τ) (Complex.exp (SIC.principalFaddeevLowerExponentComplex d (HAdd.hAdd m p) (0 : Int) (HAdd.hAdd z y) τ)))) (Complex.exp (SIC.principalFiveTermReflectedPhaseComplex d ℓ p m w y z τ)))
  t238 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p m : Int) (w y : Real) (z : Complex), Eq (SIC.principalFiveTermKernelComplex d ℓ p (Complex.ofReal w) (Complex.ofReal y) (Complex.ofReal (SIC.principalRoot d)) m z) (SIC.principalFiveTermKernel d ℓ p w y m z)
  t239 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m k u₁ u₂ v₁ v₂ : Int), Eq (SIC.principalFiveTermKernelResidue d (HAdd.hAdd u₁ (1 : Int)) v₁ (SIC.principalFiveTermLatticeArgument d u₁ u₂) (SIC.principalFiveTermLatticeArgument d v₁ v₂) m (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k))) (HMul.hMul (HMul.hMul (HDiv.hDiv (HPow.hPow (Complex.ofReal (SIC.principalRoot d)) (3 : Nat)) (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HSub.hSub (1 : Complex) (HPow.hPow (Complex.ofReal (SIC.principalRoot d)) (3 : Nat))))) (SIC.principalDilogBicharacter d (SIC.principalFiveTermCharacteristicResidue d m k) (SIC.principalFiveTermCharacteristicResidue d u₁ u₂))) (HDiv.hDiv (ite (LE.le (0 : Int) (SIC.principalFiveTermLatticeIndex d m k)) (SIC.principalDilogE d (SIC.principalFiveTermCharacteristicResidue d m k)) (SIC.principalDilogEMinus d (SIC.principalFiveTermCharacteristicResidue d m k))) (ite (LE.le (0 : Int) (SIC.principalFiveTermLatticeIndex d (HAdd.hAdd m v₁) (HAdd.hAdd k v₂))) (SIC.principalDilogE d (SIC.principalFiveTermCharacteristicResidue d (HAdd.hAdd m v₁) (HAdd.hAdd k v₂))) (SIC.principalDilogEMinus d (SIC.principalFiveTermCharacteristicResidue d (HAdd.hAdd m v₁) (HAdd.hAdd k v₂))))))
  t240 : ∀ (d : Nat) (u₁ u₂ v₁ v₂ : Int), Eq (SIC.principalFiveTermLatticeArgument d (HAdd.hAdd u₁ v₁) (HAdd.hAdd u₂ v₂)) (HAdd.hAdd (SIC.principalFiveTermLatticeArgument d u₁ u₂) (SIC.principalFiveTermLatticeArgument d v₁ v₂))
  t241 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Eq (HAdd.hAdd (HDiv.hDiv (HMul.hMul (HMul.hMul (Nat.cast d) (HSub.hSub (Nat.cast d) (2 : Real))) (SIC.principalFiveTermLatticeArgument d u₁ u₂)) (HPow.hPow (SIC.principalRoot d) (3 : Nat))) (Int.cast u₁)) (Neg.neg (SIC.principalFiveTermLatticeRate d u₁ u₂))
  t242 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Eq (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HAdd.hAdd (HMul.hMul (Int.cast u₁) (Complex.ofReal (SIC.principalRoot d))) (Complex.ofReal (SIC.principalFiveTermLatticeArgument d u₁ u₂))))) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (HDiv.hDiv (Complex.ofReal (SIC.principalFiveTermLatticeArgument d u₁ u₂)) (HPow.hPow (Complex.ofReal (SIC.principalRoot d)) (3 : Nat)))))
  t243 : ∀ (d : Nat) (u₁ u₂ v₁ v₂ : Int), Eq (SIC.principalFiveTermLatticeIndex d (HAdd.hAdd u₁ v₁) (HAdd.hAdd u₂ v₂)) (HAdd.hAdd (SIC.principalFiveTermLatticeIndex d u₁ u₂) (SIC.principalFiveTermLatticeIndex d v₁ v₂))
  t244 : ∀ (d : Nat) (u₁ u₂ k : Int), Eq (SIC.principalFiveTermLatticeIndex d (HSub.hSub u₁ (HMul.hMul (Nat.cast d) k)) (HAdd.hAdd u₂ (HMul.hMul (Nat.cast d) k))) (HAdd.hAdd (SIC.principalFiveTermLatticeIndex d u₁ u₂) (HMul.hMul (SIC.principalFiveTermUpperIndexBound d) k))
  t245 : ∀ (d : Nat) (u₁ u₂ : Int), Eq (SIC.principalFiveTermLatticeRate d u₁ u₂) (HDiv.hDiv (HMul.hMul (Nat.cast d) (Int.cast (SIC.principalFiveTermLatticeIndex d u₁ u₂))) (HSub.hSub (HPow.hPow (SIC.principalRoot d) (3 : Nat)) (1 : Real)))
  t246 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Iff (LT.lt (SIC.principalFiveTermLatticeRate d u₁ u₂) (1 : Real)) (LE.le (SIC.principalFiveTermLatticeIndex d u₁ u₂) (SIC.principalFiveTermUpperIndexBound d))
  t247 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Iff (LT.lt (SIC.principalFiveTermLatticeRate d u₁ u₂) (HSub.hSub (1 : Real) (Inv.inv (HPow.hPow (SIC.principalRoot d) (3 : Nat))))) (LT.lt (SIC.principalFiveTermLatticeIndex d u₁ u₂) (SIC.principalFiveTermUpperIndexBound d))
  t248 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ v₁ v₂ : Int), Iff (LT.lt (0 : Real) (HAdd.hAdd (SIC.principalFiveTermLatticeRate d u₁ u₂) (SIC.principalFiveTermLatticeRate d v₁ v₂))) (LT.lt (0 : Int) (HAdd.hAdd (SIC.principalFiveTermLatticeIndex d u₁ u₂) (SIC.principalFiveTermLatticeIndex d v₁ v₂)))
  t249 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ v₁ v₂ : Int), Eq (SIC.principalFiveTermLowerRate d (HAdd.hAdd u₁ (1 : Int)) v₁ (SIC.principalFiveTermLatticeArgument d u₁ u₂) (SIC.principalFiveTermLatticeArgument d v₁ v₂)) (Neg.neg (HAdd.hAdd (SIC.principalFiveTermLatticeRate d u₁ u₂) (SIC.principalFiveTermLatticeRate d v₁ v₂)))
  t250 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (m : Int) (z : Complex), Iff (Eq (SIC.principalFiveTermPoleFactor d m z) (0 : Complex)) (Exists fun (k : Int) => Eq z (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k)))
  t251 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p : Int) (w y : Real), Eq (SIC.principalFiveTermReflectedPhaseCoeffComplex d ℓ p (Complex.ofReal w) (Complex.ofReal y) (Complex.ofReal (SIC.principalRoot d))) (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (Complex.ofReal (SIC.principalFiveTermLowerRate d ℓ p w y)))
  t252 : ∀ (d : Nat) (ℓ p m : Int) (w y z τ : Complex), Ne τ (0 : Complex) → Ne (SIC.flt (Subtype.val (SIC.principalU d)) τ) (0 : Complex) → Ne (SIC.flt (Subtype.val (SIC.principalU d)) (SIC.flt (Subtype.val (SIC.principalU d)) τ)) (0 : Complex) → Eq (SIC.principalFiveTermReflectedPhaseComplex d ℓ p m w y z τ) (HAdd.hAdd (HMul.hMul (SIC.principalFiveTermReflectedPhaseCoeffComplex d ℓ p w y τ) z) (SIC.principalFiveTermReflectedPhaseComplex d ℓ p m w y (0 : Complex) τ))
  t253 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ p : Int) (w y : Real) (m : Int) (z : Complex), Filter.EventuallyEq (nhdsWithin z (Compl.compl (Singleton.singleton z))) (SIC.principalFiveTermResidueKernel d ℓ p w y m) fun (ζ : Complex) => HDiv.hDiv (HMul.hMul (HDiv.hDiv (SIC.principalFaddeev d m (0 : Int) ζ) (SIC.principalFaddeev d (HAdd.hAdd m p) (0 : Int) (HAdd.hAdd ζ (Complex.ofReal y)))) (Complex.exp (HMul.hMul (HMul.hMul (HMul.hMul (2 : Complex) (Complex.ofReal Real.pi)) Complex.I) (SIC.principalFiveTermPhase d ℓ w m ζ)))) (SIC.principalFiveTermPoleFactor d m ζ)
  t254 : ∀ (d : Nat), LT.lt (3 : Nat) d → LT.lt (0 : Int) (SIC.principalFiveTermUpperIndexBound d)
  t255 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Eq (SIC.principalFiveTermUpperRate d (HAdd.hAdd u₁ (1 : Int)) (SIC.principalFiveTermLatticeArgument d u₁ u₂)) (HSub.hSub (1 : Real) (SIC.principalFiveTermLatticeRate d u₁ u₂))
  t256 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (HSub.hSub (HPow.hPow (SIC.principalRoot d) (3 : Nat)) (1 : Real)) (HMul.hMul (Real.sqrt (Nat.cast (SIC.principalDilogOrder d))) (Real.sqrt (HPow.hPow (SIC.principalRoot d) (3 : Nat))))
  t257 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (HPow.hPow (HSub.hSub (HPow.hPow (SIC.principalRoot d) (3 : Nat)) (1 : Real)) (2 : Nat)) (HMul.hMul (Nat.cast (SIC.principalDilogOrder d)) (HPow.hPow (SIC.principalRoot d) (3 : Nat)))
  t258 : ∀ (τ σ : Complex), Eq (HDiv.hDiv (SIC.qPochhammer τ τ) (SIC.qPochhammer σ σ)) (HMul.hMul (Complex.exp (HDiv.hDiv (HMul.hMul (HMul.hMul (Complex.ofReal Real.pi) Complex.I) (HSub.hSub σ τ)) (12 : Complex))) (HDiv.hDiv (ModularForm.eta τ) (ModularForm.eta σ)))
  t259 : ∀ (τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Ne (SIC.qPochhammer τ τ) (0 : Complex)
  t260 : ∀ (U M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Eq (SIC.rademacherInvariant (HMul.hMul (HMul.hMul U M) (Inv.inv U))) (SIC.rademacherInvariant M)
  t261 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (u₁ u₂ : Int), Eq (HSub.hSub (SIC.ratVecAction (Subtype.val (SIC.principalA d)) (SIC.principalFiveTermRationalCharacteristic d u₁ u₂)) (SIC.principalFiveTermRationalCharacteristic d u₁ u₂)) fun (i : Fin (Nat.succ (Nat.succ (0 : Nat)))) => Int.cast (Matrix.vecCons (Neg.neg u₂) (Matrix.vecCons u₁ Matrix.vecEmpty) i)
  t262 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), LT.lt (0 : Int) (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) → ∀ (τ : Complex), Ne (SIC.fltDenominator (Subtype.val γ) τ) (0 : Complex) → ∀ (m k : Int) (j : Nat), Eq (Complex.re (SIC.faddeevModularUHPPole γ τ k j)) (HDiv.hDiv (HAdd.hAdd (HMul.hMul (HSub.hSub (Int.cast (SIC.faddeevModularUHPIndex γ m k j)) (Int.cast m)) (Complex.re (SIC.fltDenominator (Subtype.val γ) τ))) (Nat.cast j)) (Int.cast (Subtype.val γ (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))))
  t263 : Eq (HMul.hMul SIC.reflectionMatrix SIC.reflectionMatrix) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int)
  t264 : ∀ {r : Fin (2 : Nat) → Rat} {A A' : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {R : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int}, Eq (Matrix.det R) (-1 : Int) → ∀ (hA : Membership.mem (SIC.gammaSubgroup r) A) (hA' : Membership.mem (SIC.gammaSubgroup (SIC.ratVecAction R r)) A'), Eq (HMul.hMul (Subtype.val A') R) (HMul.hMul R (Subtype.val A)) → ∀ {β : Real}, Irrational β → Not (SIC.IsIntegralIndex r) → Eq (SIC.flt (Subtype.val A) β) β → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val A) β) → LT.lt (0 : Real) (SIC.fltDenominator R β) → Eq (SIC.sfModularCocycleRealTotal (SIC.ratVecAction R r) A' hA' (SIC.flt R β)) (DFunLike.coe (starRingEnd Complex) (SIC.sfModularCocycleRealTotal r A hA β))
  t265 : ∀ {r : Fin (2 : Nat) → Rat} {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, Irrational τ → SIC.IsIntegralIndex r → ∀ (hM : Membership.mem (SIC.gammaSubgroup r) M), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Eq (SIC.flt (Subtype.val M) τ) τ → Eq (SIC.sfModularCocycleRealTotal r M hM τ) (ite (LT.lt (0 : Rat) (r (1 : Fin (2 : Nat)))) (HMul.hMul (Complex.exp (HMul.hMul (HDiv.hDiv (HMul.hMul (Complex.ofReal Real.pi) Complex.I) (12 : Complex)) (Rat.cast (SIC.rademacherInvariant M)))) (Complex.ofReal (Real.sqrt (SIC.fltDenominator (Subtype.val M) τ)))) (HDiv.hDiv (Complex.exp (HMul.hMul (HDiv.hDiv (HMul.hMul (Complex.ofReal Real.pi) Complex.I) (12 : Complex)) (Rat.cast (SIC.rademacherInvariant M)))) (Complex.ofReal (Real.sqrt (SIC.fltDenominator (Subtype.val M) τ)))))
  t266 : ∀ {r : Fin (2 : Nat) → Rat} {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (hA : Membership.mem (SIC.gammaSubgroup r) A) (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) {β : Real}, Irrational β → Not (SIC.IsIntegralIndex r) → Eq (SIC.flt (Subtype.val A) β) β → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val A) β) → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val R) β) → Eq (SIC.sfModularCocycleRealTotal (SIC.ratVecAction (Subtype.val R) r) (HMul.hMul (HMul.hMul R A) (Inv.inv R)) (SIC.mul_mul_inv_mem_gammaSubgroup_ratVecAction hA R) (SIC.flt (Subtype.val R) β)) (SIC.sfModularCocycleRealTotal r A hA β)
  t267 : ∀ {r : Fin (2 : Nat) → Rat} {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, Irrational τ → Not (SIC.IsIntegralIndex r) → ∀ (hM : Membership.mem (SIC.gammaSubgroup r) M), LE.le (0 : Int) (Subtype.val M (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Eq (SIC.flt (Subtype.val M) τ) τ → Eq (HMul.hMul (SIC.sfModularCocycleRealTotal r M hM τ) (SIC.sfModularCocycleRealTotal (Neg.neg r) M (SIC.neg_mem_gammaSubgroup hM) τ)) (HMul.hMul (SIC.etaMultiplierSq M) (SIC.thetaCharacter r (Subtype.val M)))
  t268 : ∀ {r : Fin (2 : Nat) → Rat} {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (hM : Membership.mem (SIC.gammaSubgroup r) M) {τ : Real}, Irrational τ → Not (SIC.IsIntegralIndex r) → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Eq (SIC.flt (Subtype.val M) τ) τ → Ne (SIC.sfModularCocycleRealTotal r M hM τ) (0 : Complex)
  t269 : ∀ {r : Fin (2 : Nat) → Rat} {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (hA : Membership.mem (SIC.gammaSubgroup r) A) {β : Real}, Irrational β → Not (SIC.IsIntegralIndex r) → Eq (SIC.flt (Subtype.val A) β) β → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val A) β) → ∀ (n : Nat), Eq (SIC.sfModularCocycleRealTotal r (HPow.hPow A n) (SIC.pow_mem_gammaSubgroup hA n) β) (HPow.hPow (SIC.sfModularCocycleRealTotal r A hA β) n)
  t270 : ∀ {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, Irrational τ → ∀ (hM : Membership.mem (SIC.gammaSubgroup (0 : Fin (2 : Nat) → Rat)) M), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Eq (SIC.flt (Subtype.val M) τ) τ → Eq (SIC.sfModularCocycleRealTotal (0 : Fin (2 : Nat) → Rat) M hM τ) (HDiv.hDiv (Complex.exp (HMul.hMul (HDiv.hDiv (HMul.hMul (Complex.ofReal Real.pi) Complex.I) (12 : Complex)) (Rat.cast (SIC.rademacherInvariant M)))) (Complex.ofReal (Real.sqrt (SIC.fltDenominator (Subtype.val M) τ))))
  t271 : ∀ (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (r : Fin (2 : Nat) → Rat) {τ : Complex}, LT.lt (0 : Real) (Complex.im τ) → Eq (SIC.sfPeriodProduct (SIC.ratVecAction (Subtype.val R) r) (SIC.flt (Subtype.val R) τ)) (SIC.qPochhammer (HDiv.hDiv (SIC.fracSymplecticFormRat r τ) (SIC.fltDenominator (Subtype.val R) τ)) (SIC.flt (Subtype.val R) τ))
  t272 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (u₁ u₂ : Int), Iff (Exists fun (v : Fin (2 : Nat) → Int) => Eq (Matrix.mulVec (HSub.hSub (Subtype.val M) (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int)) v) (Matrix.vecCons (Neg.neg u₂) (Matrix.vecCons u₁ Matrix.vecEmpty))) (Exists fun (s : Int) => Exists fun (t : Int) => And (Eq u₁ (HAdd.hAdd (HMul.hMul s (HSub.hSub (Subtype.val M (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) (1 : Int))) (HMul.hMul t (Subtype.val M (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))))) (Eq u₂ (HAdd.hAdd (HMul.hMul s (Subtype.val M (0 : Fin (2 : Nat)) (1 : Fin (2 : Nat)))) (HMul.hMul t (HSub.hSub (Subtype.val M (1 : Fin (2 : Nat)) (1 : Fin (2 : Nat))) (1 : Int))))))
  t273 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → Eq (Real.sqrt (Nat.cast (SIC.finiteDilogOrder A))) (HSub.hSub (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ)) (Inv.inv (Real.sqrt (SIC.fltDenominator (Subtype.val A) τ))))
  t274 : ∀ (d : Nat), LT.lt (3 : Nat) d → Eq (HSub.hSub (Real.sqrt (SIC.principalJacobiFactor d)) (Inv.inv (Real.sqrt (SIC.principalJacobiFactor d)))) (Real.sqrt (Nat.cast (SIC.principalDilogOrder d)))
  t275 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int), Eq (DFunLike.coe (starRingEnd Complex) (SIC.etaMultiplier M)) (Inv.inv (SIC.etaMultiplier M))
  t276 : ∀ (d : SIC.RankOneDimension) [inst : NeZero (SIC.principalDilogOrder (Subtype.val d))] (f : (Fin (2 : Nat) → ZMod (SIC.principalDilogOrder (Subtype.val d))) → Complex), Eq (Finset.sum (Finset.range (HSub.hSub (Subtype.val d) (3 : Nat))) fun (j : Nat) => Finset.sum Finset.univ fun (x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder (Subtype.val d))) => Membership.mem (SIC.principalDilogGroup (Subtype.val d)) x) => HMul.hMul (f (Subtype.val x)) (HPow.hPow (SIC.principalDilogBicharacter (Subtype.val d) (SIC.principalDilogGenerator (Subtype.val d)) (Subtype.val x)) j)) (HMul.hMul (HSub.hSub (Nat.cast (Subtype.val d)) (3 : Complex)) (Finset.sum Finset.univ fun (c : SIC.PhaseSpaceMod (Subtype.val d)) => f (SIC.principalDilogTorsionMod (Subtype.val d) c)))
  t277 : ∀ (γ : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (τ : Complex), LT.lt (0 : Real) (Complex.im τ) → Filter.Tendsto (fun (z : Complex) => SIC.faddeevModularUHP γ (0 : Int) (0 : Int) z τ) (nhdsWithin (0 : Complex) (Compl.compl (Singleton.singleton (0 : Complex)))) (nhds (SIC.faddeevModularUHPOriginValue γ τ))
  t278 : ∀ {α : Type 0} {E : Type 0} [inst : PseudoMetricSpace α] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace Real E] {l : Filter α} [Filter.IsCountablyGenerated l] {f : Prod Real α → E} {y₀ : α}, LE.le l (nhds y₀) → (∀ (t : Real), ContinuousAt f { fst := t, snd := y₀ }) → Filter.Eventually (fun (y : α) => MeasureTheory.AEStronglyMeasurable (fun (t : Real) => f { fst := t, snd := y }) MeasureTheory.MeasureSpace.volume) l → (Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (T : Real) => And (LT.lt (0 : Real) κ) (Filter.Eventually (fun (y : α) => ∀ (t : Real), LE.le T t → LE.le (Norm.norm (f { fst := t, snd := y })) (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg κ) t)))) l)) → (Exists fun (C : Real) => Exists fun (κ : Real) => Exists fun (T : Real) => And (LT.lt (0 : Real) κ) (Filter.Eventually (fun (y : α) => ∀ (t : Real), LE.le t (Neg.neg T) → LE.le (Norm.norm (f { fst := t, snd := y })) (HMul.hMul C (Real.exp (HMul.hMul κ t)))) l)) → Filter.Tendsto (fun (y : α) => MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (t : Real) => f { fst := t, snd := y }) l (nhds (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (t : Real) => f { fst := t, snd := y₀ }))
  t279 : ∀ {α : Type 0} {E : Type 0} [inst : PseudoMetricSpace α] [inst_1 : NormedAddCommGroup E] [inst_2 : NormedSpace Real E] {l : Filter α} [Filter.IsCountablyGenerated l] {f : Prod Real α → E} {y₀ : α}, LE.le l (nhds y₀) → ∀ (a b : Real), (∀ (x : Real), Membership.mem (Set.uIcc a b) x → ContinuousAt f { fst := x, snd := y₀ }) → Filter.Eventually (fun (y : α) => MeasureTheory.AEStronglyMeasurable (fun (x : Real) => f { fst := x, snd := y }) (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Set.uIoc a b))) l → Filter.Tendsto (fun (y : α) => intervalIntegral (fun (x : Real) => f { fst := x, snd := y }) a b MeasureTheory.MeasureSpace.volume) l (nhds (intervalIntegral (fun (x : Real) => f { fst := x, snd := y₀ }) a b MeasureTheory.MeasureSpace.volume))
  t280 : ∀ (a b : Complex), Ne b (0 : Complex) → Filter.Tendsto (fun (w : Complex) => HDiv.hDiv (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul a w))) (HSub.hSub (1 : Complex) (Complex.exp (HMul.hMul b w)))) (nhdsWithin (0 : Complex) (Compl.compl (Singleton.singleton (0 : Complex)))) (nhds (HDiv.hDiv a b))
  t281 : ∀ {ι : Type 0} {l : Filter ι} (tauSeq : ι → Complex) {τ : Real} {r : Fin (2 : Nat) → Rat} {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, Not (SIC.IsIntegralIndex r) → Irrational τ → ∀ (h0 : LE.le (0 : Int) (Subtype.val M (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))), LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Filter.Tendsto tauSeq l (nhds (Complex.ofReal τ)) → Filter.Eventually (fun (k : ι) => LT.lt (0 : Real) (Complex.im (tauSeq k))) l → Filter.Tendsto (fun (k : ι) => HDiv.hDiv (SIC.qPochhammer (HDiv.hDiv (SIC.fracSymplecticFormRat r (tauSeq k)) (SIC.fltDenominator (Subtype.val M) (tauSeq k))) (SIC.flt (Subtype.val M) (tauSeq k))) (SIC.qPochhammer (SIC.fracSymplecticFormRat r (tauSeq k)) (tauSeq k))) l (nhds (SIC.wordSigmaS (SIC.fracSymplecticFormRat r τ) τ M h0))
  t282 : ∀ {ι : Type 0} {l : Filter ι} (tauSeq : ι → Complex) {τ : Real} {r : Fin (2 : Nat) → Rat} {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} (hM : Membership.mem (SIC.gammaSubgroup r) M), Not (SIC.IsIntegralIndex r) → Irrational τ → LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val M) τ) → Eq (SIC.flt (Subtype.val M) τ) τ → Filter.Tendsto tauSeq l (nhds (Complex.ofReal τ)) → Filter.Eventually (fun (k : ι) => LT.lt (0 : Real) (Complex.im (tauSeq k))) l → Filter.Tendsto (fun (k : ι) => HDiv.hDiv (SIC.sfPeriodProduct r (SIC.flt (Subtype.val M) (tauSeq k))) (SIC.sfPeriodProduct r (tauSeq k))) l (nhds (SIC.sfModularCocycleRealTotal r M hM τ))
  t283 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ (ℓ : Int) (w : Real) (m k v₁ v₂ : Int), Filter.Tendsto (fun (z : Complex) => HMul.hMul (HSub.hSub z (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k))) (SIC.principalFiveTermResidueKernel d ℓ v₁ w (SIC.principalFiveTermLatticeArgument d v₁ v₂) m z)) (nhdsWithin (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k)) (Compl.compl (Singleton.singleton (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k))))) (nhds (SIC.principalFiveTermKernelResidue d ℓ v₁ w (SIC.principalFiveTermLatticeArgument d v₁ v₂) m (Complex.ofReal (SIC.principalFiveTermLatticeArgument d m k))))
  t284 : ∀ (d : SIC.RankOneDimension) {p p' : SIC.IntPhaseSpace}, Eq (SIC.intPhaseSpaceMod (Subtype.val d) p') (SIC.intPhaseSpaceMod (Subtype.val d) p) → Eq (SIC.thetaCharacter (SIC.shiftRationalPoint (Subtype.val d) p') (Subtype.val (SIC.principalA (Subtype.val d)))) (SIC.thetaCharacter (SIC.shiftRationalPoint (Subtype.val d) p) (Subtype.val (SIC.principalA (Subtype.val d))))
  t285 : ∀ {β : Real}, LT.lt (1 : Real) β → LE.le (2 : Int) (SIC.hjLetter β)
  t286 : ∀ {β : Real}, Irrational β → LT.lt (1 : Real) β → ∀ (n : Nat) (x : Int), Membership.mem (SIC.hjLetters β n) x → LE.le (2 : Int) x
  t287 : ∀ (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) (h0 : LE.le (0 : Int) (Subtype.val M (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))), (Eq (Subtype.val M (1 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) (0 : Int) → LT.lt (0 : Int) (Subtype.val M (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat)))) → LT.lt (0 : Int) (HAdd.hAdd (Subtype.val M (0 : Fin (2 : Nat)) (0 : Fin (2 : Nat))) (Subtype.val M (1 : Fin (2 : Nat)) (1 : Fin (2 : Nat)))) → Eq (Int.cast (SIC.wordRademacher M h0)) (SIC.rademacherInvariant M)
public class ZaunerCut1 : Prop where
  t0 : ∀ (Δ : Int), Set.Finite (Set.ofPred fun (Q : SIC.BinaryQF) => And (Eq (SIC.BinaryQF.disc Q) Δ) (SIC.BinaryQF.IsHJReduced Q))
  t1 : ∀ {Q : SIC.BinaryQF}, LT.lt (0 : Int) (SIC.BinaryQF.a Q) → Iff (SIC.BinaryQF.IsHJReduced Q) (And (LT.lt (0 : Real) (SIC.BinaryQF.rootMinus Q)) (And (LT.lt (SIC.BinaryQF.rootMinus Q) (1 : Real)) (LT.lt (1 : Real) (SIC.BinaryQF.rootPlus Q))))
  t2 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) [IsGalois K L] [IsCyclic (AlgEquiv K L L)] (w : Set.Elem (SIC.FinitePlace.PrimeAbove (L := L) v)), IsCyclic (AlgEquiv (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L (SIC.FinitePlace.PrimeAbove.place v w)) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L (SIC.FinitePlace.PrimeAbove.place v w)))
  t3 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Nat.Prime (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal w)) → Eq (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w))) (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal w))
  t4 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : L), Eq (DFunLike.coe (Algebra.algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)) (DFunLike.coe (Algebra.norm K) x)) (Finset.prod Finset.univ fun (w : Set.Elem (SIC.FinitePlace.PrimeAbove (L := L) v)) => DFunLike.coe (Algebra.norm (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)) (DFunLike.coe (Algebra.algebraMap L (IsDedekindDomain.HeightOneSpectrum.adicCompletion L (SIC.FinitePlace.PrimeAbove.place v w))) x))
  t5 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] {M : Type 0} [inst_3 : Field M] [inst_4 : Algebra L M] [inst_5 : Algebra K M] [IsScalarTower K L M] (u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)), Eq (SIC.FinitePlace.below (K := K) (SIC.FinitePlace.below (K := L) u)) (SIC.FinitePlace.below (K := K) u)
  t6 : ∀ {K : Type 0} [inst : Field K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Eq (SIC.FinitePlace.below (K := K) v) v
  t7 : ∀ {L : Type 0} {L' : Type 0} [inst : Field L] [inst_1 : Field L'] [inst_2 : NumberField L] [inst_3 : NumberField L'] (σ : RingEquiv L L') (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) (h : Eq (DFunLike.coe (SIC.FinitePlace.mapEquiv σ) w) w'), Eq (RingEquiv.symm (SIC.FinitePlace.completionEquiv σ w w' h)) (SIC.FinitePlace.completionEquiv (RingEquiv.symm σ) w' w (Eq.mpr (id (congrArg (fun (_a : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) => Eq (DFunLike.coe (SIC.FinitePlace.mapEquiv (RingEquiv.symm σ)) _a) w) (Eq.symm h))) (Eq.mpr (id (congrArg (fun (_a : Equiv (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))) => Eq (DFunLike.coe _a (DFunLike.coe (SIC.FinitePlace.mapEquiv σ) w)) w) (Eq.symm (SIC.FinitePlace.mapEquiv_symm σ)))) (Eq.mpr (id (congrArg (fun (_a : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) => Eq _a w) (Equiv.symm_apply_apply (SIC.FinitePlace.mapEquiv σ) w))) (Eq.refl w)))))
  t8 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)], Continuous (DFunLike.coe (SIC.FinitePlace.localNorm v w))
  t9 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] (σ : Subtype fun (x : AlgEquiv K L L) => Membership.mem (MulAction.stabilizer (AlgEquiv K L L) w) x) (x : L), Eq (DFunLike.coe (DFunLike.coe (SIC.FinitePlace.decompositionHom v w) σ) (DFunLike.coe (Algebra.algebraMap L (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) x)) (DFunLike.coe (Algebra.algebraMap L (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (DFunLike.coe (Subtype.val σ) x))
  t10 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {H : Subgroup (Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))}, LE.le (SIC.FinitePlace.unitGroup v) H → ∀ {y : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)}, Eq (DFunLike.coe Valued.v (Units.val y)) (WithZero.exp (-1 : Int)) → Membership.mem H y → Eq H Top.top
  t11 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Exists fun (ϖ : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) => Membership.mem (SIC.FinitePlace.completionIntegers v) x) => And (Irreducible ϖ) (Eq (DFunLike.coe Valued.v (Subtype.val ϖ)) (WithZero.exp (-1 : Int)))
  t12 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {U : Set (Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))}, Membership.mem (nhds (1 : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))) U → Exists fun (n : Nat) => LE.le (SetLike.coe (SIC.FinitePlace.higherUnitGroup v n)) U
  t13 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Exists fun (ϖ : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)) => Eq (DFunLike.coe Valued.v (Units.val ϖ)) (WithZero.exp (-1 : Int))
  t14 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {V : Subgroup (Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))}, IsOpen (SetLike.coe V) → Subgroup.FiniteIndex (Subgroup.subgroupOf V (SIC.FinitePlace.unitGroup v))
  t15 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [NumberField L] {c : NumberField.RingOfIntegers L}, Ne c (0 : NumberField.RingOfIntegers L) → Set.Finite (Set.image (SIC.FinitePlace.below (K := K)) (Set.ofPred fun (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) => Membership.mem (IsDedekindDomain.HeightOneSpectrum.asIdeal w) c))
  t16 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L], Dvd.dvd (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (Module.finrank K L)
  t17 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L], Eq (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (Nat.card (Subtype fun (x : AlgEquiv K L L) => Membership.mem (MulAction.stabilizer (AlgEquiv K L L) w) x))
  t18 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L], Eq (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (HMul.hMul (Ideal.ramificationIdx (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (NumberField.RingOfIntegers K)) (Ideal.inertiaDeg (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (NumberField.RingOfIntegers K)))
  t19 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {M : Type 0} [inst_6 : Field M] [inst_7 : Algebra L M] [inst_8 : Algebra K M] [inst_9 : IsScalarTower K L M] [inst_10 : NumberField M] (u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)) [inst_11 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal w)], letI : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal v) := Ideal.LiesOver.trans (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v); Eq (HMul.hMul (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w) (IsDedekindDomain.HeightOneSpectrum.adicCompletion M u))) (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion M u))
  t20 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Antitone (SIC.FinitePlace.higherUnitGroup v)
  t21 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : Nat), LE.le (SIC.FinitePlace.higherUnitGroup v n) (SIC.FinitePlace.unitGroup v)
  t22 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Eq (SIC.FinitePlace.higherUnitGroup v (0 : Nat)) (SIC.FinitePlace.unitGroup v)
  t23 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), IsCompact (SetLike.coe (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v))
  t24 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), IsCompact (SetLike.coe (SIC.FinitePlace.unitGroup v))
  t25 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L], IsGalois (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)
  t26 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : Nat), IsOpen (SetLike.coe (SIC.FinitePlace.higherUnitGroup v n))
  t27 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), IsOpen (SetLike.coe (SIC.FinitePlace.unitGroup v))
  t28 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] {M : Type 0} [inst_3 : Field M] [inst_4 : Algebra L M] [inst_5 : Algebra K M] [IsScalarTower K L M] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)) [Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)], Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := L) u)) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)
  t29 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (σ : AlgEquiv K L L) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)], Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal (HSMul.hSMul σ w)) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)
  t30 : ∀ {K : Type 0} {L : Type 0} {L' : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Field L'] [inst_3 : NumberField K] [inst_4 : NumberField L] [inst_5 : NumberField L'] [inst_6 : Algebra K L] [inst_7 : Algebra K L'] (σ : AlgEquiv K L L') (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) [inst_8 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [inst_9 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w') (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] (h : Eq (DFunLike.coe (SIC.FinitePlace.mapEquiv (AlgEquiv.toRingEquiv σ)) w) w') (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)), Eq (DFunLike.coe (SIC.FinitePlace.localNorm v w') (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (SIC.FinitePlace.completionEquiv (AlgEquiv.toRingEquiv σ) w w' h))) x)) (DFunLike.coe (SIC.FinitePlace.localNorm v w) x)
  t31 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)}, Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers L w))) x → Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v))) (DFunLike.coe (SIC.FinitePlace.localNorm v w) x)
  t32 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)}, Iff (Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v))) (DFunLike.coe (SIC.FinitePlace.localNorm v w) x)) (Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers L w))) x)
  t33 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Eq (DFunLike.coe (SIC.FinitePlace.localNorm v w) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (SIC.FinitePlace.completionMap v w))) x)) (HPow.hPow x (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)))
  t34 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)], Eq (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (1 : Nat) → Function.Surjective (DFunLike.coe (SIC.FinitePlace.localNorm v w))
  t35 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {M : Type 0} [inst_6 : Field M] [inst_7 : Algebra L M] [inst_8 : Algebra K M] [inst_9 : IsScalarTower K L M] [inst_10 : NumberField M] (u : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers M)) [inst_11 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal w)] (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion M u)), letI : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal v) := Ideal.LiesOver.trans (IsDedekindDomain.HeightOneSpectrum.asIdeal u) (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v); Eq (DFunLike.coe (SIC.FinitePlace.localNorm v w) (DFunLike.coe (SIC.FinitePlace.localNorm w u) x)) (DFunLike.coe (SIC.FinitePlace.localNorm v u) x)
  t36 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)), Eq (Units.val (DFunLike.coe (SIC.FinitePlace.localNorm v w) x)) (DFunLike.coe (Algebra.norm (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)) (Units.val x))
  t37 : ∀ {F : Type 0} {E : Type 0} {L : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Field L] [inst_3 : Algebra F E] [inst_4 : Algebra E L] [inst_5 : Algebra F L] [inst_6 : IsScalarTower F E L] [inst_7 : Normal F E] [inst_8 : NumberField L] [inst_9 : NumberField E] (τ : AlgEquiv F L L) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)), Iff (Membership.mem (SIC.FinitePlace.ramifiedSet E L) (DFunLike.coe (SIC.FinitePlace.mapEquiv (AlgEquiv.toRingEquiv (AlgEquiv.restrictNormal τ E))) v)) (Membership.mem (SIC.FinitePlace.ramifiedSet E L) v)
  t38 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : Nat) (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Iff (Membership.mem (SIC.FinitePlace.higherUnitGroup v n) x) (And (Eq (DFunLike.coe Valued.v (Units.val x)) (1 : WithZero (Multiplicative Int))) (LE.le (DFunLike.coe Valued.v (HSub.hSub (Units.val x) (1 : IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))) (WithZero.exp (Neg.neg (Nat.cast n)))))
  t39 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Iff (Membership.mem (SIC.FinitePlace.placesAbove S) w) (Membership.mem S (SIC.FinitePlace.below (K := K) w))
  t40 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L] (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion L w), Iff (Membership.mem (RingHom.range (SIC.FinitePlace.completionMap v w)) x) (∀ (σ : Subtype fun (x : AlgEquiv K L L) => Membership.mem (MulAction.stabilizer (AlgEquiv K L L) w) x), Eq (DFunLike.coe (DFunLike.coe (SIC.FinitePlace.decompositionHom v w) σ) x) x)
  t41 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Iff (Membership.mem (SIC.FinitePlace.unitGroup v) x) (Eq (Norm.norm (Units.val x)) (1 : Real))
  t42 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), Eq (SIC.FinitePlace.placesAbove S) S
  t43 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {n : Nat}, Dvd.dvd (Module.finrank (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) n → ∀ (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Membership.mem (MonoidHom.range (SIC.FinitePlace.localNorm v w)) (HPow.hPow x n)
  t44 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L] (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_7 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w') (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [inst_8 : Fintype (Subtype fun (σ : AlgEquiv K L L) => Eq (HSMul.hSMul σ w') w)] (y : IsDedekindDomain.HeightOneSpectrum.adicCompletion L w'), Eq (Finset.prod Finset.univ fun (σ : Subtype fun (σ : AlgEquiv K L L) => Eq (HSMul.hSMul σ w') w) => DFunLike.coe (SIC.FinitePlace.completionEquiv (AlgEquiv.toRingEquiv (Subtype.val σ)) w' w (Subtype.property σ)) y) (DFunLike.coe (SIC.FinitePlace.completionMap v w) (DFunLike.coe (Algebra.norm (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)) y))
  t45 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] {M : Type 0} [inst_5 : Field M] [inst_6 : NumberField M] [inst_7 : Algebra L M] [inst_8 : Algebra K M] [IsScalarTower K L M] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), LE.le (SIC.FinitePlace.ramifiedSet K M) S → LE.le (SIC.FinitePlace.ramifiedSet L M) (SIC.FinitePlace.placesAbove S)
  t46 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] {M : Type 0} [inst_5 : Field M] [inst_6 : NumberField M] [inst_7 : Algebra L M] [inst_8 : Algebra K M] [IsScalarTower K L M] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), LE.le (SIC.FinitePlace.ramifiedSet K M) S → LE.le (SIC.FinitePlace.ramifiedSet K L) S
  t47 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] {S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))}, LE.le (SIC.FinitePlace.ramifiedSet K L) S → ∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Not (Membership.mem S (SIC.FinitePlace.below (K := K) w)) → Eq (Ideal.ramificationIdx (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (NumberField.RingOfIntegers K)) (1 : Nat)
  t48 : ∀ {F : Type 0} {E : Type 0} {L : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Field L] [inst_3 : Algebra F E] [inst_4 : Algebra E L] [inst_5 : Algebra F L] [IsScalarTower F E L] [Normal F E] [NumberField L] (τ : AlgEquiv F L L) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Eq (Ideal.ramificationIdx (IsDedekindDomain.HeightOneSpectrum.asIdeal (DFunLike.coe (SIC.FinitePlace.mapEquiv (AlgEquiv.toRingEquiv τ)) w)) (NumberField.RingOfIntegers E)) (Ideal.ramificationIdx (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (NumberField.RingOfIntegers E))
  t49 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), Iff (LE.le (SIC.FinitePlace.ramifiedSet K L) S) (∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Not (Membership.mem S (SIC.FinitePlace.below (K := K) w)) → Eq (Ideal.ramificationIdx (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (NumberField.RingOfIntegers K)) (1 : Nat))
  t50 : ∀ (K : Type 0) (L : Type 0) [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (M : Type 0) [inst_5 : Field M] [inst_6 : NumberField M] [inst_7 : Algebra L M] [inst_8 : Algebra K M] [IsScalarTower K L M], LE.le (SIC.FinitePlace.ramifiedSet K L) (SIC.FinitePlace.ramifiedSet K M)
  t51 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Eq (MulAction.stabilizer (AlgEquiv K L L) w) (MulAction.stabilizer (AlgEquiv K L L) (IsDedekindDomain.HeightOneSpectrum.asIdeal w))
  t52 : ∀ {L : Type 0} [inst : Field L] [inst_1 : NumberField L] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Function.Surjective (DFunLike.coe (SIC.FinitePlace.unitsValuation w))
  t53 : ∀ {L : Type 0} {L' : Type 0} [inst : Field L] [inst_1 : Field L'] [inst_2 : NumberField L] [inst_3 : NumberField L'] (σ : RingEquiv L L') (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) (h : Eq (DFunLike.coe (SIC.FinitePlace.mapEquiv σ) w) w') {x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)}, Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers L w))) x → Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers L' w'))) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (SIC.FinitePlace.completionEquiv σ w w' h))) x)
  t54 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [inst_3 : NumberField K] [inst_4 : NumberField L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] {x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)}, Iff (Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers L w))) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (SIC.FinitePlace.completionMap v w))) x)) (Membership.mem (Submonoid.units (Submonoid.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K v))) x)
  t55 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (n : Nat) (c : Units K), Iff (Membership.mem (SIC.FinitePlace.higherUnitGroup v n) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)))) c)) (And (Eq (DFunLike.coe (IsDedekindDomain.HeightOneSpectrum.valuation K v) (Units.val c)) (1 : WithZero (Multiplicative Int))) (LE.le (DFunLike.coe (IsDedekindDomain.HeightOneSpectrum.valuation K v) (HSub.hSub (Units.val c) (1 : K))) (WithZero.exp (Neg.neg (Nat.cast n)))))
  t56 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Units K), Iff (Membership.mem (SIC.FinitePlace.unitGroup v) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)))) x)) (Eq (DFunLike.coe (IsDedekindDomain.HeightOneSpectrum.valuation K v) (Units.val x)) (1 : WithZero (Multiplicative Int)))
  t57 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : NumberField K] [inst_3 : NumberField L] [inst_4 : Algebra K L] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) [inst_5 : Ideal.LiesOver (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (IsDedekindDomain.HeightOneSpectrum.asIdeal v)] [IsGalois K L] (σ : AlgEquiv (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w) (IsDedekindDomain.HeightOneSpectrum.adicCompletion L w)) (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion L w), Eq (DFunLike.coe Valued.v (DFunLike.coe σ x)) (DFunLike.coe Valued.v x)
  t58 : ∀ {L : Type 0} {L' : Type 0} [inst : Field L] [inst_1 : Field L'] [inst_2 : NumberField L] [inst_3 : NumberField L'] (σ : RingEquiv L L') (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (w' : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L')) (h : Eq (DFunLike.coe (SIC.FinitePlace.mapEquiv σ) w) w') (x : IsDedekindDomain.HeightOneSpectrum.adicCompletion L w), Eq (DFunLike.coe Valued.v (DFunLike.coe (SIC.FinitePlace.completionEquiv σ w w' h) x)) (DFunLike.coe Valued.v x)
  t59 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (x : Units K), Eq (QuotientGroup.mk (DFunLike.coe (NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers K) K) x)) (1 : HasQuotient.Quotient (NumberField.IdeleGroup (NumberField.RingOfIntegers K) K) (NumberField.IdeleGroup.principalSubgroup (NumberField.RingOfIntegers K) K))
  t60 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K], IsMulCommutative (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)
  t61 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (a : Units K) (y : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (QuotientGroup.mk (s := NumberField.IdeleGroup.principalSubgroup (NumberField.RingOfIntegers K) K) (HMul.hMul (DFunLike.coe (NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers K) K) a) y)) (QuotientGroup.mk (s := NumberField.IdeleGroup.principalSubgroup (NumberField.RingOfIntegers K) K) y)
  t62 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] (f : MonoidHom (SIC.InfiniteLocalIdele K) (SIC.InfiniteLocalIdele L)) (g : MonoidHom (SIC.FiniteLocalIdele K) (SIC.FiniteLocalIdele L)) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (DFunLike.coe (SIC.IdeleGroup.componentsEquiv L) (DFunLike.coe (SIC.IdeleGroup.mapComponents f g) x)) { fst := DFunLike.coe f (Prod.fst (DFunLike.coe (SIC.IdeleGroup.componentsEquiv K) x)), snd := DFunLike.coe g (Prod.snd (DFunLike.coe (SIC.IdeleGroup.componentsEquiv K) x)) }
  t63 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] {f : MonoidHom (SIC.InfiniteLocalIdele K) (SIC.InfiniteLocalIdele L)} {g : MonoidHom (SIC.FiniteLocalIdele K) (SIC.FiniteLocalIdele L)}, Continuous (DFunLike.coe f) → Continuous (DFunLike.coe g) → Continuous (DFunLike.coe (SIC.IdeleGroup.mapComponents f g))
  t64 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), Dense (SetLike.coe (Max.max (NumberField.IdeleGroup.principalSubgroup (NumberField.RingOfIntegers K) K) (SIC.IdeleGroup.awaySubgroup S)))
  t65 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] {x y : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K}, (∀ (v : NumberField.InfinitePlace K), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K v) x) (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K v) y)) → (∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) x) (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) y)) → Eq x y
  t66 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) x) (DFunLike.coe (Prod.snd (DFunLike.coe (SIC.IdeleGroup.componentsEquiv K) x)) v)
  t67 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] (f : MonoidHom (SIC.InfiniteLocalIdele K) (SIC.InfiniteLocalIdele L)) (g : MonoidHom (SIC.FiniteLocalIdele K) (SIC.FiniteLocalIdele L)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent L w) (DFunLike.coe (SIC.IdeleGroup.mapComponents f g) x)) (DFunLike.coe (DFunLike.coe g (Prod.snd (DFunLike.coe (SIC.IdeleGroup.componentsEquiv K) x))) w)
  t68 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Ne w v → ∀ (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K w) (DFunLike.coe (NumberField.IdeleGroup.ofAdicCompletion (NumberField.RingOfIntegers K) K v) x)) (1 : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w))
  t69 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) (DFunLike.coe (NumberField.IdeleGroup.ofAdicCompletion (NumberField.RingOfIntegers K) K v) x)) x
  t70 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (w : NumberField.InfinitePlace K) (x : Units (NumberField.InfinitePlace.Completion w)), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) (DFunLike.coe (NumberField.IdeleGroup.ofCompletion (NumberField.RingOfIntegers K) K w) x)) (1 : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))
  t71 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (x : Prod (SIC.InfiniteLocalIdele K) ((v : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) => Membership.mem S x) → Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (Subtype.val v)))) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Not (Membership.mem S v) → Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) (SIC.IdeleGroup.selectedSection S x)) (1 : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))
  t72 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Units K), Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) (DFunLike.coe (NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers K) K) x)) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)))) x)
  t73 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] (f : MonoidHom (SIC.InfiniteLocalIdele K) (SIC.InfiniteLocalIdele L)) (g : MonoidHom (SIC.FiniteLocalIdele K) (SIC.FiniteLocalIdele L)) (w : NumberField.InfinitePlace L) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent L w) (DFunLike.coe (SIC.IdeleGroup.mapComponents f g) x)) (DFunLike.coe f (Prod.fst (DFunLike.coe (SIC.IdeleGroup.componentsEquiv K) x)) w)
  t74 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (w : NumberField.InfinitePlace K) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) (x : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v)), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K w) (DFunLike.coe (NumberField.IdeleGroup.ofAdicCompletion (NumberField.RingOfIntegers K) K v) x)) (1 : Units (NumberField.InfinitePlace.Completion w))
  t75 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v w : NumberField.InfinitePlace K), Ne v w → ∀ (x : Units (NumberField.InfinitePlace.Completion w)), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K v) (DFunLike.coe (NumberField.IdeleGroup.ofCompletion (NumberField.RingOfIntegers K) K w) x)) (1 : Units (NumberField.InfinitePlace.Completion v))
  t76 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (w : NumberField.InfinitePlace K) (x : Units (NumberField.InfinitePlace.Completion w)), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K w) (DFunLike.coe (NumberField.IdeleGroup.ofCompletion (NumberField.RingOfIntegers K) K w) x)) x
  t77 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K] (v : NumberField.InfinitePlace K) (x : Units K), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K v) (DFunLike.coe (NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers K) K) x)) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (NumberField.InfinitePlace.Completion v)))) x)
  t78 : ∀ {K : Type 0} {L : Type 0} {M : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field L] [inst_3 : NumberField L] [inst_4 : Field M] [inst_5 : NumberField M] (f₁ : MonoidHom (SIC.InfiniteLocalIdele K) (SIC.InfiniteLocalIdele L)) (g₁ : MonoidHom (SIC.FiniteLocalIdele K) (SIC.FiniteLocalIdele L)) (f₂ : MonoidHom (SIC.InfiniteLocalIdele L) (SIC.InfiniteLocalIdele M)) (g₂ : MonoidHom (SIC.FiniteLocalIdele L) (SIC.FiniteLocalIdele M)) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Eq (DFunLike.coe (SIC.IdeleGroup.mapComponents f₂ g₂) (DFunLike.coe (SIC.IdeleGroup.mapComponents f₁ g₁) x)) (DFunLike.coe (SIC.IdeleGroup.mapComponents (MonoidHom.comp f₂ f₁) (MonoidHom.comp g₂ g₁)) x)
  t79 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (x : NumberField.IdeleGroup (NumberField.RingOfIntegers K) K), Iff (Membership.mem (SIC.IdeleGroup.awaySubgroup S) x) (And (∀ (v : NumberField.InfinitePlace K), Eq (DFunLike.coe (SIC.IdeleGroup.infiniteComponent K v) x) (1 : Units (NumberField.InfinitePlace.Completion v))) (∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), Membership.mem S v → Eq (DFunLike.coe (SIC.IdeleGroup.finiteComponent K v) x) (1 : Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K v))))
  t80 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))), Function.RightInverse (SIC.IdeleGroup.selectedSection S) (DFunLike.coe (SIC.IdeleGroup.selectedComponents S))
  t81 : ∀ (K : Type 0) [inst : Field K] [inst_1 : NumberField K], Function.Injective (DFunLike.coe (NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers K) K))
  t82 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [NumberField K] [NumberField L] (v : NumberField.InfinitePlace K), Nonempty (SIC.InfinitePlace.PlaceAbove (L := L) v)
  t83 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] [NumberField K] [inst_4 : NumberField L] (v : NumberField.InfinitePlace K) (x : L), Eq (DFunLike.coe (Algebra.algebraMap K (NumberField.InfinitePlace.Completion v)) (DFunLike.coe (Algebra.norm K) x)) (Finset.prod Finset.univ fun (w : SIC.InfinitePlace.PlaceAbove (L := L) v) => DFunLike.coe (Algebra.norm (NumberField.InfinitePlace.Completion v)) (DFunLike.coe (Algebra.algebraMap L (NumberField.InfinitePlace.Completion (Subtype.val w))) x))
  t84 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (a : NumberField.InfinitePlace.Completion v) (x : L) (w : SIC.InfinitePlace.PlaceAbove (L := L) v), Eq (DFunLike.coe (SIC.InfinitePlace.baseChangeAlgHom v) (TensorProduct.tmul K a x) w) (HMul.hMul (DFunLike.coe (Algebra.algebraMap (NumberField.InfinitePlace.Completion v) (NumberField.InfinitePlace.Completion (Subtype.val w))) a) (DFunLike.coe (Algebra.algebraMap L (NumberField.InfinitePlace.Completion (Subtype.val w))) x))
  t85 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v], Continuous (DFunLike.coe (SIC.InfinitePlace.localNorm v w))
  t86 : ∀ {K : Type 0} [inst : Field K] (v : NumberField.InfinitePlace K) {F : Type 0} [inst_1 : TopologicalSpace F] [T2Space F] {f g : NumberField.InfinitePlace.Completion v → F}, Continuous f → Continuous g → (∀ (x : K), Eq (f (DFunLike.coe (Algebra.algebraMap K (NumberField.InfinitePlace.Completion v)) x)) (g (DFunLike.coe (Algebra.algebraMap K (NumberField.InfinitePlace.Completion v)) x))) → Eq f g
  t87 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] {M : Type 0} [inst_3 : Field M] [inst_4 : Algebra L M] [inst_5 : Algebra K M] [IsScalarTower K L M] (v : NumberField.InfinitePlace K) (u : NumberField.InfinitePlace M) [NumberField.InfinitePlace.LiesOver u v], NumberField.InfinitePlace.LiesOver (SIC.InfinitePlace.below (K := L) u) v
  t88 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v] (x : Units (NumberField.InfinitePlace.Completion v)), Eq (DFunLike.coe (SIC.InfinitePlace.localNorm v w) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom NumberField.LiesOver.completionMap)) x)) (HPow.hPow x (Module.finrank (NumberField.InfinitePlace.Completion v) (NumberField.InfinitePlace.Completion w)))
  t89 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v], Eq (Module.finrank (NumberField.InfinitePlace.Completion v) (NumberField.InfinitePlace.Completion w)) (1 : Nat) → Function.Surjective (DFunLike.coe (SIC.InfinitePlace.localNorm v w))
  t90 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v] {M : Type 0} [inst_4 : Field M] [inst_5 : Algebra L M] [inst_6 : Algebra K M] [IsScalarTower K L M] (u : NumberField.InfinitePlace M) [inst_8 : NumberField.InfinitePlace.LiesOver u w] [inst_9 : NumberField.InfinitePlace.LiesOver u v] (x : Units (NumberField.InfinitePlace.Completion u)), Eq (DFunLike.coe (SIC.InfinitePlace.localNorm v w) (DFunLike.coe (SIC.InfinitePlace.localNorm w u) x)) (DFunLike.coe (SIC.InfinitePlace.localNorm v u) x)
  t91 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v] (x : Units (NumberField.InfinitePlace.Completion w)), Eq (Units.val (DFunLike.coe (SIC.InfinitePlace.localNorm v w) x)) (DFunLike.coe (Algebra.norm (NumberField.InfinitePlace.Completion v)) (Units.val x))
  t92 : ∀ {K : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Field L] [inst_2 : Algebra K L] (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace L) [inst_3 : NumberField.InfinitePlace.LiesOver w v] {n : Nat}, Dvd.dvd (Module.finrank (NumberField.InfinitePlace.Completion v) (NumberField.InfinitePlace.Completion w)) n → ∀ (x : Units (NumberField.InfinitePlace.Completion v)), Membership.mem (MonoidHom.range (SIC.InfinitePlace.localNorm v w)) (HPow.hPow x n)
  t93 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : Algebra K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → ∀ {n : Nat} {ζ : H}, Eq (HPow.hPow ζ n) (1 : H) → Not (Membership.mem p (Nat.cast n)) → Eq (DFunLike.coe g ζ) (HPow.hPow ζ (DFunLike.coe Ideal.absNorm p))
  t94 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] {g g' : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → SIC.IsFrobeniusAt K H g' p Q → Eq (Ideal.ramificationIdx Q (NumberField.RingOfIntegers K)) (1 : Nat) → Eq g g'
  t95 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] [IsGalois K H] [IsMulCommutative (AlgEquiv K H H)] {g g' : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q Q' : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → SIC.IsFrobeniusAt K H g' p Q' → Eq (Ideal.ramificationIdx Q (NumberField.RingOfIntegers K)) (1 : Nat) → Eq g g'
  t96 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : NumberField H] [inst_4 : Algebra K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → ∀ (E : IntermediateField K H) [IsGalois K (Subtype fun (x : H) => Membership.mem E x)], Eq (Ideal.ramificationIdx (Ideal.under (NumberField.RingOfIntegers (Subtype fun (x : H) => Membership.mem E x)) Q) (NumberField.RingOfIntegers K)) (1 : Nat) → Exists fun (τ : AlgEquiv (Subtype fun (x : H) => Membership.mem E x) H H) => And (Eq (AlgEquiv.restrictScalars K τ) (HPow.hPow g (Ideal.inertiaDeg (Ideal.under (NumberField.RingOfIntegers (Subtype fun (x : H) => Membership.mem E x)) Q) (NumberField.RingOfIntegers K)))) (SIC.IsFrobeniusAt (Subtype fun (x : H) => Membership.mem E x) H τ (Ideal.under (NumberField.RingOfIntegers (Subtype fun (x : H) => Membership.mem E x)) Q) Q)
  t97 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → ∀ (E : IntermediateField K H), Membership.mem (IntermediateField.fixingSubgroup E) g → Eq (Ideal.inertiaDeg (Ideal.comap (Algebra.algebraMap (NumberField.RingOfIntegers (Subtype fun (x : H) => Membership.mem E x)) (NumberField.RingOfIntegers H)) Q) (NumberField.RingOfIntegers K)) (1 : Nat)
  t98 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : NumberField H] [inst_4 : Algebra K H] [inst_5 : IsGalois K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → IsArithFrobAt (NumberField.RingOfIntegers K) g Q
  t99 : ∀ {F : Type 0} {E : Type 0} {L : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Field L] [inst_3 : NumberField E] [inst_4 : Algebra F E] [inst_5 : Algebra E L] [inst_6 : Algebra F L] [inst_7 : IsScalarTower F E L] [inst_8 : Normal F E] (τ : AlgEquiv F L L) {g : AlgEquiv E L L} {p : Ideal (NumberField.RingOfIntegers E)} {Q : Ideal (NumberField.RingOfIntegers L)}, SIC.IsFrobeniusAt E L g p Q → SIC.IsFrobeniusAt E L (SIC.conjugateOver τ g) (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv (AlgEquiv.toRingEquiv (AlgEquiv.restrictNormal τ E))) p) (Ideal.map (NumberField.RingOfIntegers.mapRingEquiv (AlgEquiv.toRingEquiv τ)) Q)
  t100 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] [IsGalois K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → Eq (Ideal.ramificationIdx Q (NumberField.RingOfIntegers K)) (1 : Nat) → Eq (orderOf g) (Ideal.inertiaDeg Q (NumberField.RingOfIntegers K))
  t101 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : Algebra K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → ∀ (E : Type 0) [inst_4 : Field E] [inst_5 : Algebra K E] [inst_6 : Algebra E H] [inst_7 : IsScalarTower K E H] [inst_8 : Normal K E], SIC.IsFrobeniusAt K E (AlgEquiv.restrictNormal g E) p (Ideal.comap (Algebra.algebraMap (NumberField.RingOfIntegers E) (NumberField.RingOfIntegers H)) Q)
  t102 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : NumberField H] [inst_4 : Algebra K H] [IsGalois K H] (n : Nat) [Fact (Nat.Prime n)], (∀ (σ : AlgEquiv K H H), Eq (HPow.hPow σ n) (1 : AlgEquiv K H H)) → ∀ (E : IntermediateField K H) [IsGalois K (Subtype fun (x : H) => Membership.mem E x)] {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)} [Ideal.LiesOver Q p] {g : AlgEquiv (Subtype fun (x : H) => Membership.mem E x) H H}, SIC.IsFrobeniusAt (Subtype fun (x : H) => Membership.mem E x) H g (Ideal.under (NumberField.RingOfIntegers (Subtype fun (x : H) => Membership.mem E x)) Q) Q → Eq (Ideal.ramificationIdx Q (NumberField.RingOfIntegers K)) (1 : Nat) → Ne g (1 : AlgEquiv (Subtype fun (x : H) => Membership.mem E x) H H) → SIC.IsFrobeniusAt K H (AlgEquiv.restrictScalars K g) p Q
  t103 : ∀ {K : Type 0} {H : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : Field H] [inst_3 : Algebra K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → ∀ (x : NumberField.RingOfIntegers H), Membership.mem Q (HSub.hSub (DFunLike.coe (NumberField.RingOfIntegers.mapRingEquiv (AlgEquiv.toRingEquiv g)) x) (HPow.hPow x (DFunLike.coe Ideal.absNorm p)))
  t104 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] [IsGalois K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)}, SIC.IsFrobeniusAt K H g p Q → Eq (Ideal.ramificationIdx Q (NumberField.RingOfIntegers K)) (1 : Nat) → Eq (Subgroup.zpowers g) (MulAction.stabilizer (AlgEquiv K H H) Q)
  t105 : ∀ {K : Type 0} [inst : Field K] {f : RingHom K Real} {β : K}, Irrational (DFunLike.coe f β) → ∀ {R M M' : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int} {j η γ : K}, SIC.IsPairMap R β j γ → SIC.IsPairMap M β η β → SIC.IsPairMap M' γ η γ → Eq (HMul.hMul M' R) (HMul.hMul R M)
  t106 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] (F : SIC.RealQuadraticFieldData K) {τ τ' j : K} {M : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int}, SIC.IsPairMap M τ j τ' → Eq (HMul.hMul (Int.cast (Matrix.det M)) (HSub.hSub (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) τ))) (HMul.hMul (HMul.hMul (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) j) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) j)) (HSub.hSub (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ') (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) τ')))
  t107 : ∀ {K : Type 0} [inst : Field K] {M M' : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int} {β η γ η' δ : K}, SIC.IsPairMap M β η γ → SIC.IsPairMap M' γ η' δ → SIC.IsPairMap (HMul.hMul M' M) β (HMul.hMul η' η) δ
  t108 : ∀ {K : Type 0} [inst : Field K] (β : K), SIC.IsPairMap (1 : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int) β (1 : K) β
  t109 : ∀ {K : Type 0} {F : Type 0} {E : Type 0} {ι : Type 0} [inst : Field K] [inst_1 : Field F] [inst_2 : Field E] [inst_3 : Algebra K F] [inst_4 : Algebra K E] [inst_5 : MulAction (AlgEquiv K E E) ι] {C : ι → Type 0} [inst_6 : (i : ι) → Field (C i)] [inst_7 : (i : ι) → Algebra K (C i)] [inst_8 : (i : ι) → Algebra F (C i)] [inst_9 : (i : ι) → Algebra E (C i)] [inst_10 : ∀ (i : ι), IsScalarTower K F (C i)] [inst_11 : ∀ (i : ι), IsScalarTower K E (C i)] (A : SIC.PermutedAlgebraFamily K F E ι C) [FiniteDimensional K E] [IsGalois K E] [inst_14 : Fintype ι], (∀ (i j : ι), Exists fun (σ : AlgEquiv K E E) => Eq (HSMul.hSMul σ i) j) → Eq (Finset.sum Finset.univ fun (i : ι) => Module.finrank F (C i)) (Module.finrank K E) → ∀ (i : ι), Dvd.dvd (Module.finrank F (C i)) (Module.finrank K E)
  t110 : ∀ {K : Type 0} {F : Type 0} {E : Type 0} {ι : Type 0} [inst : Field K] [inst_1 : Field F] [inst_2 : Field E] [inst_3 : Algebra K F] [inst_4 : Algebra K E] [inst_5 : MulAction (AlgEquiv K E E) ι] {C : ι → Type 0} [inst_6 : (i : ι) → Field (C i)] [inst_7 : (i : ι) → Algebra K (C i)] [inst_8 : (i : ι) → Algebra F (C i)] [inst_9 : (i : ι) → Algebra E (C i)] [inst_10 : ∀ (i : ι), IsScalarTower K F (C i)] [inst_11 : ∀ (i : ι), IsScalarTower K E (C i)] (A : SIC.PermutedAlgebraFamily K F E ι C) [FiniteDimensional K E] [IsGalois K E] [inst_14 : Fintype ι] [∀ (i : ι), FiniteDimensional F (C i)], (∀ (i j : ι), Exists fun (σ : AlgEquiv K E E) => Eq (HSMul.hSMul σ i) j) → Eq (Finset.sum Finset.univ fun (i : ι) => Module.finrank F (C i)) (Module.finrank K E) → ∀ (i j : ι) [inst_16 : Fintype (Subtype fun (σ : AlgEquiv K E E) => Eq (HSMul.hSMul σ i) j)] (y : C i), Eq (Finset.prod Finset.univ fun (σ : Subtype fun (σ : AlgEquiv K E E) => Eq (HSMul.hSMul σ i) j) => DFunLike.coe (SIC.PermutedAlgebraFamily.map A (Subtype.val σ) i j (Subtype.property σ)) y) (DFunLike.coe (Algebra.algebraMap F (C j)) (DFunLike.coe (Algebra.norm F) y))
  t111 : ∀ {K : Type 0} {F : Type 0} {E : Type 0} {ι : Type 0} [inst : Field K] [inst_1 : Field F] [inst_2 : Field E] [inst_3 : Algebra K F] [inst_4 : Algebra K E] [inst_5 : MulAction (AlgEquiv K E E) ι] {C : ι → Type 0} [inst_6 : (i : ι) → Field (C i)] [inst_7 : (i : ι) → Algebra K (C i)] [inst_8 : (i : ι) → Algebra F (C i)] [inst_9 : (i : ι) → Algebra E (C i)] [inst_10 : ∀ (i : ι), IsScalarTower K F (C i)] [inst_11 : ∀ (i : ι), IsScalarTower K E (C i)] (A : SIC.PermutedAlgebraFamily K F E ι C) [inst_12 : FiniteDimensional K E] [inst_13 : IsGalois K E] [inst_14 : Fintype ι] [inst_15 : ∀ (i : ι), FiniteDimensional F (C i)] (htrans : ∀ (i j : ι), Exists fun (σ : AlgEquiv K E E) => Eq (HSMul.hSMul σ i) j) (hsum : Eq (Finset.sum Finset.univ fun (i : ι) => Module.finrank F (C i)) (Module.finrank K E)) (i : ι), Eq (SIC.Representation.PermutedFamily.fiber (SIC.PermutedAlgebraFamily.toPermutedFamily A) i) (MonoidHom.comp (Representation.ofMulDistribMulAction (AlgEquiv F (C i) (C i)) (Units (C i))) (MulEquiv.toMonoidHom (SIC.PermutedAlgebraFamily.decompositionEquiv A htrans hsum i)))
  t112 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) (x : Subtype fun (x : K) => Membership.mem (SIC.PseudolatticeBasis.torsionLattice B ε) x), Eq (Subtype.val (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h) x)) (SIC.PseudolatticeBasis.IsPeriod.residue h (Subtype.val x))
  t113 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) [inst_3 : NeZero (SIC.finiteDilogOrder (SIC.PseudolatticeBasis.IsPeriod.matrix h))], SIC.FiniteDilogFiveTerm (SIC.PseudolatticeBasis.IsPeriod.matrix h) (SIC.PseudolatticeBasis.beta B)
  t114 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {B' : SIC.PseudolatticeBasis F} (h' : SIC.PseudolatticeBasis.IsPeriod B' ε), Eq (SIC.finiteDilogOrder (SIC.PseudolatticeBasis.IsPeriod.matrix h)) (SIC.finiteDilogOrder (SIC.PseudolatticeBasis.IsPeriod.matrix h'))
  t115 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {B' : SIC.PseudolatticeBasis F} (h' : SIC.PseudolatticeBasis.IsPeriod B' ε) (hle : LE.le (SIC.PseudolatticeBasis.submodule B) (SIC.PseudolatticeBasis.submodule B')) (x : Subtype fun (x : K) => Membership.mem (SIC.PseudolatticeBasis.torsionLattice B ε) x), Eq (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.inclusionHom h h' hle) (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h) x)) (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h') (DFunLike.coe (Submodule.inclusion (SIC.PseudolatticeBasis.torsionLattice_mono hle)) x))
  t116 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {B' : SIC.PseudolatticeBasis F} (h' : SIC.PseudolatticeBasis.IsPeriod B' ε) (hle : LE.le (SIC.PseudolatticeBasis.submodule B) (SIC.PseudolatticeBasis.submodule B')) (Ψ : AddChar K Complex) (hΨ' : ∀ (x : K), Membership.mem (SIC.PseudolatticeBasis.submodule B') x → Eq (DFunLike.coe Ψ x) (1 : Complex)), Eq (AddChar.compAddMonoidHom (SIC.PseudolatticeBasis.IsPeriod.inducedChar h' Ψ hΨ') (SIC.PseudolatticeBasis.IsPeriod.inclusionHom h h' hle)) (SIC.PseudolatticeBasis.IsPeriod.inducedChar h Ψ fun (x : K) (hx : Membership.mem (SIC.PseudolatticeBasis.submodule B) x) => hΨ' x (hle hx))
  t117 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) (Ψ : AddChar K Complex) (hΨ : ∀ (x : K), Membership.mem (SIC.PseudolatticeBasis.submodule B) x → Eq (DFunLike.coe Ψ x) (1 : Complex)) (x : Subtype fun (x : K) => Membership.mem (SIC.PseudolatticeBasis.torsionLattice B ε) x), Eq (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.inducedChar h Ψ hΨ) (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h) x)) (DFunLike.coe Ψ (Subtype.val x))
  t118 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, SIC.IsPairMap (Subtype.val M) (SIC.PseudolatticeBasis.tau B) ε (SIC.PseudolatticeBasis.tau B) → Eq M (SIC.PseudolatticeBasis.IsPeriod.matrix h)
  t119 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K}, SIC.PseudolatticeBasis.IsPeriod B ε → ∀ {B' : SIC.PseudolatticeBasis F}, (∀ (y : K), Membership.mem (SIC.PseudolatticeBasis.submodule B') y → Membership.mem (SIC.PseudolatticeBasis.submodule B') (HMul.hMul ε y)) → SIC.PseudolatticeBasis.IsPeriod B' ε
  t120 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K}, SIC.PseudolatticeBasis.IsPeriod B ε → ∀ {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → ∀ (n : Nat), Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub (HPow.hPow ε n) (1 : K)) x)
  t121 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) (x : Subtype fun (x : K) => Membership.mem (SIC.PseudolatticeBasis.torsionLattice B ε) x) (n : Nat), Iff (Eq (HSMul.hSMul n (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h) x)) (0 : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder (SIC.PseudolatticeBasis.IsPeriod.matrix h))) => Membership.mem (SIC.finiteDilogGroup (SIC.PseudolatticeBasis.IsPeriod.matrix h)) x)) (Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (Nat.cast n) (Subtype.val x)))
  t122 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x y : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) y) → Iff (Eq (SIC.PseudolatticeBasis.IsPeriod.residue h x) (SIC.PseudolatticeBasis.IsPeriod.residue h y)) (Membership.mem (SIC.PseudolatticeBasis.submodule B) (HSub.hSub x y))
  t123 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K}, SIC.PseudolatticeBasis.IsPeriod B ε → ∀ (c : K) (hc : SIC.RealQuadraticFieldData.IsTotallyPositive F c), SIC.PseudolatticeBasis.IsPeriod (SIC.PseudolatticeBasis.smul B c hc) ε
  t124 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {B₀ : SIC.PseudolatticeBasis F} (h₀ : SIC.PseudolatticeBasis.IsPeriod B₀ ε) {α : K} (hα : Ne α (0 : K)) (hI : ∀ (y : K), Iff (Membership.mem (SIC.PseudolatticeBasis.submodule B) y) (Exists fun (z : K) => And (Membership.mem (SIC.PseudolatticeBasis.submodule B₀) z) (Eq y (HMul.hMul α z)))) (x : Subtype fun (x : K) => Membership.mem (SIC.PseudolatticeBasis.torsionLattice B₀ ε) x), Eq (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.smulEquiv h h₀ hα hI) (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h₀) x)) (DFunLike.coe (SIC.PseudolatticeBasis.IsPeriod.residueHom h) ⟨HMul.hMul α (Subtype.val x), SIC.PseudolatticeBasis.mul_mem_torsionLattice hI (Subtype.property x)⟩)
  t125 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε), Eq (HPow.hPow (HSub.hSub ε (1 : K)) (2 : Nat)) (HMul.hMul (Nat.cast (SIC.finiteDilogOrder (SIC.PseudolatticeBasis.IsPeriod.matrix h))) ε)
  t126 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} (B : SIC.PseudolatticeBasis F) (x : K), Eq (SIC.PseudolatticeBasis.characteristic B (Neg.neg x)) (Neg.neg (SIC.PseudolatticeBasis.characteristic B x))
  t127 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} (B : SIC.PseudolatticeBasis F), Eq (SIC.PseudolatticeBasis.characteristic B (0 : K)) (0 : Fin (2 : Nat) → Rat)
  t128 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {c : K} (hc : SIC.RealQuadraticFieldData.IsTotallyPositive F c) (y : K), Iff (Membership.mem (SIC.PseudolatticeBasis.submodule (SIC.PseudolatticeBasis.smul B c hc)) y) (Exists fun (x : K) => And (Membership.mem (SIC.PseudolatticeBasis.submodule B) x) (Eq y (HMul.hMul c x)))
  t129 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] (F : SIC.RealQuadraticFieldData K) {β : K}, Ne (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) β) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) β) → Exists fun (R : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) => And (LT.lt (1 : Real) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) (SIC.flt (Subtype.val R) β))) (And (Membership.mem (Set.Ioo (0 : Real) (1 : Real)) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) (SIC.flt (Subtype.val R) β))) (LT.lt (0 : Real) (SIC.fltDenominator (Subtype.val R) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) β))))
  t130 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {n : Nat}, Iff (Nat.Coprime (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal v)) n) (Not (Membership.mem (IsDedekindDomain.HeightOneSpectrum.asIdeal v) (Nat.cast n)))
  t131 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : Algebra K H] (P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → Prop), Subgroup.Normal (Subgroup.closure (Set.ofPred fun (g : AlgEquiv K H H) => Exists fun (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers H)) => And (P (SIC.FinitePlace.below (K := K) w)) (SIC.IsFrobeniusAt K H g (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w)) (IsDedekindDomain.HeightOneSpectrum.asIdeal w))))
  t132 : ∀ {F : Type 0} {E : Type 0} {L : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Field L] [inst_3 : Algebra F E] [inst_4 : Algebra E L] [inst_5 : Algebra F L] [inst_6 : IsScalarTower F E L] [inst_7 : Normal F E] (τ : AlgEquiv F L L) (g : AlgEquiv E L L), Eq (AlgEquiv.restrictScalars F (SIC.conjugateOver τ g)) (HMul.hMul (HMul.hMul τ (AlgEquiv.restrictScalars F g)) (Inv.inv τ))
  t133 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {τ : K}, Ne (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) τ) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ) → ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int}, Eq (SIC.flt (Subtype.val A) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ)) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ) → LT.lt (1 : Real) (SIC.fltDenominator (Subtype.val A) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) τ)) → ∀ (n : Nat), Eq (SIC.etaMultiplier (HPow.hPow A n)) (HPow.hPow (SIC.etaMultiplier A) n)
  t134 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {L : Type 0} [inst_2 : Field L] [NumberField L] [inst_4 : Algebra K L] [IsAbelianGalois K L] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) {b : AlgEquiv K L L}, Eq (HPow.hPow b (2 : Nat)) (1 : AlgEquiv K L L) → Exists fun (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) => And (Not (Membership.mem S (SIC.FinitePlace.below (K := K) w))) (And (Nat.Prime (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w)))) (SIC.IsFrobeniusAt K L b (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w)) (IsDedekindDomain.HeightOneSpectrum.asIdeal w)))
  t135 : ∀ {K : Type 0} {A : Type 0} {L : Type 0} [inst : Field K] [inst_1 : Ring A] [inst_2 : Algebra K A] [Nontrivial A] [inst_4 : Ring L] [inst_5 : Algebra K L] [Nontrivial L] {c : A} {a : L}, Eq (TensorProduct.tmul K c (1 : L)) (TensorProduct.tmul K (1 : A) a) → Exists fun (k : K) => And (Eq a (DFunLike.coe (Algebra.algebraMap K L) k)) (Eq c (DFunLike.coe (Algebra.algebraMap K A) k))
  t136 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (m : Ideal (NumberField.RingOfIntegers K)), Ne m Bot.bot → ∀ (a : Units K), (∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)), LE.le m (IsDedekindDomain.HeightOneSpectrum.asIdeal v) → LE.le (DFunLike.coe (IsDedekindDomain.HeightOneSpectrum.valuation K v) (Units.val a)) (1 : WithZero (Multiplicative Int))) → Exists fun (α : NumberField.RingOfIntegers K) => Exists fun (β : NumberField.RingOfIntegers K) => And (Ne β (0 : NumberField.RingOfIntegers K)) (And (Eq (HMul.hMul (Units.val a) (NumberField.RingOfIntegers.val β)) (NumberField.RingOfIntegers.val α)) (IsCoprime (Ideal.span (Singleton.singleton β)) m))
  t137 : ∀ {R : Type 0} [inst : CommRing R] [inst_1 : IsDedekindDomain R] {I J M : Ideal R} (hI : Ne I Bot.bot) (hJ : Ne J Bot.bot), IsCoprime I M → IsCoprime J M → Eq (DFunLike.coe ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩) (DFunLike.coe ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) → Exists fun (a : R) => Exists fun (b : R) => And (Ne a (0 : R)) (And (Ne b (0 : R)) (And (IsCoprime (Ideal.span (Singleton.singleton a)) M) (And (IsCoprime (Ideal.span (Singleton.singleton b)) M) (Eq (HMul.hMul (Ideal.span (Singleton.singleton a)) I) (HMul.hMul (Ideal.span (Singleton.singleton b)) J)))))
  t138 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [NumberField H] [inst_4 : Algebra K H] [IsGalois K H] (p : Ideal (NumberField.RingOfIntegers K)) (Q : Ideal (NumberField.RingOfIntegers H)) [Ideal.IsPrime Q] [Ideal.LiesOver Q p], Ne p Bot.bot → Exists fun (g : AlgEquiv K H H) => SIC.IsFrobeniusAt K H g p Q
  t139 : ∀ {R : Type 0} [inst : CommRing R] {m : Ideal R} {a : R}, IsCoprime (Ideal.span (Singleton.singleton a)) m → Exists fun (c : R) => Membership.mem m (HSub.hSub (HMul.hMul a c) (1 : R))
  t140 : ∀ {K : Type 0} [inst : Field K] {τ τ' b b' : K}, Ne b (0 : K) → Membership.mem (Submodule.span Int (Insert.insert (HMul.hMul b τ) (Singleton.singleton b))) (HMul.hMul b' τ') → Membership.mem (Submodule.span Int (Insert.insert (HMul.hMul b τ) (Singleton.singleton b))) b' → Exists fun (M : Matrix (Fin (2 : Nat)) (Fin (2 : Nat)) Int) => SIC.IsPairMap M τ (HDiv.hDiv b' b) τ'
  t141 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) {UI : (w : NumberField.InfinitePlace K) → Set (Units (NumberField.InfinitePlace.Completion w))} {UF : (v : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) => Membership.mem S x) → Set (Units (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (Subtype.val v)))}, (∀ (w : NumberField.InfinitePlace K), IsOpen (UI w)) → (∀ (v : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) => Membership.mem S x), IsOpen (UF v)) → (∀ (w : NumberField.InfinitePlace K), Set.Nonempty (UI w)) → (∀ (v : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) => Membership.mem S x), Set.Nonempty (UF v)) → Exists fun (a : Units K) => And (∀ (w : NumberField.InfinitePlace K), Membership.mem (UI w) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (NumberField.InfinitePlace.Completion w)))) a)) (∀ (v : Subtype fun (x : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) => Membership.mem S x), Membership.mem (UF v) (DFunLike.coe (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K (Subtype.val v))))) a))
  t142 : ∀ {R : Type 0} [inst : CommRing R] [IsDedekindDomain R] {c : R}, Ne c (0 : R) → Set.Finite (Set.ofPred fun (P : IsDedekindDomain.HeightOneSpectrum R) => Membership.mem (IsDedekindDomain.HeightOneSpectrum.asIdeal P) c)
  t143 : ∀ {R : Type 0} [inst : CommRing R] [IsDedekindDomain R] (m : Ideal R) (P : Ideal R → Prop), P Top.top → (∀ (J Q : Ideal R), Ne Q Bot.bot → Ideal.IsPrime Q → IsCoprime Q m → Ne J Bot.bot → IsCoprime J m → P J → P (HMul.hMul Q J)) → ∀ (I : Ideal R), Ne I Bot.bot → IsCoprime I m → P I
  t144 : ∀ {R : Type 0} [inst : CommRing R] (P : Ideal R) [Ideal.IsMaximal P] {c : R}, Not (Membership.mem P c) → IsCoprime P (Ideal.span (Singleton.singleton c))
  t145 : ∀ {R : Type 0} [inst : CommRing R] {m : Ideal R} {γ₀ γ : R}, IsCoprime (Ideal.span (Singleton.singleton γ₀)) m → Membership.mem m (HSub.hSub γ γ₀) → IsCoprime (Ideal.span (Singleton.singleton γ)) m
  t146 : ∀ {R : Type 0} [inst : CommRing R] {m : Ideal R}, IsCoprime (Ideal.span (Singleton.singleton (1 : R))) m
  t147 : ∀ {R : Type 0} [inst : CommRing R] {m : Ideal R}, IsCoprime Top.top m
  t148 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {H : Type 0} [inst_2 : Field H] [inst_3 : NumberField H] [inst_4 : Algebra K H] [inst_5 : IsGalois K H] {g : AlgEquiv K H H} {p : Ideal (NumberField.RingOfIntegers K)} {Q : Ideal (NumberField.RingOfIntegers H)} [Ideal.IsPrime Q] [Ideal.LiesOver Q p], Iff (SIC.IsFrobeniusAt K H g p Q) (IsArithFrobAt (NumberField.RingOfIntegers K) g Q)
  t149 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {L : Type 0} [inst_2 : Field L] [inst_3 : NumberField L] [inst_4 : Algebra K L] (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Nat.Prime (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal w)) → SIC.IsFrobeniusAt K L (1 : AlgEquiv K L L) (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w)) (IsDedekindDomain.HeightOneSpectrum.asIdeal w)
  t150 : ∀ {F : Type 0} {E : Type 0} {H : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [inst_4 : Group H] (φ : MonoidHom H (AlgEquiv F E E)), Function.Injective (DFunLike.coe φ) → Eq (Nat.card H) (Module.finrank F E) → IsGalois F E
  t151 : ∀ (d : SIC.RankOneDimension), SIC.IsPrincipalRealShift d (1 : Int)
  t152 : ∀ {F : Type 0} {E : Type 0} {H : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [inst_4 : Group H] [IsGalois F E] (φ : MonoidHom H (AlgEquiv F E E)), Function.Surjective (DFunLike.coe φ) → ∀ (x : E), Iff (Membership.mem (RingHom.range (Algebra.algebraMap F E)) x) (∀ (h : H), Eq (DFunLike.coe (DFunLike.coe φ h) x) x)
  t153 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] {L : Type 0} [inst_2 : Field L] [NumberField L] [inst_4 : Algebra K L] [IsGalois K L] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))) (z : NumberField.RingOfIntegers L), (∀ (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), Not (Membership.mem S (SIC.FinitePlace.below (K := K) w)) → Nat.Prime (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w))) → Membership.mem (IsDedekindDomain.HeightOneSpectrum.asIdeal w) (HSub.hSub (HPow.hPow z (DFunLike.coe Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (SIC.FinitePlace.below (K := K) w)))) z)) → Membership.mem (RingHom.range (Algebra.algebraMap K L)) (NumberField.RingOfIntegers.val z)
  t154 : ∀ {F : Type 0} {E : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] (x : Units E), Iff (Membership.mem (MonoidHom.range (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap F E)))) x) (Membership.mem (RingHom.range (Algebra.algebraMap F E)) (Units.val x))
  t155 : ∀ {K : Type 0} [inst : Field K] (M : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int) {β : K}, Ne (SIC.fltDenominator (Subtype.val M) β) (0 : K) → ∀ (x : K), Iff (Membership.mem (Submodule.span Int (Insert.insert (SIC.flt (Subtype.val M) β) (Singleton.singleton (1 : K)))) x) (Membership.mem (Submodule.span Int (Insert.insert β (Singleton.singleton (1 : K)))) (HMul.hMul (SIC.fltDenominator (Subtype.val M) β) x))
  t156 : ∀ {G : Type 0} {X : Type 0} {ι : Type 0} {M : Type 0} [inst : Group G] [inst_1 : Fintype G] [inst_2 : MulAction G X] [inst_3 : Fintype ι] [inst_4 : CommMonoid M] (p : ι → X), Function.Injective p → ∀ {x : X}, (∀ (σ : G), Exists fun (i : ι) => Eq (HSMul.hSMul σ (p i)) x) → ∀ [inst_5 : (i : ι) → Fintype (Subtype fun (σ : G) => Eq (HSMul.hSMul σ (p i)) x)] (f : G → M), Eq (Finset.prod Finset.univ fun (σ : G) => f σ) (Finset.prod Finset.univ fun (i : ι) => Finset.prod Finset.univ fun (σ : Subtype fun (σ : G) => Eq (HSMul.hSMul σ (p i)) x) => f (Subtype.val σ))
  t157 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x y : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Membership.mem (SIC.PseudolatticeBasis.submodule B) (HSub.hSub x y) → Eq (SIC.pseudolatticeDilog h y) (SIC.pseudolatticeDilog h x)
  t158 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B B' : SIC.PseudolatticeBasis F}, Eq (SIC.PseudolatticeBasis.submodule B) (SIC.PseudolatticeBasis.submodule B') → ∀ {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) (h' : SIC.PseudolatticeBasis.IsPeriod B' ε) (x : K), Eq (SIC.pseudolatticeDilog h' x) (SIC.pseudolatticeDilog h x)
  t159 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Eq (DFunLike.coe (starRingEnd Complex) (SIC.pseudolatticeDilog h x)) (HMul.hMul (SIC.pseudolatticeGaussian h x) (SIC.pseudolatticeDilog h x))
  t160 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Eq (SIC.pseudolatticeDilog h x) (SIC.finiteDilogE (SIC.PseudolatticeBasis.IsPeriod.matrix h) (SIC.PseudolatticeBasis.beta B) (SIC.PseudolatticeBasis.IsPeriod.residue h x))
  t161 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Not (Membership.mem (SIC.PseudolatticeBasis.submodule B) x) → Eq (HMul.hMul (SIC.pseudolatticeDilog h x) (SIC.pseudolatticeDilog h (Neg.neg x))) (Inv.inv (SIC.pseudolatticeGaussian h x))
  t162 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Ne (SIC.pseudolatticeDilog h x) (0 : Complex)
  t163 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) x → Eq (SIC.pseudolatticeDilog h x) (Complex.ofReal (Real.sqrt (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) ε)))
  t164 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {c : K} (hc : SIC.RealQuadraticFieldData.IsTotallyPositive F c) (x : K), Eq (SIC.pseudolatticeDilog (SIC.PseudolatticeBasis.IsPeriod.smul h c hc) (HMul.hMul c x)) (SIC.pseudolatticeDilog h x)
  t165 : ∀ {K : Type 0} [inst : Field K] [inst_1 : NumberField K] [inst_2 : NumberField.IsTotallyReal K] {F : SIC.RealQuadraticFieldData K} {B : SIC.PseudolatticeBasis F} {ε : K} (h : SIC.PseudolatticeBasis.IsPeriod B ε) {α : K}, LT.lt (0 : Real) (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.place F)) α) → LT.lt (DFunLike.coe (SIC.realEmbeddingAt K (SIC.RealQuadraticFieldData.otherPlace F)) α) (0 : Real) → ∀ {B' : SIC.PseudolatticeBasis F}, (∀ (y : K), Iff (Membership.mem (SIC.PseudolatticeBasis.submodule B') y) (Exists fun (z : K) => And (Membership.mem (SIC.PseudolatticeBasis.submodule B) z) (Eq y (HMul.hMul α z)))) → ∀ (h' : SIC.PseudolatticeBasis.IsPeriod B' ε) {x : K}, Membership.mem (SIC.PseudolatticeBasis.submodule B) (HMul.hMul (HSub.hSub ε (1 : K)) x) → Not (Membership.mem (SIC.PseudolatticeBasis.submodule B) x) → Eq (SIC.pseudolatticeDilog h' (HMul.hMul α x)) (Inv.inv (SIC.pseudolatticeDilog h x))
  t166 : ∀ {R : Type 0} {S : Type 0} {T : Type 0} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : CommRing T] [inst_3 : Algebra R S] [inst_4 : Algebra R T] [inst_5 : Algebra S T] [IsScalarTower R S T] (q : Ideal S) (r : Ideal T) [Ideal.LiesOver r q] [Module.Flat S T], Eq (Ideal.ramificationIdx r R) (1 : Nat) → Eq (Ideal.ramificationIdx r S) (1 : Nat)
  t167 : ∀ {R : Type 0} {S : Type 0} {T : Type 0} [inst : CommRing R] [inst_1 : CommRing S] [inst_2 : CommRing T] [inst_3 : Algebra R S] [inst_4 : Algebra R T] [inst_5 : Algebra S T] [IsScalarTower R S T] (q : Ideal S) (r : Ideal T) [Ideal.LiesOver r q] [Module.Flat S T], Eq (Ideal.ramificationIdx r R) (1 : Nat) → Eq (Ideal.ramificationIdx q R) (1 : Nat)
  t168 : ∀ {K : Type 0} [inst : Field K] [NumberField K] {L : Type 0} [inst_2 : Field L] [NumberField L] [inst_4 : Algebra K L] [IsGalois K L] {p : Ideal (NumberField.RingOfIntegers K)}, Ne p Bot.bot → ∀ (𝔓 : Ideal (NumberField.RingOfIntegers L)) [Ideal.IsPrime 𝔓] [Ideal.LiesOver 𝔓 p], Eq (Ideal.inertia (AlgEquiv K L L) 𝔓) Bot.bot → Eq (Ideal.ramificationIdx 𝔓 (NumberField.RingOfIntegers K)) (1 : Nat)
  t169 : ∀ {F : Type 0} {E : Type 0} [inst : Field F] [inst_1 : Field E] [inst_2 : Algebra F E] [FiniteDimensional F E] [IsGalois F E], Eq (MonoidHom.range (Units.map (MonoidHomClass.toMonoidHom (Algebra.algebraMap F E)))) (FixedPoints.subgroup (AlgEquiv F E E) (Units E))
  t170 : ∀ {K : Type 0} [inst : Field K] (u v : K), Eq (Submodule.span Int (Insert.insert (Neg.neg u) (Singleton.singleton v))) (Submodule.span Int (Insert.insert u (Singleton.singleton v)))
  t171 : ∀ (d : Nat), LT.lt (3 : Nat) d → ∀ [NeZero (SIC.principalDilogOrder d)] {x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) => Membership.mem (SIC.principalDilogGroup d) x}, Ne x (0 : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) => Membership.mem (SIC.principalDilogGroup d) x) → Eq (SIC.principalDilogEMinus d (Subtype.val x)) (SIC.principalDilogE d (Subtype.val x))
  t172 : ∀ (d : Nat) (hd : LT.lt (3 : Nat) d) [inst : NeZero (SIC.principalDilogOrder d)], Eq (HPow.hPow (SIC.principalDilogE d (Subtype.val (0 : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) => Membership.mem (SIC.principalDilogGroup d) x))) (2 : Nat)) (HAdd.hAdd (HMul.hMul (SIC.MetricGroup.sqrtCard (SIC.principalDilogMetricGroup d hd)) (SIC.principalDilogE d (0 : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)))) (1 : Complex))
  t173 : ∀ (d : Nat) (hd : LT.lt (3 : Nat) d) [inst : NeZero (SIC.principalDilogOrder d)] (x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.principalDilogOrder d)) => Membership.mem (SIC.principalDilogGroup d) x), Eq (HMul.hMul (SIC.principalDilogE d (Subtype.val x)) (SIC.principalDilogEMinus d (Neg.neg (Subtype.val x)))) (Inv.inv (SIC.MetricGroup.gaussian (SIC.principalDilogMetricGroup d hd) x))
  t174 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real}, SIC.IsAttractiveFixedPoint A τ → ∀ [NeZero (SIC.finiteDilogOrder A)] {x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x}, Ne x (0 : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x) → Eq (SIC.finiteDilogEMinus A τ (Subtype.val x)) (SIC.finiteDilogE A τ (Subtype.val x))
  t175 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real} (h : SIC.IsAttractiveFixedPoint A τ) [inst : NeZero (SIC.finiteDilogOrder A)] (x : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x), Eq (HMul.hMul (SIC.finiteDilogE A τ (Subtype.val x)) (SIC.finiteDilogEMinus A τ (Neg.neg (Subtype.val x)))) (Inv.inv (SIC.MetricGroup.gaussian (SIC.fixedMetricGroup A (SIC.finiteDilogOrder A) (SIC.det_sub_one_eq_neg_finiteDilogOrder h)) x))
  t176 : ∀ {A : Matrix.SpecialLinearGroup (Fin (2 : Nat)) Int} {τ : Real} (h : SIC.IsAttractiveFixedPoint A τ) [inst : NeZero (SIC.finiteDilogOrder A)], Eq (HPow.hPow (SIC.finiteDilogE A τ (Subtype.val (0 : Subtype fun (x : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)) => Membership.mem (SIC.finiteDilogGroup A) x))) (2 : Nat)) (HAdd.hAdd (HMul.hMul (SIC.MetricGroup.sqrtCard (SIC.fixedMetricGroup A (SIC.finiteDilogOrder A) (SIC.det_sub_one_eq_neg_finiteDilogOrder h))) (SIC.finiteDilogE A τ (0 : Fin (2 : Nat) → ZMod (SIC.finiteDilogOrder A)))) (1 : Complex))
end

section
namespace OMA.R_wp_zauner_s_conjecture_R2_H2_R1_H2_R1
def H1 : Prop := ZaunerCut0
def H2 : Prop := ZaunerCut0 → ZaunerCut1
def H3 : Prop := ZaunerCut0 → ZaunerCut1 → WZ_SM1.m1 → WZ_SM0.m0 → ∀ d : ℕ, 2 ≤ d → ∀ [NeZero d], ∃ φ : ZMod d → ℂ, OMA.S_wp_zauner_s_conjecture.herm d φ φ = 1 ∧ ∀ a b : ZMod d × ZMod d, a ≠ b → ‖OMA.S_wp_zauner_s_conjecture.herm d (OMA.S_wp_zauner_s_conjecture.displace d a.1 a.2 φ) (OMA.S_wp_zauner_s_conjecture.displace d b.1 b.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)
theorem main : H1 → H2 → H3 → OMA.R_wp_zauner_s_conjecture_R2_H2_R1.H2 :=
  fun h1 h2 h3 => h3 h1 (h2 h1)
end OMA.R_wp_zauner_s_conjecture_R2_H2_R1_H2_R1
end
