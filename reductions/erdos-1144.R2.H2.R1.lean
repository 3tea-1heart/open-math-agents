import OMAReductions.R_erdos_1144_R2
/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom; @laurilehtinen (Lean 4.33.1 2-round skeleton split)
-/

-- === SRC: erdos-1144.R2.H2.R1.lean ===
section -- Erdos.Problem520.External.PNT.MediumPNT
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev
namespace Chebyshev
end Chebyshev
public noncomputable abbrev ChebyshevPsi (x:ℝ):ℝ :=
  Chebyshev.psi x
public noncomputable abbrev SmoothedChebyshevIntegrand
    (SmoothingF:ℝ -> ℝ) (ε:ℝ) (X:ℝ):ℂ -> ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    mellin (fun x ↦ (Smooth1 SmoothingF ε x:ℂ)) s*(X:ℂ) ^ s
public noncomputable def SmoothedChebyshev (SmoothingF:ℝ -> ℝ) (ε:ℝ) (X:ℝ):ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1:ℝ)+(Real.log X)⁻¹)
open ComplexConjugate
open MeasureTheory
public noncomputable def I₁ (SmoothingF:ℝ -> ℝ) (ε X T:ℝ):ℂ :=
  (1 / (2*π*I))*(I*(∫ t:ℝ in Iic (-T),
      SmoothedChebyshevIntegrand SmoothingF ε X ((1+(Real.log X)⁻¹)+t*I)))
public noncomputable def I₂ (SmoothingF:ℝ -> ℝ) (ε T X σ₁:ℝ):ℂ :=
  (1 / (2*π*I))*((∫ σ in σ₁..(1+(Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - T*I)))
public noncomputable def I₃₇ (SmoothingF:ℝ -> ℝ) (ε T X σ₁:ℝ):ℂ :=
  (1 / (2*π*I))*(I*(∫ t in (-T)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁+t*I)))
public noncomputable def I₈ (SmoothingF:ℝ -> ℝ) (ε T X σ₁:ℝ):ℂ :=
  (1 / (2*π*I))*((∫ σ in σ₁..(1+(Real.log X)⁻¹),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ+T*I)))
public noncomputable def I₉ (SmoothingF:ℝ -> ℝ) (ε X T:ℝ):ℂ :=
  (1 / (2*π*I))*(I*(∫ t:ℝ in Ici T,
      SmoothedChebyshevIntegrand SmoothingF ε X ((1+(Real.log X)⁻¹)+t*I)))
public noncomputable def I₃ (SmoothingF:ℝ -> ℝ) (ε T X σ₁:ℝ):ℂ :=
  (1 / (2*π*I))*(I*(∫ t in (-T)..(-3),
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁+t*I)))
public noncomputable def I₇ (SmoothingF:ℝ -> ℝ) (ε T X σ₁:ℝ):ℂ :=
  (1 / (2*π*I))*(I*(∫ t in (3:ℝ)..T,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ₁+t*I)))
public noncomputable def I₄ (SmoothingF:ℝ -> ℝ) (ε X σ₁ σ₂:ℝ):ℂ :=
  (1 / (2*π*I))*((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ - 3*I)))
public noncomputable def I₆ (SmoothingF:ℝ -> ℝ) (ε X σ₁ σ₂:ℝ):ℂ :=
  (1 / (2*π*I))*((∫ σ in σ₂..σ₁,
    SmoothedChebyshevIntegrand SmoothingF ε X (σ+3*I)))
public noncomputable def I₅ (SmoothingF:ℝ -> ℝ) (ε X σ₂:ℝ):ℂ :=
  (1 / (2*π*I)) *
    (I*(∫ t in (-3)..3,SmoothedChebyshevIntegrand SmoothingF ε X (σ₂+t*I)))
public def LogDerivZetaHasBound (A C:ℝ):Prop:=∀ (σ:ℝ) (t:ℝ) (_:3 < |t|)
    (_:σ ∈ Ici (1 - A / Real.log |t| ^ 9)),‖(deriv riemannZeta) (σ+t*I) / riemannZeta (σ+t*I)‖ <=
    C*Real.log |t| ^ 9
public def LogDerivZetaIsHoloSmall (σ₂:ℝ):Prop :=
    HolomorphicOn (fun (s:ℂ) ↦ (deriv riemannZeta) s / (riemannZeta s))
    (((uIcc σ₂ 2)  ×ℂ (uIcc (-3) 3)) \ {1})
open Filter Topology
end
section -- Erdos.Problem520.HarperOscillatoryPrime
open Set Function Filter Finset MeasureTheory
open scoped Chebyshev BigOperators Interval
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def oscKernel (tau x:ℝ):ℝ :=
  Real.cos (tau*Real.log x) / x
public noncomputable def oscKernelDeriv (tau x:ℝ):ℝ :=
  -(tau*Real.sin (tau*Real.log x)+Real.cos (tau*Real.log x)) / x ^ 2
public noncomputable def oscPrimitive (tau x:ℝ):ℝ :=
  Real.sin (tau*Real.log x) / tau
public noncomputable def primeLogCoeff (n:ℕ):ℝ :=
  if n.Prime then Real.log (n:ℝ) else 0
public noncomputable def thetaError (x:ℝ):ℝ :=
  Chebyshev.theta x - x
public noncomputable def blockWeightedCoeff (A:ℕ) (tau:ℝ) (n:ℕ):ℝ :=
  if A < n then oscKernel tau n*primeLogCoeff n else 0
public noncomputable def invLog (x:ℝ):ℝ:=(Real.log x)⁻¹
public noncomputable def invLogDeriv (x:ℝ):ℝ :=
  -x⁻¹ / Real.log x ^ 2
public noncomputable def mediumThetaBlockDelta (c C:ℝ) (A B:ℕ):ℝ :=
  C*Real.exp (-c*Real.log (A:ℝ) ^ ((1:ℝ) / 10)) +
    2*Real.log (B:ℝ) / Real.sqrt A
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperPrimeBlockArithmetic
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def weightedPrimeReciprocalBlock (A B:ℕ):ℝ :=
  ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
    Real.log (p:ℝ) / p
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperPrimeBlockWindow
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperPrimeBlockAsymptotic
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators Interval
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def reciprocalPrimeKernel (x:ℝ):ℝ :=
  (x*Real.log x)⁻¹
public noncomputable def reciprocalPrimeKernelDeriv (x:ℝ):ℝ :=
  -(Real.log x+1) / (x ^ 2*Real.log x ^ 2)
public noncomputable def reciprocalPrimeErrorPrimitive (x:ℝ):ℝ :=
  Real.log (Real.log x) - invLog x
public noncomputable def harperScheduledVarianceBiasLoss
    (y j:ℕ) (t:ℝ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    (Real.cos (t*Real.log (p.1:ℝ)) ^ 2 / p.1) *
      harperTiltBias p.1 t ^ 2
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperPrimeBlockMeanAsymptotic
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def harperScheduledDiagonalCorrection
    (y j:ℕ) (t:ℝ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    (1+Real.cos (2*(t*Real.log (p.1:ℝ)))) /
      ((p.1:ℝ)*(p.1+1))
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperScheduledOffDiagonal
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperCharacteristic
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem520
public noncomputable def harperCenteredLinearPrimeIncrement
    (p:ℕ) (t u:ℝ) (b:Bool):ℝ :=
  harperLinearPrimeIncrement p u b -
    harperTiltBias p t *
      (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ))
public noncomputable def harperCenteredLinearPrimeVariance
    (p:ℕ) (t u:ℝ):ℝ :=
  (Real.cos (u*Real.log (p:ℝ)) / Real.sqrt (p:ℝ)) ^ 2 *
    (1 - harperTiltBias p t ^ 2)
theorem integral_harperCenteredLinearPrimeIncrement_sq
    (p:ℕ) (t u:ℝ) :
    (∫ b,harperCenteredLinearPrimeIncrement p t u b ^ 2
        ∂ harperTiltedCoin p t) =
      harperCenteredLinearPrimeVariance p t u:=by
  simpa only [harperCenteredLinearPrimeIncrement,
    harperCenteredLinearPrimeVariance] using!
      integral_harperLinearPrimeIncrement_sub_mean_sq p t u
public noncomputable def harperCharacteristicExponent
    (p:ℕ) (t u v:ℝ) (b:Bool):ℂ :=
  ((v*harperCenteredLinearPrimeIncrement p t u b:ℝ):ℂ)*Complex.I
public noncomputable def harperCharacteristicQuadratic
    (p:ℕ) (t u v:ℝ) (b:Bool):ℂ :=
  1+harperCharacteristicExponent p t u v b +
    harperCharacteristicExponent p t u v b ^ 2 / 2
public noncomputable def harperTiltedLinearPrimeCharacteristic
    (p:ℕ) (t u v:ℝ):ℂ :=
  ∫ b,Complex.exp (harperCharacteristicExponent p t u v b)
    ∂ harperTiltedCoin p t
public noncomputable def harperCenteredLinearPrimeBlockSum
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,harperCenteredLinearPrimeIncrement p.1 t u (eta p)
public noncomputable def harperCharacteristicBlockExponent
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u v:ℝ) (eta:HarperPrimeCube y):ℂ :=
  ((v*harperCenteredLinearPrimeBlockSum y S t u eta:ℝ):ℂ)*Complex.I
public noncomputable def harperTiltedLinearPrimeBlockCharacteristic
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (t u v:ℝ):ℂ :=
  ∫ eta,Complex.exp (harperCharacteristicBlockExponent y S t u v eta)
    ∂ harperTiltedCubeLaw y t
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockGaussian
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem520
theorem norm_prod_sub_prod_le_sum_norm_sub
    {ι:Type*} (S:Finset ι) (f g:ι -> ℂ)
    (hf:∀ i ∈ S,‖f i‖ ≤ 1)
    (hg:∀ i ∈ S,‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S,f i) - ∏ i ∈ S,g i‖ ≤
      ∑ i ∈ S,‖f i - g i‖:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hfa:‖f a‖ <= 1:=hf a (Finset.mem_insert_self a S)
      have hga:‖g a‖ <= 1:=hg a (Finset.mem_insert_self a S)
      have hfS:∀ i ∈ S,‖f i‖ ≤ 1:=by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hgS:∀ i ∈ S,‖g i‖ ≤ 1:=by
        intro i hi
        exact hg i (Finset.mem_insert_of_mem hi)
      have hprodF:‖∏ i ∈ S,f i‖ ≤ 1:=by
        rw [Complex.norm_prod]
        exact Finset.prod_le_one
          (fun i hi ↦ norm_nonneg (f i)) hfS
      have htail:=ih hfS hgS
      rw [Finset.prod_insert ha,Finset.prod_insert ha,
        Finset.sum_insert ha]
      calc
        ‖f a*(∏ i ∈ S,f i) - g a*∏ i ∈ S,g i‖ =
            ‖(f a - g a)*(∏ i ∈ S,f i) +
              g a*((∏ i ∈ S,f i) - ∏ i ∈ S,g i)‖:=by
          congr 1
          ring
        _ ≤ ‖f a - g a‖*‖∏ i ∈ S,f i‖ +
              ‖g a‖*‖(∏ i ∈ S,f i) - ∏ i ∈ S,g i‖:=by
          exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])
        _ <= ‖f a - g a‖*1+1 *
              (∑ i ∈ S,‖f i - g i‖):=by
          gcongr
        _=‖f a - g a‖+∑ i ∈ S,‖f i - g i‖:=by ring
public noncomputable def harperPrimeGaussianQuadratic
    (p:ℕ) (t u v:ℝ):ℝ :=
  v ^ 2*harperCenteredLinearPrimeVariance p t u / 2
theorem harperCenteredLinearPrimeVariance_nonneg
    (p:ℕ) (t u:ℝ) :
    0 <= harperCenteredLinearPrimeVariance p t u:=by
  rw [<- integral_harperCenteredLinearPrimeIncrement_sq]
  exact integral_nonneg fun b ↦ sq_nonneg _
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEsseen
open MeasureTheory ProbabilityTheory Set
open scoped Interval
namespace Erdos
namespace Problem520
public noncomputable def harperKolmogorovDistance (F G:ℝ -> ℝ):ℝ :=
  sSup (Set.range fun x ↦ |F x - G x|)
public noncomputable def harperSmooth (κ:Measure ℝ) (F:ℝ -> ℝ) (x:ℝ):ℝ :=
  ∫ y,F (x - y) ∂κ
public noncomputable def harperCDFDistance (μ ν:Measure ℝ):ℝ :=
  harperKolmogorovDistance (cdf μ) (cdf ν)
public noncomputable def harperEsseenIntegrand
    (φ ψ:ℝ -> ℂ) (t:ℝ):ℝ :=
  if t=0 then 0 else ‖φ t - ψ t‖ / |t|
public noncomputable def harperEsseenIntegral
    (φ ψ:ℝ -> ℂ) (T:ℝ):ℝ :=
  ∫ t in Icc (-T) T,harperEsseenIntegrand φ ψ t
public noncomputable def harperBlockGaussianQuarticBudget
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ):ℝ :=
  ∑ p ∈ S,(harperCenteredLinearPrimeVariance p.1 t u / 2) ^ 2
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCDFProduct
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockLaw
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def harperCenteredLinearBlockLaw
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ):Measure ℝ :=
  Measure.map (harperCenteredLinearPrimeBlockSum y S t u)
    (harperTiltedCubeLaw y t)
public instance harperCenteredLinearBlockLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    IsProbabilityMeasure (harperCenteredLinearBlockLaw y S t u):=by
  unfold harperCenteredLinearBlockLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
public noncomputable def harperLinearBlockVarianceNNReal
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ):NNReal :=
  ⟨harperLinearBlockVariance y S t u,
    by
      unfold harperLinearBlockVariance
      exact Finset.sum_nonneg fun p hp ↦
        harperCenteredLinearPrimeVariance_nonneg p.1 t u⟩
@[simp] theorem coe_harperLinearBlockVarianceNNReal
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    (harperLinearBlockVarianceNNReal y S t u:ℝ) =
      harperLinearBlockVariance y S t u:=rfl
public noncomputable def harperGaussianBlockLaw
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ):Measure ℝ :=
  gaussianReal 0 (harperLinearBlockVarianceNNReal y S t u)
public instance harperGaussianBlockLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (t u:ℝ) :
    IsProbabilityMeasure (harperGaussianBlockLaw y S t u):=by
  unfold harperGaussianBlockLaw
  infer_instance
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockIndependence
open Finset MeasureTheory Measure ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem520
theorem iIndepFun_piCurry_of_iIndepFun
    {Ω ι:Type*} {β:Type} [MeasurableSpace Ω] [MeasurableSpace β]
    {P:Measure Ω}
    [IsProbabilityMeasure P] {κ:ι -> Type*}
    (Z:(p:(i:ι) × κ i) -> Ω -> β)
    (hZmeas:∀ p,Measurable (Z p))
    (hZ:iIndepFun Z P) :
    iIndepFun (fun i omega j ↦ Z ⟨i,j⟩ omega) P:=by
  let jointZ:Ω -> ((p:(i:ι) × κ i) -> β) :=
    fun omega p ↦ Z p omega
  let groupedZ:(i:ι) -> Ω -> (κ i -> β) :=
    fun i omega j ↦ Z ⟨i,j⟩ omega
  let jointGroupedZ:Ω -> ((i:ι) -> κ i -> β) :=
    fun omega i j ↦ Z ⟨i,j⟩ omega
  let B:(i:ι) -> κ i -> Type:=fun _i _j ↦ β
  let e:=MeasurableEquiv.piCurry B
  let marginal:(p:(i:ι) × κ i) -> Measure β :=
    fun p ↦ P.map (Z p)
  have hjointMeas:Measurable jointZ:=by
    exact measurable_pi_iff.mpr hZmeas
  have hgroupMeas:∀ i,Measurable (groupedZ i):=by
    intro i
    exact measurable_pi_iff.mpr fun j ↦ hZmeas ⟨i,j⟩
  have hmarginal:∀ p,IsProbabilityMeasure (marginal p):=fun p => Measure.isProbabilityMeasure_map (hZmeas p).aemeasurable
  let (p:(i:ι) × κ i):IsProbabilityMeasure (marginal p) :=
    hmarginal p
  have hjointLaw:P.map jointZ=infinitePi marginal:=by
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map hZmeas).mp hZ
  have hgroupLaw (i:ι) :
      P.map (groupedZ i) =
        infinitePi (fun j:κ i ↦ marginal (Sigma.mk i j)):=by
    have hinj:Function.Injective (fun j:κ i ↦ Sigma.mk i j):=by
      intro a b hab
      exact eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hi:iIndepFun (fun j:κ i ↦ Z (Sigma.mk i j)) P :=
      iIndepFun.precomp hinj hZ
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun j ↦ hZmeas (Sigma.mk i j))).mp hi
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hgroupMeas]
  change P.map jointGroupedZ=infinitePi (fun i ↦ P.map (groupedZ i))
  calc
    P.map jointGroupedZ=(P.map jointZ).map
        e:=by
      rw [Measure.map_map e.measurable hjointMeas]
      apply Measure.map_congr
      exact ae_of_all P fun omega ↦ by
        ext i j
        rfl
    _=(infinitePi marginal).map
        e:=by
      rw [hjointLaw]
    _=infinitePi (fun i ↦
          infinitePi (fun j:κ i ↦ marginal (Sigma.mk i j))):=by
      exact infinitePi_map_piCurry
        (X:=B) (fun i j ↦ marginal (Sigma.mk i j))
    _=infinitePi (fun i ↦ P.map (groupedZ i)):=by
      congr 1
      funext i
      exact (hgroupLaw i).symm
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperQuarticBudget
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperConsecutiveBlocks
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem520
theorem exists_harperBlock_bracket_from_iff (start n m:ℕ) :
    (∃ k < n,harperBlockEndpoint (start+k) < m /\
        m <= harperBlockEndpoint (start+k+1)) <->
      harperBlockEndpoint start < m /\
        m <= harperBlockEndpoint (start+n):=by
  induction n with
  | zero => simp
  | succ n ih =>
      constructor
      . rintro ⟨k,hk,hklo,hkhi⟩
        by_cases hkn:k < n
        . have hprev:=ih.mp ⟨k,hkn,hklo,hkhi⟩
          exact ⟨hprev.1,hprev.2.trans
            (monotone_harperBlockEndpoint (by omega))⟩
        . have hkeq:k=n:=by omega
          subst k
          have hmono:harperBlockEndpoint start <=
              harperBlockEndpoint (start+n) :=
            monotone_harperBlockEndpoint (by omega)
          exact ⟨hmono.trans_lt hklo,by simpa [Nat.add_assoc] using! hkhi⟩
      . rintro ⟨hstart,htop⟩
        by_cases hm:m <= harperBlockEndpoint (start+n)
        . obtain ⟨k,hk,hklo,hkhi⟩:=ih.mpr ⟨hstart,hm⟩
          exact ⟨k,by omega,hklo,hkhi⟩
        . refine ⟨n,by omega,Nat.lt_of_not_ge hm,?_⟩
          simpa [Nat.add_assoc] using! htop
public def harperScheduledPrimeRangeFrom (y start n:ℕ) :
    Finset (HarperPrimeIndex y) :=
  (Finset.range n).biUnion
    (fun k ↦ harperScheduledPrimeBlock y (start+k))
@[simp] theorem mem_harperScheduledPrimeRangeFrom
    {y start n:ℕ} (p:HarperPrimeIndex y) :
    p ∈ harperScheduledPrimeRangeFrom y start n <->
      harperBlockEndpoint start < p.1 /\
        p.1 <= harperBlockEndpoint (start+n):=by
  rw [harperScheduledPrimeRangeFrom]
  simp only [Finset.mem_biUnion,Finset.mem_range,
    mem_harperScheduledPrimeBlock]
  exact exists_harperBlock_bracket_from_iff start n p.1
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianBarrier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def standardGaussianKernel (x:ℝ):ℝ :=
  Real.exp (-(1 / 2:ℝ)*x ^ 2)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianWalk
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
noncomputable section
public noncomputable def gaussianKilledPotential:ℕ -> ℝ -> ℝ
  | 0,x => x+2
  | n+1,x =>
      ∫ z in Iic x,gaussianKilledPotential n (x - z) ∂ gaussianReal 0 1
public def gaussianWalkTerminalDistance (n:ℕ) (x:ℝ) (omega:Fin n -> ℝ):ℝ :=
  x - ∑ i,omega i
public def gaussianWalkSurvives:(n:ℕ) -> ℝ -> (Fin n -> ℝ) -> Prop
  | 0,_x,_omega => True
  | n+1,x,omega =>
      omega 0 <= x /\ gaussianWalkSurvives n (x - omega 0) (fun i ↦ omega i.succ)
public def gaussianWalkKilledPayoff:(n:ℕ) -> ℝ -> (Fin n -> ℝ) -> ℝ
  | 0,x,_omega => x+2
  | n+1,x,omega =>
      if omega 0 <= x then
        gaussianWalkKilledPayoff n (x - omega 0) (fun i ↦ omega i.succ)
      else 0
public def gaussianWalkSurvivalSet (n:ℕ) (x:ℝ):Set (Fin n -> ℝ) :=
  {omega | gaussianWalkSurvives n x omega}
public noncomputable def gaussianWalkKilledTerminalPayoff
    (f:ℝ -> ℝ):(n:ℕ) -> ℝ -> (Fin n -> ℝ) -> ℝ
  | 0,x,_omega => f x
  | n+1,x,omega =>
      if omega 0 <= x then
        gaussianWalkKilledTerminalPayoff f n (x - omega 0)
          (fun i ↦ omega i.succ)
      else 0
theorem integral_sqrt_le_sqrt_measure_mul_integral
    {Omega:Type*} [MeasurableSpace Omega] (P:Measure Omega)
    [IsFiniteMeasure P] {g:Omega -> ℝ} (hgmeas:Measurable g)
    (hgnonneg:0 ≤ᵐ[P] g) (hgint:Integrable g P) :
    (∫ omega,Real.sqrt (g omega) ∂ P) <=
      Real.sqrt (P.real univ)*Real.sqrt (∫ omega,g omega ∂ P):=by
  have hsmeas:AEStronglyMeasurable (fun omega ↦ Real.sqrt (g omega)) P :=
    (Real.continuous_sqrt.measurable.comp hgmeas).aestronglyMeasurable
  have hsquare:Integrable (fun omega ↦ (Real.sqrt (g omega)) ^ 2) P:=by
    apply hgint.congr
    filter_upwards [hgnonneg] with omega homega
    exact (Real.sq_sqrt homega).symm
  have hsLp:MemLp (fun omega ↦ Real.sqrt (g omega)) 2 P :=
    (memLp_two_iff_integrable_sq hsmeas).2 hsquare
  have hsLp':MemLp (fun omega ↦ Real.sqrt (g omega))
      (ENNReal.ofReal (2:ℝ)) P:=by simpa using! hsLp
  have honeMeas:AEStronglyMeasurable (fun _omega:Omega ↦ (1:ℝ)) P :=
    aestronglyMeasurable_const
  have honeLp:MemLp (fun _omega:Omega ↦ (1:ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq honeMeas).2 (by
      simpa only [one_pow] using! (integrable_const (μ:=P) (1:ℝ)))
  have honeLp':MemLp (fun _omega:Omega ↦ (1:ℝ))
      (ENNReal.ofReal (2:ℝ)) P:=by simpa using! honeLp
  have hholder:=integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (μ:=P)
    (f:=fun _omega:Omega ↦ (1:ℝ))
    (g:=fun omega ↦ Real.sqrt (g omega))
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun omega ↦ Real.sqrt_nonneg (g omega))
    honeLp' hsLp'
  have hsquareIntegral :
      (∫ omega,(Real.sqrt (g omega)) ^ (2:ℝ) ∂ P) =
        ∫ omega,g omega ∂ P:=by
    apply integral_congr_ae
    filter_upwards [hgnonneg] with omega homega
    simpa using! Real.sq_sqrt homega
  have honeIntegral :
      (∫ _omega:Omega,(1:ℝ) ^ (2:ℝ) ∂ P)=P.real univ:=by
    simp
  rw [honeIntegral,hsquareIntegral] at hholder
  simpa only [one_mul,Real.sqrt_eq_rpow] using! hholder
public def gaussianWalkTimeBarrierSurvives :
    (n:ℕ) -> ℝ -> (Fin n -> ℝ) -> (Fin n -> ℝ) -> Prop
  | 0,_s,_b,_omega => True
  | n+1,s,b,omega =>
      s+omega 0 <= b 0 /\
        gaussianWalkTimeBarrierSurvives n (s+omega 0)
          (fun i ↦ b i.succ) (fun i ↦ omega i.succ)
public def gaussianWalkTimeBarrierSet (n:ℕ) (s:ℝ) (b:Fin n -> ℝ) :
    Set (Fin n -> ℝ) :=
  {omega | gaussianWalkTimeBarrierSurvives n s b omega}
end
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianVaryingWalk
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos.Problem520
noncomputable section
public noncomputable def gaussianVarianceKilledExpectation :
    List ℝ≥0 -> (ℝ -> ℝ) -> ℝ -> ℝ
  | [],f,x => f x
  | v :: vs,f,x =>
      ∫ z in Iic x,gaussianVarianceKilledExpectation vs f (x - z) ∂ gaussianReal 0 v
@[simp] theorem gaussianVarianceKilledExpectation_cons (v:ℝ≥0) (vs:List ℝ≥0)
    (f:ℝ -> ℝ) (x:ℝ) :
    gaussianVarianceKilledExpectation (v :: vs) f x =
      ∫ z in Iic x,gaussianVarianceKilledExpectation vs f (x-z) ∂ gaussianReal 0 v:=rfl
public noncomputable def gaussianVarianceWalkMeasure (vs:List ℝ≥0) :
    Measure (Fin vs.length -> ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (vs.get i)
public instance (vs:List ℝ≥0):IsProbabilityMeasure (gaussianVarianceWalkMeasure vs):=by
  unfold gaussianVarianceWalkMeasure
  infer_instance
public noncomputable def gaussianVarianceKilledPotential (vs:List ℝ≥0) (x:ℝ):ℝ :=
  gaussianVarianceKilledExpectation vs (fun y ↦ y+2) x
public noncomputable def gaussianVarianceWalkSurvivalProbability (vs:List ℝ≥0) (x:ℝ):ℝ :=
  gaussianVarianceKilledExpectation vs (fun _ ↦ 1) x
end
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperFejer
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform Interval Real
namespace Erdos
namespace Problem520
public noncomputable def harperFejerTriangle (t:ℝ):ℝ :=
  max (1 - |t|) 0
public noncomputable def harperFejerFourierProfile (ξ:ℝ):ℂ :=
  (harperFejerTriangle (2*Real.pi*ξ):ℝ)
public noncomputable def harperFejerDensity (x:ℝ):ℝ :=
  (2*Real.pi)⁻¹*Real.sinc (x / 2) ^ 2
theorem continuous_harperFejerTriangle:Continuous harperFejerTriangle:=by
  unfold harperFejerTriangle
  fun_prop
@[simp] theorem harperFejerTriangle_neg (t:ℝ) :
    harperFejerTriangle (-t)=harperFejerTriangle t:=by
  simp [harperFejerTriangle]
theorem continuous_harperFejerFourierProfile :
    Continuous harperFejerFourierProfile:=by
  unfold harperFejerFourierProfile
  exact Complex.continuous_ofReal.comp
    (continuous_harperFejerTriangle.comp (by fun_prop))
theorem continuous_harperFejerDensity:Continuous harperFejerDensity:=by
  unfold harperFejerDensity
  fun_prop
theorem harperFejerDensity_nonneg (x:ℝ) :
    0 <= harperFejerDensity x:=by
  unfold harperFejerDensity
  positivity
@[simp] theorem harperFejerDensity_zero :
    harperFejerDensity 0=(2*Real.pi)⁻¹:=by
  simp [harperFejerDensity]
theorem harperFejerDensity_eq_one_sub_cos
    {x:ℝ} (hx:x ≠ 0) :
    harperFejerDensity x=(1 - Real.cos x) / (Real.pi*x ^ 2):=by
  rw [harperFejerDensity,Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
  have hcos:=Real.cos_two_mul_eq_one_sub (x / 2)
  have htwo:2*(x / 2)=x:=by ring
  rw [htwo] at hcos
  have hsin:1 - Real.cos x=2*Real.sin (x / 2) ^ 2:=by
    linarith
  rw [hsin]
  field_simp
theorem abs_sinc_half_le_two_div_abs
    {x:ℝ} (hx:x ≠ 0) :
    |Real.sinc (x / 2)| <= 2 / |x|:=by
  rw [Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num)),abs_div,
    abs_div]
  norm_num
  have hsin:|Real.sin (x / 2)| <= 1:=Real.abs_sin_le_one _
  have hxabs:0 < |x|:=abs_pos.mpr hx
  calc
    |Real.sin (x / 2)| / (|x| / 2) <= 1 / (|x| / 2):=by
      gcongr
    _=2 / |x|:=by field_simp
theorem harperFejerDensity_le_cauchy (x:ℝ) :
    harperFejerDensity x <= 8*(1+x ^ 2)⁻¹:=by
  by_cases hx:|x| <= 1
  . have hsinc:=Real.abs_sinc_le_one (x / 2)
    have hsincSq:Real.sinc (x / 2) ^ 2 <= 1:=by
      rw [<- sq_abs]
      simpa using! (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hsinc
    have hcoef:(2*Real.pi)⁻¹ <= 1:=by
      rw [inv_le_one₀]
      . nlinarith [Real.pi_gt_three]
      . positivity
    have hdens:harperFejerDensity x <= 1:=by
      unfold harperFejerDensity
      calc
        (2*Real.pi)⁻¹*Real.sinc (x / 2) ^ 2 <= 1*1:=by
          gcongr
        _=1:=by ring
    have hxSq:x ^ 2 <= 1:=by
      rw [<- sq_abs]
      simpa using! (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 hx
    have hden:0 < 1+x ^ 2:=by positivity
    rw [le_mul_inv_iff₀ hden]
    nlinarith
  . have hx0:x ≠ 0:=by
      intro h
      subst x
      simp at hx
    have hxabs:1 < |x|:=lt_of_not_ge hx
    have hsinc:=abs_sinc_half_le_two_div_abs hx0
    have hsincSq:Real.sinc (x / 2) ^ 2 <= (2 / |x|) ^ 2:=by
      rw [<- sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _)
        (div_nonneg (by norm_num) (abs_nonneg x))).2 hsinc
    have hcoef:(2*Real.pi)⁻¹ <= 1:=by
      rw [inv_le_one₀]
      . nlinarith [Real.pi_gt_three]
      . positivity
    have hxSq:1 < x ^ 2:=by nlinarith [sq_abs x]
    have hxSqPos:0 < x ^ 2:=by positivity
    have hden:0 < 1+x ^ 2:=by positivity
    have hdens:harperFejerDensity x <= 4 / x ^ 2:=by
      unfold harperFejerDensity
      calc
        (2*Real.pi)⁻¹*Real.sinc (x / 2) ^ 2 <=
            1*(2 / |x|) ^ 2:=by gcongr
        _=4 / x ^ 2:=by
          rw [div_pow,sq_abs]
          norm_num
    rw [le_mul_inv_iff₀ hden]
    calc
      harperFejerDensity x*(1+x ^ 2) <=
          (4 / x ^ 2)*(1+x ^ 2):=by gcongr
      _ <= 8:=by
        rw [div_mul_eq_mul_div,div_le_iff₀ hxSqPos]
        nlinarith
theorem integrable_harperFejerDensity:Integrable harperFejerDensity:=by
  refine (integrable_inv_one_add_sq.const_mul 8).mono'
    continuous_harperFejerDensity.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (harperFejerDensity_nonneg x)]
  exact harperFejerDensity_le_cauchy x
theorem support_harperFejerFourierProfile_subset :
    Function.support harperFejerFourierProfile ⊆
      Icc (-(2*Real.pi)⁻¹) ((2*Real.pi)⁻¹):=by
  let a:ℝ:=(2*Real.pi)⁻¹
  have ha:0 < a:=by dsimp [a];positivity
  have hp:0 < 2*Real.pi:=mul_pos (by norm_num) Real.pi_pos
  have hpa:(2*Real.pi)*a=1:=by
    dsimp [a]
    exact mul_inv_cancel₀ hp.ne'
  intro x hx
  by_contra hmem
  simp only [mem_Icc,not_and_or,not_le] at hmem
  have habsx:a < |x|:=by
    rcases hmem with hleft | hright
    . have hxneg:x < 0:=hleft.trans (neg_lt_zero.mpr ha)
      rw [abs_of_neg hxneg]
      linarith
    . have hxpos:0 < x:=ha.trans hright
      rw [abs_of_pos hxpos]
      exact hright
  have hmul:1 < |2*Real.pi*x|:=by
    have h:=mul_lt_mul_of_pos_left habsx hp
    rw [hpa] at h
    simpa [abs_mul,abs_of_pos hp] using! h
  unfold harperFejerFourierProfile harperFejerTriangle at hx
  norm_cast at hx
  have:max (1 - |2*Real.pi*x|) 0=0 :=
    max_eq_right (by linarith)
  exact hx (by simpa [this])
theorem integrable_harperFejerFourierProfile :
    Integrable harperFejerFourierProfile:=by
  let a:ℝ:=(2*Real.pi)⁻¹
  have hsupp:Function.support harperFejerFourierProfile ⊆
      Icc (-a) a:=by
    simpa [a] using! support_harperFejerFourierProfile_subset
  have hOn:=continuous_harperFejerFourierProfile.continuousOn.integrableOn_compact
    (μ:=volume)
    (isCompact_Icc:IsCompact (Icc (-a) a))
  have hInd:=hOn.integrable_indicator measurableSet_Icc
  have heq:(Icc (-a) a).indicator harperFejerFourierProfile =
      harperFejerFourierProfile:=by
    funext x
    by_cases hx:x ∈ Icc (-a) a
    . rw [Set.indicator_of_mem hx]
    . rw [Set.indicator_of_notMem hx]
      by_contra hne
      exact hx (hsupp (fun h ↦ hne h.symm))
  rw [heq] at hInd
  exact hInd
theorem harperFejerFourierProfile_eq_left
    {x:ℝ} (hx:x ∈ Icc (-(2*Real.pi)⁻¹) 0) :
    harperFejerFourierProfile x =
      ((1+(2*Real.pi)*x:ℝ):ℂ):=by
  have hp:0 < 2*Real.pi:=mul_pos (by norm_num) Real.pi_pos
  have hpa:(2*Real.pi)*(2*Real.pi)⁻¹=1 :=
    mul_inv_cancel₀ hp.ne'
  have hnonpos:(2*Real.pi)*x <= 0 :=
    mul_nonpos_of_nonneg_of_nonpos hp.le hx.2
  have hlower:-1 <= (2*Real.pi)*x:=by
    have h:=mul_le_mul_of_nonneg_left hx.1 hp.le
    rw [mul_neg,hpa] at h
    exact h
  unfold harperFejerFourierProfile harperFejerTriangle
  rw [abs_of_nonpos hnonpos,max_eq_left (by linarith)]
  norm_num
theorem harperFejerFourierProfile_eq_right
    {x:ℝ} (hx:x ∈ Icc 0 ((2*Real.pi)⁻¹)) :
    harperFejerFourierProfile x =
      ((1 - (2*Real.pi)*x:ℝ):ℂ):=by
  have hp:0 < 2*Real.pi:=mul_pos (by norm_num) Real.pi_pos
  have hpa:(2*Real.pi)*(2*Real.pi)⁻¹=1 :=
    mul_inv_cancel₀ hp.ne'
  have hnonneg:0 <= (2*Real.pi)*x :=
    mul_nonneg hp.le hx.1
  have hupper:(2*Real.pi)*x <= 1:=by
    have h:=mul_le_mul_of_nonneg_left hx.2 hp.le
    rw [hpa] at h
    exact h
  unfold harperFejerFourierProfile harperFejerTriangle
  rw [abs_of_nonneg hnonneg,max_eq_left (by linarith)]
theorem hasDerivAt_cexp_mul_affine_primitive
    (A B C:ℂ) (hC:C ≠ 0) (x:ℝ) :
    HasDerivAt
      (fun y:ℝ ↦
        Complex.exp (C*(y:ℂ)) *
          ((A+B*(y:ℂ)) / C - B / C ^ 2))
      (Complex.exp (C*(x:ℂ))*(A+B*(x:ℂ))) x:=by
  have hlin:HasDerivAt (fun y:ℝ ↦ C*(y:ℂ)) C x:=by
    simpa only [mul_one] using!
      (((hasDerivAt_id (x:ℂ)).const_mul C).comp_ofReal)
  have hexp:HasDerivAt
      (fun y:ℝ ↦ Complex.exp (C*(y:ℂ)))
      (Complex.exp (C*(x:ℂ))*C) x :=
    (Complex.hasDerivAt_exp _).comp x hlin
  have hBy:HasDerivAt (fun y:ℝ ↦ B*(y:ℂ)) B x:=by
    simpa only [mul_one] using!
      (((hasDerivAt_id (x:ℂ)).const_mul B).comp_ofReal)
  have hq:HasDerivAt
      (fun y:ℝ ↦ (A+B*(y:ℂ)) / C - B / C ^ 2)
      (B / C) x:=by
    exact ((hBy.const_add A).div_const C).sub_const (B / C ^ 2)
  convert! hexp.mul hq using 1
  field_simp
  ring
theorem intervalIntegral_affine_mul_cexp
    (A B C:ℂ) (hC:C ≠ 0) (l u:ℝ) :
    (∫ x in l..u,
        (A+B*(x:ℂ))*Complex.exp (C*(x:ℂ))) =
      Complex.exp (C*(u:ℂ)) *
          ((A+B*(u:ℂ)) / C - B / C ^ 2) -
        Complex.exp (C*(l:ℂ)) *
          ((A+B*(l:ℂ)) / C - B / C ^ 2):=by
  let P:ℝ -> ℂ:=fun y ↦
    Complex.exp (C*(y:ℂ)) *
      ((A+B*(y:ℂ)) / C - B / C ^ 2)
  have hP (x:ℝ):HasDerivAt P
      (Complex.exp (C*(x:ℂ))*(A+B*(x:ℂ))) x:=by
    exact hasDerivAt_cexp_mul_affine_primitive A B C hC x
  have hderiv:deriv P =
      fun x:ℝ ↦ Complex.exp (C*(x:ℂ))*(A+B*(x:ℂ)) :=
    funext fun x ↦ (hP x).deriv
  calc
    (∫ x in l..u,
        (A+B*(x:ℂ))*Complex.exp (C*(x:ℂ))) =
        ∫ x in l..u,
          Complex.exp (C*(x:ℂ))*(A+B*(x:ℂ)):=by
      congr 1 with x
      ring
    _=P u - P l:=by
      exact intervalIntegral.integral_deriv_eq_sub' P hderiv
        (fun x _ ↦ (hP x).differentiableAt) (by fun_prop)
    _=_:=rfl
theorem intervalIntegral_affine
    (A B:ℂ) (l u:ℝ) :
    (∫ x in l..u,A+B*(x:ℂ)) =
      (A*(u:ℂ)+B*(u:ℂ) ^ 2 / 2) -
        (A*(l:ℂ)+B*(l:ℂ) ^ 2 / 2):=by
  let P:ℝ -> ℂ:=fun y ↦
    A*(y:ℂ)+B*(y:ℂ) ^ 2 / 2
  have hP (x:ℝ):HasDerivAt P (A+B*(x:ℂ)) x:=by
    have hid:HasDerivAt (fun y:ℝ ↦ (y:ℂ)) 1 x :=
      (hasDerivAt_id (x:ℂ)).comp_ofReal
    convert! (hid.const_mul A).add ((hid.pow 2).const_mul (B / 2)) using 1
    . funext y
      simp [P]
      ring
    . ring
  have hderiv:deriv P=fun x:ℝ ↦ A+B*(x:ℂ) :=
    funext fun x ↦ (hP x).deriv
  calc
    (∫ x in l..u,A+B*(x:ℂ))=P u - P l:=by
      exact intervalIntegral.integral_deriv_eq_sub' P hderiv
        (fun x _ ↦ (hP x).differentiableAt) (by fun_prop)
    _=_:=rfl
theorem intervalIntegral_harperFejerFourierProfile_eq_inv_two_pi :
    (∫ ξ in (-(2*Real.pi)⁻¹)..((2*Real.pi)⁻¹),
      harperFejerFourierProfile ξ)=(((2*Real.pi)⁻¹:ℝ):ℂ):=by
  let p:ℝ:=2*Real.pi
  let a:ℝ:=p⁻¹
  have hp:0 < p:=by dsimp [p];positivity
  have ha:0 < a:=by dsimp [a];positivity
  have hsplit :
      (∫ ξ in (-a)..0,harperFejerFourierProfile ξ) +
          ∫ ξ in 0..a,harperFejerFourierProfile ξ =
        ∫ ξ in (-a)..a,harperFejerFourierProfile ξ:=by
    exact intervalIntegral.integral_add_adjacent_intervals
      (continuous_harperFejerFourierProfile.intervalIntegrable _ _)
      (continuous_harperFejerFourierProfile.intervalIntegrable _ _)
  rw [<- hsplit]
  have hleft :
      (∫ ξ in (-a)..0,harperFejerFourierProfile ξ) =
        ∫ ξ in (-a)..0,((1+p*ξ:ℝ):ℂ):=by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξa:ξ ∈ Icc (-a) 0:=by
      simpa [uIcc_of_le (neg_nonpos.mpr ha.le)] using! hξ
    simpa [p,a] using! harperFejerFourierProfile_eq_left hξa
  have hright :
      (∫ ξ in 0..a,harperFejerFourierProfile ξ) =
        ∫ ξ in 0..a,((1 - p*ξ:ℝ):ℂ):=by
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξa:ξ ∈ Icc 0 a:=by
      simpa [uIcc_of_le ha.le] using! hξ
    simpa [p,a] using! harperFejerFourierProfile_eq_right hξa
  rw [hleft,hright]
  simp_rw [show ∀ ξ:ℝ,((1+p*ξ:ℝ):ℂ) =
      1+(p:ℂ)*(ξ:ℂ) by intro ξ;norm_cast,
    show ∀ ξ:ℝ,((1 - p*ξ:ℝ):ℂ) =
      1+(-(p:ℂ))*(ξ:ℂ) by intro ξ;push_cast;ring]
  rw [intervalIntegral_affine,intervalIntegral_affine]
  dsimp [a]
  push_cast
  have hp0:(p:ℂ) ≠ 0:=by exact_mod_cast hp.ne'
  field_simp [hp.ne',hp0]
  dsimp [p]
  push_cast
  ring
theorem harperFejerFourierInv_eq_interval (x:ℝ) :
    FourierTransformInv.fourierInv harperFejerFourierProfile x =
      ∫ ξ in (-(2*Real.pi)⁻¹)..((2*Real.pi)⁻¹),
        Complex.exp (((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*Complex.I) *
          harperFejerFourierProfile ξ:=by
  rw [Real.fourierInv_eq']
  simp only [smul_eq_mul]
  let a:ℝ:=(2*Real.pi)⁻¹
  have ha:0 <= a:=by dsimp [a];positivity
  let f:ℝ -> ℂ:=fun ξ ↦
    Complex.exp (((2*Real.pi*inner ℝ ξ x:ℝ):ℂ)*Complex.I) *
      harperFejerFourierProfile ξ
  change (∫ ξ,f ξ)=∫ ξ in (-a)..a,f ξ
  have hind:(Icc (-a) a).indicator f=f:=by
    funext ξ
    by_cases hξ:ξ ∈ Icc (-a) a
    . rw [Set.indicator_of_mem hξ]
    . rw [Set.indicator_of_notMem hξ]
      have hprof:harperFejerFourierProfile ξ=0:=by
        by_contra hne
        have hs:ξ ∈ Function.support harperFejerFourierProfile:=by
          exact hne
        exact hξ (by
          simpa [a] using! support_harperFejerFourierProfile_subset hs)
      simp [f,hprof]
  calc
    (∫ ξ,f ξ)=∫ ξ in Icc (-a) a,f ξ:=by
      rw [<- integral_indicator measurableSet_Icc,hind]
    _=∫ ξ in (-a)..a,f ξ:=by
      rw [intervalIntegral.integral_of_le (by linarith:-a <= a),
        <- integral_Icc_eq_integral_Ioc]
theorem harperFejerFourierInv_eq_density (x:ℝ) :
    FourierTransformInv.fourierInv harperFejerFourierProfile x =
      (harperFejerDensity x:ℂ):=by
  by_cases hx:x=0
  . subst x
    rw [harperFejerFourierInv_eq_interval]
    simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,one_mul]
    rw [intervalIntegral_harperFejerFourierProfile_eq_inv_two_pi]
    simp [harperFejerDensity_zero]
  . rw [harperFejerFourierInv_eq_interval]
    let p:ℝ:=2*Real.pi
    let a:ℝ:=p⁻¹
    let C:ℂ:=((p*x:ℝ):ℂ)*Complex.I
    let f:ℝ -> ℂ:=fun ξ ↦
      Complex.exp (((p*inner ℝ ξ x:ℝ):ℂ)*Complex.I) *
        harperFejerFourierProfile ξ
    have hp:0 < p:=by dsimp [p];positivity
    have ha:0 < a:=by dsimp [a];positivity
    have hinner (y:ℝ):inner ℝ y x=y*x:=by
      change x*y=y*x
      ring
    have hC:C ≠ 0:=by
      dsimp [C]
      apply mul_ne_zero
      . exact_mod_cast (mul_ne_zero hp.ne' hx)
      . exact Complex.I_ne_zero
    change (∫ ξ in (-a)..a,f ξ)=(harperFejerDensity x:ℂ)
    have hfcont:Continuous f:=by
      dsimp only [f]
      apply Continuous.mul
      . fun_prop
      . exact continuous_harperFejerFourierProfile
    rw [<- intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (-a) 0)
      (hfcont.intervalIntegrable 0 a)]
    have hleft :
        (∫ ξ in (-a)..0,f ξ) =
          ∫ ξ in (-a)..0,
            (1+(p:ℂ)*(ξ:ℂ)) *
              Complex.exp (C*(ξ:ℂ)):=by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      have hξa:ξ ∈ Icc (-a) 0:=by
        simpa [uIcc_of_le (neg_nonpos.mpr ha.le)] using! hξ
      have hprof:harperFejerFourierProfile ξ =
          ((1+p*ξ:ℝ):ℂ):=by
        simpa [p,a] using! harperFejerFourierProfile_eq_left (by
          simpa [p,a] using! hξa)
      have harg:(((p*inner ℝ ξ x:ℝ):ℂ)*Complex.I) =
          C*(ξ:ℂ):=by
        rw [hinner]
        dsimp [C]
        push_cast
        ring
      dsimp only [f]
      rw [hprof,harg]
      push_cast
      ring
    have hright :
        (∫ ξ in 0..a,f ξ) =
          ∫ ξ in 0..a,
            (1+(-(p:ℂ))*(ξ:ℂ)) *
              Complex.exp (C*(ξ:ℂ)):=by
      apply intervalIntegral.integral_congr
      intro ξ hξ
      have hξa:ξ ∈ Icc 0 a:=by
        simpa [uIcc_of_le ha.le] using! hξ
      have hprof:harperFejerFourierProfile ξ =
          ((1 - p*ξ:ℝ):ℂ):=by
        simpa [p,a] using! harperFejerFourierProfile_eq_right (by
          simpa [p,a] using! hξa)
      have harg:(((p*inner ℝ ξ x:ℝ):ℂ)*Complex.I) =
          C*(ξ:ℂ):=by
        rw [hinner]
        dsimp [C]
        push_cast
        ring
      dsimp only [f]
      rw [hprof,harg]
      push_cast
      ring
    have hpa:p*a=1:=by
      dsimp [a]
      exact mul_inv_cancel₀ hp.ne'
    have hpaC:(p:ℂ)*(a:ℂ)=1:=by
      exact_mod_cast hpa
    have hCa:C*(a:ℂ)=(x:ℂ)*Complex.I:=by
      dsimp [C]
      push_cast
      calc
        ((p:ℂ)*(x:ℂ))*Complex.I*(a:ℂ) =
            ((p:ℂ)*(a:ℂ))*(x:ℂ)*Complex.I:=by ring
        _=(x:ℂ)*Complex.I:=by rw [hpaC];ring
    have hCnegA':C*-(a:ℂ)=-((x:ℂ)*Complex.I):=by
      rw [mul_neg,hCa]
    rw [hleft,hright,
      intervalIntegral_affine_mul_cexp 1 (p:ℂ) C hC,
      intervalIntegral_affine_mul_cexp 1 (-(p:ℂ)) C hC,
      harperFejerDensity_eq_one_sub_cos hx]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
    push_cast
    rw [hCa,hCnegA']
    simp only [hpaC,neg_mul,mul_neg,add_neg_cancel,zero_div,
      Complex.exp_neg]
    have hsum :
        (Complex.exp ((x:ℂ)*Complex.I))⁻¹ +
            Complex.exp ((x:ℂ)*Complex.I) =
          2*Complex.cos (x:ℂ):=by
      rw [<- Complex.exp_neg]
      have hneg:-((x:ℂ)*Complex.I)=(-(x:ℂ))*Complex.I:=by ring
      rw [hneg,Complex.exp_mul_I,Complex.exp_mul_I,
        Complex.cos_neg,Complex.sin_neg]
      ring
    field_simp [hC,hx,Real.pi_ne_zero]
    simp only [zero_mul,add_zero,one_mul]
    dsimp [C,p]
    push_cast
    have hE:Complex.exp ((x:ℂ)*Complex.I) ≠ 0:=Complex.exp_ne_zero _
    have hsumE :
        1+Complex.exp ((x:ℂ)*Complex.I) ^ 2 =
          2*Complex.cos (x:ℂ) *
            Complex.exp ((x:ℂ)*Complex.I):=by
      calc
        1+Complex.exp ((x:ℂ)*Complex.I) ^ 2 =
            ((Complex.exp ((x:ℂ)*Complex.I))⁻¹ +
              Complex.exp ((x:ℂ)*Complex.I)) *
                Complex.exp ((x:ℂ)*Complex.I):=by
          field_simp [hE]
        _=_:=by rw [hsum]
    ring_nf
    rw [Complex.I_sq]
    linear_combination
      2*((x:ℂ) ^ 2*(Real.pi:ℂ) ^ 2)*hsumE
@[simp] theorem harperFejerDensity_neg (x:ℝ) :
    harperFejerDensity (-x)=harperFejerDensity x:=by
  unfold harperFejerDensity
  have h:-x / 2=-(x / 2):=by ring
  rw [h,Real.sinc_neg]
theorem harperFejerFourierProfile_fourier_eq_density (x:ℝ) :
    FourierTransform.fourier harperFejerFourierProfile x =
      (harperFejerDensity x:ℂ):=by
  have h:=Real.fourierInv_eq_fourier_neg harperFejerFourierProfile (-x)
  rw [harperFejerFourierInv_eq_density] at h
  simpa using! h.symm
theorem integrable_fourier_harperFejerFourierProfile :
    Integrable (FourierTransform.fourier harperFejerFourierProfile):=by
  have heq:FourierTransform.fourier harperFejerFourierProfile =
      fun x:ℝ ↦ (harperFejerDensity x:ℂ):=by
    funext x
    exact harperFejerFourierProfile_fourier_eq_density x
  rw [heq]
  exact integrable_harperFejerDensity.ofReal
theorem harperFejerDensity_fourier_eq_profile (x:ℝ) :
    FourierTransform.fourier (fun y:ℝ ↦ (harperFejerDensity y:ℂ)) x =
      harperFejerFourierProfile x:=by
  have hinv:FourierTransformInv.fourierInv harperFejerFourierProfile =
      fun y:ℝ ↦ (harperFejerDensity y:ℂ):=by
    funext y
    exact harperFejerFourierInv_eq_density y
  have h:=continuous_harperFejerFourierProfile.fourier_fourierInv_eq
    integrable_harperFejerFourierProfile
    integrable_fourier_harperFejerFourierProfile
  rw [hinv] at h
  exact congrFun h x
theorem integral_harperFejerDensity_eq_one :
    (∫ x:ℝ,harperFejerDensity x)=1:=by
  have h:=harperFejerDensity_fourier_eq_profile 0
  rw [Real.fourier_eq'] at h
  simp only [neg_mul,inner_zero_right,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,smul_eq_mul,one_mul,
    harperFejerFourierProfile,harperFejerTriangle,abs_zero,sub_zero,
    zero_le_one,sup_of_le_left,Complex.ofReal_one] at h
  exact_mod_cast h
public noncomputable def harperFejerDensityNNReal (x:ℝ):NNReal :=
  Real.toNNReal (harperFejerDensity x)
@[simp] theorem coe_harperFejerDensityNNReal (x:ℝ) :
    (harperFejerDensityNNReal x:ℝ)=harperFejerDensity x:=by
  simp [harperFejerDensityNNReal,harperFejerDensity_nonneg]
public noncomputable def harperFejerMeasure:Measure ℝ :=
  volume.withDensity (fun x ↦ (harperFejerDensityNNReal x:ENNReal))
public noncomputable instance harperFejerMeasure_isProbabilityMeasure :
    IsProbabilityMeasure harperFejerMeasure:=by
  refine ⟨?_⟩
  rw [harperFejerMeasure,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [lintegral_coe_eq_integral harperFejerDensityNNReal]
  . simp [integral_harperFejerDensity_eq_one]
  . simpa only [coe_harperFejerDensityNNReal] using!
      integrable_harperFejerDensity
public noncomputable def harperFejerMeasureScaled (T:ℝ):Measure ℝ :=
  harperFejerMeasure.map (T⁻¹*·)
public noncomputable instance harperFejerMeasureScaled_isProbabilityMeasure (T:ℝ) :
    IsProbabilityMeasure (harperFejerMeasureScaled T):=by
  unfold harperFejerMeasureScaled
  exact Measure.isProbabilityMeasure_map (by fun_prop)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFejerCDFDensity
open MeasureTheory ProbabilityTheory Set
open scoped Interval Pointwise
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockFirstMoment
open MeasureTheory ProbabilityTheory
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFejerCharacteristicSwap
open MeasureTheory ProbabilityTheory
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianCDF
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFejerSmoothing
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval
namespace Erdos
namespace Problem520
public noncomputable def harperFejerCDFInversionIntegrand
    (phi psi:ℝ -> ℂ) (T x t:ℝ):ℂ :=
  if t=0 then 0 else
    Complex.exp (((-t*x:ℝ):ℂ)*Complex.I) *
      (phi t - psi t)*(harperFejerTriangle (T⁻¹*t):ℂ) /
        (-((t:ℂ)*Complex.I))
public def HarperFejerSmoothedCDFIdentity
    (mu nu:Measure ℝ) (T:ℝ):Prop :=
  ∀ x:ℝ,
    (((harperSmooth (harperFejerMeasureScaled T) (cdf mu) x -
        harperSmooth (harperFejerMeasureScaled T) (cdf nu) x:ℝ):ℂ)) =
      (((2*Real.pi:ℝ)⁻¹:ℝ):ℂ) *
        ∫ t in Icc (-T) T,
          harperFejerCDFInversionIntegrand (charFun mu) (charFun nu) T x t
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperSmoothCDFSwap
open MeasureTheory ProbabilityTheory Set
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFejerInversion
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval FourierTransform Real
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def harperFejerScaledDensity (T x:ℝ):ℝ :=
  T*harperFejerDensity (T*x)
public noncomputable def harperFejerCoupledKernel
    (T x:ℝ) (p:ℝ × ℝ) (t:ℝ):ℂ :=
  if t=0 then 0 else
    (Complex.exp (((-t*(x - p.1):ℝ):ℂ)*Complex.I) -
        Complex.exp (((-t*(x - p.2):ℝ):ℂ)*Complex.I)) *
      (harperFejerTriangle (T⁻¹*t):ℂ) /
        (-((t:ℂ)*Complex.I))
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperScheduledCDF
open Finset MeasureTheory ProbabilityTheory Set
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperScheduledCDFStrong
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def harperScheduledStrongComparisonFrequency (j:ℕ):ℝ :=
  (2:ℝ) ^ (2 ^ j)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperScheduledUnconditional
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperScheduledRelativeInterval
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem520
public noncomputable def harperScheduledRelativeIntervalWidth (j:ℕ):ℝ :=
  (((j+1:ℕ):ℝ) ^ 2)⁻¹
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFiniteSlicing
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public def harperCoordinateIocCell {n:ℕ}
    (a delta:Fin n -> ℝ):Set (Fin n -> ℝ) :=
  Set.pi Set.univ (fun i ↦ Ioc (a i) (a i+delta i))
@[simp] theorem mem_harperCoordinateIocCell
    {n:ℕ} {a delta omega:Fin n -> ℝ} :
    omega ∈ harperCoordinateIocCell a delta <->
      ∀ i,a i < omega i /\ omega i ≤ a i+delta i:=by
  simp [harperCoordinateIocCell]
public def harperLatticeIocCell {n:ℕ}
    (delta:Fin n -> ℝ) (z:Fin n -> ℤ):Set (Fin n -> ℝ) :=
  harperCoordinateIocCell
    (fun i ↦ (z i:ℝ)*delta i) delta
@[simp] theorem mem_harperLatticeIocCell
    {n:ℕ} {delta:Fin n -> ℝ} {z:Fin n -> ℤ}
    {omega:Fin n -> ℝ} :
    omega ∈ harperLatticeIocCell delta z <->
      ∀ i,(z i:ℝ)*delta i < omega i /\
        omega i <= (z i:ℝ)*delta i+delta i:=by
  simp [harperLatticeIocCell]
public noncomputable def harperLatticeIndex {n:ℕ}
    (delta omega:Fin n -> ℝ):Fin n -> ℤ :=
  fun i ↦ ⌈omega i / delta i⌉ - 1
public def harperCoordinateBox {n:ℕ} (R:Fin n -> ℝ):Set (Fin n -> ℝ) :=
  Set.pi Set.univ (fun i ↦ Icc (-R i) (R i))
@[simp] theorem mem_harperCoordinateBox
    {n:ℕ} {R omega:Fin n -> ℝ} :
    omega ∈ harperCoordinateBox R <-> ∀ i,|omega i| ≤ R i:=by
  simp only [harperCoordinateBox,Set.mem_pi,mem_univ,forall_const,
    Set.mem_Icc,abs_le,and_comm]
public noncomputable def harperLatticeIndexFinset {n:ℕ}
    (delta R:Fin n -> ℝ):Finset (Fin n -> ℤ) :=
  Fintype.piFinset fun i ↦
    Finset.Icc (⌈-R i / delta i⌉ - 1) (⌈R i / delta i⌉ - 1)
public def harperPathPartialSum {n:ℕ} (omega:Fin n -> ℝ) (k:Fin n):ℝ :=
  ∑ i ∈ Finset.Iic k,omega i
public def harperPartialSumBarrierSet {n:ℕ}
    (lower upper:Fin n -> ℝ):Set (Fin n -> ℝ) :=
  {omega | ∀ k,
    lower k <= harperPathPartialSum omega k /\
      harperPathPartialSum omega k <= upper k}
@[simp] theorem mem_harperPartialSumBarrierSet
    {n:ℕ} {lower upper omega:Fin n -> ℝ} :
    omega ∈ harperPartialSumBarrierSet lower upper <->
      ∀ k,lower k ≤ harperPathPartialSum omega k /\
        harperPathPartialSum omega k <= upper k:=Iff.rfl
public def harperCumulativeCellWidth {n:ℕ}
    (delta:Fin n -> ℝ) (k:Fin n):ℝ :=
  ∑ i ∈ Finset.Iic k,delta i
public def harperExpandedPartialSumBarrierSet {n:ℕ}
    (lower upper delta:Fin n -> ℝ):Set (Fin n -> ℝ) :=
  harperPartialSumBarrierSet
    (fun k ↦ lower k - harperCumulativeCellWidth delta k)
    (fun k ↦ upper k+harperCumulativeCellWidth delta k)
public noncomputable def harperBarrierBoxLatticeSlice {n:ℕ}
    (delta R lower upper:Fin n -> ℝ):Finset (Fin n -> ℤ):=by
  classical
  exact (harperLatticeIndexFinset delta R).filter fun z ↦
    ((harperLatticeIocCell delta z ∩
      harperPartialSumBarrierSet lower upper) ∩
        harperCoordinateBox R).Nonempty
public noncomputable def harperScheduledRelativeCellWidth
    (start n:ℕ):Fin n -> ℝ :=
  fun i ↦ harperScheduledRelativeIntervalWidth (start+(i:ℕ))
public noncomputable def harperScheduledModerateThreshold
    (start n:ℕ):Fin n -> ℝ :=
  fun i ↦ (1 / 4:ℝ) *
    Real.sqrt (((2 ^ (start+(i:ℕ)):ℕ):ℝ))
public noncomputable def harperScheduledModerateRadius
    (start n:ℕ):Fin n -> ℝ :=
  fun i ↦ harperScheduledModerateThreshold start n i - 2
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFairEulerProduct
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def harperFairCubeLaw (y:Nat) :
    Measure (HarperPrimeCube y) :=
  Measure.pi (fun _:HarperPrimeIndex y => coin)
public instance harperFairCubeLaw_isProbabilityMeasure (y:Nat) :
    IsProbabilityMeasure (harperFairCubeLaw y):=by
  unfold harperFairCubeLaw
  infer_instance
public noncomputable def harperVaryingEulerEnergy
    (y:Nat) (S:Finset (HarperPrimeIndex y))
    (u:HarperPrimeIndex y -> Real) (eta:HarperPrimeCube y):Real :=
  ∏ p ∈ S,harperCoordinateFactor p.1 (u p) (eta p)
public noncomputable def harperScheduledPrimeHeight
    (y start n:Nat) (u:Fin n -> Real)
    (p:HarperPrimeIndex y):Real :=
  if h:∃ i:Fin n,
      p ∈ harperScheduledPrimeBlock y (start+(i:Nat)) then
    u (Classical.choose h)
  else 0
public noncomputable def harperScheduledVaryingEulerEnergy
    (y start n:Nat) (u:Fin n -> Real)
    (eta:HarperPrimeCube y):Real :=
  ∏ i:Fin n,∏ p ∈ harperScheduledPrimeBlock y (start+(i:Nat)),
    harperCoordinateFactor p.1 (u i) (eta p)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperInverseEulerMoment
open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def harperInverseEulerPrimeMoment (p:ℕ) (u:ℝ):ℝ :=
  ∫ b,(harperCoordinateFactor p u b)⁻¹ ∂ coin
theorem harperCoordinateFactor_pos
    {p:ℕ} (hp:p.Prime) (u:ℝ) (b:Bool) :
    0 < harperCoordinateFactor p u b:=by
  unfold harperCoordinateFactor
  exact harperEulerFactor_pos (fun _ ↦ b) hp u
public noncomputable def harperInverseEulerBlockProduct
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (u:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∏ p ∈ S,(harperCoordinateFactor p.1 u (eta p))⁻¹
end Problem520
end Erdos
end
end


-- === SRC: erdos-1144.R2.H2.R1.H2.R1.lean ===
section -- Erdos.Problem520.HarperScheduledSummableErrors
open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
public noncomputable def harperScheduledThetaEnvelope
    (c C:ℝ) (j:ℕ):ℝ :=
  mediumThetaBlockDelta c C
    (harperBlockEndpoint j) (harperBlockEndpoint (j+1))
public noncomputable def harperScheduledOscillationEnvelope
    (M:ℕ) (c C:ℝ) (j:ℕ):ℝ :=
  invLog (harperBlockEndpoint j) +
    (3+2*(M:ℝ))*harperScheduledThetaEnvelope c C j
public noncomputable def harperScheduledReciprocalEnvelope
    (c C:ℝ) (j:ℕ):ℝ :=
  4*harperScheduledThetaEnvelope c C j
public noncomputable def harperScheduledSquareEnvelope (j:ℕ):ℝ :=
  (3 / 2:ℝ)*(harperBlockEndpoint j:ℝ)⁻¹
public noncomputable def harperScheduledErrorTail
    (e:ℕ -> ℝ) (start:ℕ):ℝ :=
  ∑' k:ℕ,e (k+start)
public noncomputable def harperScheduledReciprocalMass (y j:ℕ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,(p.1:ℝ)⁻¹
public noncomputable def harperScheduledOscillationMass
    (y j:ℕ) (tau:ℝ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    Real.cos (tau*Real.log (p.1:ℝ)) / p.1
public noncomputable def harperScheduledSquareMass (y j:ℕ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,(p.1:ℝ)⁻¹ ^ 2
public noncomputable def harperVaryingInverseEulerProduct
    (y:ℕ) (S:Finset (HarperPrimeIndex y))
    (u:HarperPrimeIndex y -> ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∏ p ∈ S,(harperCoordinateFactor p.1 (u p) (eta p))⁻¹
public noncomputable def harperScheduledVaryingInverseEulerProduct
    (y start n:ℕ) (u:Fin n -> ℝ)
    (eta:HarperPrimeCube y):ℝ :=
  ∏ i:Fin n,
    harperInverseEulerBlockProduct y
      (harperScheduledPrimeBlock y (start+(i:ℕ))) (u i) eta
public noncomputable def harperScheduledDyadicOscillationEnvelope
    (d:ℕ) (c C:ℝ) (j:ℕ):ℝ :=
  4*(2:ℝ) ^ d*invLog (harperBlockEndpoint j) +
    7*harperScheduledThetaEnvelope c C j
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperCentralBandMoments
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperScheduledGaussianSlicing
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem520
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperScheduledRelativeProduct
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperScheduledOffDiagonalCDF
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperScheduledOffDiagonalBarrier
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
noncomputable section
public noncomputable def harperScheduledOffDiagonalGaussianVariance
    (y start n:ℕ) (t:ℝ) (u:Fin n -> ℝ) (i:Fin n):ℝ≥0 :=
  harperLinearBlockVarianceNNReal y
    (harperScheduledPrimeBlock y (start+(i:ℕ))) t (u i)
end
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperVarianceExplicitBarrier
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos
namespace Problem520
noncomputable section
end
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCentralBandBarrier
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos
namespace Problem520
noncomputable section
end
end Problem520
end Erdos
end
section -- Erdos.Problem1144.HarperBallotLowerComparison
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem1144
end Problem1144
end Erdos
end
section -- Erdos.Problem520.ExactEnergySmall
open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Erdos
namespace Problem520
section FractionalMoment
variable {Ω:Type*} {m0:MeasurableSpace Ω} {ν:Measure Ω}
theorem integrable_rpow_of_integrable_nonneg
    [IsFiniteMeasure ν] {W:Ω -> ℝ} (hW:Integrable W ν)
    (hWnonneg:∀ omega,0 ≤ W omega) {q:ℝ}
    (hq0:0 <= q) (hq1:q <= 1) :
    Integrable (fun omega => W omega ^ q) ν:=by
  have hnormone:Integrable (fun omega => ‖W omega‖ ^ (1:ℝ)) ν:=by
    simpa using! hW.norm
  have hnormq:=integrable_norm_rpow_of_le hW.aestronglyMeasurable
    hq0 zero_le_one hq1 hnormone
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hWnonneg _)] using! hnormq
variable {𝒜:Filtration ℕ m0} {X:ℕ -> Ω -> ℝ}
end FractionalMoment
end Problem520
end Erdos
end
section -- Erdos.Problem520.ExactCaichEnergyComparison
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.ThinSchedule
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def primeReciprocalPrefix (x:ℕ):ℝ :=
  ∑ p ∈ (x+1).primesBelow,(p:ℝ)⁻¹
public noncomputable def logLogNat (x:ℕ):ℝ :=
  Real.log (Real.log (x:ℝ))
end Problem520
end Erdos
end
section -- Erdos.Problem520.MertensProduct
open Finset MeasureTheory
open scoped BigOperators
open ArithmeticFunction
namespace Erdos
namespace Problem520
public noncomputable def mangoldtReciprocalPrefix (y:ℕ):ℝ :=
  ∑ d ∈ Finset.Ioc 0 y,Λ d / (d:ℝ)
public noncomputable def weightedPrimeReciprocalPrefix (y:ℕ):ℝ :=
  ∑ p ∈ (y+1).primesBelow,Real.log (p:ℝ) / (p:ℝ)
public noncomputable def weightedPrimeTerm (n:ℕ):ℝ :=
  if n.Prime then Real.log (n:ℝ) / (n:ℝ) else 0
public noncomputable def reciprocalNatMonoidHom:ℕ →* ℝ where
  toFun n:=(n:ℝ)⁻¹
  map_one':=by simp
  map_mul' m n:=by simp [Nat.cast_mul,mul_inv_rev,mul_comm]
public def harmonicSmoothEmbedding (y:ℕ) :
    {n // n ∈ Finset.Icc 1 y} ↪ (y+1).smoothNumbers where
  toFun n:=⟨n.1,Nat.mem_smoothNumbers_of_lt
    (Finset.mem_Icc.mp n.2).1
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.2).2)⟩
  inj' a b h:=by
    apply Subtype.ext
    exact congrArg (fun x:(y+1).smoothNumbers => (x:ℕ)) h
public def harmonicSmoothFinset (y:ℕ) :
    Finset (y+1).smoothNumbers :=
  (Finset.Icc 1 y).attach.map (harmonicSmoothEmbedding y)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperSpecialization
open Finset MeasureTheory Set
namespace Erdos
namespace Problem520
public noncomputable def harperInitialNormalizedEnergy
    (y:ℕ) (omega:Omega):ℝ :=
  (2*Real.pi)*smoothEnergy omega y / Real.log (y:ℝ)
public def HarperRademacherInitialMomentBound (C:ℝ) (Y:ℕ):Prop :=
  ∀ y:ℕ,Y ≤ y -> 2 ≤ y ->
    (∫ omega,
        harperInitialNormalizedEnergy y omega ^ ((2:ℝ) / 3) ∂μ) <=
      C / (1+logLogNat y) ^ ((1:ℝ) / 3)
public def HarperRademacherInitialMomentStatement:Prop :=
  ∃ C:ℝ,0 < C /\ ∃ Y:ℕ,2 ≤ Y /\
    HarperRademacherInitialMomentBound C Y
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperWeightedAssembly
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem520
public noncomputable def harperTwoThird:ℝ:=(2:ℝ) / 3
public def harperShellScale (n:ℕ):ℝ:=(n+1:ℕ)
public noncomputable def harperKernelShellCoefficient (n:ℕ):ℝ :=
  4 / harperShellScale n ^ 2
public noncomputable def harperLocalMomentLoss (n:ℕ):ℝ :=
  harperShellScale n ^ ((1:ℝ) / 6)
public noncomputable def harperGlobalMomentSeriesTerm (n:ℕ):ℝ :=
  harperShellScale n ^ (-(7:ℝ) / 6)
public noncomputable def truncatedHarperWeightedAssembly
    {α ι:Type*} (s:Finset ι) (shell:ι -> ℕ)
    (localEnergy:ι -> α -> ℝ) (omega:α):ℝ :=
  ∑ i ∈ s,harperKernelShellCoefficient (shell i)*localEnergy i omega
public noncomputable def truncatedHarperTwoSidedAssembly
    {α:Type*} (M:ℕ) (localEnergy:Bool -> ℕ -> α -> ℝ)
    (omega:α):ℝ :=
  truncatedHarperWeightedAssembly
    ((Finset.range M).product Finset.univ) Prod.fst
    (fun i omega ↦ localEnergy i.2 i.1 omega) omega
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperFixedFractionalMoment
open MeasureTheory Set
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperFractionalRecursion
open MeasureTheory Set
namespace Erdos
namespace Problem520
public noncomputable def harperDyadicMomentExponent (m:Nat):Real :=
  1 - 1 / (3*(2:Real) ^ m)
@[simp] theorem harperDyadicMomentExponent_zero :
    harperDyadicMomentExponent 0=harperTwoThird:=by
  norm_num [harperDyadicMomentExponent,harperTwoThird]
end Problem520
end Erdos
end
section -- Erdos.Problem1144.FractionalMomentPositiveProbability
open MeasureTheory Set
open scoped ENNReal
namespace Erdos
namespace Problem1144
public def halfMomentLargeEvent {Omega:Type*} (Z:Omega -> ℝ) (a:ℝ) :
    Set Omega :=
  {omega | a / 2 <= Z omega ^ ((1:ℝ) / 2)}
end Problem1144
end Erdos
end
section -- Erdos.Problem520.HarperParseval
open Finset MeasureTheory Set
open scoped BigOperators FourierTransform ComplexConjugate
namespace Erdos
namespace Problem520
public noncomputable def cauchyFourierSeed (u:ℝ):ℂ :=
  Complex.exp ((-(|u| / 2):ℝ):ℂ)
theorem continuous_cauchyFourierSeed :
    Continuous cauchyFourierSeed:=by
  unfold cauchyFourierSeed
  fun_prop
theorem integrable_cauchyFourierSeed :
    Integrable cauchyFourierSeed:=by
  have hleft:IntegrableOn cauchyFourierSeed (Iic (0:ℝ)):=by
    have h:=integrableOn_exp_mul_complex_Iic
      (a:=(1 / 2:ℝ)) (by norm_num) 0
    apply h.congr_fun
    intro u hu
    unfold cauchyFourierSeed
    rw [abs_of_nonpos hu]
    push_cast
    ring_nf
    exact measurableSet_Iic
  have hright:IntegrableOn cauchyFourierSeed (Ioi (0:ℝ)):=by
    have h:=integrableOn_exp_mul_complex_Ioi
      (a:=(-1 / 2:ℝ)) (by norm_num) 0
    apply h.congr_fun
    intro u hu
    unfold cauchyFourierSeed
    rw [abs_of_pos hu]
    push_cast
    ring_nf
    exact measurableSet_Ioi
  rw [<- integrableOn_univ]
  simpa only [Iic_union_Ioi] using! hleft.union hright
theorem cauchyComplexAlgebra (b:ℝ) :
    (((1 / 2:ℝ):ℂ) - (b:ℂ)*Complex.I)⁻¹ -
      (((-1 / 2:ℝ):ℂ) - (b:ℂ)*Complex.I)⁻¹ =
        ((((1 / 4:ℝ)+b ^ 2)⁻¹:ℝ):ℂ):=by
  apply Complex.ext <;>
    norm_num [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,
      Complex.div_re,Complex.div_im,<- Complex.ofReal_pow];
    field_simp;
    ring_nf
theorem fourier_cauchyFourierSeed (w:ℝ) :
    FourierTransform.fourier cauchyFourierSeed w =
      (1:ℂ) / (((1 / 4:ℝ)+(2*Real.pi*w) ^ 2:ℝ):ℂ):=by
  let leftRate:ℂ:=(1 / 2:ℝ) - (2*Real.pi*w:ℝ)*Complex.I
  let rightRate:ℂ:=(-1 / 2:ℝ) - (2*Real.pi*w:ℝ)*Complex.I
  let integrand:ℝ -> ℂ:=fun u ↦
    Complex.exp ((-2*Real.pi*u*w:ℝ)*Complex.I) •
      cauchyFourierSeed u
  have hInt:Integrable integrand:=by
    have hexp:Continuous (fun u:ℝ ↦
        Complex.exp ((-2*Real.pi*u*w:ℝ)*Complex.I)):=by
      apply Complex.continuous_exp.comp
      fun_prop
    have hmeas:AEStronglyMeasurable integrand:=by
      exact (hexp.smul continuous_cauchyFourierSeed).aestronglyMeasurable
    apply (integrable_norm_iff hmeas).mp
    convert! integrable_cauchyFourierSeed.norm using 1
    funext u
    unfold integrand
    rw [norm_smul,Complex.norm_exp]
    simp
  have hleft :
      (∫ u in Iic (0:ℝ),integrand u) =
        ∫ u in Iic (0:ℝ),Complex.exp (leftRate*u):=by
    apply setIntegral_congr_fun measurableSet_Iic
    intro u hu
    unfold integrand cauchyFourierSeed leftRate
    rw [abs_of_nonpos hu]
    simp only [smul_eq_mul,<- Complex.exp_add]
    congr 1
    push_cast
    ring
  have hright :
      (∫ u in Ioi (0:ℝ),integrand u) =
        ∫ u in Ioi (0:ℝ),Complex.exp (rightRate*u):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    unfold integrand cauchyFourierSeed rightRate
    rw [abs_of_pos hu]
    simp only [smul_eq_mul,<- Complex.exp_add]
    congr 1
    push_cast
    ring
  have hleftRate:0 < leftRate.re:=by
    norm_num [leftRate]
  have hrightRate:rightRate.re < 0:=by
    norm_num [rightRate]
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ u:ℝ,integrand u)=_
  rw [<- intervalIntegral.integral_Iic_add_Ioi
      hInt.integrableOn hInt.integrableOn,
    hleft,hright,integral_exp_mul_complex_Iic hleftRate,
    integral_exp_mul_complex_Ioi hrightRate]
  unfold leftRate rightRate
  push_cast
  simpa [Complex.exp_zero,div_eq_mul_inv,mul_assoc,mul_comm,
    mul_left_comm,pow_two] using!
    cauchyComplexAlgebra (2*Real.pi*w)
theorem integrable_fourier_cauchyFourierSeed :
    Integrable (FourierTransform.fourier cauchyFourierSeed):=by
  have hbase:Integrable (fun w:ℝ ↦ (1+w ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscale:(4*Real.pi:ℝ) ≠ 0:=by positivity
  have hscaled:=hbase.comp_mul_left' hscale
  have hreal:Integrable (fun w:ℝ ↦
      4*(1+(4*Real.pi*w) ^ 2)⁻¹) :=
    hscaled.const_mul 4
  have hcomplex:Integrable (fun w:ℝ ↦
      ((4*(1+(4*Real.pi*w) ^ 2)⁻¹:ℝ):ℂ)) :=
    hreal.ofReal
  apply hcomplex.congr
  exact ae_of_all volume fun w ↦ by
    rw [fourier_cauchyFourierSeed]
    norm_cast
    field_simp
    ring_nf
theorem integral_complexExp_mul_div_cauchyKernel (u:ℝ) :
    (∫ t:ℝ,Complex.exp ((t*u:ℝ)*Complex.I) /
        (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)) =
      (2*Real.pi:ℝ)*Complex.exp ((-(|u| / 2):ℝ):ℂ):=by
  let g:ℝ -> ℂ:=fun t ↦
    Complex.exp ((t*u:ℝ)*Complex.I) /
      (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)
  have hinv:=congrFun
    (continuous_cauchyFourierSeed.fourierInv_fourier_eq
      integrable_cauchyFourierSeed integrable_fourier_cauchyFourierSeed) u
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [fourier_cauchyFourierSeed] at hinv
  have hscaled :
      (∫ w:ℝ,g ((2*Real.pi)*w)) =
        |((2*Real.pi:ℝ)⁻¹)| • ∫ t:ℝ,g t :=
    Measure.integral_comp_mul_left g (2*Real.pi)
  have hpi:(0:ℝ) < 2*Real.pi:=by positivity
  have hmatch :
      (∫ w:ℝ,
          Complex.exp ((↑(2*Real.pi*inner ℝ w u):ℂ)*Complex.I) •
            ((1:ℂ) /
              (((1 / 4:ℝ)+(2*Real.pi*w) ^ 2:ℝ):ℂ))) =
        ∫ w:ℝ,g ((2*Real.pi)*w):=by
    apply integral_congr_ae
    exact ae_of_all volume fun w ↦ by
      change
        Complex.exp ((↑(2*Real.pi*inner ℝ w u):ℂ)*Complex.I) •
            ((1:ℂ) /
              (((1 / 4:ℝ)+(2*Real.pi*w) ^ 2:ℝ):ℂ)) =
          g ((2*Real.pi)*w)
      unfold g
      rw [show inner ℝ w u=w*u by
        change u*w=w*u
        ring]
      simp only [smul_eq_mul,one_div]
      congr 2
      . congr 2
        ring_nf
  rw [hmatch,hscaled] at hinv
  unfold cauchyFourierSeed at hinv
  rw [abs_inv,abs_of_pos hpi] at hinv
  have hmul:=congrArg (fun z:ℂ ↦ (2*Real.pi:ℝ) • z) hinv
  have hne:(2*Real.pi:ℝ) ≠ 0:=hpi.ne'
  have hcoef :
      ((2*Real.pi:ℝ):ℂ)*(((2*Real.pi:ℝ)⁻¹:ℝ):ℂ)=1:=by
    norm_cast
    exact mul_inv_cancel₀ hne
  simp only [Complex.real_smul,<- mul_assoc] at hmul
  rw [hcoef,one_mul] at hmul
  simpa only [g,Complex.real_smul] using! hmul
theorem integrable_complexExp_mul_div_cauchyKernel (u:ℝ) :
    Integrable (fun t:ℝ ↦
      Complex.exp ((t*u:ℝ)*Complex.I) /
        (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)):=by
  have hbase:Integrable (fun t:ℝ ↦ (1+t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscaled:=hbase.comp_mul_left' (show (2:ℝ) ≠ 0 by norm_num)
  have hreal:Integrable (fun t:ℝ ↦
      4*(1+(2*t) ^ 2)⁻¹):=hscaled.const_mul 4
  have hcomplex:Integrable (fun t:ℝ ↦
      ((4*(1+(2*t) ^ 2)⁻¹:ℝ):ℂ)):=hreal.ofReal
  have hden:Integrable (fun t:ℝ ↦
      (1:ℂ) / (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)):=by
    apply hcomplex.congr
    exact ae_of_all volume fun t ↦ by
      norm_cast
      field_simp
      ring_nf
  let e:ℝ -> ℂ:=fun t ↦ Complex.exp ((t*u:ℝ)*Complex.I)
  have he:Continuous e:=by
    unfold e
    fun_prop
  have hprod:=hden.bdd_mul
    (f:=e) (c:=1) he.aestronglyMeasurable
    (ae_of_all volume fun t ↦ by
      unfold e
      rw [Complex.norm_exp]
      norm_num)
  simpa [e,div_eq_mul_inv] using! hprod
theorem integral_cos_mul_div_cauchyKernel (u:ℝ) :
    (∫ t:ℝ,Real.cos (t*u) / ((1 / 4:ℝ)+t ^ 2)) =
      2*Real.pi*Real.exp (-|u| / 2):=by
  have hInt:=integrable_complexExp_mul_div_cauchyKernel u
  calc
    (∫ t:ℝ,Real.cos (t*u) / ((1 / 4:ℝ)+t ^ 2)) =
        Complex.re (∫ t:ℝ,Complex.exp ((t*u:ℝ)*Complex.I) /
          (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)):=by
      have hre:=integral_re hInt
      change
        (∫ t:ℝ,Complex.re (Complex.exp ((t*u:ℝ)*Complex.I) /
          (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ))) =
            Complex.re (∫ t:ℝ,Complex.exp ((t*u:ℝ)*Complex.I) /
              (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)) at hre
      rw [<- hre]
      apply integral_congr_ae
      exact ae_of_all volume fun t ↦ by
        change Real.cos (t*u) / ((1 / 4:ℝ)+t ^ 2) =
          (Complex.exp ((t*u:ℝ)*Complex.I) /
            (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)).re
        rw [Complex.div_re,Complex.normSq_ofReal,Complex.ofReal_re,
          Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
        have hden:(1 / 4:ℝ)+t ^ 2 ≠ 0:=by positivity
        field_simp [hden]
        ring
    _=Complex.re ((2*Real.pi:ℝ) *
          Complex.exp ((-(|u| / 2):ℝ):ℂ)) :=
      congrArg Complex.re (integral_complexExp_mul_div_cauchyKernel u)
    _=2*Real.pi*Real.exp (-|u| / 2):=by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.exp_ofReal_re,zero_mul,sub_zero]
      congr 1
      ring_nf
theorem integrable_cos_mul_div_cauchyKernel (u:ℝ) :
    Integrable (fun t:ℝ ↦
      Real.cos (t*u) / ((1 / 4:ℝ)+t ^ 2)):=by
  have h:=(integrable_complexExp_mul_div_cauchyKernel u).re
  apply h.congr
  exact ae_of_all volume fun t ↦ by
    change (Complex.exp ((t*u:ℝ)*Complex.I) /
        (((1 / 4:ℝ)+t ^ 2:ℝ):ℂ)).re =
      Real.cos (t*u) / ((1 / 4:ℝ)+t ^ 2)
    rw [Complex.div_re,Complex.normSq_ofReal,Complex.ofReal_re,
      Complex.ofReal_im,Complex.exp_ofReal_mul_I_re]
    have hden:(1 / 4:ℝ)+t ^ 2 ≠ 0:=by positivity
    field_simp [hden]
    ring
theorem exp_neg_abs_log_sub_div_sqrt_mul
    {d e:ℝ} (hd:0 < d) (he:0 < e) :
    Real.exp (-|Real.log d - Real.log e| / 2) /
        (Real.sqrt d*Real.sqrt e) =
      1 / max d e:=by
  have hsd:0 < Real.sqrt d:=Real.sqrt_pos.2 hd
  have hse:0 < Real.sqrt e:=Real.sqrt_pos.2 he
  by_cases hde:d <= e
  . have hlog:Real.log d <= Real.log e :=
      Real.strictMonoOn_log.monotoneOn hd he hde
    rw [max_eq_right hde,abs_of_nonpos (sub_nonpos.mpr hlog)]
    have hexp :
        Real.exp (-(Real.log e - Real.log d) / 2) =
          Real.sqrt d / Real.sqrt e:=by
      rw [show -(Real.log e - Real.log d) / 2 =
          Real.log (Real.sqrt d) - Real.log (Real.sqrt e) by
        rw [Real.log_sqrt hd.le,Real.log_sqrt he.le]
        ring]
      rw [Real.exp_sub,Real.exp_log hsd,Real.exp_log hse]
    rw [show - -(Real.log d - Real.log e) / 2 =
        -(Real.log e - Real.log d) / 2 by ring,hexp]
    field_simp [hsd.ne',hse.ne']
    rw [Real.sq_sqrt he.le]
  . have hed:e <= d:=le_of_not_ge hde
    have hlog:Real.log e <= Real.log d :=
      Real.strictMonoOn_log.monotoneOn he hd hed
    rw [max_eq_left hed,abs_of_nonneg (sub_nonneg.mpr hlog)]
    have hexp :
        Real.exp (-(Real.log d - Real.log e) / 2) =
          Real.sqrt e / Real.sqrt d:=by
      rw [show -(Real.log d - Real.log e) / 2 =
          Real.log (Real.sqrt e) - Real.log (Real.sqrt d) by
        rw [Real.log_sqrt he.le,Real.log_sqrt hd.le]
        ring]
      rw [Real.exp_sub,Real.exp_log hse,Real.exp_log hsd]
    rw [hexp]
    field_simp [hsd.ne',hse.ne']
    rw [Real.sq_sqrt hd.le]
theorem integral_finiteDirichletCosineDensity
    {ι:Type*} [DecidableEq ι] (s:Finset ι)
    (a d:ι -> ℝ) (hd:∀ i ∈ s,0 < d i) :
    (∫ t:ℝ,
        (∑ i ∈ s,∑ j ∈ s,
          (a i*a j / (Real.sqrt (d i)*Real.sqrt (d j))) *
            Real.cos (t*(Real.log (d i) - Real.log (d j)))) /
          ((1 / 4:ℝ)+t ^ 2)) =
      2*Real.pi *
        ∑ i ∈ s,∑ j ∈ s,a i*a j / max (d i) (d j):=by
  let term:ι -> ι -> ℝ -> ℝ:=fun i j t ↦
    (a i*a j / (Real.sqrt (d i)*Real.sqrt (d j))) *
      (Real.cos (t*(Real.log (d i) - Real.log (d j))) /
        ((1 / 4:ℝ)+t ^ 2))
  have hterm (i:ι) (hi:i ∈ s) (j:ι) (hj:j ∈ s) :
      Integrable (term i j):=by
    exact (integrable_cos_mul_div_cauchyKernel
      (Real.log (d i) - Real.log (d j))).const_mul _
  calc
    (∫ t:ℝ,
        (∑ i ∈ s,∑ j ∈ s,
          (a i*a j / (Real.sqrt (d i)*Real.sqrt (d j))) *
            Real.cos (t*(Real.log (d i) - Real.log (d j)))) /
          ((1 / 4:ℝ)+t ^ 2)) =
        ∫ t:ℝ,∑ i ∈ s,∑ j ∈ s,term i j t:=by
      congr 1
      funext t
      unfold term
      simp_rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _=∑ i ∈ s,∑ j ∈ s,∫ t:ℝ,term i j t:=by
      rw [integral_finsetSum s]
      . apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum s (hterm i hi)]
      . intro i hi
        exact integrable_finsetSum s (hterm i hi)
    _=∑ i ∈ s,∑ j ∈ s,
        (a i*a j / (Real.sqrt (d i)*Real.sqrt (d j))) *
          (2*Real.pi *
            Real.exp (-|Real.log (d i) - Real.log (d j)| / 2)):=by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold term
      rw [integral_const_mul,integral_cos_mul_div_cauchyKernel]
    _=2*Real.pi *
        ∑ i ∈ s,∑ j ∈ s,a i*a j / max (d i) (d j):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hk:=exp_neg_abs_log_sub_div_sqrt_mul (hd i hi) (hd j hj)
      calc
        a i*a j / (Real.sqrt (d i)*Real.sqrt (d j)) *
            (2*Real.pi *
              Real.exp (-|Real.log (d i) - Real.log (d j)| / 2)) =
            2*Real.pi*(a i*a j) *
              (Real.exp (-|Real.log (d i) - Real.log (d j)| / 2) /
                (Real.sqrt (d i)*Real.sqrt (d j))):=by ring
        _=2*Real.pi*(a i*a j) *
              (1 / max (d i) (d j)):=by rw [hk]
        _=2*Real.pi*(a i*a j / max (d i) (d j)):=by ring
public noncomputable def harperDirichletPolynomial
    (y:ℕ) (omega:Omega) (t:ℝ):ℂ :=
  ∑ S ∈ (y+1).primesBelow.powerset,
    ((freshCharacter omega S /
        Real.sqrt (freshProduct S:ℝ):ℝ):ℂ) *
      Complex.exp ((t*Real.log (freshProduct S:ℝ):ℝ) *
        Complex.I)
public noncomputable def harperComplexEulerFactor
    (omega:Omega) (p:ℕ) (t:ℝ):ℂ :=
  1+(((ε omega p / Real.sqrt (p:ℝ):ℝ):ℂ) *
    Complex.exp ((t*Real.log (p:ℝ):ℝ)*Complex.I))
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperParsevalAssembly
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public def harperEulerUnitInterval (positive:Bool) (n:ℕ):Set ℝ :=
  if positive then Ico (n:ℝ) ((n+1:ℕ):ℝ)
  else Ioc (-((n+1:ℕ):ℝ)) (-(n:ℝ))
public noncomputable def harperEulerLocalEnergy
    (y:ℕ) (positive:Bool) (n:ℕ) (omega:Omega):ℝ :=
  (∫ t in harperEulerUnitInterval positive n,
      harperEulerDensity y omega t) / Real.log (y:ℝ)
public def harperEulerTailSet (M:ℕ):Set ℝ :=
  Iic (-((M:ℕ):ℝ)) ∪ Ici (M:ℝ)
public noncomputable def harperEulerTailRemainder
    (y M:ℕ) (omega:Omega):ℝ :=
  (∫ t in harperEulerTailSet M,
      harperEulerDensity y omega t / ((1 / 2:ℝ) ^ 2+t ^ 2)) /
    Real.log (y:ℝ)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperParsevalTail
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public noncomputable def harperEulerDensityUniformBound (y:ℕ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,
    (1+(p:ℝ)⁻¹+2 / Real.sqrt (p:ℝ))
public noncomputable def harperEulerTailMass
    (y M:ℕ) (omega:Omega):ℝ :=
  ∫ t in harperEulerTailSet M,
    harperEulerDensity y omega t / ((1 / 2:ℝ) ^ 2+t ^ 2)
public noncomputable def harperExplicitMertensConstant:ℝ :=
  Real.exp
    (1 - Real.log (Real.log 2) +
      2*(Real.log 4+4) / Real.log 2)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperTiltedOmega
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public def harperPrimeRestriction (y:ℕ):Omega -> HarperPrimeCube y :=
  fun omega p ↦ omega p.1
@[simp] theorem harperPrimeRestriction_apply
    (y:ℕ) (omega:Omega) (p:HarperPrimeIndex y) :
    harperPrimeRestriction y omega p=omega p.1:=rfl
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperRestrictedLocalFirstMoment
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperRestrictedVerticalSet
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def normalizedHarperEulerSetMass
    (y:Nat) (I:Set Real) (omega:Omega):Real :=
  ∫ t in I,normalizedHarperEulerDensity y omega t
public noncomputable def harperEulerSetEnergy
    (y:Nat) (I:Set Real) (omega:Omega):Real :=
  (∫ t in I,harperEulerDensity y omega t) / Real.log (y:Real)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperDyadicBands
open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public noncomputable def harperDyadicRadius (d:Nat):Real :=
  1 / (2:Real) ^ (d+1)
public noncomputable def harperSignedDyadicBand
    (positive:Bool) (d:Nat):Set Real :=
  if positive then Ioc (harperDyadicRadius (d+1)) (harperDyadicRadius d)
  else Ico (-harperDyadicRadius d) (-harperDyadicRadius (d+1))
public noncomputable def harperDyadicCore (m:Nat):Set Real :=
  Icc (-harperDyadicRadius m) (harperDyadicRadius m)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperDyadicEnergyAssembly
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCentralUnitAssembly
open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public noncomputable def harperOuterCentralBand
    (positive:Bool):Set ℝ :=
  if positive then Ioc (1 / 2:ℝ) 1
  else Ico (-1:ℝ) (-(1 / 2:ℝ))
public def harperCentralUnitSet:Set ℝ:=Icc (-1) 1
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperVerticalMesh
open Finset Set
namespace Erdos.Problem520
public def harperVerticalMeshSpacing (δ:ℝ) (j:ℕ):ℝ :=
  ((2 ^ j:ℕ):ℝ)*δ
public noncomputable def harperRoundDown (spacing t:ℝ):ℝ :=
  (⌊t / spacing⌋:ℝ)*spacing
public noncomputable def harperVerticalMeshPoint (δ:ℝ) (j:ℕ) (t:ℝ):ℝ :=
  harperRoundDown (harperVerticalMeshSpacing δ j) t
public noncomputable def harperVerticalMeshGrid
    (δ:ℝ) (j N:ℕ):Finset ℝ :=
  (Finset.Icc (-(N:ℤ)) (N:ℤ)).image
    (fun z:ℤ ↦ (z:ℝ)*harperVerticalMeshSpacing δ j)
public noncomputable def harperVerticalMeshGridOn
    (δ:ℝ) (j:ℕ) (R:ℝ):Finset ℝ :=
  harperVerticalMeshGrid δ j
    ⌈R / harperVerticalMeshSpacing δ j⌉₊
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperScheduledVerticalMesh
open Finset Set
namespace Erdos.Problem520
public def harperScheduledVerticalMeshRefinement (m:ℕ):ℕ :=
  2 ^ (2*Nat.clog 2 m)
public def harperScheduledVerticalMeshDenominator (start n:ℕ):ℕ :=
  2048*harperScheduledVerticalMeshRefinement n*2 ^ (start+n)
public noncomputable def harperScheduledVerticalMeshFinestSpacing
    (start n:ℕ):ℝ :=
  (harperScheduledVerticalMeshDenominator start n:ℝ)⁻¹
public def harperScheduledVerticalReverseLevel {n:ℕ} (i:Fin n):ℕ :=
  n - 1 - i.val +
    (2*Nat.clog 2 n - 2*Nat.clog 2 (i.val+1))
public def harperScheduledVerticalPrefixLevel (n m:ℕ):ℕ :=
  n - m+(2*Nat.clog 2 n - 2*Nat.clog 2 m)
public noncomputable def harperScheduledVerticalCheckpoint
    (start n:ℕ) (t:ℝ) (i:Fin n):ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalReverseLevel i) t
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperPrefixGoodEvent
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem520
public def harperPathPrefix {α:Type*} {n m:ℕ} (hm:m <= n)
    (u:Fin n -> α):Fin m -> α :=
  fun i ↦ u ⟨i.val,i.isLt.trans_le hm⟩
public noncomputable def harperScheduledVerticalPrefixPath
    (start n m:ℕ) (t:ℝ):Fin m -> ℝ :=
  fun i ↦ harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (n - 1 - i.val +
      (2*Nat.clog 2 n - 2*Nat.clog 2 (i.val+1))) t
public def harperScheduledVerticalPrefixDenominator
    (start _n m:ℕ):ℕ :=
  2048*harperScheduledVerticalMeshRefinement m*2 ^ (start+m)
public noncomputable def harperScheduledVerticalPrefixFinestCheckpoint
    (start n m:ℕ) (t:ℝ):ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalPrefixLevel n m) t
public noncomputable def harperScheduledVerticalPrefixGrid
    (start n m M:ℕ):Finset ℝ :=
  harperVerticalMeshGrid
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalPrefixLevel n m)
    (M*harperScheduledVerticalPrefixDenominator start n m)
public noncomputable def harperScheduledVerticalPrefixFamily
    (start n m M:ℕ):Finset (Fin m -> ℝ) :=
  (harperScheduledVerticalPrefixGrid start n m M).image
    (harperScheduledVerticalPrefixPath start n m)
public noncomputable def harperPrefixScheduledVaryingEulerEnergy
    (y start m:ℕ) (u:Fin m -> ℝ) (eta:HarperPrimeCube y):ℝ :=
  harperScheduledVaryingEulerEnergy y start m u eta
public noncomputable def harperPrefixScheduledVaryingEulerReciprocal
    (y start m:ℕ) (u:Fin m -> ℝ) (eta:HarperPrimeCube y):ℝ :=
  (harperPrefixScheduledVaryingEulerEnergy y start m u eta)⁻¹
public noncomputable def harperPrefixEulerNormalizer
    (y start m:ℕ):ℝ :=
  ∏ p ∈ harperScheduledPrimeRangeFrom y start m,
    (1+(p.1:ℝ)⁻¹)
public noncomputable def harperPrefixEulerReciprocalFirstMoment
    (y start m:ℕ) (u:Fin m -> ℝ):ℝ :=
  ∫ eta,harperPrefixScheduledVaryingEulerReciprocal y start m u eta
    ∂ harperFairCubeLaw y
public def harperPrefixEnergyWindowFailure
    (y start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ) :
    Set (HarperPrimeCube y) :=
  ⋃ m ∈ Finset.Icc 1 n,
    ⋃ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      ({eta | harperPrefixScheduledVaryingEulerEnergy
          y start m u eta < lower m u} ∪
        {eta | upper m u < harperPrefixScheduledVaryingEulerEnergy
          y start m u eta})
public def harperPrefixEnergyWindowGoodSet
    (y start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ) :
    Set (HarperPrimeCube y) :=
  (harperPrefixEnergyWindowFailure y start n M lower upper)ᶜ
@[simp] theorem mem_harperPrefixEnergyWindowGoodSet
    (y start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ)
    (eta:HarperPrimeCube y) :
    eta ∈ harperPrefixEnergyWindowGoodSet y start n M lower upper <->
      ∀ m:ℕ,m ∈ Finset.Icc 1 n ->
        ∀ u:Fin m -> ℝ,
          u ∈ harperScheduledVerticalPrefixFamily start n m M ->
            lower m u <=
                harperPrefixScheduledVaryingEulerEnergy y start m u eta /\
              harperPrefixScheduledVaryingEulerEnergy y start m u eta <=
                upper m u:=by
  simp [harperPrefixEnergyWindowGoodSet,
    harperPrefixEnergyWindowFailure,not_lt]
public noncomputable def harperPrefixEnergyWindowExactBudget
    (y start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ):ℝ :=
  ∑ m ∈ Finset.Icc 1 n,
    ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      (harperPrefixEulerNormalizer y start m / upper m u +
        harperPrefixEulerReciprocalFirstMoment y start m u*lower m u)
public noncomputable def harperPrefixEnergyWindowFirstMomentBudget
    (start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ)
    (upperFirstMoment:ℕ -> ℝ)
    (inverseFirstMoment:(m:ℕ) -> (Fin m -> ℝ) -> ℝ):ℝ :=
  ∑ m ∈ Finset.Icc 1 n,
    ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      (upperFirstMoment m / upper m u +
        inverseFirstMoment m u*lower m u)
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperOmegaGoodEvent
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public def harperOmegaPrefixEnergyWindowGoodEvent
    (y start n M:ℕ)
    (lower upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ):Set Omega :=
  harperPrimeRestriction y ⁻¹'
    harperPrefixEnergyWindowGoodSet y start n M lower upper
theorem memLp_rpow_of_integrable_rpow
    {α:Type*} [MeasurableSpace α] {ν:Measure α}
    {Z:α -> ℝ} {q r:ℝ}
    (hq:0 < q) (hr:0 < r)
    (hZ:Integrable Z ν) (hZnonneg:∀ omega,0 ≤ Z omega)
    (hZr:Integrable (fun omega ↦ Z omega ^ r) ν) :
    MemLp (fun omega ↦ Z omega ^ q)
      (ENNReal.ofReal (r / q)) ν:=by
  have hmemZ:MemLp Z (ENNReal.ofReal r) ν:=by
    apply (integrable_norm_rpow_iff hZ.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hr.le]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hZnonneg _)] using! hZr
  have hpow:=hmemZ.norm_rpow_div (ENNReal.ofReal q)
  have hfun :
      (fun omega ↦ ‖Z omega‖ ^ (ENNReal.ofReal q).toReal) =
        fun omega ↦ Z omega ^ q:=by
    funext omega
    rw [ENNReal.toReal_ofReal hq.le,Real.norm_eq_abs,
      abs_of_nonneg (hZnonneg omega)]
  rw [hfun] at hpow
  rw [ENNReal.ofReal_div_of_pos hq]
  exact hpow
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperWeightedRecursion
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def harperDyadicMomentGap (m:ℕ):ℝ :=
  1 - harperDyadicMomentExponent m
public noncomputable def harperDyadicBadHolderExponent (m:ℕ):ℝ :=
  1 - harperDyadicMomentExponent m /
    harperDyadicMomentExponent (m+1)
public noncomputable def harperDyadicMomentWeight (N:ℝ) (m:ℕ):ℝ :=
  (((harperDyadicMomentGap m)*N)⁻¹) ^
    (harperDyadicMomentExponent m)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperAbstractMomentRecursion
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperDirectMomentRecursion
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperBlockAvailability
namespace Erdos
namespace Problem520
public def harperAvailableLogScale (y:ℕ):ℕ :=
  Nat.log 2 (Nat.log 2 y)
public def harperEconomicalStart (J h:ℕ):ℕ :=
  J+h
public def harperEconomicalPathLength (y J h:ℕ):ℕ :=
  harperAvailableLogScale y - (harperEconomicalStart J h+4)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEconomicalTruncation
namespace Erdos
namespace Problem520
public def harperEconomicalVerticalTruncation (y:ℕ):ℕ :=
  harperAvailableLogScale y / 8
public def harperEconomicalShellStart (J shell:ℕ):ℕ :=
  harperEconomicalStart J (Nat.clog 2 (shell+2))
public def harperEconomicalShellPathLength (y J shell:ℕ):ℕ :=
  harperEconomicalPathLength y J (Nat.clog 2 (shell+2))
public def harperEconomicalCentralDepth (y:ℕ):ℕ :=
  harperAvailableLogScale y / 8
public def harperEconomicalCentralStart (J depth:ℕ):ℕ :=
  harperEconomicalStart J depth
public def harperEconomicalCentralPathLength (y J depth:ℕ):ℕ :=
  harperEconomicalPathLength y J depth
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEconomicalScaleComparison
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEconomicalMomentIteration
namespace Erdos
namespace Problem520
public noncomputable def harperCentralDyadicBudgetTerm
    (a b:ℝ) (d:ℕ):ℝ :=
  let z:=(1 / 2:ℝ) ^ (d+2)*(a*((d:ℝ)+1)+b)
  z ^ harperTwoThird+z
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperEconomicalLocalGeometry
open MeasureTheory Set
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperVaryingLogPath
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public noncomputable def harperScheduledLogBlockVectorVarying
    (y start n:Nat) (u:Fin n -> Real) :
    HarperPrimeCube y -> (Fin n -> Real) :=
  fun eta i => harperLogBlockSum y
    (harperScheduledPrimeBlock y (start+(i:Nat))) (u i) eta
public noncomputable def harperScheduledCenteredBlockVectorVarying
    (y start n:Nat) (t:Real) (u:Fin n -> Real) :
    HarperPrimeCube y -> (Fin n -> Real) :=
  fun eta i => harperCenteredLinearPrimeBlockSum y
    (harperScheduledPrimeBlock y (start+(i:Nat))) t (u i) eta
public noncomputable def harperScheduledMainMeanVectorVarying
    (y start n:Nat) (t:Real) (u:Fin n -> Real):Fin n -> Real :=
  fun i => harperLogMainBlockMean y
    (harperScheduledPrimeBlock y (start+(i:Nat))) t (u i)
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperTiltedVaryingBarrier
open Finset MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGoodEventBarrierBridge
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem520
theorem harperPathPartialSum_eq_sum_prefix
    {n:ℕ} (v:Fin n -> ℝ) (k:Fin n) :
    harperPathPartialSum v k =
      ∑ i:Fin (k.val+1),
        harperPathPrefix (show k.val+1 <= n by omega) v i:=by
  let toPrefix:{i:Fin n // i ∈ Finset.Iic k} -> Fin (k.val+1):=fun i ↦
    ⟨i.1.val,by
      have hi:i.1 <= k:=Finset.mem_Iic.mp i.2
      omega⟩
  let fromPrefix:Fin (k.val+1) -> {i:Fin n // i ∈ Finset.Iic k}:=fun j ↦
    ⟨⟨j.val,by omega⟩,by
      rw [Finset.mem_Iic]
      exact Fin.mk_le_mk.mpr (by omega)⟩
  let e:{i:Fin n // i ∈ Finset.Iic k} ≃ Fin (k.val+1) :=
    ⟨toPrefix,fromPrefix,by
      intro i
      apply Subtype.ext
      apply Fin.ext
      rfl,by
      intro j
      apply Fin.ext
      rfl⟩
  unfold harperPathPartialSum
  calc
    (∑ i ∈ Finset.Iic k,v i) =
        ∑ i:{i:Fin n // i ∈ Finset.Iic k},v i :=
      (Finset.sum_coe_sort (Finset.Iic k) v).symm
    _=∑ i:Fin (k.val+1),
        harperPathPrefix (show k.val+1 <= n by omega) v i:=by
      apply Fintype.sum_equiv e
      intro i
      rfl
public noncomputable def harperScheduledVerticalPrefixAt
    (start n:ℕ) (t:ℝ) (k:Fin n):Fin (k.val+1) -> ℝ :=
  harperScheduledVerticalPrefixPath start n (k.val+1) t
public noncomputable def harperScheduledVerticalCumulativeDrift
    (y start n:ℕ) (t:ℝ) (k:Fin n):ℝ :=
  ∑ i ∈ Finset.Iic k,
    harperScheduledMainMeanVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t) i
public noncomputable def harperScheduledLogTaylorAllowance (start:ℕ):ℝ :=
  (4 / 3:ℝ) *
    (Real.sqrt (harperBlockEndpoint start:ℝ))⁻¹
public noncomputable def harperPrefixEnergyRelaxedLowerBarrier
    (y start n:ℕ) (t:ℝ)
    (lower:(m:ℕ) -> (Fin m -> ℝ) -> ℝ) (k:Fin n):ℝ :=
  Real.log
      (lower (k.val+1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    harperScheduledVerticalCumulativeDrift y start n t k -
    harperScheduledLogTaylorAllowance start
public noncomputable def harperPrefixEnergyRelaxedUpperBarrier
    (y start n:ℕ) (t:ℝ)
    (upper:(m:ℕ) -> (Fin m -> ℝ) -> ℝ) (k:Fin n):ℝ :=
  Real.log
      (upper (k.val+1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    harperScheduledVerticalCumulativeDrift y start n t k +
    harperScheduledLogTaylorAllowance start
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperTiltedModerateTail
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperExplicitPrefixWindows
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem520
public noncomputable def harperPrefixInverseEulerNormalizer
    (y start m:ℕ) (u:Fin m -> ℝ):ℝ :=
  ∏ i:Fin m,∏ p ∈ harperScheduledPrimeBlock y (start+(i:ℕ)),
    harperInverseEulerPrimeMoment p.1 (u i)
public noncomputable def harperExplicitPrefixLowerWindow
    (y start:ℕ) (height:ℕ -> ℝ)
    (m:ℕ) (u:Fin m -> ℝ):ℝ :=
  Real.exp (-2*height m) /
    harperPrefixInverseEulerNormalizer y start m u
public noncomputable def harperExplicitPrefixUpperWindow
    (y start:ℕ) (height:ℕ -> ℝ)
    (m:ℕ) (_u:Fin m -> ℝ):ℝ :=
  harperPrefixEulerNormalizer y start m*Real.exp (2*height m)
public def harperExplicitPrefixEntropyCoefficient (M:ℕ):ℕ :=
  4096*M+1
public noncomputable def harperExplicitPrefixEntropyHeight
    (start M:ℕ) (B:ℝ) (m:ℕ):ℝ :=
  Real.log
      (((4*harperExplicitPrefixEntropyCoefficient M *
        harperScheduledVerticalMeshRefinement m *
        2 ^ (start+m)*(m+1) ^ 2:ℕ):ℝ)) / 2+B
public noncomputable def harperExplicitPrefixEntropyBase
    (start M:ℕ):ℝ :=
  Real.log 4 / 2 +
    Real.log (harperExplicitPrefixEntropyCoefficient M:ℝ) / 2 +
    Real.log 4 / 2 +
    (start:ℝ)*Real.log 2 / 2
public noncomputable def harperExplicitPrefixLowerBarrier
    (y start n:ℕ) (t:ℝ) (height driftUpper:ℕ -> ℝ)
    (k:Fin n):ℝ :=
  Real.log
      (harperExplicitPrefixLowerWindow y start height (k.val+1)
        (harperScheduledVerticalPrefixAt start n t k)) / 2 -
    driftUpper (k.val+1) -
    harperScheduledLogTaylorAllowance start
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperEntropyLossArithmetic
namespace Erdos
namespace Problem520
public noncomputable def harperShellEntropyLossConstant (J:ℕ):ℝ :=
  Real.log 4+Real.log 4097 / 2 +
    (J:ℝ)*Real.log 2 / 2+Real.log 2+6
public noncomputable def harperCentralEntropyLinearConstant (J:ℕ):ℝ :=
  Real.log 4+Real.log 4097 / 2 +
    (J:ℝ)*Real.log 2 / 2
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperMovingHeightMoments
open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperMovingHeightCumulative
open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperMovingHeightVerticalCumulative
open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperMovingHeightUniformConstants
open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
noncomputable section
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
end
section -- Erdos.Problem520.HarperPositiveLogRestrictedRecursion
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem520
public noncomputable def harperPrefixPositiveLogBarrier
    {n:ℕ} (x:ℝ) (k:Fin n):ℝ :=
  x+8*Real.log ((k.val+2:ℕ):ℝ)
public def harperPrefixGoodPositiveLogWitnessEvent
    (y start n:ℕ) (t x:ℝ) (lower:Fin n -> ℝ) :
    Set (HarperPrimeCube y) :=
  (harperScheduledCenteredBlockVectorVarying y start n t
      (harperScheduledVerticalCheckpoint start n t)) ⁻¹'
    harperPartialSumBarrierSet lower (harperPrefixPositiveLogBarrier x)
public noncomputable def harperExplicitPrefixPositiveLogOffset
    (start M:ℕ) (B E D:ℝ):ℝ :=
  harperExplicitPrefixEntropyBase start M+B+E / 2+D +
    harperScheduledLogTaylorAllowance start
public noncomputable def harperExplicitPrefixPositiveLogLowerBarrier
    (y start n M:ℕ) (B D t:ℝ) (k:Fin n):ℝ :=
  harperExplicitPrefixLowerBarrier y start n t
    (harperExplicitPrefixEntropyHeight start M B)
    (fun m ↦ (m:ℝ)*Real.log 2+D) k
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperPositiveLogDyadicRecursion
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos.Problem520
public noncomputable def harperPositiveLogDyadicGoodConstant
    (V K X C:ℝ):ℝ :=
  max 1 (harperExplicitMertensConstant*V*K*(X+C))
public noncomputable def harperPositiveLogDyadicSmallGoodConstant
    (V K X C:ℝ):ℝ :=
  let Q:=harperExplicitMertensConstant*V*K*(X+C)
  Q ^ harperTwoThird+Q
end Erdos.Problem520
end


-- === SRC: erdos-1144.R2.H2.R1.H2.R1.H2.R1.lean ===
section -- Erdos.Problem520.HarperTiltedLargeCoordinate
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos.Problem520
public noncomputable def harperLinearPrimeHoeffdingProxy
    (p:ℕ) (u:ℝ):ℝ≥0 :=
  ⟨(Real.cos (u*Real.log (p:ℝ)) /
      Real.sqrt (p:ℝ)) ^ 2,sq_nonneg _⟩
@[simp] theorem coe_harperLinearPrimeHoeffdingProxy
    (p:ℕ) (u:ℝ) :
    (harperLinearPrimeHoeffdingProxy p u:ℝ) =
      (Real.cos (u*Real.log (p:ℝ)) /
        Real.sqrt (p:ℝ)) ^ 2:=rfl
public noncomputable def harperLinearBlockHoeffdingProxy
    (y:ℕ) (S:Finset (HarperPrimeIndex y)) (u:ℝ):ℝ≥0 :=
  ∑ p ∈ S,harperLinearPrimeHoeffdingProxy p.1 u
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperCentralPositiveLogCells
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos.Problem520
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperGlobalSlicing
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianEnvelopeMixture
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def harperGaussianEnvelopeVariance
    {n:ℕ} (variance:Fin n -> ℝ≥0) (s:Finset (Fin n))
    (i:Fin n):ℝ≥0 :=
  if i ∈ s then 1 else variance i
public noncomputable def harperGaussianEnvelopeWeight
    {n:ℕ} (w:Fin n -> ℝ≥0) (s:Finset (Fin n)):ℝ≥0 :=
  (∏ i ∈ s,w i)*∏ i ∈ sᶜ,(1+w i)
public noncomputable def harperGaussianEnvelopeComponent
    {n:ℕ} (variance:Fin n -> ℝ≥0) (s:Finset (Fin n)) :
    Measure (Fin n -> ℝ) :=
  Measure.pi (fun i ↦ gaussianReal 0
    (harperGaussianEnvelopeVariance variance s i))
public noncomputable instance instIsProbabilityMeasureHarperGaussianEnvelopeComponent
    {n:ℕ} (variance:Fin n -> ℝ≥0) (s:Finset (Fin n)) :
    IsProbabilityMeasure (harperGaussianEnvelopeComponent variance s):=by
  unfold harperGaussianEnvelopeComponent
  infer_instance
public noncomputable def harperGaussianEnvelopeMixture
    {n:ℕ} (variance w:Fin n -> ℝ≥0):Measure (Fin n -> ℝ) :=
  ∑ s:Finset (Fin n),
    harperGaussianEnvelopeWeight w s •
      harperGaussianEnvelopeComponent variance s
public noncomputable instance instIsFiniteMeasureHarperGaussianEnvelopeMixture
    {n:ℕ} (variance w:Fin n -> ℝ≥0) :
    IsFiniteMeasure (harperGaussianEnvelopeMixture variance w):=by
  unfold harperGaussianEnvelopeMixture
  infer_instance
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperGaussianLogBallot
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
noncomputable section
public abbrev GaussianMovingStep:=ℝ≥0 × ℝ
public def gaussianMovingWalkSurvives :
    (steps:List GaussianMovingStep) ->
      ℝ -> (Fin steps.length -> ℝ) -> Prop
  | [],_x,_omega => True
  | step :: steps,x,omega =>
      omega 0 <= x+step.2 /\
        gaussianMovingWalkSurvives steps (x+step.2 - omega 0)
          (fun i ↦ omega i.succ)
public def gaussianMovingWalkSurvivalSet
    (steps:List GaussianMovingStep) (x:ℝ) :
    Set (Fin steps.length -> ℝ) :=
  {omega | gaussianMovingWalkSurvives steps x omega}
public def gaussianMovingWalkMeasure (steps:List GaussianMovingStep) :
    Measure (Fin steps.length -> ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (steps.get i).1
public instance (steps:List GaussianMovingStep) :
    IsProbabilityMeasure (gaussianMovingWalkMeasure steps):=by
  unfold gaussianMovingWalkMeasure
  infer_instance
public def gaussianMovingWalkTerminalDistance
    (steps:List GaussianMovingStep) (x:ℝ)
    (omega:Fin steps.length -> ℝ):ℝ :=
  x+(steps.map Prod.snd).sum - ∑ i,omega i
public def gaussianMovingWalkKilledPayoff
    (f:ℝ -> ℝ):(steps:List GaussianMovingStep) ->
      ℝ -> (Fin steps.length -> ℝ) -> ℝ
  | [],x,_omega => f x
  | step :: steps,x,omega =>
      if omega 0 <= x+step.2 then
        gaussianMovingWalkKilledPayoff f steps
          (x+step.2 - omega 0) (fun i ↦ omega i.succ)
      else 0
public noncomputable def gaussianMovingKilledExpectation :
    (steps:List GaussianMovingStep) -> (ℝ -> ℝ) -> ℝ -> ℝ
  | [],f,x => f x
  | step :: steps,f,x =>
      ∫ z in Iic (x+step.2),
        gaussianMovingKilledExpectation steps f (x+step.2 - z)
        ∂ gaussianReal 0 step.1
@[simp] theorem gaussianMovingKilledExpectation_cons
    (step:GaussianMovingStep) (steps:List GaussianMovingStep)
    (f:ℝ -> ℝ) (x:ℝ) :
    gaussianMovingKilledExpectation (step :: steps) f x =
      ∫ z in Iic (x+step.2),
        gaussianMovingKilledExpectation steps f (x+step.2 - z)
        ∂ gaussianReal 0 step.1:=rfl
public noncomputable def gaussianMovingWalkSurvivalProbability
    (steps:List GaussianMovingStep) (x:ℝ):ℝ :=
  gaussianMovingKilledExpectation steps (fun _ ↦ 1) x
public noncomputable def gaussianMovingWalkAffineMoment
    (steps:List GaussianMovingStep) (x:ℝ):ℝ :=
  gaussianMovingKilledExpectation steps (fun y ↦ y+2) x
public def harperPositiveLogIncrement (j:ℕ):ℝ :=
  8*Real.log ((j+2:ℕ):ℝ) -
    8*Real.log ((j+1:ℕ):ℝ)
public def harperPositiveLogSteps (variance:ℕ -> ℝ≥0)
    (start length:ℕ):List GaussianMovingStep :=
  (List.range' start length).map
    (fun j ↦ (variance j,harperPositiveLogIncrement j))
@[simp] theorem harperPositiveLogSteps_length
    (variance:ℕ -> ℝ≥0) (start length:ℕ) :
    (harperPositiveLogSteps variance start length).length=length:=by
  simp [harperPositiveLogSteps]
@[simp] theorem harperPositiveLogSteps_zero
    (variance:ℕ -> ℝ≥0) (start:ℕ) :
    harperPositiveLogSteps variance start 0=[]:=by
  simp [harperPositiveLogSteps]
public def gaussianMovingWalkAbsoluteBarrier
    (steps:List GaussianMovingStep) (B:ℝ):Fin steps.length -> ℝ :=
  fun i ↦ B+((steps.take (i.val+1)).map Prod.snd).sum
@[simp] theorem gaussianMovingWalkAbsoluteBarrier_cons_zero
    (step:GaussianMovingStep) (steps:List GaussianMovingStep) (B:ℝ) :
    gaussianMovingWalkAbsoluteBarrier (step :: steps) B 0=B+step.2:=by
  simp [gaussianMovingWalkAbsoluteBarrier]
@[simp] theorem gaussianMovingWalkAbsoluteBarrier_cons_succ
    (step:GaussianMovingStep) (steps:List GaussianMovingStep) (B:ℝ)
    (i:Fin steps.length) :
    gaussianMovingWalkAbsoluteBarrier (step :: steps) B i.succ =
      gaussianMovingWalkAbsoluteBarrier steps (B+step.2) i:=by
  simp [gaussianMovingWalkAbsoluteBarrier,List.take_succ_cons]
  ring
public def harperExtendFinVariance {n:ℕ} (variance:Fin n -> ℝ≥0):ℕ -> ℝ≥0 :=
  fun j ↦ if hj:j < n then variance ⟨j,hj⟩ else 1 / 4
@[simp] theorem harperExtendFinVariance_apply_fin
    {n:ℕ} (variance:Fin n -> ℝ≥0) (i:Fin n) :
    harperExtendFinVariance variance i.val=variance i:=by
  simp only [harperExtendFinVariance,dif_pos i.isLt]
end
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperMovingHeightPositiveLogCells
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos.Problem520
end Erdos.Problem520
end
section -- Erdos.Problem520.HarperTiltedPositiveLogBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def harperTiltedPositiveLogProbabilityBound
    (n:ℕ) (x:ℝ):ℝ :=
  Real.exp 4 *
    (44000000*(x+3) / Real.sqrt (n:ℝ))
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCentralMomentIteration
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
public noncomputable def harperTiltedPositiveLogSlope:ℝ :=
  Real.exp 4*44000000
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperMovingHeightMomentIteration
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperUnconditionalFinalAssembly
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem520
public def HarperEconomicalLocalMomentBound (C:ℝ) (J:ℕ):Prop :=
  ∀ y:ℕ,8*(J+2) ≤ harperAvailableLogScale y -> 4 ≤ y ->
    ∀ positive shell,shell < harperEconomicalVerticalTruncation y ->
      (∫ omega,
          harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) <=
        (C*(1+logLogNat y) ^ (-(1:ℝ) / 3)) *
          harperLocalMomentLoss shell
public def HarperEconomicalCentralUnitMomentBound (C:ℝ) (J:ℕ):Prop :=
  ∀ y:ℕ,8*(J+2) ≤ harperAvailableLogScale y -> 4 ≤ y ->
    (∫ omega,
        harperEulerSetEnergy y harperCentralUnitSet omega ^ harperTwoThird ∂μ) <=
      C*(1+logLogNat y) ^ (-(1:ℝ) / 3)
public def HarperEconomicalNoncentralLocalMomentBound
    (C:ℝ) (J:ℕ):Prop :=
  ∀ y:ℕ,8*(J+2) ≤ harperAvailableLogScale y -> 4 ≤ y ->
    ∀ positive shell,1 ≤ shell ->
      shell < harperEconomicalVerticalTruncation y ->
        (∫ omega,
            harperEulerLocalEnergy y positive shell omega ^ harperTwoThird ∂μ) <=
          (C*(1+logLogNat y) ^ (-(1:ℝ) / 3)) *
            harperLocalMomentLoss shell
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperCentralEconomicalAssembly
open Finset MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem520
public noncomputable def harperCentralEconomicalAffineSlope (J:ℕ):ℝ :=
  harperCentralEntropyLinearConstant J+Real.log 2 / 2+Real.log 4
public noncomputable def harperCentralEconomicalAffineIntercept
    (E D:ℝ):ℝ :=
  E / 2+D+5
public noncomputable def harperCentralEconomicalBudgetSlope (J:ℕ):ℝ :=
  harperExplicitMertensConstant*harperTiltedPositiveLogSlope *
    harperCentralEconomicalAffineSlope J
public noncomputable def harperCentralEconomicalBudgetIntercept
    (E D:ℝ):ℝ :=
  harperExplicitMertensConstant*harperTiltedPositiveLogSlope *
      harperCentralEconomicalAffineIntercept E D +
    harperExplicitMertensConstant
end Problem520
end Erdos
end
section -- Erdos.Problem520.HarperUnconditionalInitialMoment
namespace Erdos
namespace Problem520
end Problem520
end Erdos
end
section -- Erdos.Problem1144.HarperPositiveProbabilityEnergy
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Erdos
namespace Problem1144
public noncomputable def harperInitialCriticalScale (y:ℕ):ℝ :=
  (1+Problem520.logLogNat y) ^ (-(1:ℝ) / 2)
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.RestrictedEnergyHalfMoment
open MeasureTheory
open scoped ENNReal
namespace Erdos
namespace Problem1144
theorem integral_sq_pos_and_rpow_half_lower_of_restricted_first_second
    {Omega:Type*} [MeasurableSpace Omega] {nu:Measure Omega}
    [IsProbabilityMeasure nu] {Z R:Omega -> Real}
    (hRnonneg:forall omega,0 <= R omega)
    (hRle:forall omega,R omega <= Z omega)
    (hRint:Integrable R nu)
    (hRhalfInt:Integrable (fun omega => R omega ^ ((1:Real) / 2)) nu)
    (hRsqInt:Integrable (fun omega => R omega ^ (2:Nat)) nu)
    (hZhalfInt:Integrable (fun omega => Z omega ^ ((1:Real) / 2)) nu)
    (hfirst:0 < integral nu R) :
    0 < integral nu (fun omega => R omega ^ (2:Nat)) /\
      (integral nu R) ^ ((3:Real) / 2) /
          Real.sqrt (integral nu (fun omega => R omega ^ (2:Nat))) <=
        integral nu (fun omega => Z omega ^ ((1:Real) / 2)):=by
  let f:Omega -> Real:=fun omega => R omega ^ ((1:Real) / 3)
  let g:Omega -> Real:=fun omega => R omega ^ ((2:Real) / 3)
  have hf_nonneg:0 ≤ᵐ[nu] f :=
    Filter.Eventually.of_forall fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hg_nonneg:0 ≤ᵐ[nu] g :=
    Filter.Eventually.of_forall fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hf:MemLp f (ENNReal.ofReal ((3:Real) / 2)) nu:=by
    have h:=Problem520.memLp_rpow_of_integrable_rpow
      (ν:=nu) (Z:=R) (q:=(1:Real) / 3) (r:=(1:Real) / 2)
      (by norm_num) (by norm_num) hRint hRnonneg hRhalfInt
    norm_num at h ⊢
    exact h
  have hg:MemLp g (ENNReal.ofReal (3:Real)) nu:=by
    have hRsqRpow :
        Integrable (fun omega => R omega ^ (2:Real)) nu:=by
      convert! hRsqInt using 1
      funext omega
      exact Real.rpow_natCast (R omega) 2
    have h:=Problem520.memLp_rpow_of_integrable_rpow
      (ν:=nu) (Z:=R) (q:=(2:Real) / 3) (r:=(2:Real))
      (by norm_num) (by norm_num) hRint hRnonneg hRsqRpow
    norm_num at h ⊢
    exact h
  have hholder:=integral_mul_le_Lp_mul_Lq_of_nonneg
    (p:=(3:Real) / 2) (q:=(3:Real)) (μ:=nu)
    (Real.holderConjugate_iff.mpr (by norm_num))
    hf_nonneg hg_nonneg hf hg
  have hmul:(fun omega => f omega*g omega)=R:=by
    funext omega
    simp only [f,g]
    rw [<- Real.rpow_add_of_nonneg (hRnonneg omega) (by norm_num) (by norm_num)]
    norm_num
  have hfpow :
      (integral nu (fun omega => f omega ^ ((3:Real) / 2))) =
        integral nu (fun omega => R omega ^ ((1:Real) / 2)):=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      simp only [f]
      rw [<- Real.rpow_mul (hRnonneg omega)]
      norm_num
  have hgpow :
      (integral nu (fun omega => g omega ^ (3:Real))) =
        integral nu (fun omega => R omega ^ (2:Nat)):=by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun omega => by
      simp only [g]
      rw [<- Real.rpow_mul (hRnonneg omega)]
      norm_num
  rw [hmul,hfpow,hgpow] at hholder
  norm_num at hholder
  let A:Real:=integral nu (fun omega => R omega ^ ((1:Real) / 2))
  let B:Real:=integral nu (fun omega => R omega ^ (2:Nat))
  have hA:0 <= A:=integral_nonneg fun omega => Real.rpow_nonneg (hRnonneg omega) _
  have hB:0 < B:=by
    have hRleHolder:integral nu R <= A ^ ((2:Real) / 3)*B ^ ((1:Real) / 3):=by
      simpa only [A,B] using! hholder
    have hprodPos:0 < A ^ ((2:Real) / 3)*B ^ ((1:Real) / 3) :=
      hfirst.trans_le hRleHolder
    have hBnonneg:0 <= B:=integral_nonneg fun omega => sq_nonneg (R omega)
    by_contra hnot
    have hBzero:B=0:=le_antisymm (le_of_not_gt hnot) hBnonneg
    rw [hBzero,Real.zero_rpow (by norm_num:(1 / 3:Real) ≠ 0),mul_zero]
      at hprodPos
    exact (lt_irrefl 0) hprodPos
  have hpow:=Real.rpow_le_rpow hfirst.le
    (show integral nu R <= A ^ ((2:Real) / 3)*B ^ ((1:Real) / 3) by
      simpa only [A,B] using! hholder)
    (by norm_num:(0:Real) <= 3 / 2)
  have hright :
      (A ^ ((2:Real) / 3)*B ^ ((1:Real) / 3)) ^ ((3:Real) / 2) =
        A*Real.sqrt B:=by
    rw [Real.mul_rpow (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB.le _),
      <- Real.rpow_mul hA,<- Real.rpow_mul hB.le,Real.sqrt_eq_rpow]
    norm_num
  rw [hright] at hpow
  have hrestricted :
      (integral nu R) ^ ((3:Real) / 2) / Real.sqrt B <= A:=by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hB)]
    simpa only [mul_comm] using! hpow
  have hmono:A <= integral nu (fun omega => Z omega ^ ((1:Real) / 2)):=by
    exact integral_mono hRhalfInt hZhalfInt fun omega =>
      Real.rpow_le_rpow (hRnonneg omega) (hRle omega) (by norm_num)
  exact ⟨hB,hrestricted.trans hmono⟩
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRestrictedGraphEnergy
open MeasureTheory Set
open scoped ENNReal
namespace Erdos
namespace Problem1144
public def harperLowerVerticalBand:Set Real :=
  Set.Icc ((1:Real) / 3) ((1:Real) / 2)
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianBallotLower
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def gaussianVarianceWalkUpperTail
    (vs:List NNReal) (x:Real):Real :=
  (gaussianReal 0 vs.sum).real (Set.Ioi x)
public noncomputable def harperScheduledAutomaticLowerBarrier
    (start n:Nat) (k:Fin n):Real :=
  -(∑ i ∈ Finset.Iic k,
      Problem520.harperScheduledModerateRadius start n i) -
    Problem520.harperCumulativeCellWidth
      (Problem520.harperScheduledRelativeCellWidth start n) k
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightTilt
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperTwoHeightPrimeNormalizer
    (p:Nat) (t s:Real):Real :=
  ∫ b,Problem520.harperCoordinateFactor p t b *
    Problem520.harperCoordinateFactor p s b ∂ Problem520.coin
theorem harperTwoHeightPrimeNormalizer_eq
    (p:Nat) (t s:Real) :
    harperTwoHeightPrimeNormalizer p t s =
      (Problem520.harperCoordinateFactor p t false *
          Problem520.harperCoordinateFactor p s false +
        Problem520.harperCoordinateFactor p t true *
          Problem520.harperCoordinateFactor p s true) / 2:=by
  unfold harperTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]
public noncomputable def harperTwoHeightPrimeCorrelation
    (p:Nat) (t s:Real):Real :=
  harperTwoHeightPrimeNormalizer p t s /
    (1+(p:Real)⁻¹) ^ (2:Nat)
public noncomputable def harperPrimeSquareBudget (y:Nat):Real :=
  ∑ p:Problem520.HarperPrimeIndex y,
    (p.1:Real)⁻¹ ^ (2:Nat)
public noncomputable def harperTwoHeightCoinWeight
    (p:Nat) (t s:Real) (b:Bool):Real :=
  Problem520.harperCoordinateFactor p t b *
      Problem520.harperCoordinateFactor p s b /
    (2*harperTwoHeightPrimeNormalizer p t s)
theorem harperTwoHeightCoinWeight_nonneg
    (p:Nat) (t s:Real) (b:Bool) :
    0 <= harperTwoHeightCoinWeight p t s b:=by
  unfold harperTwoHeightCoinWeight
  exact div_nonneg
    (mul_nonneg
      (Problem520.harperCoordinateFactor_nonneg p t b)
      (Problem520.harperCoordinateFactor_nonneg p s b))
    (mul_nonneg (by norm_num) (by
      unfold harperTwoHeightPrimeNormalizer
      exact integral_nonneg_of_ae (ae_of_all _ fun z =>
        mul_nonneg
          (Problem520.harperCoordinateFactor_nonneg p t z)
          (Problem520.harperCoordinateFactor_nonneg p s z))))
public noncomputable def harperTwoHeightCoinWeightNNReal
    (p:Nat) (t s:Real) (b:Bool):NNReal :=
  ⟨harperTwoHeightCoinWeight p t s b,
    harperTwoHeightCoinWeight_nonneg p t s b⟩
theorem harperTwoHeightCoinWeight_false_add_true
    {p:Nat} (hp:p.Prime) (t s:Real) :
    harperTwoHeightCoinWeight p t s false +
      harperTwoHeightCoinWeight p t s true=1:=by
  unfold harperTwoHeightCoinWeight
  rw [<- add_div,harperTwoHeightPrimeNormalizer_eq]
  have hsum :
      0 < Problem520.harperCoordinateFactor p t false *
            Problem520.harperCoordinateFactor p s false +
          Problem520.harperCoordinateFactor p t true *
            Problem520.harperCoordinateFactor p s true :=
    add_pos
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t false)
        (Problem520.harperCoordinateFactor_pos hp s false))
      (mul_pos (Problem520.harperCoordinateFactor_pos hp t true)
        (Problem520.harperCoordinateFactor_pos hp s true))
  field_simp [hsum.ne']
theorem harperTwoHeightCoinWeightNNReal_false_add_true
    {p:Nat} (hp:p.Prime) (t s:Real) :
    harperTwoHeightCoinWeightNNReal p t s false +
      harperTwoHeightCoinWeightNNReal p t s true=1:=by
  ext
  exact harperTwoHeightCoinWeight_false_add_true hp t s
public noncomputable def harperTwoHeightTiltBias
    (p:Nat) (t s:Real):Real :=
  harperTwoHeightCoinWeight p t s true -
    harperTwoHeightCoinWeight p t s false
public noncomputable def harperTwoHeightCoin
    (p:Nat) (_hp:p.Prime) (t s:Real):Measure Bool :=
  (harperTwoHeightCoinWeightNNReal p t s false:ENNReal) •
      Measure.dirac false +
    (harperTwoHeightCoinWeightNNReal p t s true:ENNReal) •
      Measure.dirac true
public instance harperTwoHeightCoin_isProbabilityMeasure
    (p:Nat) (hp:p.Prime) (t s:Real) :
    IsProbabilityMeasure (harperTwoHeightCoin p hp t s) where
  measure_univ:=by
    simp [harperTwoHeightCoin]
    rw [<- ENNReal.coe_add,
      harperTwoHeightCoinWeightNNReal_false_add_true hp]
    simp
@[simp] theorem harperTwoHeightCoin_apply_singleton
    (p:Nat) (hp:p.Prime) (t s:Real) (b:Bool) :
    harperTwoHeightCoin p hp t s {b} =
      (harperTwoHeightCoinWeightNNReal p t s b:ENNReal):=by
  cases b <;> simp [harperTwoHeightCoin]
@[simp] theorem harperTwoHeightCoin_real_singleton
    (p:Nat) (hp:p.Prime) (t s:Real) (b:Bool) :
    (harperTwoHeightCoin p hp t s).real {b} =
      harperTwoHeightCoinWeight p t s b:=by
  rw [Measure.real,harperTwoHeightCoin_apply_singleton]
  rfl
public noncomputable def harperSubsetCorrelation
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (t s:Real):Real :=
  ∏ p ∈ S,harperTwoHeightPrimeCorrelation p.1 t s
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightDeterministic
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianTerminalBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperReverseNegate {n:Nat} (omega:Fin n -> Real):Fin n -> Real :=
  fun i => -omega i.rev
public def harperFinSplit {m n:Nat} (omega:Fin (m+n) -> Real) :
    (Fin m -> Real) × (Fin n -> Real) :=
  (fun i => omega (Fin.castAdd n i),fun j => omega (Fin.natAdd m j))
public def gaussianWalkTerminalNearSet (n:Nat) (x r:Real) :
    Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n x ∩
    {omega | Problem520.gaussianWalkTerminalDistance n x omega <= r}
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTerminalComplementCorrelation
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperScheduledPrimePrefix (y start:Nat) :
    Finset (Problem520.HarperPrimeIndex y) :=
  Problem520.harperPrimeCoordinates y
    (fun p => p <= Problem520.harperBlockEndpoint start)
@[simp] theorem mem_harperScheduledPrimePrefix
    {y start:Nat} (p:Problem520.HarperPrimeIndex y) :
    p ∈ harperScheduledPrimePrefix y start <->
      p.1 <= Problem520.harperBlockEndpoint start:=by
  simp [harperScheduledPrimePrefix]
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperNearDiagonalStrip
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperNearDiagonalStrip (delta:Real):Set (Real × Real) :=
  {ts | |ts.1 - ts.2| <= delta}
public def harperTerminalNearDiagonalStrip (n:Nat):Set (Real × Real) :=
  harperNearDiagonalStrip (((2:Real) ^ n)⁻¹)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperLogBarrierBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harper1144LogBallotUpperBarrier
    (n:Nat) (k:Fin n):Real :=
  1 - 2*Real.log ((k.val+1:Nat):Real)
public noncomputable def harper1144LogBallotLowerBarrier
    (start n:Nat) (k:Fin n):Real :=
  max (harperScheduledAutomaticLowerBarrier start n k)
    (-64*((k.val+1:Nat):Real))
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperLogBallotLower
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harper1144ContractedGaussianLogBallotEvent
    (start n:Nat):Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => harper1144LogBallotLowerBarrier start n k +
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)
    (fun k => harper1144LogBallotUpperBarrier n k -
      Problem520.harperCumulativeCellWidth
        (Problem520.harperScheduledRelativeCellWidth start n) k)
public noncomputable def harper1144GaussianLogBallotCoreEvent
    (n:Nat):Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k => -32*((k.val+1:Nat):Real))
    (fun k => (1 / 2:Real) -
      2*Real.log ((k.val+1:Nat):Real))
end
end Problem1144
end Erdos
end
section -- Erdos.Problem520.External.Sieve.AuxResults
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R:Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
end Aux
end
end
section -- Erdos.Problem1144.HarperGaussianLogBallotTilt
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harper1144GaussianLogTiltRate {n:Nat} (i:Fin n):Real :=
  8 / ((i.val+1:Nat):Real)
public def harper1144GaussianLogTiltIncrement {n:Nat}
    (variance:Fin n -> NNReal) (i:Fin n):Real :=
  harper1144GaussianLogTiltRate i*(variance i:Real)
public def harper1144GaussianLogTiltCumulative {n:Nat}
    (variance:Fin n -> NNReal) (k:Fin n):Real :=
  ∑ i ∈ Finset.Iic k,harper1144GaussianLogTiltIncrement variance i
public def harper1144GaussianLogTiltDown {n:Nat}
    (variance:Fin n -> NNReal) (omega:Fin n -> Real):Fin n -> Real :=
  fun i => omega i - harper1144GaussianLogTiltIncrement variance i
public def harper1144GaussianLogUpperEvent (n:Nat):Set (Fin n -> Real) :=
  Problem520.gaussianWalkTimeBarrierSet n 0
    (fun k => (1 / 2:Real) -
      2*Real.log ((k.val+1:Nat):Real))
public def harper1144GaussianLogTiltDensity {n:Nat}
    (variance:Fin n -> NNReal) (i:Fin n) (x:Real):ENNReal :=
  ENNReal.ofReal (Real.exp
    (-harper1144GaussianLogTiltRate i*x -
      (1 / 2:Real)*harper1144GaussianLogTiltRate i ^ 2 *
        (variance i:Real)))
public def harper1144GaussianLogTiltLinear {n:Nat}
    (omega:Fin n -> Real):Real :=
  ∑ i,harper1144GaussianLogTiltRate i*omega i
public def harper1144GaussianLogTiltEnergy {n:Nat}
    (variance:Fin n -> NNReal):Real :=
  ∑ i,harper1144GaussianLogTiltRate i ^ 2*(variance i:Real)
public def harper1144GaussianLogTiltTargetEvent {n:Nat}
    (variance:Fin n -> NNReal) (B:Real):Set (Fin n -> Real) :=
  harper1144GaussianLogBallotCoreEvent n ∩
    {omega | -B <= harper1144GaussianLogTiltLinear omega +
      (1 / 2:Real)*harper1144GaussianLogTiltEnergy variance}
public def harper1144GaussianLogTiltSourceEvent {n:Nat}
    (variance:Fin n -> NNReal) (B:Real):Set (Fin n -> Real) :=
  Problem520.gaussianWalkSurvivalSet n (1 / 2:Real) ∩
    harper1144GaussianLogTiltDown variance ⁻¹'
      harper1144GaussianLogTiltTargetEvent variance B
public def harper1144GaussianLogTiltCertificateEvent {n:Nat}
    (variance:Fin n -> NNReal) (B:Real):Set (Fin n -> Real) :=
  {omega |
    omega ∈ Problem520.gaussianWalkSurvivalSet n (1 / 2:Real) /\
    (∀ k:Fin n,
      -32*((k.val+1:Nat):Real) <=
        Problem520.harperPathPartialSum
          (harper1144GaussianLogTiltDown variance omega) k) /\
    -B <= harper1144GaussianLogTiltLinear
        (harper1144GaussianLogTiltDown variance omega) +
      (1 / 2:Real)*harper1144GaussianLogTiltEnergy variance}
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianLogBallotFence
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harper1144GaussianLogFencePower (m:Nat):Real :=
  ((m:Real) ^ (3 / 4:Real))
public def harper1144GaussianLogAuxFenceEvent (n:Nat) (K:Real) :
    Set (Fin n -> Real) :=
  {omega | ∀ k:Fin n,
    -K*harper1144GaussianLogFencePower (k.val+1) <=
      Problem520.harperPathPartialSum omega k}
public def harper1144GaussianLogTiltRateNat (i:Nat):Real :=
  8 / ((i+1:Nat):Real)
public def harper1144GaussianZeroExtend {n:Nat}
    (omega:Fin n -> Real) (i:Nat):Real :=
  if hi:i < n then omega ⟨i,hi⟩ else 0
public def harper1144GaussianPrefixNat {n:Nat}
    (omega:Fin n -> Real) (m:Nat):Real :=
  ∑ i ∈ Finset.range m,harper1144GaussianZeroExtend omega i
public def harper1144GaussianLogFencePSeriesTerm (i:Nat):Real :=
  8*(((i+1:Nat):Real) ^ (-5 / 4:Real))
public def harper1144GaussianLogFenceAbelBudget:Real :=
  8+∑' i:Nat,harper1144GaussianLogFencePSeriesTerm i
public def harper1144GaussianLogFenceCertificateBudget:Real :=
  16*harper1144GaussianLogFenceAbelBudget+32
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianFenceTail
open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def gaussianWalkDeepAtSplitSet
    (m q:Nat) (x a:Real):Set (Fin (m+q) -> Real) :=
  Problem520.gaussianWalkSurvivalSet (m+q) x ∩
    {omega | (∑ i,(harperFinSplit omega).1 i) <= -a}
public def gaussianWalkDeepSuffixSet
    (m q:Nat) (x a:Real) :
    Set ((Fin m -> Real) × (Fin q -> Real)) :=
  {p | (∑ i,p.1 i) <= -a /\
    Problem520.gaussianWalkSurvives q
      (x - ∑ i,p.1 i) p.2}
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianFenceSummation
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harper1144GaussianFenceDepth (m:Nat):Real :=
  16*harper1144GaussianLogFencePower m
public def harper1144GaussianFenceChernoff (m:Nat):Real :=
  8*((m:Real) ^ (-1 / 4:Real))
public def gaussianWalkDeepAtTimeSet (n m:Nat) (x a:Real) :
    Set (Fin n -> Real) :=
  {omega | Problem520.gaussianWalkSurvives n x omega /\
    harper1144GaussianPrefixNat omega m <= -a}
public def gaussianWalkDeepBeforeTerminalSet (n:Nat):Set (Fin n -> Real) :=
  ⋃ m ∈ Finset.Ico 1 n,
    gaussianWalkDeepAtTimeSet n m (1 / 2)
      (harper1144GaussianFenceDepth m)
public def gaussianWalkTerminalDeepSet (n:Nat) (a:Real) :
    Set (Fin n -> Real) :=
  {omega | (∑ i,omega i) <= -a}
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCorrelatedGaussianBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperGaussianRegressionMap {n:Nat} (lambda:Fin n -> Real)
    (z:(Fin n -> Real) × (Fin n -> Real)) :
    (Fin n -> Real) × (Fin n -> Real) :=
  (z.1,fun i ↦ lambda i*z.1 i+z.2 i)
public noncomputable def harperGaussianRegressionSource
    {n:Nat} (variance residualVariance:Fin n -> NNReal) :
    Measure ((Fin n -> Real) × (Fin n -> Real)) :=
  (Measure.pi (fun i ↦ gaussianReal 0 (variance i))).prod
    (Measure.pi (fun i ↦ gaussianReal 0 (residualVariance i)))
public instance harperGaussianRegressionSource_isProbabilityMeasure
    {n:Nat} (variance residualVariance:Fin n -> NNReal) :
    IsProbabilityMeasure
      (harperGaussianRegressionSource variance residualVariance):=by
  unfold harperGaussianRegressionSource
  infer_instance
public noncomputable def harperRegressedGaussianTwoWalkMeasure
    {n:Nat} (variance residualVariance:Fin n -> NNReal)
    (lambda:Fin n -> Real) :
    Measure ((Fin n -> Real) × (Fin n -> Real)) :=
  Measure.map (harperGaussianRegressionMap lambda)
    (harperGaussianRegressionSource variance residualVariance)
public instance harperRegressedGaussianTwoWalkMeasure_isProbabilityMeasure
    {n:Nat} (variance residualVariance:Fin n -> NNReal)
    (lambda:Fin n -> Real) :
    IsProbabilityMeasure
      (harperRegressedGaussianTwoWalkMeasure
        variance residualVariance lambda):=by
  unfold harperRegressedGaussianTwoWalkMeasure harperGaussianRegressionMap
  exact Measure.isProbabilityMeasure_map (by fun_prop)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperOverlapShell
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harper1144OverlapShell (r:Nat):Set (Real × Real) :=
  harperNearDiagonalStrip (((2:Real) ^ r)⁻¹) \
    harperNearDiagonalStrip (((2:Real) ^ (r+1))⁻¹)
public noncomputable def harper1144OverlapShellWeight (n r:Nat):Real :=
  ((((r+1:Nat):Real) ^ (2:Nat)) *
    ((n - r+1:Nat):Real))⁻¹
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightVectorLaw
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperTwoHeightProjection (v w:Real) :
    StrongDual Real (Real × Real) :=
  v • ContinuousLinearMap.fst Real Real Real +
    w • ContinuousLinearMap.snd Real Real Real
@[simp] theorem harperTwoHeightProjection_apply
    (v w:Real) (x:Real × Real) :
    harperTwoHeightProjection v w x=v*x.1+w*x.2:=by
  simp [harperTwoHeightProjection]
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperBivariateFejer
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperBivariateCharacteristic
    (mu:Measure (Real × Real)) (z:Real × Real):Complex :=
  charFunDual mu (harperTwoHeightProjection z.1 z.2)
public noncomputable def harperBivariateSmoothRectangle
    (kappa:Measure Real) (mu:Measure (Real × Real))
    (a b c d:Real):Real :=
  ∫ x,
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
      (cdf kappa (d - x.2) - cdf kappa (c - x.2)) ∂ mu
public noncomputable def harperFejerIntervalMultiplier
    (T a b v:Real):Complex :=
  if v=0 then 0 else
    (Complex.exp (((-v*b:Real):Complex)*Complex.I) -
        Complex.exp (((-v*a:Real):Complex)*Complex.I)) *
      (Problem520.harperFejerTriangle (T⁻¹*v):Complex) /
        (-((v:Complex)*Complex.I))
public noncomputable def harperBivariateFejerRectangleIntegrand
    (phi psi:(Real × Real) -> Complex)
    (T a b c d:Real) (z:Real × Real):Complex :=
  (phi z - psi z) *
    harperFejerIntervalMultiplier T a b z.1 *
      harperFejerIntervalMultiplier T c d z.2
public def HarperBivariateFejerRectangleIdentity
    (mu nu:Measure (Real × Real)) (T:Real):Prop :=
  ∀ a b c d:Real,
    (((harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) mu a b c d -
      harperBivariateSmoothRectangle
        (Problem520.harperFejerMeasureScaled T) nu a b c d:Real) :
          Complex)) =
      ((((2*Real.pi:Real)⁻¹:Real):Complex) ^ (2:Nat)) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateFejerRectangleIntegrand
            (harperBivariateCharacteristic mu)
            (harperBivariateCharacteristic nu) T a b c d z
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightGaussianLaw
open Finset MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperTwoHeightCenteredSignVariance
    (p:Nat) (hp:p.Prime) (t s:Real):Real :=
  ∫ b,(Problem520.cubeSign b - harperTwoHeightTiltBias p t s) ^ (2:Nat)
    ∂ harperTwoHeightCoin p hp t s
public noncomputable def harperTwoHeightPrimeCoefficient (p:Nat) (u:Real):Real :=
  Real.cos (u*Real.log (p:Real)) / Real.sqrt (p:Real)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperBivariateFejerInversion
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperFejerTranslatedIntervalIntegrand
    (T a b x v:Real):Complex :=
  Complex.exp (((v*x:Real):Complex)*Complex.I) *
    harperFejerIntervalMultiplier T a b v
public noncomputable def harperBivariateSpatialRectangleIntegrand
    (T a b c d:Real) (x z:Real × Real):Complex :=
  Complex.exp
      ((((z.1*x.1+z.2*x.2:Real):Complex)*Complex.I)) *
    harperFejerIntervalMultiplier T a b z.1 *
      harperFejerIntervalMultiplier T c d z.2
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperBivariateFejerUnsmoothing
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightCovariance
open Finset MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperTwoHeightBlockCoordinateCovariance
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (t s u v:Real):Real :=
  ∑ p ∈ S,
    harperTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) t s *
      harperTwoHeightPrimeCoefficient p.1 u *
      harperTwoHeightPrimeCoefficient p.1 v
public noncomputable def harperScheduledRawOscillationEnvelope
    (c C:Real) (j:Nat) (tau:Real):Real :=
  (2 / |tau| +
      2*Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j+1)) +
      Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j+1)) *
        (1+|tau|) *
        Real.log ((Problem520.harperBlockEndpoint (j+1):Real) /
          Problem520.harperBlockEndpoint j)) *
    Problem520.invLog (Problem520.harperBlockEndpoint j)
@[simp] theorem harperScheduledOscillationMass_zero
    (y j:Nat) :
    Problem520.harperScheduledOscillationMass y j 0 =
      Problem520.harperScheduledReciprocalMass y j:=by
  unfold Problem520.harperScheduledOscillationMass
    Problem520.harperScheduledReciprocalMass
  apply Finset.sum_congr rfl
  intro p hpS
  simp
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianDecorrelation
open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianRegressionIdentification
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperGaussianRegressionBlockMap (lambda:Real) :
    (Real × Real) →L[Real] (Real × Real) :=
  (ContinuousLinearMap.fst Real Real Real).prod
    (lambda • ContinuousLinearMap.fst Real Real Real +
      ContinuousLinearMap.snd Real Real Real)
@[simp] theorem harperGaussianRegressionBlockMap_apply
    (lambda:Real) (z:Real × Real) :
    harperGaussianRegressionBlockMap lambda z =
      (z.1,lambda*z.1+z.2):=by
  simp [harperGaussianRegressionBlockMap]
public noncomputable def harperGaussianRegressionBlockLaw
    (variance residualVariance:NNReal) (lambda:Real) :
    Measure (Real × Real) :=
  Measure.map (harperGaussianRegressionBlockMap lambda)
    ((gaussianReal 0 variance).prod (gaussianReal 0 residualVariance))
public instance harperGaussianRegressionBlockLaw_isProbabilityMeasure
    (variance residualVariance:NNReal) (lambda:Real) :
    IsProbabilityMeasure
      (harperGaussianRegressionBlockLaw variance residualVariance lambda):=by
  unfold harperGaussianRegressionBlockLaw
  infer_instance
public noncomputable def harperPairPathZipCLM (n:Nat) :
    ((Fin n -> Real) × (Fin n -> Real)) →L[Real] (Fin n -> Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst Real (Fin n -> Real) (Fin n -> Real))).prod
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd Real (Fin n -> Real) (Fin n -> Real)))
public noncomputable def harperPairPathUnzipCLM (n:Nat) :
    (Fin n -> Real × Real) →L[Real]
      ((Fin n -> Real) × (Fin n -> Real)) :=
  (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.fst Real Real Real).comp
        (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.snd Real Real Real).comp
        (ContinuousLinearMap.proj i))
public noncomputable def harperGaussianRegressionPairPathCLM
    {n:Nat} (lambda:Fin n -> Real) :
    (Fin n -> Real × Real) →L[Real] (Fin n -> Real × Real) :=
  ContinuousLinearMap.pi fun i ↦
    (harperGaussianRegressionBlockMap (lambda i)).comp
      (ContinuousLinearMap.proj i)
@[simp] theorem harperGaussianRegressionPairPathCLM_apply
    {n:Nat} (lambda:Fin n -> Real) (z:Fin n -> Real × Real) :
    harperGaussianRegressionPairPathCLM lambda z =
      fun i ↦ ((z i).1,lambda i*(z i).1+(z i).2):=by
  rfl
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperBivariateRelativeCell
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem1144
end Problem1144
end Erdos
end


-- === SRC: erdos-1144.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean ===
section -- Erdos.Problem1144.HarperShiftedLatticeAveraging
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
local instance unitAddCircleVolume_isProbabilityMeasure :
    IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩
public def harperUnitIocArc (c:Real):Set UnitAddCircle :=
  (AddCircle.measurableEquivIoc 1 0) ⁻¹'
    ((Subtype.val:Set.Ioc (0:Real) (0+1) -> Real) ⁻¹' Ioc 0 c)
public def harperUnitCorePhaseSet (c:Real) (x:UnitAddCircle) :
    Set UnitAddCircle :=
  (fun phi ↦ x - phi) ⁻¹' harperUnitIocArc c
public def harperPhaseCaptureRelation
    {Ω ι:Type*} [MeasurableSpace Ω]
    (A:Set Ω) (c:ι -> Real) (q:Ω -> ι -> UnitAddCircle) :
    Set ((ι -> UnitAddCircle) × Ω) :=
  (Prod.snd ⁻¹' A) ∩
    ⋂ i,(fun z ↦ q z.2 i - z.1 i) ⁻¹' harperUnitIocArc (c i)
public def harperUnitPhaseRepresentative (phi:UnitAddCircle):Real :=
  (AddCircle.equivIoc 1 0 phi:Set.Ioc (0:Real) (0+1)).1
public def harperNormalizedCoreUnion (c:Real) (phi:UnitAddCircle):Set Real :=
  ⋃ z:Int,
    Ioc ((z:Real)+harperUnitPhaseRepresentative phi)
      ((z:Real)+harperUnitPhaseRepresentative phi+c)
public def harperShiftedLatticePeriod (delta h:Real):Real:=delta+2*h
public def harperShiftedCoreCell (delta h:Real) (phi:UnitAddCircle) (z:Int) :
    Set Real :=
  Ioc (((z:Real)+harperUnitPhaseRepresentative phi) *
      harperShiftedLatticePeriod delta h)
    (((z:Real)+harperUnitPhaseRepresentative phi) *
        harperShiftedLatticePeriod delta h+delta)
public def harperShiftedFullCell (delta h:Real) (phi:UnitAddCircle) (z:Int) :
    Set Real :=
  Ioc (((z:Real)+harperUnitPhaseRepresentative phi) *
        harperShiftedLatticePeriod delta h - h)
    (((z:Real)+harperUnitPhaseRepresentative phi) *
        harperShiftedLatticePeriod delta h+delta+h)
public def harperShiftedCoreUnion (delta h:Real) (phi:UnitAddCircle):Set Real :=
  ⋃ z:Int,harperShiftedCoreCell delta h phi z
public def harperShiftedPairCoreCell (delta h:Real)
    (phi:UnitAddCircle × UnitAddCircle) (z:Int × Int) :
    Set (Real × Real) :=
  harperShiftedCoreCell delta h phi.1 z.1 ×ˢ
    harperShiftedCoreCell delta h phi.2 z.2
public def harperShiftedPairFullCell (delta h:Real)
    (phi:UnitAddCircle × UnitAddCircle) (z:Int × Int) :
    Set (Real × Real) :=
  harperShiftedFullCell delta h phi.1 z.1 ×ˢ
    harperShiftedFullCell delta h phi.2 z.2
public def harperShiftedPairPathCoreCell {n:Nat}
    (delta h:Fin n -> Real)
    (phi:Fin n -> UnitAddCircle × UnitAddCircle)
    (z:Fin n -> Int × Int):Set (Fin n -> Real × Real) :=
  Set.pi Set.univ (fun i ↦
    harperShiftedPairCoreCell (delta i) (h i) (phi i) (z i))
public def harperShiftedPairPathFullCell {n:Nat}
    (delta h:Fin n -> Real)
    (phi:Fin n -> UnitAddCircle × UnitAddCircle)
    (z:Fin n -> Int × Int):Set (Fin n -> Real × Real) :=
  Set.pi Set.univ (fun i ↦
    harperShiftedPairFullCell (delta i) (h i) (phi i) (z i))
public def harperShiftedPairPathCoreSet {n:Nat}
    (delta h:Fin n -> Real)
    (phi:Fin n -> UnitAddCircle × UnitAddCircle) :
    Set (Fin n -> Real × Real) :=
  Set.pi Set.univ (fun i ↦
    harperShiftedCoreUnion (delta i) (h i) (phi i).1 ×ˢ
      harperShiftedCoreUnion (delta i) (h i) (phi i).2)
public def harperPairPathCoordinateNeighborhood {n:Nat}
    (A:Set (Fin n -> Real × Real)) (epsilon:Fin n -> Real) :
    Set (Fin n -> Real × Real) :=
  {y | ∃ x ∈ A,∀ i,
    |(y i).1 - (x i).1| <= epsilon i /\
      |(y i).2 - (x i).2| <= epsilon i}
public def harperScheduledBivariateExpansionRadius (j:Nat):Real :=
  2*(Real.sqrt (Problem520.harperScheduledStrongComparisonFrequency j) /
    (Problem520.harperScheduledStrongComparisonFrequency j / 2))
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianFixedStart
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperTwoHeightDriftedBlock
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperPairTranslate (d z:Real × Real):Real × Real :=
  (z.1+d.1,z.2+d.2)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperFiniteCoordinateReplacement
open Finset MeasureTheory ProbabilityTheory Set
namespace Erdos
namespace Problem1144
noncomputable section
public def harperPairFirstPath {n:Nat} (v:Fin n -> Real × Real) :
    Fin n -> Real:=fun k ↦ (v k).1
public def harperPairSecondPath {n:Nat} (v:Fin n -> Real × Real) :
    Fin n -> Real:=fun k ↦ (v k).2
public def harperPairedPartialSumBarrierSet
    {n:Nat} (lower upper:Fin n -> Real) :
    Set (Fin n -> Real × Real) :=
  harperPairFirstPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper ∩
    harperPairSecondPath ⁻¹'
      Problem520.harperPartialSumBarrierSet lower upper
public def harperPairPathTranslate
    {n:Nat} (d z:Fin n -> Real × Real):Fin n -> Real × Real :=
  fun i ↦ harperPairTranslate (d i) (z i)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperPathSuffix
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperPairedPrefixTerminalSum
    {d:Nat} (u:Fin d -> Real × Real):Real × Real :=
  (∑ i,(u i).1,∑ i,(u i).2)
public def harperPairFinSplit
    {d m:Nat} (v:Fin (d+m) -> Real × Real) :
    (Fin d -> Real × Real) × (Fin m -> Real × Real) :=
  (fun i ↦ v (Fin.castAdd m i),fun j ↦ v (Fin.natAdd d j))
public def harperPairedSuffixLower
    {d m:Nat} (lower:Fin (d+m) -> Real)
    (u:Fin d -> Real × Real) (k:Fin m):Real :=
  min
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (lower (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)
public def harperPairedSuffixUpper
    {d m:Nat} (upper:Fin (d+m) -> Real)
    (u:Fin d -> Real × Real) (k:Fin m):Real :=
  max
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).1)
    (upper (Fin.natAdd d k) - (harperPairedPrefixTerminalSum u).2)
public def harperPairedLogBallotPrefixSet
    (start d m:Nat):Set (Fin d -> Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ harper1144LogBallotLowerBarrier start (d+m)
      (Fin.castAdd m k))
    (fun k ↦ harper1144LogBallotUpperBarrier (d+m)
      (Fin.castAdd m k))
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperShiftedLatticeSuffix
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperPairedRelaxedPartialSumBarrierSet {n:Nat}
    (lower upper:Fin n -> Real):Set (Fin n -> Real × Real) :=
  harperPairedPartialSumBarrierSet
    (fun k ↦ lower k - 1) (fun k ↦ upper k+1)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperGaussianSuffixBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperRelaxedSuffixGuardPathEvent
    (d n:Nat):Set (Fin n -> Real) :=
  Problem520.harperPartialSumBarrierSet
    (fun k ↦ -64*((d+k.val+1:Nat):Real) - 3)
    (fun _ ↦ 64*(d:Real)+2)
public def harperPairedRelaxedSuffixGuardPathEvent
    (d n:Nat):Set (Fin n -> Real × Real) :=
  harperPairPathUnzipCLM n ⁻¹'
    (harperRelaxedSuffixGuardPathEvent d n ×ˢ
      harperRelaxedSuffixGuardPathEvent d n)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperOverlapShellAssembly
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperPartialBlockScreen
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperLogBallotCertificate
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCompleteFiniteParseval
open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem1144
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateLaplaceSmooth
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateRealDirichletHom (ω:Omega) (σ:ℝ):ℕ →*₀ ℝ where
  toFun n:=if n=0 then 0 else f ω n*Real.exp (-σ*Real.log (n:ℝ))
  map_zero':=by simp
  map_one':=by simp
  map_mul' m n:=by
    by_cases hm:m=0
    . simp [hm]
    by_cases hn:n=0
    . simp [hn]
    simp only [hm,hn,mul_eq_zero,or_false,ite_false]
    rw [f_mul_of_ne_zero ω hm hn,Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn),mul_add,
      Real.exp_add]
    ring
public noncomputable def candidateLaplaceAtom (σ:ℝ) (n:ℕ) (t:ℝ):ℝ :=
  (Set.Ici (Real.log (n:ℝ))).indicator (fun t ↦ Real.exp (-σ*t)) t
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateLaplaceApproximation
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePositiveScreen
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
public def CandidateLogCylinderScreenStatementWithMass (ρ p:ℝ):Prop :=
  ∀ (M:ℕ) (s:Finset ℕ) (η:s -> Bool) (ε:ℝ),0 < ε ->
    ∃ (X m:ℕ) (t:Fin m -> ℝ) (b:ℝ),
      0 < m /\ (∀ q ∈ s,q ≤ X) /\
      (∀ i,0 ≤ t i /\ ⌊Real.exp (t i)⌋₊ < X ^ 2) /\
      (∑ i,(candidateCylinderLaw s η).real
          {ω | harperCandidateLogOld ω X (t i) < -b}) <=
        (2*(1 - (candidateCylinderLaw s η).real (candidateUpperEnvelope M))+ε)*m /\
      p - ε <= (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
            (fun ω i => harperCandidateLogOld ω X (t i)) b ρ ω,
          (M:ℝ)+b < |harperCandidateLogFresh ω X (t i)|}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGridAveraging
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateNegativeTail
open MeasureTheory Set
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateOldTailGrid
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSchedule
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateScheduleW (κ T:ℝ):ℝ:=κ*Real.log (Real.log T)
public noncomputable def candidateScheduleD (κ T:ℝ):ℝ:=T / candidateScheduleW κ T ^ 2
public noncomputable def candidateScheduleM (κ T:ℝ):ℕ:=⌊candidateScheduleD κ T / (2*Real.pi)⌋₊
public noncomputable def candidateScheduleL (κ T:ℝ):ℝ:=candidateScheduleM κ T*(2*Real.pi)
public noncomputable def candidateScheduleN (α β κ T:ℝ):ℕ :=
  ⌊(β - α)*T / candidateScheduleL κ T⌋₊
public noncomputable def candidateScheduleX (T:ℝ):ℕ:=⌊Real.exp T⌋₊
public noncomputable def candidateSchedulePoint (α κ T:ℝ) (k i:ℕ) (s:ℝ):ℝ :=
  α*T+k*candidateScheduleL κ T+i*(2*Real.pi)+s
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduleAssembly
open MeasureTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
public def CandidateScheduledLaplaceStatement:Prop :=
  ∀ (M:ℕ) (s:Finset ℕ) (η:s -> Bool),∀ᶠ T:ℝ in atTop,
    ∀ᵐ ω ∂ candidateCylinderLaw s η,ω ∈ candidateUpperEnvelope M ->
      IntegrableOn (fun t => Real.exp (-t / T)*harperCandidateLogProcess ω t) (Ioi 0) /\
      0 <= ∫ t in Ioi 0,Real.exp (-t / T)*harperCandidateLogProcess ω t
public def CandidateScheduledLaplacePositivityStatement:Prop :=
  ∀ (M:ℕ) (s:Finset ℕ) (η:s -> Bool),∀ᶠ T:ℝ in atTop,
    ∀ᵐ ω ∂ candidateCylinderLaw s η,ω ∈ candidateUpperEnvelope M ->
      0 <= ∫ t in Ioi 0,Real.exp (-t / T)*harperCandidateLogProcess ω t
public def CandidateScheduledRobustCrossingStatement (α β κ ρ p0:ℝ):Prop :=
  ∀ (s:Finset ℕ) (η:s -> Bool) (b K ε:ℝ),0 < K -> 0 < ε ->
    ∀ᶠ T:ℝ in atTop,∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0:ℝ) (2*Real.pi),
      p0 - ε <= (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
          (fun ω (i:Fin (candidateScheduleM κ T)) =>
            harperCandidateLogOld ω (candidateScheduleX T)
              (candidateSchedulePoint α κ T k i shift)) b ρ ω,
          K < |harperCandidateLogFresh ω (candidateScheduleX T)
            (candidateSchedulePoint α κ T k i shift)|}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianAssembly
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateScheduledFreshPrimes (α κ T:ℝ) (k:ℕ) (shift:ℝ) :
    Finset ℕ :=
  candidateGridFreshPrimes (candidateScheduleX T)
    (fun i:Fin (candidateScheduleM κ T) =>
      ⌊Real.exp (candidateSchedulePoint α κ T k i shift)⌋₊)
public noncomputable def candidateScheduledFreshPrime (α κ T:ℝ) (k:ℕ) (shift:ℝ) :
    Fin (candidateScheduledFreshPrimes α κ T k shift).card ↪o ℕ :=
  (candidateScheduledFreshPrimes α κ T k shift).orderEmbOfFin rfl
public noncomputable def candidateScheduledGaussianFresh
    (omega:Omega) (α κ T:ℝ) (k:ℕ) (shift:ℝ)
    (v:Fin (candidateScheduledFreshPrimes α κ T k shift).card -> ℝ)
    (i:Fin (candidateScheduleM κ T)):ℝ :=
  ∑ p,(S omega (⌊Real.exp (candidateSchedulePoint α κ T k i shift)⌋₊ /
      candidateScheduledFreshPrime α κ T k shift p) /
      Real.exp (candidateSchedulePoint α κ T k i shift / 2))*v p
public def CandidateScheduledGaussianRobustCrossingStatement (α β κ ρ p0:ℝ):Prop :=
  ∀ (s:Finset ℕ) (eta:s -> Bool) (b K ε:ℝ),0 < K -> 0 < ε ->
    ∀ᶠ T:ℝ in atTop,∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0:ℝ) (2*Real.pi),
      p0 - ε <= ∫ omega,
        (Measure.pi (fun _:Fin (candidateScheduledFreshPrimes α κ T k shift).card =>
          gaussianReal 0 1)).real
          {v | ∃ i ∈ candidateRetainedIndices
            (fun omega (i:Fin (candidateScheduleM κ T)) =>
              harperCandidateLogOld omega (candidateScheduleX T)
                (candidateSchedulePoint α κ T k i shift)) b ρ omega,
            K <= |candidateScheduledGaussianFresh omega α κ T k shift v i|}
          ∂ candidateCylinderLaw s eta
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduleThinning
open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduleWhiteTime
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateScheduleWhiteTime (κ T:ℝ):ℝ:=T / candidateScheduleW κ T
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduleWhiteTimeLogs
open Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduleBlockWhiteGeometry
open Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianMaxima
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal
namespace Erdos.Problem1144
theorem candidate_hasSubgaussianMGF_of_gaussianReal
    {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {X:Ω -> ℝ} {σ v:ℝ≥0}
    (hX:HasLaw X (gaussianReal 0 σ) P) (hσ:σ <= v) :
    HasSubgaussianMGF X v P where
  integrable_exp_mul t:=by
    rw [<- mgf_pos_iff,mgf_gaussianReal hX.map_eq t]
    exact Real.exp_pos _
  mgf_le t:=by
    rw [mgf_gaussianReal hX.map_eq t,zero_mul,zero_add]
    apply Real.exp_le_exp.mpr
    gcongr
theorem candidate_gaussian_absolute_tail_le
    {Ω:Type*} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {X:Ω -> ℝ} {σ v:ℝ≥0} {r:ℝ}
    (hX:HasLaw X (gaussianReal 0 σ) P) (hσ:σ <= v) (hr:0 <= r) :
    P.real {ω | r <= |X ω|} <= 2*Real.exp (-r ^ 2 / (2*v)):=by
  have h:=candidate_hasSubgaussianMGF_of_gaussianReal hX hσ
  have heq:{ω | r <= |X ω|}={ω | r <= X ω} ∪ {ω | r <= -X ω}:=by
    ext ω
    simp only [mem_setOf_eq,mem_union]
    exact le_abs
  rw [heq]
  calc
    _ <= P.real {ω | r <= X ω}+P.real {ω | r <= -X ω}:=measureReal_union_le _ _
    _ <= Real.exp (-r ^ 2 / (2*v))+Real.exp (-r ^ 2 / (2*v)) :=
      add_le_add (h.measure_ge_le hr) (h.neg.measure_ge_le hr)
    _=2*Real.exp (-r ^ 2 / (2*v)):=by ring
theorem candidate_gaussian_maximum_tail_le
    {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι]
    {P:Measure Ω} [IsProbabilityMeasure P]
    {X:ι -> Ω -> ℝ} {σ:ι -> ℝ≥0} {v:ℝ≥0} {r:ℝ}
    (hX:∀ i,HasLaw (X i) (gaussianReal 0 (σ i)) P)
    (hσ:∀ i,σ i ≤ v) (hr:0 ≤ r) :
    P.real {ω | ∃ i,r ≤ |X i ω|} ≤
      2*Fintype.card ι*Real.exp (-r ^ 2 / (2*v)):=by
  classical
  rw [show {ω | ∃ i,r ≤ |X i ω|}=⋃ i,{ω | r ≤ |X i ω|} by ext;simp]
  calc
    _ ≤ ∑ i,P.real {ω | r ≤ |X i ω|}:=measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i:ι,2*Real.exp (-r ^ 2 / (2*v)) :=
      Finset.sum_le_sum fun i _ ↦ candidate_gaussian_absolute_tail_le (hX i) (hσ i) hr
    _=2*Fintype.card ι*Real.exp (-r ^ 2 / (2*v)):=by simp;ring
theorem candidate_product_event_real_eq_integral
    {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Q:Measure Ω} {P:Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {E:Set (Ω × Ξ)} (hE:MeasurableSet E) :
    (Q.prod P).real E=∫ ω,P.real {ξ | (ω,ξ) ∈ E} ∂ Q:=by
  have hi:Integrable (E.indicator (fun _ ↦ (1:ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hE
  calc
    _=∫ z,E.indicator (fun _ ↦ (1:ℝ)) z ∂ Q.prod P:=by
      simpa using! (integral_indicator_const (μ:=Q.prod P) (1:ℝ) hE).symm
    _=∫ ω,∫ ξ,E.indicator (fun _ ↦ (1:ℝ)) (ω,ξ) ∂ P ∂ Q:=integral_prod _ hi
    _=_:=by
      apply integral_congr_ae
      filter_upwards [] with ω
      simpa [Set.indicator] using! integral_indicator_const (μ:=P) (1:ℝ)
        (hE.preimage (show Measurable (fun ξ:Ξ ↦ (ω,ξ)) from
          measurable_const.prodMk measurable_id))
theorem candidate_gaussian_maximum_tail_le_random_variance
    {Ω Ξ ι:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι]
    {Q:Measure Ω} {P:Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X:ι -> Ω × Ξ -> ℝ} {σ:Ω -> ι -> ℝ≥0} {V:Ω -> ℝ≥0}
    {v:ℝ≥0} {r:ℝ}
    (hXmeas:∀ i,Measurable (X i)) (hVmeas:Measurable V)
    (hX:∀ ω i,P.map (fun ξ ↦ X i (ω,ξ))=gaussianReal 0 (σ ω i))
    (hσ:∀ ω i,σ ω i ≤ V ω)
    (hVi:Integrable (fun ω ↦ (V ω:ℝ)) Q) (hv:0 < v) (hr:0 <= r) :
    (Q.prod P).real {z | ∃ i,r ≤ |X i z|} ≤
      (∫ ω,(V ω:ℝ) ∂ Q) / v +
        2*Fintype.card ι*Real.exp (-r ^ 2 / (2*v)):=by
  classical
  let E:Set (Ω × Ξ):={z | ∃ i,r ≤ |X i z|}
  let B:Set Ω:={ω | v < V ω}
  let c:ℝ:=2*Fintype.card ι*Real.exp (-r ^ 2 / (2*v))
  have hE:MeasurableSet E:=by
    change MeasurableSet {z | ∃ i,r ≤ |X i z|}
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i ↦ measurableSet_le measurable_const (hXmeas i).abs
  have hB:MeasurableSet B:=measurableSet_lt measurable_const hVmeas
  have hc:0 <= c:=by dsimp [c];positivity
  have hi:Integrable (E.indicator (fun _ ↦ (1:ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hE
  have hfiber:∀ ω,(∫ ξ,E.indicator (fun _ ↦ (1:ℝ)) (ω,ξ) ∂ P) =
      P.real {ξ | ∃ i,r ≤ |X i (ω,ξ)|}:=by
    intro ω
    simpa [Set.indicator,E] using! integral_indicator_const (μ:=P) (1:ℝ)
      (hE.preimage (show Measurable (fun ξ:Ξ ↦ (ω,ξ)) from
        measurable_const.prodMk measurable_id))
  have hfint:Integrable (fun ω ↦ P.real {ξ | ∃ i,r ≤ |X i (ω,ξ)|}) Q:=by
    simpa only [hfiber] using! hi.integral_prod_left
  have hfbound:∀ ω,P.real {ξ | ∃ i,r ≤ |X i (ω,ξ)|} ≤
      B.indicator (fun _ ↦ (1:ℝ)) ω+c:=by
    intro ω
    by_cases hω:ω ∈ B
    . simpa only [Set.indicator_of_mem hω] using!
        (measureReal_le_one (μ:=P) (s:={ξ | ∃ i,r ≤ |X i (ω,ξ)|})).trans
          (le_add_of_nonneg_right hc)
    . have hV:V ω <= v:=le_of_not_gt hω
      simpa only [Set.indicator_of_notMem hω,zero_add] using!
        candidate_gaussian_maximum_tail_le (X:=fun i ξ => X i (ω,ξ))
          (σ:=σ ω) (P:=P) (fun i => ⟨((hXmeas i).comp (measurable_const.prodMk measurable_id)).aemeasurable,hX ω i⟩) (fun i ↦ (hσ ω i).trans hV) hr
  have hint:=integral_mono hfint
    (((integrable_const (μ:=Q) (1:ℝ)).indicator hB).add (integrable_const c)) hfbound
  simp only [Pi.add_apply] at hint
  rw [integral_add ((integrable_const (μ:=Q) (1:ℝ)).indicator hB)
    (integrable_const c),integral_indicator_const _ hB,integral_const,
    probReal_univ,one_smul] at hint
  simp only [smul_eq_mul,mul_one] at hint
  have hvR:0 < (v:ℝ):=hv
  have hmark:=(hVi.div_const (v:ℝ)).measure_le_integral
    (ae_of_all _ fun ω ↦ div_nonneg (V ω).coe_nonneg hvR.le)
    (s:=B) (fun ω hω ↦ (one_le_div hvR).mpr (le_of_lt hω))
  have hmarkR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ div_nonneg (V ω).coe_nonneg hvR.le),
    integral_div] at hmarkR
  rw [candidate_product_event_real_eq_integral hE]
  exact hint.trans (add_le_add hmarkR (le_refl c))
theorem candidate_gaussian_maximum_tail_le_log_variance
    {Ω Ξ ι:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {Q:Measure Ω} {P:Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {X:ι -> Ω × Ξ -> ℝ} {σ:Ω -> ι -> ℝ≥0} {V:Ω -> ℝ≥0} {r:ℝ}
    (hXmeas:∀ i,Measurable (X i)) (hVmeas:Measurable V)
    (hX:∀ ω i,P.map (fun ξ ↦ X i (ω,ξ))=gaussianReal 0 (σ ω i))
    (hσ:∀ ω i,σ ω i ≤ V ω)
    (hVi:Integrable (fun ω ↦ (V ω:ℝ)) Q) (hr:0 < r) :
    (Q.prod P).real {z | ∃ i,r ≤ |X i z|} ≤
      4*Real.log (2*Fintype.card ι)*(∫ ω,(V ω:ℝ) ∂ Q) / r ^ 2 +
        1 / (2*Fintype.card ι):=by
  have hn:(0:ℝ) < Fintype.card ι:=Nat.cast_pos.mpr Fintype.card_pos
  have hn1:(1:ℝ) <= Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  have hl:0 < Real.log (2*Fintype.card ι):=Real.log_pos (by linarith)
  let v:ℝ≥0:=⟨r ^ 2 / (4*Real.log (2*Fintype.card ι)),by positivity⟩
  have hv:0 < v:=by change (0:ℝ) < r ^ 2 / (4*Real.log (2*Fintype.card ι));positivity
  have hvval:(v:ℝ)=r ^ 2 / (4*Real.log (2*Fintype.card ι)):=rfl
  have h:=candidate_gaussian_maximum_tail_le_random_variance
    hXmeas hVmeas hX hσ hVi hv hr.le
  have he:-r ^ 2 / (2*(v:ℝ))=-(2*Real.log (2*Fintype.card ι)):=by
    rw [hvval]
    field_simp [hr.ne',hl.ne']
    ring
  rw [he,Real.exp_neg,
    show 2*Real.log (2*Fintype.card ι) =
      Real.log (2*Fintype.card ι)+Real.log (2*Fintype.card ι) by ring,
    Real.exp_add,Real.exp_log (by positivity)] at h
  convert! h using 1
  rw [hvval]
  field_simp [hr.ne',hl.ne',hn.ne']
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariance
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateWeightedGram
    {ι Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ):Matrix ι ι ℝ :=
  fun i j => ∫ v,w v*f i v*f j v ∂μ
theorem candidateWeightedGram_quadratic
    {ι Ω:Type*} [Fintype ι] [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ)
    (hi:∀ i j,Integrable (fun v => w v*f i v*f j v) μ)
    (x:ι -> ℝ) :
    dotProduct (star x) (Matrix.mulVec (candidateWeightedGram μ f w) x) =
      ∫ v,w v*(∑ i,x i*f i v) ^ 2 ∂μ:=by
  classical
  have heq:(fun v => w v*(∑ i,x i*f i v) ^ 2) =
      (fun v => ∑ i,∑ j,x i*(w v*f i v*f j v)*x j):=by
    funext v
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hinner (i:ι) :
      (∫ v,∑ j,x i*(w v*f i v*f j v)*x j ∂μ) =
        ∑ j,x i*(∫ v,w v*f i v*f j v ∂μ)*x j:=by
    rw [integral_finsetSum Finset.univ
      (fun j _ => ((hi i j).const_mul (x i)).mul_const (x j))]
    simp only [integral_mul_const,integral_const_mul]
  rw [heq,integral_finsetSum]
  . simp_rw [hinner]
    simp [candidateWeightedGram,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc]
  . intro i _
    exact integrable_finsetSum _ fun j _ => ((hi i j).const_mul _).mul_const _
theorem candidateWeightedGram_posSemidef
    {ι Ω:Type*} [Finite ι] [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ)
    (hi:∀ i j,Integrable (fun v => w v*f i v*f j v) μ)
    (hw:∀ᵐ v ∂μ,0 ≤ w v \/ ∀ i,f i v=0) :
    (candidateWeightedGram μ f w).PosSemidef:=by
  let:=Fintype.ofFinite ι
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  . apply Matrix.IsHermitian.ext
    intro i j
    simp only [star_trivial,candidateWeightedGram]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  . intro x
    rw [candidateWeightedGram_quadratic μ f w hi x]
    apply integral_nonneg_of_ae
    filter_upwards [hw] with v hv
    rcases hv with hv | hv
    . exact mul_nonneg hv (sq_nonneg _)
    . simp [hv]
theorem candidateWeightedGram_sub_posSemidef
    {ι Ω:Type*} [Finite ι] [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w₀ w₁:Ω -> ℝ)
    (hi₀:∀ i j,Integrable (fun v => w₀ v*f i v*f j v) μ)
    (hi₁:∀ i j,Integrable (fun v => w₁ v*f i v*f j v) μ)
    (hw:∀ᵐ v ∂μ,w₀ v ≤ w₁ v \/ ∀ i,f i v=0) :
    (candidateWeightedGram μ f w₁ - candidateWeightedGram μ f w₀).PosSemidef:=by
  have heq:candidateWeightedGram μ f w₁ - candidateWeightedGram μ f w₀ =
      candidateWeightedGram μ f (fun v => w₁ v - w₀ v):=by
    ext i j
    simp only [candidateWeightedGram,Matrix.sub_apply]
    rw [<- integral_sub (hi₁ i j) (hi₀ i j)]
    apply integral_congr_ae
    filter_upwards [] with v
    ring
  rw [heq]
  apply candidateWeightedGram_posSemidef
  . intro i j
    simpa only [sub_mul] using! (hi₁ i j).sub (hi₀ i j)
  . filter_upwards [hw] with v hv
    exact hv.imp sub_nonneg.mpr id
theorem candidateWeightedGram_restrict
    {ι Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ) {S:Set Ω} (hS:MeasurableSet S) :
    candidateWeightedGram (μ.restrict S) f w =
      candidateWeightedGram μ f (S.indicator w):=by
  classical
  ext i j
  unfold candidateWeightedGram
  rw [<- integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv:v ∈ S <;> simp [hv]
theorem candidateWeightedGram_const_mul
    {ι Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ) (c:ℝ) :
    candidateWeightedGram μ f (fun v => c*w v)=c • candidateWeightedGram μ f w:=by
  ext i j
  simp only [candidateWeightedGram,Matrix.smul_apply,smul_eq_mul]
  rw [<- integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  ring
public noncomputable def candidateCovarianceDiagonal {ι:Type*}
    (r:ι -> ℝ) (C:Matrix ι ι ℝ):Matrix ι ι ℝ:=fun i j => r i*C i j*r j
theorem candidateWeightedGram_diagonal
    {ι Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (f:ι -> Ω -> ℝ) (w:Ω -> ℝ) (r:ι -> ℝ) :
    candidateCovarianceDiagonal r (candidateWeightedGram μ f w) =
      candidateWeightedGram μ (fun i v => r i*f i v) w:=by
  ext i j
  simp only [candidateCovarianceDiagonal,candidateWeightedGram]
  rw [<- integral_const_mul,<- integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with v
  ring
theorem candidateWeightedGram_exponential_shift
    {ι:Type*} (μ:Measure ℝ) (a:ℝ -> ℝ) (u:ι -> ℝ) (σ c L:ℝ) :
    candidateWeightedGram μ
      (fun i v => a (u i - v)*Real.exp (-σ*(u i - v))) (fun _ => 1 / L) =
    candidateWeightedGram μ
      (fun i v => Real.exp (-σ*(u i - c))*a (u i - v))
      (fun v => Real.exp (2*σ*(v - c)) / L):=by
  ext i j
  unfold candidateWeightedGram
  apply integral_congr_ae
  filter_upwards [] with v
  have hexp (i:ι):Real.exp (-σ*(u i - v)) =
      Real.exp (-σ*(u i - c))*Real.exp (σ*(v - c)):=by
    rw [<- Real.exp_add]
    congr 1
    ring
  have he:Real.exp (2*σ*(v - c))=Real.exp (σ*(v - c)) ^ 2:=by
    rw [pow_two,<- Real.exp_add]
    congr 1
    ring
  rw [hexp i,hexp j,he]
  ring
public noncomputable def candidateStationaryCovariance {ι:Type*}
    (a:ℝ -> ℝ) (u:ι -> ℝ) (σ L:ℝ):Matrix ι ι ℝ :=
  candidateWeightedGram volume
    (fun i v => a (u i - v)*Real.exp (-σ*(u i - v))) (fun _ => 1 / L)
public noncomputable def candidateWhiteCovariance {ι:Type*}
    (a:ℝ -> ℝ) (u:ι -> ℝ) (T:ℝ):Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
    (fun v => 1 / v)
theorem candidate_stationary_squarefree_covariance_domination
    {ι:Type*} [Finite ι] (a:ℝ -> ℝ) (u:ι -> ℝ)
    {σ V:ℝ} (hσ:0 <= σ) (hV:0 < V)
    (hiQ:∀ i j,Integrable (fun v =>
      Real.exp (2*σ*(v - V)) / V *
        (Real.exp (-σ*(u i - V))*a (u i - v)) *
        (Real.exp (-σ*(u j - V))*a (u j - v))))
    (hiC:∀ i j,IntegrableOn (fun v =>
      (1 / v)*(Real.exp (-σ*(u i - V))*a (u i - v)) *
        (Real.exp (-σ*(u j - V))*a (u j - v))) (Ici V)) :
    (candidateStationaryCovariance a u σ V -
      candidateCovarianceDiagonal (fun i => Real.exp (-σ*(u i - V)))
        (candidateWhiteCovariance a u V)).PosSemidef:=by
  classical
  unfold candidateStationaryCovariance candidateWhiteCovariance
  rw [candidateWeightedGram_exponential_shift _ _ _ σ V V,
    candidateWeightedGram_diagonal,candidateWeightedGram_restrict _ _ _ measurableSet_Ici]
  apply candidateWeightedGram_sub_posSemidef
  . intro i j
    have hi:=(integrable_indicator_iff measurableSet_Ici).mpr (hiC i j)
    convert! hi using 1
    funext v
    by_cases hv:v ∈ Ici V <;> simp [hv]
  . exact hiQ
  . filter_upwards [] with v
    left
    by_cases hv:v ∈ Ici V
    . rw [indicator_of_mem hv]
      have hvpos:0 < v:=hV.trans_le hv
      have he:1 <= Real.exp (2*σ*(v - V)) :=
        Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr hv))
      calc
        1 / v <= 1 / V:=one_div_le_one_div_of_le hV hv
        _ <= Real.exp (2*σ*(v - V)) / V:=div_le_div_of_nonneg_right he hV.le
    . rw [indicator_of_notMem hv]
      positivity
theorem candidate_complete_white_covariance_domination
    {ι:Type*} [Finite ι] (a:ℝ -> ℝ) (u:ι -> ℝ)
    {T σ β t₀ D:ℝ} (hT:0 < T) (hσ:0 <= σ)
    (huβ:∀ i,u i ≤ β*T) (huD:∀ i,u i ≤ t₀+D)
    (hazero:∀ x < 0,a x=0)
    (hiQ:∀ i j,IntegrableOn (fun v =>
      Real.exp (2*σ*(v - t₀)) / T*a (u i - v)*a (u j - v)) (Ici T))
    (hiC:∀ i j,IntegrableOn (fun v => (1 / v)*a (u i - v)*a (u j - v)) (Ici T)) :
    ((β*Real.exp (2*σ*D)) • candidateWhiteCovariance a u T -
      candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
        (fun v => Real.exp (2*σ*(v - t₀)) / T)).PosSemidef:=by
  unfold candidateWhiteCovariance
  rw [<- candidateWeightedGram_const_mul]
  apply candidateWeightedGram_sub_posSemidef
  . exact hiQ
  . intro i j
    convert! (hiC i j).const_mul (β*Real.exp (2*σ*D)) using 1
    funext v
    ring
  . filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    by_cases hall:∀ i,a (u i - v)=0
    . exact Or.inr hall
    . left
      push Not at hall
      obtain ⟨i,hi⟩:=hall
      have hvi:v <= u i:=by
        by_contra hh
        exact hi (hazero _ (sub_neg.mpr (lt_of_not_ge hh)))
      have hvT:0 < v:=hT.trans_le hv
      have hE:Real.exp (2*σ*(v - t₀)) <= Real.exp (2*σ*D):=by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (by linarith [huD i]) (by positivity)
      have hrec:1 / T <= β / v:=by
        apply (div_le_div_iff₀ hT hvT).mpr
        simpa only [one_mul] using! hvi.trans (huβ i)
      calc
        _ <= Real.exp (2*σ*D) / T:=div_le_div_of_nonneg_right hE hT.le
        _ <= Real.exp (2*σ*D)*(β / v):=by
          simpa only [mul_one_div] using! mul_le_mul_of_nonneg_left hrec (Real.exp_pos _).le
        _=_:=by ring
theorem candidate_truncated_covariance_rescale_eq
    {ι:Type*} (a:ℝ -> ℝ) (u:ι -> ℝ) (T σ t₀:ℝ) :
    candidateCovarianceDiagonal (fun i => Real.exp (σ*(u i - t₀)))
      (candidateWeightedGram (volume.restrict (Ici T))
        (fun i v => a (u i - v)*Real.exp (-σ*(u i - v))) (fun _ => 1 / T)) =
      candidateWeightedGram (volume.restrict (Ici T)) (fun i v => a (u i - v))
        (fun v => Real.exp (2*σ*(v - t₀)) / T):=by
  rw [candidateWeightedGram_diagonal]
  ext i j
  unfold candidateWeightedGram
  apply integral_congr_ae
  filter_upwards [] with v
  have he (i:ι):Real.exp (σ*(u i - t₀)) *
      (a (u i - v)*Real.exp (-σ*(u i - v))) =
      a (u i - v)*Real.exp (σ*(v - t₀)):=by
    calc
      _=a (u i - v) *
          (Real.exp (σ*(u i - t₀))*Real.exp (-σ*(u i - v))):=by ring
      _=_:=by
        rw [<- Real.exp_add]
        congr 2
        ring
  have hexp:Real.exp (2*σ*(v - t₀))=Real.exp (σ*(v - t₀)) ^ 2:=by
    rw [pow_two,<- Real.exp_add]
    congr 1
    ring
  rw [he i,he j,hexp]
  ring
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralConvolution
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def harperCandidateSquarefreeLogProcess (ω:Omega) (t:ℝ):ℝ :=
  if 0 <= t then GSquarefree ω ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0
theorem measurable_harperCandidateSquarefreeLogProcess :
    Measurable fun z:Omega × ℝ => harperCandidateSquarefreeLogProcess z.1 z.2:=by
  have hG:Measurable fun z:Omega × ℕ => GSquarefree z.1 z.2 :=
    measurable_from_prod_countable_left measurable_GSquarefree
  exact ((hG.comp (measurable_fst.prodMk
    (Real.measurable_exp.comp measurable_snd).nat_floor)).div
    (Real.measurable_exp.comp (measurable_snd.div_const 2))).ite
    (measurableSet_le measurable_const measurable_snd) measurable_const
theorem harperCandidateSquarefreeLogProcess_eq_quotient (ω:Omega) (t:ℝ) :
    harperCandidateSquarefreeLogProcess ω t =
      GSquarefree ω ⌊Real.exp t⌋₊ / Real.exp (t / 2):=by
  unfold harperCandidateSquarefreeLogProcess
  split_ifs with ht
  . rfl
  . have hf:⌊Real.exp t⌋₊=0:=Nat.floor_eq_zero.mpr
      (by simpa using! Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
    simp [hf,GSquarefree]
public noncomputable def candidateSquareTranslationWeight (σ:ℝ) (r:ℕ):ℝ :=
  (1 / (r:ℝ))*Real.exp (-2*σ*Real.log r)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCoefficientScaleEnergy
open MeasureTheory Set
namespace Erdos
namespace Problem1144
theorem squarefreePartialSum_eq_Ψ_of_le
    (omega:Problem520.Omega) {N y:ℕ} (hNy:N <= y) :
    Problem520.partialSum omega N=Problem520.Ψ omega N y:=by
  classical
  have hsmooth:Nat.smoothNumbersUpTo N (y+1) =
      (Finset.range N).image Nat.succ:=by
    ext n
    rw [Nat.mem_smoothNumbersUpTo]
    constructor
    . rintro ⟨hnN,hsmooth⟩
      have hn0:0 < n:=Nat.pos_of_ne_zero
        (Nat.ne_zero_of_mem_smoothNumbers hsmooth)
      rw [Finset.mem_image]
      exact ⟨n - 1,Finset.mem_range.mpr (by omega),by omega⟩
    . intro hn
      rw [Finset.mem_image] at hn
      rcases hn with ⟨k,hk,rfl⟩
      have hklt:k < N:=Finset.mem_range.mp hk
      exact ⟨by omega,
        Nat.mem_smoothNumbers_of_lt (Nat.succ_pos k) (by omega)⟩
  unfold Problem520.partialSum Problem520.Ψ
  rw [hsmooth,Finset.sum_image]
  exact Nat.succ_injective.injOn
theorem ΨReal_eq_squarefreePartialSum_of_le
    (omega:Problem520.Omega) {z:ℝ} {y:ℕ}
    (hzy:z <= (y:ℝ)) :
    Problem520.ΨReal omega z y =
      Problem520.partialSum omega ⌊z⌋₊:=by
  have hfloor:⌊z⌋₊ <= y:=Nat.floor_le_of_le hzy
  unfold Problem520.ΨReal
  exact (squarefreePartialSum_eq_Ψ_of_le omega hfloor).symm
public noncomputable def harperSquarefreeCoefficientPrefixEnergy
    (y:ℕ) (omega:Problem520.Omega):ℝ :=
  ∫ z in Set.Ioc (1:ℝ) (y:ℝ),
    |Problem520.ΨReal omega z y| ^ 2 / z ^ 2
theorem integrableOn_harperSquarefreeCoefficientPrefixEnergy
    (y:ℕ) (omega:Problem520.Omega) :
    IntegrableOn
      (fun z:ℝ ↦ |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
      (Set.Ioc (1:ℝ) (y:ℝ)):=by
  exact (Problem520.integrableOn_smoothEnergy_integrand omega y).mono_set
    (by
      intro z hz
      exact (show (0:ℝ) < z by linarith [hz.1]))
public noncomputable def harperSquarefreeCoefficientNormalizedEnergy
    (y:ℕ) (omega:Problem520.Omega):ℝ :=
  (2*Real.pi)*harperSquarefreeCoefficientPrefixEnergy y omega /
    Real.log (y:ℝ)
public def HarperSquarefreeCoefficientHalfMomentLowerBound (c:ℝ) (Y:ℕ):Prop :=
  ∀ y:ℕ,Y ≤ y -> 4 ≤ y ->
    c*harperInitialCriticalScale y ^ ((1:ℝ) / 2) <=
      ∫ omega,
        harperSquarefreeCoefficientNormalizedEnergy y omega ^ ((1:ℝ) / 2)
          ∂ Problem520.μ
public def HarperSquarefreeCoefficientHalfMomentLowerStatement:Prop :=
  ∃ c:ℝ,0 < c /\ ∃ Y:ℕ,
    HarperSquarefreeCoefficientHalfMomentLowerBound c Y
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateGaussianVariance
open MeasureTheory Set
namespace Erdos.Problem1144
theorem candidate_white_variance_ge_common_prefix
    {ι:Type*} (a:ℝ -> ℝ) (u:ι -> ℝ) (i:ι)
    {V B:ℝ} (hV:0 < V) (hB:0 <= B) (hu:V+B <= u i)
    (hprefix:IntegrableOn (fun s => a s ^ 2) (Ioc 0 B))
    (hwhite:IntegrableOn (fun v => (1 / v)*a (u i - v)*a (u i - v))
      (Ici V)) :
    (∫ s in Ioc 0 B,a s ^ 2) / u i <= candidateWhiteCovariance a u V i i:=by
  have hu0:0 < u i:=by linarith
  have hB':u i - B <= u i:=by linarith
  have hs:Ioc (u i - B) (u i) ⊆ Ici V:=by
    intro v hv
    change V <= v
    linarith [hv.1]
  have href:IntegrableOn (fun v => a (u i - v) ^ 2)
      (Ioc (u i - B) (u i)):=by
    have h:=((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mpr hprefix).comp_sub_left
      (u i)
    have h':IntervalIntegrable (fun v => a (u i - v) ^ 2) volume
        (u i - B) (u i):=by simpa only [sub_zero] using! h.symm
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB').mp h'
  have hchange:(∫ v in Ioc (u i - B) (u i),a (u i - v) ^ 2) =
      ∫ s in Ioc 0 B,a s ^ 2:=by
    rw [<- intervalIntegral.integral_of_le hB',
      intervalIntegral.integral_comp_sub_left (fun s => a s ^ 2) (u i)]
    simp only [sub_self,sub_sub_cancel]
    exact intervalIntegral.integral_of_le hB
  calc
    _=∫ v in Ioc (u i - B) (u i),(1 / u i)*a (u i - v) ^ 2:=by
      rw [integral_const_mul,hchange]
      ring
    _ <= ∫ v in Ioc (u i - B) (u i),(1 / v)*a (u i - v)*a (u i - v):=by
      apply integral_mono_ae (href.const_mul _) (hwhite.mono_set hs)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hv0:0 < v:=hV.trans_le (hs hv)
      have hrec:=one_div_le_one_div_of_le hv0 hv.2
      simpa only [pow_two,mul_assoc] using!
        mul_le_mul_of_nonneg_right hrec (sq_nonneg (a (u i - v)))
    _ <= candidateWhiteCovariance a u V i i:=by
      apply setIntegral_mono_set hwhite
      . filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
        have hv0:0 <= v:=hV.le.trans hv
        simpa only [pow_two,mul_assoc] using!
          mul_nonneg (one_div_nonneg.mpr hv0) (sq_nonneg (a (u i - v)))
      . exact Filter.Eventually.of_forall fun v hv => hs hv
theorem candidate_white_variance_ge_common_prefix_uniform
    {ι:Type*} (a:ℝ -> ℝ) (u:ι -> ℝ)
    {V B U:ℝ} (hV:0 < V) (hB:0 <= B)
    (hu:∀ i,V+B ≤ u i) (hU:∀ i,u i ≤ U)
    (hprefix:IntegrableOn (fun s => a s ^ 2) (Ioc 0 B))
    (hwhite:∀ i,IntegrableOn
      (fun v => (1 / v)*a (u i - v)*a (u i - v)) (Ici V)) (i:ι) :
    (∫ s in Ioc 0 B,a s ^ 2) / U <= candidateWhiteCovariance a u V i i:=by
  have hui:0 < u i:=by linarith [hu i]
  exact (div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _) hui (hU i)).trans
    (candidate_white_variance_ge_common_prefix a u i hV hB (hu i) hprefix (hwhite i))
theorem candidate_gSquarefree_eq_problem520 (omega:Omega) (n:ℕ) :
    gSquarefree omega n=Problem520.f omega n:=by
  classical
  by_cases hn:Squarefree n
  . have hker:sfKernel n=n.primeFactors:=by
      apply Finset.filter_eq_self.mpr
      intro p hp
      have hpf:=Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hn hpf.1 hpf.2.1]
    simp only [gSquarefree,Problem520.f,if_pos hn,f,hker]
    rfl
  . simp [gSquarefree,Problem520.f,hn]
theorem candidate_GSquarefree_eq_partialSum (omega:Omega) (N:ℕ) :
    GSquarefree omega N=Problem520.partialSum omega N:=by
  classical
  have hset:Finset.Icc 1 N=(Finset.range N).image Nat.succ:=by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    . intro hn
      exact ⟨n - 1,by omega,by omega⟩
    . rintro ⟨k,hk,rfl⟩
      omega
  simp only [GSquarefree,candidate_gSquarefree_eq_problem520,hset,
    Finset.sum_image Nat.succ_injective.injOn,Problem520.partialSum]
theorem candidate_squarefree_log_eq_partialSum (omega:Omega) (t:ℝ) :
    harperCandidateSquarefreeLogProcess omega t =
      if 0 <= t then Problem520.partialSum omega ⌊Real.exp t⌋₊ / Real.exp (t / 2) else 0:=by
  simp only [harperCandidateSquarefreeLogProcess,candidate_GSquarefree_eq_partialSum]
theorem candidate_exp_image_log_prefix {y:ℕ} (hy:1 <= y) :
    Real.exp '' Ioc (0:ℝ) (Real.log (y:ℝ))=Ioc (1:ℝ) (y:ℝ):=by
  have hy0:(0:ℝ) < y:=by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hy
  ext z
  constructor
  . rintro ⟨t,ht,rfl⟩
    constructor
    . simpa only [Real.exp_zero] using! Real.exp_lt_exp.mpr ht.1
    . simpa only [Real.exp_log hy0] using! Real.exp_le_exp.mpr ht.2
  . intro hz
    have hz0:0 < z:=lt_trans zero_lt_one hz.1
    exact ⟨Real.log z,⟨Real.log_pos hz.1,Real.log_le_log hz0 hz.2⟩,
      Real.exp_log hz0⟩
theorem candidate_squarefree_log_sq_change
    (omega:Problem520.Omega) {y:ℕ} {t:ℝ}
    (ht:t ∈ Ioc (0:ℝ) (Real.log (y:ℝ))) (hy:1 <= y) :
    |Real.exp t| • (|Problem520.ΨReal omega (Real.exp t) y| ^ 2 / (Real.exp t) ^ 2) =
      harperCandidateSquarefreeLogProcess omega t ^ 2:=by
  have hy0:(0:ℝ) < y:=by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hy
  have he:Real.exp t <= (y:ℝ):=by
    simpa only [Real.exp_log hy0] using! Real.exp_le_exp.mpr ht.2
  rw [ΨReal_eq_squarefreePartialSum_of_le omega he]
  have hsq:Real.exp (t / 2) ^ 2=Real.exp t:=by
    rw [pow_two,<- Real.exp_add]
    congr 1
    ring
  simp only [candidate_squarefree_log_eq_partialSum,if_pos ht.1.le,
    abs_of_pos (Real.exp_pos t),
    smul_eq_mul,sq_abs,div_pow,hsq]
  field_simp
theorem candidate_squarefree_log_prefix_energy_eq
    (omega:Problem520.Omega) {y:ℕ} (hy:1 <= y) :
    (∫ t in Ioc (0:ℝ) (Real.log (y:ℝ)),
      harperCandidateSquarefreeLogProcess omega t ^ 2) =
      harperSquarefreeCoefficientPrefixEnergy y omega:=by
  have h:=integral_image_eq_integral_abs_deriv_smul
    (s:=Ioc (0:ℝ) (Real.log (y:ℝ))) measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun z:ℝ => |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
  rw [candidate_exp_image_log_prefix hy] at h
  rw [harperSquarefreeCoefficientPrefixEnergy,h]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    (candidate_squarefree_log_sq_change omega ht hy).symm
theorem candidate_squarefree_log_prefix_integrable
    (omega:Problem520.Omega) {y:ℕ} (hy:1 <= y) :
    IntegrableOn (fun t => harperCandidateSquarefreeLogProcess omega t ^ 2)
      (Ioc (0:ℝ) (Real.log (y:ℝ))):=by
  have h:=integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s:=Ioc (0:ℝ) (Real.log (y:ℝ))) measurableSet_Ioc
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun z:ℝ => |Problem520.ΨReal omega z y| ^ 2 / z ^ 2)
  rw [candidate_exp_image_log_prefix hy] at h
  exact (h.mp (integrableOn_harperSquarefreeCoefficientPrefixEnergy y omega)).congr_fun
    (fun t ht => candidate_squarefree_log_sq_change omega ht hy) measurableSet_Ioc
theorem candidate_squarefree_log_abs_le_exp_half
    (omega:Omega) {t b:ℝ} (htb:t <= b) :
    |harperCandidateSquarefreeLogProcess omega t| <= Real.exp (b / 2):=by
  have hG (N:ℕ):|GSquarefree omega N| <= (N:ℝ):=by
    unfold GSquarefree
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N,|gSquarefree omega n|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro n _
        by_cases hn:Squarefree n <;> simp [gSquarefree,hn]
      _=N:=by simp
  by_cases ht:0 <= t
  . rw [harperCandidateSquarefreeLogProcess,if_pos ht,abs_div,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ <= (⌊Real.exp t⌋₊:ℝ) / Real.exp (t / 2) :=
        div_le_div_of_nonneg_right (hG _) (Real.exp_pos _).le
      _ <= Real.exp t / Real.exp (t / 2) :=
        div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le
      _=Real.exp (t / 2):=by rw [<- Real.exp_sub];congr 1;ring
      _ <= Real.exp (b / 2):=Real.exp_le_exp.mpr (by linarith)
  . simpa [harperCandidateSquarefreeLogProcess,ht] using! (Real.exp_pos (b / 2)).le
theorem candidate_squarefree_white_variance_integrable
    (omega:Omega) {V:ℝ} (hV:0 < V) (u:ℝ) :
    IntegrableOn (fun v => (1 / v)*harperCandidateSquarefreeLogProcess omega (u - v) *
      harperCandidateSquarefreeLogProcess omega (u - v)) (Ici V):=by
  let q:ℝ -> ℝ:=fun v => (1 / v)*harperCandidateSquarefreeLogProcess omega (u - v) *
    harperCandidateSquarefreeLogProcess omega (u - v)
  have hmeas:Measurable q:=by
    have hm:Measurable fun v:ℝ => harperCandidateSquarefreeLogProcess omega (u - v) :=
      measurable_harperCandidateSquarefreeLogProcess.comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))
    exact ((measurable_const.div measurable_id).mul hm).mul hm
  have hi:IntegrableOn q (Icc V u):=by
    apply Integrable.of_bound hmeas.aestronglyMeasurable
      ((1 / V)*Real.exp (u / 2) ^ 2)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have hv0:0 < v:=hV.trans_le hv.1
    have hma:=candidate_squarefree_log_abs_le_exp_half omega
      (show u - v <= u by linarith)
    have hrec:1 / v <= 1 / V:=one_div_le_one_div_of_le hV hv.1
    simp only [q,Real.norm_eq_abs,abs_mul,abs_div,abs_one,abs_of_pos hv0]
    have hs:=mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (abs_nonneg _) (Real.exp_pos _).le).mpr hma) (one_div_nonneg.mpr hv0.le)
    calc
      _=(1 / v) * |harperCandidateSquarefreeLogProcess omega (u - v)| ^ 2:=by ring
      _ <= (1 / v)*Real.exp (u / 2) ^ 2:=hs
      _ <= (1 / V)*Real.exp (u / 2) ^ 2:=mul_le_mul_of_nonneg_right hrec (sq_nonneg _)
  have hi':Integrable ((Icc V u).indicator q) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hi
  have hi'':IntegrableOn ((Icc V u).indicator q) (Ici V):=hi'.integrableOn
  exact hi''.congr_fun (fun v hv => by
    by_cases hvu:v <= u
    . exact indicator_of_mem (show v ∈ Icc V u from ⟨hv,hvu⟩) q
    . have hneg:u - v < 0:=by linarith
      simp [q,harperCandidateSquarefreeLogProcess,not_le.mpr hneg,hvu]) measurableSet_Ici
theorem candidate_squarefree_white_variance_ge_coefficient_energy
    {ι:Type*} (omega:Omega) (u:ι -> ℝ)
    {V U:ℝ} {y:ℕ} (hV:0 < V) (hy:1 <= y)
    (hu:∀ i,V+Real.log (y:ℝ) ≤ u i) (hU:∀ i,u i ≤ U) (i:ι) :
    harperSquarefreeCoefficientPrefixEnergy y omega / U <=
      candidateWhiteCovariance (harperCandidateSquarefreeLogProcess omega) u V i i:=by
  rw [<- candidate_squarefree_log_prefix_energy_eq omega hy]
  apply candidate_white_variance_ge_common_prefix_uniform _ _ hV
    (Real.log_nonneg (by exact_mod_cast hy)) hu hU
    (candidate_squarefree_log_prefix_integrable omega hy)
  exact fun i => candidate_squarefree_white_variance_integrable omega hV (u i)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralTransform
open MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem520.CaichWoverX
open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Interval Topology
namespace Erdos
namespace Problem520
theorem integral_sq_sum_f_finset (s:Finset ℕ) :
    ∫ omega,(∑ n ∈ s,f omega n) ^ 2 ∂μ =
      ∑ n ∈ s,if Squarefree n then 1 else 0:=by
  rw [show (fun omega:Omega ↦ (∑ n ∈ s,f omega n) ^ 2) =
      fun omega ↦ ∑ m ∈ s,∑ n ∈ s,f omega m*f omega n by
    funext omega
    rw [pow_two,Finset.sum_mul_sum],
    integral_finsetSum s (fun m _ ↦
      integrable_finsetSum s fun n _ ↦ integrable_f_mul_f m n)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [integral_finsetSum s
    (fun n _ ↦ integrable_f_mul_f m n)]
  by_cases hsq:Squarefree m
  . rw [if_pos hsq]
    have hdiag :
        (∫ omega,f omega m*f omega m ∂μ)=1:=by
      rw [integral_f_mul_f]
      simp [hsq]
    rw [<- hdiag]
    apply Finset.sum_eq_single m
    . intro n hn hne
      rw [integral_f_mul_f,if_neg]
      exact fun h ↦ hne h.2.2.symm
    . exact fun h ↦ (h hm).elim
  . rw [if_neg hsq]
    apply Finset.sum_eq_zero
    intro n hn
    rw [integral_f_mul_f]
    simp [hsq]
theorem integral_sq_sum_f_finset_le_card (s:Finset ℕ) :
    ∫ omega,(∑ n ∈ s,f omega n) ^ 2 ∂μ ≤ s.card:=by
  rw [integral_sq_sum_f_finset]
  calc
    (∑ n ∈ s,if Squarefree n then 1 else 0) ≤
        ∑ _n ∈ s,(1:ℝ):=by
      gcongr with n hn
      split_ifs <;> norm_num
    _=s.card:=by simp
end Problem520
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateSpectralIntegrability
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
theorem candidate_integral_GSquarefree_sq_le (N:ℕ) :
    (∫ ω,GSquarefree ω N ^ 2 ∂ mu) <= (N:ℝ):=by
  simpa only [GSquarefree,candidate_gSquarefree_eq_problem520,
    Nat.card_Icc,Nat.add_sub_cancel] using!
      Problem520.integral_sq_sum_f_finset_le_card (Finset.Icc 1 N)
theorem candidate_integrable_squarefreeLog_pow (t:ℝ) (k:ℕ) :
    Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t ^ k) mu:=by
  apply Integrable.of_bound
    ((measurable_harperCandidateSquarefreeLogProcess.comp
      measurable_prodMk_right).pow_const k).aestronglyMeasurable
    (Real.exp (t / 2) ^ k)
  filter_upwards [] with ω
  rw [norm_pow,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (candidate_squarefree_log_abs_le_exp_half ω le_rfl) _
theorem candidate_integral_squarefreeLog_sq_le_one (t:ℝ) :
    (∫ ω,harperCandidateSquarefreeLogProcess ω t ^ 2 ∂ mu) <= 1:=by
  simp_rw [harperCandidateSquarefreeLogProcess_eq_quotient,div_pow]
  rw [integral_div]
  have hexp:Real.exp (t / 2) ^ 2=Real.exp t:=by
    rw [pow_two,<- Real.exp_add]
    congr 1
    ring
  rw [hexp,div_le_one (Real.exp_pos t)]
  exact (candidate_integral_GSquarefree_sq_le _).trans
    (Nat.floor_le (Real.exp_pos t).le)
theorem candidate_integral_abs_squarefreeLog_le_two (t:ℝ) :
    (∫ ω,|harperCandidateSquarefreeLogProcess ω t| ∂ mu) <= 2:=by
  have hfirst:Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t) mu:=by
    simpa only [pow_one] using! candidate_integrable_squarefreeLog_pow t 1
  have hsecond:=candidate_integrable_squarefreeLog_pow t 2
  have h:=integral_mono hfirst.abs (hsecond.add (integrable_const (1:ℝ)))
    (fun ω => show |harperCandidateSquarefreeLogProcess ω t| <=
        harperCandidateSquarefreeLogProcess ω t ^ 2+1 by
      nlinarith [sq_nonneg (|harperCandidateSquarefreeLogProcess ω t| - 1),
        sq_abs (harperCandidateSquarefreeLogProcess ω t)])
  simp only [Pi.add_apply] at h
  rw [integral_add hsecond (integrable_const (1:ℝ))] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith [candidate_integral_squarefreeLog_sq_le_one t]
theorem candidate_integrable_squarefree_damped_product {σ:ℝ} (hσ:0 < σ) :
    Integrable (fun z:ℝ × Omega => Real.exp (-σ*z.1) *
      harperCandidateSquarefreeLogProcess z.2 z.1) ((volume.restrict (Ioi 0)).prod mu):=by
  let F:ℝ × Omega -> ℝ:=fun z => Real.exp (-σ*z.1) *
    harperCandidateSquarefreeLogProcess z.2 z.1
  have hF:Measurable F :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (measurable_harperCandidateSquarefreeLogProcess.comp measurable_swap)
  have hexp:IntegrableOn (fun t:ℝ => Real.exp (-σ*t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  . apply ae_of_all
    intro t
    have hi:Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t) mu:=by
      simpa only [pow_one] using! candidate_integrable_squarefreeLog_pow t 1
    exact hi.const_mul (Real.exp (-σ*t))
  . apply (hexp.mul_const 2).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    change ‖∫ ω,‖Real.exp (-σ*t)*harperCandidateSquarefreeLogProcess ω t‖ ∂ mu‖ <= _
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (candidate_integral_abs_squarefreeLog_le_two t)
      (Real.exp_pos _).le
theorem candidate_squarefree_damped_integrable_of_integrableOn
    (ω:Omega) (σ:ℝ)
    (h:IntegrableOn (fun t => Real.exp (-σ*t) *
      harperCandidateSquarefreeLogProcess ω t) (Ioi 0)) :
    Integrable (fun t => Real.exp (-σ*t)*harperCandidateSquarefreeLogProcess ω t):=by
  have hneg:IntegrableOn (fun t => Real.exp (-σ*t) *
      harperCandidateSquarefreeLogProcess ω t) (Iio 0):=by
    apply (integrableOn_zero (μ:=volume) (s:=Iio (0:ℝ))).congr_fun
      _ measurableSet_Iio
    intro t ht
    change t < 0 at ht
    simp [harperCandidateSquarefreeLogProcess,not_le.mpr ht]
  have hpos:IntegrableOn (fun t => Real.exp (-σ*t) *
      harperCandidateSquarefreeLogProcess ω t) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi'
      (by simp:volume ({(0:ℝ)}:Set ℝ) ≠ ⊤)).mpr h
  simpa only [Iio_union_Ici,integrableOn_univ] using! hneg.union hpos
theorem candidate_ae_integrable_squarefree_damped {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ mu,Integrable (fun t => Real.exp (-σ*t) *
      harperCandidateSquarefreeLogProcess ω t):=by
  filter_upwards [(candidate_integrable_squarefree_damped_product hσ).prod_left_ae] with ω hω
  exact candidate_squarefree_damped_integrable_of_integrableOn ω σ hω
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralFinite
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateSquarefreeLogApprox (ω:Omega) (N:ℕ) (t:ℝ):ℝ :=
  GSquarefree ω (min N ⌊Real.exp t⌋₊) / Real.exp (t / 2)
public noncomputable def candidateComplexLaplaceAtom (s:ℂ) (n:ℕ):ℝ -> ℂ :=
  (Ici (Real.log (n:ℝ))).indicator (fun t => Complex.exp (-s*t))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralLimit
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateZetaWindow
open Complex Filter Set Topology
namespace Erdos.Problem1144
public noncomputable def harperPoleRemovedZetaInv:ℂ -> ℂ :=
  Function.update (fun s ↦ (riemannZeta s)⁻¹) 1 0
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralWindow
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
public noncomputable def candidateLogSpectralDensity
    (a:ℝ -> ℝ) (σ L τ:ℝ):ℝ :=
  ‖Fourier.fourierIntegral Real.fourierChar volume
    (fun t => ((Real.exp (-σ*t)*a t:ℝ):ℂ)) (τ / (2*Real.pi))‖ ^ 2 /
      (2*Real.pi*L)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralTail
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal
namespace Erdos.Problem1144
public noncomputable def candidateSquarefreeAngularFourier (ω:Omega) (σ τ:ℝ):ℂ :=
  Fourier.fourierIntegral Real.fourierChar volume
    (fun t => ((Real.exp (-σ*t)*harperCandidateSquarefreeLogProcess ω t:ℝ):ℂ))
    (τ / (2*Real.pi))
public noncomputable def candidateSquarefreeSpectralTailVariance (ω:Omega) (σ H:ℝ):ℝ :=
  σ / (2*Real.pi)*∫ τ in {τ:ℝ | H < |τ|},
    ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralParseval
open MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace Topology
namespace Erdos.Problem1144
theorem candidate_literal_fourier_eq_L2_ae {f:ℝ -> ℂ}
    (hf:Integrable f) (hf₂:MemLp f 2) :
    (𝓕 f) =ᵐ[volume] ((𝓕 hf₂.toLp:Lp ℂ 2 (volume:Measure ℝ)):ℝ -> ℂ):=by
  have hcont:Continuous (𝓕 f):=by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 hf₂.toLp)).locallyIntegrable (by norm_num))
  intro g hg hc
  let φ:SchwartzMap ℝ ℂ :=
    (hc.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
      (show ContDiff ℝ (↑(⊤:ℕ∞)) (Complex.ofRealCLM ∘ g) by fun_prop)
  have h:=congrArg (fun d:TemperedDistribution ℝ ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq hf₂.toLp)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at h
  have hp:=VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=LinearMap.mul ℝ ℝ) (μ:=volume) (ν:=volume)
    Real.continuous_fourierChar continuous_mul φ.integrable hf
  change (∫ ξ,(∫ v,Real.fourierChar (-(v*ξ)) • φ v) • f ξ) =
    ∫ x,φ x • (∫ v,Real.fourierChar (-(x*v)) • f v) at hp
  have hp':(∫ ξ,(𝓕 φ) ξ • f ξ)=∫ x,φ x • (𝓕 f) x:=by
    simpa only [SchwartzMap.fourier_coe,Real.fourier_real_eq,mul_comm] using! hp
  have he:(∫ ξ,(𝓕 φ) ξ • (hf₂.toLp:ℝ -> ℂ) ξ) =
      ∫ ξ,(𝓕 φ) ξ • f ξ:=by
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx]
  rw [he,hp'] at h
  simpa only [φ,Function.comp_apply,
    Complex.ofRealCLM_apply,Complex.real_smul] using! h
theorem candidate_literal_fourier_memLp_two {f:ℝ -> ℂ}
    (hf:Integrable f) (hf₂:MemLp f 2):MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (candidate_literal_fourier_eq_L2_ae hf hf₂)).mpr
    (Lp.memLp (𝓕 hf₂.toLp))
theorem candidate_literal_fourier_toL2_eq {f:ℝ -> ℂ}
    (hf:Integrable f) (hf₂:MemLp f 2) (hF₂:MemLp (𝓕 f) 2) :
    𝓕 hf₂.toLp=hF₂.toLp:=by
  apply (LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot
      (E:=ℝ) (F:=ℂ) (μ:=volume) (p:=2)))
  change Lp.toTemperedDistribution (𝓕 hf₂.toLp) =
    Lp.toTemperedDistribution hF₂.toLp
  rw [<- Lp.fourier_toTemperedDistribution_eq]
  ext g
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply]
  calc
    (∫ x,(𝓕 g) x • (hf₂.toLp:ℝ -> ℂ) x)=∫ x,(𝓕 g) x • f x:=by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp] with x hx
      rw [hx]
    _=∫ x,g x • (𝓕 f) x:=by
      have hp:=VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L:=LinearMap.mul ℝ ℝ) (μ:=volume) (ν:=volume)
        Real.continuous_fourierChar continuous_mul g.integrable hf
      change (∫ ξ,(∫ v,Real.fourierChar (-(v*ξ)) • g v) • f ξ) =
        ∫ x,g x • (∫ v,Real.fourierChar (-(x*v)) • f v) at hp
      simpa only [SchwartzMap.fourier_coe,Real.fourier_real_eq,mul_comm] using! hp
    _=∫ x,g x • (hF₂.toLp:ℝ -> ℂ) x:=by
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp] with x hx
      rw [hx]
theorem candidate_literal_fourier_inner_integral_eq {f g:ℝ -> ℂ}
    (hf:Integrable f) (hg:Integrable g)
    (hf₂:MemLp f 2) (hg₂:MemLp g 2) :
    (∫ ξ,⟪(𝓕 f) ξ,(𝓕 g) ξ⟫)=∫ t,⟪f t,g t⟫:=by
  have hF₂:=candidate_literal_fourier_memLp_two hf hf₂
  have hG₂:=candidate_literal_fourier_memLp_two hg hg₂
  have h:=Lp.inner_fourier_eq hf₂.toLp hg₂.toLp
  rw [candidate_literal_fourier_toL2_eq hf hf₂ hF₂,
    candidate_literal_fourier_toL2_eq hg hg₂ hG₂,
    L2.inner_def,L2.inner_def] at h
  calc
    _=∫ ξ,⟪(hF₂.toLp:ℝ -> ℂ) ξ,(hG₂.toLp:ℝ -> ℂ) ξ⟫:=by
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp,hG₂.coeFn_toLp] with x hx hy
      rw [hx,hy]
    _=∫ t,⟪(hf₂.toLp:ℝ -> ℂ) t,(hg₂.toLp:ℝ -> ℂ) t⟫:=h
    _=∫ t,⟪f t,g t⟫:=by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with x hx hy
      rw [hx,hy]
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralCovarianceIntegrability
open MeasureTheory Set
open scoped ENNReal
namespace Erdos.Problem1144
theorem candidate_integrable_damped_linear_moment
    (a:Omega -> ℝ -> ℝ)
    (ha:Measurable fun z:Omega × ℝ => a z.1 z.2)
    (hi:∀ t,Integrable (fun ω => a ω t) mu)
    (hb:∀ t,0 ≤ t -> (∫ ω,|a ω t| ∂ mu) ≤ 2+t)
    (hz:∀ ω t,t < 0 -> a ω t=0)
    {σ:ℝ} (hσ:0 < σ) :
    Integrable (fun z:ℝ × Omega => Real.exp (-σ*z.1)*a z.2 z.1)
      (volume.prod mu):=by
  let B:ℝ -> ℝ:=(Ici 0).indicator (fun t => Real.exp (-σ*t)*(2+t))
  have hB:Integrable B:=by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    apply (integrableOn_Ici_iff_integrableOn_Ioi (μ:=volume)).mpr
    simpa only [div_inv_eq_mul,mul_neg,neg_mul,mul_comm] using!
      candidate_integrable_laplace_majorant (inv_pos.mpr hσ)
  have hF:Measurable fun z:ℝ × Omega => Real.exp (-σ*z.1)*a z.2 z.1 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (ha.comp measurable_swap)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  . exact ae_of_all _ fun t => (hi t).const_mul (Real.exp (-σ*t))
  . apply hB.mono' hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    by_cases ht:0 <= t
    . simp only [B,indicator,mem_Ici,if_pos ht]
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
    . simp only [hz _ _ (lt_of_not_ge ht),mul_zero,norm_zero,integral_zero]
      simp [B,ht]
theorem candidate_ae_integrable_complete_damped {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ mu,Integrable (fun t => Real.exp (-σ*t) *
      harperCandidateLogProcess ω t):=by
  apply (candidate_integrable_damped_linear_moment harperCandidateLogProcess
    measurable_harperCandidateLogProcess candidate_integrable_logProcess
    (fun _ ht => candidate_integral_abs_logProcess_le ht) _ hσ).prod_left_ae
  intro ω t ht
  simp [harperCandidateLogProcess,not_le.mpr ht]
theorem candidate_ae_memLp_damped_of_second_moment
    (a:Omega -> ℝ -> ℝ)
    (ha:Measurable fun z:Omega × ℝ => a z.1 z.2)
    (hi:∀ t,Integrable (fun ω => a ω t ^ 2) mu)
    (hb:∀ t,0 ≤ t -> (∫ ω,a ω t ^ 2 ∂ mu) ≤ 2+t)
    (hz:∀ ω t,t < 0 -> a ω t=0)
    {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ mu,MemLp (fun t => Real.exp (-σ*t)*a ω t) 2:=by
  have hp:=candidate_integrable_damped_linear_moment
    (fun ω t => a ω t ^ 2) (ha.pow_const 2) hi
    (fun t ht => by simpa only [abs_sq] using! hb t ht)
    (fun ω t ht => by simp [hz ω t ht]) (by positivity:0 < 2*σ)
  filter_upwards [hp.prod_left_ae] with ω hω
  have hm:Measurable fun t => Real.exp (-σ*t)*a ω t :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (ha.comp measurable_prodMk_left)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  convert! hω using 1
  funext t
  rw [mul_pow,<- Real.exp_nat_mul]
  congr 2
  ring
theorem candidate_ae_memLp_squarefree_damped {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ mu,MemLp (fun t => Real.exp (-σ*t) *
      harperCandidateSquarefreeLogProcess ω t) 2:=by
  apply candidate_ae_memLp_damped_of_second_moment
    harperCandidateSquarefreeLogProcess measurable_harperCandidateSquarefreeLogProcess
    (fun t => candidate_integrable_squarefreeLog_pow t 2) _ _ hσ
  . intro t ht
    exact (candidate_integral_squarefreeLog_sq_le_one t).trans (by linarith)
  . intro ω t ht
    simp [harperCandidateSquarefreeLogProcess,not_le.mpr ht]
theorem candidate_ae_memLp_complete_damped {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ mu,MemLp (fun t => Real.exp (-σ*t) *
      harperCandidateLogProcess ω t) 2:=by
  apply candidate_ae_memLp_damped_of_second_moment
    harperCandidateLogProcess measurable_harperCandidateLogProcess
    candidate_integrable_logProcess_sq _ _ hσ
  . intro t ht
    exact (candidate_integral_logProcess_sq_le ht).trans (by linarith)
  . intro ω t ht
    simp [harperCandidateLogProcess,not_le.mpr ht]
theorem candidateCylinderLaw_ae_damped_L1_L2
    (s:Finset ℕ) (η:s -> Bool) {σ:ℝ} (hσ:0 < σ) :
    ∀ᵐ ω ∂ candidateCylinderLaw s η,
      (Integrable (fun t => Real.exp (-σ*t)*harperCandidateLogProcess ω t) /\
       MemLp (fun t => Real.exp (-σ*t)*harperCandidateLogProcess ω t) 2) /\
      (Integrable (fun t => Real.exp (-σ*t)*harperCandidateSquarefreeLogProcess ω t) /\
       MemLp (fun t => Real.exp (-σ*t)*harperCandidateSquarefreeLogProcess ω t) 2):=by
  apply ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [candidate_ae_integrable_complete_damped hσ,
    candidate_ae_memLp_complete_damped hσ,candidate_ae_integrable_squarefree_damped hσ,
    candidate_ae_memLp_squarefree_damped hσ] with ω ha₁ ha₂ hm₁ hm₂
  exact ⟨⟨ha₁,ha₂⟩,⟨hm₁,hm₂⟩⟩
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralCovariance
open MeasureTheory Set FourierTransform
open scoped BigOperators ComplexInnerProductSpace
namespace Erdos.Problem1144
public noncomputable def candidateSpectralCovariance {ι:Type*}
    (μ:Measure ℝ) (u:ι -> ℝ) (w:ℝ -> ℝ):Matrix ι ι ℝ :=
  candidateWeightedGram μ (fun i τ => Real.cos (u i*τ)) w +
    candidateWeightedGram μ (fun i τ => Real.sin (u i*τ)) w
theorem candidate_integrable_trig_product
    {μ:Measure ℝ} {w:ℝ -> ℝ} (hw:Integrable w μ)
    (f g:ℝ -> ℝ) (hf:Measurable f) (hg:Measurable g)
    (hf₁:∀ x,‖f x‖ ≤ 1) (hg₁:∀ x,‖g x‖ ≤ 1) :
    Integrable (fun x => w x*f x*g x) μ:=by
  exact (hw.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hf₁)).mul_bdd
    hg.aestronglyMeasurable (ae_of_all _ hg₁)
theorem candidate_integrable_cos_product
    {μ:Measure ℝ} {w:ℝ -> ℝ} (hw:Integrable w μ) (u v:ℝ) :
    Integrable (fun τ => w τ*Real.cos (u*τ)*Real.cos (v*τ)) μ :=
  candidate_integrable_trig_product hw _ _ (by fun_prop) (by fun_prop)
    (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)
theorem candidate_integrable_sin_product
    {μ:Measure ℝ} {w:ℝ -> ℝ} (hw:Integrable w μ) (u v:ℝ) :
    Integrable (fun τ => w τ*Real.sin (u*τ)*Real.sin (v*τ)) μ :=
  candidate_integrable_trig_product hw _ _ (by fun_prop) (by fun_prop)
    (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)
theorem candidateSpectralCovariance_posSemidef {ι:Type*} [Finite ι]
    (μ:Measure ℝ) (u:ι -> ℝ) {w:ℝ -> ℝ}
    (hw:Integrable w μ) (hn:∀ᵐ τ ∂μ,0 ≤ w τ) :
    (candidateSpectralCovariance μ u w).PosSemidef:=by
  apply Matrix.PosSemidef.add
  . apply candidateWeightedGram_posSemidef
    . exact fun i j => candidate_integrable_cos_product hw (u i) (u j)
    . exact hn.mono fun _ h => Or.inl h
  . apply candidateWeightedGram_posSemidef
    . exact fun i j => candidate_integrable_sin_product hw (u i) (u j)
    . exact hn.mono fun _ h => Or.inl h
theorem candidateSpectralCovariance_restrict {ι:Type*}
    (μ:Measure ℝ) (u:ι -> ℝ) (w:ℝ -> ℝ) {S:Set ℝ} (hS:MeasurableSet S) :
    candidateSpectralCovariance (μ.restrict S) u w =
      candidateSpectralCovariance μ u (S.indicator w):=by
  unfold candidateSpectralCovariance
  rw [candidateWeightedGram_restrict _ _ _ hS,candidateWeightedGram_restrict _ _ _ hS]
theorem candidate_integrable_inner_memLp {f g:ℝ -> ℂ}
    (hf:MemLp f 2) (hg:MemLp g 2):Integrable fun x => ⟪f x,g x⟫:=by
  apply (L2.integrable_inner hf.toLp hg.toLp).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [hx,hy]
theorem candidate_inner_phases_re (α β:ℝ) (z:ℂ) :
    (⟪Real.fourierChar α • z,Real.fourierChar β • z⟫:ℂ).re =
      ‖z‖ ^ 2*(Real.cos (2*Real.pi*α)*Real.cos (2*Real.pi*β) +
        Real.sin (2*Real.pi*α)*Real.sin (2*Real.pi*β)):=by
  rw [<- Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [Circle.smul_def,Real.fourierChar_apply,Complex.mul_re,
    Complex.mul_im,Complex.exp_re,Complex.exp_im]
  ring
theorem candidate_real_translate_covariance_fourier {f:ℝ -> ℝ}
    (hf:Integrable f) (hf₂:MemLp f 2) (u v:ℝ) :
    (∫ x,f (u - x)*f (v - x)) =
      ∫ ξ,‖𝓕 (fun t => (f t:ℂ)) ξ‖ ^ 2 *
        (Real.cos (2*Real.pi*(u*ξ))*Real.cos (2*Real.pi*(v*ξ)) +
         Real.sin (2*Real.pi*(u*ξ))*Real.sin (2*Real.pi*(v*ξ))):=by
  let F:ℝ -> ℂ:=fun t => (f t:ℂ)
  have hu₂:MemLp (fun x => F (x+u)) 2 :=
    hf₂.ofReal.comp_measurePreserving (measurePreserving_add_right volume u)
  have hv₂:MemLp (fun x => F (x+v)) 2 :=
    hf₂.ofReal.comp_measurePreserving (measurePreserving_add_right volume v)
  have hu₁:Integrable (fun x => F (x+u)):=hf.ofReal.comp_add_right u
  have hv₁:Integrable (fun x => F (x+v)):=hf.ofReal.comp_add_right v
  have hP:=candidate_literal_fourier_inner_integral_eq hu₁ hv₁ hu₂ hv₂
  have hi:=candidate_integrable_inner_memLp
    (candidate_literal_fourier_memLp_two hu₁ hu₂)
    (candidate_literal_fourier_memLp_two hv₁ hv₂)
  have hshift (a ξ:ℝ):𝓕 (fun x => F (x+a)) ξ =
      Real.fourierChar (a*ξ) • 𝓕 F ξ:=by
    have h:=congrFun
      (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume F a) ξ
    simpa only [Real.fourier_real_eq,Fourier.fourierIntegral_def,
      Function.comp_apply] using! h
  have hre:(∫ ξ,‖𝓕 F ξ‖ ^ 2 *
      (Real.cos (2*Real.pi*(u*ξ))*Real.cos (2*Real.pi*(v*ξ)) +
       Real.sin (2*Real.pi*(u*ξ))*Real.sin (2*Real.pi*(v*ξ)))) =
      ∫ x,f (x+u)*f (x+v):=by
    have hr:=congrArg Complex.re hP
    have hir:(∫ ξ,(⟪𝓕 (fun x => F (x+u)) ξ,
        𝓕 (fun x => F (x+v)) ξ⟫:ℂ).re) =
        (∫ ξ,⟪𝓕 (fun x => F (x+u)) ξ,𝓕 (fun x => F (x+v)) ξ⟫).re :=
      integral_re hi
    rw [<- hir] at hr
    simp_rw [hshift,candidate_inner_phases_re] at hr
    have hc:(∫ x,⟪F (x+u),F (x+v)⟫) =
        ((∫ x,f (x+u)*f (x+v):ℝ):ℂ):=by
      simp only [F,RCLike.inner_apply',Complex.conj_ofReal,
        <- Complex.ofReal_mul,integral_complex_ofReal]
    rw [hc,Complex.ofReal_re] at hr
    exact hr
  rw [hre]
  convert! (integral_neg_eq_self (fun x => f (x+u)*f (x+v)) volume) using 1
  congr 1
  funext x
  simp only [sub_eq_add_neg,add_comm]
theorem candidateLogSpectralDensity_integrable {a:ℝ -> ℝ} {σ L:ℝ}
    (ha:Integrable (fun t => Real.exp (-σ*t)*a t))
    (ha₂:MemLp (fun t => Real.exp (-σ*t)*a t) 2) :
    Integrable (candidateLogSpectralDensity a σ L):=by
  have hF:=(candidate_literal_fourier_memLp_two ha.ofReal ha₂.ofReal).integrable_norm_pow
    (by decide:2 ≠ 0)
  have hdiv:=(hF.comp_div (by positivity:2*Real.pi ≠ 0)).div_const
    (2*Real.pi*L)
  simpa only [candidateLogSpectralDensity,Real.fourier_real_eq,
    Fourier.fourierIntegral_def] using! hdiv
theorem candidateSpectralCovariance_apply {ι:Type*}
    (μ:Measure ℝ) (u:ι -> ℝ) {w:ℝ -> ℝ} (hw:Integrable w μ) (i j:ι) :
    candidateSpectralCovariance μ u w i j =
      ∫ τ,w τ*(Real.cos (u i*τ)*Real.cos (u j*τ) +
        Real.sin (u i*τ)*Real.sin (u j*τ)) ∂μ:=by
  simp only [candidateSpectralCovariance,candidateWeightedGram,Matrix.add_apply]
  rw [<- integral_add (candidate_integrable_cos_product hw (u i) (u j))
    (candidate_integrable_sin_product hw (u i) (u j))]
  apply integral_congr_ae
  filter_upwards [] with τ
  ring
theorem candidate_angular_integral_normalization (g:ℝ -> ℝ) (L:ℝ) :
    (∫ τ,g (τ / (2*Real.pi)) / (2*Real.pi*L)) =
      (1 / L)*∫ ξ,g ξ:=by
  rw [integral_div,Measure.integral_comp_div,
    abs_of_pos (by positivity:0 < 2*Real.pi)]
  simp only [smul_eq_mul]
  by_cases hL:L=0
  . simp [hL]
  . field_simp
theorem candidateStationaryCovariance_eq_spectral {ι:Type*}
    (a:ℝ -> ℝ) (u:ι -> ℝ) (σ L:ℝ)
    (ha:Integrable (fun t => Real.exp (-σ*t)*a t))
    (ha₂:MemLp (fun t => Real.exp (-σ*t)*a t) 2) :
    candidateStationaryCovariance a u σ L =
      candidateSpectralCovariance volume u (candidateLogSpectralDensity a σ L):=by
  ext i j
  rw [candidateSpectralCovariance_apply volume u
    (candidateLogSpectralDensity_integrable ha ha₂)]
  let f:ℝ -> ℝ:=fun t => Real.exp (-σ*t)*a t
  let g:ℝ -> ℝ:=fun ξ => ‖𝓕 (fun t => (f t:ℂ)) ξ‖ ^ 2 *
    (Real.cos (2*Real.pi*(u i*ξ))*Real.cos (2*Real.pi*(u j*ξ)) +
     Real.sin (2*Real.pi*(u i*ξ))*Real.sin (2*Real.pi*(u j*ξ)))
  have ht:candidateStationaryCovariance a u σ L i j =
      (1 / L)*∫ x,f (u i - x)*f (u j - x):=by
    simp only [candidateStationaryCovariance,candidateWeightedGram]
    rw [<- integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [f]
    ring
  rw [ht,candidate_real_translate_covariance_fourier ha ha₂]
  change (1 / L)*∫ ξ,g ξ=_
  rw [<- candidate_angular_integral_normalization g L]
  apply integral_congr_ae
  filter_upwards [] with τ
  have hp:2*Real.pi ≠ 0:=by positivity
  have hi:2*Real.pi*(u i*(τ / (2*Real.pi)))=u i*τ:=by field_simp
  have hj:2*Real.pi*(u j*(τ / (2*Real.pi)))=u j*τ:=by field_simp
  simp only [g,hi,hj,candidateLogSpectralDensity,Real.fourier_real_eq,
    Fourier.fourierIntegral_def,f]
  ring
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTailVariance
open MeasureTheory Set
namespace Erdos.Problem1144
public noncomputable def candidateCompleteStationaryTailVariance (ω:Omega) (c T W:ℝ):ℝ :=
  (1 / T)*∫ t in Ioi (c*T),Real.exp (-2*W*t / T) *
    harperCandidateLogProcess ω t ^ 2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTailGaussian
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal Topology
namespace Erdos.Problem1144
theorem candidate_gaussian_maximum_on_event_le
    {Ω Ξ ι:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype ι] [Nonempty ι]
    {Q:Measure Ω} {P:Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {E:Set Ω} (hE:MeasurableSet E) {X:ι -> Ω × Ξ -> ℝ}
    {σ:Ω -> ι -> ℝ≥0} {V:Ω -> ℝ} {A r:ℝ}
    (hXm:∀ i,Measurable (X i))
    (hX:∀ ω i,P.map (fun ξ => X i (ω,ξ))=gaussianReal 0 (σ ω i))
    (hA:0 ≤ A) (hV:∀ ω,0 ≤ V ω) (hVi:Integrable V Q)
    (hσ:∀ᵐ ω ∂ Q,ω ∈ E -> ∀ i,(σ ω i:ℝ) ≤ A+V ω) (hr:0 < r) :
    (Q.prod P).real {z | z.1 ∈ E /\ ∃ i,r ≤ |X i z|} ≤
      4*Real.log (2*Fintype.card ι)*(A+∫ ω,V ω ∂ Q) / r ^ 2 +
        1 / (2*Fintype.card ι):=by
  have hn:(0:ℝ) < Fintype.card ι:=Nat.cast_pos.mpr Fintype.card_pos
  have hn1:(1:ℝ) <= Fintype.card ι:=by exact_mod_cast Fintype.card_pos
  have hl:0 < Real.log (2*Fintype.card ι):=Real.log_pos (by linarith)
  let v:ℝ≥0:=⟨r ^ 2 / (4*Real.log (2*Fintype.card ι)),by positivity⟩
  have hvval:(v:ℝ)=r ^ 2 / (4*Real.log (2*Fintype.card ι)):=rfl
  have hv:0 < (v:ℝ):=div_pos (sq_pos_of_pos hr) (mul_pos (by norm_num) hl)
  let b:ℝ:=2*Fintype.card ι*Real.exp (-r ^ 2 / (2*v))
  have hb:0 <= b:=by dsimp [b];positivity
  let F:Set (Ω × Ξ):={z | z.1 ∈ E /\ ∃ i,r ≤ |X i z|}
  have hF:MeasurableSet F:=by
    apply (hE.preimage measurable_fst).inter
    change MeasurableSet {z | ∃ i,r ≤ |X i z|}
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (hXm i).abs
  have hi:Integrable (F.indicator (fun _ => (1:ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hF
  have hfiber (ω:Ω):(∫ ξ,F.indicator (fun _ => (1:ℝ)) (ω,ξ) ∂ P) =
      P.real {ξ | (ω,ξ) ∈ F}:=by
    simpa [indicator] using! integral_indicator_const (μ:=P) (1:ℝ)
      (hF.preimage (measurable_const.prodMk measurable_id))
  have hpoint:∀ᵐ ω ∂ Q,
      (∫ ξ,F.indicator (fun _ => (1:ℝ)) (ω,ξ) ∂ P) <= (A+V ω) / v+b:=by
    filter_upwards [hσ] with ω hω
    rw [hfiber]
    by_cases hωE:ω ∈ E
    . have hf:{ξ | (ω,ξ) ∈ F}={ξ | ∃ i,r ≤ |X i (ω,ξ)|}:=by
        ext ξ
        simp [F,hωE]
      rw [hf]
      by_cases hs:A+V ω <= v
      . exact (candidate_gaussian_maximum_tail_le (X:=fun i ξ => X i (ω,ξ))
          (σ:=σ ω) (P:=P) (fun i => ⟨((hXm i).comp (measurable_const.prodMk measurable_id)).aemeasurable,hX ω i⟩)
          (fun i => show σ ω i <= v from (hω hωE i).trans hs) hr.le).trans
            (le_add_of_nonneg_left (div_nonneg (add_nonneg hA (hV ω)) hv.le))
      . exact (measureReal_le_one (μ:=P)).trans
          ((one_le_div hv).mpr (le_of_not_ge hs) |>.trans (le_add_of_nonneg_right hb))
    . have hempty:{ξ | (ω,ξ) ∈ F}=∅:=by ext ξ;simp [F,hωE]
      rw [hempty,measureReal_empty]
      exact add_nonneg (div_nonneg (add_nonneg hA (hV ω)) hv.le) hb
  have hint:=integral_mono_ae hi.integral_prod_left
    (((integrable_const A).add hVi).div_const (v:ℝ) |>.add (integrable_const b)) hpoint
  have hprob:(Q.prod P).real F=∫ ω,∫ ξ,
      F.indicator (fun _ => (1:ℝ)) (ω,ξ) ∂ P ∂ Q:=by
    rw [<- integral_prod _ hi]
    simpa using! (integral_indicator_const (μ:=Q.prod P) (1:ℝ) hF).symm
  rw [<- hprob] at hint
  simp only [Pi.add_apply] at hint
  have hAi:Integrable (fun ω => A+V ω) Q:=(integrable_const A).add hVi
  rw [integral_add (hAi.div_const (v:ℝ)) (integrable_const b),integral_div] at hint
  have hsum:(∫ ω,A+V ω ∂ Q)=A+∫ ω,V ω ∂ Q:=by
    calc
      _=(∫ _ω,A ∂ Q)+∫ ω,V ω ∂ Q:=integral_add (integrable_const A) hVi
      _=_:=by simp
  rw [hsum] at hint
  simp only [integral_const,probReal_univ,one_smul] at hint
  have he:-r ^ 2 / (2*(v:ℝ))=-(2*Real.log (2*Fintype.card ι)):=by
    rw [hvval]
    field_simp
    ring
  dsimp [b] at hint
  rw [he,Real.exp_neg,
    show 2*Real.log (2*Fintype.card ι) =
      Real.log (2*Fintype.card ι)+Real.log (2*Fintype.card ι) by ring,
    Real.exp_add,Real.exp_log (by positivity)] at hint
  convert! hint using 1
  rw [hvval]
  field_simp
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateDampedCompleteEnergy
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace Erdos.Problem1144
public noncomputable def candidateDampedCompleteEnergy (σ:ℝ) (ω:Omega):ℝ :=
  σ*∫ t in Ioi (0:ℝ),Real.exp (-2*σ*t)*harperCandidateLogProcess ω t ^ 2
theorem measurable_candidateDampedCompleteEnergy (σ:ℝ) :
    Measurable (candidateDampedCompleteEnergy σ):=by
  have hm:Measurable fun z:Omega × ℝ =>
      Real.exp (-2*σ*z.2)*harperCandidateLogProcess z.1 z.2 ^ 2 :=
    (by fun_prop:Measurable fun z:Omega × ℝ => Real.exp (-2*σ*z.2)).mul
      (measurable_harperCandidateLogProcess.pow_const 2)
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right
    hm.stronglyMeasurable (ν:=volume.restrict (Ioi (0:ℝ)))).measurable
theorem candidateDampedCompleteEnergy_nonneg {σ:ℝ} (hσ:0 <= σ) (ω:Omega) :
    0 <= candidateDampedCompleteEnergy σ ω:=by
  exact mul_nonneg hσ (integral_nonneg fun _ => by positivity)
theorem candidateCylinderLaw_ae_stationaryTailVariance_le_dampedEnergy
    (s:Finset ℕ) (η:s -> Bool) {c T W:ℝ}
    (hc:0 <= c) (hT:0 < T) (hW:0 < W) :
    ∀ᵐ ω ∂ candidateCylinderLaw s η,
      candidateCompleteStationaryTailVariance ω c T W <=
        (2*Real.exp (-c*W) / W)*candidateDampedCompleteEnergy (W / (2*T)) ω:=by
  have hhalf:0 < W / (2*T):=by positivity
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hW hT),
    candidateCylinderLaw_ae_damped_L1_L2 s η hhalf] with ω hfull hhalfpath
  have hf:Integrable (fun t => Real.exp (-2*W*t / T) *
      harperCandidateLogProcess ω t ^ 2):=by
    have h:=hfull.1.2.integrable_sq
    convert! h using 1
    funext t
    rw [mul_pow,<- Real.exp_nat_mul]
    congr 2
    ring
  have hh:Integrable (fun t => Real.exp (-W*t / T) *
      harperCandidateLogProcess ω t ^ 2):=by
    have h:=hhalfpath.1.2.integrable_sq
    convert! h using 1
    funext t
    rw [mul_pow,<- Real.exp_nat_mul]
    congr 2
    ring
  have hbound:∀ t ∈ Ioi (c*T),
      Real.exp (-2*W*t / T)*harperCandidateLogProcess ω t ^ 2 <=
        Real.exp (-c*W)*(Real.exp (-W*t / T)*harperCandidateLogProcess ω t ^ 2):=by
    intro t ht
    have hct:c <= t / T:=(le_div_iff₀ hT).mpr ht.le
    have hx:-2*W*t / T <= -c*W+-W*t / T:=by
      have h:=mul_le_mul_of_nonneg_left hct hW.le
      linear_combination h
    have he:=Real.exp_le_exp.mpr hx
    rw [Real.exp_add] at he
    simpa only [mul_assoc] using! mul_le_mul_of_nonneg_right he
      (sq_nonneg (harperCandidateLogProcess ω t))
  have hi:=setIntegral_mono_on hf.integrableOn
    (hh.const_mul (Real.exp (-c*W))).integrableOn measurableSet_Ioi hbound
  rw [integral_const_mul] at hi
  have hsub:Ioi (c*T) ⊆ Ioi (0:ℝ) :=
    Ioi_subset_Ioi (mul_nonneg hc hT.le)
  have hregion:=setIntegral_mono_set hh.integrableOn
    (ae_of_all _ fun _ => by positivity) hsub.eventuallyLE
  have htotal:=hi.trans (mul_le_mul_of_nonneg_left hregion (Real.exp_pos _).le)
  have hscaled:=mul_le_mul_of_nonneg_left htotal (by positivity:0 <= 1 / T)
  unfold candidateCompleteStationaryTailVariance candidateDampedCompleteEnergy
  have hexp (t:ℝ):-2*(W / (2*T))*t=-W*t / T:=by ring
  simp_rw [hexp]
  convert! hscaled using 1
  field_simp
theorem candidate_stationary_gaussian_maximum_on_energy_cap_le
    {Ξ ι:Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P:Measure Ξ} [IsProbabilityMeasure P]
    (s:Finset ℕ) (η:s -> Bool) {c T W M r:ℝ}
    (hc:0 <= c) (hT:0 < T) (hW:0 < W) (hM:0 <= M) (hr:0 < r)
    {X:ι -> Omega × Ξ -> ℝ} {v:Omega -> ι -> ℝ≥0}
    (hXm:∀ i,Measurable (X i))
    (hX:∀ ω i,P.map (fun ξ => X i (ω,ξ))=gaussianReal 0 (v ω i))
    (hv:∀ᵐ ω ∂ candidateCylinderLaw s η,∀ i,
      (v ω i:ℝ) <= candidateCompleteStationaryTailVariance ω c T W) :
    ((candidateCylinderLaw s η).prod P).real
      {z | candidateDampedCompleteEnergy (W / (2*T)) z.1 <= M /\
        ∃ i,r ≤ |X i z|} ≤
      4*Real.log (2*Fintype.card ι)*(2*Real.exp (-c*W) / W*M) / r ^ 2 +
        1 / (2*Fintype.card ι):=by
  have hE:MeasurableSet {ω | candidateDampedCompleteEnergy (W / (2*T)) ω <= M} :=
    measurableSet_le (measurable_candidateDampedCompleteEnergy _) measurable_const
  have h:=candidate_gaussian_maximum_on_event_le hE hXm hX
    (V:=fun _ => 0) (A:=2*Real.exp (-c*W) / W*M)
    (by positivity) (fun _ => le_rfl) (integrable_const 0)
    (by
      filter_upwards [hv,
        candidateCylinderLaw_ae_stationaryTailVariance_le_dampedEnergy s η hc hT hW]
        with ω hω htail
      intro hcap i
      exact (hω i).trans (htail.trans (by
        simpa using! mul_le_mul_of_nonneg_left hcap
          (by positivity:0 <= 2*Real.exp (-c*W) / W)))) hr
  simpa using! h
theorem candidate_dampedEnergy_cap_probability_le
    {Q:Measure Omega} [IsProbabilityMeasure Q] {σ q M:ℝ}
    (hσ:0 <= σ) (hq:0 < q) (hM:0 < M)
    (hi:Integrable (fun ω => candidateDampedCompleteEnergy σ ω ^ q) Q) :
    Q.real {ω | M < candidateDampedCompleteEnergy σ ω} <=
      (∫ ω,candidateDampedCompleteEnergy σ ω ^ q ∂ Q) / M ^ q:=by
  have hMp:0 < M ^ q:=Real.rpow_pos_of_pos hM q
  have h:=(hi.div_const (M ^ q)).measure_le_integral
    (ae_of_all _ fun ω => div_nonneg
      (Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ ω) _) hMp.le)
    (s:={ω | M < candidateDampedCompleteEnergy σ ω})
    (fun ω hω => (one_le_div hMp).mpr (Real.rpow_le_rpow hM.le hω.le hq.le))
  have hreal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => div_nonneg
    (Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ ω) _) hMp.le),
    integral_div] at hreal
  exact hreal
theorem candidate_stationary_gaussian_maximum_le_energy_moment
    {Ξ ι:Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P:Measure Ξ} [IsProbabilityMeasure P]
    (s:Finset ℕ) (η:s -> Bool) {c T W M q r:ℝ}
    (hc:0 <= c) (hT:0 < T) (hW:0 < W) (hM:0 < M) (hq:0 < q) (hr:0 < r)
    {X:ι -> Omega × Ξ -> ℝ} {v:Omega -> ι -> ℝ≥0}
    (hXm:∀ i,Measurable (X i))
    (hX:∀ ω i,P.map (fun ξ => X i (ω,ξ))=gaussianReal 0 (v ω i))
    (hv:∀ᵐ ω ∂ candidateCylinderLaw s η,∀ i,
      (v ω i:ℝ) <= candidateCompleteStationaryTailVariance ω c T W)
    (hi:Integrable (fun ω => candidateDampedCompleteEnergy (W / (2*T)) ω ^ q)
      (candidateCylinderLaw s η)) :
    ((candidateCylinderLaw s η).prod P).real {z | ∃ i,r ≤ |X i z|} ≤
      4*Real.log (2*Fintype.card ι)*(2*Real.exp (-c*W) / W*M) / r ^ 2 +
        1 / (2*Fintype.card ι) +
        (∫ ω,candidateDampedCompleteEnergy (W / (2*T)) ω ^ q
          ∂ candidateCylinderLaw s η) / M ^ q:=by
  have hcap:=candidate_stationary_gaussian_maximum_on_energy_cap_le
    s η hc hT hW hM.le hr hXm hX hv
  have hmark:=candidate_dampedEnergy_cap_probability_le (by positivity) hq hM hi
  have hsub:{z:Omega × Ξ | ∃ i,r ≤ |X i z|} ⊆
      {z | candidateDampedCompleteEnergy (W / (2*T)) z.1 ≤ M /\ ∃ i,r ≤ |X i z|} ∪
      ({ω | M < candidateDampedCompleteEnergy (W / (2*T)) ω} ×ˢ (univ:Set Ξ)):=by
    intro z hz
    by_cases h:candidateDampedCompleteEnergy (W / (2*T)) z.1 <= M
    . exact Or.inl ⟨h,hz⟩
    . exact Or.inr ⟨lt_of_not_ge h,mem_univ _⟩
  have h:=(measureReal_mono (μ:=(candidateCylinderLaw s η).prod P) hsub).trans
    (measureReal_union_le _ _)
  rw [measureReal_prod_prod,probReal_univ,mul_one] at h
  exact h.trans (add_le_add hcap hmark)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinTiltedLaw
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinEulerRadius (p:ℕ) (a:ℝ):ℝ :=
  (p:ℝ) ^ (-(1+a) / 2)
theorem harperRankinEulerRadius_nonneg (p:ℕ) (a:ℝ) :
    0 <= harperRankinEulerRadius p a :=
  Real.rpow_nonneg (Nat.cast_nonneg p) _
theorem harperRankinEulerRadius_le_inv_sqrt
    {p:ℕ} (hp:1 <= p) {a:ℝ} (ha:0 <= a) :
    harperRankinEulerRadius p a <= (Real.sqrt (p:ℝ))⁻¹:=by
  have hpR:(1:ℝ) <= (p:ℝ):=by exact_mod_cast hp
  have hexp:-(1+a) / 2 <= -(1:ℝ) / 2:=by linarith
  calc
    harperRankinEulerRadius p a <= (p:ℝ) ^ (-(1:ℝ) / 2):=by
      exact Real.rpow_le_rpow_of_exponent_le hpR hexp
    _=(Real.sqrt (p:ℝ))⁻¹:=by
      rw [show -(1:ℝ) / 2=-((1:ℝ) / 2) by ring,
        Real.rpow_neg (Nat.cast_nonneg p),<- Real.sqrt_eq_rpow]
public noncomputable def harperRankinEulerFactor
    (omega:Problem520.Omega) (p:ℕ) (a t:ℝ):ℝ :=
  (1+Problem520.ε omega p*harperRankinEulerRadius p a *
      Real.cos (t*Real.log (p:ℝ))) ^ 2 +
    (Problem520.ε omega p*harperRankinEulerRadius p a *
      Real.sin (t*Real.log (p:ℝ))) ^ 2
theorem harperRankinEulerFactor_nonneg
    (omega:Problem520.Omega) (p:ℕ) (a t:ℝ) :
    0 <= harperRankinEulerFactor omega p a t:=by
  unfold harperRankinEulerFactor
  positivity
theorem harperRankinEulerFactor_eq
    (omega:Problem520.Omega) (p:ℕ) (a t:ℝ) :
    harperRankinEulerFactor omega p a t =
      1+harperRankinEulerRadius p a ^ 2 +
        2*Problem520.ε omega p*harperRankinEulerRadius p a *
          Real.cos (t*Real.log (p:ℝ)):=by
  have htrig:=Real.sin_sq_add_cos_sq (t*Real.log (p:ℝ))
  have heps:=Problem520.ε_sq omega p
  unfold harperRankinEulerFactor
  calc
    (1+Problem520.ε omega p*harperRankinEulerRadius p a *
          Real.cos (t*Real.log (p:ℝ))) ^ 2 +
        (Problem520.ε omega p*harperRankinEulerRadius p a *
          Real.sin (t*Real.log (p:ℝ))) ^ 2 =
      1+2*Problem520.ε omega p*harperRankinEulerRadius p a *
          Real.cos (t*Real.log (p:ℝ)) +
        Problem520.ε omega p ^ 2*harperRankinEulerRadius p a ^ 2 *
          (Real.sin (t*Real.log (p:ℝ)) ^ 2 +
            Real.cos (t*Real.log (p:ℝ)) ^ 2):=by ring
    _=_:=by rw [htrig,heps];ring
public noncomputable def harperRankinEulerNormalizer (p:ℕ) (a:ℝ):ℝ :=
  1+harperRankinEulerRadius p a ^ 2
theorem harperRankinEulerNormalizer_pos (p:ℕ) (a:ℝ) :
    0 < harperRankinEulerNormalizer p a:=by
  unfold harperRankinEulerNormalizer
  positivity
public noncomputable def harperRankinTiltBias (p:ℕ) (a t:ℝ):ℝ :=
  2*harperRankinEulerRadius p a *
      Real.cos (t*Real.log (p:ℝ)) /
    harperRankinEulerNormalizer p a
theorem harperRankinEulerFactor_div_normalizer_eq
    (omega:Problem520.Omega) (p:ℕ) (a t:ℝ) :
    harperRankinEulerFactor omega p a t /
        harperRankinEulerNormalizer p a =
      1+harperRankinTiltBias p a t*Problem520.ε omega p:=by
  rw [harperRankinEulerFactor_eq]
  unfold harperRankinTiltBias harperRankinEulerNormalizer
  field_simp [ne_of_gt (harperRankinEulerNormalizer_pos p a)]
public noncomputable def harperRankinCoordinateFactor
    (p:ℕ) (a t:ℝ) (b:Bool):ℝ :=
  harperRankinEulerFactor (fun _ ↦ b) p a t
public noncomputable def harperRankinTiltedCoinWeight
    (p:ℕ) (a t:ℝ) (b:Bool):ℝ :=
  harperRankinCoordinateFactor p a t b /
    (2*harperRankinEulerNormalizer p a)
theorem harperRankinTiltedCoinWeight_nonneg
    (p:ℕ) (a t:ℝ) (b:Bool) :
    0 <= harperRankinTiltedCoinWeight p a t b:=by
  unfold harperRankinTiltedCoinWeight harperRankinCoordinateFactor
  exact div_nonneg
    (harperRankinEulerFactor_nonneg (fun _ ↦ b) p a t)
    (mul_nonneg (by norm_num) (harperRankinEulerNormalizer_pos p a).le)
theorem harperRankinCoordinateFactor_false_add_true
    (p:ℕ) (a t:ℝ) :
    harperRankinCoordinateFactor p a t false +
        harperRankinCoordinateFactor p a t true =
      2*harperRankinEulerNormalizer p a:=by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq,harperRankinEulerFactor_eq]
  simp [Problem520.ε,harperRankinEulerNormalizer]
  ring
theorem harperRankinTiltedCoinWeight_false_add_true
    (p:ℕ) (a t:ℝ) :
    harperRankinTiltedCoinWeight p a t false +
        harperRankinTiltedCoinWeight p a t true=1:=by
  unfold harperRankinTiltedCoinWeight
  rw [<- add_div,harperRankinCoordinateFactor_false_add_true]
  field_simp [ne_of_gt (harperRankinEulerNormalizer_pos p a)]
theorem harperRankinTiltedCoinWeight_eq_affine
    (p:ℕ) (a t:ℝ) (b:Bool) :
    harperRankinTiltedCoinWeight p a t b =
      (1+harperRankinTiltBias p a t*Problem520.cubeSign b) / 2:=by
  unfold harperRankinTiltedCoinWeight harperRankinCoordinateFactor
  have hnormalized :=
    harperRankinEulerFactor_div_normalizer_eq (fun _ ↦ b) p a t
  have heps:Problem520.ε (fun _ ↦ b) p=Problem520.cubeSign b:=by
    cases b <;> rfl
  rw [heps] at hnormalized
  calc
    harperRankinEulerFactor (fun _ ↦ b) p a t /
        (2*harperRankinEulerNormalizer p a) =
      (harperRankinEulerFactor (fun _ ↦ b) p a t /
        harperRankinEulerNormalizer p a) / 2:=by ring
    _=_:=by rw [hnormalized]
public noncomputable def harperRankinTiltedCoinWeightNNReal
    (p:ℕ) (a t:ℝ) (b:Bool):ℝ≥0 :=
  ⟨harperRankinTiltedCoinWeight p a t b,
    harperRankinTiltedCoinWeight_nonneg p a t b⟩
theorem harperRankinTiltedCoinWeightNNReal_false_add_true
    (p:ℕ) (a t:ℝ) :
    harperRankinTiltedCoinWeightNNReal p a t false +
        harperRankinTiltedCoinWeightNNReal p a t true=1:=by
  ext
  exact harperRankinTiltedCoinWeight_false_add_true p a t
public noncomputable def harperRankinTiltedCoin
    (p:ℕ) (a t:ℝ):Measure Bool :=
  (harperRankinTiltedCoinWeightNNReal p a t false:ℝ≥0∞) •
      Measure.dirac false +
    (harperRankinTiltedCoinWeightNNReal p a t true:ℝ≥0∞) •
      Measure.dirac true
public instance harperRankinTiltedCoin_isProbabilityMeasure
    (p:ℕ) (a t:ℝ) :
    IsProbabilityMeasure (harperRankinTiltedCoin p a t) where
  measure_univ:=by
    simp [harperRankinTiltedCoin]
    rw [<- ENNReal.coe_add,
      harperRankinTiltedCoinWeightNNReal_false_add_true]
    simp
@[simp] theorem harperRankinTiltedCoin_apply_singleton
    (p:ℕ) (a t:ℝ) (b:Bool) :
    harperRankinTiltedCoin p a t {b} =
      (harperRankinTiltedCoinWeightNNReal p a t b:ℝ≥0∞):=by
  cases b <;> simp [harperRankinTiltedCoin]
theorem integral_harperRankinTiltedCoin
    (p:ℕ) (a t:ℝ) (g:Bool -> ℝ) :
    (∫ b,g b ∂ harperRankinTiltedCoin p a t) =
      harperRankinTiltedCoinWeight p a t false*g false +
        harperRankinTiltedCoinWeight p a t true*g true:=by
  let wf:ℝ≥0∞:=harperRankinTiltedCoinWeightNNReal p a t false
  let wt:ℝ≥0∞:=harperRankinTiltedCoinWeightNNReal p a t true
  have hgfalse:Integrable g (wf • Measure.dirac false) :=
    (integrable_dirac (f:=g) (by simp)).smul_measure (by simp [wf])
  have hgtrue:Integrable g (wt • Measure.dirac true) :=
    (integrable_dirac (f:=g) (by simp)).smul_measure (by simp [wt])
  rw [show harperRankinTiltedCoin p a t =
      wf • Measure.dirac false+wt • Measure.dirac true by rfl,
    integral_add_measure hgfalse hgtrue,
    integral_smul_measure,integral_smul_measure]
  simp [wf,wt,smul_eq_mul]
  rfl
theorem integral_cubeSign_sub_rankinBias_sq
    (p:ℕ) (a t:ℝ) :
    (∫ b,(Problem520.cubeSign b - harperRankinTiltBias p a t) ^ 2
        ∂ harperRankinTiltedCoin p a t) =
      1 - harperRankinTiltBias p a t ^ 2:=by
  rw [integral_harperRankinTiltedCoin]
  rw [harperRankinTiltedCoinWeight_eq_affine,
    harperRankinTiltedCoinWeight_eq_affine]
  norm_num [Problem520.cubeSign]
  ring
public noncomputable def harperRankinLinearPrimeIncrement
    (p:ℕ) (a u:ℝ) (b:Bool):ℝ :=
  Problem520.cubeSign b*harperRankinEulerRadius p a *
    Real.cos (u*Real.log (p:ℝ))
public noncomputable def harperRankinCenteredLinearPrimeIncrement
    (p:ℕ) (a t u:ℝ) (b:Bool):ℝ :=
  harperRankinLinearPrimeIncrement p a u b -
    harperRankinTiltBias p a t*harperRankinEulerRadius p a *
      Real.cos (u*Real.log (p:ℝ))
public noncomputable def harperRankinCenteredLinearPrimeVariance
    (p:ℕ) (a t u:ℝ):ℝ :=
  (harperRankinEulerRadius p a *
      Real.cos (u*Real.log (p:ℝ))) ^ 2 *
    (1 - harperRankinTiltBias p a t ^ 2)
theorem integral_harperRankinCenteredLinearPrimeIncrement_sq
    (p:ℕ) (a t u:ℝ) :
    (∫ b,harperRankinCenteredLinearPrimeIncrement p a t u b ^ 2
        ∂ harperRankinTiltedCoin p a t) =
      harperRankinCenteredLinearPrimeVariance p a t u:=by
  let c:ℝ:=harperRankinEulerRadius p a *
    Real.cos (u*Real.log (p:ℝ))
  have hpoint (b:Bool) :
      harperRankinCenteredLinearPrimeIncrement p a t u b =
        c*(Problem520.cubeSign b - harperRankinTiltBias p a t):=by
    unfold harperRankinCenteredLinearPrimeIncrement
      harperRankinLinearPrimeIncrement
    dsimp only [c]
    ring
  simp_rw [hpoint,mul_pow]
  rw [integral_const_mul,integral_cubeSign_sub_rankinBias_sq]
  rfl
public noncomputable def harperRankinTiltedCubeLaw
    (y:ℕ) (a t:ℝ):Measure (Problem520.HarperPrimeCube y) :=
  Measure.pi fun p:Problem520.HarperPrimeIndex y ↦
    harperRankinTiltedCoin p.1 a t
public instance harperRankinTiltedCubeLaw_isProbabilityMeasure
    (y:ℕ) (a t:ℝ) :
    IsProbabilityMeasure (harperRankinTiltedCubeLaw y a t):=by
  unfold harperRankinTiltedCubeLaw
  infer_instance
public noncomputable def harperRankinCubeDensity
    (y:ℕ) (a t:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ :=
  ∏ p:Problem520.HarperPrimeIndex y,
    harperRankinCoordinateFactor p.1 a t (eta p)
public noncomputable def harperRankinEnergyNormalizer (y:ℕ) (a:ℝ):ℝ :=
  ∏ p:Problem520.HarperPrimeIndex y,
    harperRankinEulerNormalizer p.1 a
public noncomputable def normalizedHarperRankinCubeDensity
    (y:ℕ) (a t:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ :=
  harperRankinCubeDensity y a t eta / harperRankinEnergyNormalizer y a
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinCharacteristic
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinCharacteristicExponent
    (p:ℕ) (a t u v:ℝ) (b:Bool):ℂ :=
  ((v*harperRankinCenteredLinearPrimeIncrement p a t u b:ℝ):ℂ) *
    Complex.I
public noncomputable def harperRankinCharacteristicQuadratic
    (p:ℕ) (a t u v:ℝ) (b:Bool):ℂ :=
  1+harperRankinCharacteristicExponent p a t u v b +
    harperRankinCharacteristicExponent p a t u v b ^ 2 / 2
public noncomputable def harperRankinTiltedLinearPrimeCharacteristic
    (p:ℕ) (a t u v:ℝ):ℂ :=
  ∫ b,Complex.exp (harperRankinCharacteristicExponent p a t u v b)
    ∂ harperRankinTiltedCoin p a t
public noncomputable def harperRankinCenteredLinearPrimeBlockSum
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,harperRankinCenteredLinearPrimeIncrement p.1 a t u (eta p)
public noncomputable def harperRankinLinearBlockVariance
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ):ℝ :=
  ∑ p ∈ S,harperRankinCenteredLinearPrimeVariance p.1 a t u
theorem harperRankinCenteredLinearPrimeVariance_nonneg
    (p:ℕ) (a t u:ℝ) :
    0 <= harperRankinCenteredLinearPrimeVariance p a t u:=by
  rw [<- integral_harperRankinCenteredLinearPrimeIncrement_sq]
  exact integral_nonneg fun b ↦ sq_nonneg _
theorem harperRankinLinearBlockVariance_nonneg
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ) :
    0 <= harperRankinLinearBlockVariance y S a t u:=by
  unfold harperRankinLinearBlockVariance
  exact Finset.sum_nonneg fun p hp ↦
    harperRankinCenteredLinearPrimeVariance_nonneg p.1 a t u
public noncomputable def harperRankinCharacteristicBlockExponent
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u v:ℝ) (eta:Problem520.HarperPrimeCube y):ℂ :=
  ((v*harperRankinCenteredLinearPrimeBlockSum y S a t u eta:ℝ):ℂ) *
    Complex.I
public noncomputable def harperRankinTiltedLinearPrimeBlockCharacteristic
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u v:ℝ):ℂ :=
  ∫ eta,Complex.exp
      (harperRankinCharacteristicBlockExponent y S a t u v eta)
    ∂ harperRankinTiltedCubeLaw y a t
public noncomputable def harperRankinPrimeGaussianQuadratic
    (p:ℕ) (a t u v:ℝ):ℝ :=
  v ^ 2*harperRankinCenteredLinearPrimeVariance p a t u / 2
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinVarianceWindow
open Finset Filter
open scoped BigOperators Topology
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinBlockLaw
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinCenteredLinearBlockLaw
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ):Measure ℝ :=
  Measure.map (harperRankinCenteredLinearPrimeBlockSum y S a t u)
    (harperRankinTiltedCubeLaw y a t)
public instance harperRankinCenteredLinearBlockLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ) :
    IsProbabilityMeasure (harperRankinCenteredLinearBlockLaw y S a t u):=by
  unfold harperRankinCenteredLinearBlockLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
public noncomputable def harperRankinLinearBlockVarianceNNReal
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ):NNReal :=
  ⟨harperRankinLinearBlockVariance y S a t u,
    harperRankinLinearBlockVariance_nonneg y S a t u⟩
@[simp] theorem coe_harperRankinLinearBlockVarianceNNReal
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ) :
    (harperRankinLinearBlockVarianceNNReal y S a t u:ℝ) =
      harperRankinLinearBlockVariance y S a t u:=rfl
public noncomputable def harperRankinGaussianBlockLaw
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ):Measure ℝ :=
  gaussianReal 0 (harperRankinLinearBlockVarianceNNReal y S a t u)
public instance harperRankinGaussianBlockLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ) :
    IsProbabilityMeasure (harperRankinGaussianBlockLaw y S a t u):=by
  unfold harperRankinGaussianBlockLaw
  infer_instance
public noncomputable def harperRankinBlockGaussianQuarticBudget
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t u:ℝ):ℝ :=
  ∑ p ∈ S,(harperRankinCenteredLinearPrimeVariance p.1 a t u / 2) ^ 2
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinScheduledCDF
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinBlockIndependence
open Finset MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinScheduledCenteredBlockVector
    (y start n:ℕ) (a t:ℝ) :
    Problem520.HarperPrimeCube y -> (Fin n -> ℝ) :=
  fun eta i =>
    harperRankinCenteredLinearPrimeBlockSum y
      (Problem520.harperScheduledPrimeBlock y (start+(i:ℕ)))
      a t t eta
public def harperRankinLogBallotCubeEvent
    (y start n:ℕ) (a t:ℝ) :
    Set (Problem520.HarperPrimeCube y) :=
  (harperRankinScheduledCenteredBlockVector y start n a t) ⁻¹'
    Problem520.harperPartialSumBarrierSet
      (harper1144LogBallotLowerBarrier start n)
      (harper1144LogBallotUpperBarrier n)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinEulerProduct
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinEulerDensity
    (y:ℕ) (a:ℝ) (omega:Problem520.Omega) (t:ℝ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,harperRankinEulerFactor omega p a t
public noncomputable def harperRankinPrimeEnergyNormalizer
    (y:ℕ) (a:ℝ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,harperRankinEulerNormalizer p a
public noncomputable def normalizedHarperRankinEulerDensity
    (y:ℕ) (a:ℝ) (omega:Problem520.Omega) (t:ℝ):ℝ :=
  harperRankinEulerDensity y a omega t /
    harperRankinPrimeEnergyNormalizer y a
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperShiftedCoefficientLocalization
open MeasureTheory Set
namespace Erdos
namespace Problem1144
public noncomputable def harperSquarefreeShiftedSmoothEnergy
    (y:ℕ) (a:ℝ) (omega:Problem520.Omega):ℝ :=
  ∫ z in Set.Ioi (1:ℝ),
    (|Problem520.ΨReal omega z y| ^ 2 / z ^ 2)*z ^ (-a)
public noncomputable def harperSquarefreeShiftedNormalizedEnergy
    (y:ℕ) (a:ℝ) (omega:Problem520.Omega):ℝ :=
  (2*Real.pi)*harperSquarefreeShiftedSmoothEnergy y a omega /
    Real.log (y:ℝ)
public def HarperRankinShiftedHalfMomentLowerBound
    (V c:ℝ) (Y:ℕ):Prop :=
  ∀ y:ℕ,Y ≤ y -> 4 ≤ y ->
    c*harperInitialCriticalScale y ^ ((1:ℝ) / 2) <=
      ∫ omega,
        harperSquarefreeShiftedNormalizedEnergy y
          (4*V / Real.log (y:ℝ)) omega ^ ((1:ℝ) / 2)
          ∂ Problem520.μ
public def HarperRankinShiftedHalfMomentLowerStatement:Prop :=
  ∀ C:ℝ,0 < C ->
    ∃ V c:ℝ,0 ≤ V /\ 0 < c /\
      Real.exp (-V)*C ^ ((3:ℝ) / 4) <= c / 2 /\
      ∃ Y:ℕ,HarperRankinShiftedHalfMomentLowerBound V c Y
end Problem1144
end Erdos
end


-- === SRC: tail_l5_h2.lean ===
section -- Erdos.Problem1144.HarperRankinParseval
open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinDirichletPolynomial
    (y:ℕ) (a:ℝ) (omega:Problem520.Omega) (t:ℝ):ℂ :=
  ∑ S ∈ (y+1).primesBelow.powerset,
    ((Problem520.freshCharacter omega S /
        Real.sqrt ((Problem520.freshProduct S:ℝ) ^ (1+a)):ℝ):ℂ) *
      Complex.exp ((t*Real.log (Problem520.freshProduct S:ℝ):ℝ) *
        Complex.I)
public noncomputable def harperRankinComplexEulerFactor
    (omega:Problem520.Omega) (p:ℕ) (a t:ℝ):ℂ :=
  1+(((Problem520.ε omega p*harperRankinEulerRadius p a:ℝ):ℂ) *
    Complex.exp ((t*Real.log (p:ℝ):ℝ)*Complex.I))
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateEulerLimitFinite
open Finset MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerSupport (Y:ℕ):Finset ℕ :=
  ((Y+1).primesBelow.powerset).image Problem520.freshProduct
public def candidateEulerAngularApprox (Y:ℕ) (σ:ℝ) (ω:Omega) (τ:ℝ):ℂ :=
  harperRankinDirichletPolynomial Y (2*σ) ω (-τ) /
    (((σ+1 / 2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
public def candidateEulerDirichletCoefficient (σ τ:ℝ) (n:ℕ):ℂ :=
  Complex.exp (-(((σ+1 / 2:ℝ):ℂ)+(τ:ℂ)*Complex.I)*Real.log n) /
    (((σ+1 / 2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
public def candidateEulerTailMass (Y:ℕ) (σ:ℝ):ℝ :=
  (∑' n:ℕ,(n:ℝ) ^ (-(1+2*σ))) -
    ∑ n ∈ Finset.range (Y+1),(n:ℝ) ^ (-(1+2*σ))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEulerLimit
open Finset MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinNormalizer
open Finset
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateEnergyNormalizer
open Finset Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateRankinNormalizerConstant:ℝ :=
  (1 / 2)*Real.exp (-2*(1+(Real.log 4+4) / Real.log 4))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNormalizerUpper
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWeightedEulerRatio
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateShiftedEulerRatio (y:ℕ) (a t:ℝ)
    (ω:Problem520.Omega):ℝ :=
  harperRankinEulerDensity y a ω t / harperRankinEulerDensity y a ω 0
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWeightedEulerFractional
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWeightedEulerInterval
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateShiftedEulerIntervalEnergy (y:ℕ) (a u v:ℝ)
    (ω:Problem520.Omega):ℝ :=
  ∫ t in Icc u v,harperRankinEulerDensity y a ω t
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWeightedEulerIntervalSplit
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public abbrev Cube (s:Finset ℕ):=s -> Bool
public def cubeLaw (s:Finset ℕ):Measure (Cube s) :=
  Measure.pi (fun _ ↦ Problem520.coin)
public instance (s:Finset ℕ):IsProbabilityMeasure (cubeLaw s):=by
  unfold cubeLaw
  infer_instance
public def restrictSigns (s:Finset ℕ) (ω:Problem520.Omega):Cube s:=fun p ↦ ω p.1
public def setDensity (s:Finset ℕ) (a:ℝ) (ω:Problem520.Omega) (t:ℝ):ℝ :=
  ∏ p ∈ s,harperRankinEulerFactor ω p a t
public def cubeDensity (s:Finset ℕ) (a:ℝ) (η:Cube s) (t:ℝ):ℝ :=
  ∏ p:s,harperRankinCoordinateFactor p.1 a t (η p)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWeightedEulerIntervalBounds
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerIntervalMomentConstant:ℝ :=
  Real.exp ((Real.log 4 - Real.log candidateRankinNormalizerConstant) / 16) *
    (8*Real.exp (8*(1+(Real.log 4+4) / Real.log 2)) /
      candidateRankinNormalizerConstant) ^ (1 / 8:ℝ)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateZetaUpper
open Complex Filter Set Topology MeasureTheory
namespace Erdos.Problem1144
noncomputable section
public def candidatePoleRemovedZetaResidue:ℂ -> ℂ :=
  Function.update (fun s => (s - 1)*riemannZeta s) 1 1
public def candidateCompleteZetaWeight (σ t:ℝ):ℝ :=
  ‖riemannZeta ((1+2*σ:ℝ)+(2*t:ℝ)*I)‖ ^ 2 /
    ((1 / 2+σ) ^ 2+t ^ 2)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinRestrictedGraph
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos
namespace Problem1144
noncomputable section
public def harperRankinLogBallotHeightSection
    (y start n:ℕ) (a:ℝ) (eta:Problem520.HarperPrimeCube y):Set ℝ :=
  {t | eta ∈ harperRankinLogBallotCubeEvent y start n a t}
public def harperRankinLogBallotGraph
    (y start n:ℕ) (a:ℝ):Set (ℝ × Problem520.Omega) :=
  {w | Problem520.harperPrimeRestriction y w.2 ∈
    harperRankinLogBallotCubeEvent y start n a w.1}
public noncomputable def harperRankinEulerDensityUniformBound
    (y:ℕ) (a:ℝ):ℝ :=
  ∏ p ∈ (y+1).primesBelow,(1+harperRankinEulerRadius p a) ^ 2
public noncomputable def harperRankinRestrictedGraphEnergy
    (y:ℕ) (a:ℝ) (G:Set (ℝ × Problem520.Omega))
    (omega:Problem520.Omega):ℝ :=
  (4 / 5:ℝ) *
    (∫ t in harperLowerVerticalBand,
      G.indicator (fun w:ℝ × Problem520.Omega ↦
        harperRankinEulerDensity y a w.2 w.1) (t,omega)) /
    Real.log (y:ℝ)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateFiniteSpectralEnergy
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateFiniteSpectralEnergy (y:ℕ) (σ:ℝ) (ω:Problem520.Omega):ℝ :=
  σ*∫ t:ℝ,candidateCompleteZetaWeight σ t *
    harperRankinEulerDensity y (2*σ) ω t
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyFatouIdentity
open Finset MeasureTheory Set Filter FourierTransform
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyFatou
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralRegionMoments
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateFiniteSpectralRegionEnergy (y:ℕ) (σ:ℝ) (S:Set ℝ)
    (ω:Problem520.Omega):ℝ :=
  σ*∫ t in S,candidateCompleteZetaWeight σ t *
    harperRankinEulerDensity y (2*σ) ω t
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralDyadicCover
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateSpectralDyadicRadius (j:ℕ):ℝ:=(1 / 8)*(1 / 2:ℝ) ^ j
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateFiniteSpectralMoment
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyFatouUniform
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateSpectralCovarianceTail
open MeasureTheory Set
namespace Erdos.Problem1144
local instance candidateSpectralCovarianceMatrixMeasurableSpace {ι:Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι -> ι -> ℝ))
public noncomputable def candidateSquarefreeLowCovariance {ι:Type*}
    (ω:Omega) (σ H:ℝ) (u:ι -> ℝ):Matrix ι ι ℝ :=
  candidateSpectralCovariance (volume.restrict {τ:ℝ | |τ| <= H}) u
    (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ))
public noncomputable def candidateSquarefreeHighCovariance {ι:Type*}
    (ω:Omega) (σ H:ℝ) (u:ι -> ℝ):Matrix ι ι ℝ :=
  candidateSpectralCovariance (volume.restrict {τ:ℝ | H < |τ|}) u
    (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTailCovariance
open MeasureTheory Set
namespace Erdos.Problem1144
public noncomputable def candidateStationaryExtensionCovariance {ι:Type*}
    (ω:Omega) (u:ι -> ℝ) (T W:ℝ):Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Iio T))
    (fun i v => harperCandidateLogProcess ω (u i - v) *
      Real.exp (-(W / T)*(u i - v))) (fun _ => 1 / T)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTailDecay
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTailEnergyDecay
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianComparison
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators RealInnerProductSpace
namespace Erdos.Problem1144
section Covariance
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end Covariance
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianCoupling
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators RealInnerProductSpace
namespace Erdos.Problem1144
public noncomputable def candidateGaussianCoordinates {ι κ:Type*} [Fintype ι] [Fintype κ]
    (e:κ -> ι):EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ where
  toFun x:=toLp 2 (fun j => x (e j))
  map_add' x y:=by ext j;simp
  map_smul' a x:=by ext j;simp
  cont:=Continuous.comp' (by fun_prop) (continuous_pi (by dsimp;fun_prop))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianLinear
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators RealInnerProductSpace
namespace Erdos.Problem1144
public noncomputable def candidateGaussianLinear {ι P:Type*} [Fintype ι] [Fintype P]
    (c:Matrix ι P ℝ):EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ ι where
  toFun x:=toLp 2 (fun i => ∑ p,c i p*x p)
  map_add' x y:=by ext i;simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x:=by ext i;simp [Finset.mul_sum,mul_left_comm]
  cont:=Continuous.comp' (by fun_prop) (continuous_pi (by dsimp;fun_prop))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianRealization
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator
namespace Erdos.Problem1144
local instance {ι:Type*}:MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι -> ι -> ℝ))
local instance {ι:Type*} [Fintype ι] [DecidableEq ι]:BorelSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (BorelSpace (ι -> ι -> ℝ))
theorem candidate_cfcHom_isometry
    {ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι ℝ) (hA:IsSelfAdjoint A):Isometry (cfcHom hA (R:=ℝ)):=by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  rw [Matrix.IsHermitian.cfcHom_eq_cfcAux hA.isHermitian,Matrix.IsHermitian.cfcAux_apply,
    Unitary.conjStarAlgAut_apply,mul_assoc,CStarRing.norm_coe_unitary_mul,
    <- Unitary.coe_star,CStarRing.norm_mul_coe_unitary,Matrix.l2_opNorm_diagonal]
  change ‖(fun i => f ⟨hA.isHermitian.eigenvalues i,
    hA.isHermitian.eigenvalues_mem_spectrum_real i⟩)‖=‖f‖
  apply le_antisymm
  . exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i => f.norm_coe_le_norm _
  . apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    have hxmem:x.val ∈ Set.range hA.isHermitian.eigenvalues:=by
      rw [<- hA.isHermitian.spectrum_real_eq_range_eigenvalues]
      exact x.property
    obtain ⟨i,hi⟩:=hxmem
    have hx:(⟨hA.isHermitian.eigenvalues i,
        hA.isHermitian.eigenvalues_mem_spectrum_real i⟩:spectrum ℝ A)=x :=
      Subtype.ext hi
    rw [<- hx]
    exact norm_le_pi_norm (fun j => f ⟨hA.isHermitian.eigenvalues j,
      hA.isHermitian.eigenvalues_mem_spectrum_real j⟩) i
local instance {ι:Type*} [Fintype ι] [DecidableEq ι] :
    IsometricContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint where
  isometric:=candidate_cfcHom_isometry
public noncomputable def candidateConditionalGaussian
    {Ω ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Ω -> Matrix ι ι ℝ) (z:Ω × EuclideanSpace ℝ ι):EuclideanSpace ℝ ι :=
  candidateGaussianLinear (CFC.sqrt (A z.1)) z.2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeBins
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
public noncomputable def candidatePrimeBinError (c C β T:ℝ):ℝ :=
  4*(C*Real.exp (-c*(T / 2) ^ ((1:ℝ) / 10)) +
    2*(β*T+1)*Real.exp (-T / 4))+2*Real.exp (-T)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslation
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateLogSecondMoment (t:ℝ):ℝ :=
  ∫ ω,harperCandidateLogProcess ω t ^ 2 ∂ mu
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationDiscrete
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateLogWindowSecondMoment (u v:ℝ):ℝ :=
  ∫ ω,((S ω ⌊Real.exp v⌋₊ - S ω ⌊Real.exp u⌋₊) / Real.exp (u / 2)) ^ 2 ∂ mu
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationEnvelope
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationPrimeCoefficients
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeNormalization
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationWhiteStep
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateWhiteStepSecondMoment (t y x:ℝ):ℝ :=
  ∫ ω,(harperCandidateLogProcess ω (t - x) / Real.sqrt x -
    harperCandidateLogProcess ω (t - y) / Real.sqrt y) ^ 2 ∂ mu
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationRates
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationPrimeBins
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateLogPrimeBin (z h:ℝ):Finset ℕ :=
  (Finset.Ioc ⌊Real.exp z⌋₊ ⌊Real.exp (z+h)⌋₊).filter Nat.Prime
public noncomputable def candidatePrimeStepEnergy (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ :=
  ∑ j ∈ Finset.range n,∑ p ∈ candidateLogPrimeBin (T+(j:ℝ)*h) h,
    (Real.log (p:ℝ) / p) *
      (harperCandidateLogProcess ω (t - Real.log (p:ℝ)) / Real.sqrt (Real.log (p:ℝ)) -
        harperCandidateLogProcess ω (t - (T+(j:ℝ)*h+h)) /
          Real.sqrt (T+(j:ℝ)*h+h)) ^ 2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationBinPartition
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos.Problem1144
public def candidateWholeLogBin (T h:ℝ) (j:ℕ):Set ℝ :=
  Ioc (T+(j:ℝ)*h) (T+((j+1:ℕ):ℝ)*h)
public noncomputable def candidateWholeBinStep (T h:ℝ) (n:ℕ) (b:ℕ -> ℝ) (x:ℝ):ℝ :=
  ∑ j ∈ Finset.range n,(candidateWholeLogBin T h j).indicator (fun _ ↦ b j) x
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationSquarefree
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationSquarefreeBins
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateSquarefreeWhiteStepSecondMoment (t y x:ℝ):ℝ :=
  ∫ ω,(harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
    harperCandidateSquarefreeLogProcess ω (t - y) / Real.sqrt y) ^ 2 ∂ mu
public noncomputable def candidateSquarefreePrimeStepEnergy (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ :=
  ∑ j ∈ Finset.range n,∑ p ∈ candidateLogPrimeBin (T+(j:ℝ)*h) h,
    (Real.log (p:ℝ) / p) *
      (harperCandidateSquarefreeLogProcess ω (t - Real.log (p:ℝ)) / Real.sqrt (Real.log (p:ℝ)) -
        harperCandidateSquarefreeLogProcess ω (t - (T+(j:ℝ)*h+h)) /
          Real.sqrt (T+(j:ℝ)*h+h)) ^ 2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateTranslationWhiteKernel
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateCompleteWhiteKernel (ω:Omega) (t T x:ℝ):ℝ :=
  (Ioi T).indicator (fun x ↦ harperCandidateLogProcess ω (t - x) / Real.sqrt x) x
public noncomputable def candidateSquarefreeWhiteKernel (ω:Omega) (t T x:ℝ):ℝ :=
  (Ioi T).indicator (fun x ↦ harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x) x
public noncomputable def candidateCompleteWhiteStepKernel (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ -> ℝ :=
  candidateWholeBinStep T h n (fun j ↦
    harperCandidateLogProcess ω (t - (T+(j:ℝ)*h+h)) / Real.sqrt (T+(j:ℝ)*h+h))
public noncomputable def candidateSquarefreeWhiteStepKernel (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ -> ℝ :=
  candidateWholeBinStep T h n (fun j ↦
    harperCandidateSquarefreeLogProcess ω (t - (T+(j:ℝ)*h+h)) /
      Real.sqrt (T+(j:ℝ)*h+h))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeWhiteComparison
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateComparisonProcess (sf:Bool):Omega -> ℝ -> ℝ :=
  if sf then harperCandidateSquarefreeLogProcess else harperCandidateLogProcess
public noncomputable def candidateComparisonWhite (sf:Bool):Omega -> ℝ -> ℝ -> ℝ -> ℝ :=
  if sf then candidateSquarefreeWhiteKernel else candidateCompleteWhiteKernel
public noncomputable def candidateComparisonWhiteStep (sf:Bool):Omega -> ℝ -> ℝ -> ℝ -> ℕ -> ℝ -> ℝ :=
  if sf then candidateSquarefreeWhiteStepKernel else candidateCompleteWhiteStepKernel
public noncomputable def candidateComparisonPrimeEnergy (sf:Bool):Omega -> ℝ -> ℝ -> ℝ -> ℕ -> ℝ :=
  if sf then candidateSquarefreePrimeStepEnergy else candidatePrimeStepEnergy
public def candidatePrimeWhiteIndex (T h:ℝ) (n:ℕ):Type :=
  Σ j:Fin n,↥(candidateLogPrimeBin (T+(j:ℝ)*h) h)
public noncomputable instance (T h:ℝ) (n:ℕ):Fintype (candidatePrimeWhiteIndex T h n) :=
  inferInstanceAs (Fintype (Σ j:Fin n,↥(candidateLogPrimeBin (T+(j:ℝ)*h) h)))
public noncomputable instance (T h:ℝ) (n:ℕ):DecidableEq (candidatePrimeWhiteIndex T h n) :=
  Classical.decEq _
public instance (T h:ℝ) (n:ℕ):MeasurableSpace (candidatePrimeWhiteIndex T h n):=⊤
public instance (T h:ℝ) (n:ℕ):MeasurableSingletonClass (candidatePrimeWhiteIndex T h n) :=
  ⟨fun _ ↦ trivial⟩
public noncomputable def candidateComparisonEndpoint (sf:Bool) (ω:Omega) (t T h:ℝ) (j:ℕ):ℝ :=
  candidateComparisonProcess sf ω (t - (T+(j:ℝ)*h+h)) /
    Real.sqrt (T+(j:ℝ)*h+h)
public noncomputable def candidateComparisonBinMass (T h:ℝ) (j:ℕ):ℝ :=
  ∑ p ∈ candidateLogPrimeBin (T+(j:ℝ)*h) h,Real.log (p:ℝ) / p
public noncomputable def candidateComparisonPrime (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ)
    (q:candidatePrimeWhiteIndex T h n):ℝ :=
  candidateComparisonProcess sf ω (t - Real.log (q.2.val:ℝ)) /
    Real.sqrt (Real.log (q.2.val:ℝ))*Real.sqrt (Real.log (q.2.val:ℝ) / q.2.val)
public noncomputable def candidateComparisonPrimeStep (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ)
    (q:candidatePrimeWhiteIndex T h n):ℝ :=
  candidateComparisonEndpoint sf ω t T h q.1.val *
    Real.sqrt (Real.log (q.2.val:ℝ) / q.2.val)
public noncomputable def candidateComparisonMassBin (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ)
    (j:Fin n):ℝ :=
  candidateComparisonEndpoint sf ω t T h j*Real.sqrt (candidateComparisonBinMass T h j)
public noncomputable def candidateComparisonWhiteBin (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ)
    (j:Fin n):ℝ :=
  candidateComparisonEndpoint sf ω t T h j*Real.sqrt h
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeWhiteComparisonErrors
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateComparisonWhiteError (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ :=
  ∫ x,(candidateComparisonWhiteStep sf ω t T h n x - candidateComparisonWhite sf ω t T x) ^ 2
public noncomputable def candidateComparisonMassError (sf:Bool) (ω:Omega) (t T h:ℝ) (n:ℕ):ℝ :=
  ∑ j ∈ Finset.range n,(Real.sqrt (candidateComparisonBinMass T h j) - Real.sqrt h) ^ 2 *
    candidateComparisonEndpoint sf ω t T h j ^ 2
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeWhiteComparisonCrossing
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateComparisonPrimeCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (sf:Bool) (t:ι -> ℝ) (T h:ℝ) (n:ℕ) (J:Omega -> Finset ι) (K:ℝ)
    (ω:Omega):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι)
    (candidateWeightedGram Measure.count (fun i ↦ candidateComparisonPrime sf ω (t i) T h n)
      (fun _ ↦ 1))).real {x | ∃ i ∈ J ω,K < |x i|}
public noncomputable def candidateComparisonWhiteCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (sf:Bool) (t:ι -> ℝ) (T:ℝ) (J:Omega -> Finset ι) (K:ℝ) (ω:Omega):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι)
    (candidateWeightedGram volume (fun i ↦ candidateComparisonWhite sf ω (t i) T)
      (fun _ ↦ 1))).real {x | ∃ i ∈ J ω,K < |x i|}
public noncomputable def candidateComparisonTotalError {ι:Type*} [Fintype ι]
    (sf:Bool) (t:ι -> ℝ) (T h:ℝ) (n:ℕ) (ω:Omega):ℝ :=
  ∑ i,(candidateComparisonPrimeEnergy sf ω (t i) T h n +
    candidateComparisonMassError sf ω (t i) T h n +
    candidateComparisonWhiteError sf ω (t i) T h n)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianNormalization
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace
namespace Erdos.Problem1144
noncomputable section
public def candidateGaussianDiagonal {ι:Type*} [Fintype ι] (r:ι -> ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι where
  toFun x:=toLp 2 (fun i => r i*x i)
  map_add' x y:=by ext i;simp [mul_add]
  map_smul' a x:=by ext i;simp [mul_left_comm]
  cont:=Continuous.comp' (by fun_prop) (continuous_pi (by dsimp;fun_prop))
@[simp] theorem candidateGaussianDiagonal_apply {ι:Type*} [Fintype ι]
    (r:ι -> ℝ) (x:EuclideanSpace ℝ ι) (i:ι) :
    candidateGaussianDiagonal r x i=r i*x i:=rfl
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryGaussianComparison
open MeasureTheory ProbabilityTheory Matrix Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateGaussianSelectedCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι ℝ) (J:Finset ι) (K:ℝ):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι) A).real {x | ∃ i ∈ J,K < |x i|}
public def candidateGaussianMaximumTail {ι:Type*} [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι ℝ) (ε:ℝ):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι) A).real {x | ∃ i,ε ≤ |x i|}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryTimeGeometry
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateStationaryTruncatedCovariance {ι:Type*}
    (ω:Omega) (u:ι -> ℝ) (T W:ℝ):Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Ici T))
    (fun i v => harperCandidateLogProcess ω (u i - v) *
      Real.exp (-(W / T)*(u i - v))) (fun _ => 1 / T)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryGaussianTails
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators Topology NNReal
namespace Erdos.Problem1144
local instance {ι:Type*}:MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι -> ι -> ℝ))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryGaussianTailRates
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianLowerTail
open MeasureTheory ProbabilityTheory Set
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianLowerTailAsymptotics
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianIBP
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianFinite
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable abbrev candidatePiGaussian (n:ℕ):Measure (Fin n -> ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)
public def CandidateHasCoordinateDeriv {n:ℕ} (i:Fin (n+1))
    (f df:(Fin (n+1) -> ℝ) -> ℝ):Prop :=
  ∀ t (y:Fin n -> ℝ),HasDerivAt
    (fun s => f ((MeasurableEquiv.piFinSuccAbove
      (fun _:Fin (n+1) => ℝ) i).symm (s,y)))
    (df ((MeasurableEquiv.piFinSuccAbove
      (fun _:Fin (n+1) => ℝ) i).symm (t,y))) t
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianColumns
open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def candidateGaussianColumns {n:ℕ} (a:Fin n -> E) (x:Fin n -> ℝ):E :=
  ∑ i,x i • a i
public abbrev candidateGaussianHessian (f:E -> ℝ) (x:E):E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) x
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianInterpolation
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public def candidateGaussianSlepianPath {n:ℕ} (a b:Fin n -> E) (t:ℝ)
    (z:(Fin n -> ℝ) × (Fin n -> ℝ)):E :=
  Real.sin t • candidateGaussianColumns a z.1+Real.cos t • candidateGaussianColumns b z.2
public def candidateGaussianSlepianVelocity {n:ℕ} (a b:Fin n -> E) (t:ℝ)
    (z:(Fin n -> ℝ) × (Fin n -> ℝ)):E :=
  Real.cos t • candidateGaussianColumns a z.1 - Real.sin t • candidateGaussianColumns b z.2
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianCovariance
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianProduct
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepianSmoothingScalar
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateSlepianCutoff (K ε x:ℝ):ℝ :=
  Real.smoothTransition ((K - x) / ε+1)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSlepian
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Topology MatrixOrder
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianLowerMaximum
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Topology MatrixOrder
namespace Erdos.Problem1144
noncomputable section
public def candidateEquicorrelation (m:ℕ) (r:ℝ):Matrix (Fin m) (Fin m) ℝ :=
  fun i j => r+if i=j then 1 - r else 0
public def candidateEquicorrelationCoefficients (m:ℕ) (r:ℝ):Matrix (Fin m) (Fin (m+1)) ℝ :=
  fun i => Fin.cases (Real.sqrt r) (fun j => if i=j then Real.sqrt (1 - r) else 0)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianThinning
open Finset
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianSelectedLower
open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
local instance candidateSelectedLowerMatrixMeasurableSpace {ι:Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι -> ι -> ℝ))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyFlipArithmetic
open MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateFlipWeight (p:ℕ):ℝ:=Real.exp (-Real.log p / 2)
public noncomputable def candidateFlipFactor (p:ℕ):ℝ :=
  if p.Prime then ((1+candidateFlipWeight p) / (1 - candidateFlipWeight p)) ^ 2 else 1
public noncomputable def candidateFlipLoss (s:Finset ℕ):ℝ:=∏ p ∈ s,candidateFlipFactor p
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyFlip
open MeasureTheory Set
open scoped ENNReal
namespace Erdos.Problem1144
public noncomputable def candidateSquarefreePrefixPath (ω:Omega) (B:ℝ):ℝ -> ℝ :=
  (Iic B).indicator (harperCandidateSquarefreeLogProcess ω)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyCylinder
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
public def candidateAssignmentFlip (s:Finset ℕ) (ξ η:s -> Bool):Finset ℕ :=
  s.filter fun p => ∃ hp:p ∈ s,ξ ⟨p,hp⟩ ≠ η ⟨p,hp⟩
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNormalizerEffective
open Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNormalizerGraph
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateRankinBallotConstant:ℝ :=
  (3 / 32)*Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyReverseUniform
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end

/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom; @laurilehtinen (Lean 4.33.1 port, chunk 7/9)
-/
section -- Erdos.Problem1144.HarperCandidateEnergyBallotUniform
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinTwoHeightRestrictedMass
open MeasureTheory Set
open scoped ENNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightCubeMass
    (y:ℕ) (a t s:ℝ) (A:Set (Problem520.HarperPrimeCube y)):ℝ :=
  ∫ eta in A,
    harperRankinCubeDensity y a t eta *
      harperRankinCubeDensity y a s eta
    ∂ Measure.pi (fun _:Problem520.HarperPrimeIndex y ↦ Problem520.coin)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinTwoHeightCorrelation
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightPrimeNormalizer
    (p:ℕ) (a t s:ℝ):ℝ :=
  ∫ b,harperRankinCoordinateFactor p a t b *
    harperRankinCoordinateFactor p a s b ∂ Problem520.coin
theorem harperRankinTwoHeightPrimeNormalizer_eq
    (p:ℕ) (a t s:ℝ) :
    harperRankinTwoHeightPrimeNormalizer p a t s =
      (harperRankinCoordinateFactor p a t false *
          harperRankinCoordinateFactor p a s false +
        harperRankinCoordinateFactor p a t true *
          harperRankinCoordinateFactor p a s true) / 2:=by
  unfold harperRankinTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]
theorem harperRankinCoordinateFactor_pos
    {p:ℕ} (hp:p.Prime) {a:ℝ} (ha:0 <= a) (t:ℝ) (b:Bool) :
    0 < harperRankinCoordinateFactor p a t b:=by
  let r:ℝ:=harperRankinEulerRadius p a
  let c:ℝ:=Real.cos (t*Real.log (p:ℝ))
  have hr:0 <= r:=harperRankinEulerRadius_nonneg p a
  have hpR:(1:ℝ) < (p:ℝ):=by exact_mod_cast hp.one_lt
  have hsqrtNonneg:0 <= Real.sqrt (p:ℝ):=Real.sqrt_nonneg _
  have hsqrtSq:Real.sqrt (p:ℝ) ^ (2:ℕ)=(p:ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrtOne:1 < Real.sqrt (p:ℝ):=by nlinarith
  have hinvSqrtOne:(Real.sqrt (p:ℝ))⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).2 hsqrtOne
  have hr1:r < 1 :=
    (harperRankinEulerRadius_le_inv_sqrt hp.one_le ha).trans_lt
      hinvSqrtOne
  have hepsc:-1 <= Problem520.ε (fun _ ↦ b) p*c:=by
    cases b
    . simp only [Problem520.ε,Bool.false_eq_true,ite_false,neg_mul,
        one_mul,neg_le_neg_iff]
      exact Real.cos_le_one _
    . simp only [Problem520.ε,ite_true,one_mul]
      exact Real.neg_one_le_cos _
  have hlinear:0 <
      1+Problem520.ε (fun _ ↦ b) p*r*c:=by
    have hmul:=mul_le_mul_of_nonneg_left hepsc hr
    dsimp only [r,c] at hmul ⊢
    nlinarith
  unfold harperRankinCoordinateFactor harperRankinEulerFactor
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hlinear) (sq_nonneg _)
theorem harperRankinTwoHeightPrimeNormalizer_pos
    {p:ℕ} (hp:p.Prime) {a:ℝ} (ha:0 <= a) (t s:ℝ) :
    0 < harperRankinTwoHeightPrimeNormalizer p a t s:=by
  rw [harperRankinTwoHeightPrimeNormalizer_eq]
  exact div_pos
    (add_pos
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t false)
        (harperRankinCoordinateFactor_pos hp ha s false))
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t true)
        (harperRankinCoordinateFactor_pos hp ha s true)))
    (by norm_num)
public noncomputable def harperRankinTwoHeightPrimeCorrelation
    (p:ℕ) (a t s:ℝ):ℝ :=
  harperRankinTwoHeightPrimeNormalizer p a t s /
    harperRankinEulerNormalizer p a ^ (2:ℕ)
public noncomputable def harperRankinTwoHeightCorrelation
    (y:ℕ) (a t s:ℝ):ℝ :=
  ∏ p:Problem520.HarperPrimeIndex y,
    harperRankinTwoHeightPrimeCorrelation p.1 a t s
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateEnergyNormalizerCorrelation
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateRankinNormalizerRatioConstant:ℝ :=
  2*Real.exp (1 - Real.log (Real.log 2) +
    2*(Real.log 4+4) / Real.log 2) / candidateRankinNormalizerConstant
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinTwoHeightLaw
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightCoinWeight
    (p:ℕ) (a t s:ℝ) (b:Bool):ℝ :=
  harperRankinCoordinateFactor p a t b *
      harperRankinCoordinateFactor p a s b /
    (2*harperRankinTwoHeightPrimeNormalizer p a t s)
theorem harperRankinTwoHeightCoinWeight_nonneg
    {p:ℕ} (hp:p.Prime) {a:ℝ} (ha:0 <= a)
    (t s:ℝ) (b:Bool) :
    0 <= harperRankinTwoHeightCoinWeight p a t s b:=by
  unfold harperRankinTwoHeightCoinWeight
  exact div_nonneg
    (mul_nonneg
      (harperRankinCoordinateFactor_pos hp ha t b).le
      (harperRankinCoordinateFactor_pos hp ha s b).le)
    (mul_nonneg (by norm_num)
      (harperRankinTwoHeightPrimeNormalizer_pos hp ha t s).le)
public noncomputable def harperRankinTwoHeightCoinWeightNNReal
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s:ℝ) (b:Bool):NNReal :=
  ⟨harperRankinTwoHeightCoinWeight p a t s b,
    harperRankinTwoHeightCoinWeight_nonneg hp ha t s b⟩
theorem harperRankinTwoHeightCoinWeight_false_add_true
    {p:ℕ} (hp:p.Prime) {a:ℝ} (ha:0 <= a) (t s:ℝ) :
    harperRankinTwoHeightCoinWeight p a t s false +
      harperRankinTwoHeightCoinWeight p a t s true=1:=by
  unfold harperRankinTwoHeightCoinWeight
  rw [<- add_div,harperRankinTwoHeightPrimeNormalizer_eq]
  have hsum :
      0 < harperRankinCoordinateFactor p a t false *
            harperRankinCoordinateFactor p a s false +
          harperRankinCoordinateFactor p a t true *
            harperRankinCoordinateFactor p a s true :=
    add_pos
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t false)
        (harperRankinCoordinateFactor_pos hp ha s false))
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t true)
        (harperRankinCoordinateFactor_pos hp ha s true))
  field_simp [hsum.ne']
theorem harperRankinTwoHeightCoinWeightNNReal_false_add_true
    {p:ℕ} (hp:p.Prime) {a:ℝ} (ha:0 <= a) (t s:ℝ) :
    harperRankinTwoHeightCoinWeightNNReal p hp a ha t s false +
      harperRankinTwoHeightCoinWeightNNReal p hp a ha t s true=1:=by
  ext
  exact harperRankinTwoHeightCoinWeight_false_add_true hp ha t s
public noncomputable def harperRankinTwoHeightCoin
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s:ℝ):Measure Bool :=
  (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s false:ENNReal) •
      Measure.dirac false +
    (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s true:ENNReal) •
      Measure.dirac true
public instance harperRankinTwoHeightCoin_isProbabilityMeasure
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a) (t s:ℝ) :
    IsProbabilityMeasure (harperRankinTwoHeightCoin p hp a ha t s) where
  measure_univ:=by
    simp [harperRankinTwoHeightCoin]
    rw [<- ENNReal.coe_add,
      harperRankinTwoHeightCoinWeightNNReal_false_add_true hp ha]
    simp
@[simp] theorem harperRankinTwoHeightCoin_apply_singleton
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s:ℝ) (b:Bool) :
    harperRankinTwoHeightCoin p hp a ha t s {b} =
      (harperRankinTwoHeightCoinWeightNNReal p hp a ha t s b:ENNReal):=by
  cases b <;> simp [harperRankinTwoHeightCoin]
@[simp] theorem harperRankinTwoHeightCoin_real_singleton
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s:ℝ) (b:Bool) :
    (harperRankinTwoHeightCoin p hp a ha t s).real {b} =
      harperRankinTwoHeightCoinWeight p a t s b:=by
  rw [Measure.real,harperRankinTwoHeightCoin_apply_singleton]
  rfl
public noncomputable def harperRankinTwoHeightTiltBias
    (p:ℕ) (a t s:ℝ):ℝ :=
  harperRankinTwoHeightCoinWeight p a t s true -
    harperRankinTwoHeightCoinWeight p a t s false
public noncomputable def harperRankinTwoHeightNormalizer
    (y:ℕ) (a t s:ℝ):ℝ :=
  ∏ p:Problem520.HarperPrimeIndex y,
    harperRankinTwoHeightPrimeNormalizer p.1 a t s
public noncomputable def harperRankinTwoHeightCubeLaw
    (y:ℕ) (a:ℝ) (ha:0 <= a) (t s:ℝ) :
    Measure (Problem520.HarperPrimeCube y) :=
  Measure.pi fun p:Problem520.HarperPrimeIndex y ↦
    harperRankinTwoHeightCoin p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s
public instance harperRankinTwoHeightCubeLaw_isProbabilityMeasure
    (y:ℕ) (a:ℝ) (ha:0 <= a) (t s:ℝ) :
    IsProbabilityMeasure (harperRankinTwoHeightCubeLaw y a ha t s):=by
  unfold harperRankinTwoHeightCubeLaw
  infer_instance
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateEnergyPrefixTaylor
open Finset MeasureTheory ProbabilityTheory
open Erdos.Problem520
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperRankinTwoHeightTilt
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightPrimeFluctuation
    (p:ℕ) (a t s u:ℝ) (b:Bool):ℝ :=
  (Problem520.cubeSign b - harperRankinTwoHeightTiltBias p a t s) *
    (harperRankinEulerRadius p a *
      Real.cos (u*Real.log (p:ℝ)))
public noncomputable def harperRankinTwoHeightProjectedPrimeIncrement
    (p:ℕ) (a t s v w:ℝ) (b:Bool):ℝ :=
  v*harperRankinTwoHeightPrimeFluctuation p a t s t b +
    w*harperRankinTwoHeightPrimeFluctuation p a t s s b
public noncomputable def harperRankinTwoHeightProjectedPrimeVariance
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s v w:ℝ):ℝ :=
  ∫ b,harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b ^ 2
    ∂ harperRankinTwoHeightCoin p hp a ha t s
public noncomputable def harperRankinTwoHeightProjectedCharacteristicExponent
    (p:ℕ) (a t s v w:ℝ) (b:Bool):ℂ :=
  ((harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b:ℝ):ℂ) *
    Complex.I
public noncomputable def harperRankinTwoHeightProjectedPrimeCharacteristic
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s v w:ℝ):ℂ :=
  ∫ b,Complex.exp
      (harperRankinTwoHeightProjectedCharacteristicExponent p a t s v w b)
    ∂ harperRankinTwoHeightCoin p hp a ha t s
public noncomputable def harperRankinTwoHeightCenteredPrimeDrift
    (p:ℕ) (a t s u:ℝ):ℝ :=
  (harperRankinTwoHeightTiltBias p a t s -
      harperRankinTiltBias p a t) *
    harperRankinEulerRadius p a *
      Real.cos (u*Real.log (p:ℝ))
public noncomputable def harperRankinTwoHeightCenteredBlockDrift
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t s u:ℝ):ℝ :=
  ∑ p ∈ S,harperRankinTwoHeightCenteredPrimeDrift p.1 a t s u
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinTwoHeightCharacteristic
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightProjectedPrimeBlockSum
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t s v w:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ :=
  ∑ p ∈ S,
    harperRankinTwoHeightProjectedPrimeIncrement p.1 a t s v w (eta p)
public noncomputable def harperRankinTwoHeightProjectedCubeCharacteristic
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s v w:ℝ):ℂ :=
  ∫ eta,Complex.exp
      (((harperRankinTwoHeightProjectedPrimeBlockSum
        y S a t s v w eta:ℝ):ℂ)*Complex.I)
    ∂ harperRankinTwoHeightCubeLaw y a ha t s
public noncomputable def harperRankinTwoHeightProjectedBlockCharacteristic
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s v w:ℝ):ℂ :=
  ∏ p ∈ S,harperRankinTwoHeightProjectedPrimeCharacteristic p.1
    (Nat.prime_of_mem_primesBelow p.property) a ha t s v w
public noncomputable def harperRankinTwoHeightProjectedBlockVariance
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s v w:ℝ):ℝ :=
  ∑ p ∈ S,harperRankinTwoHeightProjectedPrimeVariance p.1
    (Nat.prime_of_mem_primesBelow p.property) a ha t s v w
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinTwoHeightVectorLaw
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightPrimeBlockVector
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t s:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ × ℝ :=
  (∑ p ∈ S,harperRankinTwoHeightPrimeFluctuation p.1 a t s t (eta p),
    ∑ p ∈ S,harperRankinTwoHeightPrimeFluctuation p.1 a t s s (eta p))
public noncomputable def harperRankinTwoHeightPrimeBlockVectorLaw
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s:ℝ):Measure (ℝ × ℝ) :=
  Measure.map (harperRankinTwoHeightPrimeBlockVector y S a t s)
    (harperRankinTwoHeightCubeLaw y a ha t s)
public instance harperRankinTwoHeightPrimeBlockVectorLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s:ℝ) :
    IsProbabilityMeasure
      (harperRankinTwoHeightPrimeBlockVectorLaw y S a ha t s):=by
  unfold harperRankinTwoHeightPrimeBlockVectorLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinTwoHeightBlockIndependence
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos
namespace Problem1144
noncomputable section
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperRankinTwoHeightCovariance
open Finset MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped BigOperators
namespace Erdos
namespace Problem1144
noncomputable section
public noncomputable def harperRankinTwoHeightCenteredSignVariance
    (p:ℕ) (hp:p.Prime) (a:ℝ) (ha:0 <= a)
    (t s:ℝ):ℝ :=
  ∫ b,(Problem520.cubeSign b -
      harperRankinTwoHeightTiltBias p a t s) ^ 2
    ∂ harperRankinTwoHeightCoin p hp a ha t s
public noncomputable def harperRankinTwoHeightPrimeCoefficient
    (p:ℕ) (a u:ℝ):ℝ :=
  harperRankinEulerRadius p a*Real.cos (u*Real.log (p:ℝ))
public noncomputable def harperRankinTwoHeightBlockCoordinateCovariance
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s u v:ℝ):ℝ :=
  ∑ p ∈ S,
    harperRankinTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s *
      harperRankinTwoHeightPrimeCoefficient p.1 a u *
      harperRankinTwoHeightPrimeCoefficient p.1 a v
end
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightDrift
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightOscillation
open Finset Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightScheduled
open Finset MeasureTheory ProbabilityTheory Set Filter
open Erdos.Problem520
open scoped BigOperators Topology
namespace Erdos.Problem1144
public noncomputable def candidateRankinScheduledOscillation (y j:ℕ) (a τ:ℝ):ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    Real.cos (τ*Real.log (p.1:ℝ)) / p.1*(p.1:ℝ) ^ (-a)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyPrefixPinch
open Finset MeasureTheory ProbabilityTheory Set
open Erdos.Problem520
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateRankinSubsetNormalizedDensity
    (y:ℕ) (P:Finset (HarperPrimeIndex y)) (a t:ℝ) (eta:HarperPrimeCube y):ℝ :=
  ∏ p ∈ P,harperRankinCoordinateFactor p.1 a t (eta p) /
    harperRankinEulerNormalizer p.1 a
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyPrefixLikelihood
open Finset MeasureTheory ProbabilityTheory Set
open Erdos.Problem520
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateRankinSubsetCorrelation
    (y:ℕ) (P:Finset (HarperPrimeIndex y)) (a t s:ℝ):ℝ :=
  ∏ p ∈ P,harperRankinTwoHeightPrimeCorrelation p.1 a t s
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergySubsetCorrelation
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyComplementCorrelation
open Finset
open Erdos.Problem520
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTerminalIntegral
open Finset MeasureTheory ProbabilityTheory Set Filter
open Erdos.Problem520
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyGapSchedule
open Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyGraphMoments
open MeasureTheory Set
open scoped ENNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightRectangle
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
theorem candidate_rankinTwoHeightCoordinateVariance_nonneg
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s u:ℝ) :
    0 <= harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u:=by
  unfold harperRankinTwoHeightBlockCoordinateCovariance
  apply Finset.sum_nonneg
  intro p hp
  rw [mul_assoc,<- pow_two]
  apply mul_nonneg _ (sq_nonneg _)
  exact integral_nonneg fun b => sq_nonneg _
public noncomputable def candidateRankinTwoHeightCoordinateVarianceNNReal
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s u:Real):NNReal :=
  ⟨harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u,
    candidate_rankinTwoHeightCoordinateVariance_nonneg y S a ha t s u⟩
@[simp] theorem coe_candidateRankinTwoHeightCoordinateVarianceNNReal
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (a:ℝ) (ha:0 <= a) (t s u:Real) :
    (candidateRankinTwoHeightCoordinateVarianceNNReal y S a ha t s u:Real) =
      harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u u:=rfl
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyRegression
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
public noncomputable def candidateRankinRegressionCoefficient
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:ℝ):ℝ :=
  harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s /
    harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t
public noncomputable def candidateRankinRegressionResidualVariance
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:ℝ):ℝ≥0 :=
  (harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s s s -
    harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t s ^ 2 /
      harperRankinTwoHeightBlockCoordinateCovariance y S σ hσ t s t t).toNNReal
public noncomputable def candidateRankinMatchedGaussianLaw
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:ℝ):Measure (ℝ × ℝ) :=
  harperGaussianRegressionBlockLaw
    (candidateRankinTwoHeightCoordinateVarianceNNReal y S σ hσ t s t)
    (candidateRankinRegressionResidualVariance y S σ hσ t s)
    (candidateRankinRegressionCoefficient y S σ hσ t s)
public instance candidateRankinMatchedGaussianLaw_isProbabilityMeasure
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:ℝ) :
    IsProbabilityMeasure (candidateRankinMatchedGaussianLaw y S σ hσ t s):=by
  unfold candidateRankinMatchedGaussianLaw
  infer_instance
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyMatchedRectangle
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyRelativeCell
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyRelativeLattice
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyRelativeSuffix
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyRegressionBallot
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightDrifted
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
public noncomputable def candidateRankinTwoHeightBallotBlockVector
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y))
    (a t s:ℝ) (eta:Problem520.HarperPrimeCube y):ℝ × ℝ :=
  (harperRankinCenteredLinearPrimeBlockSum y S a t t eta,
    harperRankinCenteredLinearPrimeBlockSum y S a s s eta)
public noncomputable def candidateRankinTwoHeightBallotBlockDrift
    (y:ℕ) (S:Finset (Problem520.HarperPrimeIndex y)) (a t s:ℝ):ℝ × ℝ :=
  (harperRankinTwoHeightCenteredBlockDrift y S a t s t,
    harperRankinTwoHeightCenteredBlockDrift y S a s t s)
public noncomputable def candidateRankinTwoHeightBallotBlockLaw
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:Real):Measure (Real × Real) :=
  Measure.map (candidateRankinTwoHeightBallotBlockVector y S σ t s)
    (harperRankinTwoHeightCubeLaw y σ hσ t s)
public instance candidateRankinTwoHeightBallotBlockLaw_isProbabilityMeasure
    (y:Nat) (S:Finset (Problem520.HarperPrimeIndex y))
    (σ:ℝ) (hσ:0 <= σ) (t s:Real) :
    IsProbabilityMeasure (candidateRankinTwoHeightBallotBlockLaw y S σ hσ t s):=by
  unfold candidateRankinTwoHeightBallotBlockLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyMatchedDrift
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNaturalSuffix
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyTwoHeightPath
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNaturalRooted
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyNaturalShell
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergySecondMoment
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyHalfMoment
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateEnergyLowerEvent
open MeasureTheory Set
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianVarianceLower
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianWhiteGeometry
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
local instance candidateWhiteGeometryMatrixMeasurableSpace {ι:Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι -> ι -> ℝ))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianVarianceAsymptotics
open Filter Asymptotics ProbabilityTheory
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceCrossingThreshold
open Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronKernel
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovariancePhase (x:ℝ):ℂ:=Complex.exp ((x:ℂ)*Complex.I)
public def candidateCovarianceMeasureKernel (ρ:Measure ℝ) (w:ℝ -> ℂ) (h:ℝ):ℂ :=
  ∫ r,w r*candidateCovariancePhase (-h*r) ∂ρ
public def candidateCovarianceBandInverse (A:ℝ -> ℂ) (H u:ℝ):ℂ :=
  (2*Real.pi:ℂ)⁻¹*∫ τ in Icc (-H) H,A τ*candidateCovariancePhase (u*τ)
public def candidateCovarianceWhiteKernel (T B h:ℝ):ℂ :=
  candidateCovarianceMeasureKernel (volume.restrict (Icc T B))
    (fun r => ((1 / r:ℝ):ℂ)) h
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronL2
open MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronFinite
open Finset MeasureTheory Set FourierTransform
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerLogProcess (Y:ℕ) (ω:Omega) (t:ℝ):ℂ :=
  ∑ n ∈ candidateEulerSupport Y,
    candidateComplexLaplaceAtom (1 / 2) n t*(gSquarefree ω n:ℂ)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronAngular
open MeasureTheory Set FourierTransform
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronTail
open MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronError
open MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateWhiteEulerCutoffError (Y:ℕ) (ω:Omega) (H T B u:ℝ):ℝ :=
  ∫ r in Icc T B,(1 / r) *
    ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r) -
      (harperCandidateSquarefreeLogProcess ω (u - r):ℂ)‖ ^ 2
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronErrorWhite
open MeasureTheory Set FourierTransform
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerBandWhiteKernel (Y:ℕ) (ω:Omega) (H T B u:ℝ):ℝ -> ℝ :=
  (Ioc T B).indicator (fun r =>
    (candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r)).re /
      Real.sqrt r)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePerronComparison
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerBandWhiteCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (Y:ℕ) (u:ι -> ℝ) (H T B:ℝ) (J:Omega -> Finset ι) (K:ℝ) (ω:Omega):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι)
    (candidateWeightedGram volume (fun i => candidateEulerBandWhiteKernel Y ω H T B (u i))
      (fun _ => 1))).real {x | ∃ i ∈ J ω,K < |x i|}
public def candidateEulerBandWhiteTotalError {ι:Type*} [Fintype ι]
    (Y:ℕ) (u:ι -> ℝ) (H T B:ℝ) (ω:Omega):ℝ :=
  ∑ i,∫ r,(candidateEulerBandWhiteKernel Y ω H T B (u i) r -
    candidateSquarefreeWhiteKernel ω (u i) T r) ^ 2
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFrequencyMass
open MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
public noncomputable def candidateEulerFrequencyMass (y:ℕ) (I:Set ℝ)
    (G:Set (ℝ × Problem520.Omega)) (ω:Problem520.Omega):ℝ :=
  ∫ t in I,G.indicator (fun z =>
    Problem520.harperEulerDensity y z.2 z.1 / ((1 / 2:ℝ) ^ 2+z.1 ^ 2)) (t,ω)
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierTailGaussian
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateGaussianThreeBlockTerminalEvent (m n k:ℕ) (x r:ℝ) :
    Set (((Fin m -> ℝ) × (Fin k -> ℝ)) × (Fin n -> ℝ)) :=
  {z | Problem520.gaussianWalkSurvives m x z.1.1 /\
    Problem520.gaussianWalkSurvives k r (harperReverseNegate z.1.2) /\
    x - r ≤ (∑ i,z.1.1 i)+(∑ i,z.1.2 i)+∑ i,z.2 i /\
    (∑ i,z.1.1 i)+(∑ i,z.1.2 i)+∑ i,z.2 i ≤ x}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierDeletionGaussian
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceArithmeticMoments
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerMixedExponent {ι:Type*} (p:ℕ) (s:Finset ι)
    (t:ι -> ℝ):ℝ :=
  (2*(∑ i ∈ s,Real.cos (t i*Real.log (p:ℝ))) ^ 2 -
      ∑ i ∈ s,Real.cos (2*(t i*Real.log (p:ℝ)))) / (p:ℝ) +
    (4 / 3:ℝ)*s.card*(Real.sqrt (p:ℝ))⁻¹ ^ 3
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierMoments
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierDeletionEuler
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerPrefixLog (y start n:ℕ) (t:ℝ)
    (η:Problem520.HarperPrimeCube y):ℝ :=
  (1 / 2:ℝ)*Real.log
    (∏ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
      Problem520.harperCoordinateFactor p.1 t (η p)) - (n:ℝ)*Real.log 2
public def candidateEulerInternalBarrierEvent (y start n j:ℕ) (t x r:ℝ) :
    Set (Problem520.HarperPrimeCube y) :=
  {η | (∀ k:Fin n,candidateEulerPrefixLog y start (k.val+1) t η ≤ x) /\
    x - r <= candidateEulerPrefixLog y start j t η}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierDeletionTilted
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceBarrierDeletion
open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerDeletionPrefactor (C x r:ℝ):ℝ :=
  Real.exp 2*524288*(x+C+4)*(r+2*C+6) ^ 2*(r+2*C+4)
public def candidateEulerStrongBarrierDeletionEvent (y start N:ℕ)
    (t x r:ℝ) (s:Finset ℕ):Set (Problem520.HarperPrimeCube y) :=
  {η | (∀ k:Fin N,candidateEulerPrefixLog y start (k.val+1) t η ≤ x) /\
    ∃ j ∈ s,x - r ≤ candidateEulerPrefixLog y start j t η}
public def candidateFullEulerStrongBarrierDeletionEvent (start N:ℕ)
    (t U L bLo bHi:ℝ) (s:Finset ℕ):Set Problem520.Omega :=
  {ω | bLo <= (1 / 2:ℝ)*Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint start) ω t) /\
    (1 / 2:ℝ)*Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint start) ω t) <= bHi /\
    (∀ k:Fin N,(1 / 2:ℝ)*Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start+(k.val+1))) ω t) -
      ((k.val+1:ℕ):ℝ)*Real.log 2 <= U) /\
    ∃ j ∈ s,L ≤ (1 / 2:ℝ)*Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start+j)) ω t) -
      (j:ℝ)*Real.log 2}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGrowingHeight
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceHeightWindow (start:ℕ):ℝ :=
  Real.exp ((Real.log (Problem520.harperBlockEndpoint start:ℝ)) ^ ((1:ℝ) / 20))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGrowingHeightMoments
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGrowingHeightDeletion
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreen
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceDStarEvent (start N:ℕ) (t W:ℝ):Set Problem520.Omega :=
  {ω | ∀ j:Fin (N+1),W⁻¹ ≤ Real.sqrt
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start+j.val)) ω t) /\
    Real.sqrt (Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (start+j.val)) ω t) <=
      Real.log (Problem520.harperBlockEndpoint (start+j.val):ℝ)*W ^ 6}
public def candidateCovarianceStrongScreenEvent (start:ℕ) (t W:ℝ)
    (s:Finset ℕ):Set Problem520.Omega :=
  {ω | ∀ j ∈ s,Real.sqrt
    (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start+j)) ω t) <=
    Real.log (Problem520.harperBlockEndpoint (start+j):ℝ) / W ^ 1000}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMesh
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
public noncomputable def candidateCovarianceMeshPoint (j:ℕ) (t:ℝ):ℝ :=
  Problem520.harperVerticalMeshPoint
    (Real.log (Problem520.harperBlockEndpoint j:ℝ))⁻¹ 0 t
public noncomputable def candidateCovarianceMeshGrid (j:ℕ) (M:ℝ):Finset ℝ :=
  Problem520.harperVerticalMeshGridOn
    (Real.log (Problem520.harperBlockEndpoint j:ℝ))⁻¹ 0 M
public def candidateCovarianceMeshEvent (start N:ℕ) (t W:ℝ):Set Problem520.Omega :=
  {ω | ∀ j:Fin (N+1),Real.sqrt (Problem520.harperEulerDensity
    (Problem520.harperBlockEndpoint (start+j.val)) ω
      (candidateCovarianceMeshPoint (start+j.val) t)) <=
    Real.log (Problem520.harperBlockEndpoint (start+j.val):ℝ)*W ^ 5}
public def candidateCovarianceCommonMeshEvent (start N:ℕ) (M W:ℝ):Set Problem520.Omega :=
  {ω | ∀ j:Fin (N+1),∀ u ∈ candidateCovarianceMeshGrid (start+j.val) M,
    Real.sqrt (Problem520.harperEulerDensity
      (Problem520.harperBlockEndpoint (start+j.val)) ω u) <=
    Real.log (Problem520.harperBlockEndpoint (start+j.val):ℝ)*W ^ 5}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMeshRatio
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end

/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom; @laurilehtinen (Lean 4.33.1 port, chunk 8/9)
-/
section -- Erdos.Problem1144.HarperCandidateCovarianceMeshDeletion
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFrequencyDeletion
open Finset MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
public def candidateCovarianceFrequencyDeletionGraph (start N:ℕ) (W:ℝ)
    (s:Finset ℕ):Set (ℝ × Problem520.Omega) :=
  {z | z.2 ∈ candidateCovarianceMeshEvent start N z.1 W \
    (candidateCovarianceDStarEvent start N z.1 W ∩
      candidateCovarianceStrongScreenEvent start z.1 W s)}
public def candidateCovarianceFrequencyWindow (d M:ℕ):Set ℝ :=
  {t | (1 / 2:ℝ) ^ (d+1) < |t| /\ |t| <= (M:ℝ)}
public noncomputable def candidateCovarianceFrequencyDeletionBudget
    (C W:ℝ) (start N a:ℕ) (s:Finset ℕ):ℝ :=
  (Real.exp (16*(1+(Real.log 4+4) / Real.log 2))+1) *
      (N+1:ℕ) / W ^ 2 +
    (candidateEulerDeletionPrefactor C
      (Real.log (Real.log (Problem520.harperBlockEndpoint start:ℝ))+7*Real.log W)
      (Real.log (Real.log (Problem520.harperBlockEndpoint start:ℝ))+1013*Real.log W) *
      (2*Real.sqrt (N:ℝ) / (Real.sqrt ((a / 3:ℕ):ℝ)) ^ 3) +
      (s.card:ℝ)*(64*(1 / 2:ℝ) ^ start))
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFrequencyCommon
open Finset MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
public def candidateCovarianceCommonFrequencyDeletionGraph
    (start N:ℕ) (M W:ℝ) (s:Finset ℕ):Set (ℝ × Problem520.Omega) :=
  {z | z.2 ∈ candidateCovarianceCommonMeshEvent start N M W /\
    z.2 ∉ candidateCovarianceDStarEvent start N z.1 W ∩
      candidateCovarianceStrongScreenEvent start z.1 W s}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFrequencyRemainder
open Finset MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceKernel
open MeasureTheory Set
open scoped Interval BigOperators
namespace Erdos.Problem1144
noncomputable section
local instance:ContinuousSMul ℝ ℂ where
  continuous_smul:=by
    change Continuous (fun z:ℝ × ℂ => (z.1:ℂ)*z.2)
    fun_prop
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceKernelRow
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceKernelMass
open MeasureTheory Set
open scoped Interval
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceLocalKernelMass (T B d:ℝ):ℝ :=
  ∫ h in Icc (-d) d,‖candidateCovarianceWhiteKernel T B h‖
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowFourier
open MeasureTheory Finset
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateRowPowerMeasure {X:Type*} [MeasurableSpace X] (ν:Measure X) (k:ℕ) :
    Measure ((Fin k -> X) × (Fin k -> X)) :=
  (Measure.pi fun _:Fin k => ν).prod (Measure.pi fun _:Fin k => ν)
public def candidateRowPowerFrequency {X:Type*} {k:ℕ} (b:X -> ℝ)
    (z:(Fin k -> X) × (Fin k -> X)):ℝ :=
  (∑ i,b (z.1 i)) - ∑ i,b (z.2 i)
public def candidateRowPowerAmplitude {X:Type*} {k:ℕ} (f:X -> ℂ)
    (z:(Fin k -> X) × (Fin k -> X)):ℂ :=
  (∏ i,f (z.1 i))*starRingEnd ℂ (∏ i,f (z.2 i))
public def candidateRowFourierSum (n:ℕ) (h x:ℝ):ℂ :=
  ∑ j ∈ range n,candidateCovariancePhase ((j:ℝ)*h*x)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowPower
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerBandRowAmplitude (Y:ℕ) (ω:Omega) (T B u:ℝ) (z:ℝ × ℝ):ℂ :=
  candidateEulerAngularApprox Y 0 ω z.1*starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
    candidateCovariancePhase (u*z.1)*candidateCovarianceWhiteKernel T B (z.1 - z.2)
public def candidateEulerBandRowWeight (Y:ℕ) (ω:Omega) (T B:ℝ) (z:ℝ × ℝ):ℝ :=
  ‖candidateEulerAngularApprox Y 0 ω z.1‖*‖candidateEulerAngularApprox Y 0 ω z.2‖ *
    ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowResonance
open Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateIntegerDistance (x:ℝ):ℝ:=|x - round x|
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowPairing
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateRowProduct {X:Type*} {k:ℕ} (f:X -> ℝ)
    (z:(Fin k -> X) × (Fin k -> X)):ℝ :=
  (∏ i,f (z.1 i))*∏ i,f (z.2 i)
public def candidateEulerBandSquaredWeight (Y:ℕ) (ω:Omega) (t:ℝ):ℝ :=
  Problem520.harperEulerDensity Y ω t / ((1 / 2:ℝ) ^ 2+t ^ 2)
public def candidateRowPairDomain (S:Set ℝ) (d:ℝ):Set (ℝ × ℝ) :=
  {z | z.1 ∈ S /\ z.2 ∈ S /\ |z.1 - z.2| <= d}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowContraction
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateRowRearrange (k:ℕ) :
    ((Fin k -> ℝ × ℝ) × (Fin k -> ℝ × ℝ)) ≃ᵐ
      (((Fin k -> ℝ) × (Fin k -> ℝ)) × ((Fin k -> ℝ) × (Fin k -> ℝ))) where
  toFun z:=((fun i => (z.1 i).1,fun i => (z.2 i).1),
    (fun i => (z.1 i).2,fun i => (z.2 i).2))
  invFun z:=(fun i => (z.1.1 i,z.2.1 i),fun i => (z.1.2 i,z.2.2 i))
  left_inv z:=by ext <;> rfl
  right_inv z:=by ext <;> rfl
  measurable_toFun:=by dsimp;fun_prop
  measurable_invFun:=by dsimp;fun_prop
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRowContractionEuler
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def rowSwap (k:ℕ) :
    ((Fin k -> ℝ × ℝ) × (Fin k -> ℝ × ℝ)) ≃ᵐ
      ((Fin k -> ℝ × ℝ) × (Fin k -> ℝ × ℝ)) where
  toFun z:=(fun i => (z.1 i).swap,fun i => (z.2 i).swap)
  invFun z:=(fun i => (z.1 i).swap,fun i => (z.2 i).swap)
  left_inv z:=by ext <;> rfl
  right_inv z:=by ext <;> rfl
  measurable_toFun:=by dsimp;fun_prop
  measurable_invFun:=by dsimp;fun_prop
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceReflection
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScreenedHeightSet (start N:ℕ) (W H:ℝ)
    (s:Finset ℕ) (ω:Omega):Set ℝ :=
  {t | |t| <= H /\ ω ∈ candidateCovarianceDStarEvent start N t W /\
    ω ∈ candidateCovarianceStrongScreenEvent start t W s}
public def candidateCovarianceReflect (n:ℕ) (b:Fin n -> Bool):(Fin n -> ℝ) ≃ᵐ (Fin n -> ℝ) where
  toFun x i:=if b i then -x i else x i
  invFun x i:=if b i then -x i else x i
  left_inv x:=by funext i;cases hb:b i <;> simp [hb]
  right_inv x:=by funext i;cases hb:b i <;> simp [hb]
  measurable_toFun:=measurable_pi_lambda _ fun i => by cases hb:b i <;> simp [hb] <;> fun_prop
  measurable_invFun:=measurable_pi_lambda _ fun i => by cases hb:b i <;> simp [hb] <;> fun_prop
public def candidateCovarianceReflectedSigns {n:ℕ} (ε:Fin n -> ℤ) (b:Fin n -> Bool):Fin n -> ℤ :=
  fun i => if b i then -ε i else ε i
public def candidateCovarianceHeightCell {n:ℕ} (start N:ℕ) (W H:ℝ)
    (s:Finset ℕ) (ω:Omega) (ε:Fin n -> ℤ) (z δ:ℝ):Set (Fin n -> ℝ) :=
  {x | (∀ i,x i ∈ candidateCovarianceScreenedHeightSet start N W H s ω) /\
    |(∑ i,(ε i:ℝ)*x i) - z| ≤ δ}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreenInverse
open MeasureTheory Set FourierTransform
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScreenInverse (A:ℝ -> ℂ) (S:Set ℝ) (u:ℝ):ℂ :=
  (2*Real.pi:ℂ)⁻¹*∫ τ in S,A τ*candidateCovariancePhase (u*τ)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreenWhiteKernel
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerScreenWhiteKernel (Y:ℕ) (ω:Omega) (S:Set ℝ) (T B u:ℝ):ℝ -> ℝ :=
  (Ioc T B).indicator (fun r =>
    (candidateCovarianceScreenInverse (candidateEulerAngularApprox Y 0 ω) S (u - r)).re / Real.sqrt r)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTerminalTilted
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTerminalEuler
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerTerminalDeletionPrefactor (C x r:ℝ):ℝ :=
  Real.exp 2*8192*(x+C+4)*(r+2*C+6)*(r+2*C+4)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTerminalScreen
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceTerminalDeletionBudget (C W:ℝ) (start N:ℕ):ℝ :=
  candidateEulerTerminalDeletionPrefactor C
    (Real.log (Real.log (Problem520.harperBlockEndpoint start:ℝ))+7*Real.log W)
    (Real.log (Real.log (Problem520.harperBlockEndpoint start:ℝ))+1013*Real.log W) /
      (Real.sqrt ((N / 3:ℕ):ℝ)) ^ 3+64*(1 / 2:ℝ) ^ start
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTerminalFrequency
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedDeletion
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceRetainedFrequencySet (start N d M:ℕ) (W:ℝ)
    (s:Finset ℕ) (ω:Omega):Set ℝ :=
  candidateCovarianceFrequencyWindow d M ∩ candidateCovarianceScreenedHeightSet start N W M s ω
public def candidateCovarianceRetainedError (y start N d M:ℕ) (W T:ℝ)
    (s:Finset ℕ) (ω:Omega):ℝ :=
  (candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)ᶜ Set.univ ω +
    candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)
      (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω) / (2*Real.pi*T)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreenMeasurability
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianGramMaxima
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators NNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedComparison
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateRetainedEulerWhiteCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (y start N d M:ℕ) (W:ℝ) (s:Finset ℕ) (u:ι -> ℝ)
    (T B:ℝ) (J:Omega -> Finset ι) (K:ℝ) (ω:Omega):ℝ :=
  (multivariateGaussian (0:EuclideanSpace ℝ ι)
    (candidateWeightedGram volume
      (fun i => candidateEulerScreenWhiteKernel y ω
        (candidateCovarianceRetainedFrequencySet start N d M W s ω) T B (u i))
      (fun _ => 1))).real {x | ∃ i ∈ J ω,K < |x i|}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedSpacing
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedOrdered
open Finset
open scoped BigOperators Classical
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedExponent
open Finset Set MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePrimeTail
open Finset Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedExponentBounds
open Finset Set MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateMixedRootedCutoff {ι:Type*} (j:ι -> ℕ):Option ι -> ℕ :=
  fun i => i.elim 0 (fun i => Problem520.harperBlockEndpoint (j i))
public def candidateMixedRootedScale {ι:Type*} (j:ι -> ℕ):Option ι -> ℝ :=
  fun i => i.elim 1 (fun i => Problem520.invLog (Problem520.harperBlockEndpoint (j i)))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedSurvivors
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMixedSurvivorMoment
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapEnvelope
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceGapCutoff (start stop:ℕ) (g:ℝ):ℕ :=
  start+Nat.find (show ∃ n:ℕ,stop ≤ start+n \/
    Problem520.invLog (Problem520.harperBlockEndpoint (start+n)) <= g from
      ⟨stop,Or.inl (Nat.le_add_left stop start)⟩)
public def candidateCovarianceGapEnvelope (start stop:ℕ) (g:ℝ):ℝ :=
  min (Real.log (Problem520.harperBlockEndpoint stop:ℝ))
    (max (Real.log (Problem520.harperBlockEndpoint start:ℝ))
      (2 / max g (Problem520.invLog (Problem520.harperBlockEndpoint stop))))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceSlice
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
public def candidateAffineResonanceSlice (a b:ℝ) (m:ℤ) (ε:ℝ):Set ℝ :=
  {x | |a*x+b - (m:ℝ)| <= ε}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceSliceProduct
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
public def candidateAffineResonanceGraph {Ω:Type*} (a:ℝ) (b:Ω -> ℝ)
    (m:ℤ) (ε:ℝ):Set (ℝ × Ω) :=
  {z | |a*z.1+b z.2 - (m:ℝ)| <= ε}
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceSliceCoordinate
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceSliceGapMass
open MeasureTheory Set
open scoped Interval
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapRootMass
open MeasureTheory Set
open scoped Interval
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapCoordinates
open MeasureTheory Set Finset
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateGapCoordinates (n:ℕ):(Fin n -> ℝ) →ₗ[ℝ] (Fin n -> ℝ) where
  toFun t i:=if h:i.val+1 < n then t ⟨i.val+1,h⟩ - t i else t i
  map_add' x y:=by
    funext i
    dsimp
    split_ifs <;> ring
  map_smul' c x:=by
    funext i
    dsimp
    split_ifs <;> ring
public def candidateOrderedHeightBox (n:ℕ) (M:ℝ):Set (Fin n -> ℝ) :=
  {t | Monotone t /\ ∀ i,t i ∈ Icc (0:ℝ) M}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceSumDifference
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceSumDifference (z:ℝ × ℝ):ℝ × ℝ :=
  (z.1 - z.2,z.1+z.2)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFarGapIntegral
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceFarFrequencyDomain (M d:ℝ):Set (ℝ × ℝ) :=
  {z | |z.1| <= M /\ |z.2| <= M /\ d <= |z.1 - z.2|}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceHalfDensityMoments
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public noncomputable def candidateHalfDensityPairPrimeExponent (p:ℕ) (t v:ℝ):ℝ :=
  ((1 / 2:ℝ) - Real.cos (2*t*Real.log (p:ℝ)) / 4 -
      Real.cos (2*v*Real.log (p:ℝ)) / 4 +
      Real.cos ((t - v)*Real.log (p:ℝ)) / 2 +
      Real.cos ((t+v)*Real.log (p:ℝ)) / 2) / p
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFarMass
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceFarAnnulus (h M d:ℝ):Set (ℝ × ℝ) :=
  {z | h <= |z.1| /\ |z.1| <= M /\ h <= |z.2| /\ |z.2| <= M /\ d <= |z.1 - z.2|}
public def candidateEulerBandFarMass (Y:ℕ) (T B h M d:ℝ) (ω:Omega):ℝ :=
  ∫ z in candidateCovarianceFarAnnulus h M d,
    candidateEulerBandRowWeight Y ω T B z ∂ volume.prod volume
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceCosineEnvelope
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidatePrimeCosinePrefix (y:ℕ) (τ:ℝ):ℝ :=
  ∑ p ∈ (y+1).primesBelow,Real.cos (τ*Real.log (p:ℝ)) / p
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceHalfDensityEnvelope
open Finset MeasureTheory
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFarMoment
open MeasureTheory Set
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapProduct
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
public def candidateCovariancePrefixSaving (a:ℕ) (W:ℝ) (j:ℕ):ℝ :=
  if a <= j then (W ^ 1000)⁻¹ else W ^ 6
public def candidateCovarianceGapSaving (a:ℕ) (W g:ℝ):ℝ :=
  if g < Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
    then (W ^ 1000)⁻¹ else W ^ 6
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapMoment
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceGapMomentFactor (C D:ℝ) (start m:ℕ):ℝ :=
  (max 1 D) ^ m*Real.exp ((4*Real.log 4+8 / 3)*m +
    32*m*Real.log ((m:ℝ)+1) +
    2*C*(m:ℝ) ^ 2*Problem520.invLog (Problem520.harperBlockEndpoint start) ^ 2)
public def rootIndex (n:ℕ):Option (Fin n) ≃ Fin (n+1) :=
  (finSuccEquiv' (Fin.last n)).symm
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceSymmetry
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovariancePermute {n:ℕ} (p:Equiv.Perm (Fin n)) :
    (Fin n -> ℝ) ≃ᵐ (Fin n -> ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _:Fin n => ℝ) p.symm
public def candidateCovarianceFlatten (k:ℕ) :
    ((Fin k -> ℝ) × (Fin k -> ℝ)) ≃ᵐ (Fin (k+k) -> ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin k ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (k+k) => ℝ) finSumFinEquiv)
public def candidateCovarianceInitialSigns (k:ℕ):Fin (k+k) -> ℤ :=
  Fin.addCases (fun _:Fin k => 1) (fun _:Fin k => -1)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceSymmetryReduction
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovariancePositiveHeights (n:ℕ):Set (Fin n -> ℝ):={x | ∀ i,0 ≤ x i}
public def candidateCovarianceOrderedPositiveHeights (n:ℕ):Set (Fin n -> ℝ) :=
  {x | (∀ i,0 ≤ x i) /\ Monotone x}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapExpectation
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceHeightScreenEvent {n:ℕ} (start N:ℕ) (W:ℝ)
    (s:Finset ℕ) (t:Fin n -> ℝ):Set Problem520.Omega :=
  {ω | ∀ i,ω ∈ candidateCovarianceDStarEvent start N (t i) W ∩
    candidateCovarianceStrongScreenEvent start (t i) W s}
public def candidateCovarianceOrderedResonanceRegion {n:ℕ} (H:ℝ)
    (ε:Fin n -> ℤ) (z δ:ℝ):Set (Fin n -> ℝ) :=
  {t | (∀ i,|t i| ≤ H) /\ |(∑ i,(ε i:ℝ)*t i) - z| ≤ δ} ∩
    candidateCovarianceOrderedPositiveHeights n
public def candidateCovarianceScreenedEulerProduct (Y start N:ℕ) (W:ℝ) (s:Finset ℕ) {n:ℕ}
    (z:(Fin n -> ℝ) × Problem520.Omega):ℝ :=
  {z:(Fin n -> ℝ) × Problem520.Omega | z.2 ∈ candidateCovarianceHeightScreenEvent start N W s z.1}.indicator
    (fun z => ∏ i,candidateEulerBandSquaredWeight Y z.2 (z.1 i)) z
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceGap
open Finset
open scoped BigOperators
namespace Erdos.Problem1144
public def candidateSignedGapCoefficient (ε:ℕ -> ℤ) (j:ℕ):ℤ :=
  ∑ i ∈ Finset.range (j+1),ε i
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapResonance
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
public def finiteSignExtension {n:ℕ} (ε:Fin n -> ℤ) (j:ℕ):ℤ :=
  if h:j < n then ε ⟨j,h⟩ else 0
public def candidateGapCoefficients (n:ℕ) (ε:Fin (n+1) -> ℤ) (i:Fin (n+1)):ℤ :=
  if i=Fin.last n then ∑ j,ε j
  else -candidateSignedGapCoefficient (finiteSignExtension ε) i.val
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceGapExpectedIntegral
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceGapProductProfile (start stop a:ℕ) (W:ℝ) (n:ℕ)
    (g:Fin (n+1) -> ℝ):ℝ :=
  ∏ i:Fin n,candidateCovarianceGapEnvelope start stop (g i.castSucc) *
    candidateCovarianceGapSaving a W (g i.castSucc) ^ 2
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceGapIntegralCore
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceGapIntegral
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceGapIntegralEnvelope
open Finset MeasureTheory Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceOrderedMoment
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePairedCellIntegrability
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovariancePairedCellMoment
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceReflectedCellBound (C D:ℝ) (start stop a k:ℕ)
    (W M η:ℝ):ℝ :=
  let A:=Real.log (Problem520.harperBlockEndpoint start:ℝ)
  let L:=Real.log (Problem520.harperBlockEndpoint stop:ℝ)
  let δ:=Problem520.invLog (Problem520.harperBlockEndpoint (a - 1))
  let U:=A*M+3*Real.log (1+L*M)
  ((2:ℝ) ^ (2*k)*(Nat.factorial (2*k):ℝ)) *
    (((4:ℝ) ^ (2*k)*candidateCovarianceGapMomentFactor C D start (2*k) *
      L ^ (2*k) / Real.log 3) *
      (W ^ (12*(2*k - 1))*M *
        (U ^ (2*k - 1) / W ^ (2012*k) +
          2*η*(2*k - 1:ℕ)*(A+2 / δ)*U ^ (2*k - 2))))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceLabels
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceResonanceLabels (n:ℕ) (M e:ℝ):Finset ℤ :=
  Finset.Icc ⌈-((n:ℝ)*M+e)⌉ ⌊(n:ℝ)*M+e⌋
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceAveraging
open MeasureTheory Set Finset
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearSublevel
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceResonanceLayers
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearRowMoment
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerBandNearRowEnvelope (start stop a:ℕ) (W M T B d:ℝ)
    (k N:ℕ) (ω:Problem520.Omega):ℝ :=
  ∫ z,candidateRowProduct (candidateEulerBandRowWeight
      (Problem520.harperBlockEndpoint stop) ω T B) z *
      ‖candidateRowFourierSum N (-(2*Real.pi)) (candidateRowPowerFrequency Prod.snd z)‖
    ∂ candidateRowPowerMeasure
      (((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))).restrict
        (candidateRowPairDomain (candidateCovarianceScreenedHeightSet
          start (stop - start) W M (Finset.Icc (a - start) (stop - start)) ω) d)) k
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearRowControl
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRawDegree
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateEulerBandCovarianceIntegrand (Y:ℕ) (ω:Problem520.Omega)
    (T B u v:ℝ) (z:ℝ × ℝ):ℂ :=
  candidateEulerAngularApprox Y 0 ω z.1 *
    starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
    candidateCovariancePhase (u*z.1 - v*z.2) *
    candidateCovarianceWhiteKernel T B (z.1 - z.2)
public def candidateEulerBandRawCovariance (Y:ℕ) (ω:Problem520.Omega)
    (T B u v:ℝ) (S:Set ℝ):ℂ :=
  ∫ z in S ×ˢ S,candidateEulerBandCovarianceIntegrand Y ω T B u v z ∂ volume.prod volume
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceDegreeControl
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceDegreeControlEvent (start stop a:ℕ) (W h M T B d:ℝ)
    (k N:ℕ) (τ b:ℝ):Set Problem520.Omega :=
  {ω | candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop) T B h M d ω <= τ / 2 /\
    candidateEulerBandNearRowEnvelope start stop a W M T B d k N ω <= b*(τ / 2) ^ (2*k)}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNormalizedDegree
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreenGram
open MeasureTheory Set
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScreenDegree
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedDegree
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedCrossing
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceDegreeMeasurability
open MeasureTheory Finset Set
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTopCutoff
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Erdos.Problem1144
open Erdos.Problem520
noncomputable section
theorem exists_log_blockEndpoint_gt (T:ℝ) :
    ∃ j:ℕ,T < Real.log (harperBlockEndpoint j:ℝ):=by
  have h:=Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp strictMono_harperBlockEndpoint.tendsto_atTop)
  exact (h.eventually (eventually_gt_atTop T)).exists
public def candidateEulerTopIndex (T:ℝ):ℕ :=
  Nat.find (exists_log_blockEndpoint_gt T) - 1
public def candidateEulerTopCutoff (T:ℝ):ℕ :=
  harperBlockEndpoint (candidateEulerTopIndex T)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceParameterSchedule
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduleDepth (T:ℝ):ℕ :=
  candidateEulerTopIndex (Real.log T ^ 2)
public def candidateCovarianceScheduleStart (J:ℕ) (T:ℝ):ℕ :=
  J+candidateCovarianceScheduleDepth T
public def candidateCovarianceScheduleLength (J:ℕ) (T:ℝ):ℕ :=
  candidateEulerTopIndex T - candidateCovarianceScheduleStart J T
public def candidateCovarianceScheduleStrong (J:ℕ) (T:ℝ):ℕ :=
  candidateCovarianceScheduleStart J T+candidateCovarianceScheduleLength J T / 2
public def candidateCovarianceScheduleLowerHeight (T:ℝ):ℝ :=
  (1 / 2:ℝ) ^ (candidateCovarianceScheduleDepth T+1)
public def candidateCovarianceScheduleHeight (T:ℝ):ℕ:=⌈Real.log T ^ 2⌉₊
public def candidateCovarianceScheduleWidth (T:ℝ):ℝ:=T ^ (-(3:ℝ) / 4)
public def candidateCovarianceScheduleOrder (T:ℝ):ℕ :=
  ⌊Real.log T / (4000*Real.log (Real.log T))⌋₊
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceParameterGeometry
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceParameterBounds
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceFarScheduledRate
open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduledFarBudget (C:ℝ) (J:ℕ) (β T:ℝ):ℝ :=
  let A:=Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T):ℝ)
  let L:=Real.log (candidateEulerTopCutoff T:ℝ)
  let M:=(candidateCovarianceScheduleHeight T:ℝ)
  let h:=candidateCovarianceScheduleLowerHeight T
  let d:=candidateCovarianceScheduleWidth T
  C*Real.sqrt L*Real.sqrt (max A (1 / h))*Real.sqrt (A+2 / d) *
    (2*(Real.log ((β*T) / T)+2)*Real.log (1+T*(2*M)) / T) *
    (Real.sqrt (2*M)*Real.sqrt (A*(2*M)+3*Real.log (1+L*(2*M))))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceMomentRates
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearFactors
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end

/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom; @laurilehtinen (Lean 4.33.1 port and statement bridge)
-/
section -- Erdos.Problem1144.HarperCandidateCovarianceNearNumerical
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
set_option maxHeartbeats 4000000 in
public def candidateCovarianceScheduledNearBudget (C D:ℝ) (J:ℕ) (β T:ℝ) (N:ℕ):ℝ :=
  let k:=candidateCovarianceScheduleOrder T
  let M:=(candidateCovarianceScheduleHeight T:ℝ)
  let d:=candidateCovarianceScheduleWidth T
  let V:=candidateCovarianceReflectedCellBound C D
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) k (Real.log T) M
  (4*k*M+2) *
    (2*(Real.log ((β*T) / T)+2)*Real.log (1+T*d) / T) ^ (2*k) *
    (((N:ℝ)+1)*V (2*k*d)+((1+(harmonic N:ℝ)) / 2)*(V 1 - V 0))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearBudget
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearScheduledRate
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceNearExpectationRate
open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledDegree
open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledGridDegree
open Filter MeasureTheory
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduledGridDegreeControl (J:ℕ) (β T:ℝ) (n:ℕ) :
    Set Omega :=
  candidateCovarianceDegreeControlEvent
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) (Real.log T)
    (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
    T (β*T) (candidateCovarianceScheduleWidth T) (candidateCovarianceScheduleOrder T)
    n ((2*Real.pi) ^ 2*Real.log T ^ (-(3:ℝ) / 5)) (T ^ ((4:ℝ) / 5) / 2)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceVarianceTransfer
open MeasureTheory
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedVariance
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateRetainedWhiteVarianceFloor {ι:Type*} (y start N depth M:ℕ)
    (W:ℝ) (s:Finset ℕ) (u:ι -> ℝ) (T B v:ℝ):Set Omega :=
  {ω | ∀ i,v ≤ candidateWeightedGram volume
    (fun i => candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N depth M W s ω) T B (u i))
    (fun _ => 1) i i}
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceRetainedVarianceLower
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceDeletionScheduleGeometry
open Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceDeletionScalar
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledDeletionBudget
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduleSelected (J:ℕ) (T:ℝ):Finset ℕ :=
  Finset.Icc (candidateCovarianceScheduleLength J T / 2)
    (candidateCovarianceScheduleLength J T)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledRetainedError
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduledRetainedError (J:ℕ) (T:ℝ):Omega -> ℝ :=
  candidateCovarianceRetainedError (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) T (candidateCovarianceScheduleSelected J T)
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledDeletionDecay
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledMeshDecay
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceTopComparison
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
open Erdos.Problem520
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledRetained
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateCovarianceScheduledRetainedCrossing {ι:Type*} [Fintype ι] [DecidableEq ι]
    (J:ℕ) (β:ℝ) (u:ι -> ℝ) (T:ℝ) (selector:Omega -> Finset ι)
    (K:ℝ) (ω:Omega):ℝ :=
  candidateRetainedEulerWhiteCrossing (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) (candidateCovarianceScheduleSelected J T) u T (β*T) selector K ω
public def candidateCovarianceScheduledRetainedVarianceFloor {ι:Type*}
    (J:ℕ) (β:ℝ) (u:ι -> ℝ) (T v:ℝ):Set Omega :=
  candidateRetainedWhiteVarianceFloor (candidateEulerTopCutoff T)
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) (candidateCovarianceScheduleSelected J T) u T (β*T) v
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianScheduledSize
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledGridLower
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledRetainedLinearTransfer
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateCovarianceScheduledRetainedVariance
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateGaussianWhiteGridLower
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryThreshold
open Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryWhiteComparison
open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section
public def candidateStationaryWhiteTransferThreshold (C κ β T K:ℝ):ℝ :=
  let W:=candidateScheduleW κ T
  let σ:=W / T
  let c:=1 / (W*(C*Real.log (2*Real.log T ^ 2+4) ^ 7) ^ 2)
  let lam:=β*Real.exp (2*σ*candidateScheduleD κ T)
  (((Real.sqrt lam*K+1) / Real.sqrt c)+1) / Real.exp (-(β - 1))
end
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateWhiteCrossingProbability
open MeasureTheory ProbabilityTheory
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationarySquarefreeLower
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateStationaryWhiteAveraging
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduledCompleteWhite
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeNormalizationRates
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeWhiteComparisonLaws
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidatePrimeWhiteComparisonRates
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduledPrimeLaw
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateScheduledWhiteAssembly
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.HarperCandidateFinalCertificate
namespace Erdos.Problem1144
end Erdos.Problem1144
end
section -- Erdos.Problem1144.Final
namespace Erdos
namespace Problem1144
end Problem1144
end Erdos
end
section -- Erdos.Problem1144.PrimeLaw
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace Erdos.Problem1144
noncomputable section
public def fromPrimes (x:Nat.Primes -> ℝ) (n:ℕ):ℝ :=
  (n.primeFactorsList.map fun p => if h:p.Prime then x ⟨p,h⟩ else 1).prod
public def peak (g:ℕ -> ℝ):EReal :=
  limsup (fun N:ℕ => (((∑ m ∈ Finset.Icc 1 N,g m) / Real.sqrt N:ℝ):EReal)) atTop
end
end Erdos.Problem1144
end

section -- OMA bridge
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

end


section
public class E1144Cut1 : Prop where
  t0 :     ∀ {start d m : Nat},
      LT.lt (0 : Nat) d →
        ∀ (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
          (Membership.mem
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet
                (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m))
                (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)))
              fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i) →
            ∀ (x : Fin m → Prod Real Real),
              Membership.mem
                  (Erdos.Problem1144.harperPairedRelaxedPartialSumBarrierSet
                    (Erdos.Problem1144.harperPairedSuffixLower
                      (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m)) u)
                    (Erdos.Problem1144.harperPairedSuffixUpper
                      (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)) u))
                  x →
                ∀ (i : Fin m),
                  And
                    (LE.le (abs (Prod.fst (x i)))
                      (HAdd.hAdd (HMul.hMul (128 : Real) (Nat.cast (HAdd.hAdd (HAdd.hAdd d (Fin.val i)) (1 : Nat))))
                        (6 : Real)))
                    (LE.le (abs (Prod.snd (x i)))
                      (HAdd.hAdd (HMul.hMul (128 : Real) (Nat.cast (HAdd.hAdd (HAdd.hAdd d (Fin.val i)) (1 : Nat))))
                        (6 : Real)))
  t1 :     ∀ (mu nu : MeasureTheory.Measure (Prod Real Real)) (T A a b c d : Real),
      LE.le (0 : Real) T →
        LE.le (0 : Real) A →
          Erdos.Problem1144.HarperBivariateFejerRectangleIdentity mu nu T →
            (∀ (z : Prod Real Real),
                Membership.mem (SProd.sprod (Set.Icc (Neg.neg T) T) (Set.Icc (Neg.neg T) T)) z →
                  LE.le
                    (Norm.norm
                      (HSub.hSub (Erdos.Problem1144.harperBivariateCharacteristic mu z)
                        (Erdos.Problem1144.harperBivariateCharacteristic nu z)))
                    (HMul.hMul A (HPow.hPow (HAdd.hAdd (abs (Prod.fst z)) (abs (Prod.snd z))) (2 : Nat)))) →
              LE.le
                (abs
                  (HSub.hSub
                    (Erdos.Problem1144.harperBivariateSmoothRectangle (Erdos.Problem520.harperFejerMeasureScaled T) mu a b c
                      d)
                    (Erdos.Problem1144.harperBivariateSmoothRectangle (Erdos.Problem520.harperFejerMeasureScaled T) nu a b c
                      d)))
                (HMul.hMul
                  (HMul.hMul
                    (HMul.hMul (HPow.hPow (Inv.inv (HMul.hMul (2 : Real) Real.pi)) (2 : Nat)) (abs (HSub.hSub b a)))
                    (abs (HSub.hSub d c)))
                  (HMul.hMul (HMul.hMul (16 : Real) A) (HPow.hPow T (4 : Nat))))
  t2 :     ∀ {p : Nat} (hp : Nat.Prime p),
      LE.le (16 : Nat) p →
        ∀ (t s u v : Real),
          LE.le
            (abs
              (HSub.hSub
                (HMul.hMul
                  (HMul.hMul (Erdos.Problem1144.harperTwoHeightCenteredSignVariance p hp t s)
                    (Erdos.Problem1144.harperTwoHeightPrimeCoefficient p u))
                  (Erdos.Problem1144.harperTwoHeightPrimeCoefficient p v))
                (HMul.hMul
                  (HMul.hMul (Real.cos (HMul.hMul u (Real.log (Nat.cast p))))
                    (Real.cos (HMul.hMul v (Real.log (Nat.cast p)))))
                  (Inv.inv (Nat.cast p)))))
            (HMul.hMul (256 : Real) (HPow.hPow (Inv.inv (Nat.cast p)) (2 : Nat)))
  t3 :     ∀ {delta h : Real} {phi : UnitAddCircle} {z : Int} {x : Real},
      LE.le (0 : Real) delta →
        Membership.mem (Erdos.Problem1144.harperShiftedCoreCell delta h phi z) x →
          LE.le
            (abs
              (HMul.hMul (HAdd.hAdd (Int.cast z) (Erdos.Problem1144.harperUnitPhaseRepresentative phi))
                (Erdos.Problem1144.harperShiftedLatticePeriod delta h)))
            (HAdd.hAdd (abs x) delta)
  t4 :     ∀ (s : Finset Nat) (η : (Subtype fun (x : Nat) => Membership.mem s x) → Bool) {f : Erdos.Problem1144.Omega → Real},
      MeasureTheory.Integrable f Erdos.Problem1144.mu →
        (∀ (ω : Erdos.Problem1144.Omega), LE.le (0 : Real) (f ω)) →
          And (MeasureTheory.Integrable f (Erdos.Problem1144.candidateCylinderLaw s η))
            (LE.le
              (MeasureTheory.integral (Erdos.Problem1144.candidateCylinderLaw s η) fun (ω : Erdos.Problem1144.Omega) => f ω)
              (HDiv.hDiv (MeasureTheory.integral Erdos.Problem1144.mu fun (ω : Erdos.Problem1144.Omega) => f ω)
                (MeasureTheory.Measure.real Erdos.Problem1144.mu (Erdos.Problem1144.candidateCylinder s η))))
  t5 :     ∀ (s : Finset Nat) (η : (Subtype fun (x : Nat) => Membership.mem s x) → Bool) {σ H : Real},
      LT.lt (0 : Real) σ →
        LT.lt (0 : Real) H →
          And
            (MeasureTheory.Integrable
              (fun (ω : Erdos.Problem1144.Omega) => Erdos.Problem1144.candidateSquarefreeSpectralTailVariance ω σ H)
              (Erdos.Problem1144.candidateCylinderLaw s η))
            (LE.le
              (MeasureTheory.integral (Erdos.Problem1144.candidateCylinderLaw s η) fun (ω : Erdos.Problem1144.Omega) =>
                Erdos.Problem1144.candidateSquarefreeSpectralTailVariance ω σ H)
              (HDiv.hDiv (HAdd.hAdd σ (1 / 2 : Real))
                (HMul.hMul (HMul.hMul Real.pi H)
                  (MeasureTheory.Measure.real Erdos.Problem1144.mu (Erdos.Problem1144.candidateCylinder s η)))))
  t6 :     ∀ {κ : Real},
      LT.lt (0 : Real) κ →
        Filter.Eventually (fun (T : Real) => LE.le (Nat.cast (Erdos.Problem1144.candidateScheduleM κ T)) T) Filter.atTop
  t7 :     ∀ {κ : Real},
      LT.lt (0 : Real) κ →
        Filter.Eventually
          (fun (T : Real) =>
            LE.le (Nat.cast (Erdos.Problem1144.candidateScheduleM κ T)) (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
          Filter.atTop
  t8 :     ∀ {κ : Real}, LT.lt (0 : Real) κ → Filter.Tendsto (Erdos.Problem1144.candidateScheduleM κ) Filter.atTop Filter.atTop
  t9 :     ∀ {κ : Real},
      LT.lt (0 : Real) κ →
        Filter.Tendsto (fun (T : Real) => HDiv.hDiv (HPow.hPow (Erdos.Problem1144.candidateScheduleW κ T) (2 : Nat)) T)
          Filter.atTop (nhds (0 : Real))
  t10 :     ∀ {κ : Real}, LT.lt (0 : Real) κ → Filter.Tendsto (Erdos.Problem1144.candidateScheduleW κ) Filter.atTop Filter.atTop
  t11 :     ∀ {κ : Real},
      LT.lt (0 : Real) κ →
        Filter.Eventually
          (fun (T : Real) =>
            And
              (LE.le (Real.log (HAdd.hAdd (1 : Real) (Real.log T)))
                (HMul.hMul (2 : Real)
                  (Real.log (HAdd.hAdd (1 : Real) (Real.log (Erdos.Problem1144.candidateScheduleWhiteTime κ T))))))
              (And
                (LE.le (Real.log (Real.log T))
                  (HMul.hMul (2 : Real)
                    (Real.log (HAdd.hAdd (1 : Real) (Real.log (Erdos.Problem1144.candidateScheduleWhiteTime κ T))))))
                (LE.le (Real.log (HAdd.hAdd (HMul.hMul (2 : Real) (HPow.hPow (Real.log T) (2 : Nat))) (4 : Real)))
                  (HMul.hMul (3 : Real)
                    (Real.log (HAdd.hAdd (1 : Real) (Real.log (Erdos.Problem1144.candidateScheduleWhiteTime κ T))))))))
          Filter.atTop
  t12 :     ∀ {κ : Real},
      LT.lt (0 : Real) κ → Filter.Tendsto (Erdos.Problem1144.candidateScheduleWhiteTime κ) Filter.atTop Filter.atTop
  t13 :     ∀ {α β κ T : Real},
      LE.le α β →
        LE.le (0 : Real) T →
          LE.le
            (HAdd.hAdd (HMul.hMul α T)
              (HMul.hMul (Nat.cast (Erdos.Problem1144.candidateScheduleN α β κ T))
                (Erdos.Problem1144.candidateScheduleL κ T)))
            (HMul.hMul β T)
  t14 :     ∀ {α β κ : Real},
      LT.lt (0 : Real) κ →
        LT.lt α β →
          Filter.Eventually
            (fun (T : Real) =>
              ∀ (k : Nat),
                LT.lt k (Erdos.Problem1144.candidateScheduleN α β κ T) →
                  ∀ (shift : Real),
                    Membership.mem (Set.Ioc (0 : Real) (HMul.hMul (2 : Real) Real.pi)) shift →
                      have t0 :=
                        HAdd.hAdd
                          (HAdd.hAdd (HMul.hMul α T) (HMul.hMul (Nat.cast k) (Erdos.Problem1144.candidateScheduleL κ T)))
                          shift;
                      have b := HSub.hSub t0 (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T));
                      ∀ (i : Fin (Erdos.Problem1144.candidateScheduleM κ T)),
                        And
                          (Eq (Erdos.Problem1144.candidateSchedulePoint α κ T k (Fin.val i) shift)
                            (HAdd.hAdd
                              (HAdd.hAdd (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
                                (HMul.hMul (Nat.cast (Fin.val i)) (HMul.hMul (2 : Real) Real.pi)))
                              b))
                          (And
                            (Membership.mem (Set.Icc t0 (HAdd.hAdd t0 (Erdos.Problem1144.candidateScheduleD κ T)))
                              (Erdos.Problem1144.candidateSchedulePoint α κ T k (Fin.val i) shift))
                            (And
                              (Membership.mem (Set.Icc (HMul.hMul α T) (HMul.hMul β T))
                                (Erdos.Problem1144.candidateSchedulePoint α κ T k (Fin.val i) shift))
                              (Membership.mem
                                (Set.Icc (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
                                  (HMul.hMul β (Erdos.Problem1144.candidateScheduleWhiteTime κ T)))
                                (HAdd.hAdd (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
                                  (HMul.hMul (Nat.cast (Fin.val i)) (HMul.hMul (2 : Real) Real.pi)))))))
            Filter.atTop
  t15 :     ∀ {κ ρ : Real},
      LT.lt (0 : Real) κ →
        LT.lt (0 : Real) ρ →
          LE.le ρ (1 : Real) →
            Filter.Eventually
              (fun (T : Real) =>
                ∀ (A : Erdos.Problem1144.Omega → Fin (Erdos.Problem1144.candidateScheduleM κ T) → Real) (b : Real)
                  (ω : Erdos.Problem1144.Omega),
                  LE.le
                    (HMul.hMul (2 : Real) (HPow.hPow (Erdos.Problem1144.candidateScheduleWhiteTime κ T) (9 / 10 : Real)))
                    (Nat.cast (Finset.card (Erdos.Problem1144.candidateRetainedIndices A b ρ ω))))
              Filter.atTop
  t16 :     ∀ {κ α β : Real},
      LT.lt (0 : Real) κ →
        LT.lt α β →
          Filter.Eventually
            (fun (T : Real) =>
              ∀ (i : Fin (Erdos.Problem1144.candidateScheduleM κ T)),
                Membership.mem
                  (Set.Icc (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
                    (HMul.hMul β (Erdos.Problem1144.candidateScheduleWhiteTime κ T)))
                  (HAdd.hAdd (HMul.hMul α (Erdos.Problem1144.candidateScheduleWhiteTime κ T))
                    (HMul.hMul (Nat.cast (Fin.val i)) (HMul.hMul (2 : Real) Real.pi))))
            Filter.atTop
  t17 :     ∀ (α κ T : Real) (k : Nat) (shift : Real),
      Eq (Finset.image (DFunLike.coe (Erdos.Problem1144.candidateScheduledFreshPrime α κ T k shift)) Finset.univ)
        (Erdos.Problem1144.candidateScheduledFreshPrimes α κ T k shift)
  t18 :     ∀ (ω : Erdos.Problem1144.Omega) {σ : Real},
      LT.lt (0 : Real) σ →
        ∀ (H : Real),
          Eq (Erdos.Problem1144.candidateSquarefreeSpectralTailVariance ω σ H)
            (MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                (Set.ofPred fun (τ : Real) => LT.lt H (abs τ)))
              fun (τ : Real) =>
              Erdos.Problem1144.candidateLogSpectralDensity (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω) σ
                (HDiv.hDiv (1 : Real) σ) τ)
  t19 :     ∀ (ω : Erdos.Problem1144.Omega) {σ : Real},
      LE.le (0 : Real) σ → ∀ (H : Real), LE.le (0 : Real) (Erdos.Problem1144.candidateSquarefreeSpectralTailVariance ω σ H)
  t20 :     ∀ (ω : Erdos.Problem1144.Omega) (N : Nat) (t : Real),
      Eq (Erdos.Problem1144.GSquarefree ω (Min.min N (Nat.floor (Real.exp t))))
        (Finset.sum (Finset.Icc (1 : Nat) N) fun (n : Nat) =>
          ite (LE.le (Real.log (Nat.cast n)) t) (Erdos.Problem1144.gSquarefree ω n) (0 : Real))
  t21 :     ∀ {σ : Real},
      LT.lt (0 : Real) σ →
        Filter.Eventually
          (fun (ω : Erdos.Problem1144.Omega) =>
            ∀ (τ : Real),
              Eq
                (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                  (fun (t : Real) =>
                    Complex.ofReal
                      (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t)) (Erdos.Problem1144.harperCandidateLogProcess ω t)))
                  (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi)))
                (HMul.hMul
                  (riemannZeta
                    (HAdd.hAdd (Complex.ofReal (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) σ)))
                      (HMul.hMul (Complex.ofReal (HMul.hMul (2 : Real) τ)) Complex.I)))
                  (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                    (fun (t : Real) =>
                      Complex.ofReal
                        (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t))
                          (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω t)))
                    (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi)))))
          (MeasureTheory.ae Erdos.Problem1144.mu)
  t22 :     ∀ (σ τ t : Real),
      Eq
        (HMul.hMul
          (Subtype.val (DFunLike.coe Real.fourierChar (Neg.neg (HMul.hMul t (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi))))))
          (Complex.ofReal (HDiv.hDiv (Real.exp (HMul.hMul (Neg.neg σ) t)) (Real.exp (HDiv.hDiv t (2 : Real))))))
        (Complex.exp
          (HMul.hMul
            (Neg.neg (HAdd.hAdd (Complex.ofReal (HAdd.hAdd σ (1 / 2 : Real))) (HMul.hMul (Complex.ofReal τ) Complex.I)))
            (Complex.ofReal t)))
  t23 :     ∀ {a b h s : Real} {n m k i : Nat},
      LE.le (0 : Real) h →
        LE.le (HAdd.hAdd a (HMul.hMul (Nat.cast n) (HMul.hMul (Nat.cast m) h))) b →
          LT.lt k n →
            LT.lt i m →
              Membership.mem (Set.Ioc (0 : Real) h) s →
                Membership.mem (Set.Ioc a b)
                  (HAdd.hAdd
                    (HAdd.hAdd (HAdd.hAdd a (HMul.hMul (Nat.cast k) (HMul.hMul (Nat.cast m) h))) (HMul.hMul (Nat.cast i) h))
                    s)
  t24 :     ∀ {s : Complex},
      LT.lt (0 : Real) (Complex.re s) →
        ∀ (n : Nat),
          MeasureTheory.Integrable (Erdos.Problem1144.candidateComplexLaplaceAtom s n) MeasureTheory.MeasureSpace.volume
  t25 :     ∀ (s : Finset Nat) (c : Nat → Complex),
      MeasureTheory.Integrable
        (fun (ω : Erdos.Problem1144.Omega) =>
          HPow.hPow
            (Norm.norm (Finset.sum s fun (n : Nat) => HMul.hMul (c n) (Complex.ofReal (Erdos.Problem1144.gSquarefree ω n))))
            (2 : Nat))
        Erdos.Problem1144.mu
  t26 :     ∀ {s : Complex},
      LT.lt (0 : Real) (Complex.re s) →
        ∀ (n : Nat),
          Eq
            (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (t : Real) =>
              Erdos.Problem1144.candidateComplexLaplaceAtom s n t)
            (HDiv.hDiv (Complex.exp (HMul.hMul (Neg.neg s) (Complex.ofReal (Real.log (Nat.cast n))))) s)
  t27 :     ∀ (s : Finset Nat) (c : Nat → Complex),
      (∀ (n : Nat), Membership.mem s n → LT.lt (0 : Nat) n) →
        LE.le
          (MeasureTheory.integral Erdos.Problem1144.mu fun (ω : Erdos.Problem1144.Omega) =>
            HPow.hPow
              (Norm.norm
                (Finset.sum s fun (n : Nat) => HMul.hMul (c n) (Complex.ofReal (Erdos.Problem1144.gSquarefree ω n))))
              (2 : Nat))
          (Finset.sum s fun (n : Nat) => HPow.hPow (Norm.norm (c n)) (2 : Nat))
  t28 :     ∀ {H : Real},
      LT.lt (0 : Real) H →
        And
          (MeasureTheory.IntegrableOn (fun (τ : Real) => HDiv.hDiv (1 : Real) (HPow.hPow τ (2 : Nat)))
            (Set.ofPred fun (τ : Real) => LT.lt H (abs τ)) MeasureTheory.MeasureSpace.volume)
          (Eq
            (MeasureTheory.integral
              (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                (Set.ofPred fun (τ : Real) => LT.lt H (abs τ)))
              fun (τ : Real) => HDiv.hDiv (1 : Real) (HPow.hPow τ (2 : Nat)))
            (HDiv.hDiv (2 : Real) H))
  t29 :     ∀ {f : Real → Complex},
      MeasureTheory.Integrable f MeasureTheory.MeasureSpace.volume →
        MeasureTheory.MemLp f (2 : ENNReal) MeasureTheory.MeasureSpace.volume →
          Eq
            (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (ξ : Real) =>
              HPow.hPow (Norm.norm (FourierTransform.fourier f ξ)) (2 : Nat))
            (MeasureTheory.integral MeasureTheory.MeasureSpace.volume fun (t : Real) =>
              HPow.hPow (Norm.norm (f t)) (2 : Nat))
  t30 :     ∀ (ω : Erdos.Problem1144.Omega) (N : Nat) {σ : Real},
      LT.lt (0 : Real) σ →
        ∀ (τ : Real),
          Eq
            (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
              (fun (t : Real) =>
                Complex.ofReal
                  (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t)) (Erdos.Problem1144.candidateSquarefreeLogApprox ω N t)))
              (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi)))
            (Finset.sum (Finset.Icc (1 : Nat) N) fun (n : Nat) =>
              HMul.hMul
                (HDiv.hDiv
                  (Complex.exp
                    (HMul.hMul
                      (Neg.neg
                        (HAdd.hAdd (Complex.ofReal (HAdd.hAdd σ (1 / 2 : Real))) (HMul.hMul (Complex.ofReal τ) Complex.I)))
                      (Complex.ofReal (Real.log (Nat.cast n)))))
                  (HAdd.hAdd (Complex.ofReal (HAdd.hAdd σ (1 / 2 : Real))) (HMul.hMul (Complex.ofReal τ) Complex.I)))
                (Complex.ofReal (Erdos.Problem1144.gSquarefree ω n)))
  t31 :     ∀ (σ τ : Real) {n : Nat},
      LT.lt (0 : Nat) n →
        Eq
          (HPow.hPow
            (Norm.norm
              (HDiv.hDiv
                (Complex.exp
                  (HMul.hMul
                    (Neg.neg
                      (HAdd.hAdd (Complex.ofReal (HAdd.hAdd σ (1 / 2 : Real))) (HMul.hMul (Complex.ofReal τ) Complex.I)))
                    (Complex.ofReal (Real.log (Nat.cast n)))))
                (HAdd.hAdd (Complex.ofReal (HAdd.hAdd σ (1 / 2 : Real))) (HMul.hMul (Complex.ofReal τ) Complex.I))))
            (2 : Nat))
          (HDiv.hDiv (HPow.hPow (Nat.cast n) (Neg.neg (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) σ))))
            (HAdd.hAdd (HPow.hPow (HAdd.hAdd σ (1 / 2 : Real)) (2 : Nat)) (HPow.hPow τ (2 : Nat))))
  t32 :     ∀ {σ : Real},
      LT.lt (0 : Real) σ →
        LE.le (tsum fun (n : Nat) => HPow.hPow (Nat.cast n) (Neg.neg (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) σ))))
          (HAdd.hAdd (1 : Real) (HDiv.hDiv (1 : Real) (HMul.hMul (2 : Real) σ)))
  t33 :     ∀ {σ : Real},
      LT.lt (0 : Real) σ →
        ∀ (τ : Real),
          And
            (MeasureTheory.Integrable
              (fun (ω : Erdos.Problem1144.Omega) =>
                HPow.hPow
                  (Norm.norm
                    (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                      (fun (t : Real) =>
                        Complex.ofReal
                          (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t))
                            (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω t)))
                      (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi))))
                  (2 : Nat))
              Erdos.Problem1144.mu)
            (LE.le
              (MeasureTheory.integral Erdos.Problem1144.mu fun (ω : Erdos.Problem1144.Omega) =>
                HPow.hPow
                  (Norm.norm
                    (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                      (fun (t : Real) =>
                        Complex.ofReal
                          (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t))
                            (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω t)))
                      (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi))))
                  (2 : Nat))
              (HDiv.hDiv
                (tsum fun (n : Nat) => HPow.hPow (Nat.cast n) (Neg.neg (HAdd.hAdd (1 : Real) (HMul.hMul (2 : Real) σ))))
                (HAdd.hAdd (HPow.hPow (HAdd.hAdd σ (1 / 2 : Real)) (2 : Nat)) (HPow.hPow τ (2 : Nat)))))
  t34 :     ∀ {σ : Real},
      LT.lt (0 : Real) σ →
        ∀ (τ : Real),
          Filter.Tendsto
            (fun (N : Nat) =>
              MeasureTheory.integral Erdos.Problem1144.mu fun (ω : Erdos.Problem1144.Omega) =>
                Norm.norm
                  (HSub.hSub
                    (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                      (fun (t : Real) =>
                        Complex.ofReal
                          (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t))
                            (Erdos.Problem1144.candidateSquarefreeLogApprox ω N t)))
                      (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi)))
                    (Fourier.fourierIntegral Real.fourierChar MeasureTheory.MeasureSpace.volume
                      (fun (t : Real) =>
                        Complex.ofReal
                          (HMul.hMul (Real.exp (HMul.hMul (Neg.neg σ) t))
                            (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω t)))
                      (HDiv.hDiv τ (HMul.hMul (2 : Real) Real.pi)))))
            Filter.atTop (nhds (0 : Real))
  t35 :     ∀ {n : Nat} (P Q : MeasureTheory.Measure (Fin n → Real)) [MeasureTheory.IsFiniteMeasure P]
      [MeasureTheory.IsFiniteMeasure Q] (C : Real),
      LE.le (0 : Real) C →
        ∀ {delta R lower upper : Fin n → Real},
          (∀ (i : Fin n), LT.lt (0 : Real) (delta i)) →
            (∀ (z : Fin n → Int),
                Membership.mem
                    (Erdos.Problem520.harperBarrierBoxLatticeSlice delta R
                      (fun (k : Fin n) => HAdd.hAdd (lower k) (Erdos.Problem520.harperCumulativeCellWidth delta k))
                      fun (k : Fin n) => HSub.hSub (upper k) (Erdos.Problem520.harperCumulativeCellWidth delta k))
                    z →
                  LE.le (HMul.hMul C (MeasureTheory.Measure.real Q (Erdos.Problem520.harperLatticeIocCell delta z)))
                    (MeasureTheory.Measure.real P (Erdos.Problem520.harperLatticeIocCell delta z))) →
              LE.le
                (HMul.hMul C
                  (MeasureTheory.Measure.real Q
                    (Inter.inter
                      (Erdos.Problem520.harperPartialSumBarrierSet
                        (fun (k : Fin n) => HAdd.hAdd (lower k) (Erdos.Problem520.harperCumulativeCellWidth delta k))
                        fun (k : Fin n) => HSub.hSub (upper k) (Erdos.Problem520.harperCumulativeCellWidth delta k))
                      (Erdos.Problem520.harperCoordinateBox R))))
                (MeasureTheory.Measure.real P (Erdos.Problem520.harperPartialSumBarrierSet lower upper))
  t36 :     ∀ {n : Nat} (lower upper epsilon : Fin n → Real),
      (∀ (i : Fin n), LE.le (0 : Real) (epsilon i)) →
        LE.le (Finset.sum Finset.univ fun (i : Fin n) => epsilon i) (1 : Real) →
          LE.le
            (Erdos.Problem1144.harperPairPathCoordinateNeighborhood
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet lower upper) epsilon)
            (Erdos.Problem1144.harperPairedRelaxedPartialSumBarrierSet lower upper)
  t37 :     ∀ (u v L : Real),
      Eq (HMul.hMul (Real.cos (HMul.hMul u L)) (Real.cos (HMul.hMul v L)))
        (HMul.hMul (1 / 2 : Real)
          (HAdd.hAdd (Real.cos (HMul.hMul (HSub.hSub u v) L)) (Real.cos (HMul.hMul (HAdd.hAdd u v) L))))
  t38 :     ∀ (y start r n : Nat),
      LE.le r n →
        Disjoint
          (Union.union (Erdos.Problem1144.harperScheduledPrimePrefix y start)
            (Erdos.Problem520.harperScheduledPrimeRangeFrom y (HAdd.hAdd start r) (HSub.hSub n r)))
          (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start n))
  t39 :     ∀ {α β κ ρ p0 : Real},
      LT.lt (1 : Real) α →
        LT.lt α β →
          LT.lt β (4 / 3 : Real) →
            LT.lt (0 : Real) κ →
              LT.lt ρ (1 : Real) →
                LT.lt (0 : Real) p0 →
                  Erdos.Problem1144.CandidateScheduledGaussianRobustCrossingStatement α β κ ρ p0 →
                    Erdos.Problem1144.Erdos1144
  t40 :     Filter.Eventually
      (fun (j : Nat) =>
        ∀ (lambda a b : Real),
          LE.le (abs lambda) (3 / 8 : Real) →
            LE.le (HAdd.hAdd (HAdd.hAdd (abs a) (abs b)) (3 : Real))
                (HMul.hMul (1 / 16 : Real) (Real.sqrt (Nat.cast (HPow.hPow (2 : Nat) j)))) →
              LE.le (HDiv.hDiv (2 : Real) (Real.sqrt (Erdos.Problem520.harperScheduledStrongComparisonFrequency j)))
                (HMul.hMul (Erdos.Problem520.harperScheduledRelativeIntervalWidth j)
                  (HMul.hMul
                    (HDiv.hDiv (HPow.hPow (Erdos.Problem520.harperScheduledRelativeIntervalWidth j) (2 : Nat)) (64 : Real))
                    (Real.exp
                      (HMul.hMul (-2 : Real)
                        (HAdd.hAdd (HPow.hPow (HAdd.hAdd (abs a) (1 : Real)) (2 : Nat))
                          (HPow.hPow
                            (HAdd.hAdd
                              (abs
                                (HAdd.hAdd (HSub.hSub b (HMul.hMul lambda a))
                                  (HDiv.hDiv (Erdos.Problem520.harperScheduledRelativeIntervalWidth j) (4 : Real))))
                              (1 : Real))
                            (2 : Nat))))))))
      Filter.atTop
  t41 :     Filter.Eventually
      (fun (j : Nat) =>
        LE.le
          (HMul.hMul
            (HMul.hMul
              (HMul.hMul (HPow.hPow (Inv.inv (HMul.hMul (2 : Real) Real.pi)) (2 : Nat))
                (HPow.hPow
                  (abs
                    (HAdd.hAdd (Erdos.Problem520.harperScheduledRelativeIntervalWidth j)
                      (HMul.hMul (2 : Real)
                        (HDiv.hDiv (Real.sqrt (Erdos.Problem520.harperScheduledStrongComparisonFrequency j))
                          (HDiv.hDiv (Erdos.Problem520.harperScheduledStrongComparisonFrequency j) (2 : Real))))))
                  (2 : Nat)))
              (Inv.inv (Real.sqrt (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))))
            (HAdd.hAdd
              (HMul.hMul (512 : Real)
                (HPow.hPow (HDiv.hDiv (Erdos.Problem520.harperScheduledStrongComparisonFrequency j) (2 : Real)) (5 : Nat)))
              (HMul.hMul (128 : Real)
                (HPow.hPow (HDiv.hDiv (Erdos.Problem520.harperScheduledStrongComparisonFrequency j) (2 : Real))
                  (6 : Nat)))))
          (HDiv.hDiv (2 : Real) (Real.sqrt (Erdos.Problem520.harperScheduledStrongComparisonFrequency j))))
      Filter.atTop
  t42 :     ∀ {c C : Real},
      LT.lt (0 : Real) c →
        LE.le (0 : Real) C →
          Filter.Eventually
            (fun (j : Nat) =>
              LE.le (Erdos.Problem520.harperScheduledThetaEnvelope c C j)
                (HMul.hMul (HAdd.hAdd C (1 : Real)) (HPow.hPow (1 / 2 : Real) j)))
            Filter.atTop
  t43 :     Exists fun (C : Real) =>
      And (LT.lt (0 : Real) C)
        (∀ (κ : Real),
          LT.lt (0 : Real) κ →
            Filter.Eventually
              (fun (T : Real) =>
                ∀ (s : Finset Nat) (η : (Subtype fun (x : Nat) => Membership.mem s x) → Bool),
                  Filter.Eventually
                    (fun (ω : Erdos.Problem1144.Omega) =>
                      ∀ (m : Nat) (u : Fin m → Real),
                        Matrix.PosSemidef
                          (HSub.hSub
                            (Erdos.Problem1144.candidateStationaryCovariance (Erdos.Problem1144.harperCandidateLogProcess ω)
                              u (HDiv.hDiv (HMul.hMul κ (Real.log (Real.log T))) T) T)
                            (HSMul.hSMul
                              (HDiv.hDiv (1 : Real)
                                (HMul.hMul (HMul.hMul κ (Real.log (Real.log T)))
                                  (HPow.hPow
                                    (HMul.hMul C
                                      (HPow.hPow
                                        (Real.log
                                          (HAdd.hAdd (HMul.hMul (2 : Real) (HPow.hPow (Real.log T) (2 : Nat))) (4 : Real)))
                                        (7 : Nat)))
                                    (2 : Nat))))
                              (Erdos.Problem1144.candidateSpectralCovariance
                                (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                                  (Set.ofPred fun (τ : Real) => LE.le (abs τ) (HPow.hPow (Real.log T) (2 : Nat))))
                                u
                                (Erdos.Problem1144.candidateLogSpectralDensity
                                  (Erdos.Problem1144.harperCandidateSquarefreeLogProcess ω)
                                  (HDiv.hDiv (HMul.hMul κ (Real.log (Real.log T))) T)
                                  (HDiv.hDiv T (HMul.hMul κ (Real.log (Real.log T)))))))))
                    (MeasureTheory.ae (Erdos.Problem1144.candidateCylinderLaw s η)))
              Filter.atTop)
  t44 :     Exists fun (D : Real) =>
      And (GT.gt D (0 : Real))
        (Exists fun (J : Nat) =>
          ∀ (j : Nat),
            LE.le J j →
              ∀ (y : Nat) (t s : Real),
                LE.le (Erdos.Problem1144.harperSubsetCorrelation y (Erdos.Problem520.harperScheduledPrimeBlock y j) t s) D)
  t45 :     Exists fun (J : Nat) =>
      ∀ (j : Nat),
        LE.le J j →
          ∀ (y : Nat),
            LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
              ∀ (t : Real),
                Membership.mem Erdos.Problem1144.harperLowerVerticalBand t →
                  ∀ (s : Real),
                    Membership.mem Erdos.Problem1144.harperLowerVerticalBand s →
                      ∀ (u : Real),
                        Membership.mem Erdos.Problem1144.harperLowerVerticalBand u →
                          And
                            (LT.lt (1 / 3 : Real)
                              (Erdos.Problem1144.harperTwoHeightBlockCoordinateCovariance y
                                (Erdos.Problem520.harperScheduledPrimeBlock y j) t s u u))
                            (LT.lt
                              (Erdos.Problem1144.harperTwoHeightBlockCoordinateCovariance y
                                (Erdos.Problem520.harperScheduledPrimeBlock y j) t s u u)
                              (3 / 8 : Real))
  t46 :     ∀ {n : Nat} (A : Set (Fin n → Prod Real Real)) (delta h R : Fin n → Real)
      (phi : Fin n → Prod UnitAddCircle UnitAddCircle),
      (∀ (i : Fin n), LT.lt (0 : Real) (Erdos.Problem1144.harperShiftedLatticePeriod (delta i) (h i))) →
        (∀ (omega : Fin n → Prod Real Real),
            Membership.mem A omega →
              ∀ (i : Fin n),
                And (Membership.mem (Set.Icc (Neg.neg (R i)) (R i)) (Prod.fst (omega i)))
                  (Membership.mem (Set.Icc (Neg.neg (R i)) (R i)) (Prod.snd (omega i)))) →
          Exists fun (active : Finset (Fin n → Prod Int Int)) =>
            And
              (LE.le (Inter.inter A (Erdos.Problem1144.harperShiftedPairPathCoreSet delta h phi))
                (Set.iUnion fun (z : Fin n → Prod Int Int) =>
                  Set.iUnion fun (h_1 : Membership.mem active z) =>
                    Erdos.Problem1144.harperShiftedPairPathCoreCell delta h phi z))
              (∀ (z : Fin n → Prod Int Int),
                Membership.mem active z →
                  Set.Nonempty (Inter.inter A (Erdos.Problem1144.harperShiftedPairPathCoreCell delta h phi z)))
  t47 :     ∀ (V : Real), Exists fun (gap : Nat) => LE.le (HMul.hMul (20 : Real) V) (HPow.hPow (2 : Real) gap)
  t48 :     Exists fun (J : Nat) =>
      ∀ (d j y : Nat),
        LE.le (HAdd.hAdd J d) j →
          LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
            ∀ (a t : Real),
              LE.le (0 : Real) a →
                (∀ (p : Erdos.Problem520.HarperPrimeIndex y),
                    Membership.mem (Erdos.Problem520.harperScheduledPrimeBlock y j) p →
                      LE.le (4 / 5 : Real) (HPow.hPow (Nat.cast (Subtype.val p)) (Neg.neg a))) →
                  LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd d (1 : Nat))) (abs t) →
                    LE.le (abs t) (HPow.hPow (1 / 2 : Real) d) →
                      And
                        (LT.lt (1 / 4 : Real)
                          (Erdos.Problem1144.harperRankinLinearBlockVariance y
                            (Erdos.Problem520.harperScheduledPrimeBlock y j) a t t))
                        (LT.lt
                          (Erdos.Problem1144.harperRankinLinearBlockVariance y
                            (Erdos.Problem520.harperScheduledPrimeBlock y j) a t t)
                          (3 / 8 : Real))
  t49 :     ∀ (V : Real), Exists fun (gap : Nat) => LE.le (HMul.hMul (80 : Real) V) (HPow.hPow (2 : Real) gap)
  t50 :     Exists fun (D : Real) =>
      And (GT.gt D (0 : Real))
        (Exists fun (J : Nat) =>
          ∀ (q start r n y : Nat),
            LE.le J start →
              LE.le r n →
                LE.le (HAdd.hAdd J (HAdd.hAdd q (1 : Nat))) (HAdd.hAdd start r) →
                  LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                    LT.lt y (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd (HAdd.hAdd start n) (1 : Nat))) →
                      ∀ (t : Real),
                        Membership.mem Erdos.Problem1144.harperLowerVerticalBand t →
                          ∀ (s : Real),
                            Membership.mem Erdos.Problem1144.harperLowerVerticalBand s →
                              LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd q (1 : Nat))) (abs (HSub.hSub t s)) →
                                LE.le
                                  (Erdos.Problem1144.harperSubsetCorrelation y
                                    (Compl.compl (Erdos.Problem520.harperScheduledPrimeRangeFrom y start r)) t s)
                                  (HMul.hMul D (HPow.hPow (4 : Real) start)))
  t51 :     Exists fun (D : Real) =>
      And (GT.gt D (0 : Real))
        (Exists fun (J₀ : Nat) =>
          ∀ (start y : Nat),
            LE.le J₀ start →
              LE.le (Erdos.Problem520.harperBlockEndpoint start) y →
                ∀ (t : Real),
                  Membership.mem Erdos.Problem1144.harperLowerVerticalBand t →
                    ∀ (s : Real),
                      Membership.mem Erdos.Problem1144.harperLowerVerticalBand s →
                        LE.le
                          (Erdos.Problem1144.harperSubsetCorrelation y
                            (Erdos.Problem1144.harperScheduledPrimePrefix y start) t s)
                          (HMul.hMul D (HPow.hPow (4 : Real) start)))
  t52 :     Exists fun (B : Real) =>
      And (GT.gt B (0 : Real))
        (Exists fun (J : Nat) =>
          ∀ (start n y : Nat),
            LE.le (HAdd.hAdd J (1 : Nat)) start →
              LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                ∀ (t : Real),
                  Membership.mem Erdos.Problem1144.harperLowerVerticalBand t →
                    ∀ (s : Real),
                      Membership.mem Erdos.Problem1144.harperLowerVerticalBand s →
                        LE.le
                          (Erdos.Problem1144.harperSubsetCorrelation y
                            (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) t s)
                          (HMul.hMul B (HPow.hPow (4 : Real) n)))
  t53 :     Exists fun (J : Nat) =>
      ∀ (start n y : Nat),
        LE.le J start →
          LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
            ∀ (t : Real) (k : Fin n),
              LE.le
                (abs
                  (HSub.hSub (Erdos.Problem520.harperScheduledVerticalCumulativeDrift y start n t k)
                    (Erdos.Problem520.harperLogMainBlockMean y
                      (Erdos.Problem520.harperScheduledPrimeRangeFrom y start (HAdd.hAdd (Fin.val k) (1 : Nat))) t t)))
                (9 / 64 : Real)
  t54 :     Erdos.Problem1144.HarperRankinShiftedHalfMomentLowerStatement →
      Exists fun (delta : Real) =>
        And (LT.lt (0 : Real) delta)
          (Exists fun (c : Real) =>
            And (LT.lt (0 : Real) c)
              (Exists fun (Y : Nat) =>
                ∀ (y : Nat),
                  LE.le Y y →
                    LE.le delta
                      (MeasureTheory.Measure.real Erdos.Problem520.μ
                        (Erdos.Problem1144.halfMomentLargeEvent
                          (Erdos.Problem1144.harperSquarefreeCoefficientNormalizedEnergy y)
                          (HMul.hMul c (HPow.hPow (Erdos.Problem1144.harperInitialCriticalScale y) (1 / 2 : Real)))))))
  t55 :     ∀ {n : Nat} (mu : MeasureTheory.Measure (Fin n → Prod Real Real)) [MeasureTheory.IsProbabilityMeasure mu]
      {A : Set (Fin n → Prod Real Real)},
      MeasurableSet A →
        ∀ (delta h : Fin n → Real),
          (∀ (i : Fin n), LE.le (0 : Real) (delta i)) →
            (∀ (i : Fin n), LE.le (0 : Real) (h i)) →
              (∀ (i : Fin n), LT.lt (0 : Real) (Erdos.Problem1144.harperShiftedLatticePeriod (delta i) (h i))) →
                Exists fun (phi : Fin n → Prod UnitAddCircle UnitAddCircle) =>
                  LE.le
                    (HMul.hMul
                      (Finset.prod Finset.univ fun (p : Prod (Fin n) Bool) =>
                        HDiv.hDiv (delta (Prod.fst p))
                          (Erdos.Problem1144.harperShiftedLatticePeriod (delta (Prod.fst p)) (h (Prod.fst p))))
                      (MeasureTheory.Measure.real mu A))
                    (MeasureTheory.Measure.real mu
                      (Inter.inter A (Erdos.Problem1144.harperShiftedPairPathCoreSet delta h phi)))
  t56 :     ∀ (n : Nat),
      LT.lt (0 : Nat) n →
        ∀ (variance : Fin n → NNReal),
          (∀ (i : Fin n), LE.le (1 / 4 : NNReal) (variance i)) →
            (∀ (i : Fin n), LE.le (variance i) (1 / 2 : NNReal)) →
              LE.le
                (HDiv.hDiv (Real.exp (HSub.hSub (-2 : Real) Erdos.Problem1144.harper1144GaussianLogFenceCertificateBudget))
                  (HMul.hMul (4 : Real) (Real.sqrt (Nat.cast n))))
                (MeasureTheory.Measure.real
                  (MeasureTheory.Measure.pi fun (i : Fin n) => ProbabilityTheory.gaussianReal (0 : Real) (variance i))
                  (Erdos.Problem1144.harper1144GaussianLogBallotCoreEvent n))
  t57 :     ∀ {v : NNReal},
      Ne v (0 : NNReal) →
        Eq (MeasureTheory.Measure.real (ProbabilityTheory.gaussianReal (0 : Real) v) (Set.Ioi (0 : Real))) (1 / 2 : Real)
  t58 :     ∀ (n : Nat) (x : Real) (omega : Fin n → Real),
      Iff (Erdos.Problem520.gaussianWalkSurvives n x omega)
        (∀ (k : Fin n), LE.le (Erdos.Problem520.harperPathPartialSum omega k) x)
  t59 :     ∀ {m q : Nat} (x : Real) (omega : Fin (HAdd.hAdd m q) → Real),
      Erdos.Problem520.gaussianWalkSurvives (HAdd.hAdd m q) x omega →
        Erdos.Problem520.gaussianWalkSurvives q
          (HSub.hSub x (Finset.sum Finset.univ fun (i : Fin m) => Prod.fst (Erdos.Problem1144.harperFinSplit omega) i))
          (Prod.snd (Erdos.Problem1144.harperFinSplit omega))
  t60 :     ∀ {B y : Nat},
      LE.le (Erdos.Problem520.harperBlockEndpoint B) y →
        LE.le (HDiv.hDiv (Nat.cast B) (2 : Real)) (Erdos.Problem520.logLogNat y)
  t61 :     ∀ {start n : Nat},
      LE.le (30 : Nat) start →
        LE.le (Erdos.Problem1144.harper1144GaussianLogBallotCoreEvent n)
          (Inter.inter (Erdos.Problem1144.harper1144ContractedGaussianLogBallotEvent start n)
            (Erdos.Problem520.harperCoordinateBox (Erdos.Problem520.harperScheduledModerateRadius start n)))
  t62 :     ∀ (y start n : Nat) (t : Real) (eta : Erdos.Problem520.HarperPrimeCube y) (k : Fin n),
      Eq
        (Erdos.Problem520.harperCenteredLinearPrimeBlockSum y
          (Erdos.Problem520.harperScheduledPrimeRangeFrom y start (HAdd.hAdd (Fin.val k) (1 : Nat))) t t eta)
        (Erdos.Problem520.harperPathPartialSum
          (Erdos.Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun (_i : Fin n) => t) eta) k)
  t63 :     ∀ {n q : Nat},
      LE.le (HAdd.hAdd q (2 : Nat)) n →
        LE.le
          (HMul.hMul (HDiv.hDiv (2 / 3 : Real) (HPow.hPow (Nat.cast (HAdd.hAdd q (1 : Nat))) (4 : Nat)))
            (HMul.hMul (HPow.hPow (Nat.cast (HAdd.hAdd q (2 : Nat))) (2 : Nat))
              (Inv.inv (Nat.cast (HSub.hSub n (HAdd.hAdd q (1 : Nat)))))))
          (HMul.hMul (8 : Real) (Erdos.Problem1144.harper1144OverlapShellWeight n q))
  t64 :     ∀ (variance residualVariance : NNReal) (lambda v w : Real),
      Eq
        (Erdos.Problem1144.harperBivariateCharacteristic
          (Erdos.Problem1144.harperGaussianRegressionBlockLaw variance residualVariance lambda) { fst := v, snd := w })
        (Complex.exp
          (Neg.neg
            (Complex.ofReal
              (HDiv.hDiv
                (HAdd.hAdd (HMul.hMul (HPow.hPow (HAdd.hAdd v (HMul.hMul w lambda)) (2 : Nat)) (NNReal.toReal variance))
                  (HMul.hMul (HPow.hPow w (2 : Nat)) (NNReal.toReal residualVariance)))
                (2 : Real)))))
  t65 :     ∀ (mu nu : MeasureTheory.Measure (Prod Real Real)) [MeasureTheory.IsProbabilityMeasure mu]
      [MeasureTheory.IsProbabilityMeasure nu] {T : Real},
      LT.lt (0 : Real) T → Erdos.Problem1144.HarperBivariateFejerRectangleIdentity mu nu T
  t66 :     ∀ (ω : Erdos.Problem1144.Omega) (t : Real),
      Eq (Erdos.Problem1144.harperCandidateLogProcess ω t)
        (HDiv.hDiv (Erdos.Problem1144.S ω (Nat.floor (Real.exp t))) (Real.exp (HDiv.hDiv t (2 : Real))))
  t67 :     ∀ {y start : Nat},
      LE.le (HAdd.hAdd start (5 : Nat)) (Erdos.Problem520.harperAvailableLogScale y) →
        have n := Erdos.Problem520.harperEconomicalPathLength y start (0 : Nat);
        And (LT.lt (0 : Nat) n)
          (And (LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y)
            (LT.lt y (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd (HAdd.hAdd start n) (1 : Nat)))))
  t68 :     ∀ {T r : Real},
      LT.lt (0 : Real) T →
        LE.le (2 : Real) r →
          LE.le
            (MeasureTheory.Measure.real (Erdos.Problem520.harperFejerMeasureScaled T)
              (Set.ofPred fun (x : Real) => LT.lt (HDiv.hDiv r T) (abs x)))
            (HDiv.hDiv (2 : Real) r)
  t69 :     ∀ (variance residualVariance : NNReal) (lambda : Real),
      MeasureTheory.IsProbabilityMeasure
        (Erdos.Problem1144.harperGaussianRegressionBlockLaw variance residualVariance lambda)
  t70 :     ∀ (variance residualVariance : NNReal) (lambda a b delta : Real),
      LE.le (1 / 4 : Real) (NNReal.toReal variance) →
        LE.le (NNReal.toReal variance) (1 / 2 : Real) →
          LE.le (1 / 4 : Real) (NNReal.toReal residualVariance) →
            LE.le (NNReal.toReal residualVariance) (1 / 2 : Real) →
              LE.le (abs lambda) (3 / 8 : Real) →
                LT.lt (0 : Real) delta →
                  LE.le delta (1 : Real) →
                    LE.le
                      (HMul.hMul (HDiv.hDiv (HPow.hPow delta (2 : Nat)) (64 : Real))
                        (Real.exp
                          (HMul.hMul (-2 : Real)
                            (HAdd.hAdd (HPow.hPow (HAdd.hAdd (abs a) (1 : Real)) (2 : Nat))
                              (HPow.hPow
                                (HAdd.hAdd (abs (HAdd.hAdd (HSub.hSub b (HMul.hMul lambda a)) (HDiv.hDiv delta (4 : Real))))
                                  (1 : Real))
                                (2 : Nat))))))
                      (MeasureTheory.Measure.real
                        (Erdos.Problem1144.harperGaussianRegressionBlockLaw variance residualVariance lambda)
                        (SProd.sprod (Set.Ioc a (HAdd.hAdd a delta)) (Set.Ioc b (HAdd.hAdd b delta))))
  t71 :     ∀ {y : Nat}, LE.le (4 : Nat) y → LT.lt (0 : Real) (Erdos.Problem1144.harperInitialCriticalScale y)
  t72 :     ∀ {y : Nat},
      LE.le (4 : Nat) y →
        Eq (HPow.hPow (Erdos.Problem1144.harperInitialCriticalScale y) (2 : Nat))
          (Inv.inv (HAdd.hAdd (1 : Real) (Erdos.Problem520.logLogNat y)))
  t73 :     ∀ (start d m : Nat),
      Eq (Erdos.Problem1144.harperPairedLogBallotPrefixSet start d m)
        (Erdos.Problem1144.harperPairedPartialSumBarrierSet (Erdos.Problem1144.harper1144LogBallotLowerBarrier start d)
          (Erdos.Problem1144.harper1144LogBallotUpperBarrier d))
  t74 :     ∀ {d n : Nat} (lower upper : Fin n → Real),
      (∀ (k : Fin n),
          LE.le (HSub.hSub (HMul.hMul (-64 : Real) (Nat.cast (HAdd.hAdd (HAdd.hAdd d (Fin.val k)) (1 : Nat)))) (2 : Real))
            (lower k)) →
        (∀ (k : Fin n), LE.le (upper k) (HAdd.hAdd (HMul.hMul (64 : Real) (Nat.cast d)) (1 : Real))) →
          LE.le (Erdos.Problem1144.harperPairedRelaxedPartialSumBarrierSet lower upper)
            (Erdos.Problem1144.harperPairedRelaxedSuffixGuardPathEvent d n)
  t75 :     ∀ {start d m : Nat},
      LT.lt (0 : Nat) d →
        ∀ (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
          (Membership.mem
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet
                (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m))
                (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)))
              fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i) →
            ∀ (k : Fin m),
              LE.le
                (Erdos.Problem1144.harperPairedSuffixUpper
                  (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)) u k)
                (HMul.hMul (64 : Real) (Nat.cast d))
  t76 :     ∀ {n : Nat} (omega : Fin n → Real) (k : Fin n),
      Eq (HAdd.hAdd (Fin.val k) (1 : Nat)) n →
        Eq (Erdos.Problem520.harperPathPartialSum omega k) (Finset.sum Finset.univ fun (i : Fin n) => omega i)
  t77 :     ∀ {n : Nat} (omega : Fin n → Real) (k : Fin n),
      Eq (Erdos.Problem520.harperPathPartialSum (Erdos.Problem1144.harperReverseNegate omega) k)
        (Neg.neg (Finset.sum (Finset.Ici (Fin.rev k)) fun (i : Fin n) => omega i))
  t78 :     ∀ (y : Nat), LE.le (Erdos.Problem1144.harperPrimeSquareBudget y) (1 : Real)
  t79 :     ∀ (y : Nat) (S : Finset (Erdos.Problem520.HarperPrimeIndex y)) (a t u : Real),
      MeasureTheory.IsProbabilityMeasure (Erdos.Problem1144.harperRankinCenteredLinearBlockLaw y S a t u)
  t80 :     ∀ (y : Nat) (a t : Real) (omega : Erdos.Problem520.Omega),
      Eq (Erdos.Problem1144.harperRankinCubeDensity y a t (Erdos.Problem520.harperPrimeRestriction y omega))
        (Erdos.Problem1144.harperRankinEulerDensity y a omega t)
  t81 :     ∀ (y : Nat) (a : Real) (omega : Erdos.Problem520.Omega) (t : Real),
      LE.le (0 : Real) (Erdos.Problem1144.harperRankinEulerDensity y a omega t)
  t82 :     ∀ {p : Nat},
      LT.lt (0 : Nat) p →
        Eq (Erdos.Problem1144.harperRankinEulerNormalizer p (0 : Real)) (HAdd.hAdd (1 : Real) (Inv.inv (Nat.cast p)))
  t83 :     ∀ {p : Nat}, LT.lt (0 : Nat) p → ∀ (a : Real), LT.lt (0 : Real) (Erdos.Problem1144.harperRankinEulerRadius p a)
  t84 :     ∀ {p : Nat},
      LT.lt (0 : Nat) p →
        ∀ (a : Real),
          Eq (HPow.hPow (Erdos.Problem1144.harperRankinEulerRadius p a) (2 : Nat))
            (HMul.hMul (Inv.inv (Nat.cast p)) (HPow.hPow (Nat.cast p) (Neg.neg a)))
  t85 :     ∀ (p : Nat), Eq (Erdos.Problem1144.harperRankinEulerRadius p (0 : Real)) (Inv.inv (Real.sqrt (Nat.cast p)))
  t86 :     ∀ (y : Nat) (S : Finset (Erdos.Problem520.HarperPrimeIndex y)) (a t u : Real),
      MeasureTheory.IsProbabilityMeasure (Erdos.Problem1144.harperRankinGaussianBlockLaw y S a t u)
  t87 :     ∀ (y : Nat) (a : Real), LT.lt (0 : Real) (Erdos.Problem1144.harperRankinPrimeEnergyNormalizer y a)
  t88 :     ∀ (y j : Nat) {a : Real},
      LE.le (0 : Real) a →
        ∀ (t u : Real),
          LT.lt (1 / 4 : Real)
              (Erdos.Problem1144.harperRankinLinearBlockVariance y (Erdos.Problem520.harperScheduledPrimeBlock y j) a t u) →
            LE.le
              (Erdos.Problem520.harperCDFDistance
                (Erdos.Problem1144.harperRankinCenteredLinearBlockLaw y (Erdos.Problem520.harperScheduledPrimeBlock y j) a t
                  u)
                (Erdos.Problem1144.harperRankinGaussianBlockLaw y (Erdos.Problem520.harperScheduledPrimeBlock y j) a t u))
              (HDiv.hDiv (130 : Real) (Erdos.Problem520.harperScheduledStrongComparisonFrequency j))
  t89 :     ∀ {V : Real} {gap : Nat},
      LE.le (HMul.hMul (20 : Real) V) (HPow.hPow (2 : Real) gap) →
        ∀ {j y : Nat},
          LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd (HAdd.hAdd j gap) (1 : Nat))) y →
            ∀ (p : Erdos.Problem520.HarperPrimeIndex y),
              Membership.mem (Erdos.Problem520.harperScheduledPrimeBlock y j) p →
                LE.le (4 / 5 : Real)
                  (HPow.hPow (Nat.cast (Subtype.val p))
                    (Neg.neg (HDiv.hDiv (HMul.hMul (4 : Real) V) (Real.log (Nat.cast y)))))
  t90 :     ∀ {V : Real} {gap : Nat},
      LE.le (HMul.hMul (80 : Real) V) (HPow.hPow (2 : Real) gap) →
        ∀ {j y : Nat},
          LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd (HAdd.hAdd j gap) (1 : Nat))) y →
            ∀ (p : Erdos.Problem520.HarperPrimeIndex y),
              Membership.mem (Erdos.Problem520.harperScheduledPrimeBlock y j) p →
                LE.le (19 / 20 : Real)
                  (HPow.hPow (Nat.cast (Subtype.val p))
                    (Neg.neg (HDiv.hDiv (HMul.hMul (4 : Real) V) (Real.log (Nat.cast y)))))
  t91 :     ∀ (p : Nat) (a t : Real), MeasureTheory.IsProbabilityMeasure (Erdos.Problem1144.harperRankinTiltedCoin p a t)
  t92 :     ∀ (y : Nat) (a t : Real), MeasureTheory.IsProbabilityMeasure (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t)
  t93 :     ∀ (y : Nat) (a t : Real) (A : Set (Erdos.Problem520.HarperPrimeCube y)),
      Eq (MeasureTheory.Measure.real (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t) A)
        (MeasureTheory.integral
          (MeasureTheory.Measure.restrict Erdos.Problem520.μ (Set.preimage (Erdos.Problem520.harperPrimeRestriction y) A))
          fun (omega : Erdos.Problem520.Omega) => Erdos.Problem1144.normalizedHarperRankinEulerDensity y a omega t)
  t94 :     ∀ (y start n : Nat) (a t : Real) (A : Set (Fin n → Real)),
      MeasurableSet A →
        Eq
          (MeasureTheory.Measure.real (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t)
            (Set.preimage (Erdos.Problem1144.harperRankinScheduledCenteredBlockVector y start n a t) A))
          (MeasureTheory.Measure.real
            (MeasureTheory.Measure.pi fun (i : Fin n) =>
              Erdos.Problem1144.harperRankinCenteredLinearBlockLaw y
                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) a t t)
            A)
  t95 :     ∀ (y : Nat) (a t : Real) (eta : Erdos.Problem520.HarperPrimeCube y),
      Eq (MeasureTheory.Measure.real (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t) (Singleton.singleton eta))
        (Finset.prod Finset.univ fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
          Erdos.Problem1144.harperRankinTiltedCoinWeight (Subtype.val p) a t (eta p))
  t96 :     ∀ {d n : Nat},
      LT.lt (0 : Nat) n →
        ∀ (variance residualVariance : Fin n → NNReal) (lambda : Fin n → Real) (L : Real),
          LE.le (0 : Real) L →
            (∀ (i : Fin n), LE.le (abs (lambda i)) (HMul.hMul L (HPow.hPow (1 / 2 : Real) (Fin.val i)))) →
              (∀ (i : Fin n), LE.le (1 / 4 : NNReal) (variance i)) →
                (∀ (i : Fin n), LE.le (variance i) (1 / 2 : NNReal)) →
                  (∀ (i : Fin n), LE.le (1 / 4 : NNReal) (residualVariance i)) →
                    (∀ (i : Fin n), LE.le (residualVariance i) (1 / 2 : NNReal)) →
                      LE.le
                        (MeasureTheory.Measure.real
                          (Erdos.Problem1144.harperRegressedGaussianTwoWalkMeasure variance residualVariance lambda)
                          (SProd.sprod (Erdos.Problem1144.harperRelaxedSuffixGuardPathEvent d n)
                            (Erdos.Problem1144.harperRelaxedSuffixGuardPathEvent d n)))
                        (HMul.hMul
                          (HMul.hMul
                            (HMul.hMul (HMul.hMul (4096 : Real) (68 : Real))
                              (HAdd.hAdd (HMul.hMul (536 : Real) L) (68 : Real)))
                            (HPow.hPow (Nat.cast (HAdd.hAdd d (1 : Nat))) (2 : Nat)))
                          (Inv.inv (Nat.cast n)))
  t97 :     ∀ (j : Nat), LT.lt (0 : Real) (Erdos.Problem1144.harperScheduledBivariateExpansionRadius j)
  t98 :     ∀ {c C : Real} {d j : Nat},
      LE.le d j →
        LE.le (Erdos.Problem520.harperScheduledDyadicOscillationEnvelope d c C j)
          (HAdd.hAdd (HMul.hMul (4 : Real) (HPow.hPow (1 / 2 : Real) (HSub.hSub j d)))
            (HMul.hMul (7 : Real) (Erdos.Problem520.harperScheduledThetaEnvelope c C j)))
  t99 :     ∀ {y start r n : Nat},
      LE.le r n →
        LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
          LT.lt y (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd (HAdd.hAdd start n) (1 : Nat))) →
            Eq (Compl.compl (Erdos.Problem520.harperScheduledPrimeRangeFrom y start r))
              (Union.union
                (Union.union (Erdos.Problem1144.harperScheduledPrimePrefix y start)
                  (Erdos.Problem520.harperScheduledPrimeRangeFrom y (HAdd.hAdd start r) (HSub.hSub n r)))
                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start n)))
  t100 :     ∀ (j : Nat),
      LE.le (Erdos.Problem520.harperScheduledSquareEnvelope j) (HMul.hMul (3 / 2 : Real) (HPow.hPow (1 / 2 : Real) j))
  t101 :     ∀ {baseStart : Nat},
      LE.le (31 : Nat) baseStart →
        ∀ (i : Nat),
          LE.le (HAdd.hAdd (HMul.hMul (256 : Real) (Nat.cast (HAdd.hAdd i (1 : Nat)))) (17 : Real))
            (HMul.hMul (1 / 16 : Real) (Real.sqrt (Nat.cast (HPow.hPow (2 : Nat) (HAdd.hAdd baseStart i)))))
  t102 :     ∀ {y : Nat},
      LT.lt (1 : Nat) y →
        ∀ (omega : Erdos.Problem520.Omega),
          LE.le (0 : Real) (Erdos.Problem1144.harperSquarefreeCoefficientNormalizedEnergy y omega)
  t103 :     ∀ (y : Nat) (omega : Erdos.Problem520.Omega),
      LE.le (0 : Real) (Erdos.Problem1144.harperSquarefreeCoefficientPrefixEnergy y omega)
  t104 :     ∀ (y : Nat) (S : Finset (Erdos.Problem520.HarperPrimeIndex y)) (t s : Real),
      LT.lt (0 : Real) (Erdos.Problem1144.harperSubsetCorrelation y S t s)
  t105 :     ∀ (y : Nat) {S T : Finset (Erdos.Problem520.HarperPrimeIndex y)},
      Disjoint S T →
        ∀ (t s : Real),
          Eq (Erdos.Problem1144.harperSubsetCorrelation y (Union.union S T) t s)
            (HMul.hMul (Erdos.Problem1144.harperSubsetCorrelation y S t s)
              (Erdos.Problem1144.harperSubsetCorrelation y T t s))
  t106 :     ∀ {p : Nat},
      Nat.Prime p →
        ∀ (t s : Real),
          Eq (Erdos.Problem1144.harperTwoHeightPrimeCorrelation p t s)
            (HAdd.hAdd (1 : Real)
              (HDiv.hDiv
                (HMul.hMul
                  (HMul.hMul (HMul.hMul (4 : Real) (Real.cos (HMul.hMul t (Real.log (Nat.cast p)))))
                    (Real.cos (HMul.hMul s (Real.log (Nat.cast p)))))
                  (Inv.inv (Nat.cast p)))
                (HPow.hPow (HAdd.hAdd (1 : Real) (Inv.inv (Nat.cast p))) (2 : Nat))))
  t107 :     ∀ {p : Nat}, Nat.Prime p → ∀ (t s : Real), LT.lt (0 : Real) (Erdos.Problem1144.harperTwoHeightPrimeCorrelation p t s)
  t108 :     ∀ (v w : Real) (x : Prod Real Real),
      Eq (DFunLike.coe (Erdos.Problem1144.harperTwoHeightProjection v w) x)
        (HAdd.hAdd (HMul.hMul v (Prod.fst x)) (HMul.hMul w (Prod.snd x)))
  t109 :     ∀ {n : Nat} (A : Set (Fin n → Prod Real Real)) (delta h : Fin n → Real) (phi : Fin n → Prod UnitAddCircle UnitAddCircle)
      (active : Finset (Fin n → Prod Int Int)),
      (∀ (i : Fin n), LE.le (0 : Real) (delta i)) →
        (∀ (i : Fin n), LE.le (0 : Real) (h i)) →
          (∀ (z : Fin n → Prod Int Int),
              Membership.mem active z →
                Set.Nonempty (Inter.inter A (Erdos.Problem1144.harperShiftedPairPathCoreCell delta h phi z))) →
            LE.le
              (Set.iUnion fun (z : Fin n → Prod Int Int) =>
                Set.iUnion fun (h_1 : Membership.mem active z) =>
                  Erdos.Problem1144.harperShiftedPairPathFullCell delta h phi z)
              (Erdos.Problem1144.harperPairPathCoordinateNeighborhood A fun (i : Fin n) =>
                Erdos.Problem1144.harperShiftedLatticePeriod (delta i) (h i))
  t110 :     ∀ {y : Nat} (a : Real),
      LT.lt (1 : Nat) y →
        LE.le (0 : Real) a →
          MeasureTheory.Integrable
            (fun (omega : Erdos.Problem520.Omega) =>
              HPow.hPow (Erdos.Problem1144.harperSquarefreeShiftedNormalizedEnergy y a omega) (1 / 2 : Real))
            Erdos.Problem520.μ
  t111 :     ∀ (q : Nat) (M : Real),
      LE.le (0 : Real) M →
        ∀ (f : Prod Real Real → Real),
          (∀ (ts : Prod Real Real), LE.le (0 : Real) (f ts)) →
            (∀ (ts : Prod Real Real),
                Membership.mem
                    (SProd.sprod Erdos.Problem1144.harperLowerVerticalBand Erdos.Problem1144.harperLowerVerticalBand) ts →
                  Membership.mem (Erdos.Problem1144.harper1144OverlapShell q) ts → LE.le (f ts) M) →
              LE.le
                (MeasureTheory.integral
                  (MeasureTheory.Measure.restrict
                    (MeasureTheory.Measure.prod
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand)
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand))
                    (Erdos.Problem1144.harper1144OverlapShell q))
                  fun (ts : Prod Real Real) => f ts)
                (HMul.hMul M (HMul.hMul (1 / 3 : Real) (Inv.inv (HPow.hPow (2 : Real) q))))
  t112 :     ∀ (q start d m : Nat) (C : Real),
      LE.le (0 : Real) C →
        ∀ (f : Prod Real Real → Real),
          (∀ (ts : Prod Real Real), LE.le (0 : Real) (f ts)) →
            (∀ (ts : Prod Real Real),
                Membership.mem
                    (SProd.sprod Erdos.Problem1144.harperLowerVerticalBand Erdos.Problem1144.harperLowerVerticalBand) ts →
                  Membership.mem (Erdos.Problem1144.harper1144OverlapShell q) ts →
                    LE.le (f ts)
                      (HMul.hMul
                        (HDiv.hDiv
                          (HMul.hMul (HMul.hMul C (HPow.hPow (4 : Real) start))
                            (HPow.hPow (2 : Real) (HAdd.hAdd q (1 : Nat))))
                          (HPow.hPow (Nat.cast (HAdd.hAdd q (1 : Nat))) (4 : Nat)))
                        (HMul.hMul (HPow.hPow (Nat.cast (HAdd.hAdd d (1 : Nat))) (2 : Nat)) (Inv.inv (Nat.cast m))))) →
              LE.le
                (MeasureTheory.integral
                  (MeasureTheory.Measure.restrict
                    (MeasureTheory.Measure.prod
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand)
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand))
                    (Erdos.Problem1144.harper1144OverlapShell q))
                  fun (ts : Prod Real Real) => f ts)
                (HMul.hMul
                  (HDiv.hDiv (HMul.hMul (HDiv.hDiv (HMul.hMul (2 : Real) C) (3 : Real)) (HPow.hPow (4 : Real) start))
                    (HPow.hPow (Nat.cast (HAdd.hAdd q (1 : Nat))) (4 : Nat)))
                  (HMul.hMul (HPow.hPow (Nat.cast (HAdd.hAdd d (1 : Nat))) (2 : Nat)) (Inv.inv (Nat.cast m))))
  t113 :     ∀ (y : Nat) (a t : Real) (g : Erdos.Problem520.HarperPrimeCube y → Real),
      Eq
        (MeasureTheory.integral (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t)
          fun (eta : Erdos.Problem520.HarperPrimeCube y) => g eta)
        (MeasureTheory.integral Erdos.Problem520.μ fun (omega : Erdos.Problem520.Omega) =>
          HMul.hMul (Erdos.Problem1144.normalizedHarperRankinEulerDensity y a omega t)
            (g (Erdos.Problem520.harperPrimeRestriction y omega)))
  t114 :     ∀ (n : Nat),
      LT.lt (0 : Nat) n →
        ∀ (f : Prod Real Real → Real) (C : Real),
          LE.le (0 : Real) C →
            (∀ (ts : Prod Real Real), LE.le (0 : Real) (f ts)) →
              (∀ (ts : Prod Real Real),
                  Membership.mem Erdos.Problem1144.harperLowerVerticalBand (Prod.fst ts) →
                    Membership.mem Erdos.Problem1144.harperLowerVerticalBand (Prod.snd ts) →
                      LE.le (f ts) (HMul.hMul (HMul.hMul C (HPow.hPow (2 : Real) n)) (Inv.inv (Nat.cast n)))) →
                LE.le
                  (MeasureTheory.integral
                    (MeasureTheory.Measure.restrict
                      (MeasureTheory.Measure.prod
                        (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                          Erdos.Problem1144.harperLowerVerticalBand)
                        (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                          Erdos.Problem1144.harperLowerVerticalBand))
                      (Erdos.Problem1144.harperTerminalNearDiagonalStrip n))
                    fun (ts : Prod Real Real) => f ts)
                  (HMul.hMul (HDiv.hDiv C (3 : Real)) (Inv.inv (Nat.cast n)))
  t115 :     ∀ (n : Nat) (f : Prod Real Real → Real),
      MeasureTheory.Integrable f
          (MeasureTheory.Measure.prod
            (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume Erdos.Problem1144.harperLowerVerticalBand)
            (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume Erdos.Problem1144.harperLowerVerticalBand)) →
        (∀ (ts : Prod Real Real), LE.le (0 : Real) (f ts)) →
          LE.le
            (MeasureTheory.integral
              (MeasureTheory.Measure.prod
                (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume Erdos.Problem1144.harperLowerVerticalBand)
                (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                  Erdos.Problem1144.harperLowerVerticalBand))
              fun (ts : Prod Real Real) => f ts)
            (HAdd.hAdd
              (MeasureTheory.integral
                (MeasureTheory.Measure.restrict
                  (MeasureTheory.Measure.prod
                    (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                      Erdos.Problem1144.harperLowerVerticalBand)
                    (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                      Erdos.Problem1144.harperLowerVerticalBand))
                  (Erdos.Problem1144.harperTerminalNearDiagonalStrip n))
                fun (ts : Prod Real Real) => f ts)
              (Finset.sum (Finset.range n) fun (r : Nat) =>
                MeasureTheory.integral
                  (MeasureTheory.Measure.restrict
                    (MeasureTheory.Measure.prod
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand)
                      (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume
                        Erdos.Problem1144.harperLowerVerticalBand))
                    (Erdos.Problem1144.harper1144OverlapShell r))
                  fun (ts : Prod Real Real) => f ts))
  t116 :     ∀ (y : Nat) (a t : Real) (g : Erdos.Problem520.HarperPrimeIndex y → Bool → Real),
      Eq
        (MeasureTheory.integral (Erdos.Problem1144.harperRankinTiltedCubeLaw y a t)
          fun (eta : Erdos.Problem520.HarperPrimeCube y) =>
          Finset.prod Finset.univ fun (p : Erdos.Problem520.HarperPrimeIndex y) => g p (eta p))
        (Finset.prod Finset.univ fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
          MeasureTheory.integral (Erdos.Problem1144.harperRankinTiltedCoin (Subtype.val p) a t) fun (b : Bool) => g p b)
  t117 :     ∀ {start n : Nat},
      LE.le (6 : Nat) start →
        ∀ {P Q : Real},
          LE.le (0 : Real) P →
            LE.le (0 : Real) Q →
              LE.le
                  (HMul.hMul
                    (HMul.hMul
                      (Finset.prod Finset.univ fun (i : Fin n) =>
                        HPow.hPow
                          (HSub.hSub (1 : Real)
                            (HDiv.hDiv (2 : Real)
                              (Real.sqrt
                                (Erdos.Problem520.harperScheduledStrongComparisonFrequency (HAdd.hAdd start (Fin.val i))))))
                          (2 : Nat))
                      (Finset.prod Finset.univ fun (p : Prod (Fin n) Bool) =>
                        HDiv.hDiv
                          (Erdos.Problem520.harperScheduledRelativeIntervalWidth (HAdd.hAdd start (Fin.val (Prod.fst p))))
                          (Erdos.Problem1144.harperShiftedLatticePeriod
                            (Erdos.Problem520.harperScheduledRelativeIntervalWidth (HAdd.hAdd start (Fin.val (Prod.fst p))))
                            (Erdos.Problem1144.harperScheduledBivariateExpansionRadius
                              (HAdd.hAdd start (Fin.val (Prod.fst p)))))))
                    P)
                  (HMul.hMul
                    (Finset.prod Finset.univ fun (i : Fin n) =>
                      HAdd.hAdd (1 : Real)
                        (HMul.hMul (2 : Real)
                          (Erdos.Problem520.harperScheduledRelativeIntervalWidth (HAdd.hAdd start (Fin.val i)))))
                    Q) →
                LE.le P (HMul.hMul (HMul.hMul (4 : Real) (Real.exp (4 : Real))) Q)
  t118 :     ∀ {n : Nat} (variance residualVariance : Fin n → NNReal) (lambda : Fin n → Real),
      Eq
        (MeasureTheory.Measure.map (DFunLike.coe (Erdos.Problem1144.harperPairPathZipCLM n))
          (Erdos.Problem1144.harperRegressedGaussianTwoWalkMeasure variance residualVariance lambda))
        (MeasureTheory.Measure.pi fun (i : Fin n) =>
          Erdos.Problem1144.harperGaussianRegressionBlockLaw (variance i) (residualVariance i) (lambda i))
  t119 :     ∀ (n : Nat) (variance : Fin n → NNReal),
      Eq
        (MeasureTheory.Measure.map (fun (omega : Fin n → Real) => Finset.sum Finset.univ fun (i : Fin n) => omega i)
          (MeasureTheory.Measure.pi fun (i : Fin n) => ProbabilityTheory.gaussianReal (0 : Real) (variance i)))
        (ProbabilityTheory.gaussianReal (0 : Real) (List.sum (List.ofFn variance)))
  t120 :     ∀ (n : Nat) {x r : Real}, LE.le (0 : Real) x → MeasurableSet (Erdos.Problem1144.gaussianWalkTerminalNearSet n x r)
  t121 :     MeasurableSet Erdos.Problem1144.harperLowerVerticalBand
  t122 :     ∀ (start d m : Nat), MeasurableSet (Erdos.Problem1144.harperPairedLogBallotPrefixSet start d m)
  t123 :     ∀ {n : Nat} (lower upper : Fin n → Real), MeasurableSet (Erdos.Problem1144.harperPairedPartialSumBarrierSet lower upper)
  t124 :     ∀ (d n : Nat), MeasurableSet (Erdos.Problem1144.harperPairedRelaxedSuffixGuardPathEvent d n)
  t125 :     ∀ (σ : Real),
      Measurable fun (z : Prod Erdos.Problem1144.Omega Real) =>
        Erdos.Problem1144.candidateSquarefreeAngularFourier (Prod.fst z) σ (Prod.snd z)
  t126 :     ∀ (σ H : Real),
      Measurable fun (ω : Erdos.Problem1144.Omega) => Erdos.Problem1144.candidateSquarefreeSpectralTailVariance ω σ H
  t127 :     ∀ (d : Prod Real Real), Measurable (Erdos.Problem1144.harperPairTranslate d)
  t128 :     ∀ (y : Nat),
      Measurable fun (omega : Erdos.Problem520.Omega) => Erdos.Problem1144.harperSquarefreeCoefficientPrefixEnergy y omega
  t129 :     ∀ (m n : Nat) (variance : Fin (HAdd.hAdd m n) → NNReal),
      MeasureTheory.MeasurePreserving Erdos.Problem1144.harperFinSplit
        (MeasureTheory.Measure.pi fun (i : Fin (HAdd.hAdd m n)) => ProbabilityTheory.gaussianReal (0 : Real) (variance i))
        (MeasureTheory.Measure.prod
          (MeasureTheory.Measure.pi fun (i : Fin m) =>
            ProbabilityTheory.gaussianReal (0 : Real) (variance (Fin.castAdd n i)))
          (MeasureTheory.Measure.pi fun (j : Fin n) =>
            ProbabilityTheory.gaussianReal (0 : Real) (variance (Fin.natAdd m j))))
  t130 :     ∀ (n : Nat) (variance : Fin n → NNReal),
      MeasureTheory.MeasurePreserving Erdos.Problem1144.harperReverseNegate
        (MeasureTheory.Measure.pi fun (i : Fin n) => ProbabilityTheory.gaussianReal (0 : Real) (variance i))
        (MeasureTheory.Measure.pi fun (j : Fin n) => ProbabilityTheory.gaussianReal (0 : Real) (variance (Fin.rev j)))
  t131 :     ∀ {n : Nat} (rho nu : Fin n → MeasureTheory.Measure (Prod Real Real))
      [∀ (i : Fin n), MeasureTheory.IsFiniteMeasure (rho i)] [∀ (i : Fin n), MeasureTheory.IsFiniteMeasure (nu i)]
      (A B delta h : Fin n → Real) (phi : Fin n → Prod UnitAddCircle UnitAddCircle) (s : Finset (Fin n → Prod Int Int)),
      (∀ (i : Fin n), LE.le (0 : Real) (A i)) →
        (∀ (i : Fin n), LE.le (0 : Real) (B i)) →
          (∀ (i : Fin n), LT.lt (0 : Real) (Erdos.Problem1144.harperShiftedLatticePeriod (delta i) (h i))) →
            (∀ (z : Fin n → Prod Int Int),
                Membership.mem s z →
                  ∀ (i : Fin n),
                    LE.le
                      (HMul.hMul (A i)
                        (MeasureTheory.Measure.real (rho i)
                          (Erdos.Problem1144.harperShiftedPairCoreCell (delta i) (h i) (phi i) (z i))))
                      (HMul.hMul (B i)
                        (MeasureTheory.Measure.real (nu i)
                          (Erdos.Problem1144.harperShiftedPairFullCell (delta i) (h i) (phi i) (z i))))) →
              LE.le
                (HMul.hMul (Finset.prod Finset.univ fun (i : Fin n) => A i)
                  (MeasureTheory.Measure.real (MeasureTheory.Measure.pi rho)
                    (Set.iUnion fun (z : Fin n → Prod Int Int) =>
                      Set.iUnion fun (h_1 : Membership.mem s z) =>
                        Erdos.Problem1144.harperShiftedPairPathCoreCell delta h phi z)))
                (HMul.hMul (Finset.prod Finset.univ fun (i : Fin n) => B i)
                  (MeasureTheory.Measure.real (MeasureTheory.Measure.pi nu)
                    (Set.iUnion fun (z : Fin n → Prod Int Int) =>
                      Set.iUnion fun (h_1 : Membership.mem s z) =>
                        Erdos.Problem1144.harperShiftedPairPathFullCell delta h phi z)))
  t132 :     ∀ {r : Nat} {ts : Prod Real Real},
      Iff (Membership.mem (Erdos.Problem1144.harper1144OverlapShell r) ts)
        (And (LT.lt (Inv.inv (HPow.hPow (2 : Real) (HAdd.hAdd r (1 : Nat)))) (abs (HSub.hSub (Prod.fst ts) (Prod.snd ts))))
          (LE.le (abs (HSub.hSub (Prod.fst ts) (Prod.snd ts))) (Inv.inv (HPow.hPow (2 : Real) r))))
  t133 :     ∀ {start d m : Nat} (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
      (Membership.mem
          (Erdos.Problem1144.harperPairedPartialSumBarrierSet
            (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m))
            (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)))
          fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i) →
        Membership.mem (Erdos.Problem1144.harperPairedLogBallotPrefixSet start d m) u
  t134 :     ∀ {d m : Nat} (lower upper : Fin (HAdd.hAdd d m) → Real) (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
      (Membership.mem (Erdos.Problem1144.harperPairedPartialSumBarrierSet lower upper) fun (i : Fin (HAdd.hAdd d m)) =>
          Fin.addCases u v i) →
        Membership.mem
          (Erdos.Problem1144.harperPairedPartialSumBarrierSet (Erdos.Problem1144.harperPairedSuffixLower lower u)
            (Erdos.Problem1144.harperPairedSuffixUpper upper u))
          v
  t135 :     ∀ {y start : Nat} (p : Erdos.Problem520.HarperPrimeIndex y),
      Iff (Membership.mem (Erdos.Problem1144.harperScheduledPrimePrefix y start) p)
        (LE.le (Subtype.val p) (Erdos.Problem520.harperBlockEndpoint start))
  t136 :     ∀ {start d m : Nat},
      LT.lt (0 : Nat) d →
        ∀ (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
          (Membership.mem
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet
                (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m))
                (Erdos.Problem1144.harper1144LogBallotUpperBarrier (HAdd.hAdd d m)))
              fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i) →
            ∀ (k : Fin m),
              LE.le
                (HSub.hSub (HMul.hMul (-64 : Real) (Nat.cast (HAdd.hAdd (HAdd.hAdd d (Fin.val k)) (1 : Nat)))) (1 : Real))
                (Erdos.Problem1144.harperPairedSuffixLower
                  (Erdos.Problem1144.harper1144LogBallotLowerBarrier start (HAdd.hAdd d m)) u k)
  t137 :     ∀ (kappa : MeasureTheory.Measure Real) [MeasureTheory.IsProbabilityMeasure kappa]
      (mu : MeasureTheory.Measure (Prod Real Real)) [MeasureTheory.IsProbabilityMeasure mu] {a b c d delta alpha : Real},
      LE.le a b →
        LE.le c d →
          LE.le (0 : Real) delta →
            LE.le alpha (1 : Real) →
              LE.le (MeasureTheory.Measure.real kappa (Set.ofPred fun (u : Real) => LT.lt delta (abs u))) alpha →
                LE.le
                  (HMul.hMul (HPow.hPow (HSub.hSub (1 : Real) alpha) (2 : Nat))
                    (MeasureTheory.Measure.real mu (SProd.sprod (Set.Ioc a b) (Set.Ioc c d))))
                  (Erdos.Problem1144.harperBivariateSmoothRectangle kappa mu (HSub.hSub a delta) (HAdd.hAdd b delta)
                    (HSub.hSub c delta) (HAdd.hAdd d delta))
  t138 :     ∀ {d m : Nat} (M : Fin (HAdd.hAdd d m) → MeasureTheory.Measure (Prod Real Real))
      [∀ (i : Fin (HAdd.hAdd d m)), MeasureTheory.IsProbabilityMeasure (M i)]
      (A : Set (Fin (HAdd.hAdd d m) → Prod Real Real)),
      MeasurableSet A →
        ∀ (E : Set (Fin d → Prod Real Real)),
          MeasurableSet E →
            ∀ (C : Real),
              (∀ (u : Fin d → Prod Real Real) (v : Fin m → Prod Real Real),
                  (Membership.mem A fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i) → Membership.mem E u) →
                (∀ (u : Fin d → Prod Real Real),
                    Membership.mem E u →
                      LE.le
                        (MeasureTheory.Measure.real (MeasureTheory.Measure.pi fun (j : Fin m) => M (Fin.natAdd d j))
                          (Set.ofPred fun (v : Fin m → Prod Real Real) =>
                            Membership.mem A fun (i : Fin (HAdd.hAdd d m)) => Fin.addCases u v i))
                        C) →
                  LE.le (MeasureTheory.Measure.real (MeasureTheory.Measure.pi M) A)
                    (HMul.hMul
                      (MeasureTheory.Measure.real (MeasureTheory.Measure.pi fun (i : Fin d) => M (Fin.castAdd m i)) E) C)
  t139 :     ∀ {n : Nat} (G : Fin n → MeasureTheory.Measure (Prod Real Real))
      [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (G i)] (d : Fin n → Prod Real Real) (lower upper : Fin n → Real)
      (D : Real),
      (∀ (k : Fin n), LE.le (abs (Finset.sum (Finset.Iic k) fun (i : Fin n) => Prod.fst (d i))) D) →
        (∀ (k : Fin n), LE.le (abs (Finset.sum (Finset.Iic k) fun (i : Fin n) => Prod.snd (d i))) D) →
          LE.le
            (MeasureTheory.Measure.real
              (MeasureTheory.Measure.pi fun (i : Fin n) =>
                MeasureTheory.Measure.map (Erdos.Problem1144.harperPairTranslate (d i)) (G i))
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet lower upper))
            (MeasureTheory.Measure.real (MeasureTheory.Measure.pi G)
              (Erdos.Problem1144.harperPairedPartialSumBarrierSet (fun (k : Fin n) => HSub.hSub (lower k) D)
                fun (k : Fin n) => HAdd.hAdd (upper k) D))
  t140 :     ∀ {z a : Real}, LE.le (1 : Real) z → LE.le (0 : Real) a → LE.le (HPow.hPow z (Neg.neg a)) (1 : Real)
  t141 :     ∀ (kappa : MeasureTheory.Measure Real) [MeasureTheory.IsProbabilityMeasure kappa]
      (mu : MeasureTheory.Measure (Prod Real Real)) [MeasureTheory.IsProbabilityMeasure mu] {a b c d delta alpha : Real},
      LE.le a b →
        LE.le c d →
          LE.le (0 : Real) delta →
            LE.le (0 : Real) alpha →
              LE.le (MeasureTheory.Measure.real kappa (Set.ofPred fun (u : Real) => LT.lt delta (abs u))) alpha →
                LE.le (Erdos.Problem1144.harperBivariateSmoothRectangle kappa mu a b c d)
                  (HAdd.hAdd
                    (MeasureTheory.Measure.real mu
                      (SProd.sprod (Set.Ioc (HSub.hSub a delta) (HAdd.hAdd b delta))
                        (Set.Ioc (HSub.hSub c delta) (HAdd.hAdd d delta))))
                    alpha)
  t142 :     ∀ (start n : Nat),
      LE.le (Finset.sum Finset.univ fun (i : Fin n) => HPow.hPow (1 / 2 : Real) (HAdd.hAdd start (Fin.val i)))
        (HMul.hMul (2 : Real) (HPow.hPow (1 / 2 : Real) start))
  t143 :     ∀ (n : Nat),
      LT.lt (0 : Nat) n →
        LE.le (Finset.sum (Finset.range n) fun (r : Nat) => Erdos.Problem1144.harper1144OverlapShellWeight n r)
          (HMul.hMul (4 : Real) (Inv.inv (Nat.cast n)))
  t144 :     ∀ {m n : Nat} (omega : Fin (HAdd.hAdd m n) → Real),
      Eq (Finset.sum Finset.univ fun (i : Fin (HAdd.hAdd m n)) => omega i)
        (HAdd.hAdd (Finset.sum Finset.univ fun (i : Fin m) => Prod.fst (Erdos.Problem1144.harperFinSplit omega) i)
          (Finset.sum Finset.univ fun (j : Fin n) => Prod.snd (Erdos.Problem1144.harperFinSplit omega) j))
  t145 :     ∀ {start n : Nat},
      LE.le (6 : Nat) start →
        LE.le
          (Finset.sum Finset.univ fun (i : Fin n) =>
            Erdos.Problem1144.harperShiftedLatticePeriod
              (Erdos.Problem520.harperScheduledRelativeIntervalWidth (HAdd.hAdd start (Fin.val i)))
              (Erdos.Problem1144.harperScheduledBivariateExpansionRadius (HAdd.hAdd start (Fin.val i))))
          (1 : Real)
  t146 :     ∀ (y start m : Nat),
      Eq
        (Finset.sum (Erdos.Problem520.harperScheduledPrimeRangeFrom y start m)
          fun (p : Erdos.Problem520.HarperPrimeIndex y) => Inv.inv (Nat.cast (Subtype.val p)))
        (Finset.sum Finset.univ fun (i : Fin m) =>
          Erdos.Problem520.harperScheduledReciprocalMass y (HAdd.hAdd start (Fin.val i)))
  t147 :     ∀ (start n : Nat),
      LE.le (4 : Nat) start →
        LE.le (3 / 4 : Real)
          (Finset.prod Finset.univ fun (i : Fin n) =>
            HSub.hSub (1 : Real) (Erdos.Problem520.harperScheduledRelativeIntervalWidth (HAdd.hAdd start (Fin.val i))))
  t148 :     ∀ (y start n : Nat) (t u : Real) (eta : Erdos.Problem520.HarperPrimeCube y),
      LE.le
        (abs
          (HSub.hSub (Erdos.Problem520.harperLogBlockSum y (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) u eta)
            (HAdd.hAdd
              (Erdos.Problem520.harperCenteredLinearPrimeBlockSum y
                (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) t u eta)
              (Erdos.Problem520.harperLogMainBlockMean y (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) t u))))
        (HMul.hMul (4 / 3 : Real) (Inv.inv (Real.sqrt (Nat.cast (Erdos.Problem520.harperBlockEndpoint start)))))
  t149 :     ∀ (y j : Nat) (t u δ : Real),
      LE.le (0 : Real) δ →
        LE.le
            (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
              Inv.inv (Nat.cast (Subtype.val p)))
            (3 / 2 : Real) →
          LE.le
              (HMul.hMul (abs (HSub.hSub u t))
                (Real.log (Nat.cast (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))))))
              δ →
            LE.le
              (abs
                (HSub.hSub
                  (Erdos.Problem520.harperLinearBlockVariance y (Erdos.Problem520.harperScheduledPrimeBlock y j) t u)
                  (Erdos.Problem520.harperLinearBlockVariance y (Erdos.Problem520.harperScheduledPrimeBlock y j) t t)))
              (HMul.hMul (3 : Real) δ)
  t150 :     ∀ (rho nu : MeasureTheory.Measure Real) [MeasureTheory.IsProbabilityMeasure rho] [MeasureTheory.IsProbabilityMeasure nu]
      {a b : Real},
      LE.le a b →
        LE.le (abs (HSub.hSub (MeasureTheory.Measure.real rho (Set.Ioc a b)) (MeasureTheory.Measure.real nu (Set.Ioc a b))))
          (HMul.hMul (2 : Real) (Erdos.Problem520.harperCDFDistance rho nu))
  t151 :     ∀ {A B : Nat},
      LE.le (2 : Nat) A →
        LE.le A B →
          ∀ {tau delta : Real},
            Ne tau (0 : Real) →
              LE.le (0 : Real) delta →
                (∀ (x : Real),
                    Membership.mem (Set.Icc (Nat.cast A) (Nat.cast B)) x →
                      LE.le (abs (Erdos.Problem520.thetaError x)) (HMul.hMul delta x)) →
                  LE.le
                    (abs
                      (Finset.sum (Finset.filter Nat.Prime (Finset.Ioc A B)) fun (n : Nat) =>
                        Erdos.Problem520.oscKernel tau (Nat.cast n)))
                    (HMul.hMul
                      (HAdd.hAdd (HAdd.hAdd (HDiv.hDiv (2 : Real) (abs tau)) (HMul.hMul (2 : Real) delta))
                        (HMul.hMul (HMul.hMul delta (HAdd.hAdd (1 : Real) (abs tau)))
                          (Real.log (HDiv.hDiv (Nat.cast B) (Nat.cast A)))))
                      (Erdos.Problem520.invLog (Nat.cast A)))
  t152 :     ∀ {start n : Nat} {lower upper : Fin n → Real} {z : Fin n → Int},
      Membership.mem
          (Erdos.Problem520.harperBarrierBoxLatticeSlice (Erdos.Problem520.harperScheduledRelativeCellWidth start n)
            (Erdos.Problem520.harperScheduledModerateRadius start n) lower upper)
          z →
        ∀ (i : Fin n),
          LE.le
            (HAdd.hAdd (abs (HMul.hMul (Int.cast (z i)) (Erdos.Problem520.harperScheduledRelativeCellWidth start n i)))
              (1 : Real))
            (Erdos.Problem520.harperScheduledModerateThreshold start n i)
  t153 :     ∀ {δ : Real},
      LT.lt (0 : Real) δ →
        ∀ (j : Nat) (t : Real),
          LT.lt (abs (HSub.hSub t (Erdos.Problem520.harperVerticalMeshPoint δ j t)))
            (Erdos.Problem520.harperVerticalMeshSpacing δ j)
  t154 :     ∀ {A B : Nat},
      LE.le (1 : Nat) A →
        LE.le A B →
          ∀ {delta : Real},
            (∀ (x : Real),
                Membership.mem (Set.Icc (Nat.cast A) (Nat.cast B)) x →
                  LE.le (abs (Erdos.Problem520.thetaError x)) (HMul.hMul delta x)) →
              LE.le
                (abs
                  (HSub.hSub (Erdos.Problem520.weightedPrimeReciprocalBlock A B)
                    (Real.log (HDiv.hDiv (Nat.cast B) (Nat.cast A)))))
                (HAdd.hAdd (HMul.hMul (2 : Real) delta) (HMul.hMul delta (Real.log (HDiv.hDiv (Nat.cast B) (Nat.cast A)))))
  t155 :     ∀ (omega : Erdos.Problem520.Omega) (y : Nat) {z : Real},
      LE.le (0 : Real) z →
        Eq (HPow.hPow (abs (Erdos.Problem520.ΨReal omega z y)) (2 : Nat))
          (Finset.sum (Finset.powerset (Nat.primesBelow (HAdd.hAdd y (1 : Nat)))) fun (S : Finset Nat) =>
            Finset.sum (Finset.powerset (Nat.primesBelow (HAdd.hAdd y (1 : Nat)))) fun (T : Finset Nat) =>
              ite
                (LE.le (Max.max (Nat.cast (Erdos.Problem520.freshProduct S)) (Nat.cast (Erdos.Problem520.freshProduct T)))
                  z)
                (HMul.hMul (Erdos.Problem520.freshCharacter omega S) (Erdos.Problem520.freshCharacter omega T)) (0 : Real))
  t156 :     ∀ {y j : Nat},
      LE.le (Erdos.Problem520.harperBlockEndpoint j) y →
        LE.le (HAdd.hAdd j (4 : Nat)) (Erdos.Problem520.harperAvailableLogScale y)
  t157 :     ∀ (δ : Real) (j : Nat) (R : Real),
      LE.le (Finset.card (Erdos.Problem520.harperVerticalMeshGridOn δ j R))
        (HAdd.hAdd (HMul.hMul (2 : Nat) (Nat.ceil (HDiv.hDiv R (Erdos.Problem520.harperVerticalMeshSpacing δ j))))
          (1 : Nat))
  t158 :     Filter.Eventually
      (fun (start : Nat) =>
        ∀ (n y : Nat) (t : Real) (u : Fin n → Real),
          (∀ (i : Fin n),
              And
                (LT.lt (1 / 4 : Real)
                  (Erdos.Problem520.harperLinearBlockVariance y
                    (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i)))
                (LT.lt
                  (Erdos.Problem520.harperLinearBlockVariance y
                    (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                  (1 / 2 : Real))) →
            ∀ (lower upper : Fin n → Real),
              LE.le
                (MeasureTheory.Measure.real
                  (MeasureTheory.Measure.pi fun (i : Fin n) =>
                    Erdos.Problem520.harperCenteredLinearBlockLaw y
                      (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                  (Inter.inter (Erdos.Problem520.harperPartialSumBarrierSet lower upper)
                    (Erdos.Problem520.harperCoordinateBox (Erdos.Problem520.harperScheduledModerateRadius start n))))
                (HMul.hMul (Real.exp (2 : Real))
                  (MeasureTheory.Measure.real
                    (MeasureTheory.Measure.pi fun (i : Fin n) =>
                      Erdos.Problem520.harperGaussianBlockLaw y
                        (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                    (Erdos.Problem520.harperExpandedPartialSumBarrierSet lower upper
                      (Erdos.Problem520.harperScheduledRelativeCellWidth start n)))))
      Filter.atTop
  t159 :     Filter.Eventually
      (fun (j : Nat) =>
        ∀ (a : Real),
          LE.le (HAdd.hAdd (abs a) (1 : Real)) (HMul.hMul (1 / 4 : Real) (Real.sqrt (Nat.cast (HPow.hPow (2 : Nat) j)))) →
            LE.le (HDiv.hDiv (260 : Real) (Erdos.Problem520.harperScheduledStrongComparisonFrequency j))
              (HMul.hMul (Erdos.Problem520.harperScheduledRelativeIntervalWidth j)
                (HMul.hMul (HDiv.hDiv (Erdos.Problem520.harperScheduledRelativeIntervalWidth j) (2 : Real))
                  (Real.exp (HMul.hMul (-2 : Real) (HPow.hPow (HAdd.hAdd (abs a) (1 : Real)) (2 : Nat)))))))
      Filter.atTop
  t160 :     Exists fun (J : Nat) =>
      ∀ (j : Nat),
        LE.le J j →
          ∀ (y : Nat),
            LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
              And
                (LE.le (1 / 4 : Real)
                  (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j)
                    fun (p : Erdos.Problem520.HarperPrimeIndex y) => Inv.inv (Nat.cast (Subtype.val p))))
                (LE.le
                  (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j)
                    fun (p : Erdos.Problem520.HarperPrimeIndex y) => Inv.inv (Nat.cast (Subtype.val p)))
                  (3 / 2 : Real))
  t161 :     ∀ {ε : Real},
      LT.lt (0 : Real) ε →
        Exists fun (J : Nat) =>
          ∀ (j : Nat),
            LE.le J j →
              ∀ (y : Nat),
                LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
                  LT.lt
                    (abs
                      (HSub.hSub
                        (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j)
                          fun (p : Erdos.Problem520.HarperPrimeIndex y) => Inv.inv (Nat.cast (Subtype.val p)))
                        (Real.log (2 : Real))))
                    ε
  t162 :     ∀ {ε : Real},
      LT.lt (0 : Real) ε →
        Exists fun (J : Nat) =>
          ∀ (j : Nat),
            LE.le J j →
              ∀ (y : Nat),
                LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
                  ∀ (t : Real), LT.lt (Erdos.Problem520.harperScheduledVarianceBiasLoss y j t) ε
  t163 :     Exists fun (J : Nat) =>
      ∀ (d start : Nat),
        LE.le (HAdd.hAdd J d) start →
          ∀ (n y : Nat),
            LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
              ∀ (t : Real),
                LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd d (1 : Nat))) (abs t) →
                  LE.le (abs t) (HPow.hPow (1 / 2 : Real) d) →
                    ∀ (u : Fin n → Real),
                      (∀ (i : Fin n),
                          LE.le
                            (HMul.hMul (abs (HSub.hSub (u i) t))
                              (Real.log
                                (Nat.cast
                                  (Erdos.Problem520.harperBlockEndpoint
                                    (HAdd.hAdd (HAdd.hAdd start (Fin.val i)) (1 : Nat))))))
                            (1 / 64 : Real)) →
                        ∀ (lower upper : Fin n → Real),
                          LE.le
                            (MeasureTheory.Measure.real
                              (MeasureTheory.Measure.pi fun (i : Fin n) =>
                                Erdos.Problem520.harperCenteredLinearBlockLaw y
                                  (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                              (Inter.inter (Erdos.Problem520.harperPartialSumBarrierSet lower upper)
                                (Erdos.Problem520.harperCoordinateBox
                                  (Erdos.Problem520.harperScheduledModerateRadius start n))))
                            (HMul.hMul (Real.exp (2 : Real))
                              (MeasureTheory.Measure.real
                                (MeasureTheory.Measure.pi fun (i : Fin n) =>
                                  Erdos.Problem520.harperGaussianBlockLaw y
                                    (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                                (Erdos.Problem520.harperExpandedPartialSumBarrierSet lower upper
                                  (Erdos.Problem520.harperScheduledRelativeCellWidth start n))))
  t164 :     Exists fun (J : Nat) =>
      ∀ (d start : Nat),
        LE.le (HAdd.hAdd J d) start →
          ∀ (n y : Nat),
            LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
              ∀ (t : Real),
                LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd d (1 : Nat))) (abs t) →
                  LE.le (abs t) (HPow.hPow (1 / 2 : Real) d) →
                    ∀ (u : Fin n → Real),
                      (∀ (i : Fin n),
                          LE.le
                            (HMul.hMul (abs (HSub.hSub (u i) t))
                              (Real.log
                                (Nat.cast
                                  (Erdos.Problem520.harperBlockEndpoint
                                    (HAdd.hAdd (HAdd.hAdd start (Fin.val i)) (1 : Nat))))))
                            (1 / 64 : Real)) →
                        ∀ (i : Fin n),
                          And
                            (LT.lt (1 / 4 : Real)
                              (Erdos.Problem520.harperLinearBlockVariance y
                                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i)))
                            (LT.lt
                              (Erdos.Problem520.harperLinearBlockVariance y
                                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
                              (1 / 2 : Real))
  t165 :     Exists fun (K : Real) =>
      And (GE.ge K (0 : Real))
        (Exists fun (J : Nat) =>
          ∀ (d start n y : Nat),
            LE.le (HAdd.hAdd J d) start →
              LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                ∀ (t : Real),
                  LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd d (1 : Nat))) (abs t) →
                    LE.le (abs t) (HPow.hPow (1 / 2 : Real) d) →
                      ∀ (k : Fin n),
                        And
                          (LE.le
                            (abs
                              (HSub.hSub
                                (Finset.sum (Finset.Iic k) fun (i : Fin n) =>
                                  Erdos.Problem520.harperScheduledReciprocalMass y (HAdd.hAdd start (Fin.val i)))
                                (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                            K)
                          (LE.le
                            (abs
                              (HSub.hSub (Erdos.Problem520.harperScheduledVerticalCumulativeDrift y start n t k)
                                (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                            K))
  t166 :     Exists fun (c : Real) =>
      And (GT.gt c (0 : Real))
        (Exists fun (C : Real) =>
          And (GT.gt C (0 : Real))
            (Exists fun (J : Nat) =>
              ∀ (start n y : Nat),
                LE.le J start →
                  LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                    And
                      (LE.le
                        (abs
                          (HSub.hSub
                            (Finset.sum Finset.univ fun (i : Fin n) =>
                              Erdos.Problem520.harperScheduledReciprocalMass y (HAdd.hAdd start (Fin.val i)))
                            (HMul.hMul (Nat.cast n) (Real.log (2 : Real)))))
                        (Erdos.Problem520.harperScheduledErrorTail (Erdos.Problem520.harperScheduledReciprocalEnvelope c C)
                          start))
                      (LE.le
                        (Finset.sum Finset.univ fun (i : Fin n) =>
                          Erdos.Problem520.harperScheduledSquareMass y (HAdd.hAdd start (Fin.val i)))
                        (Erdos.Problem520.harperScheduledErrorTail Erdos.Problem520.harperScheduledSquareEnvelope start))))
  t167 :     Exists fun (E : Real) =>
      And (GE.ge E (0 : Real))
        (Exists fun (D : Real) =>
          And (GE.ge D (0 : Real))
            (Exists fun (J : Nat) =>
              And
                (∀ (M start n y : Nat),
                  LE.le (HAdd.hAdd J (Nat.clog (2 : Nat) (HAdd.hAdd M (1 : Nat)))) start →
                    LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                      ∀ (t : Real),
                        LE.le (1 : Real) (abs t) →
                          LE.le (abs t) (Nat.cast M) →
                            ∀ (k : Fin n),
                              And
                                (LE.le
                                  (abs
                                    (HSub.hSub
                                      (Finset.sum (Finset.Iic k) fun (i : Fin n) =>
                                        Erdos.Problem520.harperScheduledReciprocalMass y (HAdd.hAdd start (Fin.val i)))
                                      (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                                  E)
                                (LE.le
                                  (abs
                                    (HSub.hSub (Erdos.Problem520.harperScheduledVerticalCumulativeDrift y start n t k)
                                      (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                                  D))
                (∀ (d start n y : Nat),
                  LE.le (HAdd.hAdd J d) start →
                    LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n)) y →
                      ∀ (t : Real),
                        LT.lt (HPow.hPow (1 / 2 : Real) (HAdd.hAdd d (1 : Nat))) (abs t) →
                          LE.le (abs t) (HPow.hPow (1 / 2 : Real) d) →
                            ∀ (k : Fin n),
                              And
                                (LE.le
                                  (abs
                                    (HSub.hSub
                                      (Finset.sum (Finset.Iic k) fun (i : Fin n) =>
                                        Erdos.Problem520.harperScheduledReciprocalMass y (HAdd.hAdd start (Fin.val i)))
                                      (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                                  E)
                                (LE.le
                                  (abs
                                    (HSub.hSub (Erdos.Problem520.harperScheduledVerticalCumulativeDrift y start n t k)
                                      (HMul.hMul (Nat.cast (HAdd.hAdd (Fin.val k) (1 : Nat))) (Real.log (2 : Real)))))
                                  D))))
  t168 :     Exists fun (c : Real) =>
      And (GT.gt c (0 : Real))
        (Exists fun (C : Real) =>
          And (GT.gt C (0 : Real))
            (Exists fun (J : Nat) =>
              ∀ (M j y : Nat),
                LE.le J j →
                  LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
                    ∀ (tau : Real),
                      LE.le (2 : Real) (abs tau) →
                        LE.le (abs tau) (HMul.hMul (2 : Real) (Nat.cast M)) →
                          LE.le (abs (Erdos.Problem520.harperScheduledOscillationMass y j tau))
                            (Erdos.Problem520.harperScheduledOscillationEnvelope M c C j)))
  t169 :     ∀ (M : Nat),
      Exists fun (c : Real) =>
        And (GT.gt c (0 : Real))
          (Exists fun (C : Real) =>
            And (GT.gt C (0 : Real))
              (Exists fun (J : Nat) =>
                ∀ (j : Nat),
                  LE.le J j →
                    ∀ (y : Nat),
                      LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
                        And
                          (LE.le
                            (abs (HSub.hSub (Erdos.Problem520.harperScheduledReciprocalMass y j) (Real.log (2 : Real))))
                            (Erdos.Problem520.harperScheduledReciprocalEnvelope c C j))
                          (And
                            (∀ (tau : Real),
                              LE.le (2 : Real) (abs tau) →
                                LE.le (abs tau) (HMul.hMul (2 : Real) (Nat.cast M)) →
                                  LE.le (abs (Erdos.Problem520.harperScheduledOscillationMass y j tau))
                                    (Erdos.Problem520.harperScheduledOscillationEnvelope M c C j))
                            (LE.le (Erdos.Problem520.harperScheduledSquareMass y j)
                              (Erdos.Problem520.harperScheduledSquareEnvelope j)))))
  t170 :     Exists fun (c : Real) =>
      And (GT.gt c (0 : Real))
        (Exists fun (C : Real) =>
          And (GT.gt C (0 : Real))
            (Exists fun (X₀ : Real) =>
              And (LE.le (2 : Real) X₀)
                (∀ (x : Real),
                  GE.ge x X₀ →
                    LE.le (abs (Erdos.Problem520.thetaError x))
                      (HMul.hMul
                        (HAdd.hAdd (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg c) (HPow.hPow (Real.log x) (1 / 10 : Real)))))
                          (HDiv.hDiv (HMul.hMul (2 : Real) (Real.log x)) (Real.sqrt x)))
                        x))))
  t171 :     ∀ (A B : Nat), Eq (Erdos.Problem520.freshPrimes A B) (Finset.filter Nat.Prime (Finset.Ioc A B))
  t172 :     ∀ (m : Real) {v : NNReal},
      Ne v (0 : NNReal) →
        ∀ {a b : Real},
          LE.le a b →
            LE.le (MeasureTheory.Measure.real (ProbabilityTheory.gaussianReal m v) (Set.Icc a b))
              (HDiv.hDiv (HSub.hSub b a) (Real.sqrt (NNReal.toReal v)))
  t173 :     ∀ {v : NNReal},
      LE.le (1 / 4 : Real) (NNReal.toReal v) →
        LE.le (NNReal.toReal v) (1 / 2 : Real) →
          ∀ {a delta : Real},
            LT.lt (0 : Real) delta →
              LE.le delta (1 : Real) →
                LE.le
                  (HMul.hMul (HDiv.hDiv delta (2 : Real))
                    (Real.exp (HMul.hMul (-2 : Real) (HPow.hPow (HAdd.hAdd (abs a) (1 : Real)) (2 : Nat)))))
                  (MeasureTheory.Measure.real (ProbabilityTheory.gaussianReal (0 : Real) v) (Set.Ioc a (HAdd.hAdd a delta)))
  t174 :     ∀ (n : Nat),
      LT.lt (0 : Nat) n →
        ∀ (variance : Fin n → NNReal) {x : Real},
          LE.le (0 : Real) x →
            (∀ (i : Fin n), LE.le (1 / 4 : NNReal) (variance i)) →
              (∀ (i : Fin n), LE.le (variance i) (1 / 2 : NNReal)) →
                LE.le
                  (MeasureTheory.Measure.real
                    (MeasureTheory.Measure.pi fun (i : Fin n) => ProbabilityTheory.gaussianReal (0 : Real) (variance i))
                    (Erdos.Problem520.gaussianWalkSurvivalSet n x))
                  (HDiv.hDiv (HMul.hMul (64 : Real) (HAdd.hAdd x (2 : Real))) (Real.sqrt (Nat.cast n)))
  t175 :     ∀ (n : Nat) (x : Real),
      Eq (Erdos.Problem520.gaussianWalkSurvivalSet n x)
        (Set.ofPred fun (omega : Fin n → Real) => Erdos.Problem520.gaussianWalkSurvives n x omega)
  t176 :     ∀ (n : Nat) (x : Real) (omega : Fin n → Real),
      LE.le (0 : Real) x →
        Erdos.Problem520.gaussianWalkSurvives n x omega →
          LE.le (0 : Real) (Erdos.Problem520.gaussianWalkTerminalDistance n x omega)
  t177 :     ∀ {y : Nat},
      LE.le (2 : Nat) y →
        LE.le (HMul.hMul (1 / 2 : Real) (Real.log (Nat.cast y))) (Erdos.Problem520.primeEnergyNormalizer y)
  t178 :     ∀ (y start n : Nat),
      LE.le (Erdos.Problem520.harperBlockCubicRemainder y (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n))
        (HMul.hMul (4 / 3 : Real) (Inv.inv (Real.sqrt (Nat.cast (Erdos.Problem520.harperBlockEndpoint start)))))
  t179 :     ∀ (start n : Nat) (k : Fin n),
      LE.le (Erdos.Problem520.harperCumulativeCellWidth (Erdos.Problem520.harperScheduledRelativeCellWidth start n) k)
        (2 : Real)
  t180 :     ∀ (y : Nat), LE.le (0 : Real) (Erdos.Problem520.harperEulerDensityUniformBound y)
  t181 :     ∀ (y : Nat) (omega : Erdos.Problem520.Omega) (t : Real),
      LE.le (Erdos.Problem520.harperEulerDensity y omega t) (Erdos.Problem520.harperEulerDensityUniformBound y)
  t182 :     ∀ (omega : Erdos.Problem520.Omega) {p : Nat},
      LT.lt (0 : Nat) p →
        ∀ (t : Real),
          LE.le (Erdos.Problem520.harperEulerFactor omega p t)
            (HAdd.hAdd (HAdd.hAdd (1 : Real) (Inv.inv (Nat.cast p))) (HDiv.hDiv (2 : Real) (Real.sqrt (Nat.cast p))))
  t183 :     ∀ (y : Nat),
      Eq (Erdos.Problem520.harperFairCubeLaw y)
        (MeasureTheory.Measure.pi fun (x : Erdos.Problem520.HarperPrimeIndex y) => Erdos.Problem520.coin)
  t184 :     ∀ (y : Nat), MeasureTheory.IsProbabilityMeasure (Erdos.Problem520.harperFairCubeLaw y)
  t185 :     ∀ (T : Real), MeasureTheory.IsProbabilityMeasure (Erdos.Problem520.harperFejerMeasureScaled T)
  t186 :     ∀ {n : Nat} (delta : Fin n → Real) (z : Fin n → Int),
      Eq (Erdos.Problem520.harperLatticeIocCell delta z)
        (Erdos.Problem520.harperCoordinateIocCell (fun (i : Fin n) => HMul.hMul (Int.cast (z i)) (delta i)) delta)
  t187 :     ∀ (y j : Nat) (t : Real),
      LE.le (Erdos.Problem520.harperScheduledDiagonalCorrection y j t)
        (HMul.hMul (2 : Real) (Erdos.Problem520.harperScheduledSquareMass y j))
  t188 :     ∀ (y j : Nat) (t : Real), LE.le (0 : Real) (Erdos.Problem520.harperScheduledDiagonalCorrection y j t)
  t189 :     ∀ (y j : Nat) (t : Real),
      Eq (Erdos.Problem520.harperLogMainBlockMean y (Erdos.Problem520.harperScheduledPrimeBlock y j) t t)
        (HSub.hSub
          (HAdd.hAdd
            (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
              Inv.inv (Nat.cast (Subtype.val p)))
            (HMul.hMul (1 / 2 : Real)
              (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
                HDiv.hDiv (Real.cos (HMul.hMul (HMul.hMul (2 : Real) t) (Real.log (Nat.cast (Subtype.val p)))))
                  (Nat.cast (Subtype.val p)))))
          (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
            HDiv.hDiv
              (HAdd.hAdd (1 : Real) (Real.cos (HMul.hMul (2 : Real) (HMul.hMul t (Real.log (Nat.cast (Subtype.val p)))))))
              (HMul.hMul (Nat.cast (Subtype.val p)) (HAdd.hAdd (Nat.cast (Subtype.val p)) (1 : Real)))))
  t190 :     ∀ (y j : Nat) (t : Real),
      Eq (Erdos.Problem520.harperLinearBlockVariance y (Erdos.Problem520.harperScheduledPrimeBlock y j) t t)
        (HSub.hSub
          (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
            HDiv.hDiv (HPow.hPow (Real.cos (HMul.hMul t (Real.log (Nat.cast (Subtype.val p))))) (2 : Nat))
              (Nat.cast (Subtype.val p)))
          (Erdos.Problem520.harperScheduledVarianceBiasLoss y j t))
  t191 :     ∀ (d : Nat) {c C : Real},
      LE.le (0 : Real) C → ∀ (j : Nat), LE.le (0 : Real) (Erdos.Problem520.harperScheduledDyadicOscillationEnvelope d c C j)
  t192 :     ∀ {e : Nat → Real},
      (∀ (j : Nat), LE.le (0 : Real) (e j)) →
        Summable e → ∀ (start : Nat), LE.le (Erdos.Problem520.harperScheduledErrorTail e start) (tsum fun (j : Nat) => e j)
  t193 :     ∀ (start : Nat), LE.le (Erdos.Problem520.harperScheduledLogTaylorAllowance start) (4 / 3 : Real)
  t194 :     ∀ {c C : Real},
      LE.le (0 : Real) C → ∀ (j : Nat), LE.le (0 : Real) (Erdos.Problem520.harperScheduledReciprocalEnvelope c C j)
  t195 :     ∀ (start n : Nat) (i : Fin n), LT.lt (0 : Real) (Erdos.Problem520.harperScheduledRelativeCellWidth start n i)
  t196 :     ∀ (j : Nat), LE.le (Erdos.Problem520.harperScheduledRelativeIntervalWidth j) (1 : Real)
  t197 :     ∀ (j : Nat), LT.lt (0 : Real) (Erdos.Problem520.harperScheduledRelativeIntervalWidth j)
  t198 :     ∀ (j : Nat), LE.le (0 : Real) (Erdos.Problem520.harperScheduledSquareEnvelope j)
  t199 :     ∀ (j : Nat),
      LE.le (HMul.hMul (2 : Real) (Erdos.Problem520.harperScheduledStrongComparisonFrequency j))
        (Real.sqrt (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))
  t200 :     ∀ (j : Nat), LT.lt (0 : Real) (Erdos.Problem520.harperScheduledStrongComparisonFrequency j)
  t201 :     ∀ (c C : Real) (j : Nat),
      Eq (Erdos.Problem520.harperScheduledThetaEnvelope c C j)
        (Erdos.Problem520.mediumThetaBlockDelta c C (Erdos.Problem520.harperBlockEndpoint j)
          (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))))
  t202 :     ∀ {c C : Real}, LE.le (0 : Real) C → ∀ (j : Nat), LE.le (0 : Real) (Erdos.Problem520.harperScheduledThetaEnvelope c C j)
  t203 :     ∀ (y j : Nat) (t : Real), LE.le (0 : Real) (Erdos.Problem520.harperScheduledVarianceBiasLoss y j t)
  t204 :     ∀ (y : Nat) (t : Real) (A : Set (Erdos.Problem520.HarperPrimeCube y)),
      Eq (MeasureTheory.Measure.real (Erdos.Problem520.harperTiltedCubeLaw y t) A)
        (MeasureTheory.integral
          (MeasureTheory.Measure.restrict Erdos.Problem520.μ (Set.preimage (Erdos.Problem520.harperPrimeRestriction y) A))
          fun (omega : Erdos.Problem520.Omega) => Erdos.Problem520.normalizedHarperEulerDensity y omega t)
  t205 :     ∀ (y start n : Nat) (t : Real) (u : Fin n → Real) (A : Set (Fin n → Real)),
      MeasurableSet A →
        Eq
          (MeasureTheory.Measure.real (Erdos.Problem520.harperTiltedCubeLaw y t)
            (Set.preimage (Erdos.Problem520.harperScheduledCenteredBlockVectorVarying y start n t u) A))
          (MeasureTheory.Measure.real
            (MeasureTheory.Measure.pi fun (i : Fin n) =>
              Erdos.Problem520.harperCenteredLinearBlockLaw y
                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
            A)
  t206 :     ∀ {y start n : Nat} (t : Real) (u : Fin n → Real),
      LE.le (8 : Nat) start →
        (∀ (i : Fin n),
            LE.le
              (Erdos.Problem520.harperLinearBlockVariance y
                (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start (Fin.val i))) t (u i))
              (1 / 2 : Real)) →
          LE.le
            (MeasureTheory.Measure.real (Erdos.Problem520.harperTiltedCubeLaw y t)
              (Set.preimage (Erdos.Problem520.harperScheduledCenteredBlockVectorVarying y start n t u)
                (Compl.compl
                  (Erdos.Problem520.harperCoordinateBox (Erdos.Problem520.harperScheduledModerateRadius start n)))))
            (HMul.hMul (64 : Real) (HPow.hPow (1 / 2 : Real) start))
  t207 :     ∀ {δ : Real},
      LT.lt (0 : Real) δ →
        ∀ (j : Nat) {R t : Real},
          LE.le (abs t) R →
            Membership.mem (Erdos.Problem520.harperVerticalMeshGridOn δ j R)
              (Erdos.Problem520.harperVerticalMeshPoint δ j t)
  t208 :     ∀ (y : Nat) (omega : Erdos.Problem520.Omega),
      MeasureTheory.Integrable
        (fun (t : Real) =>
          HDiv.hDiv (Erdos.Problem520.harperEulerDensity y omega t) (HAdd.hAdd (1 / 4 : Real) (HPow.hPow t (2 : Nat))))
        MeasureTheory.MeasureSpace.volume
  t209 :     MeasureTheory.Integrable
      (fun (t : Real) => HDiv.hDiv (1 : Real) (HAdd.hAdd (HPow.hPow (1 / 2 : Real) (2 : Nat)) (HPow.hPow t (2 : Nat))))
      MeasureTheory.MeasureSpace.volume
  t210 :     ∀ (p : Nat) (u : Real),
      Eq (MeasureTheory.integral Erdos.Problem520.coin (Erdos.Problem520.harperCoordinateFactor p u))
        (HAdd.hAdd (1 : Real) (Inv.inv (Nat.cast p)))
  t211 :     ∀ (y : Nat) (g : Erdos.Problem520.HarperPrimeCube y → Real),
      Eq
        (MeasureTheory.integral Erdos.Problem520.μ fun (omega : Erdos.Problem520.Omega) =>
          g (Erdos.Problem520.harperPrimeRestriction y omega))
        (MeasureTheory.integral
          (MeasureTheory.Measure.pi fun (x : Erdos.Problem520.HarperPrimeIndex y) => Erdos.Problem520.coin)
          fun (eta : Erdos.Problem520.HarperPrimeIndex y → Bool) => g eta)
  t212 :     ∀ {M : Nat},
      LE.le (1 : Nat) M →
        LE.le
          (MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume (Erdos.Problem520.harperEulerTailSet M))
            fun (t : Real) => HDiv.hDiv (1 : Real) (HAdd.hAdd (HPow.hPow (1 / 2 : Real) (2 : Nat)) (HPow.hPow t (2 : Nat))))
          (HDiv.hDiv (2 : Real) (Nat.cast M))
  t213 :     ∀ (y : Nat) (g : Erdos.Problem520.HarperPrimeIndex y → Bool → Real),
      Eq
        (MeasureTheory.integral (Erdos.Problem520.harperFairCubeLaw y) fun (eta : Erdos.Problem520.HarperPrimeCube y) =>
          Finset.prod Finset.univ fun (p : Erdos.Problem520.HarperPrimeIndex y) => g p (eta p))
        (Finset.prod Finset.univ fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
          MeasureTheory.integral Erdos.Problem520.coin (g p))
  t214 :     ∀ (x : Real), Eq (Erdos.Problem520.invLog x) (Inv.inv (Real.log x))
  t215 :     ∀ (j : Nat),
      Eq (Erdos.Problem520.invLog (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))
        (HMul.hMul (Inv.inv (HMul.hMul (16 : Real) (Real.log (2 : Real)))) (HPow.hPow (1 / 2 : Real) j))
  t216 :     ∀ (j : Nat),
      LE.le (Erdos.Problem520.invLog (Nat.cast (Erdos.Problem520.harperBlockEndpoint j))) (HPow.hPow (1 / 2 : Real) j)
  t217 :     ∀ (j : Nat), LE.le (Erdos.Problem520.invLog (Nat.cast (Erdos.Problem520.harperBlockEndpoint j))) (1 : Real)
  t218 :     ∀ (j : Nat), LT.lt (0 : Real) (Erdos.Problem520.invLog (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))
  t219 :     ∀ {d j : Nat},
      LE.le (HAdd.hAdd d (3 : Nat)) j →
        LE.le (Erdos.Problem520.invLog (Nat.cast (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat)))))
          (HMul.hMul (1 / 8 : Real) (HPow.hPow (1 / 2 : Real) d))
  t220 :     ∀ {x : Real}, LT.lt (1 : Real) x → LT.lt (0 : Real) (Erdos.Problem520.invLog x)
  t221 :     ∀ (j : Nat),
      Eq (Real.log (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))
        (HMul.hMul (HMul.hMul (16 : Real) (HPow.hPow (2 : Real) j)) (Real.log (2 : Real)))
  t222 :     ∀ (y : Nat) (S : Finset (Erdos.Problem520.HarperPrimeIndex y)) (u : Real) (eta : Erdos.Problem520.HarperPrimeCube y),
      Eq
        (Real.log
          (Finset.prod S fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
            Erdos.Problem520.harperCoordinateFactor (Subtype.val p) u (eta p)))
        (HMul.hMul (2 : Real) (Erdos.Problem520.harperLogBlockSum y S u eta))
  t223 :     ∀ (y : Nat),
      Eq (MeasureTheory.Measure.map (Erdos.Problem520.harperPrimeRestriction y) Erdos.Problem520.μ)
        (MeasureTheory.Measure.pi fun (x : Erdos.Problem520.HarperPrimeIndex y) => Erdos.Problem520.coin)
  t224 :     ∀ {y j : Nat},
      LE.le (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))) y →
        Eq
          (Finset.map
            (Function.Embedding.subtype fun (p : Nat) => Membership.mem (Nat.primesBelow (HAdd.hAdd y (1 : Nat))) p)
            (Erdos.Problem520.harperScheduledPrimeBlock y j))
          (Erdos.Problem520.freshPrimes (Erdos.Problem520.harperBlockEndpoint j)
            (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd j (1 : Nat))))
  t225 :     ∀ (n : Nat) {x : Real}, LE.le (0 : Real) x → MeasurableSet (Erdos.Problem520.gaussianWalkSurvivalSet n x)
  t226 :     ∀ {n : Nat} (R : Fin n → Real), MeasurableSet (Erdos.Problem520.harperCoordinateBox R)
  t227 :     ∀ (M : Nat), MeasurableSet (Erdos.Problem520.harperEulerTailSet M)
  t228 :     ∀ {n : Nat} (lower upper : Fin n → Real), MeasurableSet (Erdos.Problem520.harperPartialSumBarrierSet lower upper)
  t229 :     ∀ (y : Nat),
      Measurable fun (w : Prod Real Erdos.Problem520.Omega) =>
        HDiv.hDiv (Erdos.Problem520.harperEulerDensity y (Prod.snd w) (Prod.fst w))
          (HAdd.hAdd (HPow.hPow (1 / 2 : Real) (2 : Nat)) (HPow.hPow (Prod.fst w) (2 : Nat)))
  t230 :     ∀ (y : Nat),
      Measurable fun (w : Prod Real Erdos.Problem520.Omega) =>
        Erdos.Problem520.harperEulerDensity y (Prod.snd w) (Prod.fst w)
  t231 :     ∀ (y : Nat), Measurable (Erdos.Problem520.harperPrimeRestriction y)
  t232 :     ∀ {n : Nat} (rho : Fin n → MeasureTheory.Measure Real) [∀ (i : Fin n), MeasureTheory.SigmaFinite (rho i)]
      (a delta : Fin n → Real),
      Eq (MeasureTheory.Measure.real (MeasureTheory.Measure.pi rho) (Erdos.Problem520.harperCoordinateIocCell a delta))
        (Finset.prod Finset.univ fun (i : Fin n) =>
          MeasureTheory.Measure.real (rho i) (Set.Ioc (a i) (HAdd.hAdd (a i) (delta i))))
  t233 :     ∀ (c C : Real) (A : Nat),
      Eq (Erdos.Problem520.mediumThetaBlockDelta c C A (HPow.hPow A (2 : Nat)))
        (HAdd.hAdd (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg c) (HPow.hPow (Real.log (Nat.cast A)) (1 / 10 : Real)))))
          (HDiv.hDiv (HMul.hMul (4 : Real) (Real.log (Nat.cast A))) (Real.sqrt (Nat.cast A))))
  t234 :     ∀ {n : Nat} {lower upper omega : Fin n → Real},
      Iff (Membership.mem (Erdos.Problem520.harperPartialSumBarrierSet lower upper) omega)
        (∀ (k : Fin n),
          And (LE.le (lower k) (Erdos.Problem520.harperPathPartialSum omega k))
            (LE.le (Erdos.Problem520.harperPathPartialSum omega k) (upper k)))
  t235 :     ∀ {y start n : Nat} (p : Erdos.Problem520.HarperPrimeIndex y),
      Iff (Membership.mem (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) p)
        (And (LT.lt (Erdos.Problem520.harperBlockEndpoint start) (Subtype.val p))
          (LE.le (Subtype.val p) (Erdos.Problem520.harperBlockEndpoint (HAdd.hAdd start n))))
  t236 :     ∀ {q : Real},
      LE.le (0 : Real) q →
        LE.le q (1 : Real) →
          LE.le
            (Norm.norm (HSub.hSub (HSub.hSub (1 : Complex) (Complex.ofReal q)) (Complex.exp (Neg.neg (Complex.ofReal q)))))
            (HPow.hPow q (2 : Nat))
  t237 :     ∀ {y J h : Nat},
      LE.le (1 : Nat) (Erdos.Problem520.harperAvailableLogScale y) →
        LE.le (HAdd.hAdd J h) (HDiv.hDiv (Erdos.Problem520.harperAvailableLogScale y) (2 : Nat)) →
          LE.le (HAdd.hAdd (1 : Real) (Erdos.Problem520.logLogNat y))
            (HAdd.hAdd (HMul.hMul (2 : Real) (Nat.cast (Erdos.Problem520.harperEconomicalPathLength y J h))) (10 : Real))
  t238 :     ∀ {y : Nat}, LE.le (4 : Nat) y → LT.lt (0 : Real) (HAdd.hAdd (1 : Real) (Erdos.Problem520.logLogNat y))
  t239 :     ∀ (j : Nat), LE.le (1 : Real) (Real.log (Nat.cast (Erdos.Problem520.harperBlockEndpoint j)))
  t240 :     ∀ (y start n : Nat),
      Set.PairwiseDisjoint (SetLike.coe (Finset.range n)) fun (k : Nat) =>
        Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start k)
  t241 :     ∀ {y : Nat},
      LE.le (2 : Nat) y →
        LE.le (Erdos.Problem520.primeEnergyNormalizer y)
          (HMul.hMul
            (Real.exp
              (HAdd.hAdd (HSub.hSub (1 : Real) (Real.log (Real.log (2 : Real))))
                (HDiv.hDiv (HMul.hMul (2 : Real) (HAdd.hAdd (Real.log (4 : Real)) (4 : Real))) (Real.log (2 : Real)))))
            (Real.log (Nat.cast y)))
  t242 :     ∀ {y : Nat},
      LE.le (2 : Nat) y →
        LE.le (Erdos.Problem520.primeReciprocalPrefix y)
          (HAdd.hAdd (Erdos.Problem520.logLogNat y)
            (HAdd.hAdd (HSub.hSub (1 : Real) (Real.log (Real.log (2 : Real))))
              (HDiv.hDiv (HMul.hMul (2 : Real) (HAdd.hAdd (Real.log (4 : Real)) (4 : Real))) (Real.log (2 : Real)))))
  t243 :     ∀ {y j : Nat} {p : Erdos.Problem520.HarperPrimeIndex y},
      Membership.mem (Erdos.Problem520.harperScheduledPrimeBlock y j) p → LE.le (64 : Nat) (Subtype.val p)
  t244 :     ∀ {n : Nat} (f : Nat → Real) (k : Fin n),
      Eq (Finset.sum (Finset.Iic k) fun (i : Fin n) => f (Fin.val i))
        (Finset.sum Finset.univ fun (i : Fin (HAdd.hAdd (Fin.val k) (1 : Nat))) => f (Fin.val i))
  t245 :     ∀ (y start n : Nat) (t u : Real),
      Eq
        (Finset.sum (Finset.range n) fun (k : Nat) =>
          Erdos.Problem520.harperLogMainBlockMean y (Erdos.Problem520.harperScheduledPrimeBlock y (HAdd.hAdd start k)) t u)
        (Erdos.Problem520.harperLogMainBlockMean y (Erdos.Problem520.harperScheduledPrimeRangeFrom y start n) t u)
  t246 :     ∀ (y j : Nat) (t : Real),
      Eq
        (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
          HDiv.hDiv (HPow.hPow (Real.cos (HMul.hMul t (Real.log (Nat.cast (Subtype.val p))))) (2 : Nat))
            (Nat.cast (Subtype.val p)))
        (HMul.hMul (1 / 2 : Real)
          (HAdd.hAdd
            (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
              Inv.inv (Nat.cast (Subtype.val p)))
            (Finset.sum (Erdos.Problem520.harperScheduledPrimeBlock y j) fun (p : Erdos.Problem520.HarperPrimeIndex y) =>
              HDiv.hDiv (Real.cos (HMul.hMul (HMul.hMul (2 : Real) t) (Real.log (Nat.cast (Subtype.val p)))))
                (Nat.cast (Subtype.val p)))))
  t247 :     ∀ (d : Nat) {c C : Real},
      LT.lt (0 : Real) c → LE.le (0 : Real) C → Summable (Erdos.Problem520.harperScheduledDyadicOscillationEnvelope d c C)
  t248 :     ∀ {c C : Real},
      LT.lt (0 : Real) c → LE.le (0 : Real) C → Summable (Erdos.Problem520.harperScheduledReciprocalEnvelope c C)
  t249 :     Summable Erdos.Problem520.harperScheduledSquareEnvelope
  t250 :     ∀ {c C : Real}, LT.lt (0 : Real) c → LE.le (0 : Real) C → Summable (Erdos.Problem520.harperScheduledThetaEnvelope c C)
  t251 :     ∀ {c C X₀ : Real},
      LT.lt (0 : Real) c →
        LE.le (0 : Real) C →
          (∀ (x : Real),
              GE.ge x X₀ →
                LE.le (abs (Erdos.Problem520.thetaError x))
                  (HMul.hMul
                    (HAdd.hAdd (HMul.hMul C (Real.exp (HMul.hMul (Neg.neg c) (HPow.hPow (Real.log x) (1 / 10 : Real)))))
                      (HDiv.hDiv (HMul.hMul (2 : Real) (Real.log x)) (Real.sqrt x)))
                    x)) →
            ∀ {A B : Nat},
              LE.le (2 : Nat) A →
                LE.le A B →
                  LE.le X₀ (Nat.cast A) →
                    ∀ {x : Real},
                      Membership.mem (Set.Icc (Nat.cast A) (Nat.cast B)) x →
                        LE.le (abs (Erdos.Problem520.thetaError x))
                          (HMul.hMul (Erdos.Problem520.mediumThetaBlockDelta c C A B) x)
  t252 :     ∀ {y : Nat},
      LE.le (1 : Nat) y →
        LE.le (Erdos.Problem520.weightedPrimeReciprocalPrefix y)
          (HAdd.hAdd (Real.log (Nat.cast y)) (HAdd.hAdd (Real.log (4 : Real)) (4 : Real)))
end

section
namespace OMA.R_erdos_1144_R2_H2_R1
def H1 : Prop := E1144Cut1
def H2 : Prop := E1144Cut1 → E1144_SM0.m0 → ∀ᵐ ω ∂OMA.S_erdos_1144.coins, ∀ M : ℝ, ∃ᶠ N : ℕ in Filter.atTop, M < ((∑ m ∈ Finset.Icc 1 N, OMA.S_erdos_1144.randomCMF ω m : ℤ) : ℝ) / Real.sqrt N
theorem main : H1 → H2 → OMA.R_erdos_1144_R2.H2 :=
  fun h1 h2 => h2 h1
end OMA.R_erdos_1144_R2_H2_R1
end
