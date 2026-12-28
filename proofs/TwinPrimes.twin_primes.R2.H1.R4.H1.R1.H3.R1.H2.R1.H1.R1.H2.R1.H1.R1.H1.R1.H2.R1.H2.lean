import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
The complementary orbital term is obtained by Abel inversion and mixed Taylor summation.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
structure SameCuspTaylorFacts : Prop where
  estimate :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
     ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
     let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
     let G(c:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
     let r:=z^2+(w*x/N)^2
     (N/(x^2*sqrt (N*M))) • ((f (Y*x)/sqrt Y:ℝ)*(g (Y*(M*x/N/r))/sqrt Y:ℝ)*
     Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
     let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
     let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
     let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
     ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
     ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y ρ ρ‖
     let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
     ∃ C≥(0:ℝ),∀ (P L Y V Z E F:ℝ)(Q:Finset ℕ)(A B:ℤ)(I J K:ℕ),
     0<P→P≤L→1≤Y→Y≤V→1≤Z→Z≤V→0≤E→0≤F→(∀ q∈Q,L≤(q:ℝ))→(Q.card:ℝ)≤2*L→
     (I:ℝ)≤2*P→(J:ℝ)≤2*P→
     (∀ i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
     (∀ j∈range J,((B+(j:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P))→
     M P Z Q A I≤E→M P Z Q B J≤F→cap P Y≤K→∀ t s:ℝ,t∈Set.Icc 0 64→s∈Set.Icc 0 64→
     (∑ q∈Q,‖∑ i∈range I,∑ j∈range J,∑ c∈(Icc 1 K).filter (fun c=>q∣c),
     G c (A+i) (B+j) Y (fun x=>h x t) (fun x=>h x s)‖)≤C*(1+log V)^2*(L*P+sqrt ((V/Z)*E*F))
end

namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1S1MixedDifferenceBudget -/
section
open Finset MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
theorem norm_rectangular_difference_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f f₁ f₁₂ : ℝ → ℝ → E) {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h₁ : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, HasDerivAt (fun t => f t y) (f₁ x y) x)
    (h₁c : ∀ y ∈ Icc c d, ContinuousOn (fun x => f₁ x y) (Icc a b))
    (h₁₂ : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (f₁ x) (f₁₂ x y) y)
    (h₁₂c : ∀ x ∈ Icc a b, ContinuousOn (f₁₂ x) (Icc c d))
    (hM : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ‖f₁₂ x y‖ ≤ M) :
    ‖(f b d-f a d)-(f b c-f a c)‖ ≤ (b-a)*(d-c)*M := by
  have hA (y : ℝ) (hy : y ∈ Icc c d) : IntervalIntegrable (fun x => f₁ x y) volume a b := by
    exact ((uIcc_of_le hab).symm ▸ h₁c y hy).intervalIntegrable
  have hB (x : ℝ) (hx : x ∈ Icc a b) : IntervalIntegrable (f₁₂ x) volume c d := by
    exact ((uIcc_of_le hcd).symm ▸ h₁₂c x hx).intervalIntegrable
  have h₀ (y : ℝ) (hy : y ∈ Icc c d) : (∫ x in a..b,f₁ x y) = f b y-f a y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => h₁ y hy x (uIcc_of_le hab ▸ hx)) (hA y hy)
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : (∫ y in c..d,f₁₂ x y) = f₁ x d-f₁ x c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => h₁₂ x hx y (uIcc_of_le hcd ▸ hy)) (hB x hx)
  rw [← h₀ d ⟨hcd,le_rfl⟩,← h₀ c ⟨le_rfl,hcd⟩,
    ← intervalIntegral.integral_sub (hA d ⟨hcd,le_rfl⟩) (hA c ⟨le_rfl,hcd⟩)]
  have he : (∫ x in a..b,f₁ x d-f₁ x c) = ∫ x in a..b,∫ y in c..d,f₁₂ x y := by
    apply intervalIntegral.integral_congr
    exact fun x hx => (hx₀ x (uIcc_of_le hab ▸ hx)).symm
  rw [he]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M*(d-c))
    (f := fun x => ∫ y in c..d,f₁₂ x y) (fun x hx => by
      have hx' := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hx)
      have hinner := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M)
        (f := f₁₂ x) (fun y hy => hM x hx' y (Ioc_subset_Icc_self (uIoc_of_le hcd ▸ hy)))
      simpa only [abs_of_nonneg (sub_nonneg.2 hcd)] using hinner)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h
  exact h.trans_eq (by ring)
end
end H1.ShortC2
end
/- H1ADivisorEnvelope -/
section
open Finset Real
namespace H1Head
private theorem succ_le_geometric_mul {b : ℝ} (hb : 1 < b) (e : ℕ) :
    (e : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * b^e := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hc0 : 0 < b⁻¹ := inv_pos.mpr hb0
  have hc1 : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ hb0, one_mul]
    exact hb
  have hsum : (∑ j ∈ range (e + 1), (b⁻¹)^j) ≤ (1 - b⁻¹)⁻¹ := by
    calc
      _ ≤ 1 / (1 - b⁻¹) := by
        rw [le_div_iff₀ (sub_pos.mpr hc1), geom_sum_mul_neg]
        exact sub_le_self _ (pow_nonneg hc0.le _)
      _ = _ := one_div _
  have hfirst : ((e : ℝ) + 1) * (b⁻¹)^e ≤ ∑ j ∈ range (e + 1), (b⁻¹)^j := by
    calc
      _ = ∑ _j ∈ range (e + 1), (b⁻¹)^e := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_of_le_one hc0.le hc1.le (Nat.le_of_lt_succ (mem_range.mp hj))
  calc
    _ = (((e : ℝ) + 1) * (b⁻¹)^e) * b^e := by
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfirst.trans hsum) (pow_nonneg hb0.le _)
theorem divisorCard_powerEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^η := by
  let b : ℝ := (2 : ℝ)^η
  have hb : 1 < b := one_lt_rpow (by norm_num) hη
  let P : ℕ := ⌈(2 : ℝ)^η⁻¹⌉₊
  let K : ℝ := (1-b⁻¹)⁻¹
  have hbinv : b⁻¹ < 1 := by
    rw [← one_div, div_lt_iff₀ (zero_lt_one.trans hb), one_mul]
    exact hb
  have hK : 1 ≤ K := by
    unfold K
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hbinv), one_mul]
    exact sub_le_self _ (inv_nonneg.mpr (zero_lt_one.trans hb).le)
  refine ⟨K^P, one_le_pow₀ hK, ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simp [zero_rpow hη.ne']
  have hlarge (p : ℕ) (hp : P ≤ p) : (2 : ℝ) ≤ (p : ℝ)^η := by
    have hp' : (2 : ℝ)^η⁻¹ ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hp)
    have h := rpow_le_rpow (rpow_nonneg (by norm_num) _) hp' hη.le
    rwa [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hη.ne', rpow_one] at h
  have htwo (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ)^e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      push_cast
      rw [pow_succ]
      linarith
  let κ (p : ℕ) : ℝ := if p < P then K else 1
  have hκ (p : ℕ) : 0 ≤ κ p := by
    by_cases hp : p < P <;> simp [κ, hp, zero_le_one.trans hK]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ κ p * ((p : ℝ)^η)^(n.factorization p) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < P
    · rw [show κ p = K by simp [κ, hsmall]]
      apply (succ_le_geometric_mul hb (n.factorization p)).trans
      have hbp : b ≤ (p : ℝ)^η := rpow_le_rpow (by norm_num) hp2 hη.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_lt_one.trans hb).le hbp _) (zero_le_one.trans hK)
    · rw [show κ p = 1 by simp [κ, hsmall], one_mul]
      exact (htwo _).trans (pow_le_pow_left₀ (by norm_num) (hlarge p (le_of_not_gt hsmall)) _)
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ)^η)^(n.factorization p)) = (n : ℝ)^η := by
    have hnprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have hnprodReal : (∏ p ∈ n.primeFactors, (p : ℝ)^n.factorization p) = (n : ℝ) := by
      exact_mod_cast hnprod
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ)^n.factorization p)^η := by
        apply prod_congr rfl
        intro p _
        rw [← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm,
          rpow_natCast_mul (Nat.cast_nonneg p)]
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) η, hnprodReal]
  have hκprod : (∏ p ∈ n.primeFactors, κ p) ≤ K^P := by
    have hsub : (n.primeFactors.filter (· < P)) ⊆ range P := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    have hcard := card_le_card hsub
    unfold κ
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hK (by simpa using hcard)
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      exact_mod_cast Nat.card_divisors hn
    _ ≤ ∏ p ∈ n.primeFactors, (κ p * ((p : ℝ)^η)^(n.factorization p)) := by
      exact prod_le_prod (fun p _ => by positivity) hfac
    _ = _ * (n : ℝ)^η := by rw [prod_mul_distrib, hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hκprod (rpow_nonneg (Nat.cast_nonneg n) _)
end H1Head
end
/- H1CShortC2Abel -/
section
open MeasureTheory Set
namespace H1.ShortC2
noncomputable def abelKernel (x : ℝ) : ℝ := (Real.sqrt x)⁻¹
private theorem betaIntegral_half_half :
    Complex.betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
  have hpos : 0 < ((1/2 : ℂ).re) := by norm_num
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hpos hpos
  rw [show (1/2 : ℂ) + 1/2 = 1 by norm_num, Complex.Gamma_one, one_mul] at hbeta
  have hreflect := Complex.Gamma_mul_Gamma_one_sub (1/2 : ℂ)
  rw [show 1-(1/2 : ℂ) = 1/2 by norm_num, mul_one_div,
    Complex.sin_pi_div_two, div_one] at hreflect
  exact hbeta.symm.trans hreflect
private theorem ofReal_abelKernel {x : ℝ} (hx : 0 ≤ x) :
    (abelKernel x : ℂ) = (x : ℂ) ^ ((1/2 : ℂ)-1) := by
  calc
    (abelKernel x : ℂ) = ((x ^ (-(1/2 : ℝ)) : ℝ) : ℂ) := by
      rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
      rfl
    _ = (x : ℂ) ^ ((-(1/2 : ℝ)) : ℂ) := by
      simpa only [Complex.ofReal_neg] using Complex.ofReal_cpow hx (-(1/2 : ℝ))
    _ = _ := by congr 1; push_cast; ring
theorem integral_abelKernel_mul_abelKernel {s : ℝ} (hs : 0 < s) :
    (∫ t in 0..s, abelKernel t * abelKernel (s-t)) = Real.pi := by
  have h := Complex.betaIntegral_scaled (1/2 : ℂ) (1/2 : ℂ) hs
  rw [show (1/2 : ℂ)+1/2-1 = 0 by norm_num, Complex.cpow_zero, one_mul,
    betaIntegral_half_half] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, ← h]
  rw [intervalIntegral.integral_of_le hs.le, intervalIntegral.integral_of_le hs.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [Complex.ofReal_mul, ofReal_abelKernel ht.1.le,
    ofReal_abelKernel (sub_nonneg.mpr ht.2), Complex.ofReal_sub]
end H1.ShortC2
end
/- H1S1AbelCosine -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def cosineAbelKernel (A s : ℝ) : ℝ := abelKernel s * cos (A*sqrt s)
def coshAbelKernel (A s : ℝ) : ℝ := abelKernel s * cosh (A*sqrt s)
private def abelCircleProfile (A R θ : ℝ) : ℝ := cosh (A*(R*cos θ))*cos (A*(R*sin θ))
private theorem cosh_circle_re (A R θ : ℝ) :
    (Complex.cosh ((A:ℂ)*circleMap 0 R θ)).re = abelCircleProfile A R θ := by
  let z := (A:ℂ)*circleMap 0 R θ
  have hx : z.re = A*(R*cos θ) := by
    simp only [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,circleMap_zero_re]
  have hy : z.im = A*(R*sin θ) := by
    simp only [z,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,circleMap_zero_im]
  change (Complex.cosh z).re = _
  rw [← Complex.re_add_im z,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
  rw [hx,hy]
  rfl
private theorem integral_abelCircleProfile_quarter (A R : ℝ) :
    (∫ θ in (0:ℝ)..(π/2), abelCircleProfile A R θ) = π/2 := by
  let g (z : ℂ) := Complex.cosh ((A:ℂ)*z)
  let G (θ : ℝ) := g (circleMap 0 R θ)
  let f := abelCircleProfile A R
  have hlin : Differentiable ℂ (fun z : ℂ => (A:ℂ)*z) :=
    fun z => ((hasDerivAt_id z).const_mul (A:ℂ)).differentiableAt
  have hg : Differentiable ℂ g := hlin.ccosh
  have hG : Continuous G := hg.continuous.comp (continuous_circleMap 0 R)
  have hf : Continuous f := by
    change Continuous (fun θ => cosh (A*(R*cos θ))*cos (A*(R*sin θ)))
    fun_prop
  have h := hg.diffContOnCl.circleAverage (c := (0:ℂ)) (R := R)
  have hav : (2*π)⁻¹ • (∫ θ in (0:ℝ)..(2*π),G θ) = (1:ℂ) := by
    simpa only [circleAverage_def,g,G,mul_zero,Complex.cosh_zero] using h
  have hre := congrArg Complex.re hav
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.one_re] at hre
  have hRe : (∫ θ in (0:ℝ)..(2*π),(G θ).re) = (∫ θ in (0:ℝ)..(2*π),G θ).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hG.intervalIntegrable _ _)
  rw [← hRe] at hre
  change (2*π)⁻¹*(∫ θ in (0:ℝ)..(2*π),(G θ).re) = 1 at hre
  simp_rw [show ∀ θ, (G θ).re = f θ from cosh_circle_re A R] at hre
  have hRef (θ : ℝ) : f (π-θ) = f θ := by
    simp only [f,abelCircleProfile,cos_pi_sub,sin_pi_sub,mul_neg,cosh_neg]
  have hPeriod (θ : ℝ) : f (θ+π) = f θ := by
    simp only [f,abelCircleProfile,cos_add_pi,sin_add_pi,mul_neg,cosh_neg,cos_neg]
  have hHalf : (∫ θ in (π/2)..π,f θ) = ∫ θ in (0:ℝ)..(π/2),f θ := by
    have hI := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) f π
    simpa only [hRef,show π-π/2 = π/2 by ring,sub_zero] using hI.symm
  have hFull : (∫ θ in π..(2*π),f θ) = ∫ θ in (0:ℝ)..π,f θ := by
    have hI := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := π) f π
    simpa only [hPeriod,zero_add,← two_mul] using hI.symm
  have e₀ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (π/2)) (hf.intervalIntegrable (π/2) π)
  have e₁ := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 π) (hf.intervalIntegrable π (2*π))
  have hp : (2*π : ℝ) ≠ 0 := by positivity
  have htotal : (∫ θ in (0:ℝ)..(2*π),f θ) = 2*π := by
    rwa [inv_mul_eq_div,div_eq_iff hp,one_mul] at hre
  rw [hHalf] at e₀
  rw [hFull,htotal] at e₁
  linarith only [e₀,e₁]
theorem integral_cosineAbel_mul_coshAbel (A : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..s, cosineAbelKernel A u * coshAbelKernel A (s-u)) = π := by
  let F (θ : ℝ) := s*(sin θ)^2
  let D (θ : ℝ) := s*(2*sin θ*cos θ)
  let g (u : ℝ) := cosineAbelKernel A u*coshAbelKernel A (s-u)
  have h₀ : (0:ℝ) ≤ π/2 := by positivity
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hD (θ : ℝ) : HasDerivAt F (D θ) θ := by
    have h := ((hasDerivAt_sin θ).mul (hasDerivAt_sin θ)).const_mul s
    have e : s*(cos θ*sin θ+sin θ*cos θ) = D θ := by dsimp only [D]; ring
    simpa only [F,pow_two,e,Pi.mul_apply] using h
  have hθ {θ : ℝ} (h : θ ∈ Ioo 0 (π/2)) : 0 < sin θ ∧ 0 < cos θ := by
    have hπ : π/2 < π := by linarith only [Real.pi_pos]
    exact ⟨sin_pos_of_pos_of_lt_pi h.1 (h.2.trans hπ),cos_pos_of_mem_Ioo ⟨by linarith only [h.1,h₀],h.2⟩⟩
  have hDpos (θ : ℝ) (h : θ ∈ Ioo 0 (π/2)) : 0 ≤ D θ :=
    mul_nonneg hs.le (mul_nonneg (mul_nonneg (by norm_num) (hθ h).1.le) (hθ h).2.le)
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (f := F) (f' := D) (g := g) hF.continuousOn
    (fun θ _ => hD θ) (fun θ h => hDpos θ (by simpa only [min_eq_left h₀,max_eq_right h₀] using h))
  have hStart : F 0 = 0 := by simp [F]
  have hEnd : F (π/2) = s := by simp [F]
  change (∫ u in (0:ℝ)..s,g u) = π
  rw [← hStart,← hEnd,← hSub]
  have he : (∫ θ in (0:ℝ)..(π/2), (g ∘ F) θ*D θ) =
      ∫ θ in (0:ℝ)..(π/2), 2*abelCircleProfile A (sqrt s) θ := by
    apply intervalIntegral.integral_congr_Ioo_of_le h₀
    intro θ h
    obtain ⟨hSin,hCos⟩ := hθ h
    have hR : 0 < sqrt s := sqrt_pos.2 hs
    have hC : s-F θ = s*(cos θ)^2 := by
      dsimp only [F]
      nlinarith only [congrArg (s*·) (sin_sq_add_cos_sq θ)]
    have hS₁ : sqrt (F θ) = sqrt s*sin θ := by
      simp only [F,sqrt_mul hs.le,sqrt_sq hSin.le]
    have hS₂ : sqrt (s-F θ) = sqrt s*cos θ := by
      rw [hC,sqrt_mul hs.le,sqrt_sq hCos.le]
    have hScale : D θ = (sqrt s*sin θ)*(sqrt s*cos θ)*2 := by
      calc
        D θ = (sqrt s)^2*(2*sin θ*cos θ) := by rw [sq_sqrt hs.le]
        _ = _ := by ring
    simp only [comp_apply,g,cosineAbelKernel,coshAbelKernel,abelKernel,hS₁,hS₂,abelCircleProfile,hScale]
    field_simp [hR.ne',hSin.ne',hCos.ne']
    <;> ring
  rw [he,intervalIntegral.integral_const_mul,integral_abelCircleProfile_quarter]
  ring
end
end H1.ShortC2
end
/- H1S1AbelInverse -/
section
open Filter Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def radialConvolution (f g : ℝ → ℝ) : ℝ → ℝ := convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
theorem radialConvolution_apply (f g : ℝ → ℝ) (s : ℝ) :
    radialConvolution f g s = ∫ u, f u*g (s-u) := rfl
private theorem halfline_integrand_eq_indicator {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) (s : ℝ) :
    (fun u => f u*g (s-u)) = (Ioc 0 s).indicator (fun u => f u*g (s-u)) := by
  funext u
  by_cases h : u ∈ Ioc 0 s
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    by_cases hu : 0 < u
    · exact mul_eq_zero.mpr (Or.inr (hg (s-u) (sub_nonpos.mpr
        (le_of_not_ge fun hsu => h ⟨hu,hsu⟩))))
    · exact mul_eq_zero.mpr (Or.inl (hf u (le_of_not_gt hu)))
private theorem radialConvolution_of_nonpos {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ} (hs : s ≤ 0) :
    radialConvolution f g s = 0 := by
  rw [radialConvolution_apply,halfline_integrand_eq_indicator hf hg,Ioc_eq_empty_of_le hs]
  simp
theorem radialConvolution_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ} (hs : 0 ≤ s) :
    radialConvolution f g s = ∫ u in (0:ℝ)..s, f u*g (s-u) := by
  rw [radialConvolution_apply,intervalIntegral.integral_of_le hs,← integral_indicator measurableSet_Ioc]
  exact congrArg (fun F : ℝ → ℝ => ∫ u,F u) (halfline_integrand_eq_indicator hf hg s)
private theorem convolutionExistsAt_of_interval {f g : ℝ → ℝ}
    (hf : ∀ u ≤ 0, f u = 0) (hg : ∀ u ≤ 0, g u = 0) {s : ℝ}
    (hi : 0 < s → IntervalIntegrable (fun u => f u*g (s-u)) volume 0 s) :
    ConvolutionExistsAt f g s (ContinuousLinearMap.mul ℝ ℝ) volume := by
  change Integrable (fun u => f u*g (s-u))
  rw [halfline_integrand_eq_indicator hf hg,integrable_indicator_iff measurableSet_Ioc]
  by_cases hs : 0 < s
  · exact (hi hs).1
  · rw [Ioc_eq_empty_of_le (le_of_not_gt hs)]
    exact integrableOn_empty
private theorem abelKernel_nonneg (u : ℝ) : 0 ≤ abelKernel u := inv_nonneg.mpr (sqrt_nonneg u)
private theorem abelKernel_nonpos {u : ℝ} (hu : u ≤ 0) : abelKernel u = 0 := by
  rw [abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero]
private theorem measurable_abelKernel : Measurable abelKernel := continuous_sqrt.measurable.inv
theorem intervalIntegrable_abelKernel (s : ℝ) :
    IntervalIntegrable abelKernel volume 0 s := by
  by_cases hs : 0 ≤ s
  · have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (r := -(1/2:ℝ)) (by norm_num)
    apply h.congr
    intro u hu
    rw [uIoc_of_le hs] at hu
    change u^(-(1/2:ℝ)) = abelKernel u
    rw [Real.rpow_neg hu.1.le,← sqrt_eq_rpow]
    rfl
  · apply ((continuous_const (y := (0:ℝ))).intervalIntegrable (μ := volume) 0 s).congr
    intro u hu
    rw [uIoc_of_ge (le_of_not_ge hs)] at hu
    exact (abelKernel_nonpos hu.2).symm
private theorem intervalIntegrable_abel_product {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun u => abelKernel u*abelKernel (s-u)) volume 0 s := by
  by_contra hi
  have h := integral_abelKernel_mul_abelKernel hs
  rw [intervalIntegral.integral_undef hi] at h
  exact Real.pi_pos.ne' h.symm
private theorem abel_product_local_bound {w₁ w₂ : ℝ → ℝ} (h₁ : Continuous w₁) (h₂ : Continuous w₂)
    {S : ℝ} (hS : 0 ≤ S) :
    ∃ C ≥ 0, ∀ {s u : ℝ}, s ≤ S → u ∈ Icc 0 s →
      ‖abelKernel u*w₁ u‖*‖abelKernel (s-u)*w₂ (s-u)‖ ≤ C*(abelKernel u*abelKernel (s-u)) := by
  obtain ⟨C₁,hC₁⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨C₂,hC₂⟩ := (isCompact_Icc (a := 0) (b := S)).exists_bound_of_continuousOn h₂.continuousOn
  have h₁' : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl,hS⟩)
  have h₂' : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 ⟨le_rfl,hS⟩)
  refine ⟨C₁*C₂,mul_nonneg h₁' h₂',fun {s u} hs hu => ?_⟩
  have hw₁ := hC₁ u ⟨hu.1,hu.2.trans hs⟩
  have hw₂ := hC₂ (s-u) ⟨sub_nonneg.mpr hu.2,(sub_le_self s hu.1).trans hs⟩
  rw [norm_mul,norm_mul, Real.norm_of_nonneg (abelKernel_nonneg u),
    Real.norm_of_nonneg (abelKernel_nonneg (s-u)),mul_mul_mul_comm, mul_comm (C₁*C₂)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hw₁ hw₂ (norm_nonneg _) h₁') (mul_nonneg (abelKernel_nonneg _) (abelKernel_nonneg _))
private theorem abel_product_integrable_and_norm_bound {w₁ w₂ : ℝ → ℝ}
    (h₁ : Continuous w₁) (h₂ : Continuous w₂) {S : ℝ} (hS : 0 ≤ S) :
    let g₁ (u : ℝ) := ‖abelKernel u*w₁ u‖
    let g₂ (u : ℝ) := ‖abelKernel u*w₂ u‖
    ∃ C ≥ 0, ∀ {s : ℝ}, s ≤ S →
      ConvolutionExistsAt g₁ g₂ s (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      ‖radialConvolution g₁ g₂ s‖ ≤ C := by
  let g₁ (u : ℝ) := ‖abelKernel u*w₁ u‖
  let g₂ (u : ℝ) := ‖abelKernel u*w₂ u‖
  have hg₁ (u : ℝ) (hu : u ≤ 0) : g₁ u = 0 := by simp [g₁,abelKernel_nonpos hu]
  have hg₂ (u : ℝ) (hu : u ≤ 0) : g₂ u = 0 := by simp [g₂,abelKernel_nonpos hu]
  obtain ⟨C,hC,h⟩ := abel_product_local_bound h₁ h₂ hS
  refine ⟨C*π,by positivity,?_⟩
  intro s hs
  have hx (hs' : 0 < s) : IntervalIntegrable (fun u => g₁ u*g₂ (s-u)) volume 0 s := by
    have hL : IntervalIntegrable (fun u => C*(abelKernel u*abelKernel (s-u))) volume 0 s :=
      (intervalIntegrable_abel_product hs').const_mul _
    refine hL.mono_fun ?_ ?_
    · have hm₁ : Measurable g₁ := (measurable_abelKernel.mul h₁.measurable).norm
      have hm₂ : Measurable g₂ := (measurable_abelKernel.mul h₂.measurable).norm
      exact (hm₁.mul (hm₂.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le hs'.le] at hu
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (mul_nonneg hC (mul_nonneg (abelKernel_nonneg _) (abelKernel_nonneg _)))]
      exact h hs ⟨hu.1.le,hu.2⟩
  refine ⟨convolutionExistsAt_of_interval hg₁ hg₂ hx,?_⟩
  rcases le_or_gt s 0 with hs₀ | hs₀
  · rw [radialConvolution_of_nonpos hg₁ hg₂ hs₀,norm_zero]; positivity
  · rw [radialConvolution_eq_intervalIntegral hg₁ hg₂ hs₀.le]
    have hb : IntervalIntegrable (fun u => C*(abelKernel u*abelKernel (s-u))) volume 0 s :=
      (intervalIntegrable_abel_product hs₀).const_mul _
    calc
      _ ≤ ∫ u in (0:ℝ)..s, ‖g₁ u*g₂ (s-u)‖ := intervalIntegral.norm_integral_le_integral_norm hs₀.le
      _ ≤ ∫ u in (0:ℝ)..s, C*(abelKernel u*abelKernel (s-u)) := by
        apply intervalIntegral.integral_mono_on hs₀.le (hx hs₀).norm hb
        intro u hu
        change ‖g₁ u*g₂ (s-u)‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact h hs hu
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abelKernel_mul_abelKernel hs₀]
private theorem convolutionExistsAt_continuous_abel {f w : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ u ≤ 0, f u = 0) (hw : Continuous w) (s : ℝ) :
    ConvolutionExistsAt f (fun u => abelKernel u*w u) s (ContinuousLinearMap.mul ℝ ℝ) volume := by
  apply convolutionExistsAt_of_interval hf₀ (fun _ hu => by rw [abelKernel_nonpos hu,zero_mul])
  intro hs
  let F (u : ℝ) := f u*w (s-u)
  have hF : Continuous F := hf.mul (hw.comp (continuous_const.sub continuous_id))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := s)).exists_bound_of_continuousOn hF.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl,hs.le⟩)
  have hI : IntervalIntegrable (fun u => C*abelKernel (s-u)) volume 0 s := by
    have h := ((intervalIntegrable_abelKernel s).const_mul C).comp_sub_left s
    simpa only [sub_self,sub_zero] using h.symm
  apply hI.mono_fun
    (hf.measurable.mul ((measurable_abelKernel.mul hw.measurable).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  rw [uIoc_of_le hs.le] at hu
  have he : f u*(abelKernel (s-u)*w (s-u)) = F u*abelKernel (s-u) := by dsimp only [F]; ring
  change ‖f u*(abelKernel (s-u)*w (s-u))‖ ≤ ‖C*abelKernel (s-u)‖
  rw [he,norm_mul,Real.norm_of_nonneg (abelKernel_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hC₀ (abelKernel_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC u ⟨hu.1.le,hu.2⟩) (abelKernel_nonneg _)
private theorem radialConvolution_comm (f g : ℝ → ℝ) (s : ℝ) :
    radialConvolution f g s = radialConvolution g f s := by
  rw [radialConvolution_apply,radialConvolution_apply,
    ← integral_sub_left_eq_self (fun u => g u*f (s-u)) volume s]
  simp only [sub_sub_cancel,mul_comm (g _)]
private theorem coshAbel_cosineAbel_convolution {A s : ℝ} (hs : 0 < s) :
    radialConvolution (coshAbelKernel A) (cosineAbelKernel A) s = π := by
  rw [radialConvolution_comm,radialConvolution_eq_intervalIntegral
    (fun _ hu => by simp [cosineAbelKernel,abelKernel_nonpos hu])
    (fun _ hu => by simp [coshAbelKernel,abelKernel_nonpos hu]) hs.le]
  exact integral_cosineAbel_mul_coshAbel A hs
theorem cosineAbel_convolution_inverse {F F' : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (F' u) u)
    (hF' : Continuous F') (hF₀ : F 0 = 0) (hF'₀ : ∀ u ≤ 0, F' u = 0) (A : ℝ)
    {s : ℝ} (hs : 0 < s) :
    radialConvolution (fun u => π⁻¹*radialConvolution F' (coshAbelKernel A) u)
      (cosineAbelKernel A) s = F s := by
  let g := coshAbelKernel A
  let k := cosineAbelKernel A
  let g₀ (u : ℝ) := ‖g u‖
  let k₀ (u : ℝ) := ‖k u‖
  have hg₀ (u : ℝ) (hu : u ≤ 0) : g₀ u = 0 := by simp [g₀,g,coshAbelKernel,abelKernel_nonpos hu]
  have hk₀ (u : ℝ) (hu : u ≤ 0) : k₀ u = 0 := by simp [k₀,k,cosineAbelKernel,abelKernel_nonpos hu]
  have hv : Continuous (fun z => cosh (A*sqrt z)) := by fun_prop
  have hw : Continuous (fun z => cos (A*sqrt z)) := by fun_prop
  have hmeas₁ : Measurable g := measurable_abelKernel.mul hv.measurable
  have hmeas₂ : Measurable k := measurable_abelKernel.mul hw.measurable
  have hF'Norm : Continuous (fun u => ‖F' u‖) := hF'.norm
  have hF'Norm₀ (u : ℝ) (hu : u ≤ 0) : ‖F' u‖ = 0 := by rw [hF'₀ u hu,norm_zero]
  have h₁ : ∀ᵐ y : ℝ, ConvolutionExistsAt F' g y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall (convolutionExistsAt_continuous_abel hF' hF'₀ hv)
  have h₂ : ∀ᵐ y : ℝ, ConvolutionExistsAt g₀ k₀ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Eventually.of_forall fun y => by
      obtain ⟨C,_,hC⟩ := abel_product_integrable_and_norm_bound hv hw (le_max_left (0:ℝ) y)
      exact (hC (le_max_right 0 y)).1
  obtain ⟨C,hC,hBound⟩ := abel_product_integrable_and_norm_bound hv hw hs.le
  have h₃ : ConvolutionExistsAt (fun u => ‖F' u‖) (radialConvolution g₀ k₀) s (ContinuousLinearMap.mul ℝ ℝ) volume := by
    apply convolutionExistsAt_of_interval hF'Norm₀ (fun _ hu => radialConvolution_of_nonpos hg₀ hk₀ hu)
    intro _
    have hM : AEStronglyMeasurable (fun u => radialConvolution g₀ k₀ (s-u)) volume := by
      let G (p : ℝ × ℝ) := g₀ p.2*k₀ (s-p.1-p.2)
      have hG : StronglyMeasurable G := ((hmeas₁.norm.comp measurable_snd).mul (hmeas₂.norm.comp
        ((measurable_const.sub measurable_fst).sub measurable_snd))).stronglyMeasurable
      exact (hG.integral_prod_right' (ν := volume)).aestronglyMeasurable
    have hI : IntervalIntegrable (fun u => C*‖F' u‖) volume 0 s :=
      (hF'Norm.const_mul C).intervalIntegrable _ _
    refine hI.mono_fun (hF'Norm.aestronglyMeasurable.mul (hM.mono_ac Measure.restrict_le_self.absolutelyContinuous)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le hs.le] at hu
    rw [norm_mul,Real.norm_of_nonneg (norm_nonneg (F' u)),
      Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _)),mul_comm C]
    exact mul_le_mul_of_nonneg_left (hBound (sub_le_self s hu.1.le)).2 (norm_nonneg _)
  have hassoc : radialConvolution (radialConvolution F' g) k s =
      radialConvolution F' (radialConvolution g k) s :=
    convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun x y z => mul_assoc x y z)
      hF'.aestronglyMeasurable hmeas₁.aestronglyMeasurable hmeas₂.aestronglyMeasurable h₁ h₂ h₃
  have hflat (u : ℝ) (hu : u ≤ 0) : radialConvolution g k u = 0 :=
    radialConvolution_of_nonpos (fun _ h => by simp [g,coshAbelKernel,abelKernel_nonpos h])
      (fun _ h => by simp [k,cosineAbelKernel,abelKernel_nonpos h]) hu
  have hscale (v : ℝ) : (π⁻¹*radialConvolution F' g v)*k (s-v) =
      π⁻¹*(radialConvolution F' g v*k (s-v)) := mul_assoc _ _ _
  change radialConvolution (fun u => π⁻¹*radialConvolution F' g u) k s = F s
  rw [radialConvolution_apply]
  simp_rw [hscale]
  rw [integral_const_mul,← radialConvolution_apply,hassoc,radialConvolution_eq_intervalIntegral hF'₀ hflat hs.le]
  have hf : (∫ u in (0:ℝ)..s, F' u*radialConvolution g k (s-u)) = π*(F s-F 0) := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun u _ => hF u) (hF'.intervalIntegrable _ _)
    rw [← he,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro u hu
    change F' u*radialConvolution (coshAbelKernel A) (cosineAbelKernel A) (s-u) = π*F' u
    rw [coshAbel_cosineAbel_convolution (sub_pos.mpr hu.2),mul_comm]
  rw [hf,hF₀,sub_zero,← mul_assoc, inv_mul_cancel₀ Real.pi_pos.ne',one_mul]
end
end H1.ShortC2
end
/- H1S1AbelProfile -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
def inverseCosineAbel (F' : ℝ → ℝ) (A p : ℝ) : ℝ :=
  (2*sqrt p/π)*∫ v in (0:ℝ)..1, F' (p*(1-v^2))*cosh (A*sqrt p*v)
theorem continuous_inverseCosineAbel {F' : ℝ → ℝ} (hF' : Continuous F') :
    Continuous (uncurry (inverseCosineAbel F')) := by
  let G (z : (ℝ × ℝ) × ℝ) := F' (z.1.2*(1-z.2^2))*cosh (z.1.1*sqrt z.1.2*z.2)
  have hG : Continuous G := by
    change Continuous (fun z : (ℝ × ℝ) × ℝ => F' (z.1.2*(1-z.2^2))*cosh (z.1.1*sqrt z.1.2*z.2))
    fun_prop
  let S (p : ℝ × ℝ) := 2*sqrt p.2/π
  have hS : Continuous S := (continuous_sqrt.comp continuous_snd |>.const_mul 2).div_const _
  exact hS.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hG 0 1)
theorem inverseCosineAbel_zero_left {F' : ℝ → ℝ} {p a : ℝ} (hp : p ≤ a)
    (hF' : ∀ u ≤ a, F' u = 0) (A : ℝ) :
    inverseCosineAbel F' A p = 0 := by
  by_cases hp₀ : 0 ≤ p
  · have h0 : (∫ v in (0:ℝ)..1, F' (p*(1-v^2))*cosh (A*sqrt p*v)) = 0 := by
      trans (∫ v in (0:ℝ)..1, (0:ℝ))
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr
      intro v _
      have hle : p*(1-v^2) ≤ p := by nlinarith only [mul_nonneg hp₀ (sq_nonneg v)]
      simp only [hF' _ (hle.trans hp),zero_mul]
    rw [inverseCosineAbel,h0,mul_zero]
  · rw [inverseCosineAbel,sqrt_eq_zero_of_nonpos (le_of_not_ge hp₀),mul_zero,zero_div,zero_mul]
theorem inverseCosineAbel_eq_convolution {F' : ℝ → ℝ} (hF' : ∀ u ≤ 0, F' u = 0)
    (A p : ℝ) :
    inverseCosineAbel F' A p = π⁻¹*radialConvolution F' (coshAbelKernel A) p := by
  rcases le_or_gt p 0 with hp | hp
  · have h0 : radialConvolution F' (coshAbelKernel A) p = 0 := by
      rw [radialConvolution_apply]
      have h (v : ℝ) : F' v*coshAbelKernel A (p-v) = 0 := by
        rcases le_or_gt v 0 with hv | hv
        · rw [hF' _ hv,zero_mul]
        · have hv' : p-v ≤ 0 := sub_nonpos.mpr (hp.trans hv.le)
          simp only [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hv', inv_zero,zero_mul,mul_zero]
      simp only [h,integral_zero]
    simp only [h0,inverseCosineAbel,sqrt_eq_zero_of_nonpos hp,mul_zero,zero_div,zero_mul]
  rw [radialConvolution_eq_intervalIntegral hF' (fun u hu => by
    simp only [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero,zero_mul]) hp.le]
  let H (v : ℝ) := F' (p-v)*coshAbelKernel A v
  have hrev : (∫ u in (0:ℝ)..p,F' u*coshAbelKernel A (p-u)) = ∫ v in (0:ℝ)..p,H v := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := p) H p
    simpa only [sub_self,sub_zero, H,sub_sub_cancel] using h
  rw [hrev]
  let R := sqrt p
  have hR : 0 < R := sqrt_pos.2 hp
  let F (v : ℝ) := v^2
  let D (v : ℝ) := 2*v
  have hC : Continuous F := continuous_id.pow 2
  have hDeriv (v : ℝ) : HasDerivAt F (D v) v := by
    have h := (hasDerivAt_id v).pow 2
    rw [show (id : ℝ → ℝ)^2 = F from rfl] at h
    simpa only [D,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using h
  have hSub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := H) (a := 0) (b := R)
    (f := F) (f' := D) hC.continuousOn (fun v _ => hDeriv v) (fun v hv => by
      rw [min_eq_left hR.le,max_eq_right hR.le] at hv
      exact mul_nonneg (by norm_num) hv.1.le)
  change (∫ v in (0:ℝ)..R,H (v^2)*(2*v)) = ∫ v in (0:ℝ)^2..R^2,H v at hSub
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),show R^2 = p from sq_sqrt hp.le] at hSub
  have hInt : (∫ v in (0:ℝ)..p,H v) = ∫ v in (0:ℝ)..R,2*(F' (p-v^2)*cosh (A*v)) := by
    rw [← hSub]
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro v hv
    change H (v^2)*(2*v) = 2*(F' (p-v^2)*cosh (A*v))
    simp only [H,coshAbelKernel,abelKernel,sqrt_sq hv.1.le]
    field_simp [hv.1.ne']
    <;> ring
  let g (v : ℝ) := F' (p-v^2)*cosh (A*v)
  have hg := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := R) (f := g)
  rw [mul_zero,mul_one] at hg
  have hE (v : ℝ) : g (R*v) = F' (p*(1-v^2))*cosh (A*R*v) := by
    dsimp only [g]
    rw [mul_pow,show R^2 = p from sq_sqrt hp.le,mul_assoc A]
    congr 2
    ring
  simp_rw [hE] at hg
  rw [hInt,intervalIntegral.integral_const_mul,← show _ = (∫ v in (0:ℝ)..R,g v) from hg]
  dsimp only [inverseCosineAbel,R]
  ring
theorem inverseCosineAbel_forward {F F' : ℝ → ℝ} (hF : ∀ u, HasDerivAt F (F' u) u)
    (hF' : Continuous F') (hF₀ : F 0 = 0) (hF'₀ : ∀ u ≤ 0, F' u = 0)
    (A : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ u in (0:ℝ)..s, inverseCosineAbel F' A u*cosineAbelKernel A (s-u)) = F s := by
  rw [← radialConvolution_eq_intervalIntegral (f := inverseCosineAbel F' A) (g := cosineAbelKernel A)
    (fun _ hu => inverseCosineAbel_zero_left hu hF'₀ A) (fun u hu => by
      simp only [cosineAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu,inv_zero,zero_mul]) hs.le]
  rw [show inverseCosineAbel F' A = fun u => π⁻¹*radialConvolution F' (coshAbelKernel A) u from
    funext (inverseCosineAbel_eq_convolution hF'₀ A)]
  exact cosineAbel_convolution_inverse hF hF' hF₀ hF'₀ A hs
end
end H1.ShortC2
end
/- H1S1AbelProfileBounds -/
section
open Function MeasureTheory Real Set Filter Topology
namespace H1.ShortC2
noncomputable section
def coshAbelKernelDerivative (A p : ℝ) : ℝ :=
  (A*sqrt p*sinh (A*sqrt p)-cosh (A*sqrt p))/(2*p*sqrt p)
theorem hasDerivAt_coshAbelKernel {p : ℝ} (hp : 0 < p) (A : ℝ) :
    HasDerivAt (coshAbelKernel A) (coshAbelKernelDerivative A p) p := by
  have hR : 0 < sqrt p := sqrt_pos.2 hp
  have h := ((hasDerivAt_sqrt hp.ne').inv hR.ne').mul (((hasDerivAt_sqrt hp.ne').const_mul A).cosh)
  change HasDerivAt (coshAbelKernel A) _ p at h
  refine h.congr_deriv ?_
  let R := sqrt p
  change -(1/(2*R))/R^2*cosh (A*R)+R⁻¹*(sinh (A*R)*(A*(1/(2*R)))) =
    (A*R*sinh (A*R)-cosh (A*R))/(2*p*R)
  have hpR : p = R^2 := (sq_sqrt hp.le).symm
  rw [hpR]
  field_simp [hR.ne']
  <;> ring
private theorem abs_sinh_le_cosh (x : ℝ) : |sinh x| ≤ cosh x := by
  rw [abs_sinh,← cosh_abs x,sinh_eq,cosh_eq]
  linarith only [exp_pos (-|x|)]
theorem coshAbelKernelDerivative_bound {A M S p : ℝ} (hA : |A| ≤ M) (hM : 0 ≤ M)
    (hp : 0 < p) (hS : p ≤ S) :
    |coshAbelKernelDerivative A p| ≤ ((M*sqrt S+1)*cosh (M*sqrt S))/(2*p*sqrt p) := by
  have hArg : |A*sqrt p| ≤ M*sqrt S := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hA (sqrt_le_sqrt hS) (sqrt_nonneg _) hM
  have hCosh := cosh_le_cosh.mpr (by rwa [abs_of_nonneg (mul_nonneg hM (sqrt_nonneg _))] :
    |A*sqrt p| ≤ |M*sqrt S|)
  rw [coshAbelKernelDerivative,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*p*sqrt p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |A*sqrt p| * |sinh (A*sqrt p)|+cosh (A*sqrt p) := by
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (cosh_pos _).le])
    _ ≤ (M*sqrt S)*cosh (M*sqrt S)+cosh (M*sqrt S) := add_le_add
      (mul_le_mul hArg ((abs_sinh_le_cosh _).trans hCosh) (abs_nonneg _) (by positivity)) hCosh
    _ = _ := by ring
theorem inverseCosineAbel_far_eq {F F' : ℝ → ℝ} {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbp : b < p)
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ u ∉ Icc a b, F' u = 0) (A : ℝ) :
    inverseCosineAbel F' A p = π⁻¹ * ∫ v in a..b, F v*coshAbelKernelDerivative A (p-v) := by
  have hp : 0 < p := (ha.trans_le hab).trans hbp
  have hleft (u : ℝ) (hu : u ≤ 0) : F' u = 0 :=
    hs _ (fun h => not_le_of_gt (hu.trans_lt ha) h.1)
  let V (v : ℝ) := F' v*coshAbelKernel A (p-v)
  have hV₁ : support V ⊆ Ioc 0 p := by
    intro x hx
    have h : x ∈ Icc a b := by
      by_contra hh
      exact hx (by simp only [V,hs x hh,zero_mul])
    exact ⟨ha.trans_le h.1,h.2.trans hbp.le⟩
  have hsmall : (∫ v in (0:ℝ)..p,V v) = ∫ v in a..b,V v := by
    have hF'a : F' a = 0 := by
      have h : F' =ᶠ[𝓝[<] a] fun _ => (0:ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hs _ (fun h => (not_le_of_gt (show x < a from hx)) h.1)
      have : NeBot (𝓝[Iio a] a) := nhdsWithin_Iio_neBot le_rfl
      exact tendsto_nhds_unique hF'.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' h.symm)
    have hV₂ : support V ⊆ Ioc a b := by
      intro x hx
      have h : x ∈ Icc a b := by
        by_contra hh
        exact hx (by simp only [V,hs x hh,zero_mul])
      have hne : a ≠ x := by rintro rfl; exact hx (by simp only [V,hF'a,zero_mul])
      exact ⟨lt_of_le_of_ne h.1 hne,h.2⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hV₁,
      intervalIntegral.integral_eq_integral_of_support_subset hV₂]
  rw [inverseCosineAbel_eq_convolution hleft A,radialConvolution_eq_intervalIntegral hleft
    (fun u hu => by simp [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos hu]) hp.le,hsmall]
  let k (v : ℝ) := coshAbelKernel A (p-v)
  let k' (v : ℝ) := -coshAbelKernelDerivative A (p-v)
  have hDiff (v : ℝ) (hv : v ≤ b) : HasDerivAt k (k' v) v := by
    have h := (hasDerivAt_coshAbelKernel (sub_pos.mpr (hv.trans_lt hbp)) A).comp v
      ((hasDerivAt_const v p).sub (hasDerivAt_id v))
    simpa only [k,k',Function.comp_def,Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using h
  have hkC : ContinuousOn k (uIcc a b) := fun v hv => (hDiff v (by
    rw [uIcc_of_le hab] at hv
    exact hv.2)).continuousAt.continuousWithinAt
  have hk'C : ContinuousOn k' (Icc a b) := by
    intro v hv
    have hpv : 0 < p-v := sub_pos.mpr (hv.2.trans_lt hbp)
    let l (x : ℝ) := p-x
    have hl : ContinuousAt l v := continuous_const.sub continuous_id |>.continuousAt
    have hR : ContinuousAt (fun x => sqrt (l x)) v := continuous_sqrt.continuousAt.comp hl
    have hs : ContinuousAt (fun x => A*sqrt (l x)) v := hR.const_mul _
    have hu := ((hs.mul (Real.continuous_sinh.continuousAt.comp hs)).sub
      (Real.continuous_cosh.continuousAt.comp hs))
    have hd : ContinuousAt (fun x => 2*l x*sqrt (l x)) v := (hl.const_mul 2).mul hR
    exact ((hu.div hd (by change 2*(p-v)*sqrt (p-v) ≠ 0; positivity)).neg).continuousWithinAt
  have hProd := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := k) (v := F)
    (u' := k') (v' := F') hkC
    ((continuous_iff_continuousAt.2 fun u => (hF u).continuousAt).continuousOn)
    (fun v hv => hDiff v (by simpa only [max_eq_right hab] using hv.2.le))
    (fun v _ => hF v) (hk'C.intervalIntegrable_of_Icc hab) (hF'.intervalIntegrable a b)
  have he (v : ℝ) : V v = k v*F' v := mul_comm _ _
  change π⁻¹*(∫ v in a..b,V v) = _
  simp_rw [he]
  rw [hProd,haF,hbF,mul_zero,mul_zero,sub_zero,zero_sub,← intervalIntegral.integral_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only [k']
  ring
theorem inverseCosineAbel_far_bound {F F' : ℝ → ℝ} {a b p S M A : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hp : 2*b ≤ p) (hS : p ≤ S)
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ u ∉ Icc a b, F' u = 0) (hA : |A| ≤ M) :
    |inverseCosineAbel F' A p| ≤
      (2*((M*sqrt S+1)*cosh (M*sqrt S))/(π*p*sqrt p))*(∫ v in a..b, |F v|) := by
  have hb := ha.trans_le hab
  have hbp : b < p := by linarith only [hb,hp]
  have hp₀ := hb.trans hbp
  have hM := (abs_nonneg _).trans hA
  let D := (M*sqrt S+1)*cosh (M*sqrt S)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (cosh_pos _).le
  let K := (2*D)/(p*sqrt p)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hRoot : 0 < sqrt p := sqrt_pos.2 hp₀
  have hPoint (v : ℝ) (hv : v ∈ Icc a b) :
      |coshAbelKernelDerivative A (p-v)| ≤ K := by
    have hGap : 0 < p-v := sub_pos.mpr (hv.2.trans_lt hbp)
    have hHalf : p/2 ≤ p-v := by linarith only [hp,hv.2]
    have hHalfRoot : sqrt p/2 ≤ sqrt (p-v) := by
      apply (sq_le_sq₀ (by positivity) (sqrt_nonneg (p-v))).1
      rw [div_pow,sq_sqrt hp₀.le,sq_sqrt hGap.le]
      linarith only [hHalf,hp₀]
    have hArg : p-v ≤ S := (sub_le_self _ (ha.le.trans hv.1)).trans hS
    have hDen : (p*sqrt p)/2 ≤ 2*(p-v)*sqrt (p-v) := calc
      _ = p*(sqrt p/2) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hHalf]) hHalfRoot (by positivity) (by positivity)
    refine (coshAbelKernelDerivative_bound hA hM hGap hArg).trans ?_
    calc
      _ ≤ D/((p*sqrt p)/2) := div_le_div_of_nonneg_left hD (by positivity) hDen
      _ = K := by dsimp only [K]; ring
  let k (v : ℝ) := coshAbelKernelDerivative A (p-v)
  have hk : ContinuousOn k (Icc a b) := by
    intro v hv
    have hgap := sub_pos.mpr (hv.2.trans_lt hbp)
    let G (v : ℝ) := p-v
    have hG : Continuous G := continuous_const.sub continuous_id
    have hR : ContinuousAt (fun v => sqrt (G v)) v := continuous_sqrt.continuousAt.comp hG.continuousAt
    have hL : ContinuousAt (fun v => A*sqrt (G v)) v := hR.const_mul A
    have hn := (hL.mul (Real.continuous_sinh.continuousAt.comp hL)).sub (Real.continuous_cosh.continuousAt.comp hL)
    have hd := (hG.continuousAt.const_mul (2:ℝ)).mul hR
    exact (hn.div hd (by change 2*(p-v)*sqrt (p-v) ≠ 0; positivity)).continuousWithinAt
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hI : |∫ v in a..b,F v*k v| ≤ K*(∫ v in a..b, |F v|) := calc
    _ ≤ ∫ v in a..b, |F v*k v| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun v => F v*k v) hab
    _ ≤ ∫ v in a..b,K*|F v| := by
      apply intervalIntegral.integral_mono_on hab
        ((hFc.continuousOn.mul hk).abs.intervalIntegrable_of_Icc hab)
        ((hFc.abs.const_mul K).intervalIntegrable _ _)
      intro v hv
      change |F v*k v| ≤ K*|F v|
      rw [abs_mul,mul_comm K]
      exact mul_le_mul_of_nonneg_left (hPoint v hv) (abs_nonneg _)
    _ = _ := intervalIntegral.integral_const_mul _ _
  rw [inverseCosineAbel_far_eq ha hab hbp hF hF' haF hbF hs A,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  exact (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr Real.pi_pos.le)).trans_eq (by dsimp only [K,D]; ring)
end
end H1.ShortC2
end
/- H1S1ParametricInterval -/
section
open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology
namespace H1.ShortC2
noncomputable section
universe u
variable {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private def parameterDerivative (F : H × ℝ → E) (z : H × ℝ) : H →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ H ℝ)
private theorem parameterDerivative_contDiffOn {H E : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : H × ℝ → E} {S : Set (H × ℝ)} (hS : IsOpen S)
    {n : ℕ} (hF : ContDiffOn ℝ (n+1:ℕ) F S) : ContDiffOn ℝ (n:ℕ) (parameterDerivative F) S := by
  let pre := (ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip (ContinuousLinearMap.inl ℝ H ℝ)
  exact pre.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
private theorem intervalIntegrable_parameter_slice {H E : Type u} [NormedAddCommGroup H] [NormedAddCommGroup E] {F : H × ℝ → E} {S : Set (H × ℝ)}
    (hF : ContinuousOn F S) {a b : ℝ} {x : H} (hx : ∀ t ∈ uIcc a b, (x,t) ∈ S) :
    IntervalIntegrable (fun t => F (x,t)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn hx).intervalIntegrable
private theorem hasFDerivAt_parameter_interval {F : H × ℝ → E} {s : Set H} {S : Set (H × ℝ)}
    {a b : ℝ} (hs : IsOpen s) (hS : IsOpen S) (hbox : s ×ˢ uIcc a b ⊆ S)
    (hF : ContDiffOn ℝ 1 F S) {x : H} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t in a..b,F (y,t)) (∫ t in a..b,parameterDerivative F (x,t)) x := by
  let D := parameterDerivative F
  have hD : ContinuousOn D S := (parameterDerivative_contDiffOn hS (n := 0) (by simpa using hF)).continuousOn
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.1 (hs.mem_nhds hx)
  let ρ := r/2
  have hρ : 0 < ρ := half_pos hr
  have hclosed : closedBall x ρ ⊆ s := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hprod : closedBall x ρ ×ˢ uIcc a b ⊆ S := fun z hz => hbox ⟨hclosed hz.1,hz.2⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x ρ).prod isCompact_uIcc).exists_bound_of_continuousOn (hD.mono hprod)
  have hFint (y : H) (hy : y ∈ s) : IntervalIntegrable (fun t => F (y,t)) volume a b :=
    intervalIntegrable_parameter_slice hF.continuousOn (fun _ ht => hbox ⟨hy,ht⟩)
  have hDint : IntervalIntegrable (fun t => D (x,t)) volume a b :=
    intervalIntegrable_parameter_slice hD (fun _ ht => hbox ⟨hx,ht⟩)
  have hSlice (y : H) (hy : y ∈ s) (t : ℝ) (ht : t ∈ uIcc a b) :
      HasFDerivAt (fun z => F (z,t)) (D (y,t)) y := by
    let i := ContinuousLinearMap.inl ℝ H ℝ
    have hi : HasFDerivAt (fun z : H => (z,t)) i y := by
      simpa [i] using! (i.hasFDerivAt (x := y)).add_const ((0:H),t)
    have hmem := hbox (show (y,t) ∈ s ×ˢ uIcc a b from ⟨hy,ht⟩)
    have h := ((hF.differentiableOn (by norm_num) _ hmem).differentiableAt (hS.mem_nhds hmem)).hasFDerivAt
    exact h.comp y hi
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x ρ) (bound := fun _ => M)
    (ball_mem_nhds _ hρ) _ (hFint x hx) (intervalIntegrable_iff.1 hDint).aestronglyMeasurable
    _ (continuous_const.intervalIntegrable a b) _
  · filter_upwards [ball_mem_nhds x hρ] with y hy
    exact (intervalIntegrable_iff.1 (hFint y (hclosed (ball_subset_closedBall hy)))).aestronglyMeasurable
  · exact Eventually.of_forall (fun t ht y hy => hM (y,t) ⟨ball_subset_closedBall hy,uIoc_subset_uIcc ht⟩)
  · exact Eventually.of_forall (fun t ht y hy =>
      hSlice y (hclosed (ball_subset_closedBall hy)) t (uIoc_subset_uIcc ht))
theorem contDiffOn_parameter_interval (n : ℕ) {a b : ℝ} {s : Set H} (hs : IsOpen s) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : H × ℝ → E} {S : Set (H × ℝ)}, IsOpen S → s ×ˢ uIcc a b ⊆ S →
      ContDiffOn ℝ (n+1:ℕ) F S → ContDiffOn ℝ (n:ℕ) (fun y => ∫ t in a..b,F (y,t)) s := by
  induction n with
  | zero =>
    intro E _ _ _ F S hS hbox hF
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_parameter_interval hs hS hbox (by simpa using hF) hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro E _ _ _ F S hS hbox hF
    have hDer (x : H) (hx : x ∈ s) := hasFDerivAt_parameter_interval hs hS hbox
      (hF.of_le (by exact_mod_cast (show 1 ≤ n+1+1 by omega))) hx
    have hD : ContDiffOn ℝ (n+1:ℕ) (parameterDerivative F) S := parameterDerivative_contDiffOn hS hF
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hDer x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (ih hS hbox hD).congr (fun x hx => (hDer x hx).fderiv)
end
end H1.ShortC2
end
/- H1S1AbelSmoothScale -/
section
open Function MeasureTheory Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def scaledAbelSource (F : ℝ → ℝ) (X p : ℝ) : ℝ := F (p/X^2)/X
def scaledAbelSourceDeriv (F' : ℝ → ℝ) (X p : ℝ) : ℝ := F' (p/X^2)/X^3
theorem scaledAbelSource_mass (F : ℝ → ℝ) {X : ℝ} (hX : 0 < X) (a b : ℝ) :
    (∫ p in X^2*a..X^2*b, |scaledAbelSource F X p|) = X*(∫ p in a..b, |F p|) := by
  let G (p : ℝ) := |scaledAbelSource F X p|
  have hX₂ := sq_pos_of_pos hX
  change (∫ p in X^2*a..X^2*b,G p) = _
  have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b) G hX₂.ne'
  rw [show (∫ p in X^2*a..X^2*b,G p) = X^2*(∫ p in a..b,G (X^2*p)) by
    rw [hsub,smul_eq_mul]; field_simp [hX.ne']]
  have hG (p : ℝ) : G (X^2*p) = X⁻¹*|F p| := by
    unfold G scaledAbelSource
    rw [show X^2*p/X^2 = p by field_simp [hX.ne'],abs_div,abs_of_pos hX,div_eq_inv_mul]
  simp_rw [hG]
  rw [intervalIntegral.integral_const_mul]
  field_simp [hX.ne']
theorem hasDerivAt_scaledAbelSource {F F' : ℝ → ℝ}
    (hF : ∀ p, HasDerivAt F (F' p) p) {X : ℝ} (hX : 0 < X) (p : ℝ) :
    HasDerivAt (scaledAbelSource F X) (scaledAbelSourceDeriv F' X p) p := by
  have h := ((hF (p/X^2)).comp p ((hasDerivAt_id p).div_const (X^2))).div_const X
  have he : F' (p/X^2)*(1/X^2)/X = scaledAbelSourceDeriv F' X p := by
    unfold scaledAbelSourceDeriv
    field_simp [hX.ne']
  simpa only [scaledAbelSource,Function.comp_def,id_eq] using! h.congr_deriv he
theorem scaledAbelSource_zero_off {F : ℝ → ℝ} {a b X p : ℝ} (hX : 0 < X)
    (hF : ∀ v ∉ Icc a b, F v = 0) (hp : p ∉ Icc (X^2*a) (X^2*b)) : F (p/X^2) = 0 := by
  apply hF
  rintro ⟨hl,hr⟩
  have hX₂ := sq_pos_of_pos hX
  exact hp ⟨by simpa only [mul_comm a] using (le_div_iff₀ hX₂).1 hl,
    by simpa only [mul_comm b] using (div_le_iff₀ hX₂).1 hr⟩
theorem inverseCosineAbel_on_source_scale {X p : ℝ} (hX : 0 < X)
    (F' : ℝ → ℝ) (A : ℝ) :
    inverseCosineAbel (scaledAbelSourceDeriv F' X) A (X^2*p) =
      X⁻¹^2 * inverseCosineAbel F' (A*X) p := by
  rw [inverseCosineAbel,inverseCosineAbel,sqrt_mul (sq_nonneg X),sqrt_sq hX.le]
  have h (v : ℝ) : scaledAbelSourceDeriv F' X (X^2*p*(1-v^2))*cosh (A*(X*sqrt p)*v) =
      (X^3)⁻¹*(F' (p*(1-v^2))*cosh (A*X*sqrt p*v)) := by
    unfold scaledAbelSourceDeriv
    rw [show X^2*p*(1-v^2)/X^2 = p*(1-v^2) by field_simp [hX.ne'],
      show A*(X*sqrt p)*v = A*X*sqrt p*v by ring]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  let J := ∫ v in (0:ℝ)..1,F' (p*(1-v^2))*cosh (A*X*sqrt p*v)
  change (2*(X*sqrt p)/π)*((X^3)⁻¹*J) = X⁻¹^2*((2*sqrt p/π)*J)
  field_simp [hX.ne']
private theorem coshAbelKernelDerivative_on_scale {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    (A : ℝ) : coshAbelKernelDerivative A (t^2*p) =
      (t^3)⁻¹*coshAbelKernelDerivative (A*t) p := by
  unfold coshAbelKernelDerivative
  rw [sqrt_mul (sq_nonneg t),sqrt_sq ht.le,show A*(t*sqrt p) = A*t*sqrt p by ring]
  field_simp [ht.ne',hp.ne',(sqrt_pos.2 hp).ne']
def farAbelProfile (F : ℝ → ℝ) (a b θ A p : ℝ) : ℝ :=
  π⁻¹ * ∫ v in a..b, F v*coshAbelKernelDerivative A (p-θ*v)
theorem inverseCosineAbel_on_far_scale {F F' : ℝ → ℝ} {a b X t p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) (ht : 0 < t)
    (hp : (X/t)^2*b < p) (hF : ∀ v, HasDerivAt F (F' v) v) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ v ∉ Icc a b, F' v = 0) (A : ℝ) :
    inverseCosineAbel (scaledAbelSourceDeriv F' X) A (t^2*p) =
      X/t^3 * farAbelProfile F a b ((X/t)^2) (A*t) p := by
  have hX₂ : 0 < X^2 := sq_pos_of_pos hX
  have ht₂ : 0 < t^2 := sq_pos_of_pos ht
  have hXT (v : ℝ) : t^2*((X/t)^2*v) = X^2*v := by field_simp [ht.ne']
  have hbp : X^2*b < t^2*p := by
    rw [← hXT]
    exact mul_lt_mul_of_pos_left hp ht₂
  have he (v : ℝ) : X^2*v/X^2 = v := by field_simp [hX.ne']
  have hFs (v : ℝ) (hv : v ∉ Icc (X^2*a) (X^2*b)) : scaledAbelSourceDeriv F' X v = 0 := by
    simp only [scaledAbelSourceDeriv,scaledAbelSource_zero_off hX hs hv,zero_div]
  have hFc : Continuous (scaledAbelSourceDeriv F' X) :=
    (hF'.comp (continuous_id.div_const _)).div_const _
  rw [inverseCosineAbel_far_eq (mul_pos hX₂ ha) (mul_le_mul_of_nonneg_left hab hX₂.le) hbp
    (hasDerivAt_scaledAbelSource hF hX) hFc
    (by simp only [scaledAbelSource,he,haF,zero_div])
    (by simp only [scaledAbelSource,he,hbF,zero_div]) hFs]
  let G (v : ℝ) := scaledAbelSource F X v*coshAbelKernelDerivative A (t^2*p-v)
  change π⁻¹*(∫ v in X^2*a..X^2*b,G v) = _
  have hsub := intervalIntegral.integral_comp_mul_left (a := a) (b := b) G hX₂.ne'
  rw [show (∫ v in X^2*a..X^2*b,G v) = X^2*(∫ v in a..b,G (X^2*v)) by
    rw [hsub,smul_eq_mul]; field_simp [hX.ne']]
  have hG : (∫ v in a..b,G (X^2*v)) =
      ∫ v in a..b, (X*t^3)⁻¹*(F v*coshAbelKernelDerivative (A*t) (p-(X/t)^2*v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    have hvb : v ≤ b := (uIcc_of_le hab ▸ hv).2
    have hgap : 0 < p-(X/t)^2*v := sub_pos.2
      ((mul_le_mul_of_nonneg_left hvb (sq_nonneg _)).trans_lt hp)
    change F ((X^2*v)/X^2)/X*coshAbelKernelDerivative A (t^2*p-X^2*v) = _
    rw [he,← hXT v,← mul_sub,coshAbelKernelDerivative_on_scale ht hgap]
    ring
  rw [hG,intervalIntegral.integral_const_mul,farAbelProfile]
  field_simp [hX.ne',ht.ne']
end
end H1.ShortC2
end
/- H1S1AbelForwardScale -/
section
open Real Set Function MeasureTheory
namespace H1.ShortC2
noncomputable section
def forwardCosineAbel (F : ℝ → ℝ) (A T : ℝ) : ℝ :=
  T*∫ p in (0:ℝ)..(T^2), F p*cosineAbelKernel A (T^2-p)
def forwardCosineAbel_regular (F : ℝ → ℝ) (A T : ℝ) : ℝ :=
  2*T^2*∫ z in (0:ℝ)..1,F (T^2*(1-z^2))*cos (A*T*z)
theorem forwardCosineAbel_eq_regular {T : ℝ} (hT : 0 < T) (F : ℝ → ℝ) (A : ℝ) :
    forwardCosineAbel F A T = forwardCosineAbel_regular F A T := by
  unfold forwardCosineAbel forwardCosineAbel_regular
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := T^2)
    (fun p => F p*cosineAbelKernel A (T^2-p)) (T^2)
  simp only [sub_self,sub_zero,sub_sub_cancel] at hrev
  rw [← hrev]
  let G (z : ℝ) := F (T^2-z)*cosineAbelKernel A z
  change T*(∫ z in (0:ℝ)..(T^2),G z) = _
  have hder (z : ℝ) : HasDerivAt (fun w : ℝ => w^2) (2*z) z := by
    simpa only [show (2:ℕ)-1 = 1 by decide,pow_one,Nat.cast_ofNat] using hasDerivAt_pow 2 z
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) (a := 0) (b := T)
    (f := fun z : ℝ => z^2) (f' := fun z : ℝ => 2*z) (continuous_id.pow 2).continuousOn
    (fun z _ => hder z) (fun z hz => by
      rw [min_eq_left hT.le,max_eq_right hT.le] at hz
      exact mul_nonneg (by norm_num) hz.1.le)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  have hG : (∫ z in (0:ℝ)..T,G (z^2)*(2*z)) =
      ∫ z in (0:ℝ)..T, 2*(F (T^2-z^2)*cos (A*z)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hT.le
    intro z hz
    have hz' : 0 < z := hz.1
    change (F (T^2-z^2)*((sqrt (z^2))⁻¹*cos (A*sqrt (z^2))))*(2*z) = _
    rw [sqrt_sq hz'.le]
    field_simp [hz'.ne'] <;> ring
  simp only [Function.comp_apply] at h
  rw [← h,hG,intervalIntegral.integral_const_mul]
  let J (z : ℝ) := F (T^2-z^2)*cos (A*z)
  have he : (∫ z in (0:ℝ)..T,J z) = T*(∫ z in (0:ℝ)..1,J (T*z)) := by
    simpa only [mul_zero,mul_one] using
      (intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := T) (f := J)).symm
  change T*(2*(∫ z in (0:ℝ)..T,J z)) = _
  rw [he]
  have he' : (∫ z in (0:ℝ)..1,J (T*z)) = ∫ z in (0:ℝ)..1,F (T^2*(1-z^2))*cos (A*T*z) := by
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only [J]
    rw [show T^2-(T*z)^2=T^2*(1-z^2) by ring,show A*(T*z)=A*T*z by ring]
  rw [he']
  ring
theorem forwardCosineAbel_on_source_scale {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (F : ℝ → ℝ) (A : ℝ) :
    forwardCosineAbel (fun p => F (p/X^2)/X^2) A (X*T) = forwardCosineAbel_regular F (A*X) T := by
  rw [forwardCosineAbel_eq_regular (mul_pos hX hT)]
  unfold forwardCosineAbel_regular
  have h (z : ℝ) : F ((X*T)^2*(1-z^2)/X^2)/X^2*cos (A*(X*T)*z) =
      (X^2)⁻¹*(F (T^2*(1-z^2))*cos ((A*X)*T*z)) := by
    rw [show (X*T)^2*(1-z^2)/X^2=T^2*(1-z^2) by field_simp [hX.ne'],
      show A*(X*T)*z=(A*X)*T*z by ring]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
  let J := ∫ z in (0:ℝ)..1,F (T^2*(1-z^2))*cos ((A*X)*T*z)
  change 2*(X*T)^2*((X^2)⁻¹*J) = 2*T^2*J
  field_simp [hX.ne'] <;> ring
def forwardCosineAbel_far (F : ℝ → ℝ) (a b θ A T : ℝ) : ℝ :=
  T*∫ v in a..b,F v*cosineAbelKernel A (T^2-θ*v)
theorem forwardCosineAbel_on_far_scale {X t T a b : ℝ} (hX : 0 < X) (ht : 0 < t) (hT : 0 < T)
    (ha : 0 < a) (hab : a ≤ b) (hGap : (X/t)^2*b < T^2)
    (F : ℝ → ℝ) (hF : ∀ u ∉ Icc a b, F u = 0) (A : ℝ) :
    forwardCosineAbel (fun p => F (p/X^2)/X^2) A (t*T) =
      forwardCosineAbel_far F a b ((X/t)^2) (A*t) T := by
  have hX₂ := sq_pos_of_pos hX
  have ht₂ := sq_pos_of_pos ht
  have hXT (v : ℝ) : t^2*((X/t)^2*v) = X^2*v := by field_simp [ht.ne']
  have hEnd : X^2*b ≤ (t*T)^2 := by
    rw [← hXT, mul_pow]
    exact mul_le_mul_of_nonneg_left hGap.le ht₂.le
  let G (p : ℝ) := F (p/X^2)/X^2*cosineAbelKernel A ((t*T)^2-p)
  have hcut : (∫ p in (0:ℝ)..(t*T)^2,G p) = ∫ p in X^2*a..X^2*b,G p := by
    have h₁ := (mul_pos hX₂ ha).le
    have h₂ := mul_le_mul_of_nonneg_left hab hX₂.le
    rw [intervalIntegral.integral_of_le (sq_nonneg _),intervalIntegral.integral_of_le h₂,
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc h₁ hEnd)
    intro p hp
    simp only [G,scaledAbelSource_zero_off hX hF hp.2,zero_div,zero_mul]
  unfold forwardCosineAbel forwardCosineAbel_far
  change t*T*(∫ p in (0:ℝ)..(t*T)^2,G p) = _
  rw [hcut,← intervalIntegral.mul_integral_comp_mul_left (c := X^2) (f := G)]
  have h (v : ℝ) (hv : v ∈ uIcc a b) : G (X^2*v) =
      (X^2*t)⁻¹*(F v*cosineAbelKernel (A*t) (T^2-(X/t)^2*v)) := by
    have hvb := (uIcc_of_le hab ▸ hv).2
    have hp : 0 < T^2-(X/t)^2*v := sub_pos.2
      ((mul_le_mul_of_nonneg_left hvb (sq_nonneg _)).trans_lt hGap)
    change F ((X^2*v)/X^2)/X^2*cosineAbelKernel A ((t*T)^2-X^2*v) = _
    rw [show X^2*v/X^2=v by field_simp [hX.ne'],mul_pow,← hXT v,← mul_sub]
    unfold cosineAbelKernel abelKernel
    rw [sqrt_mul (sq_nonneg t),sqrt_sq ht.le,show A*(t*sqrt (T^2-(X/t)^2*v)) = A*t*sqrt (T^2-(X/t)^2*v) by ring]
    field_simp [hX.ne',ht.ne',(sqrt_pos.2 hp).ne']
    <;> ring
  rw [intervalIntegral.integral_congr h,intervalIntegral.integral_const_mul]
  field_simp [hX.ne',ht.ne']
  <;> ring
end
end H1.ShortC2
end
/- H1ABackGramJacobian -/
section
noncomputable section
namespace H1Head.BFI
def gramBranchSign (right : Bool) : ℝ :=
  if right then 1 else -1
private theorem gramBranchSign_sq (right : Bool) : gramBranchSign right ^ 2 = 1 := by
  cases right <;> norm_num [gramBranchSign]
private theorem gramBranchSign_abs (right : Bool) : |gramBranchSign right| = 1 := by
  cases right <;> norm_num [gramBranchSign]
def gramSecondHeight (A B ξ : ℝ) : ℝ :=
  A / (ξ ^ 2 + B ^ 2)
def gramInverseBranch (A B : ℝ) (right : Bool) (v : ℝ) : ℝ :=
  gramBranchSign right * Real.sqrt (A / v - B ^ 2)
def gramInverseDerivative (A B : ℝ) (right : Bool) (v : ℝ) : ℝ :=
  gramBranchSign right * ((-A / v ^ 2) / (2 * Real.sqrt (A / v - B ^ 2)))
private theorem gramRadicand_pos {A B v : ℝ} (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) : 0 < A / v - B ^ 2 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hv.1).2
  simpa only [mul_comm] using (lt_div_iff₀ (by positivity : 0 < B ^ 2)).1 hv.2
theorem gramInverseBranch_hasDerivAt {A B v : ℝ} (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    HasDerivAt (gramInverseBranch A B right) (gramInverseDerivative A B right v) v := by
  have hinner : HasDerivAt (fun t : ℝ => A / t - B ^ 2) (-A / v ^ 2) v := by
    have hquot : HasDerivAt (fun t : ℝ => A / t) ((0 * v - A * 1) / v ^ 2) v :=
      (hasDerivAt_const v A).div (hasDerivAt_id v) hv.1.ne'
    have hsub : HasDerivAt (fun t : ℝ => A / t - B ^ 2) ((0 * v - A * 1) / v ^ 2) v :=
      hquot.sub_const (B ^ 2)
    simpa only [zero_mul, mul_one, zero_sub] using hsub
  exact (hinner.sqrt (gramRadicand_pos hB hv).ne').const_mul (gramBranchSign right)
theorem gramInverseDerivative_abs {A B v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    |gramInverseDerivative A B right v| =
      (A / v ^ 2) / (2 * Real.sqrt (A / v - B ^ 2)) := by
  have hden : 0 ≤ 2 * Real.sqrt (A / v - B ^ 2) := by positivity
  simp only [gramInverseDerivative, abs_mul (gramBranchSign right), gramBranchSign_abs,
    one_mul, abs_div, abs_neg, abs_of_nonneg hA.le, abs_of_nonneg (sq_nonneg v),
    abs_of_nonneg hden]
theorem gramSecondHeight_inverseBranch {A B v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : v ∈ Set.Ioo 0 (A / B ^ 2)) (right : Bool) :
    gramSecondHeight A B (gramInverseBranch A B right v) = v := by
  have hsq : gramInverseBranch A B right v ^ 2 = A / v - B ^ 2 := by
    rw [gramInverseBranch, mul_pow, gramBranchSign_sq,
      Real.sq_sqrt (gramRadicand_pos hB hv).le, one_mul]
  rw [gramSecondHeight, hsq, sub_add_cancel]
  field_simp [hA.ne', hv.1.ne']
def gramHalfLine (right : Bool) : Set ℝ :=
  if right then Set.Ioi 0 else Set.Iio 0
theorem gramInverseBranch_image {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (right : Bool) :
    gramInverseBranch A B right '' Set.Ioo 0 (A / B ^ 2) = gramHalfLine right := by
  ext ξ
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hp : 0 < Real.sqrt (A / v - B ^ 2) :=
      Real.sqrt_pos.2 (gramRadicand_pos hB hv)
    cases right <;> simp [gramHalfLine, gramInverseBranch, gramBranchSign, hp]
  · intro hξ
    have hξ0 : ξ ≠ 0 := by
      cases right
      · exact (show ξ < 0 by simpa [gramHalfLine] using hξ).ne
      · exact (show 0 < ξ by simpa [gramHalfLine] using hξ).ne'
    have hden : 0 < ξ ^ 2 + B ^ 2 := by positivity
    have hsq : B ^ 2 < ξ ^ 2 + B ^ 2 := lt_add_of_pos_left _ (sq_pos_of_ne_zero hξ0)
    let v := gramSecondHeight A B ξ
    have hv : v ∈ Set.Ioo 0 (A / B ^ 2) := by
      refine ⟨div_pos hA hden, ?_⟩
      unfold v gramSecondHeight
      exact div_lt_div_of_pos_left hA (by positivity) hsq
    have hr : A / v - B ^ 2 = ξ ^ 2 := by
      dsimp [v, gramSecondHeight]
      field_simp [hA.ne', hden.ne']
      <;> ring
    refine ⟨v, hv, ?_⟩
    rw [gramInverseBranch, hr, Real.sqrt_sq_eq_abs]
    cases right
    · have hn : ξ < 0 := by simpa [gramHalfLine] using hξ
      simp [gramBranchSign, abs_of_neg hn]
    · have hp : 0 < ξ := by simpa [gramHalfLine] using hξ
      simp [gramBranchSign, abs_of_pos hp]
theorem gramInverseBranch_injOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (right : Bool) :
    Set.InjOn (gramInverseBranch A B right) (Set.Ioo 0 (A / B ^ 2)) := by
  intro v hv w hw heq
  calc
    v = gramSecondHeight A B (gramInverseBranch A B right v) :=
      (gramSecondHeight_inverseBranch hA hB hv right).symm
    _ = gramSecondHeight A B (gramInverseBranch A B right w) :=
      congrArg (gramSecondHeight A B) heq
    _ = w := gramSecondHeight_inverseBranch hA hB hw right
def gramScale (n m c : ℝ) : ℝ :=
  Real.sqrt (n * m) / c
theorem gramScale_sq {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) :
    gramScale n m c ^ 2 = n * m / c ^ 2 := by
  rw [gramScale, div_pow, Real.sq_sqrt (mul_nonneg hn.le hm.le)]
theorem gramRadialRange_top {n m c u : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hc : 0 < c) (hu : 0 < u) :
    (m * u / n) / (c * u / n) ^ 2 = gramScale n m c ^ 2 / u := by
  rw [gramScale_sq hn hm]
  field_simp [hn.ne', hc.ne', hu.ne']
  <;> ring
theorem gramScaledBranch_eq {n m c u v : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (right : Bool) :
    gramInverseBranch (m * u / n) (c * u / n) right v =
      gramBranchSign right * (Real.sqrt (m / n) * Real.sqrt (u / v) *
        Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by
  have hr : (m * u / n) / v - (c * u / n) ^ 2 =
      (m / n) * (u / v) * (1 - u * v / gramScale n m c ^ 2) := by
    rw [gramScale_sq hn hm]
    field_simp [hn.ne', hm.ne', hc.ne', hv.ne']
    <;> ring
  rw [gramInverseBranch, hr, Real.sqrt_mul (by positivity : 0 ≤ (m / n) * (u / v)),
    Real.sqrt_mul (div_nonneg hm.le hn.le)]
private theorem gramSqrtScale_mul {n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt (m / n) * Real.sqrt (n * m) = m := by
  rw [← Real.sqrt_mul (div_nonneg hm.le hn.le)]
  have h : (m / n) * (n * m) = m ^ 2 := by
    field_simp [hn.ne']
  rw [h, Real.sqrt_sq hm.le]
private theorem gramSqrtRatio_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v * Real.sqrt (u / v) = Real.sqrt (u * v) := by
  calc
    _ = Real.sqrt (v ^ 2) * Real.sqrt (u / v) := by rw [Real.sqrt_sq hv.le]
    _ = Real.sqrt (v ^ 2 * (u / v)) := (Real.sqrt_mul (sq_nonneg v) _).symm
    _ = _ := by
      congr 1
      field_simp [hv.ne']
      <;> ring
theorem gramScaledBranch_absDeriv_density {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u)) (right : Bool) :
    (n / (u ^ 2 * Real.sqrt (n * m))) *
       |gramInverseDerivative (m * u / n) (c * u / n) right v| =
      1 / (2 * (u * v) * Real.sqrt (u * v) *
        Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by
  have hvtop : v ∈ Set.Ioo 0 ((m * u / n) / (c * u / n) ^ 2) := by
    rwa [gramRadialRange_top hn hm hc hu]
  have hv0 := hv.1
  have hT : 0 < gramScale n m c ^ 2 := by rw [gramScale_sq hn hm]; positivity
  have hz : 0 < 1 - u * v / gramScale n m c ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hT).2
    simpa only [mul_comm, one_mul] using (lt_div_iff₀ hu).1 hv.2
  let w := Real.sqrt (1 - u * v / gramScale n m c ^ 2)
  have hw : 0 < w := Real.sqrt_pos.2 hz
  have hρ : 0 < Real.sqrt (u / v) := by positivity
  have hμ : 0 < Real.sqrt (m / n) := by positivity
  have hnm : 0 < Real.sqrt (n * m) := by positivity
  have hr :
      Real.sqrt ((m * u / n) / v - (c * u / n) ^ 2) =
        Real.sqrt (m / n) * Real.sqrt (u / v) * w := by
    simpa only [gramInverseBranch, gramBranchSign, if_true, one_mul, w] using
      gramScaledBranch_eq hn hm hc hu hv0 true
  rw [gramInverseDerivative_abs (by positivity) (by positivity) hvtop, hr,
    ← gramSqrtRatio_mul hu hv0]
  change n / (u ^ 2 * Real.sqrt (n * m)) *
      (((m * u / n) / v ^ 2) / (2 * (Real.sqrt (m / n) * Real.sqrt (u / v) * w))) =
    1 / (2 * (u * v) * (v * Real.sqrt (u / v)) * w)
  calc
    _ = m / (2 * u * v ^ 2 * (Real.sqrt (m / n) * Real.sqrt (n * m)) *
      Real.sqrt (u / v) * w) := by
        field_simp [hn.ne', hu.ne', hv0.ne', hnm.ne', hμ.ne', hρ.ne', hw.ne']
        <;> ring
    _ = _ := by
      rw [gramSqrtScale_mul hn hm]
      field_simp [hm.ne', hu.ne', hv0.ne', hρ.ne', hw.ne']
      <;> ring
end H1Head.BFI
end
end
/- H1ABackGramIntegral -/
section
noncomputable section
open MeasureTheory
namespace H1Head.BFI
theorem gramInverseBranch_integral {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (right : Bool) (g : ℝ → ℂ) :
    (∫ ξ in gramHalfLine right, g ξ) =
      ∫ v in Set.Ioo 0 (A / B ^ 2),
        |gramInverseDerivative A B right v| • g (gramInverseBranch A B right v) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f := gramInverseBranch A B right) (f' := gramInverseDerivative A B right)
    measurableSet_Ioo (fun v hv => (gramInverseBranch_hasDerivAt hB hv right).hasDerivWithinAt)
    (gramInverseBranch_injOn hA hB right) g
  rwa [gramInverseBranch_image hA hB right] at h
theorem gramInverseBranch_phase {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u))
    (right : Bool) (ε₁ ε₂ : ℝ) :
    let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
    let D := ξ ^ 2 + (c * u / n) ^ 2
    ξ / c * (ε₁ * n + ε₂ * m / D) =
      gramBranchSign right * (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
  let A := m * u / n
  let B := c * u / n
  let ξ := gramInverseBranch A B right v
  let D := ξ ^ 2 + B ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hv' : v ∈ Set.Ioo 0 (A / B ^ 2) := by
    have htop : A / B ^ 2 = gramScale n m c ^ 2 / u :=
      gramRadialRange_top hn hm hc hu
    rwa [htop]
  have hvD : A / D = v := gramSecondHeight_inverseBranch hA hB hv' right
  have hprod : v * D = A := (eq_div_iff hD.ne').1 hvD.symm
  have hmd : m / D = n * v / u := by
    apply (div_eq_iff hD.ne').2
    calc
      m = (n / u) * A := by
        dsimp [A]
        field_simp [hn.ne', hu.ne']
      _ = (n * v / u) * D := by
        rw [← hprod]
        ring
  have hnr : n * Real.sqrt (m / n) = Real.sqrt (n * m) := by
    calc
      _ = Real.sqrt (n ^ 2) * Real.sqrt (m / n) := by rw [Real.sqrt_sq hn.le]
      _ = Real.sqrt (n ^ 2 * (m / n)) := (Real.sqrt_mul (sq_nonneg n) _).symm
      _ = _ := by
        congr 1
        field_simp [hn.ne']
  have ht : 0 < gramScale n m c := by unfold gramScale; positivity
  have htr :
      gramScale n m c * Real.sqrt (1 - u * v / gramScale n m c ^ 2) =
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
    calc
      _ = Real.sqrt (gramScale n m c ^ 2) *
          Real.sqrt (1 - u * v / gramScale n m c ^ 2) := by rw [Real.sqrt_sq ht.le]
      _ = Real.sqrt (gramScale n m c ^ 2 *
          (1 - u * v / gramScale n m c ^ 2)) :=
        (Real.sqrt_mul (sq_nonneg (gramScale n m c)) _).symm
      _ = _ := by
        congr 1
        field_simp [ht.ne']
        <;> ring
  have hx :
      n * ξ / c = gramBranchSign right * Real.sqrt (u / v) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by
    change n * gramInverseBranch (m * u / n) (c * u / n) right v / c = _
    rw [gramScaledBranch_eq hn hm hc hu hv.1 right]
    calc
      _ = gramBranchSign right * Real.sqrt (u / v) *
        ((n * Real.sqrt (m / n)) / c *
          Real.sqrt (1 - u * v / gramScale n m c ^ 2)) := by ring
      _ = _ := by
        rw [hnr]
        exact congrArg (fun t => gramBranchSign right * Real.sqrt (u / v) * t) htr
  have hratio : (v / u) * Real.sqrt (u / v) = Real.sqrt (v / u) := by
    have hroot : 0 ≤ (v / u) * Real.sqrt (u / v) :=
      mul_nonneg (div_nonneg hv.1.le hu.le) (Real.sqrt_nonneg _)
    calc
      _ = Real.sqrt (((v / u) * Real.sqrt (u / v)) ^ 2) := by rw [Real.sqrt_sq hroot]
      _ = _ := by
        congr 1
        rw [mul_pow, Real.sq_sqrt (div_nonneg hu.le hv.1.le)]
        field_simp [hu.ne', hv.1.ne']
        <;> ring
  change ξ / c * (ε₁ * n + ε₂ * m / D) = _
  rw [show ε₂ * m / D = ε₂ * (m / D) by ring, hmd]
  calc
    _ = (n * ξ / c) * (ε₁ + ε₂ * (v / u)) := by ring
    _ = gramBranchSign right *
        (ε₁ * Real.sqrt (u / v) + ε₂ * ((v / u) * Real.sqrt (u / v))) *
        Real.sqrt (gramScale n m c ^ 2 - u * v) := by rw [hx]; ring
    _ = _ := by rw [hratio]
theorem gramOscillation_two_signs (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-(x : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  ring
theorem gramBranchCharacters_add {n m c u v : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hv : v ∈ Set.Ioo 0 (gramScale n m c ^ 2 / u))
    (ε₁ ε₂ : ℝ) :
    let θ (right : Bool) :=
      let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
      let D := ξ ^ 2 + (c * u / n) ^ 2
      ξ / c * (ε₁ * n + ε₂ * m / D)
    let E (t : ℝ) := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
    E (θ true) + E (θ false) =
      (2 : ℂ) * (Real.cos
        (2 * Real.pi * ((ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v))) : ℂ) := by
  let θ (right : Bool) :=
    let ξ := gramInverseBranch (m * u / n) (c * u / n) right v
    let D := ξ ^ 2 + (c * u / n) ^ 2
    ξ / c * (ε₁ * n + ε₂ * m / D)
  let E (t : ℝ) := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  let z := (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
    Real.sqrt (gramScale n m c ^ 2 - u * v)
  change E (θ true) + E (θ false) = (2 : ℂ) * (Real.cos (2 * Real.pi * z) : ℂ)
  have hp : θ true = z := by
    simpa [θ, z, gramBranchSign] using
      (gramInverseBranch_phase hn hm hc hu hv true ε₁ ε₂)
  have hm' : θ false = -z := by
    calc
      θ false = gramBranchSign false *
          (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v) :=
        gramInverseBranch_phase hn hm hc hu hv false ε₁ ε₂
      _ = -z := by
        change (-1 : ℝ) * (ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
          Real.sqrt (gramScale n m c ^ 2 - u * v) = -z
        dsimp [z]
        ring
  rw [hp, hm']
  simpa only [E, mul_neg, Complex.ofReal_neg] using
    (gramOscillation_two_signs (2 * Real.pi * z))
end H1Head.BFI
end
end
/- H1ABackGramCosine -/
section
noncomputable section
open MeasureTheory
namespace H1Head.BFI
def gramUnfoldedPhase (n m c ε₁ ε₂ u ξ : ℝ) : ℝ :=
  ξ / c * (ε₁ * n + ε₂ * m / (ξ ^ 2 + (c * u / n) ^ 2))
def gramFourierCharacter (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
def gramUnfoldedIntegrand (n m c ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  (n / (u ^ 2 * Real.sqrt (n * m)) : ℝ) •
    (W u (gramSecondHeight (m * u / n) (c * u / n) ξ) *
      gramFourierCharacter (gramUnfoldedPhase n m c ε₁ ε₂ u ξ))
def gramCosineAngle (n m c ε₁ ε₂ u v : ℝ) : ℝ :=
  2 * Real.pi * ((ε₁ * Real.sqrt (u / v) + ε₂ * Real.sqrt (v / u)) *
    Real.sqrt (gramScale n m c ^ 2 - u * v))
def gramCosineIntegrand (n m c ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  (1 / ((u * v) * Real.sqrt (u * v) *
    Real.sqrt (1 - u * v / gramScale n m c ^ 2)) : ℝ) •
    (W u v * (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ))
theorem gramUnfoldedIntegral_eq_cosine {n m c u : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ)
    (hF : Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)) :
    (∫ ξ : ℝ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) =
      ∫ v in Set.Ioo 0 (gramScale n m c ^ 2 / u),
        gramCosineIntegrand n m c ε₁ ε₂ W u v := by
  let A := m * u / n
  let B := c * u / n
  let T := gramScale n m c
  let s := Set.Ioo 0 (T ^ 2 / u)
  let f := gramUnfoldedIntegrand n m c ε₁ ε₂ W u
  let F (right : Bool) (v : ℝ) :=
    |gramInverseDerivative A B right v| • f (gramInverseBranch A B right v)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T, gramScale]; positivity
  have htop : A / B ^ 2 = T ^ 2 / u := gramRadialRange_top hn hm hc hu
  have hsplit : (∫ ξ : ℝ, f ξ) =
      (∫ ξ in gramHalfLine true, f ξ) + ∫ ξ in gramHalfLine false, f ξ := by
    have h := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hF
    rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio] at h
    exact h.symm
  have hbranch (right : Bool) : (∫ ξ in gramHalfLine right, f ξ) = ∫ v in s, F right v := by
    simpa only [htop, F, s] using gramInverseBranch_integral hA hB right f
  have hi (right : Bool) : IntegrableOn (F right) s := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (f := gramInverseBranch A B right) (f' := gramInverseDerivative A B right)
      measurableSet_Ioo (fun v hv => (gramInverseBranch_hasDerivAt hB hv right).hasDerivWithinAt)
      (gramInverseBranch_injOn hA hB right) f
    rw [gramInverseBranch_image hA hB right, htop] at h
    exact h.1 hF.integrableOn
  change (∫ ξ : ℝ, f ξ) = ∫ v in s, gramCosineIntegrand n m c ε₁ ε₂ W u v
  rw [hsplit, hbranch true, hbranch false, ← integral_add (hi true) (hi false)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  have hv' : v ∈ Set.Ioo 0 (A / B ^ 2) := by rwa [htop]
  let L := 1 / (2 * (u * v) * Real.sqrt (u * v) * Real.sqrt (1 - u * v / T ^ 2))
  let E (right : Bool) :=
    gramFourierCharacter (gramUnfoldedPhase n m c ε₁ ε₂ u (gramInverseBranch A B right v))
  have hb (right : Bool) : F right v = L • (W u v * E right) := by
    change |gramInverseDerivative A B right v| •
        ((n / (u ^ 2 * Real.sqrt (n * m)) : ℝ) •
          (W u (gramSecondHeight A B (gramInverseBranch A B right v)) * E right)) =
      L • (W u v * E right)
    rw [gramSecondHeight_inverseBranch hA hB hv' right, smul_smul,
      mul_comm |gramInverseDerivative A B right v|]
    exact congrArg (fun sf : ℝ => sf • (W u v * E right))
      (gramScaledBranch_absDeriv_density hn hm hc hu hv right)
  change F true v + F false v = _
  rw [hb true, hb false, ← smul_add, ← mul_add]
  have hchar : E true + E false = (2 : ℂ) *
      (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ) :=
    gramBranchCharacters_add hn hm hc hu hv ε₁ ε₂
  rw [hchar]
  let K := (Real.cos (gramCosineAngle n m c ε₁ ε₂ u v) : ℂ)
  have he : W u v * ((2 : ℂ) * K) = (2 : ℝ) • (W u v * K) := by
    rw [Algebra.smul_def]
    norm_num
    <;> ring
  change L • (W u v * ((2 : ℂ) * K)) = _
  rw [he, smul_smul]
  have hv0 : 0 < v := hv.1
  have hp : 0 < 1 - u * v / T ^ 2 := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (sq_pos_of_pos hT)).2
    simpa only [one_mul, mul_comm u v] using (lt_div_iff₀ hu).1 hv.2
  have hroot : 0 < Real.sqrt (u * v) := by positivity
  have hroot' : 0 < Real.sqrt (1 - u * v / T ^ 2) := Real.sqrt_pos.2 hp
  have hscalar : L * 2 = 1 / ((u * v) * Real.sqrt (u * v) * Real.sqrt (1 - u * v / T ^ 2)) := by
    dsimp [L]
    field_simp [hu.ne', hv0.ne', hroot.ne', hroot'.ne']
    <;> ring
  exact congrArg (fun sf : ℝ => sf • (W u v * K)) hscalar
theorem gramIteratedUnfoldedIntegral_eq_cosine {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ)
    (hF : ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)) :
    (∫ u in Set.Ioi 0, ∫ ξ : ℝ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) =
      ∫ u in Set.Ioi 0, ∫ v in Set.Ioo 0 (gramScale n m c ^ 2 / u),
        gramCosineIntegrand n m c ε₁ ε₂ W u v := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact gramUnfoldedIntegral_eq_cosine hn hm hc hu ε₁ ε₂ W (hF u hu)
theorem gramUnfoldedIntegrand_integrable {n m c u δ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (hδ : 0 < δ)
    (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (hW : Continuous (W u))
    (hWlow : ∀ v < δ, W u v = 0) :
    Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u) := by
  let A := m * u / n
  let B := c * u / n
  let D (ξ : ℝ) := ξ ^ 2 + B ^ 2
  let f := gramUnfoldedIntegrand n m c ε₁ ε₂ W u
  let R := Real.sqrt (A / δ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD0 (ξ : ℝ) : 0 < D ξ := by dsimp [D]; positivity
  have hD : Continuous D := (continuous_id.pow 2).add continuous_const
  have hquot (k : ℝ) : Continuous (fun ξ => k / D ξ) :=
    continuous_const.div hD (fun ξ => (hD0 ξ).ne')
  have hphase : Continuous (gramUnfoldedPhase n m c ε₁ ε₂ u) :=
    (continuous_id.div_const c).mul (continuous_const.add (hquot (ε₂ * m)))
  have hchar : Continuous gramFourierCharacter := by
    unfold gramFourierCharacter
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hcont : Continuous f :=
    ((hW.comp (hquot A)).mul (hchar.comp hphase)).const_smul (n / (u ^ 2 * Real.sqrt (n * m)))
  refine hcont.integrable_of_hasCompactSupport ?_
  have hsub : Function.support f ⊆ Set.Icc (-R) R := by
    intro ξ hξ
    change f ξ ≠ 0 at hξ
    have hv : δ ≤ A / D ξ := by
      by_contra! hh
      have hheight : gramSecondHeight (m * u / n) (c * u / n) ξ = A / D ξ := rfl
      exact hξ (by simp [f, gramUnfoldedIntegrand, hheight, hWlow _ hh])
    have hsq : ξ ^ 2 ≤ A / δ := by
      apply (le_div_iff₀ hδ).2
      calc
        _ ≤ D ξ * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) hδ.le
        _ = δ * D ξ := mul_comm _ _
        _ ≤ A := (le_div_iff₀ (hD0 ξ)).1 hv
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at h
    exact abs_le.mp h
  change IsCompact (closure (Function.support f))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
end H1Head.BFI
end
end
/- H1S1InverseOrbitalProfile -/
section
open Function MeasureTheory Real Set Filter Topology
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
def orbitalAngleScale (ε₁ ε₂ w : ℝ) : ℝ := 2*π*(ε₁*w+ε₂*w⁻¹)
def inverseOrbitalProfile (F' B χ : ℝ → ℝ) (ε₁ ε₂ u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    let p := u*v
    let w := sqrt (u/v)
    (2*p*sqrt p*B w*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p:ℝ)
  else 0
theorem inverseOrbitalProfile_zero_of_prod_le {F' B χ : ℝ → ℝ} {a u v : ℝ}
    (hF' : ∀ s ≤ a, F' s = 0) (h : u*v ≤ a) (ε₁ ε₂ : ℝ) :
    inverseOrbitalProfile F' B χ ε₁ ε₂ u v = 0 := by
  unfold inverseOrbitalProfile
  split_ifs <;> simp only [inverseCosineAbel_zero_left h hF',mul_zero,Complex.ofReal_zero]
theorem continuous_inverseOrbitalProfile {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    {a : ℝ} (ha : 0 < a) (hleft : ∀ p ≤ a, F' p = 0) (ε₁ ε₂ : ℝ) :
    Continuous (uncurry (inverseOrbitalProfile F' B χ ε₁ ε₂)) := by
  let P (z : ℝ × ℝ) := z.1*z.2
  let W (z : ℝ × ℝ) := sqrt (z.1/z.2)
  let A (z : ℝ × ℝ) := orbitalAngleScale ε₁ ε₂ (W z)
  let G (z : ℝ × ℝ) := (2*(P z)*sqrt (P z)*B (W z)*χ (P z)*inverseCosineAbel F' (A z) (P z):ℝ)
  have hP : Continuous P := continuous_fst.mul continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : 0 < z.1 ∧ 0 < z.2
  · have hW : ContinuousAt W z := continuous_sqrt.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_snd.continuousAt h.2.ne')
    have hw : W z ≠ 0 := (sqrt_pos.2 (div_pos h.1 h.2)).ne'
    have hA : ContinuousAt A z := (((hW.const_mul ε₁).add ((hW.inv₀ hw).const_mul ε₂)).const_mul _)
    have hb : ContinuousAt (fun z : ℝ × ℝ => inverseCosineAbel F' (A z) (P z)) z :=
      (continuous_inverseCosineAbel hF').continuousAt.comp (hA.prodMk hP.continuousAt)
    have hG : ContinuousAt G z :=
      ((((hP.continuousAt.const_mul 2).mul (continuous_sqrt.continuousAt.comp hP.continuousAt)).mul
        (hB.continuousAt.comp hW)).mul (hχ.continuousAt.comp hP.continuousAt)).mul hb
    refine (Complex.continuous_ofReal.continuousAt.comp (f := G) hG).congr ?_
    have h₁ := continuous_fst.continuousAt (Ioi_mem_nhds h.1)
    have h₂ := continuous_snd.continuousAt (Ioi_mem_nhds h.2)
    filter_upwards [h₁,h₂] with y hy₁ hy₂
    symm
    exact if_pos (show 0 < y.1 ∧ 0 < y.2 from ⟨hy₁,hy₂⟩)
  · have hz : ContinuousAt (fun _ : ℝ × ℝ => (0:ℂ)) z := continuousAt_const
    apply hz.congr
    rcases lt_or_ge z.1 0 with h₁ | h₁
    · filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds h₁)] with y hy
      symm
      exact if_neg (show ¬ (0 < y.1 ∧ 0 < y.2) from fun h => (not_lt_of_gt (show y.1 < 0 from hy)) h.1)
    rcases lt_or_ge z.2 0 with h₂ | h₂
    · filter_upwards [continuous_snd.continuousAt (Iio_mem_nhds h₂)] with y hy
      symm
      exact if_neg (show ¬ (0 < y.1 ∧ 0 < y.2) from fun h => (not_lt_of_gt (show y.2 < 0 from hy)) h.2)
    have he : P z = 0 := by
      rcases le_or_gt z.1 0 with hc | hc
      · change z.1*z.2 = 0
        rw [le_antisymm hc h₁,zero_mul]
      · have hc' : z.2 ≤ 0 := le_of_not_gt fun hc₂ => h ⟨hc,hc₂⟩
        change z.1*z.2 = 0
        rw [le_antisymm hc' h₂,mul_zero]
    have hnear : ∀ᶠ y in 𝓝 z, P y < a := hP.continuousAt (Iio_mem_nhds (he.symm ▸ ha))
    filter_upwards [hnear] with y hy
    exact (inverseOrbitalProfile_zero_of_prod_le hleft hy.le ε₁ ε₂).symm
theorem inverseOrbitalProfile_lower_height {F' B χ : ℝ → ℝ} {a u v : ℝ}
    (ha : 0 < a) (hF' : ∀ s ≤ a, F' s = 0) (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    {ε₁ ε₂ : ℝ} (hnz : inverseOrbitalProfile F' B χ ε₁ ε₂ u v ≠ 0) :
    sqrt a/3 ≤ v := by
  have hpos : 0 < u ∧ 0 < v := by by_contra h; exact hnz (if_neg h)
  have hp : a < u*v := by
    by_contra! h
    exact hnz (inverseOrbitalProfile_zero_of_prod_le hF' h ε₁ ε₂)
  let w := sqrt (u/v)
  have hw : 0 < w := sqrt_pos.2 (div_pos hpos.1 hpos.2)
  have hw' : w ∈ Icc (2:ℝ) 3 := by
    by_contra h
    exact hnz (by simp only [inverseOrbitalProfile,if_pos hpos,show sqrt (u/v) = w from rfl,
      hB w h,mul_zero,zero_mul,Complex.ofReal_zero])
  have he : v = sqrt (u*v)/w := by
    apply (sq_eq_sq₀ hpos.2.le (by positivity)).1
    rw [div_pow,sq_sqrt (mul_pos hpos.1 hpos.2).le,show w^2 = u/v from sq_sqrt (div_pos hpos.1 hpos.2).le]
    field_simp [hpos.1.ne',hpos.2.ne']
  rw [he]
  exact (div_le_div_of_nonneg_right (sqrt_le_sqrt hp.le) (by norm_num : (0:ℝ) ≤ 3)).trans
    (div_le_div_of_nonneg_left (sqrt_nonneg _) hw hw'.2)
theorem inverseOrbitalProfile_strip_pointwise {n m c u p : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hu : 0 < u)
    (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    let w := u/sqrt p
    let A := orbitalAngleScale ε₁ ε₂ w
    u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u) =
      ((2*T*(B w/u)*χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p):ℝ):ℂ) := by
  let T := gramScale n m c
  let w := u/sqrt p
  let A := orbitalAngleScale ε₁ ε₂ w
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  have hRoot : 0 < sqrt p := sqrt_pos.2 hp.1
  have hGap : 0 < sqrt (T^2-p) := sqrt_pos.2 (sub_pos.mpr hp.2)
  have hUV : u*(p/u) = p := by field_simp [hu.ne']
  have hw : sqrt (u/(p/u)) = w := by
    have he : u/(p/u) = u^2/p := by field_simp [hu.ne',hp.1.ne']
    rw [he,sqrt_div (sq_nonneg u),sqrt_sq hu.le]
  have hwi : sqrt ((p/u)/u) = w⁻¹ := by
    rw [div_div,← pow_two,sqrt_div hp.1.le,sqrt_sq hu.le,show w = u/sqrt p from rfl,inv_div]
  have hRad : sqrt (1-p/T^2) = sqrt (T^2-p)/T := by
    rw [show 1-p/T^2 = (T^2-p)/T^2 by field_simp [hT.ne'],
      sqrt_div (sub_nonneg.mpr hp.2.le),sqrt_sq hT.le]
  change _ = ((2*T*(B w/u)*χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p):ℝ):ℂ)
  rw [gramCosineIntegrand,gramCosineAngle,inverseOrbitalProfile,if_pos ⟨hu,div_pos hp.1 hu⟩,
    hUV,hw,hwi,show gramScale n m c = T from rfl,hRad]
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  unfold cosineAbelKernel abelKernel
  rw [show 2*π*((ε₁*w+ε₂*w⁻¹)*sqrt (T^2-p)) = A*sqrt (T^2-p) by
    dsimp only [A,orbitalAngleScale]; ring,
    show orbitalAngleScale ε₁ ε₂ w = A from rfl]
  field_simp [hu.ne',hp.1.ne',hRoot.ne',hGap.ne',hT.ne']
end
end H1.ShortC2
end
/- H1CShortC2GramProduct -/
section
open Function MeasureTheory Set
namespace H1.ShortC2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private theorem integral_Ioo_div_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T c : ℝ} (hc : 0 < c) (G : ℝ → E) :
    (∫ v in Ioo 0 (T/c), G v) = ∫ p in Ioo 0 T, c⁻¹ • G (p/c) := by
  have hinj : Injective (fun p : ℝ => p/c) := by
    intro x y hxy
    calc
      x = (x/c)*c := (div_mul_cancel₀ _ hc.ne').symm
      _ = (y/c)*c := congrArg (fun z : ℝ => z*c) hxy
      _ = y := div_mul_cancel₀ _ hc.ne'
  have himage : (fun p : ℝ => p/c) '' Ioo 0 T = Ioo 0 (T/c) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨div_pos hp.1 hc, div_lt_div_of_pos_right hp.2 hc⟩
    · intro hv
      refine ⟨v*c, ⟨mul_pos hv.1 hc, (lt_div_iff₀ hc).1 hv.2⟩, ?_⟩
      exact mul_div_cancel_right₀ _ hc.ne'
  have heq : (fun p : ℝ => p/c) = fun p => c⁻¹*p := by
    funext p
    rw [div_eq_mul_inv, mul_comm]
  have hder : ∀ p ∈ Ioo 0 T,
      HasDerivWithinAt (fun p : ℝ => p/c) c⁻¹ (Ioo 0 T) p := by
    intro p _
    rw [heq]
    exact (hasDerivAt_const_mul (x := p) c⁻¹).hasDerivWithinAt
  have hh := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder
    hinj.injOn G
  simpa only [himage, abs_of_nonneg (inv_nonneg.2 hc.le)] using hh
private theorem integral_Ioi_mul_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} (ha : 0 < a) (G : ℝ → E) :
    (∫ u in Ioi 0, G u) = ∫ w in Ioi 0, a • G (a*w) := by
  have himage : (fun w : ℝ => a*w) '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mul_pos ha hw
    · intro hu
      refine ⟨u/a, div_pos hu ha, ?_⟩
      change a*(u/a)=u
      rw [mul_comm a, div_mul_cancel₀ _ ha.ne']
  have hh := integral_image_eq_integral_abs_deriv_smul
    (s := Ioi 0) (f' := fun _ => a) measurableSet_Ioi
    (fun w _ => (hasDerivAt_const_mul (x := w) a).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ ha.ne' h) G
  simpa only [himage, abs_of_pos ha] using hh
theorem integral_radial_product_ratio {T : ℝ} (F : ℝ → ℝ → E)
    (hF : Integrable (uncurry fun u p => u⁻¹ • F u (p/u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 T)))) :
    (∫ u in Ioi 0, ∫ v in Ioo 0 (T/u), F u v) =
      ∫ p in Ioo 0 T, ∫ w in Ioi 0,
        w⁻¹ • F (Real.sqrt p*w) (Real.sqrt p/w) := by
  calc
    _ = ∫ u in Ioi 0, ∫ p in Ioo 0 T, u⁻¹ • F u (p/u) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu => integral_Ioo_div_scale hu (F u)
    _ = ∫ p in Ioo 0 T, ∫ u in Ioi 0, u⁻¹ • F u (p/u) :=
      integral_integral_swap hF
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
      let a := Real.sqrt p
      have ha : 0 < a := Real.sqrt_pos.2 hp.1
      have he : a*a=p := Real.mul_self_sqrt hp.1.le
      rw [integral_Ioi_mul_scale ha]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw' : 0 < w := hw
      change a • ((a*w)⁻¹ • F (a*w) (p/(a*w))) = w⁻¹ • F (a*w) (a/w)
      have hscale : a*(a*w)⁻¹=w⁻¹ := by field_simp [ha.ne', hw'.ne']
      have hratio : p/(a*w)=a/w := by
        rw [← he]
        field_simp [ha.ne', hw'.ne']
      rw [smul_smul, hscale, hratio]
end H1.ShortC2
end
/- H1S1InverseOrbitalIntegral -/
section
open Function MeasureTheory Real Set Filter
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
private theorem ae_volume_strip {s : ℝ} :
    ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (0:ℝ) s)),
      p ∈ (Ioi (0:ℝ)) ×ˢ (Ioo (0:ℝ) s) := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)).2
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact ⟨hu,hv⟩
theorem integrable_abel_product_domination {s l r C : ℝ} (hs : 0 ≤ s) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (h : ∀ u ∈ Ioi (0:ℝ), ∀ p ∈ Ioo (0:ℝ) s,
      ‖f (u,p)‖ ≤ ((Icc l r).indicator (fun _ => C) u)*abelKernel (s-p)) :
    Integrable f ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo 0 s))) := by
  have hI : Integrable ((Icc l r).indicator (fun _ => C)) (volume : Measure ℝ) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hA : IntervalIntegrable (fun p => abelKernel (s-p)) volume 0 s := by
    simpa only [sub_self,sub_zero] using ((intervalIntegrable_abelKernel s).comp_sub_left s).symm
  have hA' : Integrable (fun p => abelKernel (s-p)) (volume.restrict (Ioo 0 s)) :=
    hA.1.mono_set Ioo_subset_Ioc_self
  exact ((hI.mono_measure Measure.restrict_le_self).mul_prod hA').mono' hf.aestronglyMeasurable
    (ae_volume_strip.mono fun ⟨u,p⟩ hp => h u hp.1 p hp.2)
private def orbitalCoefficient (F' B χ : ℝ → ℝ) (ε₁ ε₂ w p : ℝ) : ℝ :=
  B w*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p
private def orbitalRatioIntegrand (F' B χ : ℝ → ℝ) (ε₁ ε₂ s w p : ℝ) : ℝ :=
  (orbitalCoefficient F' B χ ε₁ ε₂ w p/w)*cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (s-p)
private theorem measurable_orbitalAngleScale (ε₁ ε₂ : ℝ) : Measurable (orbitalAngleScale ε₁ ε₂) := by
  unfold orbitalAngleScale
  exact measurable_const.mul ((measurable_const.mul measurable_id).add (measurable_const.mul measurable_inv))
private theorem measurable_orbitalCoefficient {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ) (ε₁ ε₂ : ℝ) :
      Measurable (uncurry (orbitalCoefficient F' B χ ε₁ ε₂)) := by
  exact ((hB.measurable.comp measurable_fst).mul (hχ.measurable.comp measurable_snd)).mul
    ((continuous_inverseCosineAbel hF').measurable.comp
      (((measurable_orbitalAngleScale ε₁ ε₂).comp measurable_fst).prodMk measurable_snd))
private theorem measurable_abelKernel_local : Measurable abelKernel := continuous_sqrt.measurable.inv
private theorem norm_cosineAbelKernel_le (A p : ℝ) : ‖cosineAbelKernel A p‖ ≤ abelKernel p := by
  have h₀ : 0 ≤ abelKernel p := inv_nonneg.mpr (sqrt_nonneg _)
  rw [cosineAbelKernel,norm_mul,Real.norm_of_nonneg h₀,Real.norm_eq_abs]
  exact mul_le_of_le_one_right h₀ (abs_cos_le_one _)
private theorem orbitalCoefficient_bound {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    {s : ℝ} (hs : 0 ≤ s) (ε₁ ε₂ : ℝ) :
    ∃ C ≥ 0, ∀ w ∈ Icc (2:ℝ) 3, ∀ p ∈ Icc 0 s,
      ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖ ≤ C := by
  let w₀ (w : ℝ) := max 1 w
  let A (w : ℝ) := orbitalAngleScale ε₁ ε₂ (w₀ w)
  let f (z : ℝ × ℝ) := B z.1*χ z.2*inverseCosineAbel F' (A z.1) z.2
  have hw₀ : Continuous w₀ := continuous_const.max continuous_id
  have hA : Continuous A := by
    exact ((hw₀.const_mul ε₁).add ((hw₀.inv₀ (fun w =>
      (zero_lt_one.trans_le (le_max_left 1 w)).ne')).const_mul ε₂)).const_mul _
  have hf : Continuous f := ((hB.comp continuous_fst).mul (hχ.comp continuous_snd)).mul
    ((continuous_inverseCosineAbel hF').comp ((hA.comp continuous_fst).prodMk continuous_snd))
  have hs' : IsCompact (Icc (2:ℝ) 3 ×ˢ Icc 0 s) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hs'.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun w hw p hp => ?_⟩
  have he : w₀ w = w := max_eq_right ((by norm_num : (1:ℝ) ≤ 2).trans hw.1)
  exact (show ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖ ≤ C from
    by simpa only [f,A,he,orbitalCoefficient] using hC (w,p) ⟨hw,hp⟩).trans (le_max_left _ _)
private theorem integrable_orbitalRatioIntegrand {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {s : ℝ} (hs : 0 ≤ s) (ε₁ ε₂ : ℝ) :
    Integrable (uncurry (orbitalRatioIntegrand F' B χ ε₁ ε₂ s))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) := by
  obtain ⟨C,hC,hBound⟩ := orbitalCoefficient_bound hF' hB hχ hs ε₁ ε₂
  apply integrable_abel_product_domination hs (C := C) (l := 2) (r := 3)
  · have hA := (measurable_orbitalAngleScale ε₁ ε₂).comp (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    have hP : Measurable (fun z : ℝ × ℝ => s-z.2) := measurable_const.sub measurable_snd
    exact ((measurable_orbitalCoefficient hF' hB hχ ε₁ ε₂).div measurable_fst).mul
      ((measurable_abelKernel_local.comp hP).mul (continuous_cos.measurable.comp (hA.mul
        (continuous_sqrt.measurable.comp hP))))
  · intro w hw p hp
    by_cases h : w ∈ Icc (2:ℝ) 3
    · rw [indicator_of_mem h]
      change ‖(orbitalCoefficient F' B χ ε₁ ε₂ w p/w)*cosineAbelKernel _ _‖ ≤ _
      rw [norm_mul,norm_div,Real.norm_of_nonneg hw.le]
      have h' : ‖orbitalCoefficient F' B χ ε₁ ε₂ w p‖/w ≤ C :=
        (div_le_self (norm_nonneg _) ((by norm_num : (1:ℝ) ≤ 2).trans h.1)).trans
          (hBound _ h _ ⟨hp.1.le,hp.2.le⟩)
      exact mul_le_mul h' (norm_cosineAbelKernel_le _ _) (norm_nonneg _) hC
    · simp [orbitalRatioIntegrand,orbitalCoefficient,hBs w h,indicator_of_notMem h]
private theorem integrable_inverseOrbital_strip {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    {F' B χ : ℝ → ℝ} (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {a : ℝ} (ha : 0 < a) (hleft : ∀ p ≤ a, F' p = 0)
    (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    Integrable (uncurry fun u p => u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂
        (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 (T^2)))) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let w (z : ℝ × ℝ) := z.1/sqrt z.2
  let s := T^2
  let A (z : ℝ × ℝ) := orbitalAngleScale ε₁ ε₂ (w z)
  let g (z : ℝ × ℝ) := (2*T/z.1)*orbitalCoefficient F' B χ ε₁ ε₂ (w z) z.2*cosineAbelKernel (A z) (s-z.2)
  obtain ⟨C,hC,hBound⟩ := orbitalCoefficient_bound hF' hB hχ (sq_nonneg T) ε₁ ε₂
  have gInt : Integrable g ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) := by
    apply integrable_abel_product_domination (sq_nonneg T) (C := 2*T/(2*sqrt a)*C)
      (l := 2*sqrt a) (r := 3*sqrt s)
    · have hw : Measurable w := measurable_fst.div (continuous_sqrt.measurable.comp measurable_snd)
      have hA := (measurable_orbitalAngleScale ε₁ ε₂).comp hw
      have hP : Measurable (fun z : ℝ × ℝ => s-z.2) := measurable_const.sub measurable_snd
      exact ((measurable_const.div measurable_fst).mul
        ((measurable_orbitalCoefficient hF' hB hχ ε₁ ε₂).comp (hw.prodMk measurable_snd))).mul
        ((measurable_abelKernel_local.comp hP).mul (continuous_cos.measurable.comp (hA.mul
          (continuous_sqrt.measurable.comp hP))))
    · intro u hu p hp
      have hR : 0 < sqrt p := sqrt_pos.2 hp.1
      have ha' : 0 < sqrt a := sqrt_pos.2 ha
      have hC' : 0 ≤ 2*T/(2*sqrt a)*C := by positivity
      have hInd : 0 ≤ (Icc (2*sqrt a) (3*sqrt s)).indicator (fun _ => (2*T/(2*sqrt a))*C) u :=
        indicator_nonneg (fun _ _ => hC') u
      have hEq : u = w (u,p)*sqrt p := (div_mul_cancel₀ u hR.ne').symm
      by_cases hp' : p ≤ a
      · have h0 (z : ℝ) := inverseCosineAbel_zero_left hp' hleft z
        simp only [g,orbitalCoefficient,h0,mul_zero,zero_mul,norm_zero]
        exact mul_nonneg hInd (inv_nonneg.mpr (sqrt_nonneg _))
      by_cases h : w (u,p) ∈ Icc (2:ℝ) 3
      · have he₁ : 2*sqrt a ≤ u := (mul_le_mul h.1 (sqrt_le_sqrt (le_of_not_ge hp')) ha'.le
          ((by norm_num : (0:ℝ) ≤ 2).trans h.1)).trans_eq hEq.symm
        have he₂ : u ≤ 3*sqrt s := hEq.trans_le (mul_le_mul h.2 (sqrt_le_sqrt hp.2.le) hR.le (by norm_num))
        rw [indicator_of_mem (show u ∈ Icc (2*sqrt a) (3*sqrt s) from ⟨he₁,he₂⟩)]
        change ‖(2*T/u)*orbitalCoefficient F' B χ ε₁ ε₂ (w (u,p)) p*cosineAbelKernel (A (u,p)) (s-p)‖ ≤ _
        rw [norm_mul,norm_mul,Real.norm_of_nonneg (div_nonneg (by positivity : 0 ≤ 2*T) hu.le)]
        have hQ : 2*T/u ≤ 2*T/(2*sqrt a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) he₁
        exact mul_le_mul (mul_le_mul hQ (hBound _ h _ ⟨hp.1.le,hp.2.le⟩) (norm_nonneg _) (by positivity))
          (norm_cosineAbelKernel_le _ _) (norm_nonneg _) (by positivity)
      · simp only [g,orbitalCoefficient,hBs _ h,zero_mul,mul_zero,norm_zero]
        exact mul_nonneg hInd (inv_nonneg.mpr (sqrt_nonneg _))
  refine (Complex.ofRealCLM.integrable_comp gInt).congr (ae_volume_strip.mono fun ⟨u,p⟩ hp => ?_)
  change ((g (u,p):ℝ):ℂ) =
    u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (p/u)
  rw [inverseOrbitalProfile_strip_pointwise hn hm hc hp.1 hp.2]
  simp only [g,w,A,s,orbitalCoefficient]
  congr 1
  ring
private theorem inverseOrbitalProfile_ratio_pointwise {n m c w p : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hw : 0 < w)
    (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) (sqrt p*w) (sqrt p/w) =
      ((2*T*orbitalRatioIntegrand F' B χ ε₁ ε₂ (T^2) w p:ℝ):ℂ) := by
  let T := gramScale n m c
  let r := sqrt p
  have hr : 0 < r := sqrt_pos.2 hp.1
  let u := r*w
  have hu : 0 < u := mul_pos hr hw
  have he : p/u = r/w := by
    rw [← show r^2 = p from sq_sqrt hp.1.le]
    dsimp only [u]
    field_simp [hr.ne',hw.ne']
  have hW : u/r = w := by dsimp only [u]; field_simp [hr.ne']
  have hU : r*u⁻¹ = w⁻¹ := by dsimp only [u]; field_simp [hr.ne',hw.ne']
  change w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u (r/w) = _
  rw [← he, ← hU, ← smul_smul, inverseOrbitalProfile_strip_pointwise hn hm hc hu hp]
  change r • (((2*T*(B (u/r)/u)*χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ (u/r)) p*
    cosineAbelKernel (orbitalAngleScale ε₁ ε₂ (u/r)) (T^2-p):ℝ):ℂ)) = _
  rw [hW,Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp only [orbitalRatioIntegrand,orbitalCoefficient,u]
  field_simp [hr.ne',hw.ne']
  <;> ring
theorem unfoldedGram_inverseOrbital_integrable {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F' B χ : ℝ → ℝ}
    (hF' : Continuous F') (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) (ε₁ ε₂ : ℝ) :
    let W := inverseOrbitalProfile F' B χ ε₁ ε₂
    ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u) := by
  let W := inverseOrbitalProfile F' B χ ε₁ ε₂
  have hW : Continuous (uncurry W) := continuous_inverseOrbitalProfile hF' hB hχ ha hleft ε₁ ε₂
  change ∀ u > 0, Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u)
  intro u hu
  apply gramUnfoldedIntegrand_integrable (δ := sqrt a/3) hn hc hu (div_pos (sqrt_pos.2 ha) (by norm_num))
    ε₁ ε₂ W (hW.comp (continuous_const.prodMk continuous_id))
  intro v hv
  by_contra hnz
  exact (not_le_of_gt hv) (inverseOrbitalProfile_lower_height ha hleft hBs hnz)
theorem unfoldedGram_eq_inverseOrbital_cutoff {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F' B χ : ℝ → ℝ}
    (hF' : Continuous F')
    (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
      (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ) =
      ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*(∫ p in (0:ℝ)..(T^2),
        χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
          cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))):ℝ):ℂ) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let W := inverseOrbitalProfile F' B χ ε₁ ε₂
  let s := T^2
  let I := orbitalRatioIntegrand F' B χ ε₁ ε₂ s
  have hI : Integrable (uncurry I) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 s))) :=
    integrable_orbitalRatioIntegrand hF' hB hχ hBs (sq_nonneg T) ε₁ ε₂
  have hUnfold := unfoldedGram_inverseOrbital_integrable hn hm hc hF' hB hχ ha hleft hBs ε₁ ε₂
  change (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂ W u ξ) = _
  rw [gramIteratedUnfoldedIntegral_eq_cosine hn hm hc ε₁ ε₂ W hUnfold,
    integral_radial_product_ratio (gramCosineIntegrand n m c ε₁ ε₂ W)
      (integrable_inverseOrbital_strip hn hm hc hF' hB hχ hBs ha hleft ε₁ ε₂)]
  have he :
      (∫ p in Ioo 0 s, ∫ w in Ioi 0,
        w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ W (sqrt p*w) (sqrt p/w)) =
        ∫ p in Ioo 0 s, ∫ w in Ioi 0, ((2*T*I w p:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    exact inverseOrbitalProfile_ratio_pointwise hn hm hc hw hp F' B χ ε₁ ε₂
  rw [he]
  simp_rw [integral_complex_ofReal,integral_const_mul]
  have hSwap := integral_integral_swap (f := I) hI
  rw [← hSwap]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  change (∫ p in Ioo 0 s,I w p) = (B w/w)*(∫ p in (0:ℝ)..(T^2),
    χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sq_nonneg T),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  simp only [I,orbitalRatioIntegrand,orbitalCoefficient,s]
  ring
theorem unfoldedGram_eq_inverseOrbital_source {n m c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) {F F' B χ : ℝ → ℝ}
    (hF : ∀ u, HasDerivAt F (F' u) u) (hF' : Continuous F') (hF₀ : F 0 = 0)
    (hB : Continuous B) (hχ : Continuous χ) {a : ℝ} (ha : 0 < a)
    (hleft : ∀ p ≤ a, F' p = 0) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
    (hχ₁ : ∀ p ∈ Ioo 0 ((gramScale n m c)^2), χ p = 1) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
      (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ) = ((2*T*F (T^2):ℝ):ℂ) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  dsimp only
  rw [unfoldedGram_eq_inverseOrbital_cutoff hn hm hc hF' hB hχ ha hleft hBs]
  change ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*(∫ p in (0:ℝ)..(T^2),
    χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p))):ℝ):ℂ) = ((2*T*F (T^2):ℝ):ℂ)
  have hRec (w : ℝ) : (∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
      cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p)) = F (T^2) := by
    rw [intervalIntegral.integral_of_le (sq_nonneg T),integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun p hp => by rw [hχ₁ p hp,one_mul]),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sq_nonneg T)]
    exact inverseCosineAbel_forward hF hF' hF₀ (fun p hp => hleft p (hp.trans ha.le)) _ (sq_pos_of_pos hT)
  simp_rw [hRec]
  rw [integral_mul_const,hBmass,one_mul]
end
end H1.ShortC2
end
/- H1S1OrbitalForward -/
section
open Filter Function MeasureTheory Real Set
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
def orbitalForwardSource (W : ℝ → ℝ → ℝ) (w p : ℝ) : ℝ :=
  W (sqrt p*w) (sqrt p/w)/(p*sqrt p)
private theorem abelStrip_basis {n m c u p : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (hu : 0 < u) (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (W : ℝ → ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (fun u v => ((W u v:ℝ):ℂ)) u (p/u) =
      (((gramScale n m c)/u*(W u (p/u)/(p*sqrt p))*
        cosineAbelKernel (orbitalAngleScale ε₁ ε₂ (u/sqrt p)) ((gramScale n m c)^2-p):ℝ):ℂ) := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  have hR := sqrt_pos.2 hp.1
  have hV := sqrt_pos.2 (sub_pos.2 hp.2)
  have hUV : u*(p/u) = p := by field_simp [hu.ne']
  have hU : sqrt (u/(p/u)) = u/sqrt p := by
    rw [show u/(p/u)=u^2/p by field_simp [hu.ne',hp.1.ne'],sqrt_div (sq_nonneg _),sqrt_sq hu.le]
  have hV' : sqrt ((p/u)/u) = (u/sqrt p)⁻¹ := by
    rw [div_div,← pow_two,sqrt_div hp.1.le,sqrt_sq hu.le,inv_div]
  have hP : sqrt (1-p/T^2) = sqrt (T^2-p)/T := by
    rw [show 1-p/T^2=(T^2-p)/T^2 by field_simp [hT.ne'],
      sqrt_div (sub_nonneg.2 hp.2.le),sqrt_sq hT.le]
  change _ = ((T/u*(W u (p/u)/(p*sqrt p))*cosineAbelKernel
    (orbitalAngleScale ε₁ ε₂ (u/sqrt p)) (T^2-p):ℝ):ℂ)
  rw [gramCosineIntegrand,gramCosineAngle,hUV,hU,hV',show gramScale n m c = T from rfl,hP]
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  rw [cosineAbelKernel,abelKernel,show 2*π*( (ε₁*(u/sqrt p)+ε₂*(u/sqrt p)⁻¹)*sqrt (T^2-p)) =
    orbitalAngleScale ε₁ ε₂ (u/sqrt p)*sqrt (T^2-p) by unfold orbitalAngleScale; ring]
  field_simp [hu.ne',hp.1.ne',hR.ne',hV.ne',hT.ne']
private theorem abelRatio_basis {n m c w p : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (hw : 0 < w) (hp : p ∈ Ioo 0 ((gramScale n m c)^2)) (W : ℝ → ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (fun u v => ((W u v:ℝ):ℂ)) (sqrt p*w) (sqrt p/w) =
      (((gramScale n m c)/w*orbitalForwardSource W w p*
        cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) ((gramScale n m c)^2-p):ℝ):ℂ) := by
  have hR := sqrt_pos.2 hp.1
  let u := sqrt p*w
  have hu := mul_pos hR hw
  have hv : p/u = sqrt p/w := by
    dsimp only [u]
    field_simp [hR.ne',hw.ne']
    rw [sq_sqrt hp.1.le]
  have hr : u/sqrt p = w := by dsimp only [u]; field_simp [hR.ne']
  have hi : sqrt p*u⁻¹ = w⁻¹ := by dsimp only [u]; field_simp [hR.ne',hw.ne']
  change w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ (fun u v => ((W u v:ℝ):ℂ)) u (sqrt p/w) = _
  rw [← hv,← hi,← smul_smul,abelStrip_basis hn hm hc hu hp W,hr,hv]
  simp only [Complex.real_smul,← Complex.ofReal_mul]
  congr 1
  dsimp only [u,orbitalForwardSource]
  field_simp [hR.ne',hw.ne']
theorem unfoldedGram_eq_forwardCosineAbel {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    {W : ℝ → ℝ → ℝ} (hW : Continuous (uncurry W)) {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hM : 0 ≤ M) (hWb : ∀ u v, ‖W u v‖ ≤ M)
    (hs : ∀ u v, (u,v) ∉ (Icc a b ×ˢ Icc a b) → W u v = 0) (ε₁ ε₂ : ℝ) :
    let T := gramScale n m c
    (∫ u in Ioi 0, ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂ (fun u v => ((W u v:ℝ):ℂ)) u ξ) =
      ((∫ w in Ioi (0:ℝ), w⁻¹*forwardCosineAbel (orbitalForwardSource W w) (orbitalAngleScale ε₁ ε₂ w) T):ℝ) := by
  let T := gramScale n m c
  let S := T^2
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  have hb := ha.trans_le hab
  let A := orbitalAngleScale ε₁ ε₂
  let P (z : ℝ × ℝ) := T/z.1*(W z.1 (z.2/z.1)/(z.2*sqrt z.2))*
    cosineAbelKernel (A (z.1/sqrt z.2)) (S-z.2)
  let Q (z : ℝ × ℝ) := T/z.1*orbitalForwardSource W z.1 z.2*cosineAbelKernel (A z.1) (S-z.2)
  have hA : Measurable A := by unfold A orbitalAngleScale; fun_prop
  have hKernel : Measurable (fun z : ℝ × ℝ => cosineAbelKernel z.1 z.2) := by
    unfold cosineAbelKernel abelKernel
    fun_prop
  have hSub : Measurable (fun z : ℝ × ℝ => S-z.2) := measurable_const.sub measurable_snd
  have hPm : Measurable P := by
    have hWm := hW.measurable.comp
      (measurable_fst.prodMk (measurable_snd.div measurable_fst) : Measurable (fun z : ℝ × ℝ => (z.1,z.2/z.1)))
    have hK := hKernel.comp ((hA.comp (measurable_fst.div (continuous_sqrt.measurable.comp measurable_snd))).prodMk
      hSub)
    exact ((measurable_const.div measurable_fst).mul
      (hWm.div (measurable_snd.mul (continuous_sqrt.measurable.comp measurable_snd)))).mul hK
  have hQm : Measurable Q := by
    have hRoot := continuous_sqrt.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
    have hWm := hW.measurable.comp ((hRoot.mul measurable_fst).prodMk (hRoot.div measurable_fst))
    have hK := hKernel.comp ((hA.comp measurable_fst).prodMk hSub)
    exact ((measurable_const.div measurable_fst).mul (hWm.div (measurable_snd.mul hRoot))).mul hK
  have hnorm (w p : ℝ) : ‖cosineAbelKernel (A w) (S-p)‖ ≤ abelKernel (S-p) := by
    rw [cosineAbelKernel,norm_mul,Real.norm_of_nonneg (show 0 ≤ abelKernel (S-p) from inv_nonneg.2 (sqrt_nonneg _)),Real.norm_eq_abs]
    exact mul_le_of_le_one_right (inv_nonneg.2 (sqrt_nonneg _)) (abs_cos_le_one _)
  have hmProd (u v : ℝ) (huv : (u,v) ∈ Icc a b ×ˢ Icc a b) : u*v ∈ Icc (a^2) (b^2) := by
    rw [pow_two,pow_two]
    exact ⟨mul_le_mul huv.1.1 huv.2.1 ha.le (ha.le.trans huv.1.1),
      mul_le_mul huv.1.2 huv.2.2 (ha.le.trans huv.2.1) hb.le⟩
  have hden (p : ℝ) (hp : a^2 ≤ p) : a^3 ≤ p*sqrt p := by
    have hR : a ≤ sqrt p := by simpa only [sqrt_sq ha.le] using sqrt_le_sqrt hp
    exact (show a^3 = a^2*a by ring).trans_le (mul_le_mul hp hR ha.le
      ((sq_nonneg a).trans hp))
  have hBound {u p v l : ℝ} (hu : 0 < u) (hp : 0 < p) (hl : 0 < l) (hlu : l ≤ u) (hp₁ : a^2 ≤ p)
      (x : ℝ) : ‖T/u*(W x v/(p*sqrt p))‖ ≤ T/l*(M/a^3) := by
    rw [norm_mul,norm_div,norm_div,Real.norm_of_nonneg hT.le,Real.norm_of_nonneg hu.le,
      Real.norm_of_nonneg (mul_nonneg hp.le (sqrt_nonneg _))]
    exact mul_le_mul (div_le_div_of_nonneg_left hT.le hl hlu)
      (div_le_div₀ hM (hWb _ _) (pow_pos ha _) (hden p hp₁)) (by positivity) (by positivity)
  have hPint : Integrable P ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 S))) := by
    apply integrable_abel_product_domination (sq_nonneg T) hPm (C := T/a*(M/a^3))
    intro u hu p hp
    by_cases hz : (u,p/u) ∈ Icc a b ×ˢ Icc a b
    · have hp' : a^2 ≤ p := (hmProd _ _ hz).1.trans_eq (by field_simp [(show 0 < u from hu).ne'])
      rw [indicator_of_mem hz.1]
      change ‖(T/u*(W u (p/u)/(p*sqrt p)))*_‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hBound hu hp.1 ha hz.1.1 hp' u) (hnorm _ _) (norm_nonneg _) (by positivity)
    · rw [show P (u,p) = 0 from by simp only [P,hs _ _ hz,zero_div,mul_zero,zero_mul],norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) u) (inv_nonneg.2 (sqrt_nonneg _))
  have hQint : Integrable Q ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 S))) := by
    apply integrable_abel_product_domination (sq_nonneg T) hQm (C := T/(a/b)*(M/a^3))
    intro w hw p hp
    let u := sqrt p*w
    let v := sqrt p/w
    have he : u*v = p := by dsimp only [u,v]; field_simp [(show 0 < w from hw).ne']; rw [sq_sqrt hp.1.le]
    by_cases hz : (u,v) ∈ Icc a b ×ˢ Icc a b
    · have hpp : p ∈ Icc (a^2) (b^2) := he ▸ hmProd _ _ hz
      have hroot₀ : a ≤ sqrt p := by simpa only [sqrt_sq ha.le] using sqrt_le_sqrt hpp.1
      have hroot₁ : sqrt p ≤ b := by simpa only [sqrt_sq hb.le] using sqrt_le_sqrt hpp.2
      have hwl : a/b ≤ w := (div_le_iff₀ hb).2 (hz.1.1.trans (mul_le_mul_of_nonneg_right hroot₁ hw.le) |>.trans_eq (mul_comm _ _))
      have hwr : w ≤ b/a := (le_div_iff₀ ha).2 ((mul_le_mul_of_nonneg_left hroot₀ hw.le).trans
        ((mul_comm w (sqrt p)).trans_le hz.1.2))
      rw [indicator_of_mem (show w ∈ Icc (a/b) (b/a) from ⟨hwl,hwr⟩)]
      change ‖(T/w*(W u v/(p*sqrt p)))*_‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hBound hw hp.1 (div_pos ha hb) hwl hpp.1 u) (hnorm _ _) (norm_nonneg _) (by positivity)
    · rw [show Q (w,p) = 0 from by
        change T/w*(W u v/(p*sqrt p))*_ = 0
        simp only [hs u v hz,zero_div,mul_zero,zero_mul],norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) w) (inv_nonneg.2 (sqrt_nonneg _))
  let Wc (u v : ℝ) := ((W u v:ℝ):ℂ)
  have hUnf (u : ℝ) (hu : 0 < u) : Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ Wc u) :=
    gramUnfoldedIntegrand_integrable hn hc hu ha ε₁ ε₂ Wc
      (Complex.continuous_ofReal.comp (hW.comp (continuous_const.prodMk continuous_id)))
      (fun v hv => by simp only [Wc,hs u v (fun h => hv.not_ge h.2.1),Complex.ofReal_zero])
  have hStrip : Integrable (uncurry fun u p => u⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ Wc u (p/u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 S))) := by
    apply (Complex.ofRealCLM.integrable_comp hPint).congr
    have hev := (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioo)).2
      (show ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ p ∂volume.restrict (Ioo 0 S), (u,p) ∈ Ioi 0 ×ˢ Ioo 0 S from by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
        exact ⟨hu,hp⟩)
    exact hev.mono (fun ⟨u,p⟩ hp => (abelStrip_basis hn hm hc hp.1 hp.2 W ε₁ ε₂).symm)
  dsimp only
  rw [gramIteratedUnfoldedIntegral_eq_cosine hn hm hc ε₁ ε₂ Wc hUnf,integral_radial_product_ratio _ hStrip]
  have hEq : (∫ p in Ioo 0 S, ∫ w in Ioi 0,
      w⁻¹ • gramCosineIntegrand n m c ε₁ ε₂ Wc (sqrt p*w) (sqrt p/w)) =
      ∫ p in Ioo 0 S, ∫ w in Ioi 0, ((Q (w,p):ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro p hp
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w hw
    exact abelRatio_basis hn hm hc hw hp W ε₁ ε₂
  rw [hEq]
  simp_rw [integral_complex_ofReal]
  rw [← integral_integral_swap (f := fun w p => Q (w,p)) hQint]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro w _
  change (∫ p in Ioo 0 S,Q (w,p)) = w⁻¹*forwardCosineAbel (orbitalForwardSource W w) (A w) T
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (sq_nonneg T),forwardCosineAbel,
    ← mul_assoc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only [Q,S]
  ring
end
end H1.ShortC2
end
/- H1TwoCuspRadialGram -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.BFI H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspRadialIntegrand (j n : ℤ) (C : ℝ) (f g : ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  gramUnfoldedIntegrand N M C (-(n:ℝ)/N) (-(j:ℝ)/M) (fun u v => f u * conj (g v)) u ξ
end
end H1.ShortC2
end
/- H1S1SameCuspFrequencyGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def signedSameCuspOrbitalTerm (j n : ℤ) (f g : ℝ → ℂ) (c : ℕ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact
  (c:ℝ)⁻¹ • (completeKloosterman c j n *
    ∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c f g u ξ)
end
end H1.ShortC2
end
/- H1S1SwappedLevelWeight -/
section
open Real Set
open H1Head.BFI
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swappedLevelWeight (γ : ℝ → ℝ) (κ x y t : ℝ) : ℝ := γ (κ*sqrt (x*y)/t)
theorem swappedLevelWeight_eq {m n c Q R P T : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) (hQ : 0 < Q) (hR : 0 < R) (hP : 0 < P) (hT : 0 < T)
    (γ : ℝ → ℝ) :
    swappedLevelWeight γ (P/(R*Q*T)) (m/P) (n/P) (gramScale n m c/T) = γ (c/(R*Q)) := by
  have hr : 0 < sqrt (n*m) := sqrt_pos.2 (mul_pos hn hm)
  have h := show sqrt ((m/P)*(n/P)) = sqrt (n*m)/P by
    rw [div_mul_div_comm,mul_comm m n,← pow_two,sqrt_div (mul_pos hn hm).le,sqrt_sq hP.le]
  unfold swappedLevelWeight gramScale
  rw [h]
  congr 1
  field_simp [hr.ne',hc.ne',hQ.ne',hR.ne',hP.ne',hT.ne']
theorem contDiffOn_swappedLevelWeight {k : ℕ} {γ : ℝ → ℝ} (hγ : ContDiff ℝ (k:ℕ) γ) :
    ContDiffOn ℝ (k:ℕ) (fun p : ℝ × ℝ × ℝ × ℝ => swappedLevelWeight γ p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2} := by
  let E := ℝ × ℝ × ℝ × ℝ
  let x (p : E) := p.2.1
  let y (p : E) := p.2.2.1
  let t (p : E) := p.2.2.2
  let S := {p | 0 < x p ∧ 0 < y p ∧ 0 < t p}
  have hx : ContDiff ℝ (k:ℕ) x := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ (k:ℕ) y := contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ (k:ℕ) t := contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hs : ContDiffOn ℝ (k:ℕ) (fun p => sqrt (x p*y p)) S :=
    (hx.mul hy).contDiffOn.sqrt (fun p hp => (mul_pos (show 0 < x p from hp.1) hp.2.1).ne')
  exact hγ.comp_contDiffOn ((contDiff_fst.contDiffOn.mul hs).div ht.contDiffOn
    (fun p hp => (show 0 < t p from hp.2.2).ne'))
end
end H1.ShortC2
end
/- H1S1ForwardGramScale -/
section
open Filter Function MeasureTheory Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
theorem orbitalForwardSource_support {W : ℝ → ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hW : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) {w p : ℝ} (hw : 0 < w)
    (h : orbitalForwardSource W w p ≠ 0) : w ∈ Icc (a/b) (b/a) ∧ p ∈ Icc (a^2) (b^2) := by
  have hp : 0 < p := by
    by_contra! hp
    exact h (by simp only [orbitalForwardSource,sqrt_eq_zero_of_nonpos hp,mul_zero,div_zero])
  have hB := ha.trans_le hab
  let u := sqrt p*w
  let v := sqrt p/w
  have huv : (u,v) ∈ Icc a b ×ˢ Icc a b := by
    by_contra! hno
    apply h
    change W u v/(p*sqrt p) = 0
    rw [hW u v hno,zero_div]
  have he : u*v = p := by dsimp only [u,v]; field_simp [hw.ne']; rw [sq_sqrt hp.le]
  have hpp : p ∈ Icc (a^2) (b^2) := by
    rw [← he,pow_two,pow_two]
    exact ⟨mul_le_mul huv.1.1 huv.2.1 ha.le (ha.le.trans huv.1.1),
      mul_le_mul huv.1.2 huv.2.2 (ha.le.trans huv.2.1) hB.le⟩
  have h₀ : a ≤ sqrt p := by simpa only [sqrt_sq ha.le] using sqrt_le_sqrt hpp.1
  have h₁ : sqrt p ≤ b := by simpa only [sqrt_sq hB.le] using sqrt_le_sqrt hpp.2
  exact ⟨⟨(div_le_iff₀ hB).2 (huv.1.1.trans ((mul_le_mul_of_nonneg_right h₁ hw.le).trans_eq (mul_comm _ _))),
    (le_div_iff₀ ha).2 ((mul_le_mul_of_nonneg_left h₀ hw.le).trans ((mul_comm _ _).trans_le huv.1.2))⟩,hpp⟩
theorem orbitalForwardSource_dilate {X : ℝ} (hX : 0 < X) (W : ℝ → ℝ → ℝ) (w p : ℝ) :
    orbitalForwardSource (fun u v => X*W (u/X) (v/X)) w p = orbitalForwardSource W w (p/X^2)/X^2 := by
  rcases le_or_gt p 0 with hp | hp
  · have hp' : p/X^2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp (sq_nonneg X)
    simp only [orbitalForwardSource,sqrt_eq_zero_of_nonpos hp,sqrt_eq_zero_of_nonpos hp',mul_zero,div_zero,zero_div]
  have hs : sqrt (p/X^2) = sqrt p/X := by rw [sqrt_div hp.le,sqrt_sq hX.le]
  simp only [orbitalForwardSource,hs]
  rw [show sqrt p*w/X = (sqrt p/X)*w by ring,
    show sqrt p/w/X = (sqrt p/X)/w by rw [div_div,div_div,mul_comm]]
  field_simp [hX.ne',hp.ne',(sqrt_pos.2 hp).ne']
theorem contDiffOn_orbitalForwardSource {k : ℕ} {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ (k:ℕ) (uncurry W)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) :
    ContDiffOn ℝ (k:ℕ) (uncurry (orbitalForwardSource W)) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  have ho : IsOpen (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  apply ho.contDiffOn_iff.2
  intro z hz
  have hw : 0 < z.1 := hz.1
  by_cases hp : 0 < z.2
  · have hR : ContDiffAt ℝ (k:ℕ) (fun z : ℝ × ℝ => sqrt z.2) z :=
      contDiffAt_snd.sqrt hp.ne'
    have hP := (hR.mul contDiff_fst.contDiffAt).prodMk
      (hR.div contDiff_fst.contDiffAt hw.ne')
    exact (hW.contDiffAt.comp z hP).div (contDiff_snd.contDiffAt.mul hR)
      (mul_ne_zero hp.ne' (sqrt_pos.2 hp).ne')
  · have hW₀ : ∀ᶠ y in 𝓝 z, uncurry (orbitalForwardSource W) y = 0 := by
      filter_upwards [(continuous_fst.continuousAt : ContinuousAt Prod.fst z) (Ioi_mem_nhds hw),
        (continuous_snd.continuousAt : ContinuousAt Prod.snd z)
          (Iio_mem_nhds ((le_of_not_gt hp).trans_lt (sq_pos_of_pos ha)))] with y hy₁ hy₂
      exact not_ne_iff.1 (fun hn => (not_le_of_gt hy₂) (orbitalForwardSource_support ha hab hs hy₁ hn).2.1)
    exact contDiffAt_const.congr_of_eventuallyEq hW₀
def forwardGramNear (W : ℝ → ℝ → ℝ) (l r e₁ e₂ X z : ℝ) : ℝ :=
  ∫ w in l..r, w⁻¹*forwardCosineAbel_regular (orbitalForwardSource W w) (orbitalAngleScale e₁ e₂ w*X) z
def forwardGramFar (W : ℝ → ℝ → ℝ) (a b e₁ e₂ ρ t z : ℝ) : ℝ :=
  ∫ w in a/b..b/a, w⁻¹*forwardCosineAbel_far (orbitalForwardSource W w) (a^2) (b^2)
    (ρ^2) (orbitalAngleScale e₁ e₂ w*t) z
theorem contDiff_forwardGramNear {k : ℕ} {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ (k+2:ℕ) (uncurry W)) {a b l r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWₛ : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (hl : 0 < l) (hlr : l ≤ r) (e₁ e₂ : ℝ) :
    ContDiff ℝ (k:ℕ) (uncurry (forwardGramNear W l r e₁ e₂)) := by
  let U : Set ((ℝ × ℝ) × ℝ) := univ ×ˢ Ioi 0
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  let E := ((ℝ × ℝ) × ℝ) × ℝ
  let x (q : E) := q.1.1.1
  let z (q : E) := q.1.1.2
  let w (q : E) := q.1.2
  let p (q : E) := z q^2*(1-q.2^2)
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  have hw : ContDiff ℝ (k+2:ℕ) w := by dsimp only [w]; fun_prop
  have hp : ContDiff ℝ (k+2:ℕ) p := by dsimp only [p,z]; fun_prop
  have hA : ContDiffOn ℝ (k+2:ℕ) (fun q : E => orbitalAngleScale e₁ e₂ (w q)) S := by
    unfold orbitalAngleScale
    exact contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.mul hw.contDiffOn).add
      (contDiff_const.contDiffOn.mul (hw.contDiffOn.inv (fun q hq => (show 0 < w q from hq.1.2).ne'))))
  have hMap : MapsTo (fun q : E => (w q,p q)) S (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
    intro q hq
    exact ⟨hq.1.2,mem_univ _⟩
  have hSrc := (contDiffOn_orbitalForwardSource hW ha hab hWₛ).comp (hw.prodMk hp).contDiffOn hMap
  have hPhase : ContDiffOn ℝ (k+2:ℕ) (fun q : E => orbitalAngleScale e₁ e₂ (w q)*x q*z q*q.2) S := by
    have hx : ContDiff ℝ (k+2:ℕ) x := by dsimp only [x]; fun_prop
    have hz : ContDiff ℝ (k+2:ℕ) z := by dsimp only [z]; fun_prop
    exact ((hA.mul hx.contDiffOn).mul hz.contDiffOn).mul contDiff_snd.contDiffOn
  let G (q : E) := orbitalForwardSource W (w q) (p q)*cos (orbitalAngleScale e₁ e₂ (w q)*x q*z q*q.2)
  have hG : ContDiffOn ℝ ((k+1)+1:ℕ) G S := hSrc.mul hPhase.cos
  have hI := contDiffOn_parameter_interval (k+1) (a := 0) (b := 1) hU hS
    (fun q hq => ⟨hq.1,mem_univ _⟩) hG
  have hZ : ContDiff ℝ (k+1:ℕ) (fun q : (ℝ × ℝ) × ℝ => 2*q.1.2^2) := by fun_prop
  have hR : ContDiffOn ℝ (k+1:ℕ) (fun q : (ℝ × ℝ) × ℝ => q.2⁻¹) U :=
    contDiff_snd.contDiffOn.inv (fun q hq => (show 0 < q.2 from hq.2).ne')
  have hF : ContDiffOn ℝ (k+1:ℕ)
      (fun q : (ℝ × ℝ) × ℝ => q.2⁻¹*forwardCosineAbel_regular (orbitalForwardSource W q.2)
        (orbitalAngleScale e₁ e₂ q.2*q.1.1) q.1.2) U := hR.mul (hZ.contDiffOn.mul hI)
  exact contDiffOn_univ.1 (contDiffOn_parameter_interval k isOpen_univ hU
    (fun q hq => ⟨hq.1,hl.trans_le (uIcc_of_le hlr ▸ hq.2).1⟩) hF)
private abbrev ForwardGramParameters := ℝ × ℝ × ℝ
theorem contDiffOn_forwardGramFar {k : ℕ} {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ (k+2:ℕ) (uncurry W)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWₛ : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun q : ℝ × ℝ × ℝ => forwardGramFar W a b e₁ e₂ q.1 q.2.1 q.2.2)
      {q | q.1^2*b^2 < q.2.2^2} := by
  let V : Set ForwardGramParameters := {q | q.1^2*b^2 < q.2.2^2}
  have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
  let U := V ×ˢ Ioi (0:ℝ)
  have hU : IsOpen U := hV.prod isOpen_Ioi
  let E := (ForwardGramParameters × ℝ) × ℝ
  let w (q : E) := q.1.2
  let p (q : E) := q.1.1.2.2^2-q.1.1.1^2*q.2
  let t (q : E) := q.1.1.2.1
  let S : Set E := (U ×ˢ univ) ∩ {q | 0 < p q}
  have hw : ContDiff ℝ (k+2:ℕ) w := by dsimp only [w,E,ForwardGramParameters]; fun_prop
  have hp : ContDiff ℝ (k+2:ℕ) p := by dsimp only [p,E,ForwardGramParameters]; fun_prop
  have ht : ContDiff ℝ (k+2:ℕ) t := by dsimp only [t,E,ForwardGramParameters]; fun_prop
  have hS : IsOpen S := (hU.prod isOpen_univ).inter (isOpen_lt continuous_const hp.continuous)
  have hB : 0 < b := ha.trans_le hab
  have hAB : a^2 ≤ b^2 := pow_le_pow_left₀ ha.le hab _
  have hbox : U ×ˢ uIcc (a^2) (b^2) ⊆ S := by
    intro q hq
    refine ⟨⟨hq.1,mem_univ _⟩,?_⟩
    change 0 < p q
    exact sub_pos.2 ((mul_le_mul_of_nonneg_left (uIcc_of_le hAB ▸ hq.2).2 (sq_nonneg _)).trans_lt hq.1.1)
  have hw₀ (q : E) (hq : q ∈ S) : 0 < w q := hq.1.1.2
  have hp₀ (q : E) (hq : q ∈ S) : 0 < p q := hq.2
  have hR : ContDiffOn ℝ (k+2:ℕ) (fun q : E => sqrt (p q)) S := hp.contDiffOn.sqrt (fun q hq => (hp₀ q hq).ne')
  have hA : ContDiffOn ℝ (k+2:ℕ) (fun q : E => orbitalAngleScale e₁ e₂ (w q)) S := by
    unfold orbitalAngleScale
    exact contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.mul hw.contDiffOn).add
      (contDiff_const.contDiffOn.mul (hw.contDiffOn.inv (fun q hq => (hw₀ q hq).ne'))))
  have hMap : MapsTo (fun q : E => (w q,q.2)) S (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := by
    intro q hq
    exact ⟨hw₀ q hq,mem_univ _⟩
  have hF := (contDiffOn_orbitalForwardSource hW ha hab hWₛ).comp
    (hw.prodMk (contDiff_snd : ContDiff ℝ (k+2:ℕ) (Prod.snd : E → ℝ))).contDiffOn hMap
  let G (q : E) := orbitalForwardSource W (w q) q.2*cosineAbelKernel (orbitalAngleScale e₁ e₂ (w q)*t q) (p q)
  have hG : ContDiffOn ℝ ((k+1)+1:ℕ) G S := hF.mul ((hR.inv
    (fun q hq => (sqrt_pos.2 (hp₀ q hq)).ne')).mul ((hA.mul ht.contDiffOn).mul hR).cos)
  have h := contDiffOn_parameter_interval (k+1) hU hS hbox hG
  have hZ : ContDiff ℝ (k+1:ℕ) (fun q : ForwardGramParameters × ℝ => q.1.2.2) := by fun_prop
  have hInv : ContDiffOn ℝ (k+1:ℕ) (fun q : ForwardGramParameters × ℝ => q.2⁻¹) U :=
    contDiff_snd.contDiffOn.inv (fun q hq => (show 0 < q.2 from hq.2).ne')
  have hInt : ContDiffOn ℝ (k+1:ℕ)
      (fun q : ForwardGramParameters × ℝ => q.2⁻¹*forwardCosineAbel_far (orbitalForwardSource W q.2) (a^2) (b^2)
        (q.1.1^2) (orbitalAngleScale e₁ e₂ q.2*q.1.2.1) q.1.2.2) U := hInv.mul (hZ.contDiffOn.mul h)
  have hRatio : a/b ≤ b/a := div_le_div₀ hB.le hab ha hab
  exact contDiffOn_parameter_interval k hV hU
    (fun q hq => ⟨hq.1,(div_pos ha hB).trans_le (uIcc_of_le hRatio ▸ hq.2).1⟩) hInt
private theorem orbitalRatioInterval_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a/b ≤ b/a :=
  div_le_div₀ (ha.trans_le hab).le hab ha hab
theorem forwardGramNear_eq_far {W : ℝ → ℝ → ℝ} {a b ρ t z : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hW : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (hρ : 0 < ρ) (hz : 0 < z)
    (hgap : ρ^2*b^2 < z^2) (e₁ e₂ : ℝ) :
    forwardGramNear W (a/b) (b/a) e₁ e₂ (ρ*t) (z/ρ) = forwardGramFar W a b e₁ e₂ ρ t z := by
  unfold forwardGramNear forwardGramFar
  apply intervalIntegral.integral_congr
  intro w hw
  have hw₀ : 0 < w := (div_pos ha (ha.trans_le hab)).trans_le
    (uIcc_of_le (orbitalRatioInterval_le ha hab) ▸ hw).1
  let F := orbitalForwardSource W w
  let A := orbitalAngleScale e₁ e₂ w*t
  have hF (p : ℝ) (hp : p ∉ Icc (a^2) (b^2)) : F p = 0 :=
    not_ne_iff.1 (fun h => hp (orbitalForwardSource_support ha hab hW hw₀ h).2)
  have h₁ := forwardCosineAbel_on_source_scale hρ (div_pos hz hρ) F A
  have h₂ := forwardCosineAbel_on_far_scale hρ zero_lt_one hz (sq_pos_of_pos ha)
    (pow_le_pow_left₀ ha.le hab 2) (by simpa only [div_one] using hgap) F hF A
  rw [show ρ*(z/ρ) = z by field_simp [hρ.ne']] at h₁
  simp only [one_mul,mul_one,div_one] at h₂
  change w⁻¹*forwardCosineAbel_regular F (orbitalAngleScale e₁ e₂ w*(ρ*t)) (z/ρ) =
    w⁻¹*forwardCosineAbel_far F (a^2) (b^2) (ρ^2) A z
  rw [show orbitalAngleScale e₁ e₂ w*(ρ*t) = A*ρ by dsimp only [A]; ring,← h₁,h₂]
def forwardGramNormalized (W : ℝ → ℝ → ℝ) (a b e₁ e₂ ρ t z : ℝ) : ℝ :=
  if 0 < ρ then forwardGramNear W (a/b) (b/a) e₁ e₂ (ρ*t) (z/ρ)
  else forwardGramFar W a b e₁ e₂ ρ t z
theorem contDiffOn_forwardGramNormalized {k : ℕ} {W : ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ (k+2:ℕ) (uncurry W)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWₛ : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun q : ℝ × ℝ × ℝ => forwardGramNormalized W a b e₁ e₂ q.1 q.2.1 q.2.2)
      {q | 0 < q.2.2 ∧ (0 < q.1 ∨ q.1^2*b^2 < q.2.2^2)} := by
  let Pos : Set ForwardGramParameters := {q | 0 < q.1}
  let Gap : Set ForwardGramParameters := {q | q.1^2*b^2 < q.2.2^2}
  let Arg : Set ForwardGramParameters := {q | 0 < q.2.2}
  have hPos : IsOpen Pos := isOpen_lt continuous_const continuous_fst
  have hGap : IsOpen Gap := isOpen_lt (by fun_prop) (by fun_prop)
  have hArg : IsOpen Arg := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  change ContDiffOn ℝ (k:ℕ) _ (Arg ∩ (Pos ∪ Gap))
  apply (hArg.inter (hPos.union hGap)).contDiffOn_iff.2
  intro q hq
  by_cases h : q ∈ Pos
  · have hNear := contDiff_forwardGramNear hW ha hab hWₛ (div_pos ha (ha.trans_le hab))
      (orbitalRatioInterval_le ha hab) e₁ e₂
    have hArgMap : ContDiffAt ℝ (k:ℕ) (fun x : ForwardGramParameters => (x.1*x.2.1,x.2.2/x.1)) q :=
      (contDiff_fst.contDiffAt.mul (contDiff_fst.comp contDiff_snd).contDiffAt).prodMk
        ((contDiff_snd.comp contDiff_snd).contDiffAt.div contDiff_fst.contDiffAt (show 0 < q.1 from h).ne')
    refine (hNear.contDiffAt.comp q hArgMap).congr_of_eventuallyEq ?_
    filter_upwards [hPos.mem_nhds h] with x hx
    exact if_pos (show 0 < x.1 from hx)
  · have hmem : q ∈ Arg ∩ Gap := ⟨hq.1,hq.2.resolve_left h⟩
    refine ((contDiffOn_forwardGramFar hW ha hab hWₛ e₁ e₂).contDiffAt (hGap.mem_nhds hmem.2)).congr_of_eventuallyEq ?_
    filter_upwards [(hArg.inter hGap).mem_nhds hmem] with x hx
    by_cases hp : 0 < x.1
    · rw [forwardGramNormalized,if_pos hp,forwardGramNear_eq_far ha hab hWₛ hp hx.1 hx.2]
    · exact if_neg hp
def forwardGramActual (W : ℝ → ℝ → ℝ) (e₁ e₂ T : ℝ) : ℝ :=
  ∫ w in Ioi (0:ℝ), w⁻¹*forwardCosineAbel (orbitalForwardSource W w) (orbitalAngleScale e₁ e₂ w) T
theorem forwardGramActual_dilation_eq_normalized {W : ℝ → ℝ → ℝ} {a b X t z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hX : 0 < X) (ht : 0 < t) (hz : 0 < z) (e₁ e₂ : ℝ) :
    forwardGramActual (fun u v => X*W (u/X) (v/X)) e₁ e₂ (t*z) =
      forwardGramNormalized W a b e₁ e₂ (X/t) t z := by
  let G (w : ℝ) := w⁻¹*forwardCosineAbel
    (orbitalForwardSource (fun u v => X*W (u/X) (v/X)) w) (orbitalAngleScale e₁ e₂ w) (t*z)
  have hOutside (w : ℝ) (hw : 0 < w) (h : w ∉ Icc (a/b) (b/a)) : G w = 0 := by
    have hzero (p : ℝ) : orbitalForwardSource (fun u v => X*W (u/X) (v/X)) w p = 0 := by
      rw [orbitalForwardSource_dilate hX,show orbitalForwardSource W w (p/X^2) = 0 from
        not_ne_iff.1 (fun hn => h (orbitalForwardSource_support ha hab hW hw hn).1),zero_div]
    simp only [G,forwardCosineAbel,hzero,zero_mul,intervalIntegral.integral_zero,mul_zero]
  change (∫ w in Ioi (0:ℝ), G w) = _
  have hI : (∫ w in Ioi (0:ℝ), G w) = ∫ w in a/b..b/a,G w := by
    rw [intervalIntegral.integral_of_le (orbitalRatioInterval_le ha hab),← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun w hw => (div_pos ha (ha.trans_le hab)).trans_le hw.1)
      (fun w hw => hOutside w hw.1 hw.2)
  rw [hI,forwardGramNormalized,if_pos (div_pos hX ht),forwardGramNear]
  apply intervalIntegral.integral_congr
  intro w _
  simp only [G]
  rw [show orbitalForwardSource (fun u v => X*W (u/X) (v/X)) w =
    (fun p => orbitalForwardSource W w (p/X^2)/X^2) from funext (orbitalForwardSource_dilate hX W w)]
  have h := forwardCosineAbel_on_source_scale hX (div_pos (mul_pos ht hz) hX)
    (orbitalForwardSource W w) (orbitalAngleScale e₁ e₂ w)
  rw [show X*(t*z/X) = t*z by field_simp [hX.ne']] at h
  rw [h,show X/t*t = X by field_simp [ht.ne'],show z/(X/t) = t*z/X by field_simp [hX.ne',ht.ne']]
end
end H1.ShortC2
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
structure RealRadialTest (a : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 1 toFun
  zero_below : ∀ u < a, toFun u = 0
  zero_above : ∃ b, ∀ u > b, toFun u = 0
end
end H1.ShortC2
end
/- H1S1RadialDilation -/
section
open Filter MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
def RealRadialTest.dilate {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) :
    RealRadialTest (a/Y) := by
  refine ⟨fun u => φ.toFun (Y*u)/Real.sqrt Y, ?_, ?_, ?_⟩
  · exact (φ.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · intro u hu
    have hl : Y*u < a := by rw [mul_comm]; exact (lt_div_iff₀ hY).1 hu
    simp [φ.zero_below _ hl]
  · obtain ⟨b,hb⟩ := φ.zero_above
    refine ⟨b/Y,fun u hu => ?_⟩
    have h := (div_lt_iff₀ hY).1 hu
    simp [hb _ (by simpa only [mul_comm] using h)]
theorem RealRadialTest.dilate_apply {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    (φ.dilate hY).toFun u = φ.toFun (Y*u)/Real.sqrt Y := rfl
end
end H1.ShortC2
end
/- H1S1IntervalModulusSplit -/
section
open Finset Real
namespace H1.ShortC2
noncomputable section
theorem sum_moduli_with_level_multiplicity {Q : Finset ℕ} (K : ℕ) (J : ℕ → ℝ)
    (hJ : ∀ c, 0 ≤ J c) {D : ℝ} (hD : ∀ c ∈ Icc 1 K, (c.divisors.card:ℝ) ≤ D) :
    (∑ q ∈ Q, ∑ c ∈ (Icc 1 K).filter (fun c => q ∣ c), J c) ≤ D*(∑ c ∈ Icc 1 K,J c) := by
  have he : (∑ q ∈ Q, ∑ c ∈ (Icc 1 K).filter (fun c => q ∣ c), J c) =
      ∑ c ∈ Icc 1 K, ∑ q ∈ Q.filter (fun q => q ∣ c), J c := by
    simp only [sum_filter]
    exact sum_comm
  rw [he,mul_sum]
  apply sum_le_sum
  intro c hc
  have hc₀ : c ≠ 0 := Nat.ne_of_gt (mem_Icc.1 hc).1
  have hsub : Q.filter (fun q => q ∣ c) ⊆ c.divisors :=
    fun _ hq => Nat.mem_divisors.2 ⟨(mem_filter.1 hq).2,hc₀⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((show ((Q.filter fun q => q ∣ c).card:ℝ) ≤ c.divisors.card by
    exact_mod_cast card_le_card hsub).trans (hD c hc)) (hJ c)
end
end H1.ShortC2
end
/- H1S1SwapSmallModuli -/
section
open Finset Real Set
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
theorem gramScale_le_one_of_long_modulus {P n m c : ℝ} (hP : 0 ≤ P) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hnP : n ≤ 2*P) (hmP : m ≤ 2*P) (hc : 2*P < c) : gramScale n m c ≤ 1 := by
  have h := sqrt_le_sqrt (mul_le_mul hnP hmP hm (by positivity))
  rw [← pow_two,sqrt_sq (by positivity : 0 ≤ 2*P)] at h
  exact (div_le_iff₀ (by linarith : 0 < c)).2 (by simpa only [one_mul] using h.trans hc.le)
end
end H1.ShortC2
end
/- H1S1AbelTailCancellation -/
section
open Function Filter MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
private theorem integrable_translated_product {f k d : ℝ → ℝ}
    (hf : Continuous f) (hfi : Integrable f) (hk : Measurable k) (hki : Integrable k)
    (hd : Measurable d) :
    Integrable (fun x : ℝ × ℝ => f x.1*k (x.2+d x.1)) (volume.prod volume) := by
  have hm : Measurable (fun x : ℝ × ℝ => f x.1*k (x.2+d x.1)) :=
    (hf.measurable.comp measurable_fst).mul (hk.comp (measurable_snd.add (hd.comp measurable_fst)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · exact Eventually.of_forall fun x => (hki.comp_add_right (d x)).const_mul (f x)
  · have he (x : ℝ) : (∫ y, ‖f x*k (y+d x)‖) = ‖f x‖*(∫ t, ‖k t‖) := by
      simp_rw [norm_mul]
      rw [integral_const_mul,integral_add_right_eq_self (fun t => ‖k t‖) (d x)]
    simp_rw [he]
    exact hfi.norm.mul_const _
private theorem integral_translated_integrationByParts {F F' G G' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (ha : F a = 0) (hb : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0) (u : ℝ) :
    (∫ x, F' x*G (x+u)) = -(∫ x, F x*G' (x+u)) := by
  let W (x : ℝ) := G (x+u)
  let W' (x : ℝ) := G' (x+u)
  have h₁ : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have h₂ (x : ℝ) : HasDerivAt W (W' x) x := by
    simpa only [W,W',comp_def,id_eq,mul_one] using (hG (x+u)).comp x ((hasDerivAt_id x).add_const u)
  have h₃ : Continuous W := continuous_iff_continuousAt.2 (fun x => (h₂ x).continuousAt)
  have h₄ : Continuous W' := hG'.comp (continuous_id.add_const _)
  change (∫ x,F' x*W x) = -(∫ x,F x*W' x)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    (f := fun x => F' x*W x) (fun x hx => by rw [hF's x hx,zero_mul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
    (f := fun x => F x*W' x) (fun x hx => by rw [hFs x hx,zero_mul]),
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := W) (v := F) (u' := W') (v' := F') h₃.continuousOn h₁.continuousOn
    (fun x _ => h₂ x) (fun x _ => hF x) (h₄.intervalIntegrable a b) (hF'.intervalIntegrable a b)
  simpa only [mul_comm (W _),mul_comm (W' _),ha,hb,mul_zero,zero_mul,sub_zero,zero_sub] using h
theorem radialConvolution_derivative_test_bound {F F' K G G' : ℝ → ℝ} {a b M L : ℝ}
    (hab : a ≤ b) (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (ha : F a = 0) (hb : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hK : Measurable K) (hKi : Integrable K)
    (hM : ∀ x, ‖G x‖ ≤ M) (hL : ∀ x, ‖G' x‖ ≤ L) :
    ‖∫ p, radialConvolution F' K p*G p‖ ≤ L*(∫ p, ‖F p‖)*(∫ p, ‖K p‖) := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 (fun x => (hF x).continuousAt)
  have hGc : Continuous G := continuous_iff_continuousAt.2 (fun x => (hG x).continuousAt)
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hFs)
  have hF'i : Integrable F' := hF'.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc hF's)
  let E (p s : ℝ) := F' s*K (p-s)*G p
  let J (s t : ℝ) := F' s*K t*G (s+t)
  have hE : Integrable (uncurry E) (volume.prod volume) := by
    have hbase := integrable_translated_product hF' hF'i hK hKi measurable_neg
    have hweighted := hbase.mul_bdd (hGc.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall (fun x : ℝ × ℝ => hM x.2))
    change Integrable ((fun x : ℝ × ℝ => F' x.1*K (x.2-x.1)*G x.2) ∘ Prod.swap) (volume.prod volume)
    simpa only [sub_eq_add_neg,comp_def] using hweighted.swap
  have hJ : Integrable (uncurry J) (volume.prod volume) := by
    have hi := integrable_translated_product hF' hF'i hK hKi (measurable_const (a := (0:ℝ)))
    simp only [add_zero] at hi
    exact hi.mul_bdd (hGc.measurable.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall (fun x => hM (x.1+x.2)))
  have hSwap : (∫ p, radialConvolution F' K p*G p) = -∫ t, K t*(∫ s, F s*G' (s+t)) := by
    calc
      _ = ∫ p, ∫ s, E p s := by
        simp only [radialConvolution_apply,E,integral_mul_const]
      _ = ∫ s, ∫ p, E p s := integral_integral_swap hE
      _ = ∫ s, ∫ t, J s t := by
        refine integral_congr_ae (Eventually.of_forall (fun s => ?_))
        have he (t : ℝ) : J s t = E (s+t) s := by simp only [E,J,add_sub_cancel_left]
        calc
          _ = ∫ t,E (s+t) s := (integral_add_left_eq_self (fun p => E p s) s).symm
          _ = _ := integral_congr_ae (Eventually.of_forall (fun t => (he t).symm))
      _ = ∫ t, ∫ s, J s t := integral_integral_swap hJ
      _ = _ := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        have he (s : ℝ) : J s t = K t*(F' s*G (s+t)) := by dsimp only [J]; ring
        simp_rw [he,integral_const_mul,integral_translated_integrationByParts hab hF hF' hG hG' ha hb hFs hF's,
          mul_neg]
  rw [hSwap,norm_neg]
  have hInner (t : ℝ) : ‖∫ s, F s*G' (s+t)‖ ≤ L*∫ s, ‖F s‖ := calc
    _ ≤ ∫ s, ‖F s*G' (s+t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, L*‖F s‖ := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (hFi.norm.const_mul L) (Eventually.of_forall (fun s => by
        change ‖F s*G' (s+t)‖ ≤ L*‖F s‖
        rw [norm_mul,mul_comm L]; exact mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _
  calc
    _ ≤ ∫ t, ‖K t*(∫ s, F s*G' (s+t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (L*(∫ s, ‖F s‖))*‖K t‖ := integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (hKi.norm.const_mul _) (Eventually.of_forall (fun t => by
        change ‖K t*(∫ s, F s*G' (s+t))‖ ≤ (L*(∫ s, ‖F s‖))*‖K t‖
        rw [norm_mul,mul_comm (L*(∫ s, ‖F s‖))]; exact mul_le_mul_of_nonneg_left (hInner t) (norm_nonneg _)))
    _ = _ := integral_const_mul _ _
end
end H1.ShortC2
end
/- H1S1AbelTailKernel -/
section
open Function Filter MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
private theorem coshAbelKernel_interval_norm_le (A : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    IntervalIntegrable (coshAbelKernel A) volume 0 S ∧
    (∫ u in (0:ℝ)..S, ‖coshAbelKernel A u‖) ≤ 2*sqrt S*cosh (|A| * sqrt S) := by
  let C := cosh (|A| * sqrt S)
  have hC : 0 ≤ C := (cosh_pos _).le
  have hm : Measurable (coshAbelKernel A) := by
    unfold coshAbelKernel abelKernel
    exact continuous_sqrt.measurable.inv.mul (continuous_cosh.comp (continuous_sqrt.const_mul A)).measurable
  have hbound (u : ℝ) (hu : u ∈ Icc 0 S) : ‖coshAbelKernel A u‖ ≤ C*abelKernel u := by
    have he : cosh (A*sqrt u) ≤ C := by
      apply cosh_le_cosh.mpr
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg u),abs_of_nonneg (by positivity : 0 ≤ |A| * sqrt S)]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu.2) (abs_nonneg _)
    unfold coshAbelKernel abelKernel
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg u)),
      Real.norm_of_nonneg (cosh_pos _).le,mul_comm C]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (sqrt_nonneg u))
  have hI : IntervalIntegrable (fun u => C*abelKernel u) volume 0 S := (intervalIntegrable_abelKernel S).const_mul C
  have hi : IntervalIntegrable (coshAbelKernel A) volume 0 S := by
    apply hI.mono_fun
    · exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [uIoc_of_le hS] at hu
      change ‖coshAbelKernel A u‖ ≤ ‖C*(sqrt u)⁻¹‖
      rw [Real.norm_of_nonneg (mul_nonneg hC (inv_nonneg.2 (sqrt_nonneg u)))]
      exact hbound u ⟨hu.1.le,hu.2⟩
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u in (0:ℝ)..S,C*abelKernel u := intervalIntegral.integral_mono_on hS hi.norm hI hbound
    _ = _ := by
      have he : (∫ u in (0:ℝ)..S,abelKernel u) = ∫ u in (0:ℝ)..S,u^(-(1/2:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hS] at hu
        change (sqrt u)⁻¹ = u^(-(1/2:ℝ))
        rw [rpow_neg hu.1,← sqrt_eq_rpow]
      rw [intervalIntegral.integral_const_mul,he,integral_rpow (Or.inl (by norm_num)),
        show -(1/2 : ℝ)+1=1/2 by norm_num,zero_rpow (by norm_num),sub_zero,← sqrt_eq_rpow]
      dsimp only [C]; ring
theorem inverseCosineAbel_cutoff_test_bound {F F' G G' : ℝ → ℝ} {a b S M L : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hS : 0 ≤ S)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hF'₀ : ∀ x ≤ 0, F' x = 0) (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : Continuous G')
    (hGs : ∀ x > S, G x = 0) (hM : ∀ x, ‖G x‖ ≤ M) (hL : ∀ x, ‖G' x‖ ≤ L)
    (A : ℝ) :
    ‖∫ p, inverseCosineAbel F' A p*G p‖ ≤ L*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S)/π) := by
  let K := (Ioc 0 S).indicator (coshAbelKernel A)
  have hK : Measurable K := by
    apply Measurable.indicator _ measurableSet_Ioc
    unfold coshAbelKernel abelKernel
    exact continuous_sqrt.measurable.inv.mul (continuous_cosh.comp (continuous_sqrt.const_mul A)).measurable
  obtain ⟨hKi,hKn⟩ := coshAbelKernel_interval_norm_le A hS
  have hKint : Integrable K := (integrable_indicator_iff measurableSet_Ioc).2 hKi.1
  have hKmass : (∫ p, ‖K p‖) ≤ 2*sqrt S*cosh (|A| * sqrt S) := by
    have he (p : ℝ) : ‖K p‖ = (Ioc 0 S).indicator (fun t => ‖coshAbelKernel A t‖) p := by
      by_cases hp : p ∈ Ioc 0 S <;> simp [K,hp]
    simp_rw [he]
    rwa [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hS]
  have hConv (p : ℝ) (hp : p ≤ S) : radialConvolution F' (coshAbelKernel A) p = radialConvolution F' K p := by
    rw [radialConvolution_apply,radialConvolution_apply]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    change F' t*coshAbelKernel A (p-t) = F' t*K (p-t)
    by_cases ht : t ∈ Icc a b
    · have hlt : p-t ≤ S := (sub_le_self _ (ha.trans ht.1)).trans hp
      by_cases hz : 0 < p-t
      · rw [show K (p-t) = coshAbelKernel A (p-t) from
          indicator_of_mem (show p-t ∈ Ioc 0 S from ⟨hz,hlt⟩) _]
      · have hzero : coshAbelKernel A (p-t) = 0 := by
          simp [coshAbelKernel,abelKernel,sqrt_eq_zero_of_nonpos (le_of_not_gt hz)]
        rw [hzero,show K (p-t) = 0 from indicator_of_notMem
          (show p-t ∉ Ioc 0 S from fun h => hz h.1) _]
    · rw [hF's t ht,zero_mul,zero_mul]
  have he (p : ℝ) : inverseCosineAbel F' A p*G p = π⁻¹*(radialConvolution F' K p*G p) := by
    by_cases hp : p ≤ S
    · rw [inverseCosineAbel_eq_convolution hF'₀,hConv p hp,mul_assoc]
    · simp [hGs p (lt_of_not_ge hp)]
  simp_rw [he]
  rw [integral_const_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  have h := radialConvolution_derivative_test_bound hab hF hF' hG hG' haF hbF hFs hF's
    hK hKint hM hL
  have hLmass : 0 ≤ L*(∫ p, ‖F p‖) := mul_nonneg ((norm_nonneg _).trans (hL 0))
    (integral_nonneg (fun _ => norm_nonneg _))
  calc
    _ ≤ π⁻¹*(L*(∫ p, ‖F p‖)*(∫ p, ‖K p‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ π⁻¹*(L*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKmass hLmass) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv]; ring
end
end H1.ShortC2
end
/- H1S1AbelLargeArgument -/
section
open Filter Function MeasureTheory Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
private def scaledCosineKernel (A T p : ℝ) : ℝ := T*cosineAbelKernel A (T^2-p)
private def scaledCosineKernelDeriv (A T p : ℝ) : ℝ :=
  let v := T^2-p
  T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))
private theorem scaledCosineKernel_hasDerivAt {T p : ℝ} (hp : p < T^2) (A : ℝ) :
    HasDerivAt (scaledCosineKernel A T) (scaledCosineKernelDeriv A T p) p := by
  let v := T^2-p
  have hv : 0 < v := sub_pos.2 hp
  let V (x : ℝ) := T^2-x
  have hV : HasDerivAt V (-1) p := (hasDerivAt_id p).const_sub (T^2)
  have hR := hV.sqrt (ne_of_gt hv)
  have hR₀ : sqrt v ≠ 0 := (sqrt_pos.2 hv).ne'
  have hvalue : scaledCosineKernel A T = fun x => T*(cos (A*sqrt (V x))/sqrt (V x)) := by
    funext x
    simp only [V,scaledCosineKernel,cosineAbelKernel,abelKernel,div_eq_mul_inv,mul_comm (cos _)]
  rw [hvalue]
  have h := (((hR.const_mul A).cos).div hR hR₀).const_mul T
  refine h.congr_deriv ?_
  change T*(((-sin (A*sqrt v)*(A*(-1/(2*sqrt v))))*sqrt v-
    cos (A*sqrt v)*(-1/(2*sqrt v)))/(sqrt v)^2) = _
  change _ = T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))
  rw [sq_sqrt hv.le]
  field_simp [hv.ne',hR₀]
  ring
private theorem scaledCosineKernel_large_bounds {T p S : ℝ} (hT : 1 ≤ T) (hTS : 2*S ≤ T^2)
    (hp : p ≤ S) (A : ℝ) :
    ‖scaledCosineKernel A T p‖ ≤ 2 ∧ ‖scaledCosineKernelDeriv A T p‖ ≤ |A| + 2 := by
  let v := T^2-p
  have hT₀ := zero_lt_one.trans_le hT
  have hv : 0 < v := by dsimp only [v]; linarith only [hTS,hp,sq_pos_of_pos hT₀]
  have hTr : T/2 ≤ sqrt v := by
    apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [div_pow,sq_sqrt hv.le]
    dsimp only [v]; linarith only [hTS,hp,sq_nonneg T]
  have hTv : T ≤ 2*v := by
    dsimp only [v]
    nlinarith only [hTS,hp,mul_le_mul_of_nonneg_left hT hT₀.le]
  have hR : 0 < sqrt v := sqrt_pos.2 hv
  have hR₁ : 1/2 ≤ sqrt v := (by linarith only [hT] : 1/2 ≤ T/2).trans hTr
  refine ⟨?_,?_⟩
  · change ‖T*((sqrt v)⁻¹*cos (A*sqrt v))‖ ≤ 2
    rw [norm_mul,norm_mul,Real.norm_of_nonneg hT₀.le,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le),Real.norm_eq_abs]
    calc
      _ ≤ T*((sqrt v)⁻¹*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (inv_nonneg.mpr hR.le)) hT₀.le
      _ ≤ _ := by rw [mul_one,← div_eq_mul_inv]; exact (div_le_iff₀ hR).2 (by linarith only [hTr])
  · change ‖T*(A*sin (A*sqrt v)/(2*v)+cos (A*sqrt v)/(2*v*sqrt v))‖ ≤ _
    have hv₂ : 0 < 2*v := by positivity
    have hA : |A*sin (A*sqrt v)/(2*v)| ≤ |A|/(2*v) := by
      rw [abs_div,abs_mul,abs_of_pos hv₂]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) hv₂.le
    have hC : |cos (A*sqrt v)/(2*v*sqrt v)| ≤ 1/(2*v*sqrt v) := by
      rw [abs_div,abs_of_pos (mul_pos hv₂ hR)]
      exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
    rw [norm_mul,Real.norm_of_nonneg hT₀.le,Real.norm_eq_abs]
    calc
      _ ≤ T*(|A|/(2*v)+1/(2*v*sqrt v)) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add hA hC)) hT₀.le
      _ = (T/(2*v)) * |A| + (T/(2*v))*(1/sqrt v) := by ring
      _ ≤ 1 * |A| + 1*2 := by
        have ht : T/(2*v) ≤ 1 := (div_le_one₀ hv₂).2 hTv
        have hs : 1/sqrt v ≤ 2 := (div_le_iff₀ hR).2 (by linarith only [hR₁])
        exact add_le_add (mul_le_mul_of_nonneg_right ht (abs_nonneg _))
          (mul_le_mul ht hs (by positivity) zero_le_one)
      _ = _ := by ring
theorem inverseCosineAbel_large_argument_le {F F' χ χ' : ℝ → ℝ} {a b S T B₀ B₁ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hS : 0 ≤ S) (hT : 1 ≤ T) (hTS : 2*S ≤ T^2)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : Continuous F') (haF : F a = 0) (hbF : F b = 0)
    (hFs : ∀ x ∉ Icc a b, F x = 0) (hF's : ∀ x ∉ Icc a b, F' x = 0)
    (hF'₀ : ∀ x ≤ 0, F' x = 0)
    (hχ : ∀ p, HasDerivAt χ (χ' p) p) (hχ' : Continuous χ')
    (hχs : ∀ p > S, χ p = 0 ∧ χ' p = 0)
    (hB₀ : ∀ p, ‖χ p‖ ≤ B₀) (hB₁ : ∀ p, ‖χ' p‖ ≤ B₁) (A : ℝ) :
    ‖T*(∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤
      (2*B₁+(|A| + 2)*B₀)*(∫ p, ‖F p‖)*(2*sqrt S*cosh (|A| * sqrt S)/π) := by
  let G (p : ℝ) := χ p*scaledCosineKernel A T p
  let G' (p : ℝ) := χ' p*scaledCosineKernel A T p+χ p*scaledCosineKernelDeriv A T p
  have hχc : Continuous χ := continuous_iff_continuousAt.2 (fun p => (hχ p).continuousAt)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hsT : S < T^2 := by linarith only [hTS,sq_pos_of_pos hT₀]
  have h0 (p : ℝ) (hp : S < p) : G p = 0 ∧ G' p = 0 := by
    obtain ⟨h₀,h₁⟩ := hχs p hp
    simp only [G,G',h₀,h₁,zero_mul,zero_add,and_self]
  have hG (p : ℝ) : HasDerivAt G (G' p) p := by
    by_cases hp : p < T^2
    · exact (hχ p).mul (scaledCosineKernel_hasDerivAt hp A)
    · have hpos := hsT.trans_le (le_of_not_gt hp)
      have he : G =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hpos) (fun p hp => (h0 p hp).1)
      rw [(h0 p hpos).2]
      exact (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq he
  have hGc : Continuous G' := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p < T^2
    · have hD : ContinuousAt (fun x : ℝ => T^2-x) p := (continuous_const.sub continuous_id).continuousAt
      have hR : ContinuousAt (fun x : ℝ => sqrt (T^2-x)) p := continuous_sqrt.continuousAt.comp hD
      have hArg : ContinuousAt (fun x : ℝ => A*sqrt (T^2-x)) p := hR.const_mul A
      have hD₀ := sub_pos.2 hp
      have hR₀ := sqrt_pos.2 hD₀
      have hder : ContinuousAt (scaledCosineKernelDeriv A T) p := by
        unfold scaledCosineKernelDeriv
        have h₂ : 2*(T^2-p) ≠ 0 := mul_ne_zero (by norm_num) hD₀.ne'
        exact (((continuous_sin.continuousAt.comp hArg).const_mul A |>.div (hD.const_mul 2)
          h₂).add ((continuous_cos.continuousAt.comp hArg).div
          ((hD.const_mul 2).mul hR) (mul_ne_zero h₂ hR₀.ne'))).const_mul T
      exact (hχ'.continuousAt.mul (scaledCosineKernel_hasDerivAt hp A).continuousAt).add
        (hχc.continuousAt.mul hder)
    · have hpos := hsT.trans_le (le_of_not_gt hp)
      have he : G' =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
        Filter.mem_of_superset (Ioi_mem_nhds hpos) (fun p hp => (h0 p hp).2)
      exact continuousAt_const.congr he.symm
  have hM (p : ℝ) : ‖G p‖ ≤ 2*B₀ := by
    by_cases hp : p ≤ S
    · dsimp only [G]
      rw [norm_mul,mul_comm 2]
      exact mul_le_mul (hB₀ p) (scaledCosineKernel_large_bounds hT hTS hp A).1 (norm_nonneg _) ((norm_nonneg _).trans (hB₀ p))
    · rw [(h0 p (lt_of_not_ge hp)).1,norm_zero]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (hB₀ p))
  have hL (p : ℝ) : ‖G' p‖ ≤ 2*B₁+(|A| + 2)*B₀ := by
    by_cases hp : p ≤ S
    · obtain ⟨h₁,h₂⟩ := scaledCosineKernel_large_bounds hT hTS hp A
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      rw [mul_comm 2 B₁,mul_comm (|A| + 2) B₀]
      exact add_le_add (mul_le_mul (hB₁ p) h₁ (norm_nonneg _) ((norm_nonneg _).trans (hB₁ p)))
        (mul_le_mul (hB₀ p) h₂ (norm_nonneg _) ((norm_nonneg _).trans (hB₀ p)))
    · rw [(h0 p (lt_of_not_ge hp)).2,norm_zero]
      have : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ p)
      have : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ p)
      positivity
  have hMass := inverseCosineAbel_cutoff_test_bound ha hab hS hF hF' haF hbF hFs hF's hF'₀ hG hGc
    (fun p hp => (h0 p hp).1) hM hL A
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (0:ℝ) (T^2))
    (f := fun p => inverseCosineAbel F' A p*G p) (fun p hp => by
      by_cases h : p ≤ 0
      · rw [inverseCosineAbel_zero_left h hF'₀,zero_mul]
      · rw [(h0 p (hsT.trans (lt_of_not_ge fun h' => hp ⟨lt_of_not_ge h,h'⟩))).1,mul_zero]),
    ← intervalIntegral.integral_of_le (sq_nonneg T)] at hMass
  refine le_trans (le_of_eq (congrArg norm ?_)) hMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only [G,scaledCosineKernel]
  ring
end
end H1.ShortC2
end
/- H1S1AbelTruncatedTail -/
section
open Filter Function MeasureTheory Real Set
open scoped Topology ContDiff
namespace H1.ShortC2
noncomputable section
private def smallProductCutoff (p : ℝ) : ℝ := smoothTransition (2-4*p)
private theorem smallProductCutoff_smooth : ContDiff ℝ ∞ smallProductCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
private theorem smallProductCutoff_deriv_continuous : Continuous (deriv smallProductCutoff) :=
  (smallProductCutoff_smooth.of_le (show (1:ℕ∞ω) ≤ ∞ from
    WithTop.coe_le_coe.2 (show (1:ℕ∞) ≤ ⊤ from le_top))).continuous_deriv_one
private theorem smallProductCutoff_one {p : ℝ} (hp : p ≤ 1/4) : smallProductCutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith only [hp])
private theorem smallProductCutoff_zero {p : ℝ} (hp : 1/2 ≤ p) : smallProductCutoff p = 0 :=
  smoothTransition.zero_of_nonpos (by linarith only [hp])
private theorem smallProductCutoff_deriv_zero {p : ℝ} (hp : (1/2:ℝ) < p) : deriv smallProductCutoff p = 0 := by
  have h : smallProductCutoff =ᶠ[𝓝 p] (fun _ => 0) :=
    Filter.mem_of_superset (Ioi_mem_nhds hp) (fun _ ht => smallProductCutoff_zero (show (1/2:ℝ) < _ from ht).le)
  rw [h.deriv_eq,deriv_const]
private theorem smallProductCutoff_deriv_bounded : ∃ L ≥ 0, ∀ p, ‖deriv smallProductCutoff p‖ ≤ L := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (smallProductCutoff_deriv_continuous.continuousOn (s := Icc (1/4:ℝ) (1/2)))
  refine ⟨max 0 L,le_max_left _ _,fun p => ?_⟩
  rcases lt_or_ge p (1/4) with h | h
  · have he : smallProductCutoff =ᶠ[𝓝 p] (fun _ => 1) :=
      Filter.mem_of_superset (Iio_mem_nhds h) (fun q hq => smallProductCutoff_one (show q < (1/4:ℝ) from hq).le)
    rw [he.deriv_eq,deriv_const,norm_zero]
    exact le_max_left _ _
  · rcases le_or_gt p (1/2) with h' | h'
    · exact (hL p ⟨h,h'⟩).trans (le_max_right _ _)
    · rw [smallProductCutoff_deriv_zero h',norm_zero]
      exact le_max_left _ _
private theorem cosineAbelKernel_norm_le (A p : ℝ) : ‖cosineAbelKernel A p‖ ≤ abelKernel p := by
  rw [cosineAbelKernel,abelKernel,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _)),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (sqrt_nonneg _)) (abs_cos_le_one _)
private theorem shiftedAbelKernel_intervalIntegrable (v a b : ℝ) :
    IntervalIntegrable (fun p => abelKernel (v-p)) volume a b := by
  have h := ((intervalIntegrable_abelKernel (v-b)).symm.trans (intervalIntegrable_abelKernel (v-a))).comp_sub_left v
  simpa only [sub_sub_cancel] using h.symm
private theorem weighted_cosineAbelKernel_integrable {G : ℝ → ℝ} (hG : Continuous G) (A T : ℝ)
    {u v : ℝ} : IntervalIntegrable (fun p => G p*cosineAbelKernel A (T^2-p)) volume u v := by
  have hI := shiftedAbelKernel_intervalIntegrable (T^2) u v
  have hJ : IntervalIntegrable (fun p => cosineAbelKernel A (T^2-p)) volume u v := by
    apply hI.mono_fun
    · exact ((continuous_sqrt.measurable.inv.mul (continuous_cos.measurable.comp
        (continuous_sqrt.const_mul A).measurable)).comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    · exact Eventually.of_forall (fun p => (cosineAbelKernel_norm_le A (T^2-p)).trans
        (le_abs_self (abelKernel (T^2-p))))
  simpa only [mul_comm] using hJ.mul_continuousOn hG.continuousOn
private theorem scaled_integral_cosineAbelKernel_le {G : ℝ → ℝ} (hG : Continuous G)
    (A : ℝ) {T S M : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (hM : 0 ≤ M)
    (hGs : ∀ p > S, G p = 0) (hGm : ∀ p, ‖G p‖ ≤ M) :
    ‖T*(∫ p in (0:ℝ)..(T^2), G p*cosineAbelKernel A (T^2-p))‖ ≤ 2*S*M := by
  let Z := min S (T^2)
  let f (p : ℝ) := G p*cosineAbelKernel A (T^2-p)
  have hZ : 0 ≤ Z := le_min hS (sq_nonneg T)
  have hZT : Z ≤ T^2 := min_le_right _ _
  have hf (u v : ℝ) : IntervalIntegrable f volume u v := weighted_cosineAbelKernel_integrable hG A T
  have hz : (∫ p in Z..(T^2), f p) = 0 := by
    rw [intervalIntegral.integral_of_le hZT]
    calc
      _ = ∫ p in Ioc Z (T^2),(0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro p hp
        have hp' : S < p := lt_of_not_ge (fun h => (not_lt_of_ge (le_min h hp.2)) hp.1)
        simp only [f,hGs p hp',zero_mul]
      _ = 0 := by simp
  change ‖T*(∫ p in (0:ℝ)..(T^2),f p)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 Z) (hf Z (T^2)),hz,add_zero,
    norm_mul,Real.norm_of_nonneg hT]
  have hK := shiftedAbelKernel_intervalIntegrable (T^2) 0 Z
  have hKn : (∫ p in (0:ℝ)..Z,abelKernel (T^2-p)) = 2*(T-sqrt (T^2-Z)) := by
    rw [intervalIntegral.integral_comp_sub_left,sub_zero]
    have he : (∫ p in (T^2-Z)..(T^2),abelKernel p) = ∫ p in (T^2-Z)..(T^2),p^(-(1/2:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro p hp
      have hp₀ := (sub_nonneg.2 hZT).trans (uIcc_of_le (sub_le_self _ hZ) ▸ hp).1
      change (sqrt p)⁻¹ = p^(-(1/2:ℝ))
      rw [rpow_neg hp₀,← sqrt_eq_rpow]
    rw [he,integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1=1/2 by norm_num,
      ← sqrt_eq_rpow,← sqrt_eq_rpow,sqrt_sq hT]
    ring
  have hr := sqrt_nonneg (T^2-Z)
  have hTr : 0 ≤ T-sqrt (T^2-Z) := sub_nonneg.2 (by
    have h := sqrt_le_sqrt (sub_le_self (T^2) hZ)
    rwa [sqrt_sq hT] at h)
  have hScale : T*(T-sqrt (T^2-Z)) ≤ S := by
    have h := sq_sqrt (sub_nonneg.2 hZT)
    nlinarith only [h,mul_nonneg hr hTr,show Z ≤ S from min_le_left _ _]
  calc
    _ ≤ T*(∫ p in (0:ℝ)..Z, ‖f p‖) := mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hZ) hT
    _ ≤ T*(∫ p in (0:ℝ)..Z, M*abelKernel (T^2-p)) := by
      apply mul_le_mul_of_nonneg_left _ hT
      apply intervalIntegral.integral_mono_on hZ (hf _ _).norm (hK.const_mul M)
      intro p _
      exact (norm_mul _ _).le.trans (mul_le_mul (hGm p) (cosineAbelKernel_norm_le A (T^2-p)) (norm_nonneg _) hM)
    _ = 2*M*(T*(T-sqrt (T^2-Z))) := by rw [intervalIntegral.integral_const_mul,hKn]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ 2*M)).trans_eq (by ring)
theorem inverseCosineAbel_truncated_tail_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {F F' χ : ℝ → ℝ} {a b T A : ℝ} (ha : 0 < a) (hab : a ≤ b)
      (hb : b ≤ 1/8) (hT : 1 ≤ T) (hA : |A| ≤ M)
      (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
      (haF : F a = 0) (hbF : F b = 0) (hs : ∀ p ∉ Icc a b, F p = 0 ∧ F' p = 0)
      (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
      (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0),
      ‖T*(∫ p in (0:ℝ)..(T^2), χ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤
        C*(∫ p in a..b, |F p|) := by
  obtain ⟨L,hL,hLd⟩ := smallProductCutoff_deriv_bounded
  let C₁ := (2*L+(M+2))*(2*sqrt (1/2)*cosh (M*sqrt (1/2))/π)
  let C₂ := 16*((M*sqrt 2+1)*cosh (M*sqrt 2))/π
  refine ⟨C₁+4*C₂,by dsimp only [C₁,C₂]; positivity,?_⟩
  intro F F' χ a b T A ha hab hb hT hA hF hF' haF hbF hs hχ hχ₀ hχ₁ hχa hχb
  let θ := smallProductCutoff
  let W := ∫ p in a..b, |F p|
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  have hθ₀ (p : ℝ) : 0 ≤ θ p := smoothTransition.nonneg _
  have hθ₁ (p : ℝ) : θ p ≤ 1 := smoothTransition.le_one _
  have hW' : (∫ p, ‖F p‖) = W := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) (f := fun p => ‖F p‖)
      (fun p hp => by rw [(hs p hp).1,norm_zero]),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
    simp only [W,Real.norm_eq_abs]
  have hT₂ : 2*(1/2:ℝ) ≤ T^2 := by nlinarith only [hT,sq_nonneg (T-1)]
  have hmain := inverseCosineAbel_large_argument_le ha.le hab (by norm_num : (0:ℝ) ≤ 1/2) hT hT₂
    hF hF' haF hbF (fun p hp => (hs p hp).1) (fun p hp => (hs p hp).2)
    (fun p hp => (hs p (fun h => not_le_of_gt (hp.trans_lt ha) h.1)).2)
    (χ := θ) (fun p => (smallProductCutoff_smooth.differentiable (by simp) p).hasDerivAt)
    smallProductCutoff_deriv_continuous
    (fun p hp => ⟨smallProductCutoff_zero hp.le,smallProductCutoff_deriv_zero hp⟩)
    (fun p => by rw [Real.norm_of_nonneg (hθ₀ p)]; exact hθ₁ p) hLd A
  have hmain' : ‖T*(∫ p in (0:ℝ)..(T^2), θ p*inverseCosineAbel F' A p*cosineAbelKernel A (T^2-p))‖ ≤ C₁*W := by
    rw [hW',mul_one] at hmain
    refine hmain.trans ?_
    have hc : cosh (|A| * sqrt (1/2)) ≤ cosh (M*sqrt (1/2)) := by
      apply cosh_le_cosh.mpr
      rw [abs_mul,abs_mul,abs_abs,abs_of_nonneg hM,abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hA (sqrt_nonneg _)
    dsimp only [C₁]
    calc
      _ ≤ (2*L+(M+2))*W*(2*sqrt (1/2)*cosh (M*sqrt (1/2))/π) := by gcongr
      _ = _ := by ring
  let K := inverseCosineAbel F' A
  let G (p : ℝ) := (χ p-θ p)*K p
  have hK : Continuous K := (continuous_inverseCosineAbel hF').comp (continuous_const.prodMk continuous_id)
  have hG : Continuous G := (hχ.sub smallProductCutoff_smooth.continuous).mul hK
  have hsG (p : ℝ) (hp : 2 < p) : G p = 0 := by
    change (χ p-smallProductCutoff p)*K p = 0
    rw [hχb p hp,smallProductCutoff_zero (p := p) (by linarith only [hp]),sub_self,zero_mul]
  have hGb (p : ℝ) : ‖G p‖ ≤ C₂*W := by
    by_cases h₀ : p ≤ 1/4
    · simp only [G,θ,hχa p (h₀.trans (by norm_num)),smallProductCutoff_one h₀,sub_self,zero_mul,norm_zero]
      dsimp only [C₂]; positivity
    by_cases h₁ : p ≤ 2
    · have hp : 0 < p := (by norm_num : (0:ℝ) < 1/4).trans (lt_of_not_ge h₀)
      have hpr : 1/2 ≤ sqrt p := by
        rw [← show sqrt (1/4:ℝ) = 1/2 by norm_num]
        exact sqrt_le_sqrt (le_of_not_ge h₀)
      have hden : 1/8 ≤ p*sqrt p := by nlinarith only [mul_le_mul (le_of_not_ge h₀) hpr (by norm_num) hp.le]
      have hFar := inverseCosineAbel_far_bound ha hab (by linarith only [hb,lt_of_not_ge h₀] : 2*b ≤ p)
        h₁ hF hF' haF hbF (fun p hp => (hs p hp).2) hA
      have hχθ : |χ p-θ p| ≤ 1 := abs_le.2 ⟨by linarith only [hχ₀ p,hθ₁ p],by linarith only [hχ₁ p,hθ₀ p]⟩
      rw [show G p = _ from rfl,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) hχθ).trans (hFar.trans ?_)
      apply mul_le_mul_of_nonneg_right _ hW
      dsimp only [C₂]
      rw [show π*p*sqrt p = π*(p*sqrt p) by ring,show 16*((M*sqrt 2+1)*cosh (M*sqrt 2))/π =
        (2*((M*sqrt 2+1)*cosh (M*sqrt 2)))/(π*(1/8)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
    · rw [hsG p (lt_of_not_ge h₁),norm_zero]
      dsimp only [C₂]; positivity
  have he : (∫ p in (0:ℝ)..(T^2),χ p*K p*cosineAbelKernel A (T^2-p)) =
      (∫ p in (0:ℝ)..(T^2), θ p*K p*cosineAbelKernel A (T^2-p))+
      (∫ p in (0:ℝ)..(T^2), G p*cosineAbelKernel A (T^2-p)) := by
    have hθK : Continuous (fun p => θ p*K p) := smallProductCutoff_smooth.continuous.mul hK
    rw [← intervalIntegral.integral_add (weighted_cosineAbelKernel_integrable hθK A T)
      (weighted_cosineAbelKernel_integrable hG A T)]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp only [G]; ring
  change ‖T*(∫ p in (0:ℝ)..(T^2),χ p*K p*cosineAbelKernel A (T^2-p))‖ ≤ _
  rw [he,mul_add]
  exact (norm_add_le _ _).trans ((add_le_add hmain' (scaled_integral_cosineAbelKernel_le hG A
    (zero_le_one.trans hT) (by norm_num : (0:ℝ) ≤ 2) (by dsimp only [C₂]; positivity) hsG hGb)).trans_eq (by ring))
end
end H1.ShortC2
end
/- H1S1OrbitalTail -/
section
open Filter MeasureTheory Real Set
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
private theorem integrable_ratio_weight {B : ℝ → ℝ} (hB : Continuous B)
    (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) : IntegrableOn (fun w => B w/w) (Ioi (0:ℝ)) := by
  have h : ContinuousOn (fun w => B w/w) (Icc (2:ℝ) 3) :=
    hB.continuousOn.div continuous_id.continuousOn (fun w hw =>
      ((by norm_num : 0 < (2:ℝ)).trans_le hw.1).ne')
  have hI : IntegrableOn (fun w => B w/w) (Icc (2:ℝ) 3) := h.integrableOn_compact isCompact_Icc
  have hJ := (integrable_indicator_iff measurableSet_Icc).2 hI
  have he : (Icc (2:ℝ) 3).indicator (fun w => B w/w) = (fun w => B w/w) := by
    funext w
    by_cases hw : w ∈ Icc (2:ℝ) 3
    · rw [indicator_of_mem hw]
    · rw [indicator_of_notMem hw,hBs w hw,zero_div]
  rw [he] at hJ
  exact hJ.integrableOn
private theorem orbitalAngleScale_abs_le {ε₁ ε₂ w : ℝ} (h₁ : |ε₁| ≤ 1) (h₂ : |ε₂| ≤ 1)
    (hw : w ∈ Icc (2:ℝ) 3) : |orbitalAngleScale ε₁ ε₂ w| ≤ 8*π := by
  have hw₀ := (by norm_num : (0:ℝ) < 2).trans_le hw.1
  have hwi : w⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((by norm_num : (1:ℝ) ≤ 2).trans hw.1)
  rw [orbitalAngleScale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  calc
    _ ≤ (2*π)*(|ε₁*w|+|ε₂*w⁻¹|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (2*π)*(3+1) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hw₀.le,abs_of_nonneg (inv_nonneg.2 hw₀.le)]
      exact mul_le_mul_of_nonneg_left (add_le_add (by simpa only [one_mul] using
        (mul_le_mul h₁ hw.2 hw₀.le (by norm_num))) (by simpa only [one_mul] using
        (mul_le_mul h₂ hwi (inv_nonneg.2 hw₀.le) zero_le_one))) (by positivity)
    _ = _ := by ring
theorem unfoldedGram_inverseOrbital_error_le :
    ∃ C ≥ 0, ∀ {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
      {F F' B χ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/8)
      (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F') (haF : F a = 0) (hbF : F b = 0)
      (hs : ∀ p ∉ Icc a b, F p = 0 ∧ F' p = 0)
      (hB : Continuous B) (hB₀ : ∀ w, 0 ≤ B w) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
      (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
      (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
      (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0)
      {ε₁ ε₂ : ℝ} (h₁ : |ε₁| ≤ 1) (h₂ : |ε₂| ≤ 1),
      let T := gramScale n m c
      let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
        (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ
      ‖G-((2*T*F (T^2):ℝ):ℂ)‖ ≤ if T ≤ 1 then 0 else C*(∫ p in a..b, |F p|) := by
  obtain ⟨K,hK,hTail⟩ := inverseCosineAbel_truncated_tail_le (M := 8*π) (by positivity)
  refine ⟨2*K,by positivity,?_⟩
  intro n m c hn hm hc F F' B χ a b ha hab hb hF hF' haF hbF hs hB hB₀ hBs hBmass hχ hχ₀ hχ₁ hχa hχb ε₁ ε₂ h₁ h₂
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂ (inverseOrbitalProfile F' B χ ε₁ ε₂) u ξ
  change ‖G-((2*T*F (T^2):ℝ):ℂ)‖ ≤ if T ≤ 1 then 0 else _
  have hleft (p : ℝ) (hp : p ≤ a/2) : F' p = 0 := (hs p (fun h =>
    (not_le_of_gt (hp.trans_lt (half_lt_self ha))) h.1)).2
  by_cases hT₁ : T ≤ 1
  · rw [if_pos hT₁,show G = ((2*T*F (T^2):ℝ):ℂ) from
      unfoldedGram_eq_inverseOrbital_source hn hm hc hF hF'
        (hs 0 (fun h => ha.not_ge h.1)).1 hB hχ (half_pos ha) hleft hBs hBmass
        (fun p hp => hχa p (hp.2.le.trans (by nlinarith only [hT₁,mul_le_mul_of_nonneg_left hT₁ hT.le]))) ε₁ ε₂,
      sub_self,norm_zero]
  have hT' : 1 < T := lt_of_not_ge hT₁
  have hFzero : F (T^2) = 0 := (hs _ (fun h => by nlinarith only [h.2,hb,hT',sq_nonneg (T-1)])).1
  rw [if_neg hT₁,hFzero,mul_zero,Complex.ofReal_zero,sub_zero]
  let W := ∫ p in a..b, |F p|
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  let I (w : ℝ) := ∫ p in (0:ℝ)..(T^2),χ p*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w) p*
    cosineAbelKernel (orbitalAngleScale ε₁ ε₂ w) (T^2-p)
  let f (w : ℝ) := (B w/w)*(T*I w)
  have hOut : G = ((2*(∫ w in Ioi (0:ℝ), f w):ℝ):ℂ) := by
    rw [show G = ((2*T*(∫ w in Ioi (0:ℝ), (B w/w)*I w):ℝ):ℂ) from
      unfoldedGram_eq_inverseOrbital_cutoff hn hm hc hF' hB hχ (half_pos ha) hleft hBs ε₁ ε₂]
    congr 1
    rw [mul_assoc,← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w _
    dsimp only [f]; ring
  rw [hOut,Complex.norm_real,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hPoint (w : ℝ) (hw : w ∈ Ioi (0:ℝ)) : ‖f w‖ ≤ (K*W)*(B w/w) := by
    have hbw : 0 ≤ B w/w := div_nonneg (hB₀ w) hw.le
    by_cases hw' : w ∈ Icc (2:ℝ) 3
    · have ht := hTail ha hab hb hT'.le (orbitalAngleScale_abs_le h₁ h₂ hw') hF hF' haF hbF hs
        hχ hχ₀ hχ₁ hχa hχb
      rw [show f w = _ from rfl,norm_mul,Real.norm_of_nonneg hbw,mul_comm (K*W)]
      exact mul_le_mul_of_nonneg_left ht hbw
    · simp only [f,hBs w hw',zero_div,zero_mul,norm_zero,mul_zero,le_rfl]
  have hi := (integrable_ratio_weight hB hBs).const_mul (K*W)
  have h : ‖∫ w in Ioi (0:ℝ), f w‖ ≤ K*W := calc
    _ ≤ ∫ w in Ioi (0:ℝ), ‖f w‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w in Ioi (0:ℝ), (K*W)*(B w/w) := integral_mono_of_nonneg
      (Eventually.of_forall (fun w => norm_nonneg (f w))) hi
      ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
    _ = _ := by rw [integral_const_mul,hBmass,mul_one]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp only [W]; ring)
end
end H1.ShortC2
end
/- H1S1SwappedGramRemainder -/
section
open Finset MeasureTheory Real Set
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
def swappedGramOrbitalRemainder (F F' B χ : ℝ → ℝ) (X : ℝ) (j n : ℤ) (c : ℕ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  let N := (n.natAbs:ℝ)
  let J := (j.natAbs:ℝ)
  let T := gramScale N J c
  let e₁ := -(n:ℝ)/N
  let e₂ := -(j:ℝ)/J
  let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand N J c e₁ e₂
    (inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ e₁ e₂) u ξ
  exact (c:ℝ)⁻¹ • (completeKloosterman c j n * (G-((2*T*scaledAbelSource F X (T^2):ℝ):ℂ)))
private theorem completeKloosterman_norm_le_modulus {c : ℕ} [NeZero c] (j n : ℤ) :
    ‖completeKloosterman c j n‖ ≤ (c:ℝ) := by
  rw [completeKloosterman_eq_sum_units]
  refine (norm_sum_le _ _).trans ?_
  simp only [stdAddChar_norm,sum_const,nsmul_eq_mul,mul_one,card_univ,ZMod.card_units_eq_totient]
  exact_mod_cast Nat.totient_le c
private theorem swappedGramOrbitalRemainder_le {B χ : ℝ → ℝ}
    (hB : Continuous B) (hB₀ : ∀ w, 0 ≤ B w) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
    (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0) :
    ∃ C ≥ 0, ∀ {a b X : ℝ} (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) (hXb : X^2*b ≤ 1/8)
      {F F' : ℝ → ℝ} (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F') (haF : F a = 0) (hbF : F b = 0)
      (hs : ∀ p ∉ Icc a b, F p = 0 ∧ F' p = 0) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
      {c : ℕ} (hc : 0 < c),
      ‖swappedGramOrbitalRemainder F F' B χ X j n c‖ ≤
        if gramScale (n.natAbs:ℝ) (j.natAbs:ℝ) c ≤ 1 then 0 else C*X*(∫ p in a..b, |F p|) := by
  obtain ⟨C,hC,hBound⟩ := unfoldedGram_inverseOrbital_error_le
  refine ⟨C,hC,?_⟩
  intro a b X ha hab hX hXb F F' hF hF' haF hbF hs j n hj hn c hc
  letI : NeZero c := ⟨hc.ne'⟩
  have hc₀ : (0:ℝ) < c := Nat.cast_pos.2 hc
  let N := (n.natAbs:ℝ)
  let J := (j.natAbs:ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hJ : 0 < J := Nat.cast_pos.2 (Int.natAbs_pos.2 hj)
  have hAngle {z : ℤ} (hz : z ≠ 0) : |-(z:ℝ)/(z.natAbs:ℝ)| ≤ 1 := by
    have hAbs : |(z:ℝ)| = (z.natAbs:ℝ) := by
      rcases le_or_gt 0 z with h | h
      · rw [abs_of_nonneg (by exact_mod_cast h : (0:ℝ) ≤ z)]
        symm
        simpa only [Int.cast_natCast] using congrArg (fun u : ℤ => (u:ℝ)) (Int.natAbs_of_nonneg h)
      · rw [abs_of_neg (by exact_mod_cast h : (z:ℝ) < 0)]
        have he := Int.natAbs_of_nonneg (neg_nonneg.2 h.le)
        rw [Int.natAbs_neg] at he
        symm
        simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun u : ℤ => (u:ℝ)) he
    have hpos : (0:ℝ) < z.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hz)
    rw [abs_div,abs_neg,hAbs,abs_of_pos hpos,div_self hpos.ne']
  let T := gramScale N J c
  let e₁ := -(n:ℝ)/N
  let e₂ := -(j:ℝ)/J
  let G := ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand N J c e₁ e₂
    (inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ e₁ e₂) u ξ
  have hFs (p : ℝ) (hp : p ∉ Icc (X^2*a) (X^2*b)) :
      scaledAbelSource F X p = 0 ∧ scaledAbelSourceDeriv F' X p = 0 := by
    simp only [scaledAbelSource,scaledAbelSourceDeriv,
      scaledAbelSource_zero_off hX (fun v hv => (hs v hv).1) hp,
      scaledAbelSource_zero_off hX (fun v hv => (hs v hv).2) hp,zero_div,and_self]
  have hF'c : Continuous (scaledAbelSourceDeriv F' X) := (hF'.comp (continuous_id.div_const _)).div_const _
  have he (p : ℝ) : X^2*p/X^2 = p := by field_simp [hX.ne']
  have h := hBound hN hJ hc₀ (mul_pos (sq_pos_of_pos hX) ha)
    (mul_le_mul_of_nonneg_left hab (sq_nonneg X)) hXb (hasDerivAt_scaledAbelSource hF hX) hF'c
    (by simp only [scaledAbelSource,he,haF,zero_div]) (by simp only [scaledAbelSource,he,hbF,zero_div])
    hFs hB hB₀ hBs hBmass hχ hχ₀ hχ₁ hχa hχb (hAngle hn) (hAngle hj)
  dsimp only at h
  rw [scaledAbelSource_mass F hX a b] at h
  rw [swappedGramOrbitalRemainder,dif_neg hc.ne',norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 hc₀.le),norm_mul]
  change (c:ℝ)⁻¹*(‖completeKloosterman c j n‖*‖G-((2*T*scaledAbelSource F X (T^2):ℝ):ℂ)‖) ≤ _
  calc
    _ ≤ (c:ℝ)⁻¹*((c:ℝ)*‖G-((2*T*scaledAbelSource F X (T^2):ℝ):ℂ)‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (completeKloosterman_norm_le_modulus j n)
        (norm_nonneg _)) (inv_nonneg.2 hc₀.le)
    _ = ‖G-((2*T*scaledAbelSource F X (T^2):ℝ):ℂ)‖ := by rw [← mul_assoc,inv_mul_cancel₀ hc₀.ne',one_mul]
    _ ≤ _ := h.trans_eq (by split <;> ring)
theorem swappedGram_orbital_remainder_sum_le {B χ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hB : Continuous B) (hB₀ : ∀ w, 0 ≤ B w) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
    (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0) :
    ∃ C ≥ 0, ∀ {P a b : ℝ} (hP : 1 ≤ P) (ha : 0 < a) (hab : a ≤ b)
      (Q : Finset ℕ) (K : ℕ) (I J : Finset ℤ) (hI : (I.card:ℝ) ≤ 2*P) (hJ : (J.card:ℝ) ≤ 2*P)
      (hIs : ∀ j ∈ I, j ≠ 0 ∧ (j.natAbs:ℝ) ≤ 2*P) (hJs : ∀ n ∈ J, n ≠ 0 ∧ (n.natAbs:ℝ) ≤ 2*P)
      (X : ℕ → ℝ) (hX : ∀ q ∈ Q, 0 < X q ∧ X q ≤ P⁻¹ ∧ (X q)^2*b ≤ 1/8)
      (F F' : ℕ → ℤ → ℤ → ℝ → ℝ)
      (hF : ∀ q ∈ Q, ∀ j ∈ I, ∀ n ∈ J, ∀ p, HasDerivAt (F q j n) (F' q j n p) p)
      (hF' : ∀ q ∈ Q, ∀ j ∈ I, ∀ n ∈ J, Continuous (F' q j n))
      (hFab : ∀ q ∈ Q, ∀ j ∈ I, ∀ n ∈ J, F q j n a = 0 ∧ F q j n b = 0)
      (hFs : ∀ q ∈ Q, ∀ j ∈ I, ∀ n ∈ J, ∀ p ∉ Icc a b, F q j n p = 0 ∧ F' q j n p = 0)
      {M : ℝ} (hM : 0 ≤ M) (hMass : ∀ q ∈ Q, ∀ j ∈ I, ∀ n ∈ J, (∫ p in a..b, |F q j n p|) ≤ M),
      (∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        ∑ j ∈ I, ∑ n ∈ J, ‖swappedGramOrbitalRemainder (F q j n) (F' q j n) B χ (X q) j n c‖) ≤
        C*M*P^2*(2*P)^η := by
  obtain ⟨E,hE,hTail⟩ := swappedGramOrbitalRemainder_le hB hB₀ hBs hBmass hχ hχ₀ hχ₁ hχa hχb
  obtain ⟨D,hD,hDiv⟩ := H1Head.divisorCard_powerEnvelope η hη
  refine ⟨8*E*D,by positivity,?_⟩
  intro P a b hP ha hab Q K I J hI hJ hIs hJs X hX F F' hF hF' hFab hFs M hM hMass
  let L := ⌊2*P⌋₊
  have hL : (L:ℝ) ≤ 2*P := Nat.floor_le (by positivity)
  let U := E*M/P
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  let G (q c : ℕ) (j n : ℤ) := ‖swappedGramOrbitalRemainder (F q j n) (F' q j n) B χ (X q) j n c‖
  have hEach (q : ℕ) (hq : q ∈ Q) (c : ℕ) (hc : 0 < c) (j : ℤ) (hj : j ∈ I) (n : ℤ) (hn : n ∈ J) :
      G q c j n ≤ if c ≤ L then U else 0 := by
    obtain ⟨hX₀,hXP,hXb⟩ := hX q hq
    have h := hTail ha hab hX₀ hXb (hF q hq j hj n hn) (hF' q hq j hj n hn)
      (hFab q hq j hj n hn).1 (hFab q hq j hj n hn).2 (hFs q hq j hj n hn)
      (hIs j hj).1 (hJs n hn).1 hc
    refine h.trans ?_
    by_cases hcL : c ≤ L
    · rw [if_pos hcL]
      split
      · exact hU
      have hMass₀ : 0 ≤ ∫ p in a..b, |F q j n p| := intervalIntegral.integral_nonneg hab (by intros; positivity)
      dsimp only [U]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hXP hE) (hMass q hq j hj n hn) hMass₀ (by positivity)).trans_eq (by ring)
    · have hcP : 2*P < (c:ℝ) := lt_of_not_ge (fun h => hcL (Nat.le_floor h))
      rw [if_neg hcL,if_pos (gramScale_le_one_of_long_modulus (zero_le_one.trans hP) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (hJs n hn).2 (hIs j hj).2 hcP)]
  have hCount (c : ℕ) (hc : c ∈ Finset.Icc 1 L) : (c.divisors.card:ℝ) ≤ D*(2*P)^η := by
    have hcP := (by exact_mod_cast (mem_Icc.1 hc).2 : (c:ℝ) ≤ L).trans hL
    exact (hDiv c).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hcP hη.le) (by positivity))
  have hCard : (∑ c ∈ Finset.Icc 1 L,U*((I.card:ℝ)*J.card)) ≤ (2*P)*(U*((I.card:ℝ)*J.card)) := by
    simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  change (∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),∑ j ∈ I,∑ n ∈ J, G q c j n) ≤ _
  calc
    _ ≤ ∑ q ∈ Q,∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        if c ≤ L then U*((I.card:ℝ)*J.card) else 0 := by
      apply sum_le_sum
      intro q hq
      apply sum_le_sum
      intro c hc
      have hc₀ : 0 < c := (mem_Icc.1 (mem_filter.1 hc).1).1
      have h := sum_le_sum (fun j hj => sum_le_sum (fun n hn => hEach q hq c hc₀ j hj n hn))
      refine h.trans_eq ?_
      split_ifs <;> simp only [sum_const,nsmul_eq_mul,mul_zero] <;> ring
    _ ≤ ∑ q ∈ Q,∑ c ∈ (Finset.Icc 1 L).filter (fun c => q ∣ c), U*((I.card:ℝ)*J.card) := by
      apply sum_le_sum
      intro q _
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro c hc
      obtain ⟨hc,hL'⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hc).1).1,hL'⟩,(mem_filter.1 hc).2⟩
    _ ≤ (D*(2*P)^η)*(∑ c ∈ Finset.Icc 1 L,U*((I.card:ℝ)*J.card)) :=
      sum_moduli_with_level_multiplicity L _ (by intros; positivity) hCount
    _ ≤ (D*(2*P)^η)*((2*P)*(U*((2*P)*(2*P)))) := by
      refine mul_le_mul_of_nonneg_left (hCard.trans ?_) (by positivity)
      gcongr
    _ = _ := by dsimp only [U]; field_simp [(zero_lt_one.trans_le hP).ne'] <;> ring
end
end H1.ShortC2
end
/- H1S1SwappedGramSource -/
section
open Filter Function MeasureTheory Real Set
open H1Head.BFI
open scoped Topology
namespace H1.ShortC2
noncomputable section
def swappedGramSource (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b e₁ e₂ ρ t κ x y p : ℝ) : ℝ :=
  if 0 < p then
    forwardGramNormalized W a b e₁ e₂ ρ t (sqrt p)*swappedLevelWeight γ κ x y (sqrt p)/(2*sqrt p)
  else 0
theorem swappedGramSource_support {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b e₁ e₂ ρ t κ x y p : ℝ}
    (hγ : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0)
    (hκ : κ ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2)
    (h : swappedGramSource W γ a b e₁ e₂ ρ t κ x y p ≠ 0) : p ∈ Icc (1/16:ℝ) 16 := by
  have hp : 0 < p := by by_contra! hp; exact h (if_neg (not_lt_of_ge hp))
  have hR := sqrt_pos.2 hp
  have hx₀ := zero_lt_one.trans_le hx.1
  have hy₀ := zero_lt_one.trans_le hy.1
  have hK := (by norm_num : (0:ℝ) < 1/2).trans_le hκ.1
  have hxyl : 1 ≤ sqrt (x*y) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx.1 hy.1)
  have hxyu : sqrt (x*y) ≤ 2 := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact sqrt_le_sqrt (by linarith only [mul_le_mul hx.2 hy.2 hy₀.le (by norm_num)])
  have hm : κ*sqrt (x*y)/sqrt p ∈ Icc (1/2:ℝ) 2 := by
    by_contra! hm
    exact h (by simp only [swappedGramSource,if_pos hp,swappedLevelWeight,hγ _ hm,mul_zero,zero_div])
  have hl := (le_div_iff₀ hR).1 hm.1
  have hu := (div_le_iff₀ hR).1 hm.2
  have hL : (1:ℝ)/4 ≤ sqrt p := by nlinarith only [hu,mul_le_mul hκ.1 hxyl (by norm_num) hK.le]
  have hU : sqrt p ≤ 4 := by nlinarith only [hl,mul_le_mul hκ.2 hxyu (sqrt_nonneg _) (by norm_num)]
  constructor
  · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hL 2
    rw [sq_sqrt hp.le] at hh
    norm_num at hh ⊢
    exact hh
  · have hh := pow_le_pow_left₀ hR.le hU 2
    rw [sq_sqrt hp.le] at hh
    norm_num at hh ⊢
    exact hh
private abbrev SwappedGramParameters := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
theorem contDiffOn_swappedGramSource_pos {k : ℕ} {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hW : ContDiff ℝ (k+2:ℕ) (uncurry W)) (hγ : ContDiff ℝ (k:ℕ) γ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ)
      (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        swappedGramSource W γ a b e₁ e₂ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
      {z | 0 < z.2.2.2.2.2 ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2.1 ∧ (0 < z.1 ∨ z.1^2*b^2 < z.2.2.2.2.2)} := by
  let p (z : SwappedGramParameters) := z.2.2.2.2.2
  let κ (z : SwappedGramParameters) := z.2.2.1
  let x (z : SwappedGramParameters) := z.2.2.2.1
  let y (z : SwappedGramParameters) := z.2.2.2.2.1
  let t (z : SwappedGramParameters) := z.2.1
  let S : Set SwappedGramParameters := {z | 0 < p z ∧ 0 < x z ∧ 0 < y z ∧ (0 < z.1 ∨ z.1^2*b^2 < p z)}
  have hp (z : SwappedGramParameters) (hz : z ∈ S) : 0 < p z := hz.1
  have hP : ContDiff ℝ (k:ℕ) p := by dsimp only [p]; fun_prop
  have hR : ContDiffOn ℝ (k:ℕ) (fun z : SwappedGramParameters => sqrt (p z)) S :=
    hP.contDiffOn.sqrt (fun z hz => (hp z hz).ne')
  have ht : ContDiff ℝ (k:ℕ) t := by dsimp only [t]; fun_prop
  have hκ : ContDiff ℝ (k:ℕ) κ := by dsimp only [κ]; fun_prop
  have hx : ContDiff ℝ (k:ℕ) x := by dsimp only [x]; fun_prop
  have hy : ContDiff ℝ (k:ℕ) y := by dsimp only [y]; fun_prop
  have hG := (contDiffOn_forwardGramNormalized hW ha hab hWs e₁ e₂).comp
    (contDiff_fst.contDiffOn.prodMk (ht.contDiffOn.prodMk hR)) (by
      intro z hz
      refine ⟨sqrt_pos.2 (hp z hz),?_⟩
      rw [sq_sqrt (hp z hz).le]
      exact hz.2.2.2)
  have hM := (contDiffOn_swappedLevelWeight hγ).comp (hκ.contDiffOn.prodMk
    (hx.contDiffOn.prodMk (hy.contDiffOn.prodMk hR))) (fun z hz => ⟨hz.2.1,hz.2.2.1,sqrt_pos.2 (hp z hz)⟩)
  exact ((hG.mul hM).div (contDiff_const.contDiffOn.mul hR)
    (fun z hz => mul_ne_zero (by norm_num) (sqrt_pos.2 (hp z hz)).ne')).congr (fun z hz => if_pos (hp z hz))
theorem contDiff_swappedGramSource {k : ℕ} {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hW : ContDiff ℝ (k+2:ℕ) (uncurry W)) (hγ : ContDiff ℝ (k:ℕ) γ)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (e₁ e₂ : ℝ)
    {ρ t κ x y : ℝ} (hρ : 0 ≤ ρ) (hκ : κ ∈ Icc (1/2:ℝ) 1)
    (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2) :
    ContDiff ℝ (k:ℕ) (swappedGramSource W γ a b e₁ e₂ ρ t κ x y) := by
  let H := swappedGramSource W γ a b e₁ e₂ ρ t κ x y
  have hPos : ContDiffOn ℝ (k:ℕ) H (Ioi (0:ℝ)) := by
    let P (p : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (ρ,t,κ,x,y,p)
    have hP : ContDiff ℝ (k:ℕ) P := by dsimp only [P]; fun_prop
    exact (contDiffOn_swappedGramSource_pos hW hγ ha hab hWs e₁ e₂).comp hP.contDiffOn (fun p hp => by
      have hp₀ : 0 < p := hp
      refine ⟨hp₀,zero_lt_one.trans_le hx.1,zero_lt_one.trans_le hy.1,?_⟩
      rcases hρ.lt_or_eq with h | h
      · exact Or.inl h
      · right
        change ρ^2*b^2 < p
        simpa only [← h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using hp₀)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p
  · exact hPos.contDiffAt (Ioi_mem_nhds hp)
  · have hZero : ∀ᶠ z in 𝓝 p, H z = 0 := by
      filter_upwards [Iio_mem_nhds (show p < 1/16 from (le_of_not_gt hp).trans_lt (by norm_num))] with z hz
      exact not_ne_iff.1 (fun hn => (not_le_of_gt hz) (swappedGramSource_support hγs hκ hx hy hn).1)
    exact contDiffAt_const.congr_of_eventuallyEq hZero
theorem swappedGramSource_mass_le {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 (uncurry W)) (hγ : Continuous γ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (e₁ e₂ R : ℝ) :
    ∃ M ≥ 0, ∀ {ρ t κ x y : ℝ} (hρ : ρ ∈ Icc (0:ℝ) R) (ht : t ∈ Icc (0:ℝ) 1)
      (hκ : κ ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2),
      (∫ p in (1/32:ℝ)..32, |swappedGramSource W γ a b e₁ e₂ ρ t κ x y p|) ≤ M := by
  let S := Icc (0:ℝ) R ×ˢ (Icc (0:ℝ) 1 ×ˢ (Icc (1/2:ℝ) 1 ×ˢ (Icc (1:ℝ) 2 ×ˢ
    (Icc (1:ℝ) 2 ×ˢ Icc (1/32:ℝ) 32))))
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))
  have h₀ : ContDiff ℝ (0:ℕ) γ := by simpa only [Nat.cast_zero,contDiff_zero] using hγ
  have h₂ : ContDiff ℝ (0+2:ℕ) (uncurry W) := by simpa only [zero_add,Nat.cast_ofNat] using hW
  have hF := (contDiffOn_swappedGramSource_pos h₂ h₀ ha hab hWs e₁ e₂).continuousOn.mono
    (show S ⊆ _ from by
      intro z hz
      have hp : 0 < z.2.2.2.2.2 := (by norm_num : (0:ℝ) < 1/32).trans_le hz.2.2.2.2.2.1
      refine ⟨hp,zero_lt_one.trans_le hz.2.2.2.1.1,zero_lt_one.trans_le hz.2.2.2.2.1.1,?_⟩
      rcases hz.1.1.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa only [← h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using hp))
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn hF
  refine ⟨(32-1/32)*max 0 K,by positivity,?_⟩
  intro ρ t κ x y hρ ht hκ hx hy
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1/32:ℝ)) (b := 32)
    (f := fun p => |swappedGramSource W γ a b e₁ e₂ ρ t κ x y p|) (C := max 0 K) (fun p hp => by
      have hp' : p ∈ Icc (1/32:ℝ) 32 := Ioc_subset_Icc_self
        (uIoc_of_le (by norm_num : (1/32:ℝ) ≤ 32) ▸ hp)
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (hK (ρ,t,κ,x,y,p) ⟨hρ,ht,hκ,hx,hy,hp'⟩).trans (le_max_right _ _))
  rw [Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg (by norm_num) (by intros; positivity)),
    abs_of_nonneg (by norm_num : 0 ≤ (32:ℝ)-1/32)] at h
  exact h.trans_eq (mul_comm _ _)
theorem swappedGramSource_eq_forward {W : ℝ → ℝ → ℝ} (γ : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hW : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) {X t n m c q R P : ℝ}
    (hX : 0 < X) (ht : 0 < t) (hn : 0 < n) (hm : 0 < m) (hc : 0 < c) (hq : 0 < q)
    (hR : 0 < R) (hP : 0 < P) (e₁ e₂ : ℝ) :
    let T := gramScale n m c
    let F := swappedGramSource W γ a b e₁ e₂ (X/t) t (P/(R*q*t)) (m/P) (n/P)
    2*T*scaledAbelSource F t (T^2) =
      γ (c/(R*q))*forwardGramActual (fun u v => X*W (u/X) (v/X)) e₁ e₂ T := by
  let T := gramScale n m c
  have hT : 0 < T := by dsimp only [T,gramScale]; positivity
  have hz : 0 < T/t := div_pos hT ht
  dsimp only
  rw [scaledAbelSource,swappedGramSource,if_pos (div_pos (sq_pos_of_pos hT) (sq_pos_of_pos ht)),
    sqrt_div (sq_nonneg T),sqrt_sq hT.le,sqrt_sq ht.le,swappedLevelWeight_eq hm hn hc hq hR hP ht]
  have h := forwardGramActual_dilation_eq_normalized ha hab hW hX ht hz e₁ e₂
  rw [show t*(T/t) = T by field_simp [ht.ne']] at h
  rw [← h]
  field_simp [hT.ne',ht.ne'] <;> ring
theorem unfoldedGram_eq_swappedGramSource {W : ℝ → ℝ → ℝ} (γ : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hW : Continuous (uncurry W)) (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    {X t n m c q R P : ℝ} (hX : 0 < X) (ht : 0 < t) (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (hq : 0 < q) (hR : 0 < R) (hP : 0 < P) (e₁ e₂ : ℝ) :
    let T := gramScale n m c
    let F := swappedGramSource W γ a b e₁ e₂ (X/t) t (P/(R*q*t)) (m/P) (n/P)
    (γ (c/(R*q)):ℂ)*(∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c e₁ e₂
      (fun u v => ((X*W (u/X) (v/X):ℝ):ℂ)) u ξ) = ((2*T*scaledAbelSource F t (T^2):ℝ):ℂ) := by
  let U (u v : ℝ) := X*W (u/X) (v/X)
  have hU : Continuous (uncurry U) :=
    (hW.comp ((continuous_fst.div_const X).prodMk (continuous_snd.div_const X))).const_mul X
  have hSupport (l : ℝ) (hl : l/X ∈ Icc a b) : l ∈ Icc (X*a) (X*b) := by
    refine ⟨?_,?_⟩
    · simpa only [mul_comm X a] using (le_div_iff₀ hX).1 hl.1
    · simpa only [mul_comm X b] using (div_le_iff₀ hX).1 hl.2
  have hs (u v : ℝ) (h : (u,v) ∉ Icc (X*a) (X*b) ×ˢ Icc (X*a) (X*b)) : U u v = 0 := by
    have h' : (u/X,v/X) ∉ Icc a b ×ˢ Icc a b := fun h' => h ⟨hSupport u h'.1,hSupport v h'.2⟩
    simp only [U,hWs _ _ h',mul_zero]
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc a b)).exists_bound_of_continuousOn hW.continuousOn
  have hB (u v : ℝ) : ‖U u v‖ ≤ X*max 0 M := by
    rw [show U u v = X*W (u/X) (v/X) from rfl,norm_mul,Real.norm_of_nonneg hX.le]
    apply mul_le_mul_of_nonneg_left _ hX.le
    by_cases h : (u/X,v/X) ∈ Icc a b ×ˢ Icc a b
    · exact (hM (u/X,v/X) h).trans (le_max_right _ _)
    · simp only [hWs _ _ h,norm_zero,le_max_left]
  dsimp only
  rw [unfoldedGram_eq_forwardCosineAbel hn hm hc hU (mul_pos hX ha) (mul_le_mul_of_nonneg_left hab hX.le)
    (by positivity) hB hs,← Complex.ofReal_mul]
  exact congrArg (fun z : ℝ => (z:ℂ)) (swappedGramSource_eq_forward γ ha hab hWs hX ht hn hm hc hq hR hP e₁ e₂).symm
end
end H1.ShortC2
end
/- H1S1SwitchedSourceSmooth -/
section
open Filter Function Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
private abbrev SourceParameters := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def switchedSourceDomain (b : ℝ) : Set SourceParameters :=
  {z | -(1/(32*b)) < z.1 ∧ 1/4 < z.2.2.1 ∧ 1/2 < z.2.2.2.1 ∧ 1/2 < z.2.2.2.2.1}
theorem isOpen_switchedSourceDomain (b : ℝ) : IsOpen (switchedSourceDomain b) := by
  let κ (z : SourceParameters) := z.2.2.1
  let x (z : SourceParameters) := z.2.2.2.1
  let y (z : SourceParameters) := z.2.2.2.2.1
  have hκ : Continuous κ := by dsimp only [κ]; fun_prop
  have hx : Continuous x := by dsimp only [x]; fun_prop
  have hy : Continuous y := by dsimp only [y]; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const hκ).inter
    ((isOpen_lt continuous_const hx).inter (isOpen_lt continuous_const hy)))
private theorem switchedSource_zero_small_product {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b e₁ e₂ : ℝ}
    (hγ : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) {z : SourceParameters} (hz : z ∈ switchedSourceDomain b)
    (hp : z.2.2.2.2.2 < 1/256) :
    swappedGramSource W γ a b e₁ e₂ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 = 0 := by
  let κ := z.2.2.1
  let x := z.2.2.2.1
  let y := z.2.2.2.2.1
  let p := z.2.2.2.2.2
  rcases le_or_gt p 0 with h | h
  · exact if_neg (not_lt_of_ge h)
  have hκ : 1/4 < κ := hz.2.1
  have hx : 1/2 < x := hz.2.2.1
  have hy : 1/2 < y := hz.2.2.2
  have hRoot : 1/2 < sqrt (x*y) := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
    apply sqrt_lt_sqrt (sq_nonneg _)
    calc
      (1/2:ℝ)^2 ≤ x*(1/2) := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hx.le (by norm_num)
      _ < x*y := mul_lt_mul_of_pos_left hy (by linarith only [hx])
  have hSmall : sqrt p < 1/16 := by
    rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 1/16)]
    exact sqrt_lt_sqrt h.le (by simpa only [show (1/16:ℝ)^2 = 1/256 by norm_num] using hp)
  have harg : 2 < κ*sqrt (x*y)/sqrt p := (lt_div_iff₀ (sqrt_pos.2 h)).2 (by
    have hprod : (1/8:ℝ) < κ*sqrt (x*y) := calc
      _ = (1/4:ℝ)*(1/2) := by norm_num
      _ ≤ κ*(1/2) := mul_le_mul_of_nonneg_right hκ.le (by norm_num)
      _ < _ := mul_lt_mul_of_pos_left hRoot (by linarith only [hκ])
    linarith only [hSmall,hprod])
  change swappedGramSource W γ a b e₁ e₂ z.1 z.2.1 κ x y p = 0
  rw [swappedGramSource,if_pos h,swappedLevelWeight,hγ _ (fun hz => harg.not_ge hz.2),mul_zero,zero_div]
theorem contDiffOn_switchedSource {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ (k+2:ℕ) (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (hγ : ContDiff ℝ (k:ℕ) γ)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ)
      (fun z : SourceParameters => swappedGramSource W γ a b e₁ e₂
        z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (switchedSourceDomain b) := by
  let p (z : SourceParameters) := z.2.2.2.2.2
  let x (z : SourceParameters) := z.2.2.2.1
  let y (z : SourceParameters) := z.2.2.2.2.1
  have hp : Continuous p := by dsimp only [p]; fun_prop
  have hx : Continuous x := by dsimp only [x]; fun_prop
  have hy : Continuous y := by dsimp only [y]; fun_prop
  let S : Set SourceParameters := {z | 0 < p z ∧ 0 < x z ∧ 0 < y z ∧ (0 < z.1 ∨ z.1^2*b^2 < p z)}
  have hL : Continuous (fun z : SourceParameters => z.1^2*b^2) := by fun_prop
  have hS : IsOpen S := (isOpen_lt continuous_const hp).inter ((isOpen_lt continuous_const hx).inter
    ((isOpen_lt continuous_const hy).inter ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt hL hp))))
  apply (isOpen_switchedSourceDomain b).contDiffOn_iff.2
  intro z hz
  by_cases h : p z < 1/256
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_switchedSourceDomain b).mem_nhds hz,hp.continuousAt (Iio_mem_nhds h)] with v hv hg
    exact switchedSource_zero_small_product hγs hv hg
  · have hp₀ : 0 < p z := (by norm_num : (0:ℝ) < 1/256).trans_le (le_of_not_gt h)
    have hG : 0 < z.1 ∨ z.1^2*b^2 < p z := by
      rcases le_or_gt z.1 0 with hρ | hρ
      · right
        have hb := ha.trans_le hab
        have hm : -(1/32:ℝ) < z.1*b := (div_lt_iff₀ hb).1 (by
          have hLo : -(1/(32*b)) < z.1 := hz.1
          rw [show -(1/32:ℝ)/b = -(1/(32*b)) by field_simp [hb.ne']]
          exact hLo)
        have hg : z.1*b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ hb.le
        have hs : (z.1*b)^2 < (1/32:ℝ)^2 := by
          have hs' : |z.1*b| < (1:ℝ)/32 := by rw [abs_of_nonpos hg]; linarith only [hm]
          simpa only [sq_abs] using (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).2 hs'
        rw [mul_pow] at hs
        exact hs.trans_le (by linarith only [le_of_not_gt h])
      · exact Or.inl hρ
    have hzS : z ∈ S := ⟨hp₀,(by norm_num : (0:ℝ) < 1/2).trans hz.2.2.1,
      (by norm_num : (0:ℝ) < 1/2).trans hz.2.2.2,hG⟩
    exact (contDiffOn_swappedGramSource_pos hW hγ ha hab hWs e₁ e₂).contDiffAt (hS.mem_nhds hzS)
end
end H1.ShortC2
end
/- H1S1SwitchedSourceFamily -/
section
open Filter Function Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
abbrev SwitchedAbelParameters := ℝ × ℝ × ℝ × ℝ × ℝ
def switchedAbelParameterDomain (b : ℝ) : Set SwitchedAbelParameters :=
  {z | -(1/(32*b)) < z.1 ∧ z.2.2.1 ∈ Ioo (1/4:ℝ) (5/4) ∧
    z.2.2.2.1 ∈ Ioo (1/2:ℝ) (9/4) ∧ z.2.2.2.2 ∈ Ioo (1/2:ℝ) (9/4)}
theorem isOpen_switchedAbelParameterDomain (b : ℝ) : IsOpen (switchedAbelParameterDomain b) := by
  let v (z : SwitchedAbelParameters) := z.2.2.1
  let x (z : SwitchedAbelParameters) := z.2.2.2.1
  let y (z : SwitchedAbelParameters) := z.2.2.2.2
  have hv : Continuous v := by dsimp only [v]; fun_prop
  have hx : Continuous x := by dsimp only [x]; fun_prop
  have hy : Continuous y := by dsimp only [y]; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_Ioo.preimage hv).inter
    ((isOpen_Ioo.preimage hx).inter (isOpen_Ioo.preimage hy)))
def switchedAbelSourceAt (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b e₁ e₂ : ℝ)
    (z : SwitchedAbelParameters) : ℝ → ℝ :=
  swappedGramSource W γ a b e₁ e₂ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
theorem contDiffOn_switchedAbelSourceAt {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ (k+2:ℕ) (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (hγ : ContDiff ℝ (k:ℕ) γ)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (uncurry (switchedAbelSourceAt W γ a b e₁ e₂)) (switchedAbelParameterDomain b ×ˢ univ) := by
  let p (z : SwitchedAbelParameters × ℝ) :=
    (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1,z.1.2.2.2.2,z.2)
  have hp : ContDiff ℝ (k:ℕ) p := by dsimp only [p]; fun_prop
  exact (contDiffOn_switchedSource ha hab hW hWs hγ hγs e₁ e₂).comp hp.contDiffOn
    (fun z hz => ⟨hz.1.1,hz.1.2.1.1,hz.1.2.2.1.1,hz.1.2.2.2.1⟩)
theorem switchedAbelSourceAt_support {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b e₁ e₂ : ℝ}
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0)
    {z : SwitchedAbelParameters} (hz : z ∈ switchedAbelParameterDomain b) {p : ℝ}
    (hp : switchedAbelSourceAt W γ a b e₁ e₂ z p ≠ 0) : p ∈ Ioo (1/256:ℝ) (2025/64) := by
  let κ := z.2.2.1
  let x := z.2.2.2.1
  let y := z.2.2.2.2
  have hp₀ : 0 < p := by
    by_contra hp'
    exact hp (by simp only [switchedAbelSourceAt,swappedGramSource,if_neg hp'])
  have hκ : κ ∈ Ioo (1/4:ℝ) (5/4) := hz.2.1
  have hx : x ∈ Ioo (1/2:ℝ) (9/4) := hz.2.2.1
  have hy : y ∈ Ioo (1/2:ℝ) (9/4) := hz.2.2.2
  have hx₀ := (by norm_num : (0:ℝ) < 1/2).trans hx.1
  have hκ₀ := (by norm_num : (0:ℝ) < 1/4).trans hκ.1
  have hRoot : sqrt (x*y) ∈ Ioo (1/2:ℝ) (9/4) := by
    constructor
    · rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
      apply sqrt_lt_sqrt (sq_nonneg _)
      rw [pow_two]
      exact (mul_le_mul_of_nonneg_right hx.1.le (by norm_num)).trans_lt (mul_lt_mul_of_pos_left hy.1 hx₀)
    · rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 9/4)]
      apply sqrt_lt_sqrt (mul_nonneg hx₀.le (by linarith only [hy.1]))
      rw [pow_two]
      exact (mul_lt_mul_of_pos_left hy.2 hx₀).trans_le (mul_le_mul_of_nonneg_right hx.2.le (by norm_num))
  have harg : κ*sqrt (x*y)/sqrt p ∈ Icc (1/2:ℝ) 2 := by
    by_contra hn
    apply hp
    rw [switchedAbelSourceAt,swappedGramSource,if_pos hp₀,swappedLevelWeight]
    change forwardGramNormalized W a b e₁ e₂ z.1 z.2.1 (sqrt p)*γ (κ*sqrt (x*y)/sqrt p)/(2*sqrt p) = 0
    rw [hγs _ hn,mul_zero,zero_div]
  have hLo : (1/8:ℝ) < κ*sqrt (x*y) := by
    have h := (mul_le_mul_of_nonneg_right hκ.1.le (by norm_num : (0:ℝ) ≤ 1/2)).trans_lt
      (mul_lt_mul_of_pos_left hRoot.1 hκ₀)
    norm_num at h ⊢
    exact h
  have hHi : κ*sqrt (x*y) < 45/16 := by
    have h := (mul_lt_mul_of_pos_left hRoot.2 hκ₀).trans_le
      (mul_le_mul_of_nonneg_right hκ.2.le (by norm_num : (0:ℝ) ≤ 9/4))
    norm_num at h ⊢
    exact h
  have hRootLo : (1/16:ℝ) < sqrt p := by
    linarith only [hLo,(div_le_iff₀ (sqrt_pos.2 hp₀)).1 harg.2]
  have hRootHi : sqrt p < (45/8:ℝ) := by
    linarith only [hHi,(le_div_iff₀ (sqrt_pos.2 hp₀)).1 harg.1]
  refine ⟨?_,?_⟩
  · have h := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/16) (sqrt_nonneg p)).2 hRootLo
    rwa [sq_sqrt hp₀.le,show (1/16:ℝ)^2 = 1/256 by norm_num] at h
  · have h := (sq_lt_sq₀ (sqrt_nonneg p) (by norm_num : (0:ℝ) ≤ 45/8)).2 hRootHi
    rwa [sq_sqrt hp₀.le,show (45/8:ℝ)^2 = 2025/64 by norm_num] at h
theorem switchedAbelSourceAt_flat_off_band {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b e₁ e₂ : ℝ}
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) {z : SwitchedAbelParameters} (hz : z ∈ switchedAbelParameterDomain b)
    {p : ℝ} (hp : p ≤ 1/512 ∨ 32 ≤ p) :
    switchedAbelSourceAt W γ a b e₁ e₂ z p = 0 ∧ deriv (switchedAbelSourceAt W γ a b e₁ e₂ z) p = 0 := by
  let f := switchedAbelSourceAt W γ a b e₁ e₂ z
  have hN : f =ᶠ[𝓝 p] fun _ => 0 := by
    rcases hp with h | h
    · filter_upwards [Iio_mem_nhds (h.trans_lt (by norm_num : (1/512:ℝ) < 1/256))] with u hu
      exact not_ne_iff.1 (fun hn => (not_lt_of_ge hu.le) (switchedAbelSourceAt_support hγs hz hn).1)
    · filter_upwards [Ioi_mem_nhds ((by norm_num : (2025/64:ℝ) < 32).trans_le h)] with u hu
      exact not_ne_iff.1 (fun hn => (not_lt_of_ge hu.le) (switchedAbelSourceAt_support hγs hz hn).2)
  exact ⟨hN.self_of_nhds,hN.deriv_eq.trans (deriv_const _ _)⟩
end
end H1.ShortC2
end
/- H1S1InverseAbelFamily -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_inverseCosineAbel_family {k : ℕ} {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => inverseCosineAbel (F z.1) z.2.1 z.2.2)
      (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) := by
  let V : Set (H × ℝ × ℝ) := U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)
  let S := V ×ˢ (univ : Set ℝ)
  have hV : IsOpen V := hU.prod (isOpen_univ.prod isOpen_Ioi)
  let p (z : (H × ℝ × ℝ) × ℝ) := z.1.2.2
  let A (z : (H × ℝ × ℝ) × ℝ) := z.1.2.1
  have hp : ContDiff ℝ (k+1:ℕ) p := by dsimp only [p]; fun_prop
  have hA : ContDiff ℝ (k+1:ℕ) A := by dsimp only [A]; fun_prop
  have hP₀ (z : (H × ℝ × ℝ) × ℝ) (hz : z ∈ S) : 0 < p z := hz.1.2.2
  have hR : ContDiffOn ℝ (k+1:ℕ) (fun z => sqrt (p z)) S := hp.contDiffOn.sqrt (fun z hz => (hP₀ z hz).ne')
  let f (z : (H × ℝ × ℝ) × ℝ) := (z.1.1,p z*(1-z.2^2))
  have hf : ContDiff ℝ (k+1:ℕ) f := by dsimp only [f,p]; fun_prop
  have hMap : MapsTo f S (U ×ˢ univ) := by
    intro z hz
    exact ⟨hz.1.1,mem_univ _⟩
  have hFc := hF.comp hf.contDiffOn hMap
  let G (z : (H × ℝ × ℝ) × ℝ) := F z.1.1 (p z*(1-z.2^2))*cosh (A z*sqrt (p z)*z.2)
  have hG : ContDiffOn ℝ (k+1:ℕ) G S := hFc.mul ((hA.contDiffOn.mul hR).mul contDiff_snd.contDiffOn).cosh
  have hI := contDiffOn_parameter_interval k (a := 0) (b := 1) hV (hV.prod isOpen_univ)
    (fun _ hz => ⟨hz.1,mem_univ _⟩) hG
  have hRad : ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => sqrt z.2.2) V :=
    (contDiff_snd.comp contDiff_snd).contDiffOn.sqrt (fun z hz => (show 0 < z.2.2 from hz.2.2).ne')
  exact ((contDiff_const.contDiffOn.mul hRad).div_const π).mul hI
theorem contDiffOn_farAbelProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ))
    {a b : ℝ} (hab : a ≤ b) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ => farAbelProfile (F z.1) a b z.2.1 z.2.2.1 z.2.2.2)
      {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2} := by
  let V : Set (H × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2}
  have hθ : Continuous (fun z : H × ℝ × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
  have hp : Continuous (fun z : H × ℝ × ℝ × ℝ => z.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hV : IsOpen V := (hU.preimage continuous_fst).inter ((isOpen_lt (hθ.mul continuous_const) hp).inter
    (isOpen_lt (hθ.mul continuous_const) hp))
  let p (z : (H × ℝ × ℝ × ℝ) × ℝ) := z.1.2.2.2-z.1.2.1*z.2
  let A (z : (H × ℝ × ℝ × ℝ) × ℝ) := z.1.2.2.1
  let S := (V ×ˢ (univ : Set ℝ)) ∩ {z | 0 < p z}
  have hp' : ContDiff ℝ (k+1:ℕ) p := by dsimp only [p]; fun_prop
  have hA : ContDiff ℝ (k+1:ℕ) A := by dsimp only [A]; fun_prop
  have hS : IsOpen S := (hV.prod isOpen_univ).inter (isOpen_lt continuous_const hp'.continuous)
  have hbox : V ×ˢ uIcc a b ⊆ S := by
    intro z hz
    refine ⟨⟨hz.1,mem_univ _⟩,?_⟩
    have ht := uIcc_of_le hab ▸ hz.2
    change 0 < p z
    rcases le_total 0 z.1.2.1 with h | h
    · exact sub_pos.2 ((mul_le_mul_of_nonneg_left ht.2 h).trans_lt hz.1.2.2)
    · exact sub_pos.2 ((mul_le_mul_of_nonpos_left ht.1 h).trans_lt hz.1.2.1)
  have hP₀ (z : (H × ℝ × ℝ × ℝ) × ℝ) (hz : z ∈ S) : 0 < p z := hz.2
  let f (z : (H × ℝ × ℝ × ℝ) × ℝ) := (z.1.1,z.2)
  have hf : ContDiff ℝ (k+1:ℕ) f := by dsimp only [f]; fun_prop
  have hMap : MapsTo f S (U ×ˢ univ) := by
    intro z hz
    exact ⟨hz.1.1.1,mem_univ _⟩
  have hFc := hF.comp hf.contDiffOn hMap
  have hR : ContDiffOn ℝ (k+1:ℕ) (fun z => sqrt (p z)) S := hp'.contDiffOn.sqrt (fun z hz => (hP₀ z hz).ne')
  have hAR := hA.contDiffOn.mul hR
  let G (z : (H × ℝ × ℝ × ℝ) × ℝ) := F z.1.1 z.2*coshAbelKernelDerivative (A z) (p z)
  have hG : ContDiffOn ℝ (k+1:ℕ) G S := by
    unfold G coshAbelKernelDerivative
    exact hFc.mul (((hAR.mul hAR.sinh).sub hAR.cosh).div
      ((contDiff_const.contDiffOn.mul hp'.contDiffOn).mul hR)
      (fun z hz => mul_ne_zero (mul_ne_zero (by norm_num) (hP₀ z hz).ne') (sqrt_pos.2 (hP₀ z hz)).ne'))
  exact contDiff_const.contDiffOn.mul (contDiffOn_parameter_interval k hV hS hbox hG)
end
end H1.ShortC2
end
/- H1S1AbelFamilyDerivative -/
section
open Function Set
namespace H1.ShortC2
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_abelSource_deriv {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ => deriv (F z.1) z.2) (U ×ˢ univ) := by
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let e := ContinuousLinearMap.apply ℝ ℝ ((0:H), (1:ℝ))
  have h := e.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
  refine h.congr ?_
  intro z hz
  let i := ContinuousLinearMap.inr ℝ H ℝ
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) ((0:H),(1:ℝ)) z.2 := by
    have h := ((i.hasFDerivAt (x := z.2)).add_const (z.1,0)).hasDerivAt
    simpa only [i,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using h
  have hDiff : DifferentiableAt ℝ (uncurry F) z :=
    (hF.differentiableOn (by positivity) z hz).differentiableAt (hS.mem_nhds hz)
  have hDer := hDiff.hasFDerivAt.comp_hasDerivAt z.2 hi
  exact hDer.deriv
theorem contDiffOn_inverseCosineAbel_deriv_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => inverseCosineAbel (deriv (F z.1)) z.2.1 z.2.2)
      (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) :=
  contDiffOn_inverseCosineAbel_family (k := k) (F := fun z => deriv (F z)) hU
    (contDiffOn_abelSource_deriv (k := k+1) hU hF)
end
end H1.ShortC2
end
/- H1S1OrbitalNormalized -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def farOrbitalProfile (F B χ : ℝ → ℝ) (a b ε₁ ε₂ t θ u v : ℝ) : ℝ :=
  let p := u*v
  let w := sqrt (u/v)
  2*p*sqrt p*B w*χ (t^2*p)*farAbelProfile F a b θ (orbitalAngleScale ε₁ ε₂ w*t) p
theorem inverseOrbitalProfile_on_far_scale {F F' B χ : ℝ → ℝ} {a b X t u v : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hX : 0 < X) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hp : (X/t)^2*b < u*v) (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (haF : F a = 0) (hbF : F b = 0) (hs : ∀ p ∉ Icc a b, F' p = 0) (ε₁ ε₂ : ℝ) :
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ ε₁ ε₂ (t*u) (t*v) =
      ((X*farOrbitalProfile F B χ a b ε₁ ε₂ t ((X/t)^2) u v:ℝ):ℂ) := by
  rw [inverseOrbitalProfile,if_pos ⟨mul_pos ht hu,mul_pos ht hv⟩]
  change ((2*((t*u)*(t*v))*sqrt ((t*u)*(t*v))*B (sqrt ((t*u)/(t*v)))*χ ((t*u)*(t*v))*
    inverseCosineAbel (scaledAbelSourceDeriv F' X) (orbitalAngleScale ε₁ ε₂ (sqrt ((t*u)/(t*v))))
      ((t*u)*(t*v)):ℝ):ℂ) = _
  rw [show (t*u)*(t*v) = t^2*(u*v) by ring,show (t*u)/(t*v)=u/v by field_simp [ht.ne',hv.ne'],
    sqrt_mul (sq_nonneg t),sqrt_sq ht.le,inverseCosineAbel_on_far_scale ha hab hX ht hp hF hF' haF hbF hs]
  congr 1
  dsimp only [farOrbitalProfile]
  field_simp [ht.ne']
  <;> ring
theorem inverseOrbitalProfile_on_source_scale {X u v : ℝ}
    (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) (F' B χ : ℝ → ℝ) (ε₁ ε₂ : ℝ) :
    let p := u*v
    let w := sqrt (u/v)
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ ε₁ ε₂ (X*u) (X*v) =
      ((X*(2*p*sqrt p*B w*χ (X^2*p)*inverseCosineAbel F' (orbitalAngleScale ε₁ ε₂ w*X) p):ℝ):ℂ) := by
  dsimp only
  rw [inverseOrbitalProfile,if_pos ⟨mul_pos hX hu,mul_pos hX hv⟩]
  change ((2*((X*u)*(X*v))*sqrt ((X*u)*(X*v))*B (sqrt ((X*u)/(X*v)))*χ ((X*u)*(X*v))*
    inverseCosineAbel (scaledAbelSourceDeriv F' X) (orbitalAngleScale ε₁ ε₂ (sqrt ((X*u)/(X*v))))
      ((X*u)*(X*v)):ℝ):ℂ) = _
  rw [show (X*u)*(X*v) = X^2*(u*v) by ring,show (X*u)/(X*v)=u/v by field_simp [hX.ne',hv.ne'],
    sqrt_mul (sq_nonneg X),sqrt_sq hX.le,inverseCosineAbel_on_source_scale hX]
  congr 1
  field_simp [hX.ne']
  <;> ring
end
end H1.ShortC2
end
/- H1S1InverseOrbitalFamily -/
section
open Function Real Set
namespace H1.ShortC2
noncomputable section
private def normalizedOrbitalFactor (B χ : ℝ → ℝ) (t u v : ℝ) : ℝ :=
  2*(u*v)*sqrt (u*v)*B (sqrt (u/v))*χ (t^2*(u*v))
private theorem contDiffOn_normalizedOrbitalCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {S : Set E} {t u v : E → ℝ} {B χ : ℝ → ℝ} (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ)
    (ht : ContDiffOn ℝ (k:ℕ) t S) (hu : ContDiffOn ℝ (k:ℕ) u S) (hv : ContDiffOn ℝ (k:ℕ) v S)
    (hp : ∀ q ∈ S, 0 < u q ∧ 0 < v q) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z => normalizedOrbitalFactor B χ (t z) (u z) (v z)) S ∧
    ContDiffOn ℝ (k:ℕ) (fun z => orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z) S := by
  let w (z : E) := sqrt (u z/v z)
  have hw : ContDiffOn ℝ (k:ℕ) w S := (hu.div hv (fun z hz => (hp z hz).2.ne')).sqrt
    (fun z hz => (div_pos (hp z hz).1 (hp z hz).2).ne')
  have hw₀ (z : E) (hz : z ∈ S) : 0 < w z := sqrt_pos.2 (div_pos (hp z hz).1 (hp z hz).2)
  have hRoot : ContDiffOn ℝ (k:ℕ) (fun z => sqrt (u z*v z)) S := (hu.mul hv).sqrt
    (fun z hz => (mul_pos (hp z hz).1 (hp z hz).2).ne')
  refine ⟨?_,?_⟩
  · exact ((((contDiff_const.contDiffOn.mul (hu.mul hv)).mul hRoot).mul (hB.comp_contDiffOn hw)).mul
      (hχ.comp_contDiffOn ((ht.pow 2).mul (hu.mul hv))))
  · unfold orbitalAngleScale
    exact (contDiff_const.contDiffOn.mul ((contDiff_const.contDiffOn.mul hw).add
      (contDiff_const.contDiffOn.mul (hw.inv (fun z hz => (hw₀ z hz).ne'))))).mul ht
def nearOrbitalProfile (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  normalizedOrbitalFactor B χ t u v * inverseCosineAbel F' (orbitalAngleScale e₁ e₂ (sqrt (u/v))*t) (u*v)
theorem inverseOrbitalProfile_on_near_family {X u v : ℝ}
    (hX : 0 < X) (hu : 0 < u) (hv : 0 < v) (F' B χ : ℝ → ℝ) (e₁ e₂ : ℝ) :
    inverseOrbitalProfile (scaledAbelSourceDeriv F' X) B χ e₁ e₂ (X*u) (X*v) =
      ((X*nearOrbitalProfile F' B χ e₁ e₂ X u v:ℝ):ℂ) :=
  inverseOrbitalProfile_on_source_scale hX hu hv F' B χ e₁ e₂
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
theorem contDiffOn_nearOrbitalProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ)) {B χ : ℝ → ℝ}
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ => nearOrbitalProfile (deriv (F z.1)) B χ e₁ e₂
      z.2.1 z.2.2.1 z.2.2.2) {z | z.1 ∈ U ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2} := by
  let S : Set (H × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.2.1 ∧ 0 < z.2.2.2}
  let t (z : H × ℝ × ℝ × ℝ) := z.2.1
  let u (z : H × ℝ × ℝ × ℝ) := z.2.2.1
  let v (z : H × ℝ × ℝ × ℝ) := z.2.2.2
  have ht : ContDiff ℝ (k:ℕ) t := by dsimp only [t]; fun_prop
  have hu : ContDiff ℝ (k:ℕ) u := by dsimp only [u]; fun_prop
  have hv : ContDiff ℝ (k:ℕ) v := by dsimp only [v]; fun_prop
  have hp (z : H × ℝ × ℝ × ℝ) (hz : z ∈ S) : 0 < u z ∧ 0 < v z := hz.2
  obtain ⟨hPref,hAngle⟩ := contDiffOn_normalizedOrbitalCoordinates hB hχ ht.contDiffOn hu.contDiffOn hv.contDiffOn hp e₁ e₂
  have hI := contDiffOn_inverseCosineAbel_deriv_family (k := k) hU hF
  have hMap : MapsTo (fun z : H × ℝ × ℝ × ℝ => (z.1,orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z,u z*v z))
      S (U ×ˢ ((univ : Set ℝ) ×ˢ Ioi 0)) := by
    intro z hz
    exact ⟨hz.1,mem_univ _,mul_pos (hp z hz).1 (hp z hz).2⟩
  exact hPref.mul (hI.comp (contDiff_fst.contDiffOn.prodMk (hAngle.prodMk (hu.mul hv).contDiffOn)) hMap)
theorem contDiffOn_farOrbitalProfile_family {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) {a b : ℝ} (hab : a ≤ b) {B χ : ℝ → ℝ}
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ × ℝ × ℝ => farOrbitalProfile (F z.1) B χ a b e₁ e₂
      z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      {z | z.1 ∈ U ∧ 0 < z.2.2.2.1 ∧ 0 < z.2.2.2.2 ∧
        z.2.2.1*a < z.2.2.2.1*z.2.2.2.2 ∧ z.2.2.1*b < z.2.2.2.1*z.2.2.2.2} := by
  let t (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.1
  let θ (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.1
  let u (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.2.1
  let v (z : H × ℝ × ℝ × ℝ × ℝ) := z.2.2.2.2
  let S : Set (H × ℝ × ℝ × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < u z ∧ 0 < v z ∧ θ z*a < u z*v z ∧ θ z*b < u z*v z}
  have ht : ContDiff ℝ (k:ℕ) t := by dsimp only [t]; fun_prop
  have hθ : ContDiff ℝ (k:ℕ) θ := by dsimp only [θ]; fun_prop
  have hu : ContDiff ℝ (k:ℕ) u := by dsimp only [u]; fun_prop
  have hv : ContDiff ℝ (k:ℕ) v := by dsimp only [v]; fun_prop
  have hp (z : H × ℝ × ℝ × ℝ × ℝ) (hz : z ∈ S) : 0 < u z ∧ 0 < v z := ⟨hz.2.1,hz.2.2.1⟩
  obtain ⟨hPref,hAngle⟩ := contDiffOn_normalizedOrbitalCoordinates hB hχ ht.contDiffOn hu.contDiffOn hv.contDiffOn hp e₁ e₂
  have hI := contDiffOn_farAbelProfile_family (k := k) hU hF hab
  have hMap : MapsTo (fun z : H × ℝ × ℝ × ℝ × ℝ => (z.1,θ z,orbitalAngleScale e₁ e₂ (sqrt (u z/v z))*t z,u z*v z)) S
      {z | z.1 ∈ U ∧ z.2.1*a < z.2.2.2 ∧ z.2.1*b < z.2.2.2} := by
    intro z hz
    exact ⟨hz.1,hz.2.2.2⟩
  exact hPref.mul (hI.comp (contDiff_fst.contDiffOn.prodMk (hθ.contDiffOn.prodMk
    (hAngle.prodMk (hu.mul hv).contDiffOn))) hMap)
end
end H1.ShortC2
end
/- H1S1LogRadialTests -/
section
open Filter Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def unitLogWindow (x : ℝ) : ℝ := smoothTransition x * smoothTransition (1-x)
private theorem unitLogWindow_smooth : ContDiff ℝ ∞ unitLogWindow :=
  smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
private def unitLogWindowMass : ℝ := ∫ x in (0:ℝ)..1, unitLogWindow x
private theorem unitLogWindowMass_pos : 0 < unitLogWindowMass :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (unitLogWindow_smooth.continuous.intervalIntegrable _ _)
    (fun _ hx => mul_pos (smoothTransition.pos_of_pos hx.1) (smoothTransition.pos_of_pos (sub_pos.mpr hx.2)))
    zero_lt_one
def normalizedLogWindow (L δ x : ℝ) : ℝ := unitLogWindow ((x-L)/δ)/(unitLogWindowMass*δ)
theorem normalizedLogWindow_smooth (L δ : ℝ) : ContDiff ℝ ∞ (normalizedLogWindow L δ) :=
  (unitLogWindow_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
theorem normalizedLogWindow_support {L δ : ℝ} (hδ : 0 < δ) :
    support (normalizedLogWindow L δ) ⊆ Ioo L (L+δ) := by
  intro x hx
  apply mem_Ioo.mpr
  change normalizedLogWindow L δ x ≠ 0 at hx
  constructor
  · by_contra! he
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)])
  · by_contra! he
    have ht : 1 ≤ (x-L)/δ := (le_div_iff₀ hδ).2 (by linarith)
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)])
theorem normalizedLogWindow_nonneg {L δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ normalizedLogWindow L δ x :=
  div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (mul_nonneg unitLogWindowMass_pos.le hδ.le)
theorem normalizedLogWindow_mass {L δ : ℝ} (hδ : 0 < δ) :
    (∫ x in L..(L+δ), normalizedLogWindow L δ x) = 1 := by
  simp only [normalizedLogWindow,sub_div,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div_sub _ hδ.ne',sub_self,
    show (L+δ)/δ-L/δ = 1 by field_simp [hδ.ne']; ring]
  change (δ*unitLogWindowMass)/(unitLogWindowMass*δ) = 1
  field_simp [hδ.ne',unitLogWindowMass_pos.ne']
end
end H1Spectrum
end
/- H1S1SwapCutoffs -/
section
open Function MeasureTheory Real Set H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swapLevelCutoff (u : ℝ) : ℝ := smoothTransition (4*u-2)*smoothTransition (4-2*u)
theorem swapLevelCutoff_smooth : ContDiff ℝ ∞ swapLevelCutoff := by
  unfold swapLevelCutoff
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
theorem swapLevelCutoff_zero {u : ℝ} (hu : u ∉ Icc (1/2:ℝ) 2) : swapLevelCutoff u = 0 := by
  rcases le_or_gt (1/2:ℝ) u with h | h
  · have h₂ : 2 < u := lt_of_not_ge (fun h₂ => hu ⟨h,h₂⟩)
    simp only [swapLevelCutoff,smoothTransition.zero_of_nonpos (by linarith only [h₂] : 4-2*u ≤ 0),mul_zero]
  · simp only [swapLevelCutoff,smoothTransition.zero_of_nonpos (by linarith only [h] : 4*u-2 ≤ 0),zero_mul]
def swapAbelRatio (w : ℝ) : ℝ := w*normalizedLogWindow 2 1 w
private theorem swapAbelRatio_window_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : normalizedLogWindow 2 1 w = 0 := by
  apply notMem_support.mp
  intro hn
  have h := normalizedLogWindow_support (L := 2) zero_lt_one hn
  exact hw ⟨h.1.le,by simpa only [show (2:ℝ)+1 = 3 by norm_num] using h.2.le⟩
theorem swapAbelRatio_smooth : ContDiff ℝ ∞ swapAbelRatio := contDiff_id.mul (normalizedLogWindow_smooth 2 1)
theorem swapAbelRatio_nonneg (w : ℝ) : 0 ≤ swapAbelRatio w := by
  by_cases h : w ∈ Icc (2:ℝ) 3
  · exact mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans h.1) (normalizedLogWindow_nonneg zero_lt_one w)
  · simp only [swapAbelRatio,swapAbelRatio_window_zero h,mul_zero,le_rfl]
theorem swapAbelRatio_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : swapAbelRatio w = 0 := by
  simp only [swapAbelRatio,swapAbelRatio_window_zero hw,mul_zero]
theorem swapAbelRatio_mass : (∫ w in Ioi (0:ℝ), swapAbelRatio w/w) = 1 := by
  calc
    _ = ∫ w in Ioi (0:ℝ), normalizedLogWindow 2 1 w := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro w hw
      dsimp only [swapAbelRatio]
      field_simp [(show 0 < w from hw).ne']
    _ = ∫ w in Icc (2:ℝ) 3, normalizedLogWindow 2 1 w :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hw => (by norm_num : (0:ℝ) < 2).trans_le hw.1)
        (fun _ hw => swapAbelRatio_window_zero hw.2)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3)]
      simpa only [show (2:ℝ)+1 = 3 by norm_num] using normalizedLogWindow_mass (L := 2) zero_lt_one
def swapAbelProductCutoff (p : ℝ) : ℝ := smoothTransition (2-p)
theorem swapAbelProductCutoff_smooth : ContDiff ℝ ∞ swapAbelProductCutoff :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
theorem swapAbelProductCutoff_mem (p : ℝ) : swapAbelProductCutoff p ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
theorem swapAbelProductCutoff_one {p : ℝ} (hp : p ≤ 1) : swapAbelProductCutoff p = 1 :=
  smoothTransition.one_of_one_le (by linarith only [hp])
theorem swapAbelProductCutoff_zero {p : ℝ} (hp : 2 < p) : swapAbelProductCutoff p = 0 :=
  smoothTransition.zero_of_nonpos (sub_nonpos.2 hp.le)
end
end H1.ShortC2
end
/- H1S1OrbitalHeightPartition -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def orbitalHeightAnnulus (s r : ℝ) : ℝ := swapAbelProductCutoff (r/(2*s))-swapAbelProductCutoff (r/s)
theorem orbitalHeightAnnulus_support {s r : ℝ} (hs : 0 < s) (h : orbitalHeightAnnulus s r ≠ 0) :
    s < r ∧ r ≤ 4*s := by
  constructor
  · by_contra! hr
    have h₁ : r/s ≤ 1 := (div_le_one hs).2 hr
    have h₂ : r/(2*s) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hs,hr])
    exact h (by simp only [orbitalHeightAnnulus,swapAbelProductCutoff_one h₁,swapAbelProductCutoff_one h₂,sub_self])
  · by_contra! hr
    have h₁ : 2 < r/s := (lt_div_iff₀ hs).2 (by linarith only [hs,hr])
    have h₂ : 2 < r/(2*s) := (lt_div_iff₀ (by positivity)).2 (by linarith only [hr])
    exact h (by simp only [orbitalHeightAnnulus,swapAbelProductCutoff_zero h₁,swapAbelProductCutoff_zero h₂,sub_self])
theorem orbitalHeightAnnulus_sum (s r : ℝ) (k : ℕ) :
    swapAbelProductCutoff (r/s)+∑ j ∈ range k, orbitalHeightAnnulus ((2:ℝ)^j*s) r =
      swapAbelProductCutoff (r/((2:ℝ)^k*s)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← add_assoc,ih,orbitalHeightAnnulus,pow_succ]
    rw [show 2*(2^k*s) = 2^k*2*s by ring]
    abel
end
end H1.ShortC2
end
/- H1S1SwapHeightSlices -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
theorem exists_swapped_height_top {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/16) :
    ∃ k : ℕ, (2:ℝ)^k*(8*t) ∈ Icc (1/4:ℝ) (1/2) := by
  have hex : ∃ k : ℕ, (1/4:ℝ) ≤ (2:ℝ)^k*(8*t) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/4:ℝ)/(8*t)) (by norm_num : (1:ℝ) < 2)
    exact ⟨k,(div_le_iff₀ (mul_pos (by norm_num) ht)).1 hk.le⟩
  let k := Nat.find hex
  refine ⟨k,Nat.find_spec hex,?_⟩
  rcases Nat.eq_zero_or_pos k with h | h
  · rw [h,pow_zero,one_mul]
    linarith only [ht₁]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hlt : (2:ℝ)^j*(8*t) < 1/4 := lt_of_not_ge (Nat.find_min hex (show j < k from hj.symm ▸ Nat.lt_succ_self j))
    rw [hj,pow_succ]
    linarith only [hlt,show (2:ℝ)^j*2*(8*t) = 2*((2:ℝ)^j*(8*t)) by ring]
theorem swapped_height_partition (t r : ℝ) (k : ℕ) :
    swapAbelProductCutoff (r/(8*t)) + (∑ j ∈ range k, orbitalHeightAnnulus ((2:ℝ)^j*(8*t)) r) +
      (1-swapAbelProductCutoff (r/((2:ℝ)^k*(8*t)))) = 1 := by
  rw [orbitalHeightAnnulus_sum]
  ring
theorem swapped_height_dilation_scales {t : ℝ} (ht : 0 < t) {k j : ℕ} (hj : j ≤ k)
    (hs : (2:ℝ)^k*(8*t) ≤ 1/2) :
    let s := (2:ℝ)^j*(8*t)
    8*t ≤ s ∧ s ≤ 1 ∧ 1 ≤ s⁻¹ ∧ s⁻¹ ≤ t⁻¹ := by
  let s := (2:ℝ)^j*(8*t)
  have h : 8*t ≤ s := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h₂ : s ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)).trans
    (hs.trans (by norm_num))
  have hts : t ≤ s := by linarith only [h,ht]
  exact ⟨h,h₂,(one_le_inv₀ (ht.trans_le hts)).2 h₂,inv_anti₀ ht hts⟩
theorem swapped_height_coefficients_le {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t/(8*t)+(∑ j ∈ range k,t/((2:ℝ)^j*(8*t)))+t/((2:ℝ)^k*(8*t)) ≤ 1/2 := by
  have he (j : ℕ) : t/((2:ℝ)^j*(8*t)) = (1/8)*(1/2)^j := by
    rw [div_pow,one_pow]
    field_simp [ht.ne']
  have hg (n : ℕ) : (∑ j ∈ range n,(1/2:ℝ)^j) = 2*(1-(1/2:ℝ)^n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [show t/(8*t) = 1/8 by field_simp [ht.ne']]
  simp_rw [he,← mul_sum,hg]
  nlinarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) k]
end
end H1.ShortC2
end
/- H1S1SwappedNormalizedSlices -/
section
open Filter Function Real Set
open scoped Topology ContDiff
namespace H1.ShortC2
noncomputable section
private theorem contDiffOn_height_cutoff_extension {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {U : Set H} (hU : IsOpen U) {c d : ℝ} (hcd : c < d) (hd : 0 < d)
    {k : ℕ} {f : H × ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (k:ℕ) f {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ c < z.2.1*z.2.2})
    (hzero : ∀ z, z.1 ∈ U → (z.2.1 ≤ 0 ∨ z.2.2 ≤ 0 ∨ z.2.1*z.2.2 < d) → f z = 0) :
    ContDiffOn ℝ (k:ℕ) f (U ×ˢ univ) := by
  let S : Set (H × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ c < z.2.1*z.2.2}
  have hP : Continuous (fun z : H × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
  have hUu : Continuous (fun z : H × ℝ × ℝ => z.2.1) := by fun_prop
  have hUv : Continuous (fun z : H × ℝ × ℝ => z.2.2) := by fun_prop
  have hS : IsOpen S := (hU.preimage continuous_fst).inter ((isOpen_lt continuous_const hUu).inter
    ((isOpen_lt continuous_const hUv).inter (isOpen_lt continuous_const hP)))
  have hU' : IsOpen (U ×ˢ (univ : Set (ℝ × ℝ))) := hU.prod isOpen_univ
  apply hU'.contDiffOn_iff.2
  intro z hz
  have hLocal (p : Set (H × ℝ × ℝ)) (hp : p ∈ 𝓝 z)
      (hZ : ∀ w ∈ p, w.2.1 ≤ 0 ∨ w.2.2 ≤ 0 ∨ w.2.1*w.2.2 < d) : ContDiffAt ℝ (k:ℕ) f z := by
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hU'.mem_nhds hz,hp] with w hw hp'
    exact hzero w hw.1 (hZ w hp')
  by_cases hu : z.2.1 < 0
  · exact hLocal _ (hUu.continuousAt (Iio_mem_nhds hu)) (fun _ hw => Or.inl (le_of_lt hw))
  by_cases hv : z.2.2 < 0
  · exact hLocal _ (hUv.continuousAt (Iio_mem_nhds hv)) (fun _ hw => Or.inr (Or.inl (le_of_lt hw)))
  by_cases hp : z.2.1*z.2.2 < d
  · exact hLocal _ (hP.continuousAt (Iio_mem_nhds hp)) (fun _ hw => Or.inr (Or.inr hw))
  have hy : 0 < z.2.1*z.2.2 := hd.trans_le (le_of_not_gt hp)
  have hu' : 0 < z.2.1 := lt_of_le_of_ne (le_of_not_gt hu) (fun h => hy.ne' (by rw [← h,zero_mul]))
  have hv' : 0 < z.2.2 := lt_of_le_of_ne (le_of_not_gt hv) (fun h => hy.ne' (by rw [← h,mul_zero]))
  exact hf.contDiffAt (hS.mem_nhds ⟨hz.1,hu',hv',hcd.trans_le (le_of_not_gt hp)⟩)
def switchedNearProfile (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then
    swapAbelProductCutoff (sqrt (u*v))*nearOrbitalProfile F' B χ e₁ e₂ t (8*u) (8*v)
  else 0
def switchedFarProfile (H F B χ : ℝ → ℝ) (a b e₁ e₂ s θ u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v then H (sqrt (u*v))*farOrbitalProfile F B χ a b e₁ e₂ s θ u v else 0
theorem contDiffOn_switchedNearProfile {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ (k+2:ℕ) (uncurry F) (U ×ˢ univ))
    (hFlat : ∀ z ∈ U, ∀ p ≤ (1/512:ℝ), deriv (F z) p = 0)
    {B χ : ℝ → ℝ} (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) (t : H → ℝ)
    (ht : ContDiffOn ℝ (k:ℕ) t U) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => switchedNearProfile (deriv (F z.1)) B χ e₁ e₂ (t z.1) z.2.1 z.2.2)
      (U ×ˢ univ) := by
  let S : Set (H × ℝ × ℝ) := {z | z.1 ∈ U ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ (0:ℝ) < z.2.1*z.2.2}
  refine contDiffOn_height_cutoff_extension hU (by norm_num : (0:ℝ) < 1/32768) (by norm_num) ?_ ?_
  · have hU₁ : ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ × ℝ => t z.1) S :=
      ht.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
    have hu : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => 8*z.2.1) := by fun_prop
    have hv : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => 8*z.2.2) := by fun_prop
    have hMap := contDiff_fst.contDiffOn.prodMk (hU₁.prodMk (hu.contDiffOn.prodMk hv.contDiffOn))
    have hh := (contDiffOn_nearOrbitalProfile_family hU hF hB hχ e₁ e₂).comp hMap (fun z (hz : z ∈ S) =>
      ⟨hz.1,mul_pos (by norm_num) hz.2.1,mul_pos (by norm_num) hz.2.2.1⟩)
    have hP : ContDiff ℝ (k:ℕ) (fun z : H × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
    have hR := hP.contDiffOn.sqrt (fun z (hz : z ∈ S) => hz.2.2.2.ne')
    have hk : ((k:ℕ):ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (show (k:ℕ∞) ≤ ⊤ from le_top)
    have hp := (swapAbelProductCutoff_smooth.of_le hk).comp_contDiffOn hR
    refine (hp.mul hh).congr ?_
    intro z hz
    have hz₀ : 0 < z.2.1 ∧ 0 < z.2.2 := ⟨hz.2.1,hz.2.2.1⟩
    simp only [switchedNearProfile,if_pos hz₀,Function.comp_apply]
  · intro z hz h
    by_cases hp : 0 < z.2.1 ∧ 0 < z.2.2
    · rcases h with h | h | h
      · exact (h.not_gt hp.1).elim
      · exact (h.not_gt hp.2).elim
      have hprod : (8*z.2.1)*(8*z.2.2) ≤ 1/512 := by nlinarith only [h]
      simp only [switchedNearProfile,if_pos hp,nearOrbitalProfile,
        inverseCosineAbel_zero_left hprod (hFlat z.1 hz),mul_zero]
    · exact if_neg hp
theorem contDiffOn_switchedFarProfile {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ} {k : ℕ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ))
    {G B χ : ℝ → ℝ} (hG : ContDiff ℝ (k:ℕ) G) (hG₀ : ∀ r ≤ 1, G r = 0)
    (hB : ContDiff ℝ (k:ℕ) B) (hχ : ContDiff ℝ (k:ℕ) χ) (e₁ e₂ : ℝ) :
    ContDiffOn ℝ (k:ℕ) (fun z : (H × ℝ × ℝ) × ℝ × ℝ =>
      switchedFarProfile G (F z.1.1) B χ (1/512) 32 e₁ e₂ z.1.2.1 z.1.2.2 z.2.1 z.2.2)
      ((U ×ˢ ((univ : Set ℝ) ×ˢ Iio (1/48:ℝ))) ×ˢ univ) := by
  let V := U ×ˢ ((univ : Set ℝ) ×ˢ Iio (1/48:ℝ))
  have hV : IsOpen V := hU.prod (isOpen_univ.prod isOpen_Iio)
  let S : Set ((H × ℝ × ℝ) × ℝ × ℝ) := {z | z.1 ∈ V ∧ 0 < z.2.1 ∧ 0 < z.2.2 ∧ (3/4:ℝ) < z.2.1*z.2.2}
  refine contDiffOn_height_cutoff_extension hV (by norm_num : (3/4:ℝ) < 1) zero_lt_one ?_ ?_
  · let p (z : (H × ℝ × ℝ) × ℝ × ℝ) := (z.1.1,z.1.2.1,z.1.2.2,z.2.1,z.2.2)
    have hp : ContDiff ℝ (k:ℕ) p := by dsimp only [p]; fun_prop
    have hApp := (contDiffOn_farOrbitalProfile_family hU hF (by norm_num : (1/512:ℝ) ≤ 32) hB hχ e₁ e₂).comp
      (hp.contDiffOn (s := S)) (fun z hz => by
        have hθ : z.1.2.2 < 1/48 := hz.1.2.2
        have ha : z.1.2.2*(1/512) < z.2.1*z.2.2 := by linarith only [hθ,hz.2.2.2]
        have hb : z.1.2.2*32 < z.2.1*z.2.2 := by linarith only [hθ,hz.2.2.2]
        exact ⟨hz.1.1,hz.2.1,hz.2.2.1,ha,hb⟩)
    have hP : ContDiff ℝ (k:ℕ) (fun z : (H × ℝ × ℝ) × ℝ × ℝ => z.2.1*z.2.2) := by fun_prop
    have hR := (hP.contDiffOn (s := S)).sqrt (fun _ hz =>
      ((by norm_num : (0:ℝ) < 3/4).trans hz.2.2.2).ne')
    refine ((hG.comp_contDiffOn hR).mul hApp).congr ?_
    intro z hz
    have hz₀ : 0 < z.2.1 ∧ 0 < z.2.2 := ⟨hz.2.1,hz.2.2.1⟩
    simp only [switchedFarProfile,if_pos hz₀,Function.comp_apply,p]
  · intro z hz h
    by_cases hp : 0 < z.2.1 ∧ 0 < z.2.2
    · rcases h with h | h | h
      · exact (h.not_gt hp.1).elim
      · exact (h.not_gt hp.2).elim
      have hRoot : sqrt (z.2.1*z.2.2) ≤ 1 := sqrt_le_one.mpr h.le
      simp only [switchedFarProfile,if_pos hp,hG₀ _ hRoot,zero_mul]
    · exact if_neg hp
end
end H1.ShortC2
end
/- H1S1ActualSwappedSlices -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def switchedInverseWeight (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) : ℝ :=
  (inverseOrbitalProfile (scaledAbelSourceDeriv F' t) B χ e₁ e₂ u v).re
theorem ofReal_switchedInverseWeight (F' B χ : ℝ → ℝ) (e₁ e₂ t u v : ℝ) :
    (switchedInverseWeight F' B χ e₁ e₂ t u v:ℂ) =
      inverseOrbitalProfile (scaledAbelSourceDeriv F' t) B χ e₁ e₂ u v := by
  unfold switchedInverseWeight inverseOrbitalProfile
  split <;> simp only [Complex.ofReal_re,Complex.zero_re,Complex.ofReal_zero]
private theorem sqrt_rescaled_height_product {s u v : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) :
    sqrt ((u/s)*(v/s)) = sqrt (u*v)/s := by
  rw [div_mul_div_comm,← pow_two,sqrt_div (mul_nonneg hu.le hv.le),sqrt_sq hs.le]
theorem switchedInverseWeight_near_eq {F' B χ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (e₁ e₂ u v : ℝ) :
    let s := 8*t
    swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s) := by
  dsimp only
  let s := 8*t
  have hs : 0 < s := by dsimp only [s]; positivity
  by_cases h : 0 < u ∧ 0 < v
  · have hE₁ : t*(u/t) = u := by field_simp
    have hE₂ : t*(v/t) = v := by field_simp
    have hInv := inverseOrbitalProfile_on_near_family ht (div_pos h.1 ht) (div_pos h.2 ht) F' B χ e₁ e₂
    rw [hE₁,hE₂] at hInv
    have hNear : switchedInverseWeight F' B χ e₁ e₂ t u v =
        t*nearOrbitalProfile F' B χ e₁ e₂ t (u/t) (v/t) := by
      have he := congrArg Complex.re hInv
      exact he
    have h₁ : 8*(u/s) = u/t := by dsimp only [s]; field_simp
    have h₂ : 8*(v/s) = v/t := by dsimp only [s]; field_simp
    change swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s)
    rw [hNear,switchedNearProfile,if_pos ⟨div_pos h.1 hs,div_pos h.2 hs⟩,
      sqrt_rescaled_height_product hs h.1 h.2,h₁,h₂]
    ring
  · have h' : ¬ (0 < u/s ∧ 0 < v/s) := fun h' => h ⟨(div_pos_iff_of_pos_right hs).1 h'.1,(div_pos_iff_of_pos_right hs).1 h'.2⟩
    change swapAbelProductCutoff (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedNearProfile F' B χ e₁ e₂ t (u/s) (v/s)
    simp only [switchedInverseWeight,inverseOrbitalProfile,if_neg h,Complex.zero_re,mul_zero,switchedNearProfile,if_neg h']
theorem switchedInverseWeight_far_eq {F F' B χ G : ℝ → ℝ} {t s : ℝ} (ht : 0 < t) (hs : 8*t ≤ s)
    (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (hFlat : ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F p = 0 ∧ F' p = 0) (hG₀ : ∀ r ≤ 1, G r = 0)
    (e₁ e₂ u v : ℝ) :
    G (sqrt (u*v)/s)*switchedInverseWeight F' B χ e₁ e₂ t u v =
      t*switchedFarProfile G F B χ (1/512) 32 e₁ e₂ s ((t/s)^2) (u/s) (v/s) := by
  have hs₀ : 0 < s := (mul_pos (by norm_num) ht).trans_le hs
  by_cases h : 0 < u ∧ 0 < v
  · have hu := div_pos h.1 hs₀
    have hv := div_pos h.2 hs₀
    rw [switchedFarProfile,if_pos ⟨hu,hv⟩,sqrt_rescaled_height_product hs₀ h.1 h.2]
    by_cases hG : G (sqrt (u*v)/s) = 0
    · simp only [hG,zero_mul,mul_zero]
    have hp : s^2 < u*v := by
      have hR : s < sqrt (u*v) := lt_of_not_ge (fun hn => hG (hG₀ _ ((div_le_one hs₀).2 hn)))
      have h' := (sq_lt_sq₀ hs₀.le (sqrt_nonneg _)).2 hR
      rwa [sq_sqrt (mul_nonneg h.1.le h.2.le)] at h'
    have hGap : (t/s)^2*32 < (u/s)*(v/s) := by
      rw [div_pow,div_mul_eq_mul_div,div_mul_div_comm,← pow_two s]
      apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos hs₀)).2
      have hs' := pow_le_pow_left₀ (show 0 ≤ 8*t by positivity) hs 2
      nlinarith only [hp,hs',sq_pos_of_pos ht]
    have hInv := inverseOrbitalProfile_on_far_scale (B := B) (χ := χ) (by norm_num : (0:ℝ) < 1/512)
      (by norm_num : (1/512:ℝ) ≤ 32) ht hs₀ hu hv hGap hF hF'
      (hFlat _ (Or.inl le_rfl)).1 (hFlat _ (Or.inr le_rfl)).1
      (fun p hp => (hFlat p (by
        by_cases hl : p ≤ 1/512
        · exact Or.inl hl
        · exact Or.inr (le_of_not_ge fun hh => hp ⟨(lt_of_not_ge hl).le,hh⟩))).2) e₁ e₂
    rw [show s*(u/s) = u by field_simp,show s*(v/s) = v by field_simp] at hInv
    rw [switchedInverseWeight,hInv,Complex.ofReal_re]
    ring
  · have h' : ¬ (0 < u/s ∧ 0 < v/s) := fun h' => h ⟨(div_pos_iff_of_pos_right hs₀).1 h'.1,(div_pos_iff_of_pos_right hs₀).1 h'.2⟩
    simp only [switchedInverseWeight,inverseOrbitalProfile,if_neg h,Complex.zero_re,mul_zero,switchedFarProfile,if_neg h']
theorem switchedInverseWeight_height_decomposition {F F' B χ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hF : ∀ p, HasDerivAt F (F' p) p) (hF' : Continuous F')
    (hFlat : ∀ p, p ≤ 1/512 ∨ 32 ≤ p → F p = 0 ∧ F' p = 0) (e₁ e₂ u v : ℝ) (k : ℕ) :
    let s (j : ℕ) := (2:ℝ)^j*(8*t)
    let G := switchedInverseWeight F' B χ e₁ e₂ t
    G u v = t*switchedNearProfile F' B χ e₁ e₂ t (u/(8*t)) (v/(8*t)) +
      (∑ j ∈ range k, t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
        (s j) ((t/s j)^2) (u/s j) (v/s j)) +
      t*switchedFarProfile (fun r => 1-swapAbelProductCutoff r) F B χ (1/512) 32 e₁ e₂
        (s k) ((t/s k)^2) (u/s k) (v/s k) := by
  dsimp only
  let s (j : ℕ) := (2:ℝ)^j*(8*t)
  let r := sqrt (u*v)
  let G := switchedInverseWeight F' B χ e₁ e₂ t u v
  have hScale (j : ℕ) : 8*t ≤ s j := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hAnn (j : ℕ) : orbitalHeightAnnulus 1 (r/s j) = orbitalHeightAnnulus (s j) r := by
    simp only [orbitalHeightAnnulus,div_one,mul_one,div_div,mul_comm (s j) 2]
  have hAnn₀ (z : ℝ) (hz : z ≤ 1) : orbitalHeightAnnulus 1 z = 0 := by
    simp only [orbitalHeightAnnulus,div_one,mul_one,swapAbelProductCutoff_one hz,
      swapAbelProductCutoff_one (by linarith only [hz] : z/2 ≤ 1),sub_self]
  have hTop₀ (z : ℝ) (hz : z ≤ 1) : 1-swapAbelProductCutoff z = 0 := by
    rw [swapAbelProductCutoff_one hz,sub_self]
  have hNear := switchedInverseWeight_near_eq (F' := F') (B := B) (χ := χ) ht e₁ e₂ u v
  have hFar (j : ℕ) := switchedInverseWeight_far_eq (B := B) (χ := χ) ht (hScale j) hF hF' hFlat hAnn₀ e₁ e₂ u v
  have hTop := switchedInverseWeight_far_eq (B := B) (χ := χ) ht (hScale k) hF hF' hFlat hTop₀ e₁ e₂ u v
  dsimp only at hNear
  have hFarSum : (∑ j ∈ range k,t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
      (s j) ((t/s j)^2) (u/s j) (v/s j)) = ∑ j ∈ range k, orbitalHeightAnnulus (s j) r*G := by
    apply sum_congr rfl
    intro j _
    refine (hFar j).symm.trans ?_
    change orbitalHeightAnnulus 1 (r/s j)*G = _
    rw [hAnn]
  change G = t*switchedNearProfile F' B χ e₁ e₂ t (u/(8*t)) (v/(8*t)) +
    (∑ j ∈ range k,t*switchedFarProfile (orbitalHeightAnnulus 1) F B χ (1/512) 32 e₁ e₂
      (s j) ((t/s j)^2) (u/s j) (v/s j)) + t*switchedFarProfile (fun r => 1-swapAbelProductCutoff r)
        F B χ (1/512) 32 e₁ e₂ (s k) ((t/s k)^2) (u/s k) (v/s k)
  rw [← hNear,← hTop,hFarSum,← sum_mul,← add_mul,← add_mul]
  change G = (swapAbelProductCutoff (r/(8*t))+(∑ j ∈ range k,orbitalHeightAnnulus (s j) r)+
    (1-swapAbelProductCutoff (r/s k)))*G
  rw [swapped_height_partition t r k,one_mul]
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def swappedSliceCutoff (u : ℝ) : ℝ := smoothTransition (2048*u-1)*smoothTransition (2-u/24)
theorem swappedSliceCutoff_smooth : ContDiff ℝ ∞ swappedSliceCutoff := by
  unfold swappedSliceCutoff
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
theorem swappedSliceCutoff_zero {u : ℝ} (h : u ∉ Icc (1/2048:ℝ) 48) : swappedSliceCutoff u = 0 := by
  rcases le_or_gt (1/2048:ℝ) u with hu | hu
  · have hu' : 48 < u := lt_of_not_ge (fun h' => h ⟨hu,h'⟩)
    simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu'] : 2-u/24 ≤ 0),mul_zero]
  · simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu] : 2048*u-1 ≤ 0),zero_mul]
theorem swappedSliceCutoff_one {u : ℝ} (h : u ∈ Icc (1/1024:ℝ) 24) : swappedSliceCutoff u = 1 := by
  rw [swappedSliceCutoff,smoothTransition.one_of_one_le (by linarith only [h.1]),
    smoothTransition.one_of_one_le (by linarith only [h.2]),one_mul]
def swappedSliceReference : RealRadialTest (1/4096:ℝ) :=
  ⟨swapAbelRatio,swapAbelRatio_smooth.of_le (by simp),fun u hu => swapAbelRatio_zero (fun h => by linarith only [hu,h.1]),
    ⟨3,fun u hu => swapAbelRatio_zero (fun h => hu.not_ge h.2)⟩⟩
theorem swappedSliceReference_properties :
    (∀ u ∉ Icc (1/4096:ℝ) 64, swappedSliceReference.toFun u = 0) ∧
    (∀ u, 0 ≤ swappedSliceReference.toFun u) ∧
    (∃ u ∈ Icc (1/4096:ℝ) 64, 0 < swappedSliceReference.toFun u) := by
  have hz (u : ℝ) (hu : u ∉ Icc (1/4096:ℝ) 64) : swappedSliceReference.toFun u = 0 :=
    swapAbelRatio_zero (fun h => hu (Icc_subset_Icc (by norm_num) (by norm_num) h))
  refine ⟨hz,swapAbelRatio_nonneg,?_⟩
  by_contra! h
  have he (u : ℝ) : swapAbelRatio u = 0 := by
    by_cases hu : u ∈ Icc (1/4096:ℝ) 64
    · exact le_antisymm (h u hu) (swapAbelRatio_nonneg u)
    · exact hz u hu
  have hbad := swapAbelRatio_mass
  simp only [he,zero_div,MeasureTheory.integral_zero,zero_ne_one] at hbad
private theorem normalized_heights_of_radius {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : sqrt (u/v) ∈ Icc (2:ℝ) 3) (hr : sqrt (u*v) ∈ Icc (1/192:ℝ) 8) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  let r := sqrt (u*v)
  let w := sqrt (u/v)
  have hr₀ : 0 < r := sqrt_pos.2 (mul_pos hu hv)
  have hw₀ : 0 < w := sqrt_pos.2 (div_pos hu hv)
  have hU : u = r*w := by
    apply (sq_eq_sq₀ hu.le (mul_nonneg hr₀.le hw₀.le)).1
    rw [mul_pow,show r^2 = u*v from sq_sqrt (mul_pos hu hv).le,show w^2 = u/v from sq_sqrt (div_pos hu hv).le]
    field_simp [hv.ne']
  have hV : v = r/w := by
    apply (sq_eq_sq₀ hv.le (div_nonneg hr₀.le hw₀.le)).1
    rw [div_pow,show r^2 = u*v from sq_sqrt (mul_pos hu hv).le,show w^2 = u/v from sq_sqrt (div_pos hu hv).le]
    field_simp [hu.ne',hv.ne']
  change w ∈ Icc (2:ℝ) 3 at hw
  change r ∈ Icc (1/192:ℝ) 8 at hr
  rw [hU,hV]
  exact ⟨⟨by nlinarith only [mul_le_mul hr.1 hw.1 (by norm_num : (0:ℝ) ≤ 2) hr₀.le],
    by nlinarith only [mul_le_mul hr.2 hw.2 hw₀.le (by norm_num : (0:ℝ) ≤ 8)]⟩,
    ⟨(le_div_iff₀ hw₀).2 (by nlinarith only [mul_le_mul_of_nonneg_left hw.2 (by norm_num : (0:ℝ) ≤ 1/1024),hr.1]),
    (div_le_iff₀ hw₀).2 (by nlinarith only [mul_le_mul_of_nonneg_left hw.1 (by norm_num : (0:ℝ) ≤ 24),hr.2])⟩⟩
theorem switchedNearProfile_support {F' B χ : ℝ → ℝ} (hFlat : ∀ p ≤ (1/512:ℝ), F' p = 0)
    (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {e₁ e₂ t u v : ℝ}
    (h : switchedNearProfile F' B χ e₁ e₂ t u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  have hp : 0 < u ∧ 0 < v := by
    by_contra h'
    exact h (if_neg h')
  have hB' : sqrt (u/v) ∈ Icc (2:ℝ) 3 := by
    by_contra hw
    have hratio : (8*u)/(8*v) = u/v := by field_simp
    apply h
    rw [switchedNearProfile,if_pos hp,nearOrbitalProfile]
    change swapAbelProductCutoff (sqrt (u*v))*(2*((8*u)*(8*v))*sqrt ((8*u)*(8*v))*
      B (sqrt ((8*u)/(8*v)))*χ (t^2*((8*u)*(8*v)))*
      inverseCosineAbel F' (orbitalAngleScale e₁ e₂ (sqrt ((8*u)/(8*v)))*t) ((8*u)*(8*v))) = 0
    rw [hratio,hB _ hw,mul_zero,zero_mul,zero_mul,mul_zero]
  have hRlo : (1/192:ℝ) ≤ sqrt (u*v) := by
    by_contra! hl
    have hsmall : (8*u)*(8*v) ≤ 1/512 := by
      have h' := (sq_lt_sq₀ (sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1/192)).2 hl
      rw [sq_sqrt (mul_nonneg hp.1.le hp.2.le)] at h'
      nlinarith only [h']
    exact h (by simp only [switchedNearProfile,if_pos hp,nearOrbitalProfile,
      inverseCosineAbel_zero_left hsmall hFlat,mul_zero])
  have hRhi : sqrt (u*v) ≤ 8 := by
    by_contra! hh
    exact h (by simp only [switchedNearProfile,if_pos hp,
      swapAbelProductCutoff_zero ((by norm_num : (2:ℝ) < 8).trans hh),zero_mul])
  exact normalized_heights_of_radius hp.1 hp.2 hB' ⟨hRlo,hRhi⟩
theorem switchedFarProfile_support {G F B χ : ℝ → ℝ} (hG₀ : ∀ r ≤ 1, G r = 0)
    (hB : ∀ w ∉ Icc (2:ℝ) 3, B w = 0) {a b e₁ e₂ s θ u v : ℝ}
    (hHi : ∀ r > 8, G r*χ (s^2*r^2) = 0)
    (h : switchedFarProfile G F B χ a b e₁ e₂ s θ u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  have hp : 0 < u ∧ 0 < v := by
    by_contra h'
    exact h (if_neg h')
  have hB' : sqrt (u/v) ∈ Icc (2:ℝ) 3 := by
    by_contra hw
    exact h (by simp only [switchedFarProfile,if_pos hp,farOrbitalProfile,hB _ hw,mul_zero,zero_mul])
  have hl : 1 < sqrt (u*v) := lt_of_not_ge (fun hl => h (by
    simp only [switchedFarProfile,if_pos hp,hG₀ _ hl,zero_mul]))
  have hh : sqrt (u*v) ≤ 8 := by
    by_contra! hh
    have he := hHi (sqrt (u*v)) hh
    rw [sq_sqrt (mul_nonneg hp.1.le hp.2.le)] at he
    rcases mul_eq_zero.mp he with hG | hχ
    · exact h (by simp only [switchedFarProfile,if_pos hp,hG,zero_mul])
    · exact h (by simp only [switchedFarProfile,if_pos hp,farOrbitalProfile,hχ,mul_zero,zero_mul])
  exact normalized_heights_of_radius hp.1 hp.2 hB' ⟨(by norm_num : (1/192:ℝ) ≤ 1).trans hl.le,hh⟩
end
end H1.ShortC2
end
/- H1S1RegularMomentDecay -/
section
open Filter MeasureTheory Real Set
open H1Head.Spectrum
open scoped ContDiff
namespace H1Spectrum
noncomputable section
def oscillatorProfileMass (a b : ℝ) (V : ℝ → ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, w => ∫ x in a..b, |w x|
  | k+1, w => oscillatorProfileMass a b V k (fun x => V x*w x) +
      oscillatorProfileMass a b V k (deriv (deriv w))
end
end H1Spectrum
end
/- H1S1ActualSwappedProfileFamily -/
section
open Function Set Real
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
abbrev SwappedHeightParameters := (ℝ × ℝ × ℝ) × ℝ × ℝ
def swappedHeightBox (a : ℝ) : Set SwappedHeightParameters :=
  (Icc 0 (4/a) ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (1/2:ℝ) 1) ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/64))
theorem isCompact_swappedHeightBox (a : ℝ) : IsCompact (swappedHeightBox a) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod isCompact_Icc)
private def sourceParamOfHeightBox (p : SwappedHeightParameters × ℝ × ℝ) : SwitchedAbelParameters :=
  (p.1.1.1,p.1.1.2.1,p.1.1.2.2,p.2.1,p.2.2)
def swappedHeightDomain (b : ℝ) : Set (SwappedHeightParameters × ℝ × ℝ) :=
  {p | sourceParamOfHeightBox p ∈ switchedAbelParameterDomain b ∧ p.1.2.2 < 1/48}
theorem isOpen_swappedHeightDomain (b : ℝ) : IsOpen (swappedHeightDomain b) := by
  have h : Continuous sourceParamOfHeightBox := by unfold sourceParamOfHeightBox; fun_prop
  have hθ : Continuous (fun p : SwappedHeightParameters × ℝ × ℝ => p.1.2.2) := by fun_prop
  exact ((isOpen_switchedAbelParameterDomain b).preimage h).inter (isOpen_lt hθ continuous_const)
theorem swappedHeightBox_sub_domain {a b : ℝ} (hb : 0 < b) :
    swappedHeightBox a ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ swappedHeightDomain b := by
  intro p hp
  have hρ : 0 ≤ p.1.1.1 := hp.1.1.1.1
  have hκ : p.1.1.2.2 ∈ Icc (1/2:ℝ) 1 := hp.1.1.2.2
  have hx : p.2.1 ∈ Icc (1:ℝ) 2 := hp.2.1
  have hy : p.2.2 ∈ Icc (1:ℝ) 2 := hp.2.2
  have hθ : p.1.2.2 ≤ 1/64 := hp.1.2.2.2
  exact ⟨⟨(neg_lt_zero.2 (by positivity : 0 < 1/(32*b))).trans_le hρ,
    ⟨(by norm_num : (1/4:ℝ) < 1/2).trans_le hκ.1,hκ.2.trans_lt (by norm_num)⟩,
    ⟨(by norm_num : (1/2:ℝ) < 1).trans_le hx.1,hx.2.trans_lt (by norm_num)⟩,
    ⟨(by norm_num : (1/2:ℝ) < 1).trans_le hy.1,hy.2.trans_lt (by norm_num)⟩⟩,
    hθ.trans_lt (by norm_num)⟩
def swappedHeightSource (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b : ℝ)
    (p : SwappedHeightParameters × ℝ × ℝ) : ℝ → ℝ :=
  switchedAbelSourceAt W γ a b (-1) (-1) (sourceParamOfHeightBox p)
def actualSwappedNearProfile (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b : ℝ)
    (p : SwappedHeightParameters × ℝ × ℝ) : ℝ → ℝ → ℝ :=
  switchedNearProfile (deriv (swappedHeightSource W γ a b p)) swapAbelRatio swapAbelProductCutoff (-1) (-1) p.1.1.2.1
def actualSwappedFarProfile (G : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b : ℝ)
    (p : SwappedHeightParameters × ℝ × ℝ) : ℝ → ℝ → ℝ :=
  switchedFarProfile G (swappedHeightSource W γ a b p) swapAbelRatio swapAbelProductCutoff (1/512) 32 (-1) (-1)
    p.1.2.1 p.1.2.2
private theorem natCast_le_contDiff_infty_part2 (n : ℕ) : ((n:ℕ):ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.2 (show (n:ℕ∞) ≤ ⊤ from le_top)
theorem actualSwappedNearProfile_contDiffOn {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ ∞ (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγ : ContDiff ℝ ∞ γ) (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) :
    ContDiffOn ℝ (14:ℕ) (fun z : (SwappedHeightParameters × ℝ × ℝ) × ℝ × ℝ =>
      actualSwappedNearProfile W γ a b z.1 z.2.1 z.2.2) (swappedHeightDomain b ×ˢ univ) := by
  let U := switchedAbelParameterDomain b
  let F := switchedAbelSourceAt W γ a b (-1) (-1)
  have hF : ContDiffOn ℝ (14+2:ℕ) (uncurry F) (U ×ˢ univ) :=
    contDiffOn_switchedAbelSourceAt ha hab (hW.of_le (natCast_le_contDiff_infty_part2 _)) hWs
      (hγ.of_le (natCast_le_contDiff_infty_part2 _)) hγs (-1) (-1)
  have hFlat (p : SwitchedAbelParameters) (hp : p ∈ U) (r : ℝ) (hr : r ≤ 1/512) : deriv (F p) r = 0 :=
    (switchedAbelSourceAt_flat_off_band hγs hp (Or.inl hr)).2
  have ht : ContDiff ℝ (14:ℕ) (fun p : SwitchedAbelParameters => p.2.1) := by fun_prop
  have hNear := contDiffOn_switchedNearProfile (isOpen_switchedAbelParameterDomain b) hF hFlat
    (swapAbelRatio_smooth.of_le (natCast_le_contDiff_infty_part2 _))
    (swapAbelProductCutoff_smooth.of_le (natCast_le_contDiff_infty_part2 _)) (-1) (-1) _ ht.contDiffOn
  let map (z : (SwappedHeightParameters × ℝ × ℝ) × ℝ × ℝ) : SwitchedAbelParameters × ℝ × ℝ :=
    (sourceParamOfHeightBox z.1,z.2.1,z.2.2)
  have hm : ContDiff ℝ (14:ℕ) map := by dsimp only [map,sourceParamOfHeightBox]; fun_prop
  exact hNear.comp hm.contDiffOn (fun _ hz => ⟨hz.1.1,mem_univ _⟩)
theorem actualSwappedFarProfile_contDiffOn {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG₀ : ∀ r ≤ 1, G r = 0)
    {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ ∞ (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγ : ContDiff ℝ ∞ γ) (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) :
    ContDiffOn ℝ (14:ℕ) (fun z : (SwappedHeightParameters × ℝ × ℝ) × ℝ × ℝ =>
      actualSwappedFarProfile G W γ a b z.1 z.2.1 z.2.2) (swappedHeightDomain b ×ˢ univ) := by
  let U := switchedAbelParameterDomain b
  let F := switchedAbelSourceAt W γ a b (-1) (-1)
  have hF : ContDiffOn ℝ (14+1:ℕ) (uncurry F) (U ×ˢ univ) :=
    contDiffOn_switchedAbelSourceAt ha hab (hW.of_le (natCast_le_contDiff_infty_part2 _)) hWs
      (hγ.of_le (natCast_le_contDiff_infty_part2 _)) hγs (-1) (-1)
  have hFar := contDiffOn_switchedFarProfile (isOpen_switchedAbelParameterDomain b) hF
    (hG.of_le (natCast_le_contDiff_infty_part2 _)) hG₀
    (swapAbelRatio_smooth.of_le (natCast_le_contDiff_infty_part2 _))
    (swapAbelProductCutoff_smooth.of_le (natCast_le_contDiff_infty_part2 _)) (-1) (-1)
  let map (z : (SwappedHeightParameters × ℝ × ℝ) × ℝ × ℝ) : (SwitchedAbelParameters × ℝ × ℝ) × ℝ × ℝ :=
    ((sourceParamOfHeightBox z.1,z.1.1.2.1,z.1.1.2.2),z.2.1,z.2.2)
  have hm : ContDiff ℝ (14:ℕ) map := by dsimp only [map,sourceParamOfHeightBox]; fun_prop
  exact hFar.comp hm.contDiffOn (fun _ hz => ⟨⟨hz.1.1,mem_univ _,hz.1.2⟩,mem_univ _⟩)
theorem actualSwappedNearProfile_support {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ}
    (hγs : ∀ r ∉ Icc (1/2:ℝ) 2, γ r = 0)
    {p : SwappedHeightParameters × ℝ × ℝ} (hp : p ∈ swappedHeightDomain b) {u v : ℝ}
    (h : actualSwappedNearProfile W γ a b p u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 :=
  switchedNearProfile_support (fun _ hr => (switchedAbelSourceAt_flat_off_band hγs hp.1 (Or.inl hr)).2)
    (fun _ hw => swapAbelRatio_zero hw) h
theorem actualSwappedFarProfile_support {G : ℝ → ℝ} (hG₀ : ∀ r ≤ 1, G r = 0)
    {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ} {p : SwappedHeightParameters × ℝ × ℝ}
    (hHi : ∀ r > 8, G r*swapAbelProductCutoff (p.1.2.1^2*r^2) = 0) {u v : ℝ}
    (h : actualSwappedFarProfile G W γ a b p u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 :=
  switchedFarProfile_support hG₀ (fun _ hw => swapAbelRatio_zero hw) hHi h
end
end H1.ShortC2
end
/- H1S1ActualSwappedHeightKind -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
inductive SwappedHeightKind where
  | near
  | annulus
  | top
def actualSwappedSliceProfile (kind : SwappedHeightKind) (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b : ℝ) :
    (SwappedHeightParameters × ℝ × ℝ) → ℝ → ℝ → ℝ :=
  match kind with
  | .near => actualSwappedNearProfile W γ a b
  | .annulus => actualSwappedFarProfile (orbitalHeightAnnulus 1) W γ a b
  | .top => actualSwappedFarProfile (fun r => 1-swapAbelProductCutoff r) W γ a b
theorem orbitalHeightAnnulus_one_zero {r : ℝ} (hr : r ≤ 1) : orbitalHeightAnnulus 1 r = 0 := by
  simp only [orbitalHeightAnnulus,div_one,mul_one,swapAbelProductCutoff_one hr,
    swapAbelProductCutoff_one (by linarith only [hr] : r/2 ≤ 1),sub_self]
theorem actualSwappedSliceProfile_contDiffOn (kind : SwappedHeightKind) {W : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ ∞ (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγ : ContDiff ℝ ∞ γ) (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) :
    ContDiffOn ℝ (14:ℕ) (fun z : (SwappedHeightParameters × ℝ × ℝ) × ℝ × ℝ =>
      actualSwappedSliceProfile kind W γ a b z.1 z.2.1 z.2.2) (swappedHeightDomain b ×ˢ univ) := by
  cases kind with
  | near => exact actualSwappedNearProfile_contDiffOn ha hab hW hWs hγ hγs
  | annulus =>
    have hAnn : ContDiff ℝ ∞ (orbitalHeightAnnulus 1) := by
      unfold orbitalHeightAnnulus
      exact (swapAbelProductCutoff_smooth.comp (contDiff_id.div_const _)).sub
        (swapAbelProductCutoff_smooth.comp (contDiff_id.div_const _))
    exact actualSwappedFarProfile_contDiffOn hAnn (fun _ hr => orbitalHeightAnnulus_one_zero hr) ha hab hW hWs hγ hγs
  | top =>
    exact actualSwappedFarProfile_contDiffOn (contDiff_const.sub swapAbelProductCutoff_smooth)
      (fun _ hr => by rw [swapAbelProductCutoff_one hr,sub_self]) ha hab hW hWs hγ hγs
theorem actualSwappedSliceProfile_support (kind : SwappedHeightKind) {W : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ} {a b : ℝ} (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0)
    {p : SwappedHeightParameters × ℝ × ℝ} (hp : p ∈ swappedHeightDomain b)
    (hs : kind = .top → 1/4 ≤ p.1.2.1) {u v : ℝ} (h : actualSwappedSliceProfile kind W γ a b p u v ≠ 0) :
    u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 := by
  cases kind with
  | near => exact actualSwappedNearProfile_support hγs hp h
  | annulus =>
    apply actualSwappedFarProfile_support (G := orbitalHeightAnnulus 1) (fun _ hr => orbitalHeightAnnulus_one_zero hr) _ h
    intro r hr
    have h₀ : orbitalHeightAnnulus 1 r = 0 := not_ne_iff.1 fun h =>
      (by linarith only [hr] : ¬ r ≤ 4*1) (orbitalHeightAnnulus_support zero_lt_one h).2
    rw [h₀,zero_mul]
  | top =>
    apply actualSwappedFarProfile_support (G := fun r => 1-swapAbelProductCutoff r)
      (fun _ hr => by rw [swapAbelProductCutoff_one hr,sub_self]) _ h
    intro r hr
    have hS := hs rfl
    have hR : 2 < p.1.2.1*r := by
      have hh := mul_lt_mul_of_pos_right hr (show 0 < p.1.2.1 by linarith only [hS])
      nlinarith only [hh,hS]
    have hP := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith only [hR])).2 hR
    rw [mul_pow] at hP
    have hCut : swapAbelProductCutoff (p.1.2.1^2*r^2) = 0 :=
      swapAbelProductCutoff_zero (by linarith only [hP])
    rw [hCut,mul_zero]
end
end H1.ShortC2
end
/- H1S1SwapSpectralPair -/
section
open Finset Real Set
open scoped InnerProductSpace
namespace H1Spectrum
open H1.ShortC2
noncomputable section
def logRadialProfileMass (A B : ℝ) (w : ℝ → ℝ) : ℝ :=
  max 1 (max ((∫ x in A..B, |w x|)*(1+max 0 (-A)))
    (oscillatorProfileMass A B (fun x => (2*π)^2*exp (2*x)) 2 w*
      exp ((2*π)^2*exp (2*max 0 B)/2)))
end
end H1Spectrum
end
/- H1S1ExceptionalIntervalAverage -/
section
open Finset MeasureTheory Real Filter
open scoped Topology
open H1Spectrum
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
def intervalGramModulusLimit (a b P Y : ℝ) : ℕ :=
  ⌊(2*sqrt (2*b/a)/a)*(P*Y)⌋₊
end
end H1.ShortC2
end
/- H1S1TaylorSeparation -/
section
open Filter MeasureTheory Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
def truncatedTaylorKernel (n : ℕ) (x t : ℝ) : ℝ := (max (x-t) 0)^n/(n.factorial:ℝ)
theorem continuous_truncatedTaylorKernel (n : ℕ) : Continuous (Function.uncurry (truncatedTaylorKernel n)) := by
  unfold Function.uncurry truncatedTaylorKernel
  fun_prop
private theorem iteratedDeriv_zero_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : ℝ} (hf : ∀ t < a, f t = 0) (n : ℕ) (t : ℝ) (ht : t < a) :
    iteratedDeriv n f t = 0 := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using hf t ht
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ((hasDerivAt_const t (0:E)).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds ht) (fun x hx => ih x hx))).deriv
theorem eq_integral_truncatedTaylorKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (hn : n ≠ 0) {f : ℝ → E} {A B A₀ x : ℝ}
    (hf : ContDiff ℝ (n+1:ℕ) f) (hA : A < A₀) (hleft : ∀ t < A₀, f t = 0)
    (hx : x ∈ Icc A B) :
    f x = ∫ t in A..B, truncatedTaylorKernel n x t • iteratedDeriv (n+1) f t := by
  let g (t : ℝ) := truncatedTaylorKernel n x t • iteratedDeriv (n+1) f t
  have hZero (t : ℝ) (ht : x ≤ t) : g t = 0 := by
    simp only [g,truncatedTaylorKernel,max_eq_right (sub_nonpos.2 ht),zero_pow hn,zero_div,zero_smul]
  have hTail : (∫ t in x..B,g t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := B)]
    apply intervalIntegral.integral_congr
    exact fun t ht => hZero t ((uIcc_of_le hx.2 ▸ ht).1)
  have hGc : Continuous g := by
    have h₀ : Continuous (truncatedTaylorKernel n x) :=
      (continuous_truncatedTaylorKernel n).comp (continuous_const.prodMk continuous_id)
    exact h₀.smul (hf.continuous_iteratedDeriv (n+1) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGc.intervalIntegrable A x) (hGc.intervalIntegrable x B),hTail,add_zero]
  rcases eq_or_lt_of_le hx.1 with hEq | hLt
  · rw [← hEq,intervalIntegral.integral_same]
    exact hleft A hA
  have hUA : A ∈ uIcc A x := left_mem_uIcc
  have hWithin (k : ℕ) (hk : k ≤ n+1) (t : ℝ) (ht : t ∈ uIcc A x) :
      iteratedDerivWithin k f (uIcc A x) t = iteratedDeriv k f t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hLt.ne)
      (hf.of_le (by exact_mod_cast hk)).contDiffAt ht
  have hTaylor : taylorWithinEval f n (uIcc A x) A x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hWithin k (Finset.mem_range.1 hk).le _ hUA,iteratedDeriv_zero_left hleft k A hA,smul_zero]
  have h := taylor_integral_remainder (n := n) (x₀ := A) (x := x) hf.contDiffOn
  rw [hTaylor,sub_zero] at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  have htx : t ≤ x := (uIcc_of_le hLt.le ▸ ht).2
  change ((x-t)^n/(n.factorial:ℝ)) • iteratedDerivWithin (n+1) f (uIcc A x) t = g t
  rw [hWithin _ le_rfl _ ht]
  simp only [g,truncatedTaylorKernel,max_eq_left (sub_nonneg.2 htx)]
theorem eq_integral_tensorTaylorKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (f : ℝ → ℝ → E) {A B A₀ C D C₀ x y : ℝ} (hA : A < A₀) (hC : C < C₀)
    (h₁ : ∀ y, ContDiff ℝ (k+1:ℕ) (fun x => f x y)) (hleft : ∀ y x, x < A₀ → f x y = 0)
    (h₂ : ∀ t, ContDiff ℝ (l+1:ℕ) (fun y => iteratedDeriv (k+1) (fun x => f x y) t))
    (hbot : ∀ x y, y < C₀ → f x y = 0) (hx : x ∈ Icc A B) (hy : y ∈ Icc C D) :
    f x y = ∫ t in A..B, ∫ s in C..D,
      (truncatedTaylorKernel k x t * truncatedTaylorKernel l y s) •
        iteratedDeriv (l+1) (fun s => iteratedDeriv (k+1) (fun z => f z s) t) s := by
  let F (t y : ℝ) := iteratedDeriv (k+1) (fun x => f x y) t
  rw [eq_integral_truncatedTaylorKernel hk (h₁ y) hA (hleft y) hx]
  apply intervalIntegral.integral_congr
  intro t _
  have hzero (s : ℝ) (hs : s < C₀) : F t s = 0 :=
    iteratedDeriv_zero_left (a := t+1) (fun z _ => hbot z s hs) (k+1) t (by linarith)
  change truncatedTaylorKernel k x t • F t y = ∫ s in C..D,
    (truncatedTaylorKernel k x t * truncatedTaylorKernel l y s) • iteratedDeriv (l+1) (F t) s
  rw [eq_integral_truncatedTaylorKernel hl (f := F t) (h₂ t) hC hzero hy,← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr (fun s _ => smul_smul _ _ _)
end
end H1.ShortC2
end
/- H1S1RadialTaylorTests -/
section
open Function Set Real
namespace H1.ShortC2
open H1Spectrum
noncomputable section
theorem contDiffOn_iteratedDeriv_family {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {F : H → ℝ → ℝ} (k l : ℕ) (hF : ContDiffOn ℝ (k+l:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (l:ℕ) (fun z : H × ℝ => iteratedDeriv k (F z.1) z.2) (U ×ˢ univ) := by
  induction k generalizing l with
  | zero =>
    rw [Nat.zero_add] at hF
    refine hF.congr ?_
    rintro ⟨p,x⟩ _
    simp only [iteratedDeriv_zero,uncurry]
  | succ k ih =>
    rw [show k.succ+l = k+(l+1) by omega] at hF
    have h := ih (l+1) hF
    simpa only [iteratedDeriv_succ,uncurry] using
      contDiffOn_abelSource_deriv (k := l) hU (F := fun p => iteratedDeriv k (F p)) h
end
end H1.ShortC2
end
/- H1S1TaylorPairing -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
def tensorTaylorTest (k l : ℕ) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (t s : ℝ) : C(U × V,ℝ) :=
  ⟨fun z => (χ z.1*truncatedTaylorKernel k (x z.1) t)*(ψ z.2*truncatedTaylorKernel l (y z.2) s), by
    have hx : Continuous (fun z : U × V => x z.1) := x.continuous.comp continuous_fst
    have hy : Continuous (fun z : U × V => y z.2) := y.continuous.comp continuous_snd
    have h₁ := (continuous_truncatedTaylorKernel k).comp (hx.prodMk (continuous_const (y := t)))
    have h₂ := (continuous_truncatedTaylorKernel l).comp (hy.prodMk (continuous_const (y := s)))
    exact ((χ.continuous.comp continuous_fst).mul h₁).mul ((ψ.continuous.comp continuous_snd).mul h₂)⟩
def tensorTaylorMixedDerivative (k l : ℕ) (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  iteratedDeriv (l+1) (fun s => iteratedDeriv (k+1) (fun z => f z s) t) s
end
end H1.ShortC2
end
/- H1S1TaylorLevelFamily -/
section
open Function MeasureTheory Real Set Finset
namespace H1.ShortC2
noncomputable section
variable {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [CompactSpace U] [CompactSpace V]
def tensorTaylorWindow (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (f : ℝ → ℝ → ℝ) (hf : Continuous (uncurry f)) :
    C(U × V,ℝ) :=
  ⟨fun z => χ z.1*ψ z.2*f (x z.1) (y z.2),
    ((χ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)).mul
      (hf.comp ((x.continuous.comp continuous_fst).prodMk (y.continuous.comp continuous_snd)))⟩
theorem continuous_tensorTest_parameters (k l : ℕ) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) :
    Continuous (uncurry (tensorTaylorTest k l x χ y ψ)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let E := (ℝ × ℝ) × U × V
  have hx : Continuous (fun z : E => x z.2.1) := x.continuous.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun z : E => y z.2.2) := y.continuous.comp (continuous_snd.comp continuous_snd)
  have h₁ := (continuous_truncatedTaylorKernel k).comp (hx.prodMk (continuous_fst.comp continuous_fst))
  have h₂ := (continuous_truncatedTaylorKernel l).comp (hy.prodMk (continuous_snd.comp continuous_fst))
  exact ((χ.continuous.comp (continuous_fst.comp continuous_snd)).mul h₁).mul
    ((ψ.continuous.comp (continuous_snd.comp continuous_snd)).mul h₂)
theorem tensorTaylorWindow_pairing_integral {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0)
    (x χ : C(U,ℝ)) (y ψ : C(V,ℝ)) (f : ℝ → ℝ → ℝ) (hf : Continuous (uncurry f))
    (L : C(U × V,ℝ) →L[ℝ] ℂ) {A B A₀ C D C₀ : ℝ} (hA : A < A₀) (hC : C < C₀)
    (hx : ∀ u, x u ∈ Icc A B) (hy : ∀ v, y v ∈ Icc C D)
    (h₁ : ∀ y, ContDiff ℝ (k+1:ℕ) (fun x => f x y)) (hleft : ∀ y x, x < A₀ → f x y = 0)
    (h₂ : ∀ t, ContDiff ℝ (l+1:ℕ) (fun y => iteratedDeriv (k+1) (fun x => f x y) t))
    (hbot : ∀ x y, y < C₀ → f x y = 0) (hd : Continuous (uncurry (tensorTaylorMixedDerivative k l f))) :
    L (tensorTaylorWindow x χ y ψ f hf) =
      ∫ t in A..B, ∫ s in C..D, tensorTaylorMixedDerivative k l f t s • L (tensorTaylorTest k l x χ y ψ t s) := by
  let T := tensorTaylorTest k l x χ y ψ
  let d := tensorTaylorMixedDerivative k l f
  let F (t s : ℝ) := d t s • T t s
  have hF : Continuous (uncurry F) := hd.smul (continuous_tensorTest_parameters k l x χ y ψ)
  have hFt (t : ℝ) : Continuous (F t) := by
    change Continuous (fun s : ℝ => uncurry F (t,s))
    exact hF.comp ((continuous_const : Continuous (fun _ : ℝ => t)).prodMk continuous_id)
  have hJ : Continuous (fun t => ∫ s in C..D,F t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF C D
  have hW : tensorTaylorWindow x χ y ψ f hf = ∫ t in A..B,∫ s in C..D,F t s := by
    apply ContinuousMap.ext
    intro z
    let e : C(U × V,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ z
    change χ z.1*ψ z.2*f (x z.1) (y z.2) = e (∫ t in A..B,∫ s in C..D,F t s)
    rw [← e.intervalIntegral_comp_comm (hJ.intervalIntegrable A B)]
    have he (t : ℝ) : e (∫ s in C..D,F t s) = ∫ s in C..D,e (F t s) :=
      (e.intervalIntegral_comp_comm ((hFt t).intervalIntegrable C D)).symm
    simp_rw [he]
    rw [eq_integral_tensorTaylorKernel hk hl f hA hC h₁ hleft h₂ hbot (hx z.1) (hy z.2),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change (χ z.1*ψ z.2)*((truncatedTaylorKernel k (x z.1) t*truncatedTaylorKernel l (y z.2) s) • d t s) =
      d t s • ((χ z.1*truncatedTaylorKernel k (x z.1) t)*(ψ z.2*truncatedTaylorKernel l (y z.2) s))
    simp only [smul_eq_mul]
    ring
  rw [hW,← L.intervalIntegral_comp_comm (hJ.intervalIntegrable A B)]
  apply intervalIntegral.integral_congr
  intro t _
  change L (∫ s in C..D,F t s) = ∫ s in C..D,d t s • L (T t s)
  rw [← L.intervalIntegral_comp_comm ((hFt t).intervalIntegrable C D)]
  simp only [F,map_smul]
end
end H1.ShortC2
end
/- H1S1OrbitalPrefix -/
section
open Finset
namespace H1.ShortC2
private theorem sum_apply_prefix_difference {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (L : ℕ → V →+ E) (w : ℕ → V) (I : ℕ) :
    (∑ i ∈ range I, L i (w i)) = (∑ i ∈ range I, L i (w I)) +
      ∑ i ∈ range I, ∑ s ∈ range (i+1), L s (w i-w (i+1)) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [sum_range_succ (fun i => L i (w i)),ih,sum_range_succ (fun i => L i (w (I+1))),
      sum_range_succ (fun i => ∑ s ∈ range (i+1), L s (w i-w (i+1))),
      sum_range_succ (fun s => L s (w I-w (I+1)))]
    simp only [map_sub,sum_sub_distrib]
    abel
theorem orbitalProfile_rectangle_prefix_identity {V E : Type*} [AddCommGroup V] [AddCommGroup E]
    (L : ℕ → ℕ → V →+ E) (w : ℕ → ℕ → V) (I J : ℕ)
    (hI : ∀ j, w I j = 0) (hJ : ∀ i, w i J = 0) :
    (∑ i ∈ range I, ∑ j ∈ range J, L i j (w i j)) =
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ s ∈ range (i+1), ∑ t ∈ range (j+1),
        L s t ((w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))) := by
  have h₁ (j : ℕ) : (∑ i ∈ range I, L i j (w i j)) =
      ∑ i ∈ range I, ∑ s ∈ range (i+1), L s j (w i j-w (i+1) j) := by
    simpa only [hI,map_zero,sum_const_zero,zero_add] using
      sum_apply_prefix_difference (fun i => L i j) (fun i => w i j) I
  have h₂ (i s : ℕ) : (∑ j ∈ range J, L s j (w i j-w (i+1) j)) =
      ∑ j ∈ range J, ∑ t ∈ range (j+1), L s t ((w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))) := by
    simpa only [hJ,sub_self,map_zero,sum_const_zero,zero_add] using
      sum_apply_prefix_difference (L s) (fun j => w i j-w (i+1) j) J
  calc
    _ = ∑ j ∈ range J, ∑ i ∈ range I, L i j (w i j) := sum_comm
    _ = ∑ i ∈ range I, ∑ j ∈ range J, ∑ s ∈ range (i+1), L s j (w i j-w (i+1) j) := by
      simp_rw [h₁]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [h₂]
      exact sum_comm
end H1.ShortC2
end
/- H1S1TaylorPrefix -/
section
open Finset Function MeasureTheory Set Real
namespace H1.ShortC2
noncomputable section
def rectangleMixedDifference (d : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (d i j-d (i+1) j)-(d i (j+1)-d (i+1) (j+1))
private theorem sum_double_intervalIntegral_comm {ι : Type*} (Q : Finset ι)
    (F : ι → ℝ → ℝ → ℂ) (hF : ∀ q ∈ Q, Continuous (uncurry (F q))) (A B C D : ℝ) :
    (∑ q ∈ Q, ∫ t in A..B, ∫ s in C..D, F q t s) =
      ∫ t in A..B, ∫ s in C..D, ∑ q ∈ Q,F q t s := by
  have hOuter (q : ι) (hq : q ∈ Q) : Continuous (fun t => ∫ s in C..D,F q t s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (hF q hq) C D
  rw [← intervalIntegral.integral_finset_sum (fun q hq => (hOuter q hq).intervalIntegrable A B)]
  apply intervalIntegral.integral_congr
  intro t _
  exact (intervalIntegral.integral_finset_sum fun q hq => by
    have h : Continuous (fun s : ℝ => F q t s) := by
      change Continuous (fun s : ℝ => uncurry (F q) (t,s))
      exact (hF q hq).comp (continuous_const.prodMk continuous_id)
    exact h.intervalIntegrable C D).symm
theorem norm_sum_scalar_rectangle_le_of_prefix {ι : Type*} (Q : Finset ι) (I J : ℕ)
    (d : ι → ℕ → ℕ → ℝ) (G : ι → ℕ → ℕ → ℂ)
    (hd₁ : ∀ q ∈ Q, ∀ j, d q I j = 0) (hd₂ : ∀ q ∈ Q, ∀ i, d q i J = 0)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
    (hD : ∀ q ∈ Q, ∀ i ∈ range I, ∀ j ∈ range J, |rectangleMixedDifference (d q) i j| ≤ w i j)
    {K : ℝ} (hG : ∀ i ∈ range I, ∀ j ∈ range J,
      (∑ q ∈ Q, ‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l‖) ≤ K) :
    ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, d q i j • G q i j‖ ≤
      (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K := by
  have hEq (q : ι) (hq : q ∈ Q) :
      (∑ i ∈ range I, ∑ j ∈ range J, d q i j • G q i j) =
        ∑ i ∈ range I, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
          (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) := by
    let L (i j : ℕ) : ℝ →+ ℂ :=
      { toFun := fun c => c • G q i j
        map_zero' := zero_smul _ _
        map_add' := fun x y => add_smul x y _ }
    have he := orbitalProfile_rectangle_prefix_identity L (d q) I J (hd₁ q hq) (hd₂ q hq)
    simpa only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk,rectangleMixedDifference,Finset.smul_sum] using he
  have hOrd : (∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
      (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l)) =
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ q ∈ Q, rectangleMixedDifference (d q) i j •
        (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) :=
    calc
      _ = ∑ i ∈ range I, ∑ q ∈ Q, ∑ j ∈ range J, rectangleMixedDifference (d q) i j •
          (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l) := sum_comm
      _ = _ := sum_congr rfl (fun _ _ => sum_comm)
  rw [sum_congr rfl hEq,hOrd]
  calc
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range J, w i j*K := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => (norm_sum_le _ _).trans
        (sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_))
      calc
        _ ≤ ∑ q ∈ Q, w i j*‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1), G q k l‖ := by
          apply sum_le_sum
          intro q hq
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hD q hq i hi j hj) (norm_nonneg _)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hG i hi j hj) (hw i hi j hj)
    _ = _ := by simp only [Finset.sum_mul]
theorem norm_sum_pairing_taylor_prefix_le {ι U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [CompactSpace U] [CompactSpace V] (Q : Finset ι) (I J : ℕ)
    {k l : ℕ} (hk : k ≠ 0) (hl : l ≠ 0) (x χ : C(U,ℝ)) (y ψ : C(V,ℝ))
    (f : ι → ℕ → ℕ → ℝ → ℝ → ℝ) (hf : ∀ q i j, Continuous (uncurry (f q i j)))
    (L : ι → ℕ → ℕ → C(U × V,ℝ) →L[ℝ] ℂ)
    {A B A₀ C D C₀ K : ℝ} (hAB : A ≤ B) (hCD : C ≤ D) (hA : A < A₀) (hC : C < C₀)
    (hx : ∀ u, x u ∈ Icc A B) (hy : ∀ v, y v ∈ Icc C D)
    (h₁ : ∀ q i j v, ContDiff ℝ (k+1:ℕ) (fun u => f q i j u v))
    (hleft : ∀ q i j v u, u < A₀ → f q i j u v = 0)
    (h₂ : ∀ q i j t, ContDiff ℝ (l+1:ℕ) (fun v => iteratedDeriv (k+1) (fun u => f q i j u v) t))
    (hbot : ∀ q i j u v, v < C₀ → f q i j u v = 0)
    (hd : ∀ q i j, Continuous (uncurry (tensorTaylorMixedDerivative k l (f q i j))))
    (h₀₁ : ∀ q j, f q I j = 0) (h₀₂ : ∀ q i, f q i J = 0)
    (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
    (hΔ : ∀ q ∈ Q, ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Icc A B, ∀ s ∈ Icc C D,
      |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative k l (f q i j) t s) i j| ≤ w i j)
    (hL : ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Icc A B, ∀ s ∈ Icc C D,
      (∑ q ∈ Q, ‖∑ r ∈ range (i+1), ∑ p ∈ range (j+1), L q r p (tensorTaylorTest k l x χ y ψ t s)‖) ≤ K) :
    ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J,
      L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j))‖ ≤
      (B-A)*(D-C)*((∑ i ∈ range I, ∑ j ∈ range J, w i j)*K) := by
  let T := tensorTaylorTest k l x χ y ψ
  let d (q : ι) (i j : ℕ) := tensorTaylorMixedDerivative k l (f q i j)
  let F (q : ι) (i j : ℕ) (t s : ℝ) := d q i j t s • L q i j (T t s)
  have hF (q : ι) (i j : ℕ) : Continuous (uncurry (F q i j)) :=
    (hd q i j).smul ((L q i j).continuous.comp (continuous_tensorTest_parameters k l x χ y ψ))
  have hEq (q : ι) (i j : ℕ) : L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j)) =
      ∫ t in A..B, ∫ s in C..D, F q i j t s :=
    tensorTaylorWindow_pairing_integral hk hl x χ y ψ (f q i j) (hf q i j)
      (L q i j) hA hC hx hy (h₁ q i j) (hleft q i j) (h₂ q i j) (hbot q i j) (hd q i j)
  have hz (t s : ℝ) : tensorTaylorMixedDerivative k l 0 t s = 0 := by
    simp only [tensorTaylorMixedDerivative,Pi.zero_apply,iteratedDeriv_const,ite_self]
  have hD₁ (t s : ℝ) (q : ι) (j : ℕ) : d q I j t s = 0 := by
    change tensorTaylorMixedDerivative k l (f q I j) t s = 0
    rw [h₀₁]
    exact hz t s
  have hD₂ (t s : ℝ) (q : ι) (i : ℕ) : d q i J t s = 0 := by
    change tensorTaylorMixedDerivative k l (f q i J) t s = 0
    rw [h₀₂]
    exact hz t s
  have hRep : (∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J,
      L q i j (tensorTaylorWindow x χ y ψ (f q i j) (hf q i j))) =
      ∫ t in A..B, ∫ s in C..D, ∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, F q i j t s := by
    simp only [hEq]
    have hJ (q : ι) (i : ℕ) := sum_double_intervalIntegral_comm (range J) (F q i)
      (fun j _ => hF q i j) A B C D
    simp only [hJ]
    have hFc (q : ι) (i : ℕ) : Continuous (fun p : ℝ × ℝ => ∑ j ∈ range J,F q i j p.1 p.2) :=
      continuous_finset_sum _ fun j _ => hF q i j
    have hI (q : ι) := sum_double_intervalIntegral_comm (range I) (fun i t s => ∑ j ∈ range J,F q i j t s)
      (fun i _ => hFc q i) A B C D
    simp only [hI]
    exact sum_double_intervalIntegral_comm Q (fun q t s => ∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
      (fun q _ => continuous_finset_sum _ fun i _ => hFc q i) A B C D
  have hPt (t : ℝ) (ht : t ∈ Icc A B) (s : ℝ) (hs : s ∈ Icc C D) :
      ‖∑ q ∈ Q, ∑ i ∈ range I, ∑ j ∈ range J, F q i j t s‖ ≤
        (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K := by
    exact norm_sum_scalar_rectangle_le_of_prefix Q I J (fun q i j => d q i j t s)
      (fun q i j => L q i j (T t s)) (fun q _ j => hD₁ t s q j) (fun q _ i => hD₂ t s q i)
      w hw (fun q hq i hi j hj => hΔ q hq i hi j hj t ht s hs) (fun i hi j hj => hL i hi j hj t ht s hs)
  rw [hRep]
  let H := (∑ i ∈ range I, ∑ j ∈ range J, w i j)*K
  have hIn (t : ℝ) (ht : t ∈ Icc A B) :
      ‖∫ s in C..D,∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s‖ ≤ H*(D-C) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := C) (b := D) (C := H)
      (f := fun s => ∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
      (fun s hs => hPt t ht s (Ioc_subset_Icc_self (uIoc_of_le hCD ▸ hs)))
    rwa [abs_of_nonneg (sub_nonneg.mpr hCD)] at hh
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := H*(D-C))
    (f := fun t => ∫ s in C..D,∑ q ∈ Q,∑ i ∈ range I,∑ j ∈ range J,F q i j t s)
    (fun t ht => hIn t (Ioc_subset_Icc_self (uIoc_of_le hAB ▸ ht)))
  rw [abs_of_nonneg (sub_nonneg.mpr hAB)] at hh
  exact hh.trans_eq (by dsimp only [H]; ring)
end
end H1.ShortC2
end
/- H1S1OrbitalPairing -/
section
open Function MeasureTheory Real Set
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
variable {A Z : Type*} [MeasurableSpace A] [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
private theorem integrable_profile_weight {μ : Measure A} {p : A → Z} (hp : Measurable p)
    {g : A → ℂ} (hg : Integrable g μ) (f : C(Z,ℝ)) : Integrable (fun z => f (p z) • g z) μ := by
  refine ((hg.norm).const_mul ‖f‖).mono' ?_ ?_
  · exact ((f.continuous.measurable.comp hp).aestronglyMeasurable.smul hg.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun z => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
def profileIntegralCLM (μ : Measure A) (p : A → Z) (hp : Measurable p) (g : A → ℂ) (hg : Integrable g μ) :
    C(Z,ℝ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ z, f (p z) • g z ∂μ
      map_add' := fun f h => by
        simp only [ContinuousMap.add_apply,add_smul]
        exact integral_add (integrable_profile_weight hp hg f) (integrable_profile_weight hp hg h)
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_smul,integral_smul,RingHom.id_apply] }
    (∫ z, ‖g z‖ ∂μ) (fun f => by
      calc
        _ ≤ ∫ z, ‖f (p z) • g z‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, ‖f‖*‖g z‖ ∂μ := integral_mono (integrable_profile_weight hp hg f).norm
          (hg.norm.const_mul ‖f‖) (fun z => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
        _ = _ := by rw [integral_const_mul,mul_comm])
section Orbital
variable {a b : ℝ}
def clampOrbitalHeight (hab : a ≤ b) (u : ℝ) : Icc a b :=
  ⟨max a (min b u),le_max_left _ _,max_le hab (min_le_left _ _)⟩
private theorem continuous_clampOrbitalHeight (hab : a ≤ b) : Continuous (clampOrbitalHeight hab) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
theorem clampOrbitalHeight_of_mem (hab : a ≤ b) {u : ℝ} (hu : u ∈ Icc a b) :
    (clampOrbitalHeight hab u : ℝ) = u := by
  change max a (min b u) = u
  rw [min_eq_right hu.2,max_eq_right hu.1]
def orbitalHeightBox (n m a b : ℝ) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ Icc (-sqrt (m*b/(n*a))) (sqrt (m*b/(n*a)))
private theorem orbital_support_bound {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (ha : 0 < a) {u ξ : ℝ} (hu : u ∈ Icc a b)
    (hv : gramSecondHeight (m*u/n) (c*u/n) ξ ∈ Icc a b) : (u,ξ) ∈ orbitalHeightBox n m a b := by
  let d := ξ^2+(c*u/n)^2
  have hu₀ : 0 < u := ha.trans_le hu.1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (div_pos (mul_pos hc hu₀) hn))
  have h := (le_div_iff₀ hd).1 (show a ≤ (m*u/n)/d from hv.1)
  have hd' : ξ^2 ≤ d := le_add_of_nonneg_right (sq_nonneg _)
  have hξ : ξ^2 ≤ m*b/(n*a) := by
    rw [← div_div]
    apply (le_div_iff₀ ha).2
    rw [mul_comm (ξ^2) a]
    exact ((mul_le_mul_of_nonneg_left hd' ha.le).trans h).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hm.le) hn.le)
  have hR := sqrt_le_sqrt hξ
  rw [sqrt_sq_eq_abs] at hR
  exact ⟨hu,abs_le.1 hR⟩
private theorem orbitalDensity_continuousOn {n m c : ℝ} (hn : 0 < n) (hc : 0 < c)
    (ε₁ ε₂ : ℝ) {w : ℝ → ℝ → ℂ} (hw : Continuous (uncurry w)) :
    ContinuousOn (uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ w)) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  let S := Ioi (0:ℝ) ×ˢ (univ : Set ℝ)
  let D (x : ℝ × ℝ) := x.2^2+(c*x.1/n)^2
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hD₀ (x : ℝ × ℝ) (hx : x ∈ S) : D x ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos
      (div_pos (mul_pos hc (show 0 < x.1 from hx.1)) hn))).ne'
  have hq (k : ℝ) : ContinuousOn (fun x : ℝ × ℝ => k/D x) S := continuous_const.continuousOn.div hD.continuousOn hD₀
  have hHeight : ContinuousOn (fun x : ℝ × ℝ => (m*x.1/n)/D x) S :=
    ((continuous_fst.const_mul m).div_const n).continuousOn.div hD.continuousOn hD₀
  have hPhase : ContinuousOn (fun x : ℝ × ℝ => gramUnfoldedPhase n m c ε₁ ε₂ x.1 x.2) S :=
    (continuous_snd.div_const c).continuousOn.mul (continuous_const.continuousOn.add (hq _))
  have hChar : Continuous gramFourierCharacter := by unfold gramFourierCharacter; fun_prop
  have hFac : ContinuousOn (fun x : ℝ × ℝ => n/(x.1^2*sqrt (n*m))) S := by
    by_cases h : sqrt (n*m) = 0
    · simp only [h,mul_zero,div_zero,continuousOn_const]
    exact continuous_const.continuousOn.div ((continuous_fst.pow 2).mul_const _).continuousOn
      (fun x hx => mul_ne_zero (pow_ne_zero _ (show 0 < x.1 from hx.1).ne') h)
  exact hFac.smul ((hw.comp_continuousOn (continuous_fst.continuousOn.prodMk hHeight)).mul (hChar.comp_continuousOn hPhase))
theorem exists_orbitalProfilePairing {n m c : ℝ} (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (ha : 0 < a) (hab : a ≤ b) (ε₁ ε₂ : ℝ)
    (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχs : ∀ u ∉ Icc a b, χ u = 0) (hψs : ∀ u ∉ Icc a b, ψ u = 0) :
    letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
    ∃ L : C(Icc a b × Icc a b,ℝ) →L[ℝ] ℂ,
      ∀ f : C(Icc a b × Icc a b,ℝ),
      L f = ∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand n m c ε₁ ε₂
        (fun u v => ((χ u*ψ v*f (clampOrbitalHeight hab u,clampOrbitalHeight hab v):ℝ):ℂ)) u ξ := by
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  let R := sqrt (m*b/(n*a))
  let D := orbitalHeightBox n m a b
  let v (z : ℝ × ℝ) := gramSecondHeight (m*z.1/n) (c*z.1/n) z.2
  let q (z : ℝ × ℝ) := (clampOrbitalHeight hab z.1,clampOrbitalHeight hab (v z))
  have hvm : Measurable v := by unfold v gramSecondHeight; fun_prop
  have hq : Measurable q := ((continuous_clampOrbitalHeight hab).measurable.comp measurable_fst).prodMk
    ((continuous_clampOrbitalHeight hab).measurable.comp hvm)
  let k := uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ (fun u v => ((χ u*ψ v:ℝ):ℂ)))
  have hW : Continuous (uncurry (fun u v => ((χ u*ψ v:ℝ):ℂ))) := by unfold uncurry; fun_prop
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have hkC : ContinuousOn k D := (orbitalDensity_continuousOn hn hc ε₁ ε₂ hW).mono
    (fun _ hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩)
  have hkp : IntegrableOn k D := hkC.integrableOn_compact hD
  refine ⟨profileIntegralCLM (volume.restrict D) q hq k hkp,?_⟩
  intro f
  let W (u v : ℝ) := ((χ u*ψ v*f (clampOrbitalHeight hab u,clampOrbitalHeight hab v):ℝ):ℂ)
  let G := uncurry (gramUnfoldedIntegrand n m c ε₁ ε₂ W)
  have hE (z : ℝ × ℝ) : f (q z) • k z = G z := by
    simp only [q,k,G,W,uncurry,gramUnfoldedIntegrand,v,Complex.real_smul,Complex.ofReal_mul]
    ring
  change (∫ z in D, f (q z) • k z) = ∫ u in Ioi (0:ℝ), ∫ ξ,G (u,ξ)
  simp_rw [hE]
  have hG : IntegrableOn G D := by
    have hi : Integrable (fun z => f (q z) • k z) (volume.restrict D) :=
      integrable_profile_weight (p := q) hq hkp f
    simp only [hE] at hi
    exact hi
  have hvProd : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ ℝ
  change (∫ z in Icc a b ×ˢ Icc (-R) R,G z) = _
  rw [hvProd,setIntegral_prod _ (hvProd ▸ hG)]
  have hSupport (u ξ : ℝ) (hnz : G (u,ξ) ≠ 0) : (u,ξ) ∈ D := by
    have hu : u ∈ Icc a b := by
      by_contra h
      apply hnz
      simp only [G,W,uncurry,gramUnfoldedIntegrand,hχs _ h,zero_mul,Complex.ofReal_zero,smul_zero]
    have hv : v (u,ξ) ∈ Icc a b := by
      by_contra h
      apply hnz
      simp only [G,W,uncurry,gramUnfoldedIntegrand,show gramSecondHeight (m*u/n) (c*u/n) ξ = v (u,ξ) from rfl,
        hψs _ h,mul_zero,zero_mul,Complex.ofReal_zero,smul_zero]
    exact orbital_support_bound hn hm hc ha hu hv
  calc
    _ = ∫ u in Icc a b, ∫ ξ,G (u,ξ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      change _ = ∫ ξ,G (u,ξ)
      conv_rhs => rw [← setIntegral_univ]
      exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) (fun ξ hξ =>
        not_ne_iff.1 (fun hz => hξ.2 (hSupport u ξ hz).2))).symm
    _ = _ := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hu => ha.trans_le hu.1) (fun u hu => by
        have he (ξ : ℝ) : G (u,ξ) = 0 := not_ne_iff.1 (fun hz => hu.2 (hSupport u ξ hz).1)
        simp only [he,integral_zero])).symm
end Orbital
end
end H1.ShortC2
end
section

open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

noncomputable def arithmeticIntervalMass (P Y : ℝ) (Q : Finset ℕ) (A : ℤ) (I : ℕ) : ℝ :=
  let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
    ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
     (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
  let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
   (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
  let G(c:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):ℂ:=
   let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
   w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
    let r:=z^2+(w*x/N)^2
    (N/(x^2*sqrt (N*M))) • ((f (Y*x)/sqrt Y:ℝ)*(g (Y*(M*x/N/r))/sqrt Y:ℝ)*
     Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
  let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
   let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
    let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
    ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
      ∑ c∈(Finset.Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y ρ ρ‖
  M P Y Q A I

noncomputable def normalizedCuspTaylor (x t : ℝ) : ℝ :=
  let h(x t:ℝ):ℝ:=smoothTransition (2048*x-1)*smoothTransition (2-x/24)*max (x-t) 0^5/120
  h x t

private theorem normalizedCuspTaylor_eq (x t : ℝ) :
    normalizedCuspTaylor x t = swappedSliceCutoff x*truncatedTaylorKernel 5 x t := by
  unfold normalizedCuspTaylor swappedSliceCutoff truncatedTaylorKernel
  norm_num [Nat.factorial] <;> ring

private theorem same_cusp_taylor_orbital (c : ℕ) (j n : ℤ) (Y : ℝ) (f g : ℝ → ℝ) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let G(c:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
      let r:=z^2+(w*x/N)^2
      (N/(x^2*sqrt (N*M))) • ((f (Y*x)/sqrt Y:ℝ)*(g (Y*(M*x/N/r))/sqrt Y:ℝ)*
       Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    G c j n Y f g = signedSameCuspOrbitalTerm j n
      (fun x => ((f (Y*x)/sqrt Y:ℝ):ℂ)) (fun x => ((g (Y*x)/sqrt Y:ℝ):ℂ)) c := by
  intro k G
  by_cases hc : c = 0
  · simp [G,k,hc,signedSameCuspOrbitalTerm]
  have hc' := Nat.pos_of_ne_zero hc
  simp only [G,k,dif_pos hc',signedSameCuspOrbitalTerm,dif_neg hc,completeKloosterman,
    reciprocalPhase,twoCuspRadialIntegrand,gramUnfoldedIntegrand,gramSecondHeight,
    gramFourierCharacter,gramUnfoldedPhase,Complex.conj_ofReal,Complex.ofReal_mul] <;> rfl

private theorem arithmeticReference_eq (x : ℝ) :
    x*smoothTransition (x-2)*smoothTransition (3-x)/
      (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t)) = swappedSliceReference.toFun x := by
  change _ = x*(smoothTransition ((x-2)/1)*smoothTransition (1-(x-2)/1)/
    ((∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))*1))
  rw [div_one,mul_one,show (1:ℝ)-(x-2) = 3-x by ring]
  ring

private theorem reference_orbital (c : ℕ) (j n : ℤ) (Y : ℝ) (hY : 0 < Y) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
      let r:=z^2+(w*x/N)^2
      (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
       Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    G c j n Y = signedSameCuspOrbitalTerm j n
      (fun x => ((swappedSliceReference.dilate hY).toFun x:ℂ))
      (fun x => ((swappedSliceReference.dilate hY).toFun x:ℂ)) c := by
  intro k ρ G
  have hρ (x : ℝ) : ρ x = swappedSliceReference.toFun x := arithmeticReference_eq x
  have hρ' (x : ℝ) : ρ (Y*x)/sqrt Y = (swappedSliceReference.dilate hY).toFun x := by
    rw [hρ,RealRadialTest.dilate_apply]
  by_cases hc : c = 0
  · simp [G,k,hc,signedSameCuspOrbitalTerm]
  have hc' := Nat.pos_of_ne_zero hc
  simp only [G,k,dif_pos hc',signedSameCuspOrbitalTerm,dif_neg hc,completeKloosterman,
    reciprocalPhase,twoCuspRadialIntegrand,gramUnfoldedIntegrand,gramSecondHeight,gramFourierCharacter,
    gramUnfoldedPhase,hρ',Complex.conj_ofReal,Complex.ofReal_mul] <;> rfl

private theorem gram_cap (P Y : ℝ) :
    ⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊ = intervalGramModulusLimit (1/4096) 64 P Y := by
  unfold intervalGramModulusLimit
  congr 1
  rw [show 2*(64:ℝ)/(1/4096) = 524288 by norm_num]
  ring


end
/- H1S1SwappedTaylorBudget -/
section
open Finset Function MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
def signedSameCuspOrbitalProfile (j n : ℤ) (c : ℕ) (W : ℝ → ℝ → ℝ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  exact (c:ℝ)⁻¹ • (completeKloosterman c j n *
    ∫ u in Ioi (0:ℝ), ∫ ξ,
      gramUnfoldedIntegrand N M c (-(n:ℝ)/N) (-(j:ℝ)/M) (fun u v => (W u v:ℂ)) u ξ)
theorem signedSameCuspOrbitalProfile_prod (j n : ℤ) (c : ℕ) (f g : ℝ → ℝ) :
    signedSameCuspOrbitalProfile j n c (fun u v => f u*g v) =
      signedSameCuspOrbitalTerm j n (fun u => (f u:ℂ)) (fun v => (g v:ℂ)) c := by
  by_cases h : c = 0
  · simp only [signedSameCuspOrbitalProfile,signedSameCuspOrbitalTerm,dif_pos h]
  · simp only [signedSameCuspOrbitalProfile,signedSameCuspOrbitalTerm,dif_neg h,twoCuspRadialIntegrand,
      Complex.conj_ofReal,Complex.ofReal_mul]
private theorem exists_signedSameCuspOrbitalCLM {lo hi : ℝ} (hlo : 0 < lo) (hlohi : lo ≤ hi)
    (j n : ℤ) (hj : j ≠ 0) (hn : n ≠ 0) (q K : ℕ)
    (χ ψ : ℝ → ℝ) (hχ : Continuous χ) (hψ : Continuous ψ)
    (hχs : ∀ u ∉ Icc lo hi, χ u = 0) (hψs : ∀ u ∉ Icc lo hi, ψ u = 0) :
    let S := Icc lo hi
    letI : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
    ∃ L : C(S × S,ℝ) →L[ℝ] ℂ,
      ∀ W : C(S × S,ℝ), L W = ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        signedSameCuspOrbitalProfile j n c (fun u v => χ u*ψ v*W (clampOrbitalHeight hlohi u,clampOrbitalHeight hlohi v)) := by
  dsimp only
  let S := Icc lo hi
  letI : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let C := (Finset.Icc 1 K).filter (fun c => q ∣ c)
  have hc (c : C) : 0 < c.val := zero_lt_one.trans_le (mem_Icc.1 (mem_filter.1 c.property).1).1
  letI (c : C) : NeZero c.val := ⟨(hc c).ne'⟩
  have hN : 0 < (n.natAbs:ℝ) := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hM : 0 < (j.natAbs:ℝ) := Nat.cast_pos.2 (Int.natAbs_pos.2 hj)
  have hEach (c : C) := exists_orbitalProfilePairing hN hM (Nat.cast_pos.2 (hc c)) hlo hlohi
    (-(n:ℝ)/n.natAbs) (-(j:ℝ)/j.natAbs) χ ψ hχ hψ hχs hψs
  choose O hO using hEach
  let w (c : C) : ℂ := ((c.val:ℝ)⁻¹:ℝ) • completeKloosterman c.val j n
  refine ⟨∑ c ∈ C.attach, w c • O c,?_⟩
  intro G
  rw [ContinuousLinearMap.sum_apply,← sum_attach C]
  apply sum_congr rfl
  intro c _
  rw [ContinuousLinearMap.smul_apply,hO c G,signedSameCuspOrbitalProfile,dif_neg (hc c).ne']
  simp only [w,smul_mul_assoc,smul_eq_mul]
section
theorem norm_swapped_radial_slice_le (hTaylor : SameCuspTaylorFacts) :
    ∃ C ≥ 0, ∀ {P L Y Y₀ Z E F : ℝ} (hP : 0 < P) (hPL : P ≤ L) (hY : 1 ≤ Y) (hYY₀ : Y ≤ Y₀)
      (hZ : 1 ≤ Z) (hZY : Z ≤ Y₀) (hE : 0 ≤ E) (hF : 0 ≤ F)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (hLevels : ∀ q : Q, L ≤ (q.val:ℝ)) (hQ : (Q.card:ℝ) ≤ 2*L)
      (a₁ a₂ : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hIS : ∀ i ∈ range I, ((a₁+(i:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
      (hJS : ∀ j ∈ range J, ((a₂+(j:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
      (hME : ∀ i ∈ range I, arithmeticIntervalMass P Z Q a₁ (i+1) ≤ E)
      (hMF : ∀ j ∈ range J, arithmeticIntervalMass P Z Q a₂ (j+1) ≤ F)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y ≤ K)
      (f : Q → ℕ → ℕ → ℝ → ℝ → ℝ) (hf : ∀ q i j, Continuous (uncurry (f q i j)))
      (h₁ : ∀ q i j v, ContDiff ℝ (6:ℕ) (fun u => f q i j u v))
      (hleft : ∀ q i j v u, u < (1/4096:ℝ) → f q i j u v = 0)
      (h₂ : ∀ q i j t, ContDiff ℝ (6:ℕ) (fun v => iteratedDeriv 6 (fun u => f q i j u v) t))
      (hbot : ∀ q i j u v, v < (1/4096:ℝ) → f q i j u v = 0)
      (hd : ∀ q i j, Continuous (uncurry (tensorTaylorMixedDerivative 5 5 (f q i j))))
      (hEnd₁ : ∀ q j, f q I j = 0) (hEnd₂ : ∀ q i, f q i J = 0)
      (w : ℕ → ℕ → ℝ) (hw : ∀ i ∈ range I, ∀ j ∈ range J, 0 ≤ w i j)
      (hΔ : ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, ∀ t ∈ Icc (0:ℝ) 64, ∀ s ∈ Icc (0:ℝ) 64,
        |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative 5 5 (f q i j) t s) i j| ≤ w i j),
      ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
          signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c
            (fun u v => (swappedSliceCutoff (Y*u)/sqrt Y)*(swappedSliceCutoff (Y*v)/sqrt Y)*f q i j (Y*u) (Y*v))‖ ≤
      C*(∑ i ∈ range I, ∑ j ∈ range J, w i j)*(1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) := by
  obtain ⟨D,hD,hSpec⟩ := hTaylor.estimate
  let a : ℝ := 1/4096
  let b : ℝ := 64
  let α : ℝ := 0
  let β : ℝ := 64
  let χ := swappedSliceCutoff
  let ψ := swappedSliceCutoff
  let A₀ := log (1/2048:ℝ)
  let B₀ := log (48:ℝ)
  have ha : 0 < a := by norm_num [a]
  have hab : a < b := by norm_num [a,b]
  have hα : α < a := ha
  have hβ : b ≤ β := le_rfl
  have hχ : ContDiff ℝ (4:ℕ) χ := swappedSliceCutoff_smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hψ : ContDiff ℝ (4:ℕ) ψ := hχ
  have hχs (u : ℝ) (hu : u ∉ Icc (exp A₀) (exp B₀)) : χ u = 0 := by
    apply swappedSliceCutoff_zero
    simpa only [A₀,B₀,exp_log (by norm_num : (0:ℝ)<1/2048),exp_log (by norm_num : (0:ℝ)<48)] using hu
  have hψs (u : ℝ) (hu : u ∉ Icc (exp A₀) (exp B₀)) : ψ u = 0 := hχs u hu
  have hLower : a ≤ exp A₀ := by dsimp only [A₀]; rw [exp_log (by norm_num : (0:ℝ)<1/2048)]; norm_num [a]
  have hUpper : exp B₀ ≤ b := by dsimp only [B₀]; rw [exp_log (by norm_num : (0:ℝ)<48)]; norm_num [b]
  refine ⟨(β-α)^2*D,by positivity,?_⟩
  intro P L Y Y₀ Z E F hP hPL hY hYY₀ hZ hZY hE hF Q hq hLevels hQ a₁ a₂ I J hI hJ
    hIS hJS hME hMF K hK f hf h₁ hleft h₂ hbot hd hEnd₁ hEnd₂ w hw hΔ
  let Yp := zero_lt_one.trans_le hY
  let lo := a/Y
  let hi := b/Y
  have hlo : 0 < lo := div_pos ha Yp
  have hlohi : lo ≤ hi := div_le_div_of_nonneg_right hab.le Yp.le
  let S := Icc lo hi
  letI : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let x : C(S,ℝ) := ⟨fun u => Y*(u:ℝ),continuous_subtype_val.const_mul Y⟩
  let χ' (u : ℝ) := χ (Y*u)/sqrt Y
  let ψ' (u : ℝ) := ψ (Y*u)/sqrt Y
  have hχ' : Continuous χ' := (hχ.continuous.comp (continuous_id.const_mul Y)).div_const _
  have hψ' : Continuous ψ' := (hψ.continuous.comp (continuous_id.const_mul Y)).div_const _
  have hWindow (u : ℝ) (hu : u ∉ S) : Y*u ∉ Icc (exp A₀) (exp B₀) := by
    intro h
    exact hu ⟨(div_le_iff₀ Yp).2 (by rw [mul_comm]; exact hLower.trans h.1),
      (le_div_iff₀ Yp).2 (by rw [mul_comm]; exact h.2.trans hUpper)⟩
  have hχ's (u : ℝ) (hu : u ∉ S) : χ' u = 0 := by
    change χ (Y*u)/sqrt Y = 0
    rw [hχs _ (hWindow u hu),zero_div]
  have hψ's (u : ℝ) (hu : u ∉ S) : ψ' u = 0 := by
    change ψ (Y*u)/sqrt Y = 0
    rw [hψs _ (hWindow u hu),zero_div]
  have hx (u : S) : x u ∈ Icc α β := by
    have hu : (u:ℝ) ∈ Icc (a/Y) (b/Y) := u.property
    change α ≤ Y*(u:ℝ) ∧ Y*(u:ℝ) ≤ β
    rw [mul_comm]
    exact ⟨hα.le.trans ((div_le_iff₀ Yp).1 hu.1),((le_div_iff₀ Yp).1 hu.2).trans hβ⟩
  have hn (i : ℕ) (hi : i ∈ range I) : a₁+(i:ℤ) ≠ 0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hIS i hi).1))
  have hm (j : ℕ) (hj : j ∈ range J) : a₂+(j:ℤ) ≠ 0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hJS j hj).1))
  have hCLM (q : Q) (i : range I) (j : range J) := exists_signedSameCuspOrbitalCLM hlo hlohi
    (a₁+i.val) (a₂+j.val) (hn i.val i.property) (hm j.val j.property) q.val K χ' ψ' hχ' hψ' hχ's hψ's
  choose H hH using hCLM
  let G (q : Q) (i j : ℕ) : C(S × S,ℝ) →L[ℝ] ℂ :=
    if hi : i ∈ range I then if hj : j ∈ range J then H q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  let O (q : Q) (i j : ℕ) (v : ℝ → ℝ → ℝ) := ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
    signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c v
  have hEval (q : Q) (i j : ℕ) (hi : i ∈ range I) (hj : j ∈ range J)
      (d : C(S × S,ℝ)) (v : ℝ → ℝ → ℝ) (he : ∀ u v', d (u,v') = v u v') :
      G q i j d = O q i j (fun u v' => χ' u*ψ' v'*v u v') := by
    dsimp only [G]
    rw [dif_pos hi,dif_pos hj,hH]
    have hw (u v' : ℝ) : χ' u*ψ' v'*d (clampOrbitalHeight hlohi u,clampOrbitalHeight hlohi v') =
        χ' u*ψ' v'*v u v' := by
      by_cases hu : u ∈ S
      · by_cases hv : v' ∈ S
        · rw [he,clampOrbitalHeight_of_mem hlohi hu,clampOrbitalHeight_of_mem hlohi hv]
        · simp only [hψ's _ hv,mul_zero,zero_mul]
      · simp only [hχ's _ hu,zero_mul]
    simp only [O,hw]
  let U := D*(1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F))
  have hTest (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
      (t : ℝ) (ht : t ∈ Icc α β) (s : ℝ) (hs : s ∈ Icc α β) :
      (∑ q ∈ Q.attach, ‖∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
        G q k l (tensorTaylorTest 5 5 x 1 x 1 t s)‖) ≤ U := by
    have hTerm (q : Q) (r l : ℕ) (hr : r ∈ range (i+1)) (hl : l ∈ range (j+1)) :
        G q r l (tensorTaylorTest 5 5 x 1 x 1 t s) =
          ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
            signedSameCuspOrbitalTerm (a₁+r) (a₂+l)
              (fun u => ((normalizedCuspTaylor (Y*u) t/sqrt Y:ℝ):ℂ))
              (fun v => ((normalizedCuspTaylor (Y*v) s/sqrt Y:ℝ):ℂ)) c := by
      have hr' := mem_range.2 (lt_of_lt_of_le (mem_range.1 hr) (mem_range.1 hi))
      have hl' := mem_range.2 (lt_of_lt_of_le (mem_range.1 hl) (mem_range.1 hj))
      rw [hEval q r l hr' hl' _ (fun u v => truncatedTaylorKernel 5 (Y*u) t*truncatedTaylorKernel 5 (Y*v) s) (by
        intro u v
        change 1*truncatedTaylorKernel 5 (Y*u) t*(1*truncatedTaylorKernel 5 (Y*v) s) = _
        simp only [one_mul])]
      apply sum_congr rfl
      intro c _
      rw [← signedSameCuspOrbitalProfile_prod]
      congr 1
      funext u v
      simp only [normalizedCuspTaylor_eq,χ',ψ',χ,ψ]
      ring
    have he (q : Q) := sum_congr rfl (fun r hr => sum_congr rfl (fun l hl => hTerm q r l hr hl))
    simp_rw [he]
    have h := hSpec P L Y Y₀ Z E F Q a₁ a₂ (i+1) (j+1) K hP hPL hY hYY₀ hZ hZY hE hF
      (fun q hq => hLevels ⟨q,hq⟩) hQ
      ((Nat.cast_le.mpr (mem_range.mp hi)).trans hI) ((Nat.cast_le.mpr (mem_range.mp hj)).trans hJ)
      (fun r hr => hIS r (range_mono (mem_range.mp hi) hr)) (fun l hl => hJS l (range_mono (mem_range.mp hj) hl))
      (hME i hi) (hMF j hj) (by
        change ⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊ ≤ K
        rw [gram_cap]
        exact hK) t s ht hs
    let term (c : ℕ) (j n : ℤ) : ℂ :=
      let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
        ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
         (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
      let G(c:ℕ)(j n:ℤ)(Y:ℝ)(f g:ℝ→ℝ):ℂ:=
       let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
       w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
        let r:=z^2+(w*x/N)^2
        (N/(x^2*sqrt (N*M))) • ((f (Y*x)/sqrt Y:ℝ)*(g (Y*(M*x/N/r))/sqrt Y:ℝ)*
         Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
      G c j n Y (fun x => normalizedCuspTaylor x t) (fun x => normalizedCuspTaylor x s)
    have eqOrb (c : ℕ) (j n : ℤ) : term c j n = signedSameCuspOrbitalTerm j n
        (fun x => ((normalizedCuspTaylor (Y*x) t/sqrt Y:ℝ):ℂ))
        (fun x => ((normalizedCuspTaylor (Y*x) s/sqrt Y:ℝ):ℂ)) c :=
      same_cusp_taylor_orbital c j n Y (fun u => normalizedCuspTaylor u t) (fun v => normalizedCuspTaylor v s)
    change (∑ q∈Q, ‖∑ r∈range (i+1),∑ l∈range (j+1),
      ∑ c∈(Finset.Icc 1 K).filter (fun c=>q∣c), term c (a₁+r) (a₂+l)‖) ≤ U at h
    simp_rw [eqOrb] at h
    simpa only [U,← Finset.sum_attach Q] using h
  have hEq (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) :
      G q i j (tensorTaylorWindow x 1 x 1 (f q i j) (hf q i j)) = O q i j
        (fun u v => χ' u*ψ' v*f q i j (Y*u) (Y*v)) := by
    refine hEval q i j hi hj _ (fun u v => f q i j (Y*u) (Y*v)) ?_
    intro u v
    change (1:ℝ)*1*f q i j (Y*u) (Y*v) = _
    simp only [one_mul]
  have hαβ : α ≤ β := hα.le.trans (hab.le.trans hβ)
  have hTaylor := norm_sum_pairing_taylor_prefix_le Q.attach I J (show 5 ≠ 0 by decide) (show 5 ≠ 0 by decide)
    x 1 x 1 f hf G hαβ hαβ hα hα hx hx h₁ hleft h₂ hbot hd hEnd₁ hEnd₂ w hw
    (fun q _ i hi j hj t ht s hs => hΔ q i hi j hj t ht s hs) hTest
  have hMain := sum_congr (s₁ := Q.attach) rfl (fun q _ => sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => hEq q i hi j hj)))
  rw [hMain] at hTaylor
  exact hTaylor.trans_eq (by dsimp only [U]; ring)
end
end
end H1.ShortC2
end
/- H1S1SwappedFrequencyWeights -/
section
open Finset Real Set
namespace H1.ShortC2
noncomputable section
def frequencyPrefixWeight (P : ℝ) (I i : ℕ) : ℝ := if i+1 < I then P⁻¹ else 1
theorem frequencyPrefixWeight_nonneg {P : ℝ} (hP : 0 < P) (I i : ℕ) : 0 ≤ frequencyPrefixWeight P I i := by
  unfold frequencyPrefixWeight
  split <;> positivity
theorem sum_frequencyPrefixWeight_le {P : ℝ} (hP : 0 < P) {I : ℕ} (hI : (I:ℝ) ≤ 2*P) :
    (∑ i ∈ range I,frequencyPrefixWeight P I i) ≤ 3 := by
  cases I with
  | zero => simp
  | succ I =>
    rw [sum_range_succ]
    have hEnd : frequencyPrefixWeight P (I+1) I = 1 := if_neg (lt_irrefl _)
    have hPre (i : ℕ) (hi : i ∈ range I) : frequencyPrefixWeight P (I+1) i = P⁻¹ :=
      if_pos (Nat.succ_lt_succ (mem_range.1 hi))
    rw [hEnd,sum_congr rfl hPre,sum_const,card_range,nsmul_eq_mul]
    have hI' : (I:ℝ) ≤ 2*P := by
      have h : (I:ℝ) ≤ (I.succ:ℝ) := Nat.cast_le.2 (Nat.le_succ _)
      exact h.trans hI
    have hh := mul_le_mul_of_nonneg_right hI' (inv_nonneg.2 hP.le)
    rw [mul_assoc 2,mul_inv_cancel₀ hP.ne',mul_one] at hh
    linarith only [hh]
def sampledFrequencyRectangle (P : ℝ) (A B : ℤ) (I J : ℕ) (f : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  if i < I ∧ j < J then f (((A:ℝ)+i)/P) (((B:ℝ)+j)/P) else 0
theorem sampled_frequency_mixedDifference_le {P M : ℝ} (hP : 0 < P) (hM : 0 ≤ M)
    (A B : ℤ) (I J : ℕ)
    (hI : ∀ i ∈ range I, ((A:ℝ)+i)/P ∈ Icc (1:ℝ) 2)
    (hJ : ∀ j ∈ range J, ((B:ℝ)+j)/P ∈ Icc (1:ℝ) 2)
    (f f₁ f₂ f₁₂ : ℝ → ℝ → ℝ)
    (h₁ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => f t y) (f₁ x y) x)
    (h₂ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f x) (f₂ x y) y)
    (h₁₂ : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f₁ x) (f₁₂ x y) y)
    (hc₁ : ∀ y ∈ Icc (1:ℝ) 2, ContinuousOn (fun x => f₁ x y) (Icc (1:ℝ) 2))
    (hc₁₂ : ∀ x ∈ Icc (1:ℝ) 2, ContinuousOn (f₁₂ x) (Icc (1:ℝ) 2))
    (hv : ∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2,
      |f x y| ≤ M ∧ |f₁ x y| ≤ M ∧ |f₂ x y| ≤ M ∧ |f₁₂ x y| ≤ M) :
    ∀ i ∈ range I, ∀ j ∈ range J,
      |rectangleMixedDifference (sampledFrequencyRectangle P A B I J f) i j| ≤
        M*frequencyPrefixWeight P I i*frequencyPrefixWeight P J j := by
  let x (i : ℕ) := ((A:ℝ)+i)/P
  let y (j : ℕ) := ((B:ℝ)+j)/P
  have hxstep (i : ℕ) : x (i+1)-x i = P⁻¹ := by dsimp only [x]; push_cast; ring
  have hystep (j : ℕ) : y (j+1)-y j = P⁻¹ := by dsimp only [y]; push_cast; ring
  have hPos : 0 ≤ P⁻¹ := inv_nonneg.2 hP.le
  intro i hi j hj
  have hx := hI i hi
  have hy := hJ j hj
  have hX : x i ≤ x (i+1) := sub_nonneg.1 (by rw [hxstep i]; exact hPos)
  have hY : y j ≤ y (j+1) := sub_nonneg.1 (by rw [hystep j]; exact hPos)
  by_cases hi' : i+1 < I
  · have hx' := hI (i+1) (mem_range.2 hi')
    by_cases hj' : j+1 < J
    · have hy' := hJ (j+1) (mem_range.2 hj')
      have hIx : Icc (x i) (x (i+1)) ⊆ Icc (1:ℝ) 2 := Icc_subset_Icc hx.1 hx'.2
      have hJy : Icc (y j) (y (j+1)) ⊆ Icc (1:ℝ) 2 := Icc_subset_Icc hy.1 hy'.2
      have h := norm_rectangular_difference_le f f₁ f₁₂ hX hY
        (fun y hy x hx => h₁ x (hIx hx) y (hJy hy)) (fun y hy => (hc₁ y (hJy hy)).mono hIx)
        (fun x hx y hy => h₁₂ x (hIx hx) y (hJy hy)) (fun x hx => (hc₁₂ x (hIx hx)).mono hJy)
        (fun x hx y hy => by simpa only [Real.norm_eq_abs] using (hv x (hIx hx) y (hJy hy)).2.2.2)
      simp only [rectangleMixedDifference,sampledFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,if_true,frequencyPrefixWeight]
      change |(f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1)))| ≤ _
      rw [show (f (x i) (y j)-f (x (i+1)) (y j))-(f (x i) (y (j+1))-f (x (i+1)) (y (j+1))) =
        (f (x (i+1)) (y (j+1))-f (x i) (y (j+1)))-(f (x (i+1)) (y j)-f (x i) (y j)) by ring]
      rw [Real.norm_eq_abs,hxstep,hystep] at h
      exact h.trans_eq (by ring)
    · have h := (convex_Icc (1:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (h₁ u hu (y j) hy).differentiableAt)
        (fun u hu => by rw [(h₁ u hu (y j) hy).deriv,Real.norm_eq_abs]; exact (hv u hu (y j) hy).2.1)
        hx hx'
      simp only [rectangleMixedDifference,sampledFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,and_false,if_true,if_false,sub_self,sub_zero,frequencyPrefixWeight,mul_one]
      change |f (x i) (y j)-f (x (i+1)) (y j)| ≤ _
      rw [abs_sub_comm]
      change ‖f (x (i+1)) (y j)-f (x i) (y j)‖ ≤ M*‖x (i+1)-x i‖ at h
      simpa only [Real.norm_eq_abs,hxstep,abs_of_nonneg hPos] using h
  · by_cases hj' : j+1 < J
    · have hy' := hJ (j+1) (mem_range.2 hj')
      have h := (convex_Icc (1:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => (h₂ (x i) hx v hv).differentiableAt)
        (fun v hv' => by rw [(h₂ (x i) hx v hv').deriv,Real.norm_eq_abs]; exact (hv (x i) hx v hv').2.2.1)
        hy hy'
      simp only [rectangleMixedDifference,sampledFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,false_and,if_true,if_false,sub_zero,frequencyPrefixWeight,mul_one]
      change |f (x i) (y j)-f (x i) (y (j+1))| ≤ _
      rw [abs_sub_comm]
      change ‖f (x i) (y (j+1))-f (x i) (y j)‖ ≤ M*‖y (j+1)-y j‖ at h
      simpa only [Real.norm_eq_abs,hystep,abs_of_nonneg hPos] using h
    · simp only [rectangleMixedDifference,sampledFrequencyRectangle,mem_range.1 hi,mem_range.1 hj,hi',hj',
        and_self,and_false,false_and,if_true,if_false,sub_self,sub_zero,frequencyPrefixWeight,mul_one]
      exact (hv (x i) hx (y j) hy).1
theorem sum_frequencyPrefixWeight_rectangle_le {P M : ℝ} (hP : 0 < P) (hM : 0 ≤ M)
    {I J : ℕ} (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P) :
    (∑ i ∈ range I,∑ j ∈ range J, M*frequencyPrefixWeight P I i*frequencyPrefixWeight P J j) ≤ 9*M := by
  simp only [← mul_sum,← sum_mul]
  have hI' := sum_frequencyPrefixWeight_le hP hI
  have hJ' := sum_frequencyPrefixWeight_le hP hJ
  calc
    _ ≤ (M*3)*3 := mul_le_mul (mul_le_mul_of_nonneg_left hI' hM) hJ'
      (sum_nonneg (fun _ _ => frequencyPrefixWeight_nonneg hP _ _)) (by positivity)
    _ = _ := by ring
end
end H1.ShortC2
end
/- H1S1SwappedTaylorDerivatives -/
section
open Function Set
namespace H1.ShortC2
noncomputable section
theorem contDiffOn_first_height_derivatives {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {f : H → ℝ → ℝ → ℝ} (k d : ℕ)
    (hf : ContDiffOn ℝ (k+d:ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ)) :
    ContDiffOn ℝ (d:ℕ) (fun p : H × ℝ × ℝ => iteratedDeriv k (fun x => f p.1 x p.2.2) p.2.1)
      (U ×ˢ univ) := by
  let V := U ×ˢ (univ : Set ℝ)
  let F (q : H × ℝ) (x : ℝ) := f q.1 x q.2
  let P (q : (H × ℝ) × ℝ) : H × ℝ × ℝ := (q.1.1,q.2,q.1.2)
  have hP : ContDiff ℝ (k+d:ℕ) P := by dsimp only [P]; fun_prop
  have hF : ContDiffOn ℝ (k+d:ℕ) (uncurry F) (V ×ˢ univ) :=
    hf.comp hP.contDiffOn (fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  have hD := contDiffOn_iteratedDeriv_family (hU.prod isOpen_univ) k d hF
  let inv (p : H × ℝ × ℝ) : (H × ℝ) × ℝ := ((p.1,p.2.2),p.2.1)
  have hInv : ContDiff ℝ (d:ℕ) inv := by dsimp only [inv]; fun_prop
  exact hD.comp hInv.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
theorem contDiffOn_tensorTaylorMixedDerivative_family {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {U : Set H} (hU : IsOpen U) {f : H → ℝ → ℝ → ℝ} (k l d : ℕ)
    (hf : ContDiffOn ℝ ((k+1)+(l+1+d):ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ)) :
    ContDiffOn ℝ (d:ℕ) (fun p : H × ℝ × ℝ => tensorTaylorMixedDerivative k l (f p.1) p.2.1 p.2.2)
      (U ×ˢ univ) := by
  have h₁ : ContDiffOn ℝ (l+1+d:ℕ) (fun p : H × ℝ × ℝ =>
      iteratedDeriv (k+1) (fun x => f p.1 x p.2.2) p.2.1) (U ×ˢ univ) :=
    contDiffOn_first_height_derivatives (f := f) hU (k+1) (l+1+d) hf
  let V := U ×ˢ (univ : Set ℝ)
  let F (q : H × ℝ) (y : ℝ) := iteratedDeriv (k+1) (fun x => f q.1 x y) q.2
  let P (q : (H × ℝ) × ℝ) : H × ℝ × ℝ := (q.1.1,q.1.2,q.2)
  have hP : ContDiff ℝ (l+1+d:ℕ) P := by dsimp only [P]; fun_prop
  have hF : ContDiffOn ℝ (l+1+d:ℕ) (uncurry F) (V ×ˢ univ) :=
    h₁.comp hP.contDiffOn (fun _ hz => ⟨hz.1.1,mem_univ _⟩)
  have hD := contDiffOn_iteratedDeriv_family (hU.prod isOpen_univ) (l+1) d hF
  let inv (p : H × ℝ × ℝ) : (H × ℝ) × ℝ := ((p.1,p.2.1),p.2.2)
  have hInv : ContDiff ℝ (d:ℕ) inv := by dsimp only [inv]; fun_prop
  have hCompose := hD.comp (hInv.contDiffOn (s := U ×ˢ univ))
    (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  exact hCompose
private theorem contDiffOn_directional_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {k : ℕ} (hf : ContDiffOn ℝ (k+1:ℕ) f U) (v : E) :
    ContDiffOn ℝ (k:ℕ) (fun z => fderiv ℝ f z v) U :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (by rw [Nat.cast_add,Nat.cast_one]))
theorem exists_frequency_derivative_bounds {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set (H × ℝ × ℝ)} (hU : IsOpen U) {D : Set H} (hD : IsCompact D)
    (hSub : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H → ℝ → ℝ → ℝ) (hf : ContDiffOn ℝ (2:ℕ) (fun p : H × ℝ × ℝ => f p.1 p.2.1 p.2.2) U) :
    ∃ M ≥ 0, ∃ f₁ f₂ f₁₂ : H → ℝ → ℝ → ℝ, ∀ p ∈ D,
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (fun t => f p t y) (f₁ p x y) x) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f p x) (f₂ p x y) y) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2, HasDerivAt (f₁ p x) (f₁₂ p x y) y) ∧
      (∀ y ∈ Icc (1:ℝ) 2, ContinuousOn (fun x => f₁ p x y) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ContinuousOn (f₁₂ p x) (Icc (1:ℝ) 2)) ∧
      (∀ x ∈ Icc (1:ℝ) 2, ∀ y ∈ Icc (1:ℝ) 2,
        |f p x y| ≤ M ∧ |f₁ p x y| ≤ M ∧ |f₂ p x y| ≤ M ∧ |f₁₂ p x y| ≤ M) := by
  let v₁ : H × ℝ × ℝ := (0,1,0)
  let v₂ : H × ℝ × ℝ := (0,0,1)
  let F (p : H × ℝ × ℝ) := f p.1 p.2.1 p.2.2
  let F₁ (p : H × ℝ × ℝ) := fderiv ℝ F p v₁
  let F₂ (p : H × ℝ × ℝ) := fderiv ℝ F p v₂
  let F₁₂ (p : H × ℝ × ℝ) := fderiv ℝ F₁ p v₂
  have hF₁ : ContDiffOn ℝ (1:ℕ) F₁ U := contDiffOn_directional_derivative hU (k := 1) hf v₁
  have hF₂ : ContDiffOn ℝ (1:ℕ) F₂ U := contDiffOn_directional_derivative hU (k := 1) hf v₂
  have hF₁₂ : ContDiffOn ℝ (0:ℕ) F₁₂ U := contDiffOn_directional_derivative hU (k := 0) hF₁ v₂
  let S := D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2)
  have hS : IsCompact S := hD.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSub)
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn (hF₁.continuousOn.mono hSub)
  obtain ⟨M₂,hM₂⟩ := hS.exists_bound_of_continuousOn (hF₂.continuousOn.mono hSub)
  obtain ⟨M₁₂,hM₁₂⟩ := hS.exists_bound_of_continuousOn (hF₁₂.continuousOn.mono hSub)
  let M := max 0 (max (max M₀ M₁) (max M₂ M₁₂))
  refine ⟨M,le_max_left _ _,fun p x y => F₁ (p,x,y),fun p x y => F₂ (p,x,y),fun p x y => F₁₂ (p,x,y),?_⟩
  intro p hp
  have hMem (x y : ℝ) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2) : (p,x,y) ∈ U := hSub ⟨hp,hx,hy⟩
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,t,y)) v₁ x := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₁] using ((L.hasFDerivAt (x := x)).add_const (p,0,y)).hasDerivAt
  have hr (x y : ℝ) : HasDerivAt (fun t : ℝ => (p,x,t)) v₂ y := by
    let L := (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero,v₂] using ((L.hasFDerivAt (x := y)).add_const (p,x,0)).hasDerivAt
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt x (hl x y)
  · intro x hx y hy
    exact ((hf.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro x hx y hy
    exact ((hF₁.differentiableOn (by norm_num) (p,x,y) (hMem x y hx hy)).differentiableAt
      (hU.mem_nhds (hMem x y hx hy))).hasFDerivAt.comp_hasDerivAt y (hr x y)
  · intro y hy
    exact hF₁.continuousOn.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx => hMem x y hx hy)
  · intro x hx
    exact hF₁₂.continuousOn.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy => hMem x y hx hy)
  · intro x hx y hy
    have hs : (p,x,y) ∈ S := ⟨hp,hx,hy⟩
    have hb₀ : M₀ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₁ : M₁ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hb₂ : M₂ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hb₁₂ : M₁₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨(Real.norm_eq_abs _ ▸ hM₀ _ hs).trans hb₀,(Real.norm_eq_abs _ ▸ hM₁ _ hs).trans hb₁,
      (Real.norm_eq_abs _ ▸ hM₂ _ hs).trans hb₂,(Real.norm_eq_abs _ ▸ hM₁₂ _ hs).trans hb₁₂⟩
end
end H1.ShortC2
end
/- H1S1SwappedSmoothSlice -/
section
open Finset Function Real Set
open H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
private theorem continuous_height_section {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {G : H × ℝ × ℝ → ℝ} (hG : ContinuousOn G (U ×ˢ univ))
    {p : H} (hp : p ∈ U) :
    Continuous (fun uv : ℝ × ℝ => G (p,uv)) := by
  let F (uv : ℝ × ℝ) := (p,uv)
  have hF : Continuous F := continuous_const.prodMk continuous_id
  have hMaps : MapsTo F Set.univ (U ×ˢ univ) := fun _ _ => ⟨hp,mem_univ _⟩
  have h : ContinuousOn (G ∘ F) Set.univ := hG.comp hF.continuousOn hMaps
  exact continuousOn_univ.mp h
private theorem contDiff_height_section {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {G : H × ℝ × ℝ → ℝ} {n : ℕ}
    (hG : ContDiffOn ℝ (n:ℕ) G (U ×ˢ univ))
    {p : H} (hp : p ∈ U) {F : ℝ → ℝ × ℝ} (hF : ContDiff ℝ (n:ℕ) F) :
    ContDiff ℝ (n:ℕ) (fun v : ℝ => G (p,F v)) := by
  let S (v : ℝ) := (p,F v)
  have hS : ContDiff ℝ (n:ℕ) S := contDiff_const.prodMk hF
  have hMaps : MapsTo S Set.univ (U ×ˢ univ) := fun _ _ => ⟨hp,mem_univ _⟩
  have h : ContDiffOn ℝ (n:ℕ) (G ∘ S) Set.univ := hG.comp hS.contDiffOn hMaps
  exact contDiffOn_univ.mp h
private theorem tensorTaylorMixedDerivative_zero (t s : ℝ) :
    tensorTaylorMixedDerivative 5 5 0 t s = 0 := by
  simp only [tensorTaylorMixedDerivative,Pi.zero_apply,iteratedDeriv_const,ite_self]
section
theorem norm_swapped_smooth_radial_slice_le (hTaylor : SameCuspTaylorFacts) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {D : Set H} (hD : IsCompact D) {U : Set (H × ℝ × ℝ)} (hU : IsOpen U)
    (hDU : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H × ℝ × ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ (14:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ))
    (hLeft : ∀ p ∈ U, ∀ v u, u < (1/4096:ℝ) → f p u v = 0) (hBot : ∀ p ∈ U, ∀ u v, v < (1/4096:ℝ) → f p u v = 0) :
    ∃ C ≥ 0, ∀ {P L Y Y₀ Z E F : ℝ} (hP : 0 < P) (hPL : P ≤ L) (hY : 1 ≤ Y) (hYY₀ : Y ≤ Y₀)
      (hZ : 1 ≤ Z) (hZY : Z ≤ Y₀) (hE : 0 ≤ E) (hF : 0 ≤ F)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (hLevels : ∀ q : Q, L ≤ (q.val:ℝ)) (hQ : (Q.card:ℝ) ≤ 2*L)
      (a₁ a₂ : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hIS : ∀ i ∈ range I, (a₁:ℝ)+i ∈ Icc P (2*P))
      (hJS : ∀ j ∈ range J, (a₂:ℝ)+j ∈ Icc P (2*P))
      (hME : ∀ i ∈ range I, arithmeticIntervalMass P Z Q a₁ (i+1) ≤ E)
      (hMF : ∀ j ∈ range J, arithmeticIntervalMass P Z Q a₂ (j+1) ≤ F)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y ≤ K) (z : Q → H) (hz : ∀ q, z q ∈ D),
      ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
          signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c
            (fun u v => (swappedSliceCutoff (Y*u)/sqrt Y)*(swappedSliceCutoff (Y*v)/sqrt Y)*f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v))‖ ≤
      C*(1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) := by
  obtain ⟨C,hC,hSlice⟩ := (norm_swapped_radial_slice_le (hTaylor := hTaylor))
  let a : ℝ := 1/4096
  let α : ℝ := 0
  let β : ℝ := 64
  let g (p : (H × ℝ × ℝ) × ℝ × ℝ) := f p.1 p.2.1 p.2.2
  let d (p : (H × ℝ × ℝ) × ℝ × ℝ) := tensorTaylorMixedDerivative 5 5 (f p.1) p.2.1 p.2.2
  have hd : ContDiffOn ℝ (2:ℕ) d (U ×ˢ univ) := contDiffOn_tensorTaylorMixedDerivative_family hU 5 5 2 hf
  let reorder (p : (H × ℝ × ℝ) × ℝ × ℝ) : (H × ℝ × ℝ) × ℝ × ℝ := ((p.1.1,p.2.1,p.2.2),p.1.2.1,p.1.2.2)
  let U' := reorder ⁻¹' (U ×ˢ (univ : Set (ℝ × ℝ)))
  have hReorder : ContDiff ℝ (2:ℕ) reorder := by dsimp only [reorder]; fun_prop
  have hU' : IsOpen U' := (hU.prod isOpen_univ).preimage hReorder.continuous
  let D' := D ×ˢ (Icc α β ×ˢ Icc α β)
  have hD' : IsCompact D' := hD.prod (isCompact_Icc.prod isCompact_Icc)
  let k (p : H × ℝ × ℝ) (x y : ℝ) : ℝ := d ((p.1,x,y),p.2.1,p.2.2)
  have hk : ContDiffOn ℝ (2:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => k p.1 p.2.1 p.2.2) U' :=
    hd.comp hReorder.contDiffOn (fun _ hp => hp)
  have hDU' : D' ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U' :=
    fun p hp => ⟨hDU ⟨hp.1.1,hp.2.1,hp.2.2⟩,mem_univ _⟩
  obtain ⟨M,hM,k₁,k₂,k₁₂,hkData⟩ := exists_frequency_derivative_bounds hU' hD' hDU' k hk
  let dg (p : (H × ℝ × ℝ) × ℝ × ℝ) := iteratedDeriv 6 (fun u => f p.1 u p.2.2) p.2.1
  have hDer : ContDiffOn ℝ (6:ℕ) dg (U ×ˢ univ) :=
    contDiffOn_first_height_derivatives hU 6 6 (hf.of_le (by norm_num))
  have hg₆ : ContDiffOn ℝ (6:ℕ) g (U ×ˢ univ) := hf.of_le (by norm_num)
  refine ⟨C*(9*M),by positivity,?_⟩
  intro P L Y Y₀ Z E F hP hPL hY hYY₀ hZ hZY hE hF Q hq hLevels hQ a₁ a₂ I J hI hJ
    hIS hJS hME hMF K hK z hz
  let x (i : ℕ) := ((a₁:ℝ)+i)/P
  let y (j : ℕ) := ((a₂:ℝ)+j)/P
  have hX (i : ℕ) (hi : i ∈ range I) : x i ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP).2 (hIS i hi).1,(div_le_iff₀ hP).2 (hIS i hi).2⟩
  have hY' (j : ℕ) (hj : j ∈ range J) : y j ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP).2 (hJS j hj).1,(div_le_iff₀ hP).2 (hJS j hj).2⟩
  have hNatAbs (A : ℤ) (i : ℕ) (hI : (A:ℝ)+i ∈ Icc P (2*P)) : ((A+(i:ℤ)).natAbs:ℝ) ∈ Icc P (2*P) := by
    have hp : 0 ≤ A+(i:ℤ) := by exact_mod_cast hP.le.trans hI.1
    have he : ((A+(i:ℤ)).natAbs:ℝ) = (A:ℝ)+i := by
      have he := congrArg (fun n : ℤ => (n:ℝ)) (Int.natAbs_of_nonneg hp)
      simpa only [Int.cast_natCast,Int.cast_add] using he
    rwa [he]
  let FBox (q : Q) (i j : ℕ) : ℝ → ℝ → ℝ := if i < I ∧ j < J then f (z q,x i,y j) else 0
  have hValue (q : Q) (i j : ℕ) (h : i < I ∧ j < J) : FBox q i j = f (z q,x i,y j) := if_pos h
  have hNone (q : Q) (i j : ℕ) (h : ¬ (i < I ∧ j < J)) : FBox q i j = 0 := if_neg h
  have hMemb (q : Q) (i j : ℕ) (h : i < I ∧ j < J) : (z q,x i,y j) ∈ U :=
    hDU ⟨hz q,hX i (mem_range.2 h.1),hY' j (mem_range.2 h.2)⟩
  have hCont (q : Q) (i j : ℕ) : Continuous (uncurry (FBox q i j)) := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      exact continuous_height_section (G := g) hg₆.continuousOn (hMemb q i j h)
    · rw [hNone q i j h]
      exact continuous_const
  have h₁ (q : Q) (i j : ℕ) (v : ℝ) : ContDiff ℝ (6:ℕ) (fun u => FBox q i j u v) := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      exact contDiff_height_section hg₆ (hMemb q i j h)
        (F := fun u : ℝ => (u,v)) (contDiff_id.prodMk contDiff_const)
    · rw [hNone q i j h]
      exact contDiff_const
  have h₂ (q : Q) (i j : ℕ) (t : ℝ) : ContDiff ℝ (6:ℕ) (fun v => iteratedDeriv 6 (fun u => FBox q i j u v) t) := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      change ContDiff ℝ (6:ℕ) (fun v : ℝ => dg ((z q,x i,y j),t,v))
      exact contDiff_height_section hDer (hMemb q i j h)
        (F := fun v : ℝ => (t,v)) (contDiff_const.prodMk contDiff_id)
    · simp only [FBox,h,if_false,Pi.zero_apply,iteratedDeriv_const,ite_self]
      exact contDiff_const
  have hDC (q : Q) (i j : ℕ) : Continuous (uncurry (tensorTaylorMixedDerivative 5 5 (FBox q i j))) := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      exact continuous_height_section (G := d) hd.continuousOn (hMemb q i j h)
    · rw [hNone q i j h]
      change Continuous (fun p : ℝ × ℝ => tensorTaylorMixedDerivative 5 5 0 p.1 p.2)
      simp only [tensorTaylorMixedDerivative_zero]
      exact continuous_const
  have hEnd₁ (q : Q) (j : ℕ) : FBox q I j = 0 := if_neg (fun h => (lt_irrefl I) h.1)
  have hEnd₂ (q : Q) (i : ℕ) : FBox q i J = 0 := if_neg (fun h => (lt_irrefl J) h.2)
  have hLeft' (q : Q) (i j : ℕ) (v u : ℝ) (hu : u < a) : FBox q i j u v = 0 := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      exact hLeft _ (hMemb q i j h) v u hu
    · simp [FBox,h]
  have hBot' (q : Q) (i j : ℕ) (u v : ℝ) (hv : v < a) : FBox q i j u v = 0 := by
    by_cases h : i < I ∧ j < J
    · rw [hValue q i j h]
      exact hBot _ (hMemb q i j h) u v hv
    · simp [FBox,h]
  let w (i j : ℕ) := M*frequencyPrefixWeight P I i*frequencyPrefixWeight P J j
  have hw (i : ℕ) (_ : i ∈ range I) (j : ℕ) (_ : j ∈ range J) : 0 ≤ w i j :=
    mul_nonneg (mul_nonneg hM (frequencyPrefixWeight_nonneg hP _ _)) (frequencyPrefixWeight_nonneg hP _ _)
  have hΔ (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (t : ℝ) (ht : t ∈ Icc α β)
      (s : ℝ) (hs : s ∈ Icc α β) :
      |rectangleMixedDifference (fun i j => tensorTaylorMixedDerivative 5 5 (FBox q i j) t s) i j| ≤ w i j := by
    let p : H × ℝ × ℝ := (z q,t,s)
    obtain ⟨h₁,h₂,h₁₂,hc₁,hc₁₂,hv⟩ := hkData p ⟨hz q,ht,hs⟩
    have hRep (r l : ℕ) : tensorTaylorMixedDerivative 5 5 (FBox q r l) t s = sampledFrequencyRectangle P a₁ a₂ I J (k p) r l := by
      by_cases h : r < I ∧ l < J
      · rw [hValue q r l h]
        simp only [sampledFrequencyRectangle,h,if_true]
        rfl
      · rw [hNone q r l h,tensorTaylorMixedDerivative_zero]
        simp only [sampledFrequencyRectangle,h,if_false]
    simp_rw [hRep]
    exact sampled_frequency_mixedDifference_le hP hM a₁ a₂ I J hX hY' (k p) (k₁ p) (k₂ p) (k₁₂ p) h₁ h₂ h₁₂ hc₁ hc₁₂ hv i hi j hj
  have h := hSlice hP hPL hY hYY₀ hZ hZY hE hF Q hq hLevels hQ a₁ a₂ I J hI hJ
    (fun i hi => hNatAbs a₁ i (hIS i hi)) (fun j hj => hNatAbs a₂ j (hJS j hj)) hME hMF K hK
    FBox hCont h₁ hLeft' h₂ hBot' hDC hEnd₁ hEnd₂ w hw hΔ
  have he (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) : FBox q i j = f (z q,x i,y j) :=
    if_pos ⟨mem_range.1 hi,mem_range.1 hj⟩
  let orbital (i j c : ℕ) (G : ℝ → ℝ → ℝ) :=
    signedSameCuspOrbitalProfile (a₁+(i:ℤ)) (a₂+(j:ℤ)) c
      (fun u v => (swappedSliceCutoff (Y*u)/sqrt Y)*(swappedSliceCutoff (Y*v)/sqrt Y)*G (Y*u) (Y*v))
  have hEq :
      (∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c), orbital i j c (FBox q i j)) =
      ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c), orbital i j c (f (z q,x i,y j)) := by
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro c _
    exact congrArg (orbital i j c) (he q i hi j hj)
  change ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
      ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c), orbital i j c (FBox q i j)‖ ≤ _ at h
  rw [hEq] at h
  have hB₀ : 0 ≤ L*P+sqrt ((Y₀/Z)*E*F) := add_nonneg (mul_nonneg (hP.le.trans hPL) hP.le) (sqrt_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_frequencyPrefixWeight_rectangle_le hP hM hI hJ) hC) (sq_nonneg _)) hB₀)
end
end
end H1.ShortC2
end
/- H1S1ActualSwappedSliceEstimate -/
section
open Finset Function Set Real
open H1Spectrum
namespace H1.ShortC2
noncomputable section
section
theorem norm_swapped_profile_slice_le (hTaylor : SameCuspTaylorFacts) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ProperSpace H] {D : Set H} (hD : IsCompact D) {U : Set (H × ℝ × ℝ)} (hU : IsOpen U)
    (hDU : D ×ˢ (Icc (1:ℝ) 2 ×ˢ Icc (1:ℝ) 2) ⊆ U)
    (f : H × ℝ × ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiffOn ℝ (14:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => f p.1 p.2.1 p.2.2) (U ×ˢ univ)) :
    ∃ C ≥ 0, ∀ {P L Y Y₀ Z E F : ℝ} (hP : 0 < P) (hPL : P ≤ L) (hY : 1 ≤ Y) (hYY₀ : Y ≤ Y₀)
      (hZ : 1 ≤ Z) (hZY : Z ≤ Y₀) (hE : 0 ≤ E) (hF : 0 ≤ F)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (hLevels : ∀ q : Q, L ≤ (q.val:ℝ)) (hQ : (Q.card:ℝ) ≤ 2*L)
      (a₁ a₂ : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hIS : ∀ i ∈ range I, (a₁:ℝ)+i ∈ Icc P (2*P))
      (hJS : ∀ j ∈ range J, (a₂:ℝ)+j ∈ Icc P (2*P))
      (hME : ∀ i ∈ range I, arithmeticIntervalMass P Z Q a₁ (i+1) ≤ E)
      (hMF : ∀ j ∈ range J, arithmeticIntervalMass P Z Q a₂ (j+1) ≤ F)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y ≤ K) (z : Q → H) (hz : ∀ q, z q ∈ D),
      (∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, ∀ u v,
        f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) u v ≠ 0 →
          u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24) →
      ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
          signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c
            (fun u v => (1/Y)*f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v))‖ ≤
      C*(1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) := by
  let χ := swappedSliceCutoff
  let f₀ (p : H × ℝ × ℝ) (u v : ℝ) := χ u*χ v*f p u v
  have hχ : ContDiff ℝ (14:ℕ) χ := swappedSliceCutoff_smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hf₀ : ContDiffOn ℝ (14:ℕ) (fun p : (H × ℝ × ℝ) × ℝ × ℝ => f₀ p.1 p.2.1 p.2.2) (U ×ˢ Set.univ) :=
    (((hχ.comp (contDiff_fst.comp contDiff_snd)).mul (hχ.comp (contDiff_snd.comp contDiff_snd))).contDiffOn).mul hf
  have hLeft (p : H × ℝ × ℝ) (_ : p ∈ U) (v u : ℝ) (hu : u < (1/4096:ℝ)) : f₀ p u v = 0 := by
    have h : χ u = 0 := swappedSliceCutoff_zero (fun h => hu.not_ge ((by norm_num : (1/4096:ℝ) ≤ 1/2048).trans h.1))
    simp only [f₀,h,zero_mul]
  have hBot (p : H × ℝ × ℝ) (_ : p ∈ U) (u v : ℝ) (hv : v < (1/4096:ℝ)) : f₀ p u v = 0 := by
    have h : χ v = 0 := swappedSliceCutoff_zero (fun h => hv.not_ge ((by norm_num : (1/4096:ℝ) ≤ 1/2048).trans h.1))
    simp only [f₀,h,mul_zero,zero_mul]
  obtain ⟨C,hC,hSlice⟩ := (norm_swapped_smooth_radial_slice_le (hTaylor := hTaylor)) hD hU hDU f₀ hf₀ hLeft hBot
  refine ⟨C,hC,?_⟩
  intro P L Y Y₀ Z E F hP hPL hY hYY₀ hZ hZY hE hF Q hq hLevels hQ a₁ a₂ I J hI hJ hIS hJS hME hMF K hK z hz hS
  have h := hSlice hP hPL hY hYY₀ hZ hZY hE hF Q hq hLevels hQ a₁ a₂ I J hI hJ hIS hJS hME hMF K hK z hz
  have hPnt (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (u v : ℝ) :
      (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*f₀ (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v) =
      (1/Y)*f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v) := by
    by_cases h' : f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v) = 0
    · simp only [f₀,h',mul_zero]
    · obtain ⟨hu,hv⟩ := hS q i hi j hj _ _ h'
      simp only [f₀,show χ (Y*u) = 1 from swappedSliceCutoff_one hu,
        show χ (Y*v) = 1 from swappedSliceCutoff_one hv,one_mul]
      rw [← pow_two (1/sqrt Y),div_pow,one_pow,sq_sqrt (zero_le_one.trans hY)]
  let G (q : Q) (i j : ℕ) (u v : ℝ) :=
    (χ (Y*u)/sqrt Y)*(χ (Y*v)/sqrt Y)*f₀ (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v)
  let F (q : Q) (i j : ℕ) (u v : ℝ) :=
    (1/Y)*f (z q,((a₁:ℝ)+i)/P,((a₂:ℝ)+j)/P) (Y*u) (Y*v)
  let S (d : Q → ℕ → ℕ → ℝ → ℝ → ℝ) :=
    ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
      ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
        signedSameCuspOrbitalProfile (a₁+(i:ℤ)) (a₂+(j:ℤ)) c (d q i j)
  have hEq : S G = S F := by
    unfold S
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro c _
    exact congrArg (signedSameCuspOrbitalProfile (a₁+(i:ℤ)) (a₂+(j:ℤ)) c)
      (funext (fun u => funext (hPnt q i hi j hj u)))
  change ‖S G‖ ≤ _ at h
  change ‖S F‖ ≤ _
  rw [hEq] at h
  exact h
end
end
end H1.ShortC2
end
/- H1S1SwappedOrbitalLinearity -/
section
open Finset Function Real Set
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
theorem signedSameCuspOrbitalProfile_sum_smul {ι : Type*} (I : Finset ι) (w : ι → ℝ)
    (F : ι → ℝ → ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ i ∈ I, Continuous (uncurry (F i)))
    (hFs : ∀ i ∈ I, ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → F i u v = 0)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {c : ℕ} (hc : 0 < c) :
    signedSameCuspOrbitalProfile j n c (fun u v => ∑ i ∈ I,w i*F i u v) =
      ∑ i ∈ I,w i • signedSameCuspOrbitalProfile j n c (F i) := by
  let lo := a/2
  let hi := b+1
  have hlo : 0 < lo := half_pos ha
  have hab' : lo ≤ hi := by dsimp only [lo,hi]; linarith only [ha,hab]
  let S := Icc lo hi
  letI : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_Icc
  let χ (u : ℝ) := smoothTransition ((2/a)*u-1)*smoothTransition (b+1-u)
  have hχ : Continuous χ := smoothTransition.continuous.comp (((continuous_const.mul continuous_id).sub continuous_const)) |>.mul
    (smoothTransition.continuous.comp (continuous_const.sub continuous_id))
  have hχs (u : ℝ) (hu : u ∉ S) : χ u = 0 := by
    by_cases h : lo ≤ u
    · have hu' : hi < u := lt_of_not_ge (fun h' => hu ⟨h,h'⟩)
      have h' : b+1-u ≤ 0 := by dsimp only [hi] at hu'; linarith only [hu']
      simp only [χ,smoothTransition.zero_of_nonpos h',mul_zero]
    · have h₀ : u ≤ a/2 := (lt_of_not_ge h).le
      have h' : (2/a)*u-1 ≤ 0 := by
        rw [div_mul_eq_mul_div]
        exact sub_nonpos.2 ((div_le_one ha).2 (by linarith only [h₀]))
      simp only [χ,smoothTransition.zero_of_nonpos h',zero_mul]
  have hχ₁ (u : ℝ) (hu : u ∈ Icc a b) : χ u = 1 := by
    have h₀ : 1 ≤ (2/a)*u-1 := by
      rw [div_mul_eq_mul_div]
      have h := (le_div_iff₀ ha).2 (mul_le_mul_of_nonneg_left hu.1 (by norm_num : (0:ℝ) ≤ 2))
      linarith only [h]
    simp only [χ,smoothTransition.one_of_one_le h₀,smoothTransition.one_of_one_le (by linarith only [hu.2] : 1 ≤ b+1-u),one_mul]
  have hN : 0 < (n.natAbs:ℝ) := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hM : 0 < (j.natAbs:ℝ) := Nat.cast_pos.2 (Int.natAbs_pos.2 hj)
  have hN' : 0 < (c:ℝ) := Nat.cast_pos.2 hc
  obtain ⟨O,hO⟩ := exists_orbitalProfilePairing hN hM hN' hlo hab'
    (-(n:ℝ)/n.natAbs) (-(j:ℝ)/j.natAbs) χ χ hχ hχ hχs hχs
  letI : NeZero c := ⟨hc.ne'⟩
  let coeff := ((c:ℝ)⁻¹:ℝ) • completeKloosterman c j n
  let L : C(S × S,ℝ) →L[ℝ] ℂ := coeff • O
  let f (i : I) : C(S × S,ℝ) := ⟨fun p => F i p.1 p.2,
    (hF i i.property).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have hEval (g : C(S × S,ℝ)) (d : ℝ → ℝ → ℝ)
      (hd : ∀ u v, g (u,v) = d u v) (hds : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → d u v = 0) :
      L g = signedSameCuspOrbitalProfile j n c d := by
    have h (u v : ℝ) : χ u*χ v*g (clampOrbitalHeight hab' u,clampOrbitalHeight hab' v) = d u v := by
      by_cases hu : u ∈ S
      · by_cases hv : v ∈ S
        · rw [hd,clampOrbitalHeight_of_mem hab' hu,clampOrbitalHeight_of_mem hab' hv]
          by_cases hd' : (u,v) ∈ Icc a b ×ˢ Icc a b
          · rw [hχ₁ u hd'.1,hχ₁ v hd'.2,one_mul,one_mul]
          · rw [hds _ _ hd',mul_zero]
        · rw [hχs _ hv,mul_zero,zero_mul,hds]
          exact fun hb => hv ⟨(by dsimp only [lo]; linarith only [ha,hb.2.1]),
            hb.2.2.trans (by dsimp only [hi]; linarith)⟩
      · rw [hχs _ hu,zero_mul,zero_mul,hds]
        exact fun hb => hu ⟨(by dsimp only [lo]; linarith only [ha,hb.1.1]),
          hb.1.2.trans (by dsimp only [hi]; linarith)⟩
    change coeff • O g = _
    rw [hO g,signedSameCuspOrbitalProfile,dif_neg hc.ne']
    simp only [h,coeff,smul_mul_assoc,smul_eq_mul]
  have hEach (i : I) : L (f i) = signedSameCuspOrbitalProfile j n c (F i) :=
    hEval (f i) (F i) (fun _ _ => rfl) (hFs i i.property)
  have hSum : L (∑ i ∈ I.attach,w i.val • f i) =
      signedSameCuspOrbitalProfile j n c (fun u v => ∑ i ∈ I,w i*F i u v) := by
    refine hEval _ _ ?_ ?_
    · intro u v
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
      change (∑ i ∈ I.attach, w i.val*F i.val (u:ℝ) (v:ℝ)) = ∑ i ∈ I, w i*F i (u:ℝ) (v:ℝ)
      exact sum_attach I (fun i => w i*F i (u:ℝ) (v:ℝ))
    · intro u v h
      exact sum_eq_zero (fun i hi => by rw [hFs i hi u v h,mul_zero])
  rw [← hSum,map_sum]
  simp only [map_smul,hEach]
  exact sum_attach I (fun i => w i • signedSameCuspOrbitalProfile j n c (F i))
def signedSwappedOrbitalBoxSum (Q : Finset ℕ) (K : ℕ) (A B : ℤ) (I J : ℕ)
    (F : Q → ℕ → ℕ → ℝ → ℝ → ℝ) : ℂ :=
  ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
    signedSameCuspOrbitalProfile (A+i) (B+j) c (F q i j)
theorem signedSwappedOrbitalBoxSum_sum_smul {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (Q : Finset ℕ) (K : ℕ) (A B : ℤ) (I J : ℕ) (hI : ∀ i ∈ range I, A+(i:ℤ) ≠ 0)
    (hJ : ∀ j ∈ range J, B+(j:ℤ) ≠ 0) (F : ι → Q → ℕ → ℕ → ℝ → ℝ → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ s ∈ S, ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, Continuous (uncurry (F s q i j)))
    (hFs : ∀ s ∈ S, ∀ (q : Q), ∀ i ∈ range I, ∀ j ∈ range J, ∀ u v,
      (u,v) ∉ Icc a b ×ˢ Icc a b → F s q i j u v = 0) :
    signedSwappedOrbitalBoxSum Q K A B I J (fun q i j u v => ∑ s ∈ S,w s*F s q i j u v) =
      ∑ s ∈ S,w s • signedSwappedOrbitalBoxSum Q K A B I J (F s) := by
  let C (q : Q) := (Finset.Icc 1 K).filter (fun c : ℕ => q.val ∣ c)
  let STerm (s : ι) (q : Q) (i j c : ℕ) := w s • signedSameCuspOrbitalProfile (A+i) (B+j) c (F s q i j)
  have hEach (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (c : ℕ) (hc : c ∈ C q) :
      signedSameCuspOrbitalProfile (A+i) (B+j) c (fun u v => ∑ s ∈ S,w s*F s q i j u v) =
        ∑ s ∈ S,STerm s q i j c :=
    signedSameCuspOrbitalProfile_sum_smul S w (fun s => F s q i j) ha hab (fun s hs => hF s hs q i hi j hj)
      (fun s hs => hFs s hs q i hi j hj) (hI i hi) (hJ j hj)
      (zero_lt_one.trans_le (mem_Icc.1 (mem_filter.1 hc).1).1)
  unfold signedSwappedOrbitalBoxSum
  simp only [Finset.smul_sum]
  calc
    _ = ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ C q, ∑ s ∈ S,STerm s q i j c :=
      sum_congr rfl (fun q _ => sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => sum_congr rfl (hEach q i hi j hj))))
    _ = ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, ∑ s ∈ S, ∑ c ∈ C q,STerm s q i j c :=
      sum_congr rfl (fun q _ => sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_comm)))
    _ = ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ s ∈ S, ∑ j ∈ range J, ∑ c ∈ C q,STerm s q i j c :=
      sum_congr rfl (fun q _ => sum_congr rfl (fun i _ => sum_comm))
    _ = ∑ q ∈ Q.attach, ∑ s ∈ S, ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ C q,STerm s q i j c :=
      sum_congr rfl (fun q _ => sum_comm)
    _ = _ := sum_comm
end
end H1.ShortC2
end
/- H1S1SwappedSourceSupport -/
section
open Function MeasureTheory Real Set
namespace H1.ShortC2
noncomputable section
theorem forwardGramNear_zero_of_small_argument {W : ℝ → ℝ → ℝ} {a b z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hz : 0 ≤ z) (hza : z < a) (e₁ e₂ X : ℝ) :
    forwardGramNear W (a/b) (b/a) e₁ e₂ X z = 0 := by
  have hb := ha.trans_le hab
  have hRatio : a/b ≤ b/a := div_le_div₀ hb.le hab ha hab
  have hZ : z^2 < a^2 := (sq_lt_sq₀ hz ha.le).2 hza
  unfold forwardGramNear
  rw [← intervalIntegral.integral_zero (a := a/b) (b := b/a)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hRatio]
  intro w hw
  have hw₀ := (div_pos ha hb).trans_le hw.1
  have hF (r : ℝ) : orbitalForwardSource W w (z^2*(1-r^2)) = 0 := by
    have hp : z^2*(1-r^2) < a^2 := by
      nlinarith only [hZ,mul_nonneg (sq_nonneg z) (sq_nonneg r)]
    apply not_ne_iff.1
    intro hn
    exact hp.not_ge (orbitalForwardSource_support ha hab hWs hw₀ hn).2.1
  simp only [forwardCosineAbel_regular,hF,zero_mul,intervalIntegral.integral_zero,mul_zero]
theorem swappedGramSource_zero_of_large_ratio {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b ρ t κ x y : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) (hρ : 4/a < ρ) (hκ : κ ∈ Icc (1/2:ℝ) 1)
    (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2) (e₁ e₂ p : ℝ) :
    swappedGramSource W γ a b e₁ e₂ ρ t κ x y p = 0 := by
  have hρ₀ : 0 < ρ := (by positivity : 0 < 4/a).trans hρ
  apply not_ne_iff.1
  intro hn
  have hp := swappedGramSource_support hγs hκ hx hy hn
  have hp₀ := (by norm_num : (0:ℝ) < 1/16).trans_le hp.1
  have hz : sqrt p ≤ 4 := by simpa only [show (16:ℝ) = 4^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 4)] using sqrt_le_sqrt hp.2
  have harg : sqrt p/ρ < a := (div_lt_iff₀ hρ₀).2 (hz.trans_lt (by
    rw [mul_comm a ρ]
    exact (div_lt_iff₀ ha).1 hρ))
  apply hn
  rw [swappedGramSource,if_pos hp₀,forwardGramNormalized,if_pos hρ₀,
    forwardGramNear_zero_of_small_argument ha hab hWs (by positivity) harg,zero_mul,zero_div]
theorem swappedGramSource_mass_le_all_scales {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 (uncurry W)) (hγ : Continuous γ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) (e₁ e₂ : ℝ) :
    ∃ M ≥ 0, ∀ {ρ t κ x y : ℝ} (hρ : 0 ≤ ρ) (ht : t ∈ Icc (0:ℝ) 1)
      (hκ : κ ∈ Icc (1/2:ℝ) 1) (hx : x ∈ Icc (1:ℝ) 2) (hy : y ∈ Icc (1:ℝ) 2),
      (∫ p in (1/32:ℝ)..32, |swappedGramSource W γ a b e₁ e₂ ρ t κ x y p|) ≤ M := by
  obtain ⟨M,hM,hMass⟩ := swappedGramSource_mass_le hW hγ ha hab hWs e₁ e₂ (4/a)
  refine ⟨M,hM,?_⟩
  intro ρ t κ x y hρ ht hκ hx hy
  rcases le_or_gt ρ (4/a) with h | h
  · exact hMass ⟨hρ,h⟩ ht hκ hx hy
  · simp only [swappedGramSource_zero_of_large_ratio ha hab hWs hγs h hκ hx hy,abs_zero,intervalIntegral.integral_zero]
    exact hM
end
end H1.ShortC2
end
/- H1S1ActualSwapRemainder -/
section
open Finset Function MeasureTheory Real Set
open H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1.ShortC2
noncomputable section
def switchedOrbitalSource (W : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) (a b X t P R : ℝ) (q : ℕ) (j n : ℤ) : ℝ → ℝ :=
  swappedGramSource W γ a b (-1) (-1) (X/t) t (P/(R*q*t)) ((j.natAbs:ℝ)/P) ((n.natAbs:ℝ)/P)
theorem switchedOrbitalSource_remainder_eq {W : ℝ → ℝ → ℝ} {γ B χ : ℝ → ℝ} {a b X t P R : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hW : Continuous (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hX : 0 < X) (ht : 0 < t) (hP : 0 < P) (hR : 0 < R)
    {q c : ℕ} (hq : 0 < q) [NeZero c] {j n : ℤ} (hj : 0 < j) (hn : 0 < n) (v : ℝ → ℝ) :
    let F := switchedOrbitalSource W γ a b X t P R q j n
    let N := (n.natAbs:ℝ)
    let J := (j.natAbs:ℝ)
    swappedGramOrbitalRemainder F v B χ t j n c =
      (c:ℝ)⁻¹ • (completeKloosterman c j n *
        (∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand N J c (-1) (-1)
          (inverseOrbitalProfile (scaledAbelSourceDeriv v t) B χ (-1) (-1)) u ξ)) -
      (c:ℝ)⁻¹ • (completeKloosterman c j n * ((γ ((c:ℝ)/(R*q)):ℂ)*
        (∫ u in Ioi (0:ℝ), ∫ ξ, gramUnfoldedIntegrand N J c (-1) (-1)
          (fun u v => ((X*W (u/X) (v/X):ℝ):ℂ)) u ξ))) := by
  let N := (n.natAbs:ℝ)
  let J := (j.natAbs:ℝ)
  let F := switchedOrbitalSource W γ a b X t P R q j n
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn.ne')
  have hJ : 0 < J := Nat.cast_pos.2 (Int.natAbs_pos.2 hj.ne')
  have he₁ : -(n:ℝ)/N = -1 := by
    have he : N = (n:ℝ) := by
      simpa only [N,Int.cast_natCast] using congrArg (fun u : ℤ => (u:ℝ)) (Int.natAbs_of_nonneg hn.le)
    rw [← he,neg_div,div_self hN.ne']
  have he₂ : -(j:ℝ)/J = -1 := by
    have he : J = (j:ℝ) := by
      simpa only [J,Int.cast_natCast] using congrArg (fun u : ℤ => (u:ℝ)) (Int.natAbs_of_nonneg hj.le)
    rw [← he,neg_div,div_self hJ.ne']
  have h := unfoldedGram_eq_swappedGramSource γ ha hab hW hWs hX ht hN hJ (Nat.cast_pos.2 (NeZero.pos c))
    (Nat.cast_pos.2 hq) hR hP (-1) (-1)
  dsimp only at h ⊢
  change (γ ((c:ℝ)/(R*q)):ℂ)*_ = ((2*gramScale N J c*scaledAbelSource F t ((gramScale N J c)^2):ℝ):ℂ) at h
  rw [swappedGramOrbitalRemainder,dif_neg (NeZero.ne c)]
  dsimp only
  rw [he₁,he₂,← h,mul_sub,smul_sub]
theorem switchedOrbitalSource_remainder_sum_le {W : ℝ → ℝ → ℝ} {γ B χ : ℝ → ℝ} {a b η : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hW : ContDiff ℝ 3 (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) (hγ : ContDiff ℝ 1 γ)
    (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0)
    (hB : Continuous B) (hB₀ : ∀ w, 0 ≤ B w) (hBs : ∀ w ∉ Icc (2:ℝ) 3, B w = 0)
    (hBmass : (∫ w in Ioi (0:ℝ), B w/w) = 1)
    (hχ : Continuous χ) (hχ₀ : ∀ p, 0 ≤ χ p) (hχ₁ : ∀ p, χ p ≤ 1)
    (hχa : ∀ p ≤ 1, χ p = 1) (hχb : ∀ p > 2, χ p = 0) :
    ∃ C ≥ 0, ∀ {P R L X : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hPL : P ≤ L) (hR : 16 ≤ R)
      (hX : 0 < X),
      let t := P/(R*L)
      ∀ (Q : Finset ℕ) (hQ : ∀ q ∈ Q, (q:ℝ) ∈ Icc L (2*L)) (K : ℕ) (I J : Finset ℤ)
      (hI : (I.card:ℝ) ≤ 2*P) (hJ : (J.card:ℝ) ≤ 2*P)
      (hIs : ∀ j ∈ I, (j.natAbs:ℝ) ∈ Icc P (2*P)) (hJs : ∀ n ∈ J, (n.natAbs:ℝ) ∈ Icc P (2*P)),
      let F := switchedOrbitalSource W γ a b X t P R
      (∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        ∑ j ∈ I, ∑ n ∈ J, ‖swappedGramOrbitalRemainder (F q j n) (deriv (F q j n)) B χ t j n c‖) ≤
        C*P^2*(2*P)^η := by
  obtain ⟨E,hE,hRemainder⟩ := swappedGram_orbital_remainder_sum_le hη hB hB₀ hBs hBmass hχ hχ₀ hχ₁ hχa hχb
  obtain ⟨M,hM,hMass⟩ := swappedGramSource_mass_le_all_scales (hW.of_le (by norm_num)) hγ.continuous ha hab hWs hγs (-1) (-1)
  refine ⟨E*M,by positivity,?_⟩
  intro P R L X hP hPR hPL hR hX
  dsimp only
  intro Q hQ K I J hI hJ hIs hJs
  let t := P/(R*L)
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hL₀ := hP₀.trans_le hPL
  have ht : 0 < t := div_pos hP₀ (mul_pos hR₀ hL₀)
  have htR : t ≤ R⁻¹ := by
    apply (div_le_iff₀ (mul_pos hR₀ hL₀)).2
    simpa only [← mul_assoc,inv_mul_cancel₀ hR₀.ne',one_mul] using hPL
  have htL : t ≤ L⁻¹ := by
    apply (div_le_iff₀ (mul_pos hR₀ hL₀)).2
    rw [mul_comm R L,← mul_assoc,inv_mul_cancel₀ hL₀.ne',one_mul]
    exact hPR
  have htP : t ≤ P⁻¹ := htL.trans (inv_anti₀ hP₀ hPL)
  have ht₁ : t ≤ (1:ℝ)/16 := htR.trans (by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 16) hR)
  have ht₂ : t^2*(32:ℝ) ≤ 1/8 := by
    have h := pow_le_pow_left₀ ht.le ht₁ 2
    norm_num at h
    linarith
  have hκ (q : ℕ) (hq : q ∈ Q) : P/(R*q*t) ∈ Icc (1/2:ℝ) 1 := by
    have hq₀ : (0:ℝ) < q := hL₀.trans_le (hQ q hq).1
    have he : P/(R*q*t) = L/q := by dsimp only [t]; field_simp [hP₀.ne',hR₀.ne',hL₀.ne',hq₀.ne']
    rw [he]
    exact ⟨(le_div_iff₀ hq₀).2 (by linarith only [(hQ q hq).2]),(div_le_one hq₀).2 (hQ q hq).1⟩
  have hFreq (z : ℤ) (hz : (z.natAbs:ℝ) ∈ Icc P (2*P)) : (z.natAbs:ℝ)/P ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP₀).2 hz.1,(div_le_iff₀ hP₀).2 hz.2⟩
  have hFreq' (z : ℤ) (hz : (z.natAbs:ℝ) ∈ Icc P (2*P)) : z ≠ 0 ∧ (z.natAbs:ℝ) ≤ 2*P :=
    ⟨Int.natAbs_pos.1 (Nat.cast_pos.1 (hP₀.trans_le hz.1)),hz.2⟩
  let F := switchedOrbitalSource W γ a b X t P R
  have hDiff (q : ℕ) (hq : q ∈ Q) (j : ℤ) (hj : j ∈ I) (n : ℤ) (hn : n ∈ J) :
      ContDiff ℝ 1 (F q j n) := by
    have hW' : ContDiff ℝ (1+2:ℕ) (uncurry W) := by
      simpa only [show (1+2:ℕ) = 3 by decide,Nat.cast_ofNat] using hW
    have hγ' : ContDiff ℝ (1:ℕ) γ := by simpa only [Nat.cast_one] using hγ
    simpa only [F,switchedOrbitalSource,Nat.cast_one] using contDiff_swappedGramSource (k := 1) hW' hγ' hγs ha hab hWs (-1) (-1)
      (div_nonneg hX.le ht.le) (hκ q hq) (hFreq j (hIs j hj)) (hFreq n (hJs n hn))
  have hSupp (q : ℕ) (hq : q ∈ Q) (j : ℤ) (hj : j ∈ I) (n : ℤ) (hn : n ∈ J) (p : ℝ)
      (hp : p ∉ Icc (1/16:ℝ) 16) : F q j n p = 0 :=
    not_ne_iff.1 (fun h => hp (swappedGramSource_support hγs (hκ q hq)
      (hFreq j (hIs j hj)) (hFreq n (hJs n hn)) h))
  have hOutside (q : ℕ) (hq : q ∈ Q) (j : ℤ) (hj : j ∈ I) (n : ℤ) (hn : n ∈ J) (p : ℝ)
      (hp : p ∉ Icc (1/32:ℝ) 32) : F q j n p = 0 ∧ deriv (F q j n) p = 0 := by
    have hp' : p ∉ Icc (1/16:ℝ) 16 := fun h => hp ⟨by linarith only [h.1],by linarith only [h.2]⟩
    have he : F q j n =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hp'] with z hz
      exact hSupp q hq j hj n hn z hz
    exact ⟨hSupp q hq j hj n hn p hp',he.deriv_eq.trans (deriv_const _ _)⟩
  have hFmass (q : ℕ) (hq : q ∈ Q) (j : ℤ) (hj : j ∈ I) (n : ℤ) (hn : n ∈ J) :
      (∫ p in (1/32:ℝ)..32, |F q j n p|) ≤ M :=
    hMass (div_nonneg hX.le ht.le) ⟨ht.le,ht₁.trans (by norm_num)⟩
      (hκ q hq) (hFreq j (hIs j hj)) (hFreq n (hJs n hn))
  exact hRemainder hP (by norm_num : (0:ℝ) < 1/32) (by norm_num : (1/32:ℝ) ≤ 32) Q K I J hI hJ
    (fun j hj => hFreq' j (hIs j hj)) (fun n hn => hFreq' n (hJs n hn)) (fun _ => t)
    (fun _ _ => ⟨ht,htP,ht₂⟩) F (fun q j n => deriv (F q j n))
    (fun q hq j hj n hn p => ((hDiff q hq j hj n hn).differentiable (by norm_num) p).hasDerivAt)
    (fun q hq j hj n hn => (hDiff q hq j hj n hn).continuous_deriv_one)
    (fun q hq j hj n hn => ⟨hSupp q hq j hj n hn _ (by norm_num [Set.mem_Icc]),
      hSupp q hq j hj n hn _ (by norm_num [Set.mem_Icc])⟩) hOutside hM hFmass
theorem switchedOrbitalSource_remainder_sum_le_fixed {W : ℝ → ℝ → ℝ} {a b η : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (hW : ContDiff ℝ 3 (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0) :
    ∃ C ≥ 0, ∀ {P R L X : ℝ}, 1 ≤ P → P ≤ R → P ≤ L → 16 ≤ R → 0 < X →
      let t := P/(R*L)
      ∀ Q : Finset ℕ, (∀ q ∈ Q, (q:ℝ) ∈ Icc L (2*L)) → ∀ (K : ℕ) (I J : Finset ℤ),
      (I.card:ℝ) ≤ 2*P → (J.card:ℝ) ≤ 2*P →
      (∀ j ∈ I, (j.natAbs:ℝ) ∈ Icc P (2*P)) → (∀ n ∈ J, (n.natAbs:ℝ) ∈ Icc P (2*P)) →
      let F := switchedOrbitalSource W swapLevelCutoff a b X t P R
      (∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        ∑ j ∈ I, ∑ n ∈ J,
          ‖swappedGramOrbitalRemainder (F q j n) (deriv (F q j n)) swapAbelRatio swapAbelProductCutoff t j n c‖) ≤
        C*P^2*(2*P)^η :=
  switchedOrbitalSource_remainder_sum_le ha hab hη hW hWs (swapLevelCutoff_smooth.of_le (by simp))
    (fun _ h => swapLevelCutoff_zero h) swapAbelRatio_smooth.continuous swapAbelRatio_nonneg
    (fun _ h => swapAbelRatio_zero h) swapAbelRatio_mass swapAbelProductCutoff_smooth.continuous
    (fun p => (swapAbelProductCutoff_mem p).1) (fun p => (swapAbelProductCutoff_mem p).2)
    (fun _ h => swapAbelProductCutoff_one h) (fun _ h => swapAbelProductCutoff_zero h)
end
end H1.ShortC2
end
/- H1S1HighSwapMain -/
section
open Finset Function Real Set
open H1Spectrum H1Head.BFI
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
private theorem intervalGramModulusLimit_mono {a b P Y Y₀ : ℝ} (ha : 0 < a) (hP : 0 ≤ P)
    (hYY₀ : Y ≤ Y₀) : intervalGramModulusLimit a b P Y ≤ intervalGramModulusLimit a b P Y₀ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYY₀ hP) (by positivity))
section
theorem norm_actual_switched_high_box_main_le (hTaylor : SameCuspTaylorFacts) {W : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hW : ContDiff ℝ ∞ (uncurry W))
    (hWs : ∀ u v, (u,v) ∉ Icc a b ×ˢ Icc a b → W u v = 0)
    (hγ : ContDiff ℝ ∞ γ) (hγs : ∀ u ∉ Icc (1/2:ℝ) 2, γ u = 0) :
    ∃ C ≥ 0, ∀ {P R L X : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hPL : P ≤ L) (hR : 16 ≤ R) (hX : 0 < X),
      let t := P/(R*L)
      let Y₀ := t⁻¹
      ∀ {Z E F : ℝ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y₀) (hE : 0 ≤ E) (hF : 0 ≤ F)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (hQ : ∀ q : Q, (q.val:ℝ) ∈ Icc L (2*L))
      (hCard : (Q.card:ℝ) ≤ 2*L)
      (a₁ a₂ : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hIS : ∀ i ∈ range I, (a₁:ℝ)+i ∈ Icc P (2*P)) (hJS : ∀ j ∈ range J, (a₂:ℝ)+j ∈ Icc P (2*P))
      (hME : ∀ i ∈ range I, arithmeticIntervalMass P Z Q a₁ (i+1) ≤ E)
      (hMF : ∀ j ∈ range J, arithmeticIntervalMass P Z Q a₂ (j+1) ≤ F)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y₀ ≤ K),
      ‖signedSwappedOrbitalBoxSum Q K a₁ a₂ I J (fun q i j =>
        switchedInverseWeight (deriv (switchedOrbitalSource W γ a b X t P R q.val (a₁+i) (a₂+j)))
          swapAbelRatio swapAbelProductCutoff (-1) (-1) t)‖ ≤
        C*((1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F))) := by
  have hb := ha.trans_le hab
  have hS (kind : SwappedHeightKind) := (norm_swapped_profile_slice_le (hTaylor := hTaylor)) (isCompact_swappedHeightBox a)
    (isOpen_swappedHeightDomain b) (swappedHeightBox_sub_domain (a := a) hb)
    (actualSwappedSliceProfile kind W γ a b) (actualSwappedSliceProfile_contDiffOn kind ha hab hW hWs hγ hγs)
  obtain ⟨C₀,hC₀,hS₀⟩ := hS .near
  obtain ⟨C₁,hC₁,hS₁⟩ := hS .annulus
  obtain ⟨C₂,hC₂,hS₂⟩ := hS .top
  let C := C₀+C₁+C₂
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P R L X hP hPR hPL hR hX
  dsimp only
  intro Z E F hZ hZY hE hF Q hq hQ hCard a₁ a₂ I J hI hJ hIS hJS hME hMF K hK
  let t := P/(R*L)
  let Y₀ := t⁻¹
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hL₀ := hP₀.trans_le hPL
  have ht : 0 < t := div_pos hP₀ (mul_pos hR₀ hL₀)
  have ht₁ : t ≤ 1/16 := by
    change P/(R*L) ≤ _
    apply (div_le_iff₀ (mul_pos hR₀ hL₀)).2
    nlinarith only [hPL,mul_le_mul_of_nonneg_right hR hL₀.le]
  let ρ := X/t
  have hρ : 0 ≤ ρ := (div_pos hX ht).le
  let κ (q : Q) := L/(q.val:ℝ)
  have hκ (q : Q) : κ q ∈ Icc (1/2:ℝ) 1 := by
    have hq₀ := hL₀.trans_le (hQ q).1
    exact ⟨(le_div_iff₀ hq₀).2 (by linarith only [(hQ q).2]),(div_le_one hq₀).2 (hQ q).1⟩
  let x (i : ℕ) := ((a₁:ℝ)+i)/P
  let y (j : ℕ) := ((a₂:ℝ)+j)/P
  have hx (i : ℕ) (hi : i ∈ range I) : x i ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP₀).2 (hIS i hi).1,(div_le_iff₀ hP₀).2 (hIS i hi).2⟩
  have hy (j : ℕ) (hj : j ∈ range J) : y j ∈ Icc (1:ℝ) 2 :=
    ⟨(one_le_div hP₀).2 (hJS j hj).1,(div_le_iff₀ hP₀).2 (hJS j hj).2⟩
  have hj₀ (i : ℕ) (hi : i ∈ range I) : 0 < a₁+(i:ℤ) := by exact_mod_cast hP₀.trans_le (hIS i hi).1
  have hn₀ (j : ℕ) (hj : j ∈ range J) : 0 < a₂+(j:ℤ) := by exact_mod_cast hP₀.trans_le (hJS j hj).1
  let Src (q : Q) (i j : ℕ) := swappedGramSource W γ a b (-1) (-1) ρ t (κ q) (x i) (y j)
  have hSrc (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) :
      switchedOrbitalSource W γ a b X t P R q.val (a₁+i) (a₂+j) = Src q i j := by
    have hq₀ := hL₀.trans_le (hQ q).1
    have he : P/(R*(q.val:ℝ)*t) = κ q := by dsimp only [t,κ]; field_simp
    have hxCast : (((a₁+(i:ℤ)).natAbs:ℕ):ℝ) = ((a₁:ℝ)+i) := by
      simpa only [Int.cast_natCast,Int.cast_add] using congrArg (fun n : ℤ => (n:ℝ)) (Int.natAbs_of_nonneg (hj₀ i hi).le)
    have hyCast : (((a₂+(j:ℤ)).natAbs:ℕ):ℝ) = ((a₂:ℝ)+j) := by
      simpa only [Int.cast_natCast,Int.cast_add] using congrArg (fun n : ℤ => (n:ℝ)) (Int.natAbs_of_nonneg (hn₀ j hj).le)
    simp only [switchedOrbitalSource,he,hxCast,hyCast,Src,ρ,x,y]
  let G (q : Q) (i j : ℕ) := switchedInverseWeight (deriv (Src q i j)) swapAbelRatio swapAbelProductCutoff (-1) (-1) t
  have hMainEq : signedSwappedOrbitalBoxSum Q K a₁ a₂ I J (fun q i j =>
      switchedInverseWeight (deriv (switchedOrbitalSource W γ a b X t P R q.val (a₁+i) (a₂+j)))
        swapAbelRatio swapAbelProductCutoff (-1) (-1) t) = signedSwappedOrbitalBoxSum Q K a₁ a₂ I J G := by
    unfold signedSwappedOrbitalBoxSum
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    simp only [hSrc q i hi j hj,G]
  rw [hMainEq]
  let budget := (1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F))
  have hBudget : 0 ≤ budget := mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hL₀.le hP₀.le) (sqrt_nonneg _))
  change ‖signedSwappedOrbitalBoxSum Q K a₁ a₂ I J G‖ ≤ C*budget
  rcases le_or_gt ρ (4/a) with hρ' | hρ'
  · obtain ⟨k,hk⟩ := exists_swapped_height_top ht ht₁
    let s (j : ℕ) := (2:ℝ)^j*(8*t)
    have hScale (j : ℕ) (hj : j ≤ k) := swapped_height_dilation_scales ht hj hk.2
    let z (s : ℝ) (q : Q) : SwappedHeightParameters := ((ρ,t,κ q),s,(t/s)^2)
    have hBox (s : ℝ) (hsl : 8*t ≤ s) (hsu : s ≤ 1) (q : Q) : z s q ∈ swappedHeightBox a := by
      have hs := (mul_pos (by norm_num) ht).trans_le hsl
      have hratio : t/s ≤ 1/8 := (div_le_iff₀ hs).2 (by linarith only [hsl])
      have hθ : (t/s)^2 ≤ 1/64 := by
        simpa only [show (1/8:ℝ)^2 = 1/64 by norm_num] using pow_le_pow_left₀ (div_nonneg ht.le hs.le) hratio 2
      exact ⟨⟨⟨hρ,hρ'⟩,⟨ht.le,ht₁.trans (by norm_num)⟩,hκ q⟩,⟨⟨hs.le,hsu⟩,⟨sq_nonneg _,hθ⟩⟩⟩
    let prof (kind : SwappedHeightKind) (s : ℝ) (q : Q) (i j : ℕ) :=
      actualSwappedSliceProfile kind W γ a b (z s q,x i,y j)
    let scaled (kind : SwappedHeightKind) (s : ℝ) (q : Q) (i j : ℕ) (u v : ℝ) :=
      s*prof kind s q i j (u/s) (v/s)
    have hProfS (kind : SwappedHeightKind) (s : ℝ) (hsl : 8*t ≤ s) (hsu : s ≤ 1)
        (hStop : kind = .top → 1/4 ≤ s) (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J)
        (u v : ℝ) (hnz : prof kind s q i j u v ≠ 0) :
        u ∈ Icc (1/1024:ℝ) 24 ∧ v ∈ Icc (1/1024:ℝ) 24 :=
      actualSwappedSliceProfile_support kind hγs (swappedHeightBox_sub_domain (a := a) hb
        ⟨hBox s hsl hsu q,hx i hi,hy j hj⟩) hStop hnz
    have hBound (kind : SwappedHeightKind) (s : ℝ) (hsl : 8*t ≤ s) (hsu : s ≤ 1)
        (hStop : kind = .top → 1/4 ≤ s) :
        ‖signedSwappedOrbitalBoxSum Q K a₁ a₂ I J (scaled kind s)‖ ≤ C*budget := by
      have hs := (mul_pos (by norm_num) ht).trans_le hsl
      have hY := (one_le_inv₀ hs).2 hsu
      have hYY : s⁻¹ ≤ Y₀ := inv_anti₀ ht (by linarith only [hsl,ht])
      have hK' := (intervalGramModulusLimit_mono (by norm_num : (0:ℝ) < 1/4096) hP₀.le hYY).trans hK
      have hA (p : ℝ) : s⁻¹*p = p/s := by rw [div_eq_mul_inv,mul_comm]
      have hIY : 1/s⁻¹ = s := by rw [one_div,inv_inv]
      let Ckind := match kind with | .near => C₀ | .annulus => C₁ | .top => C₂
      have hNum : Ckind ≤ C := by
        cases kind <;> dsimp only [C,Ckind] <;> linarith only [hC₀,hC₁,hC₂]
      have h : ‖∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J,
          ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q.val ∣ c),
            signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c (fun u v =>
              (1/s⁻¹)*prof kind s q i j (s⁻¹*u) (s⁻¹*v))‖ ≤ Ckind*budget := by
        cases kind with
        | near =>
          simpa only [Ckind,budget,mul_assoc] using
            (hS₀ hP₀ hPL hY hYY hZ hZY hE hF Q hq (fun q => (hQ q).1) hCard a₁ a₂ I J hI hJ
              hIS hJS hME hMF K hK' (z s) (hBox s hsl hsu) (hProfS .near s hsl hsu (by simp)))
        | annulus =>
          simpa only [Ckind,budget,mul_assoc] using
            (hS₁ hP₀ hPL hY hYY hZ hZY hE hF Q hq (fun q => (hQ q).1) hCard a₁ a₂ I J hI hJ
              hIS hJS hME hMF K hK' (z s) (hBox s hsl hsu) (hProfS .annulus s hsl hsu (by simp)))
        | top =>
          simpa only [Ckind,budget,mul_assoc] using
            (hS₂ hP₀ hPL hY hYY hZ hZY hE hF Q hq (fun q => (hQ q).1) hCard a₁ a₂ I J hI hJ
              hIS hJS hME hMF K hK' (z s) (hBox s hsl hsu) (hProfS .top s hsl hsu hStop))
      have hBound' : ‖signedSwappedOrbitalBoxSum Q K a₁ a₂ I J (scaled kind s)‖ ≤ Ckind*budget := by
        simpa only [signedSwappedOrbitalBoxSum,scaled,hA,hIY] using h
      exact hBound'.trans (mul_le_mul_of_nonneg_right hNum hBudget)
    let S := ({()} : Finset Unit).disjSum ((range k).disjSum ({()} : Finset Unit))
    let kind : Unit ⊕ (ℕ ⊕ Unit) → SwappedHeightKind := Sum.elim (fun _ => .near) (Sum.elim (fun _ => .annulus) (fun _ => .top))
    let scale : Unit ⊕ (ℕ ⊕ Unit) → ℝ := Sum.elim (fun _ => 8*t) (Sum.elim s (fun _ => s k))
    let w (σ : Unit ⊕ (ℕ ⊕ Unit)) := t/(scale σ)
    have hData (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) :
        8*t ≤ scale σ ∧ scale σ ≤ 1 ∧ (kind σ = .top → 1/4 ≤ scale σ) := by
      rcases σ with _ | σ
      · exact ⟨le_rfl,by change 8*t ≤ 1; linarith only [ht₁],by simp [kind]⟩
      rcases σ with j | _
      · have hj : j < k := mem_range.1 (inl_mem_disjSum.1 (inr_mem_disjSum.1 hσ))
        exact ⟨(hScale j hj.le).1,(hScale j hj.le).2.1,by simp [kind]⟩
      · exact ⟨(hScale k le_rfl).1,(hScale k le_rfl).2.1,fun _ => hk.1⟩
    have hPos (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) : 0 < scale σ :=
      (mul_pos (by norm_num) ht).trans_le (hData σ hσ).1
    have hCont (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) (q : Q) (i : ℕ) (hi : i ∈ range I)
        (j : ℕ) (hj : j ∈ range J) : Continuous (uncurry (scaled (kind σ) (scale σ) q i j)) := by
      let s := scale σ
      let p := (z s q,x i,y j)
      have hp : p ∈ swappedHeightDomain b := swappedHeightBox_sub_domain (a := a) hb
        ⟨hBox s (hData σ hσ).1 (hData σ hσ).2.1 q,hx i hi,hy j hj⟩
      let map (uv : ℝ × ℝ) := (p,uv.1/s,uv.2/s)
      have hm : Continuous map := by dsimp only [map]; fun_prop
      exact (continuousOn_univ.mp ((actualSwappedSliceProfile_contDiffOn (kind σ) ha hab hW hWs hγ hγs).continuousOn.comp
        hm.continuousOn (fun uv _ => ⟨hp,mem_univ _⟩))).const_mul s
    have hSupp (σ : Unit ⊕ (ℕ ⊕ Unit)) (hσ : σ ∈ S) (q : Q) (i : ℕ) (hi : i ∈ range I)
        (j : ℕ) (hj : j ∈ range J) (u v : ℝ) (h : (u,v) ∉ Icc (t/128) 24 ×ˢ Icc (t/128) 24) :
        scaled (kind σ) (scale σ) q i j u v = 0 := by
      apply not_ne_iff.1
      intro hn
      have hs := hData σ hσ
      obtain ⟨hu,hv⟩ := hProfS (kind σ) (scale σ) hs.1 hs.2.1 hs.2.2 q i hi j hj _ _ (right_ne_zero_of_mul hn)
      have hLo : t/128 ≤ (1/1024:ℝ)*scale σ := by linarith only [hs.1]
      have hHi : (24:ℝ)*scale σ ≤ 24 := by linarith only [hs.2.1]
      exact h ⟨⟨hLo.trans ((le_div_iff₀ (hPos σ hσ)).1 hu.1),((div_le_iff₀ (hPos σ hσ)).1 hu.2).trans hHi⟩,
        ⟨hLo.trans ((le_div_iff₀ (hPos σ hσ)).1 hv.1),((div_le_iff₀ (hPos σ hσ)).1 hv.2).trans hHi⟩⟩
    have hPoint (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (u v : ℝ) :
        G q i j u v = ∑ σ ∈ S,w σ*scaled (kind σ) (scale σ) q i j u v := by
      let p : SwappedHeightParameters × ℝ × ℝ := (z (8*t) q,x i,y j)
      have hp : p ∈ swappedHeightDomain b := swappedHeightBox_sub_domain (a := a) hb
        ⟨hBox (8*t) le_rfl (by linarith only [ht₁]) q,hx i hi,hy j hj⟩
      have hFlat (p' : ℝ) (hp' : p' ≤ 1/512 ∨ 32 ≤ p') : Src q i j p' = 0 ∧ deriv (Src q i j) p' = 0 :=
        switchedAbelSourceAt_flat_off_band hγs hp.1 hp'
      have hF1 : ContDiff ℝ 1 (Src q i j) := by
        have hW₃ : ContDiff ℝ (1+2:ℕ) (uncurry W) := hW.of_le (WithTop.coe_le_coe.2 le_top)
        have hγ₁ : ContDiff ℝ (1:ℕ) γ := hγ.of_le (WithTop.coe_le_coe.2 le_top)
        simpa only [Src,Nat.cast_one] using contDiff_swappedGramSource (k := 1)
          hW₃ hγ₁ hγs ha hab hWs (-1) (-1) hρ (hκ q) (hx i hi) (hy j hj)
      have hDecomp := switchedInverseWeight_height_decomposition (B := swapAbelRatio) (χ := swapAbelProductCutoff) ht
        (fun p => ((hF1.differentiable (by norm_num)) p).hasDerivAt) (hF1.continuous_deriv_one)
        hFlat (-1) (-1) u v k
      have hPair (s : ℝ) (hs : 0 < s) (z : ℝ) : t/s*(s*z) = t*z := by field_simp
      simp only [S,Finset.sum_disjSum,sum_singleton,w,scaled,kind,scale,Sum.elim_inl,Sum.elim_inr]
      have hTop : 0 < s k := (mul_pos (by norm_num) ht).trans_le (hScale k le_rfl).1
      rw [hPair (8*t) (by positivity),hPair (s k) hTop]
      have hSum : (∑ d ∈ range k,t/s d*(s d*prof .annulus (s d) q i j (u/s d) (v/s d))) =
          ∑ d ∈ range k,t*prof .annulus (s d) q i j (u/s d) (v/s d) := by
        exact sum_congr rfl fun d hd => hPair _ (hPos (.inr (.inl d)) (inr_mem_disjSum.2 (inl_mem_disjSum.2 hd))) _
      rw [hSum]
      simp only [G,prof,actualSwappedSliceProfile,actualSwappedNearProfile,actualSwappedFarProfile,z,swappedHeightSource]
      exact hDecomp.trans (by abel)
    have hSwap : signedSwappedOrbitalBoxSum Q K a₁ a₂ I J G =
        ∑ σ ∈ S,w σ • signedSwappedOrbitalBoxSum Q K a₁ a₂ I J (scaled (kind σ) (scale σ)) := by
      have he := signedSwappedOrbitalBoxSum_sum_smul S w Q K a₁ a₂ I J (fun i hi => (hj₀ i hi).ne')
        (fun j hj => (hn₀ j hj).ne') (fun σ => scaled (kind σ) (scale σ))
        (div_pos ht (by norm_num : (0:ℝ) < 128)) (by linarith only [ht₁] : t/128 ≤ 24) hCont hSupp
      refine Eq.trans ?_ he
      unfold signedSwappedOrbitalBoxSum
      exact sum_congr rfl (fun q _ => sum_congr rfl (fun i hi => sum_congr rfl (fun j hj =>
        sum_congr rfl (fun c _ => congrArg (signedSameCuspOrbitalProfile (a₁+i) (a₂+j) c)
          (funext (fun u => funext (hPoint q i hi j hj u)))))))
    rw [hSwap]
    have hWsum : (∑ σ ∈ S,w σ) ≤ 1/2 := by
      simpa only [S,Finset.sum_disjSum,sum_singleton,w,scale,Sum.elim_inl,Sum.elim_inr,add_assoc,s] using
        swapped_height_coefficients_le ht k
    calc
      _ ≤ ∑ σ ∈ S,w σ*(C*budget) := (norm_sum_le _ _).trans (sum_le_sum (fun σ hσ => by
        have hs := hData σ hσ
        have hw : 0 ≤ w σ := div_nonneg ht.le (hPos σ hσ).le
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hBound (kind σ) (scale σ) hs.1 hs.2.1 hs.2.2) hw))
      _ ≤ C*budget := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg hC hBudget) (hWsum.trans (by norm_num))
  · have hz (q : Q) (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) (u v : ℝ) : G q i j u v = 0 := by
      have hS : Src q i j = 0 := funext fun p => swappedGramSource_zero_of_large_ratio ha hab hWs hγs hρ'
        (hκ q) (hx i hi) (hy j hj) (-1) (-1) p
      have hd : deriv (Src q i j) = 0 := by rw [hS]; funext x; exact deriv_const _ _
      have hF : ∀ p ≤ u*v, scaledAbelSourceDeriv (deriv (Src q i j)) t p = 0 := by
        intro p _
        simp only [hd,scaledAbelSourceDeriv,Pi.zero_apply,zero_div,zero_mul]
      have h := inverseOrbitalProfile_zero_of_prod_le (B := swapAbelRatio) (χ := swapAbelProductCutoff) hF (le_refl (u*v)) (-1) (-1)
      exact congrArg Complex.re h
    have he : signedSwappedOrbitalBoxSum Q K a₁ a₂ I J G = 0 := by
      unfold signedSwappedOrbitalBoxSum
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      apply sum_eq_zero
      intro c hc
      have h := funext (fun u => funext (hz q i hi j hj u))
      rw [h]
      unfold signedSameCuspOrbitalProfile
      split <;> simp only [gramUnfoldedIntegrand,Complex.ofReal_zero,zero_mul,smul_zero,MeasureTheory.integral_zero,mul_zero]
    rw [he,norm_zero]
    exact mul_nonneg hC hBudget
end
end
end H1.ShortC2
end
/- H1S1MaskedIntervalGram -/
section
open Finset Function MeasureTheory Real Set
open H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
def intervalOrbitalRectangle (c : ℕ) (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ∑ i ∈ range I, ∑ j ∈ range J, signedSameCuspOrbitalTerm (A+i) (B+j) f g c
def switchedIntervalGram (Q : Finset ℕ) (K : ℕ) (R : ℝ) (γ : ℝ → ℝ)
    (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
    (γ ((c:ℝ)/(R*q)):ℂ)*intervalOrbitalRectangle c A B I J f g
end
end H1.ShortC2
end
/- H1S1HighSwapReturn -/
section
open Finset Function MeasureTheory Real Set
open H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
private def positiveFrequencyInterval (A : ℤ) (I : ℕ) : Finset ℤ :=
  (range I).map ⟨fun i : ℕ => A+(i:ℤ), by
    intro x y h
    change A+(x:ℤ) = A+(y:ℤ) at h
    omega⟩
private theorem positiveFrequencyInterval_size (A : ℤ) (I : ℕ) :
    (positiveFrequencyInterval A I).card = I := by
  simp only [positiveFrequencyInterval,card_map,card_range]
private theorem positive_phase {n : ℤ} (hn : 0 < n) : -(n:ℝ)/(n.natAbs:ℝ) = -1 := by
  have he : (n.natAbs:ℝ) = (n:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hn.le)
  rw [he,neg_div,div_self (Int.cast_pos.2 hn : 0 < (n:ℝ)).ne']
theorem switchedIntervalGram_eq_inverse_sub_remainder {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (φ : RealRadialTest a)
    (hφs : ∀ u ∉ Set.Icc a b, φ.toFun u = 0)
    {P R t Y : ℝ} (hP : 0 < P) (hR : 0 < R) (ht : 0 < t) (hY : 0 < Y)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (K : ℕ)
    (A B : ℤ) (I J : ℕ)
    (hA : ∀ i ∈ range I, 0 < A+(i:ℤ)) (hB : ∀ j ∈ range J, 0 < B+(j:ℤ)) :
    let f := fun u => ((φ.dilate hY).toFun u:ℂ)
    let W := fun u v => φ.toFun u*φ.toFun v
    let F := switchedOrbitalSource W swapLevelCutoff a b Y⁻¹ t P R
    switchedIntervalGram Q K R swapLevelCutoff A B I J f f =
      signedSwappedOrbitalBoxSum Q K A B I J (fun q i j =>
        switchedInverseWeight (deriv (F q.val (A+i) (B+j))) swapAbelRatio swapAbelProductCutoff (-1) (-1) t) -
      ∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        ∑ j ∈ positiveFrequencyInterval A I, ∑ n ∈ positiveFrequencyInterval B J,
          swappedGramOrbitalRemainder (F q j n) (deriv (F q j n)) swapAbelRatio swapAbelProductCutoff t j n c := by
  let f := fun u => ((φ.dilate hY).toFun u:ℂ)
  let W := fun u v => φ.toFun u*φ.toFun v
  let F := switchedOrbitalSource W swapLevelCutoff a b Y⁻¹ t P R
  let C (q : ℕ) := (Finset.Icc 1 K).filter (fun c => q ∣ c)
  let N (q c : ℕ) (j n : ℤ) :=
    signedSameCuspOrbitalProfile j n c
      (switchedInverseWeight (deriv (F q j n)) swapAbelRatio swapAbelProductCutoff (-1) (-1) t)
  let O (q c : ℕ) (j n : ℤ) :=
    (swapLevelCutoff ((c:ℝ)/(R*q)):ℂ)*signedSameCuspOrbitalTerm j n f f c
  let E (q c : ℕ) (j n : ℤ) :=
    swappedGramOrbitalRemainder (F q j n) (deriv (F q j n)) swapAbelRatio swapAbelProductCutoff t j n c
  have hW : Continuous (uncurry W) :=
    (φ.smooth.continuous.comp continuous_fst).mul (φ.smooth.continuous.comp continuous_snd)
  have hWs (u v : ℝ) (h : (u,v) ∉ Set.Icc a b ×ˢ Set.Icc a b) : W u v = 0 := by
    by_cases hu : u ∈ Set.Icc a b
    · exact mul_eq_zero_of_right _ (hφs v (fun hv => h ⟨hu,hv⟩))
    · exact mul_eq_zero_of_left (hφs u hu) _
  have hWf (u v : ℝ) :
      (φ.dilate hY).toFun u*(φ.dilate hY).toFun v = Y⁻¹*W (u/Y⁻¹) (v/Y⁻¹) := by
    rw [RealRadialTest.dilate_apply,RealRadialTest.dilate_apply,div_mul_div_comm,
      ← pow_two,sq_sqrt hY.le,div_eq_inv_mul]
    simp only [W,div_inv_eq_mul,mul_comm u Y,mul_comm v Y]
  have hTerm {q c : ℕ} (hq' : 0 < q) (hc : 0 < c) {j n : ℤ} (hj : 0 < j) (hn : 0 < n) :
      N q c j n - E q c j n = O q c j n := by
    letI : NeZero c := ⟨hc.ne'⟩
    have he := switchedOrbitalSource_remainder_eq (γ := swapLevelCutoff) (B := swapAbelRatio) (c := c)
      (χ := swapAbelProductCutoff) ha hab hW hWs (inv_pos.2 hY) ht hP hR hq' hj hn (deriv (F q j n))
    dsimp only at he
    change E q c j n = _ at he
    rw [he]
    unfold N O
    rw [← signedSameCuspOrbitalProfile_prod j n c (φ.dilate hY).toFun (φ.dilate hY).toFun]
    simp only [signedSameCuspOrbitalProfile,dif_neg hc.ne',positive_phase hn,positive_phase hj,
      ofReal_switchedInverseWeight,hWf,sub_sub_cancel,Complex.real_smul] <;> ring
  have hSum (G : ℕ → ℕ → ℤ → ℤ → ℂ) :
      (∑ q ∈ Q, ∑ c ∈ C q, ∑ i ∈ range I, ∑ j ∈ range J, G q c (A+i) (B+j)) =
        ∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ C q.val, G q.val c (A+i) (B+j) := by
    rw [sum_attach Q (fun q : ℕ => ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ C q, G q c (A+i) (B+j))]
    apply sum_congr rfl
    intro q _
    rw [sum_comm (s := C q) (t := range I)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  change switchedIntervalGram Q K R swapLevelCutoff A B I J f f =
    signedSwappedOrbitalBoxSum Q K A B I J _ -
      ∑ q ∈ Q, ∑ c ∈ C q, ∑ j ∈ positiveFrequencyInterval A I, ∑ n ∈ positiveFrequencyInterval B J, E q c j n
  unfold switchedIntervalGram signedSwappedOrbitalBoxSum
  simp only [intervalOrbitalRectangle,positiveFrequencyInterval,sum_map,mul_sum]
  change (∑ q ∈ Q, ∑ c ∈ C q, ∑ i ∈ range I, ∑ j ∈ range J, O q c (A+i) (B+j)) =
    (∑ q ∈ Q.attach, ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ C q.val, N q.val c (A+i) (B+j)) -
      ∑ q ∈ Q, ∑ c ∈ C q, ∑ i ∈ range I, ∑ j ∈ range J, E q c (A+i) (B+j)
  rw [hSum O,hSum E]
  simp_rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro c hc
  exact (hTerm (hq q) (mem_Icc.1 (mem_filter.1 hc).1).1 (hA i hi) (hB j hj)).symm
section
theorem norm_switchedIntervalGram_high_le (hTaylor : SameCuspTaylorFacts) {a b η : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) (φ : RealRadialTest a)
    (hφ : ContDiff ℝ ∞ φ.toFun) (hφs : ∀ u ∉ Set.Icc a b, φ.toFun u = 0) :
    ∃ C ≥ 0, ∀ {P R L Y : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hPL : P ≤ L) (hR : 16 ≤ R) (hY : 1 ≤ Y),
      let t := P/(R*L)
      let Y₀ := t⁻¹
      ∀ {Z E F : ℝ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y₀) (hE : 0 ≤ E) (hF : 0 ≤ F)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (hQ : ∀ q : Q, (q.val:ℝ) ∈ Set.Icc L (2*L))
      (hCard : (Q.card:ℝ) ≤ 2*L)
      (A B : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hIS : ∀ i ∈ range I, (A:ℝ)+i ∈ Set.Icc P (2*P)) (hJS : ∀ j ∈ range J, (B:ℝ)+j ∈ Set.Icc P (2*P))
      (hME : ∀ i ∈ range I, arithmeticIntervalMass P Z Q A (i+1) ≤ E)
      (hMF : ∀ j ∈ range J, arithmeticIntervalMass P Z Q B (j+1) ≤ F)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y₀ ≤ K),
      let f := fun u => ((φ.dilate (zero_lt_one.trans_le hY)).toFun u:ℂ)
      ‖switchedIntervalGram Q K R swapLevelCutoff A B I J f f‖ ≤
        C*((1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F))+P^2*(2*P)^η) := by
  let W := fun u v => φ.toFun u*φ.toFun v
  have hW : ContDiff ℝ ∞ (uncurry W) := (hφ.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  have hWs (u v : ℝ) (h : (u,v) ∉ Set.Icc a b ×ˢ Set.Icc a b) : W u v = 0 := by
    by_cases hu : u ∈ Set.Icc a b
    · exact mul_eq_zero_of_right _ (hφs v (fun hv => h ⟨hu,hv⟩))
    · exact mul_eq_zero_of_left (hφs u hu) _
  obtain ⟨U,hU,hMain⟩ := (norm_actual_switched_high_box_main_le (hTaylor := hTaylor)) ha hab hW hWs swapLevelCutoff_smooth
    (fun _ h => swapLevelCutoff_zero h)
  have hW₃ : ContDiff ℝ 3 (uncurry W) := hW.of_le (by
    change ((3:ℕ):ℕ∞ω) ≤ ∞
    exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨V,hV,hTail⟩ := switchedOrbitalSource_remainder_sum_le_fixed ha hab hη hW₃ hWs
  refine ⟨U+V,add_nonneg hU hV,?_⟩
  intro P R L Y hP hPR hPL hR hY
  dsimp only
  intro Z E F hZ hZY hE hF Q hq hQ hCard A B I J hI hJ hIS hJS hME hMF K hK
  let t := P/(R*L)
  let Y₀ := t⁻¹
  have hP₀ := zero_lt_one.trans_le hP
  have ht : 0 < t := div_pos hP₀ (mul_pos (hP₀.trans_le hPR) (hP₀.trans_le hPL))
  have hYp := zero_lt_one.trans_le hY
  have hX : 0 < Y⁻¹ := inv_pos.2 hYp
  have hPos {A : ℤ} {i : ℕ} (h : (A:ℝ)+i ∈ Set.Icc P (2*P)) : 0 < A+(i:ℤ) := by
    exact_mod_cast hP₀.trans_le h.1
  have hFreq {A : ℤ} {I : ℕ} (hS : ∀ i ∈ range I, (A:ℝ)+i ∈ Set.Icc P (2*P)) :
      ∀ i ∈ positiveFrequencyInterval A I, (i.natAbs:ℝ) ∈ Set.Icc P (2*P) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.1 hz
    change ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)
    have he := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (hPos (hS i hi)).le)
    simp only [Int.cast_natCast,Int.cast_add] at he
    rw [he]
    exact hS i hi
  rw [switchedIntervalGram_eq_inverse_sub_remainder ha hab φ hφs hP₀ (hP₀.trans_le hPR) ht hYp Q hq K A B I J
    (fun i hi => hPos (hIS i hi)) (fun j hj => hPos (hJS j hj))]
  have h₁ := hMain hP hPR hPL hR hX hZ hZY hE hF Q hq hQ hCard A B I J hI hJ hIS hJS hME hMF K hK
  have h₂ := hTail hP hPR hPL hR hX Q (fun q h => hQ ⟨q,h⟩) K
    (positiveFrequencyInterval A I) (positiveFrequencyInterval B J)
    (by simpa only [positiveFrequencyInterval_size] using hI) (by simpa only [positiveFrequencyInterval_size] using hJ)
    (hFreq hIS) (hFreq hJS)
  have hRemainder : ‖∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
      ∑ j ∈ positiveFrequencyInterval A I, ∑ n ∈ positiveFrequencyInterval B J,
        swappedGramOrbitalRemainder
          (switchedOrbitalSource W swapLevelCutoff a b Y⁻¹ t P R q j n)
          (deriv (switchedOrbitalSource W swapLevelCutoff a b Y⁻¹ t P R q j n))
          swapAbelRatio swapAbelProductCutoff t j n c‖ ≤ V*P^2*(2*P)^η := by
    refine ((norm_sum_le _ _).trans (sum_le_sum (fun _ _ =>
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ =>
        (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))))))).trans h₂
  have hBudget : 0 ≤ (1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (hP₀.trans_le hPL).le hP₀.le) (sqrt_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add h₁ hRemainder).trans ?_)
  have hTailBudget : 0 ≤ P^2*(2*P)^η := mul_nonneg (sq_nonneg _) (rpow_nonneg (by positivity) _)
  change U*((1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)))+V*P^2*(2*P)^η ≤ _
  nlinarith only [mul_nonneg hV hBudget,mul_nonneg hU hTailBudget]
end
end
end H1.ShortC2
end

open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

private theorem switched_explicit {Y : ℝ} (hY : 0 < Y) (R : ℝ) (Q : Finset ℕ) (A : ℤ) (I K : ℕ) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
      let r:=z^2+(w*x/N)^2
      (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
       Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    let S(R Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ):ℂ:=
     ∑ q∈Q,∑ c∈(Icc 1 K).filter (fun c=>q∣c),
      let x:ℝ:=c/(R*q)
      (smoothTransition (4*x-2)*smoothTransition (4-2*x):ℝ)*∑ i∈range I,∑ j∈range I,G c (A+i) (A+j) Y
    S R Y Q A I K = switchedIntervalGram Q K R swapLevelCutoff A A I I
      (fun u => ((swappedSliceReference.dilate hY).toFun u:ℂ))
      (fun u => ((swappedSliceReference.dilate hY).toFun u:ℂ)) := by
  intro k ρ G S
  unfold switchedIntervalGram intervalOrbitalRectangle
  dsimp only [S,swapLevelCutoff]
  have h (c : ℕ) (j n : ℤ) : G c j n Y = signedSameCuspOrbitalTerm j n
      (fun u => ((swappedSliceReference.dilate hY).toFun u:ℂ))
      (fun u => ((swappedSliceReference.dilate hY).toFun u:ℂ)) c := reference_orbital c j n Y hY
  simp only [h, Complex.ofReal_mul]

open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2]
  classical
  intro hTaylor e he
  let ev_hTaylor : SameCuspTaylorFacts := ⟨hTaylor⟩
  let a : ℝ := 1/4096
  have ha : 0 < a := by norm_num [a]
  obtain ⟨hφs,_,_⟩ := swappedSliceReference_properties
  have hφ : ContDiff ℝ ∞ swappedSliceReference.toFun := by
    simp only [swappedSliceReference]
    exact swapAbelRatio_smooth
  obtain ⟨C,hC,h⟩ := (norm_switchedIntervalGram_high_le (hTaylor := ev_hTaylor)) ha (by norm_num [a] : a ≤ 64) he swappedSliceReference hφ hφs
  refine ⟨C,hC,?_⟩
  intro P R L Y Z E Q A I K hdata hPR hR hY hZ hZY hE hK hMass
  obtain ⟨hP,hPL,hQ,hA,hI,hAu⟩ := hdata
  have hP₀ := zero_lt_one.trans_le hP
  have hL₀ := hP₀.trans_le hPL
  let hY₀ := zero_lt_one.trans_le hY
  have hq (q : Q) : 0 < q.val := (by decide : 0 < 2).trans_le (hQ q q.property).1
  have hCard : (Q.card:ℝ) ≤ 2*L := by
    have hs : Q ⊆ Icc 1 ⌊2*L⌋₊ := fun q hq' => mem_Icc.mpr
      ⟨(by decide : 1 ≤ 2).trans (hQ q hq').1,Nat.le_floor (hQ q hq').2.2⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (by
      rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; exact Nat.floor_le (by positivity))
  have hh (i : ℕ) (hi : i ∈ range I) : (A:ℝ)+i ∈ Set.Icc P (2*P) :=
    ⟨hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)),hAu i hi⟩
  let V := R*L/P
  have hV : (P/(R*L))⁻¹ = V := inv_div _ _
  have hk : intervalGramModulusLimit a 64 P ((P/(R*L))⁻¹) ≤ K := by
    rw [hV,← gram_cap]
    exact hK
  have hb := h hP hPR hPL hR hY hZ (hV.symm ▸ hZY) hE hE Q hq
    (fun q => (hQ q q.property).2) hCard A A I I hI hI hh hh hMass hMass K hk
  have hEq := switched_explicit hY₀ R Q A I K
  have hRoot : sqrt ((V/Z)*E*E) = sqrt (V/Z)*E := by
    rw [mul_assoc,← sq E,sqrt_mul (by positivity : 0 ≤ V/Z),sqrt_sq hE]
  let rhs (u : ℝ) := C*((1+log u)^2*(L*P+sqrt ((u/Z)*E*E))+P^2*(2*P)^e)
  calc
    _ = ‖switchedIntervalGram Q K R swapLevelCutoff A A I I
      (fun u => ((swappedSliceReference.dilate hY₀).toFun u:ℂ))
      (fun u => ((swappedSliceReference.dilate hY₀).toFun u:ℂ))‖ := congrArg norm hEq
    _ ≤ rhs ((P/(R*L))⁻¹) := hb
    _ = rhs V := congrArg rhs hV
    _ = _ := by simpa only [rhs,hRoot,V]

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
