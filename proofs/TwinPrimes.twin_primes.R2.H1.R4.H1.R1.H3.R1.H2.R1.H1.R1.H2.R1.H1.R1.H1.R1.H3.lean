import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
The arithmetic Gram bound is iterated through the complementary dyadic levels.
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
structure TranslatedHighGram : Prop where
  high :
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
     let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
     let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
     let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
     ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
     ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
     let D(P L:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):Prop:=
     1≤P∧P≤L∧(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))∧
     P≤(A:ℝ)∧(I:ℝ)≤2*P∧(∀ i∈range I,(A:ℝ)+i≤2*P)
     let S(R Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ):ℂ:=
     ∑ q∈Q,∑ c∈(Icc 1 K).filter (fun c=>q∣c),
     let x:ℝ:=c/(R*q)
     (smoothTransition (4*x-2)*smoothTransition (4-2*x):ℝ)*∑ i∈range I,∑ j∈range I,G c (A+i) (A+j) Y
     ∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P R L Y Z E:ℝ)(Q:Finset ℕ)(A:ℤ)(I K:ℕ),
     let V:=R*L/P
     D P L Q A I→P≤R→16≤R→1≤Y→1≤Z→Z≤V→0≤E→cap P V≤K→
     (∀ i∈range I,M P Z Q A (i+1)≤E)→
     ‖S R Y Q A I K‖≤C*((1+log V)^2*(L*P+sqrt (V/Z)*E)+P^2*(2*P)^e)
  base :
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
     let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
     let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
     let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
     ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
     ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
     let D(P L:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):Prop:=
     1≤P∧P≤L∧(∀ q∈Q,2≤q∧(q:ℝ)∈Set.Icc L (2*L))∧
     P≤(A:ℝ)∧(I:ℝ)≤2*P∧(∀ i∈range I,(A:ℝ)+i≤2*P)
     ∀ e>(0:ℝ),∃ C≥(0:ℝ),∀ (P L Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ),
     1≤P→P≤L→1≤Y→Y≤L→(Q.card:ℝ)≤2*L→(∀ q∈Q,2≤q∧P≤(q:ℝ))→
     P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,(A:ℝ)+i≤2*P)→M P Y Q A I≤C*(L*P)*(L*P)^e
end

namespace BombieriVinogradov.LargeSieve
end BombieriVinogradov.LargeSieve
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
def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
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
theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num
private theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h
theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith
theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))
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
/- H1S1ComplementaryDyadic -/
section
open Finset Real
namespace H1.ShortC2
noncomputable section
def complementaryLevelBox (P : ℝ) (j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => P*(2:ℝ)^j < (q:ℝ) ∧ (q:ℝ) ≤ 2*(P*(2:ℝ)^j))
private theorem exists_complementary_index {P : ℝ} (hP : 0 < P) (q : ℕ) :
    ∃ j : ℕ, (q:ℝ) ≤ 2*(P*(2:ℝ)^j) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((q:ℝ)/(2*P)) (by norm_num : (1:ℝ) < 2)
  refine ⟨j,((div_le_iff₀ (mul_pos (by norm_num) hP)).1 hj.le).trans_eq ?_⟩
  ring
private def complementaryIndex {P : ℝ} (hP : 0 < P) (q : ℕ) : ℕ :=
  Nat.find (exists_complementary_index hP q)
private theorem complementaryIndex_mem {P : ℝ} (hP : 0 < P) {q : ℕ} (hq : P < (q:ℝ)) :
    P*(2:ℝ)^(complementaryIndex hP q) < (q:ℝ) ∧ (q:ℝ) ≤ 2*(P*(2:ℝ)^(complementaryIndex hP q)) := by
  refine ⟨?_,Nat.find_spec (exists_complementary_index hP q)⟩
  rcases Nat.eq_zero_or_pos (complementaryIndex hP q) with h | h
  · simpa only [h,pow_zero,mul_one] using hq
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hlt : j < Nat.find (exists_complementary_index hP q) := by
      change j < complementaryIndex hP q
      rw [hj]
      exact Nat.lt_succ_self j
    have hmin : 2*(P*(2:ℝ)^j) < (q:ℝ) := lt_of_not_ge (Nat.find_min (exists_complementary_index hP q) hlt)
    rwa [hj,pow_succ,← mul_assoc,mul_comm (P*2^j) 2]
private theorem complementaryIndex_unique {P : ℝ} (hP : 0 < P) {q : ℕ}
    (hq : P < (q:ℝ)) {j : ℕ} (hj : P*(2:ℝ)^j < (q:ℝ) ∧ (q:ℝ) ≤ 2*(P*(2:ℝ)^j)) :
    complementaryIndex hP q = j := by
  have hi := complementaryIndex_mem hP hq
  have hDisjoint {i j : ℕ} (hij : i < j) :
      2*(P*(2:ℝ)^i) ≤ P*(2:ℝ)^j := by
    calc
      _ = P*(2:ℝ)^(i+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) hP.le
  apply le_antisymm
  · exact le_of_not_gt (fun h => hj.2.not_gt (lt_of_le_of_lt (hDisjoint h) hi.1))
  · exact le_of_not_gt (fun h => hi.2.not_gt (lt_of_le_of_lt (hDisjoint h) hj.1))
theorem sum_split_complementary_dyadic {E : Type*} [AddCommMonoid E] {P : ℝ} (hP : 1 ≤ P)
    (S : Finset ℕ) {K : ℕ} (hK : ∀ q ∈ S, q ≤ K) (f : ℕ → E) :
    (∑ q ∈ S,f q) = (∑ q ∈ S.filter (fun q : ℕ => (q:ℝ) ≤ P),f q) +
      ∑ j ∈ range (Nat.log 2 K+1), ∑ q ∈ complementaryLevelBox P j S,f q := by
  classical
  let T := S.filter (fun q : ℕ => P < (q:ℝ))
  let B := range (Nat.log 2 K+1)
  let idx := complementaryIndex (zero_lt_one.trans_le hP)
  have hidx (q : ℕ) (hq : q ∈ T) : idx q ∈ B := by
    have hi := complementaryIndex_mem (zero_lt_one.trans_le hP) (mem_filter.1 hq).2
    have hp : (2:ℝ)^(idx q) ≤ P*(2:ℝ)^(idx q) := le_mul_of_one_le_left (by positivity) hP
    have hle : (2:ℝ)^(idx q) ≤ (K:ℝ) := hp.trans ((hi.1.le).trans (by exact_mod_cast hK q (mem_filter.1 hq).1))
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (by exact_mod_cast hle)))
  have hbox (j : ℕ) :
      T.filter (fun q => idx q = j) = complementaryLevelBox P j S := by
    ext q
    simp only [T,complementaryLevelBox,mem_filter]
    constructor
    · rintro ⟨⟨hq,hgt⟩,rfl⟩
      exact ⟨hq,complementaryIndex_mem (zero_lt_one.trans_le hP) hgt⟩
    · rintro ⟨hq,hj⟩
      have hPj : P ≤ P*(2:ℝ)^j :=
        le_mul_of_one_le_right (zero_le_one.trans hP) (one_le_pow₀ (by norm_num))
      have hgt := hPj.trans_lt hj.1
      exact ⟨⟨hq,hgt⟩,complementaryIndex_unique (zero_lt_one.trans_le hP) hgt hj⟩
  rw [← sum_filter_add_sum_filter_not (s := S) (p := fun q : ℕ => (q:ℝ) ≤ P)]
  simp only [not_le]
  congr 1
  have he := (sum_fiberwise_of_maps_to (t := B) hidx f).symm
  simpa only [hbox] using he
theorem complementaryLevelBox_card_le (P : ℝ) (j : ℕ) (S : Finset ℕ) (hP : 0 ≤ P)
    (hS : ∀ q ∈ S, 0 < q) :
    ((complementaryLevelBox P j S).card:ℝ) ≤ 2*(P*(2:ℝ)^j) := by
  have hSub : complementaryLevelBox P j S ⊆ Finset.Icc 1 ⌊2*(P*(2:ℝ)^j)⌋₊ := by
    intro q hq
    obtain ⟨hq,h⟩ := mem_filter.1 hq
    exact mem_Icc.2 ⟨hS q hq,Nat.le_floor h.2⟩
  have he (k : ℕ) : (Finset.Icc 1 k).card = k := by simp [Nat.card_Icc]
  refine (show ((complementaryLevelBox P j S).card:ℝ) ≤ ((Finset.Icc 1 ⌊2*(P*(2:ℝ)^j)⌋₊).card:ℝ) by
    exact_mod_cast card_le_card hSub).trans ?_
  rw [he]
  exact Nat.floor_le (by positivity)
theorem one_add_log_le_power {η x : ℝ} (hη : 0 < η) (hx : 1 ≤ x) :
    1+log x ≤ (1+η⁻¹)*x^η := by
  rw [add_mul,one_mul,← div_eq_inv_mul]
  exact add_le_add (one_le_rpow hx hη.le) (log_le_rpow_div (zero_le_one.trans hx) hη)
theorem binary_box_count_le_power {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 1 ≤ K) :
    ((Nat.log 2 K:ℕ):ℝ)+1 ≤ (1+(η*log 2)⁻¹)*(K:ℝ)^η := by
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ := zero_lt_one.trans_le hK₁
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hPow : (2:ℝ)^(Nat.log 2 K) ≤ (K:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt (zero_lt_one.trans_le hK))
  have hLog := log_le_log (by positivity) hPow
  rw [log_pow] at hLog
  have h := ((le_div_iff₀ h₂).2 hLog).trans (div_le_div_of_nonneg_right (log_le_rpow_div hK₀.le hη) h₂.le)
  rw [div_div] at h
  rw [add_mul,one_mul,← div_eq_inv_mul]
  linarith only [h,one_le_rpow hK₁ hη.le]
theorem half_power_of_quadratic_bound {x B S η : ℝ}
    (hx : 0 ≤ x) (hB : 0 ≤ B) (hS : 0 ≤ S) (hη : 0 ≤ η) (h : x ≤ B*S^2) :
    x^(η/2) ≤ B^(η/2)*S^η := by
  refine (rpow_le_rpow hx h (div_nonneg hη (by norm_num))).trans_eq ?_
  rw [mul_rpow hB (sq_nonneg S),← rpow_natCast_mul hS]
  congr 2
  push_cast
  ring
end
end H1.ShortC2
end
/- H1ABackGramJacobian -/
section
noncomputable section
namespace H1Head.BFI
theorem gramMobius_coordinates {a b c d x y : ℝ}
    (hc : 0 < c) (hy : 0 < y) (hdet : a * d - b * c = 1) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))
    let ξ := c * x + d
    let D := ξ ^ 2 + (c * y) ^ 2
    x = (ξ - d) / c ∧ w.re = a / c - ξ / (c * D) ∧ w.im = y / D := by
  dsimp only
  let ξ := c * x + d
  let D := ξ ^ 2 + (c * y) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzr : z.re = x := by simp [z, Complex.mul_re]
  have hzi : z.im = y := by simp [z, Complex.mul_im]
  let v : ℂ := (a : ℂ) * z + (b : ℂ)
  let t : ℂ := (c : ℂ) * z + (d : ℂ)
  have hvr : v.re = a * x + b := by simp [v, Complex.mul_re, hzr]
  have hvi : v.im = a * y := by simp [v, Complex.mul_im, hzi]
  have htr : t.re = ξ := by simp [t, ξ, Complex.mul_re, hzr]
  have hti : t.im = c * y := by simp [t, Complex.mul_im, hzi]
  have hn : Complex.normSq t = D := by
    rw [Complex.normSq_apply, htr, hti]
    simp only [D, pow_two]
  change x = (ξ - d) / c ∧ (v / t).re = a / c - ξ / (c * D) ∧
    (v / t).im = y / D
  refine ⟨?_, ?_, ?_⟩
  · apply (eq_div_iff hc.ne').2
    dsimp [ξ]
    ring
  · rw [Complex.div_re, hvr, hvi, htr, hti, hn, ← add_div]
    have h : ((a * x + b) * ξ + (a * y) * (c * y)) * c = a * D - ξ := by
      dsimp [ξ, D]
      linear_combination -(c * x + d) * hdet
    calc
      _ = (((a * x + b) * ξ + a * y * (c * y)) * c) / (c * D) := by
        field_simp [hc.ne', hD.ne']
        <;> ring
      _ = _ := by
        rw [h]
        field_simp [hc.ne', hD.ne']
        <;> ring
  · rw [Complex.div_im, hvi, htr, hvr, hti, hn, ← sub_div]
    congr 1
    dsimp [ξ]
    linear_combination y * hdet
def gramSecondHeight (A B ξ : ℝ) : ℝ :=
  A / (ξ ^ 2 + B ^ 2)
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
/- H1CShortC2PoincareRows -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Set MeasureTheory
open scoped MatrixGroups
namespace H1.ShortC2
def positiveCuspRow (p : Fin 2 → ℤ) : Prop :=
  0 < p 0 ∨ p 0 = 0 ∧ p 1 = 1
theorem same_bottom_row_iff {A B : SL(2, ℤ)} :
    A 1 = B 1 ↔ ∃ k : ℤ, A = T ^ k * B := by
  constructor
  · intro h
    let g : SL(2, ℤ) := A * B⁻¹
    have hrow : g 1 = ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
      calc
        g 1 = (B * B⁻¹ : SL(2, ℤ)) 1 := by
          funext j
          simp only [g, coe_mul, Matrix.mul_apply, h]
        _ = _ := by rw [mul_inv_cancel]
    have hc : g 1 0 = 0 := by have hh := congrFun hrow 0; simpa using hh
    have hd : g 1 1 = 1 := by have hh := congrFun hrow 1; simpa using hh
    have ha : g 0 0 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc, hd] at hh
      simpa only [mul_one, mul_zero, sub_zero] using hh
    have hg : g = T ^ (g 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow,
          show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    refine ⟨g 0 1, ?_⟩
    rw [← hg]
    simp [g, mul_assoc]
  · rintro ⟨k, rfl⟩
    funext j
    fin_cases j <;>
      simp [coe_mul, coe_T_zpow, Matrix.mul_fin_two,
        show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
theorem gamma0_bottom_row_realized {q : ℕ} {p : Fin 2 → ℤ}
    (hp : IsCoprime (p 0) (p 1)) (hq : (q : ℤ) ∣ p 0) :
    ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma0 q ∧ g 1 = p := by
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj hp
  refine ⟨g, ?_, hg⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [hg] using hq
theorem gamma0_has_positive_row {q : ℕ} (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    ∃ g' : SL(2, ℤ), g' ∈ CongruenceSubgroup.Gamma0 q ∧
      positiveCuspRow (g' 1) ∧ ∀ z : ℍ, g' • z = g • z := by
  have hgneg : -g ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem] at hg ⊢
    simpa using congrArg Neg.neg hg
  rcases lt_trichotomy 0 (g 1 0) with hc | hc | hc
  · exact ⟨g, hg, Or.inl hc, fun _ => rfl⟩
  · have hd : g 0 0 * g 1 1 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero, sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨g, hg, Or.inr ⟨hc.symm, hd⟩, fun _ => rfl⟩
    · exact ⟨-g, hgneg, Or.inr (by simp [hc.symm, hd]), ModularGroup.SL_neg_smul g⟩
  · exact ⟨-g, hgneg, Or.inl (by simpa using neg_pos.mpr hc), ModularGroup.SL_neg_smul g⟩
def translationStrip : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}
theorem measurable_translationStrip : MeasurableSet translationStrip := by
  exact (measurableSet_le measurable_const continuous_re.measurable).inter
    (measurableSet_lt continuous_re.measurable measurable_const)
theorem existsUnique_zpow_translate_mem_strip (z : ℍ) :
    ∃! k : ℤ, T ^ k • z ∈ translationStrip := by
  let k : ℤ := -⌊z.re⌋
  have hk : T ^ k • z ∈ translationStrip := by
    change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1
    rw [ModularGroup.re_T_zpow_smul]
    have h₁ := Int.floor_le z.re
    have h₂ := Int.lt_floor_add_one z.re
    dsimp [k]
    push_cast
    constructor <;> linarith
  refine ⟨k, hk, fun n hn => ?_⟩
  change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1 at hk
  change 0 ≤ (T ^ n • z).re ∧ (T ^ n • z).re < 1 at hn
  rw [ModularGroup.re_T_zpow_smul] at hk hn
  have h₁ : ((n:ℝ)-(k:ℝ)) < 1 := by linarith [hk.1, hn.2]
  have h₂ : ((k:ℝ)-(n:ℝ)) < 1 := by linarith [hn.1, hk.2]
  have h₁' : n-k < (1:ℤ) := by exact_mod_cast h₁
  have h₂' : k-n < (1:ℤ) := by exact_mod_cast h₂
  omega
theorem bottom_row_height_bounds (g : SL(2, ℤ)) (z : ℍ) {lo hi : ℝ} (hlo : 0 < lo)
    (hzlo : lo ≤ z.im) (hzhi : z.im ≤ hi) (hglo : lo ≤ (g • z).im) :
    |(g 1 0 : ℝ)| ≤ Real.sqrt (hi/lo)/lo ∧
      |(g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)| ≤ Real.sqrt (hi/lo) := by
  have hD : Complex.normSq (denom g z) ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    calc
      _ ≤ Complex.normSq (denom g z) * (g • z).im :=
        mul_le_mul_of_nonneg_left hglo (Complex.normSq_nonneg _)
      _ = z.im := by
        rw [ModularGroup.im_smul_eq_div_normSq, mul_comm,
          div_mul_cancel₀ _ (normSq_denom_pos g z.im_ne_zero).ne']
      _ ≤ _ := hzhi
  have he : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 + ((g 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [he] at hD
  have hc : |(g 1 0 : ℝ)*z.im| ≤ Real.sqrt (hi/lo) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))])
  rw [abs_mul, abs_of_pos z.im_pos] at hc
  refine ⟨(le_div_iff₀ hlo).2
    ((mul_le_mul_of_nonneg_left hzlo (abs_nonneg _)).trans hc), ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.im)])
end H1.ShortC2
end
/- H1CShortC2PoincareGroup -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MeasureTheory MeasureTheory.Measure Set
open scoped MatrixGroups Pointwise
namespace H1.ShortC2
noncomputable def modularAct : SL(2, ℤ) →* Equiv.Perm ℍ :=
  MulAction.toPermHom (SL(2, ℤ)) ℍ
noncomputable abbrev EffectiveModularGroup := modularAct.range
noncomputable def effectiveModularHom : SL(2, ℤ) →* EffectiveModularGroup :=
  modularAct.rangeRestrict
theorem effectiveModularHom_surjective : Surjective effectiveModularHom :=
  modularAct.rangeRestrict_surjective
instance : Countable EffectiveModularGroup := by
  have : Countable (SL(2, ℤ)) := by
    apply Function.Injective.countable (f := fun A : SL(2, ℤ) => fun i j : Fin 2 => A i j)
    exact fun _ _ e => Subtype.ext e
  exact effectiveModularHom_surjective.countable
theorem effectiveModular_smul (A : SL(2, ℤ)) (z : ℍ) :
    effectiveModularHom A • z = A • z := rfl
instance : MeasurableConstSMul EffectiveModularGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change Measurable fun z : ℍ => (A : GL (Fin 2) ℝ) • z
    exact measurable_const_smul _
instance : SMulInvariantMeasure EffectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g s hs := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change volume ((fun z : ℍ => (A : GL (Fin 2) ℝ) • z) ⁻¹' s) = volume s
    exact (measurePreserving_smul (A : GL (Fin 2) ℝ) volume).measure_preimage
      hs.nullMeasurableSet
private theorem complex_volume_re_eq_zero (r : ℝ) :
    (volume : Measure ℂ) {z | z.re = r} = 0 := by
  have he : {z : ℂ | z.re = r} =
      Complex.measurableEquivRealProd ⁻¹' ({r} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton r).prod MeasurableSet.univ).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) ({r} ×ˢ (univ : Set ℝ)) = 0
  simp
private theorem upperHalfPlane_volume_image_null {s : Set ℍ} {t : Set ℂ}
    (hst : UpperHalfPlane.coe '' s ⊆ t) (ht : (volume : Measure ℂ) t = 0) :
    (volume : Measure ℍ) s = 0 := by
  have hn := measure_mono_null hst ht
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_eq_zero.2 hn,
    lintegral_zero_measure]
theorem modular_domain_boundary_null : (volume : Measure ℍ) (fd \ fdo) = 0 := by
  let boundary : Set ℂ :=
    (Metric.sphere 0 1 ∪ {z | z.re = 1 / 2}) ∪ {z | z.re = -(1 / 2)}
  have hb : (volume : Measure ℂ) boundary = 0 := by
    have hb₁ : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 :=
      addHaar_sphere (volume : Measure ℂ) _ _
    exact measure_union_null (measure_union_null hb₁ (complex_volume_re_eq_zero _))
      (complex_volume_re_eq_zero _)
  apply upperHalfPlane_volume_image_null _ hb
  rintro _ ⟨z, hz, rfl⟩
  have hD : 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ (1:ℝ)/2 := hz.1
  have ho : ¬ (1 < Complex.normSq (z : ℂ) ∧ |z.re| < (1:ℝ)/2) := hz.2
  by_cases hn : 1 < Complex.normSq (z : ℂ)
  · have h : |z.re| = (1:ℝ)/2 :=
      le_antisymm hD.2 (not_lt.mp fun h => ho ⟨hn,h⟩)
    by_cases hzpos : 0 ≤ z.re
    · exact Or.inl (Or.inr (by simpa [abs_of_nonneg hzpos] using h))
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge hzpos)] at h
        change z.re = -(1/2)
        linarith)
  · refine Or.inl (Or.inl ?_)
    have he : Complex.normSq (z : ℂ) = 1 := le_antisymm (not_lt.mp hn) hD.1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (z : ℂ)]
theorem effectiveModularFundamentalDomain :
    IsFundamentalDomain EffectiveModularGroup fdo (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    ?_ ?_ (fun g => (measurePreserving_smul g volume).quasiMeasurePreserving)
  · have hnull : (volume : Measure ℍ) (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro g
      rw [measure_smul, modular_domain_boundary_null]
    have hae : ∀ᵐ z ∂(volume : Measure ℍ), z ∉ (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
    exact hae.mono fun z hz => by
      obtain ⟨A, hA⟩ := exists_smul_mem_fd z
      let g := effectiveModularHom A
      refine ⟨g, ?_⟩
      by_contra hn
      have hB : g • z ∈ fd \ fdo := ⟨hA, hn⟩
      exact hz (Set.mem_iUnion.2 ⟨g⁻¹, g • z, hB, inv_smul_smul _ _⟩)
  · intro g hg
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hg_z
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    have hAz : A • z ∈ fdo := by
      change g • z ∈ fdo at hg_z
      rw [← hA, effectiveModular_smul] at hg_z
      exact hg_z
    have he := eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hAz
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change g • w = w
    rw [← hA, effectiveModular_smul]
    rcases he with h | h <;> simp [h]
noncomputable def effectiveGamma0 (q : ℕ) : Subgroup EffectiveModularGroup :=
  (CongruenceSubgroup.Gamma0 q).map effectiveModularHom
noncomputable def integerTranslation : Multiplicative ℤ →* SL(2, ℤ) where
  toFun k := T ^ k.toAdd
  map_one' := by simp
  map_mul' k j := by
    change T ^ (k.toAdd+j.toAdd) = T ^ k.toAdd * T ^ j.toAdd
    exact zpow_add _ _ _
theorem integerTranslation_mem_gamma0 (q : ℕ) (k : Multiplicative ℤ) :
    integerTranslation k ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [integerTranslation, coe_T_zpow]
noncomputable def effectiveTranslation (q : ℕ) :
    Multiplicative ℤ →* effectiveGamma0 q :=
  (effectiveModularHom.comp integerTranslation).codRestrict (effectiveGamma0 q)
    (fun k => ⟨integerTranslation k, integerTranslation_mem_gamma0 q k, rfl⟩)
noncomputable def translationSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  (effectiveTranslation q).range
theorem translationStrip_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (translationSubgroup q) translationStrip (volume : Measure ℍ) := by
  apply IsFundamentalDomain.mk' measurable_translationStrip.nullMeasurableSet
  intro z
  obtain ⟨k, hk, huniq⟩ := existsUnique_zpow_translate_mem_strip z
  let g := (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
  refine ⟨g, ?_, ?_⟩
  · change T ^ k • z ∈ translationStrip
    exact hk
  · intro h hh
    obtain ⟨j, rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
    change T ^ j.toAdd • z ∈ translationStrip at hh
    have hj : j.toAdd = k := huniq _ hh
    change (effectiveTranslation q).rangeRestrict j =
      (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
    exact congrArg (fun n : ℤ => (effectiveTranslation q).rangeRestrict
      (Multiplicative.ofAdd n)) hj
end H1.ShortC2
end
/- H1CShortC2PoincareCosets -/
section
open Function
namespace H1.ShortC2
variable {G : Type*} [Group G]
noncomputable def poincareCosetRep (H : Subgroup G) (i : G ⧸ H) : G := i.out⁻¹
theorem poincareCosetRep_index (H : Subgroup G) (h : H) (i : G ⧸ H) :
    QuotientGroup.mk (((h : G)*poincareCosetRep H i)⁻¹) = i := by
  rw [poincareCosetRep, mul_inv_rev, inv_inv,
    QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property), QuotientGroup.out_eq']
theorem poincareCosetRep_bijective (H : Subgroup G) :
    Bijective (fun p : H × (G ⧸ H) => (p.1 : G)*poincareCosetRep H p.2) := by
  constructor
  · rintro ⟨h,i⟩ ⟨k,j⟩ he
    have hidx : i = j := (poincareCosetRep_index H h i).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H)) he).trans
        (poincareCosetRep_index H k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    refine ⟨⟨h, QuotientGroup.mk g⁻¹⟩, ?_⟩
    simp [poincareCosetRep, hh, mul_inv_rev, ← mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareUnfold -/
section
open Function Set MeasureTheory
open scoped Pointwise ENNReal
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
def translatedDomain (r : ι → G) (D : Set X) : Set X := ⋃ i, r i • D
theorem translatedDomain_isFundamentalDomain (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2) :
    IsFundamentalDomain H (translatedDomain r D) μ where
  nullMeasurableSet := .iUnion (fun i => hD.nullMeasurableSet_smul (r i))
  ae_covers := hD.ae_covers.mono fun x ⟨g, hg⟩ => by
    obtain ⟨⟨h,i⟩, he⟩ := hr.surjective g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    have hh : (h⁻¹ : H) • x = r i • (g • x) := calc
      _ = (h⁻¹ : H) • (g⁻¹ • (g • x)) := by rw [inv_smul_smul]
      _ = _ := by
        change ((h : G)⁻¹) • (g⁻¹ • (g • x)) = _
        rw [← he]
        simp [mul_smul]
    rw [hh]
    exact ⟨g • x, hg, rfl⟩
  aedisjoint := by
    intro h k hne
    change AEDisjoint μ ((h : G) • ⋃ i, r i • D) ((k : G) • ⋃ i, r i • D)
    simp only [smul_set_iUnion, smul_smul, AEDisjoint.iUnion_left_iff,
      AEDisjoint.iUnion_right_iff]
    intro i j
    apply hD.aedisjoint
    intro hEq
    have hpair : (h, j) = (k, i) := hr.injective hEq
    exact hne (congrArg Prod.fst hpair)
private theorem translatedDomain_pairwise {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X} (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Injective fun p : H × ι => (p.1 : G)*r p.2) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro hEq
  have hp : ((1 : H),i) = ((1 : H),j) := hr (by simpa using hEq)
  exact hij (congrArg Prod.snd hp)
theorem poincare_lintegral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (F : X → ℝ≥0∞) (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in S, F x ∂μ) = ∑' i, ∫⁻ x in D, F (r i • x) ∂μ := by
  calc
    _ = ∫⁻ x in translatedDomain r D, F x ∂μ :=
      hS.setLIntegral_eq (translatedDomain_isFundamentalDomain H r hD hr) F hF
    _ = ∑' i, ∫⁻ x in r i • D, F x ∂μ :=
      lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) F
    _ = _ := tsum_congr fun i =>
      ((measurePreserving_smul (r i) μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) _ _).symm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem poincare_integral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    {F : X → E} (hF : ∀ (h : H) x, F (h • x) = F x)
    (hInt : IntegrableOn F S μ) :
    (∫ x in S, F x ∂μ) = ∑' i, ∫ x in D, F (r i • x) ∂μ := by
  have hd := translatedDomain_isFundamentalDomain H r hD hr
  have hInt' : IntegrableOn F (translatedDomain r D) μ :=
    (hS.integrableOn_iff hd hF).1 hInt
  calc
    _ = ∫ x in translatedDomain r D, F x ∂μ := hS.setIntegral_eq hd hF
    _ = ∑' i, ∫ x in r i • D, F x ∂μ :=
      integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) hInt'
    _ = _ := tsum_congr fun i =>
      (measurePreserving_smul (r i) μ).setIntegral_image_emb
        (measurableEmbedding_const_smul _) _ _
end H1.ShortC2
end
/- H1CShortC2PoincareNorm -/
section
open Function MeasureTheory Set
open scoped ENNReal
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
noncomputable def poincareSeries (r : ι → G) (ψ : X → ℂ) (z : X) : ℂ :=
  ∑' i, ψ (r i • z)
noncomputable def poincareDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)
theorem measurable_poincareDensity : Measurable poincareDensity := by
  unfold poincareDensity
  fun_prop
private theorem norm_sum_sq_le {s : Finset ι} (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa [mul_comm] using hh
theorem poincareDensity_le_of_finite_overlap (r : ι → G) (ψ : X → ℂ)
    (z : X) {M : ℕ} (s : Finset ι) (hs : s.card ≤ M)
    (hz : ∀ i ∉ s, ψ (r i • z) = 0) :
    poincareDensity (poincareSeries r ψ z) ≤
      (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) := by
  have hf : ∀ i ∉ s, poincareDensity (ψ (r i • z)) = 0 := by
    intro i hi
    simp [hz i hi, poincareDensity]
  rw [poincareSeries, tsum_eq_sum hz, tsum_eq_sum hf]
  unfold poincareDensity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (norm_sum_sq_le (s := s) (fun i => ψ (r i • z))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
theorem poincare_norm_bound (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ : X → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z)
    (M : ℕ)
    (hOverlap : ∀ z, ∃ s : Finset ι, s.card ≤ M ∧ ∀ i ∉ s, ψ (r i • z) = 0) :
    (∫⁻ z in D, poincareDensity (poincareSeries r ψ z) ∂μ) ≤
      (M : ℝ≥0∞) * ∫⁻ x in S, poincareDensity (ψ x) ∂μ := by
  have hm (i : ι) : AEMeasurable (fun z => poincareDensity (ψ (r i • z))) (μ.restrict D) :=
    (measurable_poincareDensity.comp (hψ.comp (measurable_const_smul _))).aemeasurable
  calc
    _ ≤ ∫⁻ z in D, (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) ∂μ := by
      apply lintegral_mono
      intro z
      obtain ⟨s, hs, hz⟩ := hOverlap z
      exact poincareDensity_le_of_finite_overlap r ψ z s hs hz
    _ = (M : ℝ≥0∞) * ∑' i, ∫⁻ z in D, poincareDensity (ψ (r i • z)) ∂μ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum hm]
    _ = _ := by
      rw [poincare_lintegral_unfold H r hD hS hr (fun z => poincareDensity (ψ z))
        (fun h z => by rw [hInv h z])]
end H1.ShortC2
end
/- H1CShortC2PoincareInner -/
section
open Function MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
theorem poincare_one_sided_inner (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ Φ : X → ℂ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hInvψ : ∀ (h : H) z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ (g : G) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) S μ) :
    (∫ z in D, poincareSeries r ψ z * conj (Φ z) ∂μ) =
      ∫ x in S, ψ x * conj (Φ x) ∂μ := by
  let F (z : X) := ψ z * conj (Φ z)
  let f (i : ι) (z : X) := ψ (r i • z) * conj (Φ z)
  have hF (h : H) (z : X) : F (h • z) = F z := by
    change ψ (h • z) * conj (Φ ((h : G) • z)) = _
    rw [hInvψ, hInvΦ]
  have hf (i : ι) (z : X) : f i z = F (r i • z) := by
    simp only [f, F, hInvΦ]
  have hm (i : ι) : AEStronglyMeasurable (f i) (μ.restrict D) := by
    dsimp [f]
    exact ((hψ.comp (measurable_const_smul _)).mul
      (Complex.continuous_conj.measurable.comp hΦ)).aestronglyMeasurable
  have hsum : (∑' i, ∫⁻ z in D, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hf]
    rw [← poincare_lintegral_unfold H r hD hS hr (fun z => ‖F z‖ₑ)
      (fun h z => by rw [hF h z])]
    exact ne_of_lt hInt.hasFiniteIntegral
  calc
    _ = ∫ z in D, ∑' i, f i z ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [poincareSeries, f, tsum_mul_right]
    _ = ∑' i, ∫ z in D, f i z ∂μ := integral_tsum hm hsum
    _ = _ := by
      simp_rw [hf]
      exact (poincare_integral_unfold H r hD hS hr hF hInt).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGlobal -/
section
open Function MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
instance (H : Subgroup G) : Countable (G ⧸ H) :=
  QuotientGroup.mk_surjective.countable
theorem poincareSeries_coset_invariant (H : Subgroup G) (ψ : X → ℂ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z) (g : G) (z : X) :
    poincareSeries (poincareCosetRep H) ψ (g • z) =
      poincareSeries (poincareCosetRep H) ψ z := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm (g⁻¹ : G)
  have he (i : G ⧸ H) :
      ψ (poincareCosetRep H i • (g • z)) = ψ (poincareCosetRep H (e i) • z) := by
    obtain ⟨⟨h,j⟩, hfac⟩ :=
      (poincareCosetRep_bijective H).surjective (poincareCosetRep H i * g)
    change (h : G) * poincareCosetRep H j = poincareCosetRep H i * g at hfac
    have hj : j = e i := calc
      j = QuotientGroup.mk (((h : G)*poincareCosetRep H j)⁻¹) :=
        (poincareCosetRep_index H h j).symm
      _ = QuotientGroup.mk (g⁻¹ * i.out) := by
        rw [hfac, mul_inv_rev, poincareCosetRep, inv_inv]
      _ = e i := MulAction.Quotient.mk_smul_out H g⁻¹ i
    calc
      _ = ψ ((poincareCosetRep H i * g) • z) := by rw [mul_smul]
      _ = ψ ((h : G) • (poincareCosetRep H j • z)) := by
        rw [← hfac, mul_smul]
      _ = _ := by
        change ψ (h • (poincareCosetRep H j • z)) = _
        rw [hInv, hj]
  unfold poincareSeries
  exact (tsum_congr he).trans (e.tsum_eq (fun i : G ⧸ H => ψ (poincareCosetRep H i • z)))
noncomputable def gamma0PoincareDomain (q : ℕ) : Set ℍ :=
  translatedDomain (poincareCosetRep (effectiveGamma0 q)) fdo
theorem gamma0PoincareDomain_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (effectiveGamma0 q) (gamma0PoincareDomain q) volume :=
  translatedDomain_isFundamentalDomain (effectiveGamma0 q) _
    effectiveModularFundamentalDomain (poincareCosetRep_bijective _)
noncomputable def gamma0PoincareSeries (q : ℕ) (ψ : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareSeries (poincareCosetRep (translationSubgroup q)) ψ z
theorem gamma0PoincareSeries_invariant (q : ℕ) (ψ : ℍ → ℂ)
    (hψ : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (g : effectiveGamma0 q) (z : ℍ) :
    gamma0PoincareSeries q ψ (g • z) = gamma0PoincareSeries q ψ z :=
  poincareSeries_coset_invariant (translationSubgroup q) ψ hψ g z
theorem gamma0Poincare_one_sided_inner (q : ℕ) (ψ Φ : ℍ → ℂ)
    (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hψInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hΦInv : ∀ (g : effectiveGamma0 q) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q ψ z * conj (Φ z)) =
      ∫ z in translationStrip, ψ z * conj (Φ z) :=
  poincare_one_sided_inner (translationSubgroup q) _
    (gamma0PoincareDomain_isFundamentalDomain q) (translationStrip_isFundamentalDomain q)
    (poincareCosetRep_bijective _) ψ Φ hψ hΦ hψInv hΦInv hInt
end H1.ShortC2
end
/- H1CShortC2PoincareBox -/
section
namespace H1.ShortC2
def poincareBottomBox (q : ℕ) (B lo x : ℝ) :=
  {p : ℤ × ℤ // 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
    (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*x+(p.2 : ℝ)| ≤ B}
theorem poincareBottomBox_embedding {q : ℕ} (hq : 0 < q) {B lo : ℝ} (hlo : 0 < lo)
    (x : ℝ) :
    Nonempty (poincareBottomBox q B lo x ↪
      (Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1))) := by
  classical
  let k (p : poincareBottomBox q B lo x) : ℤ := p.val.1 / (q : ℤ)
  have hk (p : poincareBottomBox q B lo x) : k p * (q : ℤ) = p.val.1 :=
    Int.ediv_mul_cancel p.property.2.1
  have hk0 (p : poincareBottomBox q B lo x) : 0 ≤ k p :=
    Int.ediv_nonneg p.property.1 (by positivity)
  have hkR (p : poincareBottomBox q B lo x) :
      ((k p).toNat : ℝ) * q = (p.val.1 : ℝ) := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg (hk0 p)]; exact hk p :
      ((k p).toNat : ℤ) * (q : ℤ) = p.val.1)
  have hkBound (p : poincareBottomBox q B lo x) :
      (k p).toNat ≤ ⌊B/(lo*q)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < lo*(q : ℝ))).2
    calc
      ((k p).toNat : ℝ) * (lo*(q:ℝ)) = (((k p).toNat : ℝ) * q) * lo := by ring
      _ = (p.val.1 : ℝ)*lo := by rw [hkR]
      _ ≤ B := (le_div_iff₀ hlo).1 p.property.2.2.1
  let leftEnd (c : ℤ) : ℝ := -(c : ℝ)*x-B
  let off (p : poincareBottomBox q B lo x) : ℤ := p.val.2-⌈leftEnd p.val.1⌉
  have hoff0 (p : poincareBottomBox q B lo x) : 0 ≤ off p := by
    have h := (abs_le.mp p.property.2.2.2).1
    have hLeft : leftEnd p.val.1 ≤ (p.val.2 : ℝ) := by
      dsimp only [leftEnd]
      linarith
    exact sub_nonneg.mpr (Int.ceil_le.mpr hLeft)
  have hoffBound (p : poincareBottomBox q B lo x) : (off p).toNat ≤ ⌈2*B⌉₊ := by
    have hcast : ((off p).toNat : ℝ) = (off p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hoff0 p)
    have hA := (abs_le.mp p.property.2.2.2).2
    have hB := Int.le_ceil (leftEnd p.val.1)
    have hle : (off p : ℝ) ≤ 2*B := by
      dsimp only [off]
      push_cast
      dsimp only [leftEnd] at hB
      linarith
    have hh : ((off p).toNat : ℝ) ≤ (⌈2*B⌉₊ : ℝ) := by
      rw [hcast]
      exact hle.trans (Nat.le_ceil (2*B))
    exact_mod_cast hh
  let code : poincareBottomBox q B lo x →
      Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1) :=
    fun p => (⟨(k p).toNat, Nat.lt_succ_of_le (hkBound p)⟩,
      ⟨(off p).toNat, Nat.lt_succ_of_le (hoffBound p)⟩)
  refine ⟨⟨code, ?_⟩⟩
  intro a b hab
  have hkNat : (k a).toNat = (k b).toNat :=
    congrArg (fun c => c.1.val) hab
  have hoffNat : (off a).toNat = (off b).toNat :=
    congrArg (fun c => c.2.val) hab
  have hki : k a = k b := by
    simpa only [Int.toNat_of_nonneg (hk0 a), Int.toNat_of_nonneg (hk0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hkNat
  have hci : a.val.1 = b.val.1 := (hk a).symm.trans
    ((congrArg (fun n : ℤ => n*(q:ℤ)) hki).trans (hk b))
  have hdi : off a = off b := by
    simpa only [Int.toNat_of_nonneg (hoff0 a), Int.toNat_of_nonneg (hoff0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hoffNat
  apply Subtype.ext
  refine Prod.ext hci ?_
  dsimp only [off] at hdi
  rw [hci] at hdi
  omega
end H1.ShortC2
end
/- H1CShortC2PoincareLayer -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
theorem effectiveGamma0_positiveLift {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ positiveCuspRow (A 1) ∧
      effectiveModularHom A = (g : EffectiveModularGroup) := by
  obtain ⟨A, hA, hAg⟩ := g.property
  obtain ⟨B, hB, hrow, hBA⟩ := gamma0_has_positive_row A hA
  refine ⟨B, hB, hrow, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (effectiveModularHom B) • z = (g : EffectiveModularGroup) • z
  rw [← hAg, effectiveModular_smul, effectiveModular_smul]
  exact hBA z
abbrev Gamma0CuspIndex (q : ℕ) := (effectiveGamma0 q) ⧸ (translationSubgroup q)
noncomputable def gamma0HeightOverlap (q : ℕ) (lo hi : ℝ) : ℕ :=
  (⌊Real.sqrt (hi/lo)/(lo*q)⌋₊+1)*(⌈2*Real.sqrt (hi/lo)⌉₊+1)
theorem gamma0Poincare_finite_overlap {q : ℕ} (hq : 0 < q)
    {lo hi : ℝ} (hlo : 0 < lo) (ψ : ℍ → ℂ)
    (hψ : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), s.card ≤ gamma0HeightOverlap q lo hi ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let a : Visible := Classical.choice hne
    let z₀ : ℍ := r a.val • z
    have hz₀ : lo ≤ z₀.im ∧ z₀.im ≤ hi := hψ _ a.property
    let g (i : Visible) := r i.val * (r a.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    let B := Real.sqrt (hi/lo)
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      have h₀ : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
      have hdiv : (q : ℤ) ∣ A i 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
      have hgeo := bottom_row_height_bounds (A i) z₀ hlo hz₀.1 hz₀.2
        (by rw [hzA i]; exact (hψ _ i.property).1)
      rw [abs_of_nonneg (by exact_mod_cast h₀ : 0 ≤ (A i 1 0 : ℝ))] at hgeo
      exact ⟨h₀,hdiv,hgeo.1,hgeo.2⟩
    let row (i : Visible) : poincareBottomBox q B lo z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r a.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r a.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) hlo z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    letI inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    have hs : s.card ≤ gamma0HeightOverlap q lo hi := by
      change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa [gamma0HeightOverlap, B] using Fintype.card_le_of_injective e he
    refine ⟨s, hs, fun i hi => ?_⟩
    by_contra hψi
    apply hi
    exact Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
theorem gamma0Poincare_layer_norm {q : ℕ} (hq : 0 < q) {lo hi : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hLayer : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) :
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q lo hi : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap hq hlo ψ hLayer)
end H1.ShortC2
end
/- H1CShortC2PoincareRowParam -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace H1.ShortC2
private theorem effectiveModularHom_eq_of_sign {A B : SL(2, ℤ)}
    (h : effectiveModularHom A = effectiveModularHom B) : A = B ∨ A = -B := by
  let z : ℍ := ⟨⟨0,2⟩, by norm_num⟩
  have hz : z ∈ fdo := by
    change 1 < Complex.normSq (⟨0,2⟩ : ℂ) ∧ |(0:ℝ)| < (1:ℝ)/2
    norm_num [Complex.normSq_apply]
  have hAB : effectiveModularHom (A * B⁻¹) = 1 := by
    rw [map_mul,map_inv,h,mul_inv_cancel]
  have hfix : (A*B⁻¹) • z = z := by rw [← effectiveModular_smul,hAB,one_smul]
  have hfix' : (A*B⁻¹) • z ∈ fdo := by simpa only [hfix] using hz
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hfix' with he | he
  · exact Or.inl (mul_inv_eq_one.mp he)
  · refine Or.inr ?_
    calc
      A = (A*B⁻¹)*B := by simp
      _ = -B := by rw [he]; simp
def Gamma0PositiveRow (q : ℕ) := {p : Fin 2 → ℤ //
  positiveCuspRow p ∧ IsCoprime (p 0) (p 1) ∧ (q : ℤ) ∣ p 0}
private theorem positiveRow_not_neg {A B : SL(2, ℤ)}
    (hA : positiveCuspRow (A 1)) (hB : positiveCuspRow (B 1)) : A ≠ -B := by
  intro h
  have h₀ : A 1 0 = -(B 1 0) := by simp [h]
  have h₁ : A 1 1 = -(B 1 1) := by simp [h]
  rcases hA with ha | ⟨ha,h'a⟩ <;> rcases hB with hb | ⟨hb,h'b⟩ <;> omega
noncomputable def gamma0MatrixImage {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : effectiveGamma0 q :=
  ⟨effectiveModularHom A, ⟨A,hA,rfl⟩⟩
noncomputable def gamma0MatrixCuspIndex {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : Gamma0CuspIndex q :=
  QuotientGroup.mk (gamma0MatrixImage A hA)⁻¹
theorem gamma0MatrixCuspIndex_eq_iff {q : ℕ} {A B : SL(2, ℤ)}
    {hA : A ∈ CongruenceSubgroup.Gamma0 q} {hB : B ∈ CongruenceSubgroup.Gamma0 q}
    (ha : positiveCuspRow (A 1)) (hb : positiveCuspRow (B 1)) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔ A 1 = B 1 := by
  have hQ : gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      gamma0MatrixImage A hA * (gamma0MatrixImage B hB)⁻¹ ∈ translationSubgroup q := by
    unfold gamma0MatrixCuspIndex
    rw [QuotientGroup.eq, inv_inv]
  rw [hQ]
  constructor
  · rintro ⟨k,hk⟩
    have hM : effectiveModularHom (T ^ k.toAdd) =
        effectiveModularHom A * (effectiveModularHom B)⁻¹ :=
      congrArg (fun g : effectiveGamma0 q => (g : EffectiveModularGroup)) hk
    have hAct : effectiveModularHom A = effectiveModularHom (T^k.toAdd*B) := by
      rw [map_mul,hM]
      simp [mul_assoc]
    have hRow : (T^k.toAdd*B : SL(2, ℤ)) 1 = B 1 := same_bottom_row_iff.2 ⟨k.toAdd,rfl⟩
    rcases effectiveModularHom_eq_of_sign hAct with he | he
    · simpa only [he] using hRow
    · have hh : positiveCuspRow ((T^k.toAdd*B : SL(2, ℤ)) 1) := hRow.symm ▸ hb
      exact (positiveRow_not_neg ha hh he).elim
  · intro he
    obtain ⟨k,hk⟩ := same_bottom_row_iff.1 he
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Subtype.ext
    change effectiveModularHom (T^k) = effectiveModularHom A * (effectiveModularHom B)⁻¹
    rw [hk,map_mul]
    simp [mul_assoc]
private theorem gamma0PositiveRow_realized {q : ℕ} (p : Gamma0PositiveRow q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ A 1 = p.val :=
  gamma0_bottom_row_realized p.property.2.1 p.property.2.2
theorem gamma0MatrixCuspIndex_evaluate {q : ℕ} {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) {ψ : ℍ → ℂ}
    (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z) (z : ℍ) :
    ψ (poincareCosetRep (translationSubgroup q) (gamma0MatrixCuspIndex A hA) • z) = ψ (A • z) := by
  let H := translationSubgroup q
  let g := gamma0MatrixImage A hA
  obtain ⟨⟨h,j⟩,he⟩ := (poincareCosetRep_bijective H).surjective g
  change (h : effectiveGamma0 q) * poincareCosetRep H j = g at he
  have hj : gamma0MatrixCuspIndex A hA = j := by
    have hj' := poincareCosetRep_index H h j
    change QuotientGroup.mk (((h : effectiveGamma0 q)*poincareCosetRep H j)⁻¹) = j at hj'
    rw [he] at hj'
    exact hj'
  have hgz : g • z = A • z := rfl
  rw [hj,← hgz,← he,mul_smul]
  exact (hInv h (poincareCosetRep H j • z)).symm
noncomputable def gamma0MatrixOfPositiveRow {q : ℕ} (p : Gamma0PositiveRow q) : SL(2, ℤ) :=
  (gamma0PositiveRow_realized p).choose
theorem gamma0MatrixOfPositiveRow_mem {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p ∈ CongruenceSubgroup.Gamma0 q :=
  (gamma0PositiveRow_realized p).choose_spec.1
theorem gamma0MatrixOfPositiveRow_row {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p 1 = p.val := (gamma0PositiveRow_realized p).choose_spec.2
end H1.ShortC2
end
/- H1TwoCuspRows -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
def cuspChangeIntegral {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) : SL(2, ℤ) :=
  ⟨!![1,-sb; (s:ℤ),(r:ℤ)*rb], by rw [Matrix.det_fin_two_of]; linarith⟩
theorem cuspChangeIntegral_inv {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    (((cuspChangeIntegral h)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(r:ℤ)*rb,sb; -(s:ℤ),1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.adjugate (!![1,-sb; (s:ℤ),(r:ℤ)*rb]) = _
  rw [Matrix.adjugate_fin_two_of, neg_neg]
theorem cuspChangeIntegral_mul_entries {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (A : SL(2, ℤ)) :
    (A*cuspChangeIntegral h : SL(2, ℤ)) 0 0 = A 0 0+(s:ℤ)*A 0 1 ∧
    (A*cuspChangeIntegral h : SL(2, ℤ)) 1 0 = A 1 0+(s:ℤ)*A 1 1 ∧
    (A*cuspChangeIntegral h : SL(2, ℤ)) 1 1 = -sb*A 1 0+(r:ℤ)*rb*A 1 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change A 0 0 * 1 + A 0 1 * s = _ ∧ A 1 0 * 1 + A 1 1 * s = _ ∧
    A 1 0 * (-sb) + A 1 1 * ((r:ℤ)*rb) = _
  refine ⟨?_,?_,?_⟩ <;> ring
theorem cuspChangeIntegral_mul_divisibilities {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma0 (r*s)) :
    (A*cuspChangeIntegral h : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 s ∧
      (r:ℤ) ∣ (A*cuspChangeIntegral h : SL(2, ℤ)) 1 1 := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hA)
  rw [Int.natCast_mul] at hk
  obtain ⟨_,hC,hD⟩ := cuspChangeIntegral_mul_entries h A
  constructor
  · rw [CongruenceSubgroup.Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,hC,hk]
    exact ⟨(r:ℤ)*k+A 1 1,by ring⟩
  · rw [hD,hk]
    exact ⟨-sb*(s:ℤ)*k+rb*A 1 1,by ring⟩
theorem cuspChangeIntegral_inv_mul_mem {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {M : SL(2, ℤ)}
    (hM : M ∈ CongruenceSubgroup.Gamma0 s) (hD : (r:ℤ) ∣ M 1 1) :
    (M*(cuspChangeIntegral h)⁻¹ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 (r*s) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hM)
  obtain ⟨e,he⟩ := hD
  rw [CongruenceSubgroup.Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_mul]
  rw [Matrix.SpecialLinearGroup.coe_mul,cuspChangeIntegral_inv,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc,he]
  exact ⟨c*rb-e,by ring⟩
private theorem gamma0MatrixCuspIndex_eq_translation {q : ℕ} {A B : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      ∃ j : ℤ, effectiveModularHom (T^j) = effectiveModularHom (A*B⁻¹) := by
  unfold gamma0MatrixCuspIndex
  rw [QuotientGroup.eq,inv_inv]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : effectiveModularHom (T ^ j.toAdd) =
        effectiveModularHom A * (effectiveModularHom B)⁻¹ :=
      congrArg (fun g : effectiveGamma0 q => (g : EffectiveModularGroup)) hj
    exact ⟨j.toAdd, by rwa [map_mul,map_inv]⟩
  · rintro ⟨j,hj⟩
    refine ⟨Multiplicative.ofAdd j, Subtype.ext ?_⟩
    change effectiveModularHom (T ^ j) = effectiveModularHom A * (effectiveModularHom B)⁻¹
    rwa [← map_inv, ← map_mul]
theorem gamma0MatrixCuspIndex_mul_right_iff {q q' : ℕ} {A B U : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q)
    (hAU : A*U ∈ CongruenceSubgroup.Gamma0 q') (hBU : B*U ∈ CongruenceSubgroup.Gamma0 q') :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      gamma0MatrixCuspIndex (A*U) hAU = gamma0MatrixCuspIndex (B*U) hBU := by
  rw [gamma0MatrixCuspIndex_eq_translation,gamma0MatrixCuspIndex_eq_translation]
  rw [show (A*U)*(B*U)⁻¹ = A*B⁻¹ by simp [mul_assoc]]
private theorem gamma0MatrixCuspIndex_eq_of_action {q : ℕ} {A B : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q)
    (h : ∀ z : ℍ, A • z = B • z) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB := by
  unfold gamma0MatrixCuspIndex
  congr 2
  exact Subtype.ext (Subtype.ext (Equiv.ext h))
abbrev TwoCuspPositiveRow (r s : ℕ) :=
  {p : Gamma0PositiveRow s // (r:ℤ) ∣ p.val 1}
def twoCuspMatrixOfRow {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) : SL(2, ℤ) :=
  gamma0MatrixOfPositiveRow p.val * (cuspChangeIntegral h)⁻¹
theorem twoCuspMatrixOfRow_mem {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) :
    twoCuspMatrixOfRow h p ∈ CongruenceSubgroup.Gamma0 (r*s) := by
  apply cuspChangeIntegral_inv_mul_mem h (gamma0MatrixOfPositiveRow_mem p.val)
  rw [gamma0MatrixOfPositiveRow_row]
  exact p.property
theorem twoCuspMatrixOfRow_mul {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) :
    twoCuspMatrixOfRow h p * cuspChangeIntegral h = gamma0MatrixOfPositiveRow p.val := by
  simp [twoCuspMatrixOfRow,mul_assoc]
private theorem exists_positive_sign (A : SL(2, ℤ)) :
    ∃ B : SL(2, ℤ), positiveCuspRow (B 1) ∧ (B = A ∨ B = -A) := by
  rcases lt_trichotomy 0 (A 1 0) with hc | hc | hc
  · exact ⟨A,Or.inl hc,Or.inl rfl⟩
  · have hd : A 0 0 * A 1 1 = 1 := by
      have hh := A.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero,sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_,hd⟩ | ⟨_,hd⟩
    · exact ⟨A,Or.inr ⟨hc.symm,hd⟩,Or.inl rfl⟩
    · exact ⟨-A,Or.inr (by simp [hc.symm,hd]),Or.inr rfl⟩
  · exact ⟨-A,Or.inl (by simpa using neg_pos.mpr hc),Or.inr rfl⟩
private theorem twoCuspRow_index_bijective {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    Bijective (fun p : TwoCuspPositiveRow r s =>
      gamma0MatrixCuspIndex (twoCuspMatrixOfRow h p) (twoCuspMatrixOfRow_mem h p)) := by
  constructor
  · intro p p' he
    have hi := (gamma0MatrixCuspIndex_mul_right_iff (U := cuspChangeIntegral h)
      (twoCuspMatrixOfRow_mem h p) (twoCuspMatrixOfRow_mem h p')
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)).1 he
    simp only [twoCuspMatrixOfRow_mul] at hi
    have hp := gamma0MatrixOfPositiveRow_row p.val
    have hp' := gamma0MatrixOfPositiveRow_row p'.val
    have hrow := (gamma0MatrixCuspIndex_eq_iff (hp.symm ▸ p.val.property.1)
      (hp'.symm ▸ p'.val.property.1)).1 hi
    exact Subtype.ext (Subtype.ext (hp.symm.trans (hrow.trans hp')))
  · intro i
    let g := poincareCosetRep (translationSubgroup (r*s)) i
    obtain ⟨A,hA,_,hact⟩ := effectiveGamma0_positiveLift g
    let M := A*cuspChangeIntegral h
    obtain ⟨hM,hD⟩ := cuspChangeIntegral_mul_divisibilities h hA
    obtain ⟨B,hBpos,hB⟩ := exists_positive_sign M
    have hBs : B ∈ CongruenceSubgroup.Gamma0 s := by
      rcases hB with rfl | rfl
      · exact hM
      · rw [CongruenceSubgroup.Gamma0_mem] at hM ⊢
        change ((M 1 0 : ℤ) : ZMod s) = 0 at hM
        simp only [coe_neg,Matrix.neg_apply,Int.cast_neg,hM,neg_zero]
    have hBr : (r:ℤ) ∣ B 1 1 := by
      rcases hB with rfl | rfl
      · exact hD
      · simpa only [coe_neg,Matrix.neg_apply] using dvd_neg.mpr hD
    have hBcop : IsCoprime (B 1 0) (B 1 1) := by
      refine ⟨-(B 0 1),B 0 0,?_⟩
      have hdet := B.det_coe
      rw [Matrix.det_fin_two] at hdet
      linear_combination hdet
    let p : TwoCuspPositiveRow r s :=
      ⟨⟨B 1,hBpos,hBcop,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        (CongruenceSubgroup.Gamma0_mem.1 hBs)⟩,hBr⟩
    have hp := gamma0MatrixOfPositiveRow_row p.val
    have hj := (gamma0MatrixCuspIndex_eq_iff (hA := gamma0MatrixOfPositiveRow_mem p.val)
      (hB := hBs) (hp.symm ▸ hBpos) hBpos).2 hp
    have hBM : gamma0MatrixCuspIndex B hBs = gamma0MatrixCuspIndex M hM := by
      apply gamma0MatrixCuspIndex_eq_of_action
      rcases hB with rfl | rfl
      · exact fun _ => rfl
      · exact ModularGroup.SL_neg_smul M
    have he := (gamma0MatrixCuspIndex_mul_right_iff (U := cuspChangeIntegral h)
      (twoCuspMatrixOfRow_mem h p) hA
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)
      hM).2 (by simpa only [twoCuspMatrixOfRow_mul] using hj.trans hBM)
    refine ⟨p,he.trans ?_⟩
    have hg : gamma0MatrixImage A hA = g := Subtype.ext hact
    rw [gamma0MatrixCuspIndex,hg]
    simpa [g] using poincareCosetRep_index (translationSubgroup (r*s)) 1 i
def twoCuspRowEquiv {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    TwoCuspPositiveRow r s ≃ Gamma0CuspIndex (r*s) :=
  Equiv.ofBijective _ (twoCuspRow_index_bijective h)
theorem twoCuspRowEquiv_apply {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma0 s)
    (hD : (r:ℤ) ∣ M 1 1) (hrow : M 1 = p.val.val) :
    twoCuspRowEquiv h p = gamma0MatrixCuspIndex (M*(cuspChangeIntegral h)⁻¹)
      (cuspChangeIntegral_inv_mul_mem h hM hD) := by
  have hp := gamma0MatrixOfPositiveRow_row p.val
  have h₁ : twoCuspMatrixOfRow h p * cuspChangeIntegral h ∈ CongruenceSubgroup.Gamma0 s := by
    rw [twoCuspMatrixOfRow_mul]
    exact gamma0MatrixOfPositiveRow_mem _
  have h₂ : M * (cuspChangeIntegral h)⁻¹ * cuspChangeIntegral h ∈ CongruenceSubgroup.Gamma0 s := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hM
  change gamma0MatrixCuspIndex (twoCuspMatrixOfRow h p) (twoCuspMatrixOfRow_mem h p) = _
  apply (gamma0MatrixCuspIndex_mul_right_iff (twoCuspMatrixOfRow_mem h p)
    (cuspChangeIntegral_inv_mul_mem h hM hD) h₁ h₂).2
  simp only [twoCuspMatrixOfRow_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact (gamma0MatrixCuspIndex_eq_iff (hp.symm ▸ p.val.property.1)
    (hrow.symm ▸ p.val.property.1)).2 (hp.trans hrow.symm)
theorem gamma0PoincareSeries_sum_twoCuspRows {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ : ℍ → ℂ}
    (hInv : ∀ k : translationSubgroup (r*s), ∀ z, ψ (k • z) = ψ z) (z : ℍ) :
    gamma0PoincareSeries (r*s) ψ z = ∑' p : TwoCuspPositiveRow r s, ψ (twoCuspMatrixOfRow h p • z) := by
  unfold gamma0PoincareSeries poincareSeries
  rw [← (twoCuspRowEquiv h).tsum_eq]
  apply tsum_congr
  intro p
  exact gamma0MatrixCuspIndex_evaluate (twoCuspMatrixOfRow_mem h p) hInv z
end
end H1.ShortC2
end
/- H1CShortC2PoincareParseval -/
section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable def poincarePhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(x : ℂ))
theorem continuous_poincarePhase (n : ℤ) : Continuous (poincarePhase n) := by
  unfold poincarePhase
  fun_prop
theorem poincarePhase_add_integer (n k : ℤ) (x : ℝ) :
    poincarePhase n (x+k) = poincarePhase n x := by
  unfold poincarePhase
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
  have he : Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(k : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (n*k) using 2
    push_cast
    ring
  rw [he, mul_one]
theorem integral_poincarePhase (n : ℤ) :
    (∫ x in (0:ℝ)..1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, poincarePhase]
  · have hc : (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold poincarePhase
    rw [integral_exp_mul_complex hc]
    have hphase : Complex.exp ((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)) = 1 := by
      simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
    simp [hn, hphase]
end H1.ShortC2
end
/- H1CShortC2PoincareRowResidue -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
namespace H1.ShortC2
theorem same_cusp_right_translation_entries (A : SL(2, ℤ)) (k : ℤ) :
    (A*T^k : SL(2, ℤ)) 0 0 = A 0 0 ∧ (A*T^k : SL(2, ℤ)) 1 0 = A 1 0 ∧
      (A*T^k : SL(2, ℤ)) 1 1 = A 1 1 + A 1 0*k := by
  simp [coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
end H1.ShortC2
end
/- H1CShortC2PoincareLattice -/
section
open MeasureTheory Set Function
namespace H1.ShortC2
private theorem latticeBand_mem_iff {c b x : ℝ} (hc : 0 < c) (k : ℤ) :
    x ∈ Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) ↔ ⌊(x-b)/c⌋ = k := by
  rw [Int.floor_eq_iff]
  simp only [mem_Ico, le_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
theorem integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℤ) (F : ℝ → ℂ) :
    (∫ ξ in Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c), F ξ) =
      c • ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c) := by
  let g (x : ℝ) := c*x+b+(k:ℝ)*c
  have himage : g '' Ico 0 1 = Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) := by
    ext ξ
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ha := mul_nonneg hc.le hx.1
      have hb := mul_lt_mul_of_pos_left hx.2 hc
      exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    · intro hξ
      let x := (ξ-(b+(k:ℝ)*c))/c
      have hx : x ∈ Ico (0:ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 hξ.1) hc.le, (div_lt_iff₀ hc).2 ?_⟩
        linarith [hξ.2]
      refine ⟨x,hx,?_⟩
      dsimp [g,x]
      field_simp
      ring
  have hd (x : ℝ) (_ : x ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g c (Ico 0 1) x := by
    exact (show HasDerivAt g c x by
      simpa [g] using (((hasDerivAt_id x).const_mul c).add_const b).add_const ((k:ℝ)*c))
      |>.hasDerivWithinAt
  have hInj : InjOn g (Ico 0 1) := by
    intro x _ y _ hxy
    apply mul_left_cancel₀ hc.ne'
    dsimp [g] at hxy
    linarith
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hd hInj,
    abs_of_pos hc, MeasureTheory.integral_smul]
theorem tsum_integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑' k : ℤ, ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c)) =
      c⁻¹ • ∫ ξ : ℝ, F ξ := by
  let B (k : ℤ) := Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c)
  have hUni : ⋃ k, B k = univ := by
    ext ξ
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊(ξ-b)/c⌋, (latticeBand_mem_iff hc _).2 rfl⟩
  have hPair : Pairwise (Disjoint on B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (((latticeBand_mem_iff hc i).1 hi).symm.trans ((latticeBand_mem_iff hc j).1 hj))
  have hInt : IntegrableOn F (⋃ k, B k) volume := hF.integrableOn
  have h := integral_iUnion (fun i => (measurableSet_Ico : MeasurableSet (B i))) hPair hInt
  rw [hUni, setIntegral_univ] at h
  calc
    _ = ∑' k : ℤ, c⁻¹ • (∫ ξ in B k, F ξ) := by
      apply tsum_congr
      intro k
      rw [integral_displacement_band hc b k F, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    _ = _ := by rw [tsum_const_smul'', ← h]
end H1.ShortC2
end
/- H1TwoCuspOrbits -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}
instance {r s : ℕ} (c : TwoCuspModulus r s) : NeZero c.val := ⟨c.property.1.ne'⟩
def twoCuspLevelUnit {r s : ℕ} (c : TwoCuspModulus r s) : (ZMod c.val)ˣ :=
  ZMod.unitOfCoprime r c.property.2.2
private theorem twoCuspResidue_exists {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 s ∧
      A 1 0 = (c.val:ℤ) ∧ A 1 1 = (r:ℤ)*((v : ZMod c.val).val:ℤ) := by
  let d := (v : ZMod c.val).val
  let p : Fin 2 → ℤ := ![(c.val:ℤ), (r:ℤ)*(d:ℤ)]
  have hcop : c.val.Coprime (r*d) := c.property.2.2.symm.mul_right
    (ZMod.val_coe_unit_coprime v).symm
  have hBez := Nat.gcd_eq_gcd_ab c.val (r*d)
  rw [hcop.gcd_eq_one] at hBez
  push_cast at hBez
  have hp : IsCoprime (p 0) (p 1) := by
    refine ⟨c.val.gcdA (r*d), c.val.gcdB (r*d), ?_⟩
    change c.val.gcdA (r*d)*(c.val:ℤ)+c.val.gcdB (r*d)*((r:ℤ)*d) = 1
    linear_combination -hBez
  have hs : (s:ℤ) ∣ p 0 := by
    change (s:ℤ) ∣ (c.val:ℤ)
    exact_mod_cast c.property.2.1
  obtain ⟨A,hA,hrow⟩ := gamma0_bottom_row_realized hp hs
  exact ⟨A,hA,congrFun hrow 0,congrFun hrow 1⟩
def twoCuspResidueMatrix {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) : SL(2, ℤ) :=
  (twoCuspResidue_exists c v).choose
theorem twoCuspResidueMatrix_spec {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    twoCuspResidueMatrix c v ∈ CongruenceSubgroup.Gamma0 s ∧
      twoCuspResidueMatrix c v 1 0 = (c.val:ℤ) ∧
      twoCuspResidueMatrix c v 1 1 = (r:ℤ)*((v : ZMod c.val).val:ℤ) :=
  (twoCuspResidue_exists c v).choose_spec
abbrev TwoCuspOrbit (r s : ℕ) := Σ c : TwoCuspModulus r s, (ZMod c.val)ˣ × ℤ
def twoCuspOrbitIntegral {r s : ℕ} (p : TwoCuspOrbit r s) : SL(2, ℤ) :=
  twoCuspResidueMatrix p.1 p.2.1 * T^((r:ℤ)*p.2.2)
theorem twoCuspOrbitIntegral_entries {r s : ℕ} (p : TwoCuspOrbit r s) :
    twoCuspOrbitIntegral p 0 0 = twoCuspResidueMatrix p.1 p.2.1 0 0 ∧
      twoCuspOrbitIntegral p 1 0 = (p.1.val:ℤ) ∧
      twoCuspOrbitIntegral p 1 1 = (r:ℤ)*(((p.2.1 : ZMod p.1.val).val:ℤ)+(p.1.val:ℤ)*p.2.2) := by
  obtain ⟨ha,hc,hd⟩ := same_cusp_right_translation_entries
    (twoCuspResidueMatrix p.1 p.2.1) ((r:ℤ)*p.2.2)
  obtain ⟨_,hc',hd'⟩ := twoCuspResidueMatrix_spec p.1 p.2.1
  refine ⟨ha,hc.trans hc',?_⟩
  rw [twoCuspOrbitIntegral,hd,hc',hd']
  ring
abbrev TwoCuspIndex (r s : ℕ) := PLift (r = 1) ⊕ TwoCuspOrbit r s
def twoCuspIndexIntegral {r s : ℕ} (p : TwoCuspIndex r s) : SL(2, ℤ) :=
  p.elim (fun _ => 1) twoCuspOrbitIntegral
private theorem twoCuspIndexIntegral_mem {r s : ℕ} (p : TwoCuspIndex r s) :
    twoCuspIndexIntegral p ∈ CongruenceSubgroup.Gamma0 s := by
  cases p with
  | inl _ => exact Subgroup.one_mem _
  | inr p =>
    change twoCuspOrbitIntegral p ∈ CongruenceSubgroup.Gamma0 s
    rw [CongruenceSubgroup.Gamma0_mem,(twoCuspOrbitIntegral_entries p).2.1,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast p.1.property.2.1
private theorem twoCuspIndexIntegral_dvd {r s : ℕ} (p : TwoCuspIndex r s) :
    (r:ℤ) ∣ twoCuspIndexIntegral p 1 1 := by
  cases p with
  | inl h => simp [h.down]
  | inr p =>
    change (r:ℤ) ∣ twoCuspOrbitIntegral p 1 1
    rw [(twoCuspOrbitIntegral_entries p).2.2]
    exact dvd_mul_right _ _
private theorem twoCuspIndexIntegral_positive {r s : ℕ} (p : TwoCuspIndex r s) :
    positiveCuspRow (twoCuspIndexIntegral p 1) := by
  cases p with
  | inl _ => exact Or.inr ⟨by simp [twoCuspIndexIntegral],by simp [twoCuspIndexIntegral]⟩
  | inr p =>
    left
    change 0 < twoCuspOrbitIntegral p 1 0
    rw [(twoCuspOrbitIntegral_entries p).2.1]
    exact_mod_cast p.1.property.1
private def twoCuspOrbitRow {r s : ℕ} (p : TwoCuspIndex r s) : TwoCuspPositiveRow r s :=
  ⟨⟨twoCuspIndexIntegral p 1,twoCuspIndexIntegral_positive p,by
    refine ⟨-(twoCuspIndexIntegral p 0 1), twoCuspIndexIntegral p 0 0, ?_⟩
    have h := (twoCuspIndexIntegral p).det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (CongruenceSubgroup.Gamma0_mem.1 (twoCuspIndexIntegral_mem p))⟩,
    twoCuspIndexIntegral_dvd p⟩
private theorem twoCuspOrbit_row_injective {r s : ℕ} (hr : 0 < r) :
    Injective (fun p : TwoCuspOrbit r s => twoCuspOrbitIntegral p 1) := by
  rintro ⟨c,v,k⟩ ⟨c',v',k'⟩ he
  have hc := congrFun he 0
  simp only [(twoCuspOrbitIntegral_entries ⟨c,v,k⟩).2.1,
    (twoCuspOrbitIntegral_entries ⟨c',v',k'⟩).2.1] at hc
  have hcc : c = c' := Subtype.ext (by exact_mod_cast hc)
  subst c'
  have hd := congrFun he 1
  simp only [(twoCuspOrbitIntegral_entries ⟨c,v,k⟩).2.2,
    (twoCuspOrbitIntegral_entries ⟨c,v',k'⟩).2.2] at hd
  have hd := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℤ) ≠ 0) hd
  have hz := congrArg (fun t : ℤ => (t : ZMod c.val)) hd
  have hv : v = v' := Units.ext (by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] using hz)
  subst v'
  have hk : k = k' := mul_left_cancel₀ (by exact_mod_cast c.property.1.ne' : (c.val:ℤ) ≠ 0)
    (add_left_cancel hd)
  subst k'
  rfl
private theorem twoCuspOrbitRow_bijective {r s : ℕ} (hr : 0 < r) :
    Bijective (@twoCuspOrbitRow r s) := by
  constructor
  · intro p p' he
    have hrow := congrArg (fun p : TwoCuspPositiveRow r s => p.val.val) he
    rcases p with p | p <;> rcases p' with p' | p'
    · rw [show p = p' from Subsingleton.elim _ _]
    · have hc := congrFun hrow 0
      change (1 : SL(2, ℤ)) 1 0 = twoCuspOrbitIntegral p' 1 0 at hc
      rw [(twoCuspOrbitIntegral_entries p').2.1] at hc
      have hpos : 0 < (p'.1.val:ℤ) := by exact_mod_cast p'.1.property.1
      simp at hc
      omega
    · have hc := congrFun hrow 0
      change twoCuspOrbitIntegral p 1 0 = (1 : SL(2, ℤ)) 1 0 at hc
      rw [(twoCuspOrbitIntegral_entries p).2.1] at hc
      have hpos : 0 < (p.1.val:ℤ) := by exact_mod_cast p.1.property.1
      simp at hc
      omega
    · exact congrArg Sum.inr (twoCuspOrbit_row_injective hr hrow)
  · rintro ⟨⟨p,hpos,hcop,hs⟩,hD⟩
    rcases hpos with hc | ⟨hc,hd⟩
    · let c : ℕ := (p 0).toNat
      have hc' : (c : ℤ) = p 0 := Int.toNat_of_nonneg hc.le
      have hc₀ : 0 < c := by exact_mod_cast (hc' ▸ hc : 0 < (c:ℤ))
      have hsc : s ∣ c := by rw [← hc'] at hs; exact_mod_cast hs
      let _ : NeZero c := ⟨hc₀.ne'⟩
      obtain ⟨d,hd⟩ := hD
      obtain ⟨a,b,hab⟩ := hcop
      have hz := congrArg (fun t : ℤ => (t : ZMod c)) hab
      change p 1 = (r:ℤ)*d at hd
      rw [← hc',hd] at hz
      have hprod : (r:ZMod c)*(d:ZMod c)*(b:ZMod c) = 1 := by
        simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,
          mul_zero,zero_add,mul_comm (b:ZMod c)] using hz
      have hR : (r:ZMod c)*((d:ZMod c)*(b:ZMod c)) = 1 := by simpa only [mul_assoc] using hprod
      have hrc : r.Coprime c := (ZMod.isUnit_iff_coprime r c).1
        (Units.mkOfMulEqOne (r:ZMod c) _ hR).isUnit
      let C : TwoCuspModulus r s := ⟨c,hc₀,hsc,hrc⟩
      have hV : (d:ZMod c)*((r:ZMod c)*(b:ZMod c)) = 1 := by
        rw [← mul_assoc, mul_comm (d:ZMod c)]
        exact hprod
      let V : (ZMod C.val)ˣ := Units.mkOfMulEqOne (d:ZMod c) _ hV
      refine ⟨Sum.inr ⟨C,V,d/(c:ℤ)⟩, Subtype.ext (Subtype.ext ?_)⟩
      funext j
      fin_cases j
      · exact (twoCuspOrbitIntegral_entries ⟨C,V,d/(c:ℤ)⟩).2.1.trans hc'
      · change twoCuspOrbitIntegral ⟨C,V,d/(c:ℤ)⟩ 1 1 = p 1
        rw [(twoCuspOrbitIntegral_entries ⟨C,V,d/(c:ℤ)⟩).2.2,hd]
        congr 1
        change (((d : ZMod c).val : ℕ) : ℤ) + (c:ℤ)*(d/(c:ℤ)) = d
        rw [ZMod.val_intCast]
        exact Int.emod_add_mul_ediv _ _
    · have hr1 : r = 1 := by
        change (r:ℤ) ∣ p 1 at hD
        rw [hd] at hD
        exact_mod_cast (Int.eq_one_of_dvd_one (by exact_mod_cast hr.le) hD)
      refine ⟨Sum.inl ⟨hr1⟩, Subtype.ext (Subtype.ext ?_)⟩
      funext j
      fin_cases j <;> simp [twoCuspOrbitRow,twoCuspIndexIntegral,hc,hd]
def twoCuspRepresentative {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : SL(2, ℤ) :=
  twoCuspIndexIntegral p * (cuspChangeIntegral h)⁻¹
theorem twoCuspRepresentative_mem {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : twoCuspRepresentative h p ∈ CongruenceSubgroup.Gamma0 (r*s) :=
  cuspChangeIntegral_inv_mul_mem h (twoCuspIndexIntegral_mem p) (twoCuspIndexIntegral_dvd p)
theorem twoCuspRepresentative_mul {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : twoCuspRepresentative h p * cuspChangeIntegral h = twoCuspIndexIntegral p := by
  simp [twoCuspRepresentative,mul_assoc]
theorem gamma0PoincareSeries_twoCusp_orbits {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ : ℍ → ℂ}
    (hInv : ∀ k : translationSubgroup (r*s), ∀ z, ψ (k • z) = ψ z) (z : ℍ) :
    gamma0PoincareSeries (r*s) ψ z = ∑' p : TwoCuspIndex r s, ψ (twoCuspRepresentative h p • z) := by
  rw [gamma0PoincareSeries_sum_twoCuspRows h hInv]
  let e : TwoCuspIndex r s ≃ TwoCuspPositiveRow r s :=
    Equiv.ofBijective _ (twoCuspOrbitRow_bijective hr)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  have hrow : (twoCuspIndexIntegral p) 1 = (e p).val.val := rfl
  have he := twoCuspRowEquiv_apply h (e p) (twoCuspIndexIntegral_mem p)
    (twoCuspIndexIntegral_dvd p) hrow
  change gamma0MatrixCuspIndex (twoCuspMatrixOfRow h (e p)) (twoCuspMatrixOfRow_mem h (e p)) =
    gamma0MatrixCuspIndex (twoCuspRepresentative h p) (twoCuspRepresentative_mem h p) at he
  rw [← gamma0MatrixCuspIndex_evaluate (twoCuspMatrixOfRow_mem h (e p)) hInv z,
    he, gamma0MatrixCuspIndex_evaluate (twoCuspRepresentative_mem h p) hInv z]
private theorem twoCuspResidue_top {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    (twoCuspResidueMatrix c v 0 0 : ZMod c.val) = (↑((twoCuspLevelUnit c * v)⁻¹) : ZMod c.val) := by
  let A := twoCuspResidueMatrix c v
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hdet
  obtain ⟨_,hc,hd⟩ := twoCuspResidueMatrix_spec c v
  change A 1 0 = _ at hc
  change A 1 1 = _ at hd
  rw [hc,hd] at hdet
  have h := congrArg (fun x : ℤ => (x:ZMod c.val)) hdet
  have hv : (A 0 0 : ZMod c.val) * ((twoCuspLevelUnit c * v : (ZMod c.val)ˣ) : ZMod c.val) = 1 := by
    simpa only [Units.val_mul,twoCuspLevelUnit,ZMod.coe_unitOfCoprime,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_one,ZMod.natCast_self,ZMod.natCast_zmod_val,mul_zero,sub_zero] using h
  calc
    _ = (A 0 0 : ZMod c.val) * (((twoCuspLevelUnit c * v : (ZMod c.val)ˣ) : ZMod c.val) *
        (↑((twoCuspLevelUnit c * v)⁻¹) : ZMod c.val)) := by
      rw [← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    _ = _ := by rw [← mul_assoc,hv,one_mul]
theorem twoCusp_residue_sum {r s : ℕ} (c : TwoCuspModulus r s) (j n : ℤ) :
    (∑ v : (ZMod c.val)ˣ, ZMod.stdAddChar ((n:ZMod c.val)*(v:ZMod c.val)) *
      ZMod.stdAddChar ((j:ZMod c.val)*(twoCuspResidueMatrix c v 0 0 : ZMod c.val))) =
    completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n := by
  rw [completeKloosterman_eq_sum_units]
  let e : (ZMod c.val)ˣ ≃ (ZMod c.val)ˣ :=
    ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  apply Fintype.sum_equiv e
  intro v
  change ZMod.stdAddChar ((n:ZMod c.val)*(v:ZMod c.val)) *
    ZMod.stdAddChar ((j:ZMod c.val)*(twoCuspResidueMatrix c v 0 0 : ZMod c.val)) =
      ZMod.stdAddChar ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)*(↑v⁻¹ : ZMod c.val) +
        (n:ZMod c.val)*(↑(v⁻¹)⁻¹ : ZMod c.val))
  rw [twoCuspResidue_top,_root_.mul_inv_rev,Units.val_mul,inv_inv,AddChar.map_add_eq_mul,
    mul_assoc (j:ZMod c.val),mul_comm (↑v⁻¹ : ZMod c.val),mul_comm]
end
end H1.ShortC2
end
/- H1ASpectrumCuspRows -/
section
open Matrix
open scoped Matrix
open CongruenceSubgroup
namespace H1Head.Spectrum
theorem gamma0_cusp_rows {r s : ℕ} {g : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hg : g ∈ Gamma0 (r*s)) :
    ∃ k : ℤ,
      g 1 0 = (r : ℤ)*s*k ∧
      (g 0 0 + (s : ℤ)*g 0 1)*g 1 1 -
        (s : ℤ)*((r : ℤ)*k+g 1 1)*g 0 1 = 1 ∧
      g 1 1 ≡ (r : ℤ)*k+g 1 1 [ZMOD (r : ℤ)] := by
  have hz := Gamma0_mem.mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) (r*s)).mp hz
  have hk' : g 1 0 = (r : ℤ)*s*k := by simpa only [Int.natCast_mul] using hk
  have hdet : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe g
  refine ⟨k,hk',?_,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
  rw [hk'] at hdet
  linear_combination hdet
end H1Head.Spectrum
end
/- H1ASpectrumCuspNormalizer -/
section
open Matrix CongruenceSubgroup
open scoped Matrix
namespace H1Head.Spectrum
def cuspAtkinIntegral (r s : ℕ) (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(r : ℤ)*a,b; (r : ℤ)*s*c,(r : ℤ)*d]
theorem cuspAtkinIntegral_det {r s : ℕ} {a b c d : ℤ}
    (h : (r : ℤ)*a*d-(s : ℤ)*b*c=1) : (cuspAtkinIntegral r s a b c d).det = r := by
  rw [cuspAtkinIntegral,det_fin_two_of]
  linear_combination (r : ℤ)*h
theorem cuspAtkinIntegral_intertwines {r s : ℕ} {a b c d : ℤ} (hr : 0 < r)
    (h : (r : ℤ)*a*d-(s : ℤ)*b*c=1)
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hg : g ∈ Gamma0 (r*s)) :
    ∃ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ, g' ∈ Gamma0 (r*s) ∧
      cuspAtkinIntegral r s a b c d * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (g' : Matrix (Fin 2) (Fin 2) ℤ) * cuspAtkinIntegral r s a b c d := by
  let M := cuspAtkinIntegral r s a b c d
  let N := cuspAtkinIntegral r s d (-b) (-c) a
  let A := g 0 0
  let B := g 0 1
  let D := g 1 1
  have hr₀ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨C,hC,_⟩ := gamma0_cusp_rows hg
  have hrow : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![A,B; (r : ℤ)*s*C,D] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,D,hC]
  let P := d*((r : ℤ)*a*A+b*(r : ℤ)*s*C)-s*c*((r : ℤ)*a*B+b*D)
  let Q := a*((r : ℤ)*a*B+b*D)-b*(a*A+b*s*C)
  let U := d*(c*A+(r : ℤ)*d*C)-c*(s*c*B+d*D)
  let V := a*((r : ℤ)*s*c*B+(r : ℤ)*d*D)-b*s*(c*A+(r : ℤ)*d*C)
  let G : Matrix (Fin 2) (Fin 2) ℤ := !![P,Q; (r : ℤ)*s*U,V]
  have hNM : N*M = (r : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N,M,cuspAtkinIntegral,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination (r : ℤ)*h | ring
  have hprod : M*(g : Matrix (Fin 2) (Fin 2) ℤ)*N = (r : ℤ) • G := by
    rw [hrow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,N,G,P,Q,U,V,cuspAtkinIntegral,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hinter : M*(g : Matrix (Fin 2) (Fin 2) ℤ) = G*M := by
    have hh : (r : ℤ) • (M*(g : Matrix (Fin 2) (Fin 2) ℤ)) = (r : ℤ) • (G*M) := calc
      _ = (M*(g : Matrix (Fin 2) (Fin 2) ℤ))*((r : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
        rw [Matrix.mul_smul,mul_one]
      _ = (M*(g : Matrix (Fin 2) (Fin 2) ℤ))*(N*M) := by rw [hNM]
      _ = _ := by rw [← mul_assoc,hprod,Matrix.smul_mul]
    ext i j
    have hh' := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℤ => H i j) hh
    change (r : ℤ)*(M*(g : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      (r : ℤ)*(G*M) i j at hh'
    exact mul_left_cancel₀ hr₀ hh'
  have hM : M.det = r := cuspAtkinIntegral_det h
  have hG : G.det = 1 := by
    have hh := congrArg Matrix.det hinter
    rw [Matrix.det_mul,Matrix.det_mul,hM,Matrix.SpecialLinearGroup.det_coe,mul_one] at hh
    exact mul_right_cancel₀ hr₀ (by simpa only [one_mul] using hh.symm)
  let g' : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨G,hG⟩
  refine ⟨g',Gamma0_mem.mpr ?_,hinter⟩
  change (((r : ℤ)*s*U : ℤ) : ZMod (r*s)) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r*s)).2
  exact ⟨U,by push_cast; ring⟩
end H1Head.Spectrum
end
/- H1ABackCuspAction -/
section
noncomputable section
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane MeasureTheory
open scoped Matrix MatrixGroups Pointwise
namespace H1Head.Spectrum
def cuspAtkinSL {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) : SL(2, ℝ) :=
  ⟨(Real.sqrt (r : ℝ))⁻¹ •
      ((Int.castRingHom ℝ).mapMatrix (cuspAtkinIntegral r s a b c d)), by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Matrix.det_smul, Fintype.card_fin, ← (Int.castRingHom ℝ).map_det,
      cuspAtkinIntegral_det h, inv_pow, Real.sq_sqrt hrR.le]
    change (r : ℝ)⁻¹ * (r : ℝ) = 1
    exact inv_mul_cancel₀ hrR.ne'⟩
private def cuspLift (g : SL(2, ℤ)) : SL(2, ℝ) :=
  (g : SL(2, ℝ))
private theorem cuspLift_smul (g : SL(2, ℤ)) (z : ℍ) :
    cuspLift g • z = g • z := by
  have hentry (i j : Fin 2) : cuspLift g i j = algebraMap ℤ ℝ (g i j) := by
    change ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j = _
    rw [Matrix.SpecialLinearGroup.coe_matrix_coe]
    rfl
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp only [hentry, Algebra.algebraMap_self, RingHom.id_apply]
theorem cuspAtkinSL_smul_intertwines {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (r * s)) :
    ∃ g' : SL(2, ℤ), g' ∈ Gamma0 (r * s) ∧
      ∀ z : ℍ, cuspAtkinSL hr h • (g • z) = g' • (cuspAtkinSL hr h • z) := by
  obtain ⟨g', hg', hInt⟩ := cuspAtkinIntegral_intertwines hr h hg
  let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin 2)
  have hReal := congrArg φ hInt
  rw [map_mul, map_mul] at hReal
  have hSL : cuspAtkinSL hr h * cuspLift g = cuspLift g' * cuspAtkinSL hr h := by
    apply Subtype.ext
    change ((Real.sqrt (r : ℝ))⁻¹ • φ (cuspAtkinIntegral r s a b c d)) * φ g.val =
      φ g'.val * ((Real.sqrt (r : ℝ))⁻¹ • φ (cuspAtkinIntegral r s a b c d))
    rw [Matrix.smul_mul, Matrix.mul_smul, hReal]
  refine ⟨g', hg', fun z => ?_⟩
  calc
    _ = (cuspAtkinSL hr h * cuspLift g) • z := by rw [mul_smul, cuspLift_smul]
    _ = (cuspLift g' * cuspAtkinSL hr h) • z := by rw [hSL]
    _ = _ := by rw [mul_smul, cuspLift_smul]
theorem cuspRealSL_continuous (A : SL(2, ℝ)) : Continuous (fun z : ℍ => A • z) :=
  continuous_const_smul (A : GL (Fin 2) ℝ)
theorem cuspRealSL_gram_coordinates (A : SL(2, ℝ)) (z : ℍ) (hc : 0 < A 1 0) :
    let ξ := A 1 0 * z.re + A 1 1
    let D := ξ ^ 2 + (A 1 0 * z.im) ^ 2
    z.re = (ξ - A 1 1) / A 1 0 ∧
      (A • z).re = A 0 0 / A 1 0 - ξ / (A 1 0 * D) ∧
      (A • z).im = z.im / D := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe A
  have hcoords := H1Head.BFI.gramMobius_coordinates (x := z.re) (y := z.im) hc z.im_pos hdet
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = (z : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hw : (↑(A • z) : ℂ) =
      ((↑(A 0 0) : ℂ) * (z : ℂ) + (↑(A 0 1) : ℂ)) /
        ((↑(A 1 0) : ℂ) * (z : ℂ) + (↑(A 1 1) : ℂ)) :=
    UpperHalfPlane.coe_specialLinearGroup_apply A z
  dsimp only at hcoords ⊢
  rw [hz, ← hw] at hcoords
  exact hcoords
private theorem cuspC2_bezout {r s : ℕ} {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) :
    (r : ℤ) * 1 * rbar - (s : ℤ) * (-sbar) * 1 = 1 := by
  simpa only [mul_one, mul_neg, sub_neg_eq_add] using h
def cuspC2Atkin {r s : ℕ} (hr : 0 < r) {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) : SL(2, ℝ) :=
  cuspAtkinSL hr (cuspC2_bezout h)
theorem cuspC2Atkin_coe {r s : ℕ} (hr : 0 < r) {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) :
    ((cuspC2Atkin hr h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt (r : ℝ), -(sbar : ℝ) / Real.sqrt (r : ℝ);
        (s : ℝ) * Real.sqrt (r : ℝ), (rbar : ℝ) * Real.sqrt (r : ℝ)] := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hroot := (Real.sqrt_pos.2 hrR).ne'
  have hsq := Real.sq_sqrt hrR.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspC2Atkin, cuspAtkinSL, cuspAtkinIntegral, RingHom.mapMatrix_apply]
  all_goals
    generalize Real.sqrt (r : ℝ) = T at hroot hsq ⊢
    try rw [← hsq]
    field_simp [hroot]
end H1Head.Spectrum
end
end
/- H1TwoCuspHorizontal -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane MeasureTheory Set
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def cuspDilationSL (r : ℕ) (hr : 0 < r) : SL(2, ℝ) :=
  ⟨!![Real.sqrt (r:ℝ),0;0,(Real.sqrt (r:ℝ))⁻¹], by
    rw [Matrix.det_fin_two_of,mul_zero,sub_zero]
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hr)).ne'⟩
private theorem cuspC2Atkin_factor {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    cuspC2Atkin hr h = (cuspChangeIntegral h : SL(2, ℝ))*cuspDilationSL r hr := by
  apply Subtype.ext
  rw [cuspC2Atkin_coe,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_matrix_coe]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hsq := Real.sq_sqrt hr'.le
  have hroot := (Real.sqrt_pos.2 hr').ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspChangeIntegral,cuspDilationSL,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  generalize Real.sqrt (r:ℝ) = t at hsq hroot ⊢
  rw [← hsq,pow_two]
  field_simp [hroot]
def twoCuspRealRepresentative {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) : SL(2, ℝ) :=
  (twoCuspRepresentative h p : SL(2, ℝ)) * cuspC2Atkin hr h
private theorem twoCuspRealRepresentative_eq {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) :
    twoCuspRealRepresentative hr h p = (twoCuspIndexIntegral p : SL(2, ℝ)) * cuspDilationSL r hr := by
  rw [twoCuspRealRepresentative,cuspC2Atkin_factor hr h,← mul_assoc]
  congr 1
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (twoCuspRepresentative h p) *
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (cuspChangeIntegral h) = _
  rw [← map_mul,twoCuspRepresentative_mul]
theorem twoCuspRealRepresentative_smul {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) (z : ℍ) :
    twoCuspRealRepresentative hr h p • z = twoCuspRepresentative h p • (cuspC2Atkin hr h • z) := by
  rw [twoCuspRealRepresentative,mul_smul]
  rfl
theorem twoCuspRealRepresentative_diagonal {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : PLift (r = 1)) :
    twoCuspRealRepresentative hr h (Sum.inl p) = 1 := by
  rw [twoCuspRealRepresentative_eq]
  obtain ⟨rfl⟩ := p
  have hu : cuspDilationSL 1 hr = 1 := by
    apply Subtype.ext
    simp [cuspDilationSL,Matrix.one_fin_two]
  change ((1 : SL(2, ℤ)) : SL(2, ℝ)) * cuspDilationSL 1 hr = 1
  rw [hu,mul_one]
  exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).map_one
def twoCuspWidth {r s : ℕ} (c : TwoCuspModulus r s) : ℝ := (c.val:ℝ)*Real.sqrt (r:ℝ)
theorem twoCuspWidth_one_le {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    1 ≤ twoCuspWidth c := by
  have hc : 1 ≤ (c.val:ℝ) := by exact_mod_cast c.property.1
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt (r:ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr
  exact one_le_mul_of_one_le_of_one_le hc hs
theorem twoCuspWidth_pos {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    0 < twoCuspWidth c := zero_lt_one.trans_le (twoCuspWidth_one_le hr c)
theorem twoCuspRealRepresentative_entries {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k : ℤ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    A 0 0 = (twoCuspResidueMatrix c v 0 0:ℝ)*Real.sqrt (r:ℝ) ∧
    A 1 0 = twoCuspWidth c ∧
    A 1 1 = ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c := by
  dsimp only
  rw [twoCuspRealRepresentative_eq]
  let M := twoCuspOrbitIntegral (⟨c,v,k⟩ : TwoCuspOrbit r s)
  let D := cuspDilationSL r hr
  change (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _ ∧
    (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _ ∧
    (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_matrix_coe,
    Matrix.mul_apply,Fin.sum_univ_two]
  change (M 0 0:ℝ)*Real.sqrt (r:ℝ)+(M 0 1:ℝ)*0 = _ ∧
    (M 1 0:ℝ)*Real.sqrt (r:ℝ)+(M 1 1:ℝ)*0 = _ ∧
    (M 1 0:ℝ)*0+(M 1 1:ℝ)*(Real.sqrt (r:ℝ))⁻¹ = _
  obtain ⟨ha,hc,hd⟩ := twoCuspOrbitIntegral_entries (⟨c,v,k⟩ : TwoCuspOrbit r s)
  change M 0 0 = _ at ha
  change M 1 0 = _ at hc
  change M 1 1 = _ at hd
  refine ⟨by simp only [ha,mul_zero,add_zero], by simp only [hc,mul_zero,add_zero,
    Int.cast_natCast,twoCuspWidth],?_⟩
  simp only [hd,mul_zero,zero_add,Int.cast_mul,Int.cast_add,Int.cast_natCast,twoCuspWidth]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let t := Real.sqrt (r:ℝ)
  have hz : t ≠ 0 := (Real.sqrt_pos.2 hr').ne'
  have ht : (r:ℝ)*t⁻¹ = t := by
    calc
      _ = (t*t)*t⁻¹ := by rw [Real.mul_self_sqrt hr'.le]
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]
  change (r:ℝ)*(((v:ZMod c.val).val:ℝ)+(c.val:ℝ)*(k:ℝ))*t⁻¹ =
    ((v:ZMod c.val).val:ℝ)*t+(k:ℝ)*((c.val:ℝ)*t)
  rw [mul_comm (r:ℝ),mul_assoc,ht]
  ring
def twoCuspOrbitPhase {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (j n : ℤ) : ℂ :=
  poincarePhase n (((v:ZMod c.val).val:ℝ)/(c.val:ℝ)) *
    poincarePhase j ((twoCuspResidueMatrix c v 0 0:ℝ)/(c.val:ℝ))
private theorem poincarePhase_fraction {c : ℕ} [NeZero c] (n a : ℤ) :
    poincarePhase n ((a:ℝ)/(c:ℝ)) = ZMod.stdAddChar ((n:ZMod c)*(a:ZMod c)) := by
  rw [poincarePhase,← Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring
theorem twoCuspOrbitPhase_sum {r s : ℕ} (c : TwoCuspModulus r s) (j n : ℤ) :
    (∑ v, twoCuspOrbitPhase c v j n) =
      completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n := by
  rw [← twoCusp_residue_sum c j n]
  apply Finset.sum_congr rfl
  intro v _
  unfold twoCuspOrbitPhase
  rw [← Int.cast_natCast, poincarePhase_fraction, poincarePhase_fraction,
    Int.cast_natCast,ZMod.natCast_zmod_val]
theorem twoCuspRealRepresentative_phase {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k j n : ℤ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    poincarePhase n (A 1 1/twoCuspWidth c) * poincarePhase j (A 0 0/twoCuspWidth c) =
      twoCuspOrbitPhase c v j n := by
  dsimp only
  obtain ⟨ha,hc,hd⟩ := twoCuspRealRepresentative_entries hr h c v k
  rw [ha,hd]
  have hs : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hc : 0 < (c.val:ℝ) := by exact_mod_cast c.property.1
  have hA (a : ℝ) : (a*Real.sqrt (r:ℝ))/twoCuspWidth c = a/c.val := by
    unfold twoCuspWidth
    field_simp
  rw [add_div,hA,hA,mul_div_cancel_right₀ _ (twoCuspWidth_pos hr c).ne',poincarePhase_add_integer]
  rfl
theorem twoCusp_horizontal_integral {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) (j n : ℤ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑ v : (ZMod c.val)ˣ, ∑' k : ℤ, twoCuspOrbitPhase c v j n *
      ∫ x in Ico (0:ℝ) 1,
        F (twoCuspWidth c*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c)) =
      (twoCuspWidth c)⁻¹ •
        (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ ξ : ℝ, F ξ) := by
  simp_rw [tsum_mul_left,tsum_integral_displacement_band (twoCuspWidth_pos hr c) _ hF]
  rw [← Finset.sum_mul,twoCuspOrbitPhase_sum]
  simp only [Complex.real_smul]
  ring
end
end H1.ShortC2
end
/- H1ABackCuspDomain -/
section
noncomputable section
open Function Matrix CongruenceSubgroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups Pointwise
namespace H1Head.Spectrum
private theorem cuspAction_intertwines_faithful {q : ℕ} {G : Type*}
    [Group G] [MulAction G ℍ] (π : Gamma0 q →* G) (hπ : Surjective π)
    (hπact : ∀ (g : Gamma0 q) (z : ℍ), π g • z = (g : SL(2, ℤ)) • z)
    (F : ℍ → ℍ)
    (hF : ∀ g : SL(2, ℤ), g ∈ Gamma0 q → ∃ k : SL(2, ℤ), k ∈ Gamma0 q ∧
      ∀ z : ℍ, F (g • z) = k • F z) :
    ∀ g : G, ∃ k : G, ∀ z : ℍ, F (g • z) = k • F z := by
  intro g
  obtain ⟨g₀, rfl⟩ := hπ g
  obtain ⟨k, hk, hrel⟩ := hF (g₀ : SL(2, ℤ)) g₀.property
  refine ⟨π ⟨k, hk⟩, fun z => ?_⟩
  rw [hπact, hπact]
  exact hrel z
theorem cuspAtkin_pullback_invariant {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    {G E : Type*} [Group G] [MulAction G ℍ]
    (π : Gamma0 (r * s) →* G) (hπ : Surjective π)
    (hπact : ∀ (g : Gamma0 (r * s)) (z : ℍ), π g • z = (g : SL(2, ℤ)) • z)
    (f : ℍ → E) (hf : ∀ (g : G) (z : ℍ), f (g • z) = f z)
    (g : G) (z : ℍ) :
    f (cuspAtkinSL hr h • (g • z)) = f (cuspAtkinSL hr h • z) := by
  obtain ⟨k, hk⟩ := cuspAction_intertwines_faithful π hπ hπact
    (fun z : ℍ => cuspAtkinSL hr h • z)
    (fun _ hg => cuspAtkinSL_smul_intertwines hr h hg) g
  rw [hk, hf]
end H1Head.Spectrum
end
end
/- H1ABackCuspPoincareDomain -/
section
noncomputable section
open Matrix CongruenceSubgroup UpperHalfPlane ModularGroup MeasureTheory
open scoped Matrix MatrixGroups Pointwise
namespace H1Head.Spectrum
def cuspEffectiveGamma0Lift (q : ℕ) : Gamma0 q →* H1.ShortC2.effectiveGamma0 q :=
  (H1.ShortC2.effectiveModularHom.comp (Gamma0 q).subtype).codRestrict
    (H1.ShortC2.effectiveGamma0 q) (fun g => ⟨g, g.property, rfl⟩)
theorem cuspEffectiveGamma0Lift_surjective (q : ℕ) :
    Function.Surjective (cuspEffectiveGamma0Lift q) := by
  intro g
  obtain ⟨h, hh, hEq⟩ := g.property
  exact ⟨⟨h, hh⟩, Subtype.ext hEq⟩
theorem cuspEffectiveGamma0Lift_smul (q : ℕ) (g : Gamma0 q) (z : ℍ) :
    cuspEffectiveGamma0Lift q g • z = (g : SL(2, ℤ)) • z := rfl
end H1Head.Spectrum
end
end
/- H1CShortC2PoincareRadial -/
section
namespace H1.ShortC2
noncomputable def poincareAngular (n : ℤ) : ℂ :=
  (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
noncomputable def poincareRadialMode (n : ℤ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ ((n.natAbs : ℝ)*p.2) * poincarePhase n p.1 / (Real.sqrt (n.natAbs : ℝ) : ℂ)
theorem continuous_poincareRadialMode (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (poincareRadialMode n φ) := by
  unfold poincareRadialMode
  exact ((hφ.comp (continuous_const.mul continuous_snd)).mul
    ((continuous_poincarePhase n).comp continuous_fst)).div_const _
end H1.ShortC2
end
/- H1CShortC2PoincareStrip -/
section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal NNReal
namespace H1.ShortC2
private theorem translationStrip_image_prod :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' translationStrip) =
      Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨hz,z.im_pos⟩
  · intro hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp.2⟩
    exact ⟨z,⟨z,hp.1,rfl⟩,rfl⟩
private theorem measurePreserving_upperHalfPlane_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := by
  exact ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
theorem integral_translationStrip_cancel_density (F : ℝ × ℝ → ℂ) :
    (∫ z in translationStrip, ((z.im ^ 2 : ℝ) : ℂ) * F (z.re,z.im)) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
  have hD : Measurable (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) := by
    refine (measurable_const.div ?_).pow_const _
    exact (continuous_im.subtype_mk _).measurable
  calc
    _ = ∫ z in translationStrip, F (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def,
        setIntegral_withDensity_eq_setIntegral_smul hD _ measurable_translationStrip]
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hY : ((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ) : ℂ) *
          ((z.im^2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
        field_simp [z.im_ne_zero]
      change (((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ)) •
        (((z.im^2 : ℝ) : ℂ)*F (z.re,z.im))) = _
      rw [Complex.real_smul, ← mul_assoc, hY, one_mul]
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip,
        F (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) :=
      (measurePreserving_upperHalfPlane_coe.setIntegral_image_emb measurableEmbedding_coe
        (fun w => F (Complex.measurableEquivRealProd w)) translationStrip).symm
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip, F (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = _ := by
      rw [← translationStrip_image_prod, ← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
        Complex.measurableEquivRealProd.measurableEmbedding F _).symm
end H1.ShortC2
end
/- H1CShortC2PoincareEnergy -/
section
open Matrix UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable def poincareEnergy (z : ℍ) (A B : ℂ →L[ℝ] ℂ) : ℂ :=
  ((z.im ^ 2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I))
private theorem realLinear_apply_complex (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := by
      apply congrArg A
      apply Complex.ext <;> simp [Complex.real_smul]
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
private theorem complexDirectional_rotation (A B : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w * conj (B w) + A (w*Complex.I) * conj (B (w*Complex.I)) =
      ((‖w‖^2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I)) := by
  rw [realLinear_apply_complex A w, realLinear_apply_complex B w,
    realLinear_apply_complex A (w*Complex.I), realLinear_apply_complex B (w*Complex.I),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring
private theorem positive_moebiusDerivative_apply {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) (w : ℂ) :
    UpperHalfPlane.smulFDeriv g z w = (g.det.val / UpperHalfPlane.denom g z ^ 2)*w := by
  have h : 0 < g.val.det := hg
  simp [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, h, mul_comm]
private theorem positive_moebiusDerivative_height {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) :
    z.im * ‖(g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2‖ = (g • z).im := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.normSq_eq_norm_sq]
  ring
theorem poincareEnergy_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) (A B : ℂ →L[ℝ] ℂ) :
    poincareEnergy z (A ∘L UpperHalfPlane.smulFDeriv g z)
      (B ∘L UpperHalfPlane.smulFDeriv g z) = poincareEnergy (g • z) A B := by
  unfold poincareEnergy
  simp only [ContinuousLinearMap.comp_apply, positive_moebiusDerivative_apply hg,
    mul_one, complexDirectional_rotation]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, positive_moebiusDerivative_height hg z]
theorem poincareEnergy_comp_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℝ F (g • z : ℍ)) (hG : DifferentiableAt ℝ G (g • z : ℍ)) :
    poincareEnergy z
      (fderiv ℝ (fun w : ℂ => F (g • UpperHalfPlane.ofComplex w : ℍ)) z)
      (fderiv ℝ (fun w : ℂ => G (g • UpperHalfPlane.ofComplex w : ℍ)) z) =
        poincareEnergy (g • z) (fderiv ℝ F (g • z : ℍ)) (fderiv ℝ G (g • z : ℍ)) := by
  let W (w : ℂ) := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hD : HasFDerivAt W (UpperHalfPlane.smulFDeriv g z) (z : ℂ) :=
    (UpperHalfPlane.hasStrictFDerivAt_smul g z).hasFDerivAt
  have hFw : HasFDerivAt F (fderiv ℝ F (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hF.hasFDerivAt
  have hGw : HasFDerivAt G (fderiv ℝ G (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hG.hasFDerivAt
  change poincareEnergy z (fderiv ℝ (F ∘ W) (z : ℂ)) (fderiv ℝ (G ∘ W) (z : ℂ)) = _
  rw [(hFw.comp (z : ℂ) hD).fderiv, (hGw.comp (z : ℂ) hD).fderiv]
  exact poincareEnergy_moebius hg z _ _
end H1.ShortC2
end
/- H1CShortC2PoincareLocal -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology
namespace H1.ShortC2
private theorem gamma0CuspIndex_eq_of_bottom_row {q : ℕ} {i j : Gamma0CuspIndex q}
    {A B : SL(2, ℤ)}
    (hA : effectiveModularHom A =
      ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup))
    (hB : effectiveModularHom B =
      ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup))
    (hrow : A 1 = B 1) : i = j := by
  obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hrow
  let h : translationSubgroup q :=
    (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
  have he : poincareCosetRep (translationSubgroup q) i =
      (h : effectiveGamma0 q)*poincareCosetRep (translationSubgroup q) j := by
    apply Subtype.ext
    change ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup) =
      effectiveModularHom (T^m) *
        ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup)
    rw [← hA, ← hB, hm, map_mul]
  have hi : QuotientGroup.mk (poincareCosetRep (translationSubgroup q) i)⁻¹ = i := by
    simpa using poincareCosetRep_index (translationSubgroup q) 1 i
  have hj := poincareCosetRep_index (translationSubgroup q) h j
  rw [← he] at hj
  exact hi.symm.trans hj
theorem gamma0Poincare_uniform_local_overlap (q : ℕ) {lo L U R : ℝ}
    (hlo : 0 < lo) (hL : 0 < L) (ψ : ℍ → ℂ)
    (hSupport : ∀ z, ψ z ≠ 0 → lo ≤ z.im) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ z : ℍ,
      (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) →
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ∃ z : ℍ,
    (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) ∧ ψ (r i • z) ≠ 0}
  have hlift (i : Visible) := effectiveGamma0_positiveLift (r i.val)
  choose A hA hpos hact using hlift
  let l := min L lo
  have hl : 0 < l := lt_min hL hlo
  let B := Real.sqrt (U/l)
  let C := B/l
  let D := B+C*R
  let box : Set (ℤ × ℤ) := Icc 0 ⌈C⌉ ×ˢ Icc (-⌈D⌉) ⌈D⌉
  have hFin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hmem (i : Visible) : (A i 1 0, A i 1 1) ∈ box := by
    obtain ⟨z, hz, hψ⟩ := i.property
    have hsmul : A i • z = r i.val • z := by
      rw [← effectiveModular_smul, hact] <;> rfl
    have hg := bottom_row_height_bounds (A i) z hl ((min_le_left _ _).trans hz.1) hz.2.1
      (by rw [hsmul]; exact (min_le_right _ _).trans (hSupport _ hψ))
    have hc0 : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
    have hd : |(A i 1 1 : ℝ)| ≤ D := by
      have hR := (abs_nonneg z.re).trans hz.2.2
      calc
        _ = |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ) - (A i 1 0 : ℝ)*z.re| := by ring_nf
        _ ≤ |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)| + |(A i 1 0 : ℝ)*z.re| := by
          simpa using abs_sub_le ((A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)) 0
            ((A i 1 0 : ℝ)*z.re)
        _ ≤ B+C*R := by
          rw [abs_mul]
          exact add_le_add hg.2 (mul_le_mul hg.1 hz.2.2 (abs_nonneg _) (by positivity))
    have hc : (A i 1 0 : ℝ) ≤ (⌈C⌉ : ℝ) :=
      (le_abs_self _).trans (hg.1.trans (Int.le_ceil _))
    have hD : -(⌈D⌉ : ℝ) ≤ (A i 1 1 : ℝ) ∧ (A i 1 1 : ℝ) ≤ (⌈D⌉ : ℝ) :=
      abs_le.mp (hd.trans (Int.le_ceil _))
    exact ⟨⟨hc0, by exact_mod_cast hc⟩, ⟨by exact_mod_cast hD.1, by exact_mod_cast hD.2⟩⟩
  let row (i : Visible) : box := ⟨(A i 1 0, A i 1 1), hmem i⟩
  have hInj : Injective row := by
    intro i j e
    apply Subtype.ext
    apply gamma0CuspIndex_eq_of_bottom_row (hact i) (hact j)
    funext k
    fin_cases k
    · exact congrArg (fun p : box => p.val.1) e
    · exact congrArg (fun p : box => p.val.2) e
  letI : Finite box := hFin
  letI : Finite Visible := Finite.of_injective row hInj
  letI inst : Fintype Visible := Fintype.ofFinite Visible
  refine ⟨(@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩, fun z hz i hi => ?_⟩
  by_contra hψ
  exact hi (Finset.mem_map.2 ⟨(⟨i,z,hz,hψ⟩ : Visible), Finset.mem_univ _, rfl⟩)
theorem gamma0Poincare_eventually_zero_outside (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z, ∀ i ∉ s,
      ψ (poincareCosetRep (translationSubgroup q) i • w) = 0 := by
  obtain ⟨s,hs⟩ := gamma0Poincare_uniform_local_overlap q hlo
    (div_pos z.im_pos (by norm_num : (0:ℝ)<2)) (U := z.im+1) (R := |z.re|+1) ψ hψ
  let O : Set ℍ := {w | z.im/2 < w.im ∧ w.im < z.im+1 ∧ |w.re| < |z.re|+1}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_re.abs continuous_const))
  have hz : z ∈ O := ⟨by linarith [z.im_pos], by linarith, by linarith⟩
  have hN : ∀ᶠ w in 𝓝 z, w ∈ O := hO.mem_nhds hz
  refine ⟨s, hN.mono fun w hw => ?_⟩
  change w ∈ O at hw
  exact hs w ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
theorem gamma0PoincareSeries_eventually_eq_finset_sum (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z,
      gamma0PoincareSeries q ψ w = ∑ i ∈ s, ψ (poincareCosetRep (translationSubgroup q) i • w) := by
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  exact ⟨s, hs.mono fun w hw => tsum_eq_sum hw⟩
end H1.ShortC2
end
/- H1CShortC2PoincareEnergyUnfold -/
section
open Filter Function MeasureTheory Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
noncomputable def poincareDifferential (F : ℍ → ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)
noncomputable def poincareEnergyDensity (F G : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareEnergy z (poincareDifferential F z) (poincareDifferential G z)
private theorem effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ ∀ z : ℍ, A • z = g • z := by
  obtain ⟨A,_,_,hA⟩ := effectiveGamma0_positiveLift g
  refine ⟨(A : GL (Fin 2) ℝ), ?_, fun z => ?_⟩
  · have hd : (A : GL (Fin 2) ℝ).det = 1 := SpecialLinearGroup.det_mapGL A
    rw [hd]
    norm_num
  · change A • z = g • z
    rw [← effectiveModular_smul, hA]
    rfl
private theorem differentiableAt_effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q)
    (ψ : ℍ → ℂ) (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (fun w : ℂ => ψ (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨A,_,hA⟩ := effectiveGamma0_pullback g
  have hs := (UpperHalfPlane.hasStrictFDerivAt_smul A z).hasFDerivAt.differentiableAt
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex)
      ((A • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by simpa [hA] using hψ
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, hA] using
    hψ'.comp (z : ℂ) hs
private theorem poincareEnergyDensity_pullback_invariant {q : ℕ} (g : effectiveGamma0 q)
    {ψ Φ : ℍ → ℂ} (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hΦ : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ w, Φ (h • w) = Φ w) :
    poincareEnergyDensity (fun w => ψ (g • w)) Φ z = poincareEnergyDensity ψ Φ (g • z) := by
  obtain ⟨A,hA,hact⟩ := effectiveGamma0_pullback g
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hψ
  have hΦ' : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hΦ
  simpa only [poincareEnergyDensity, poincareDifferential, Function.comp_def,
    UpperHalfPlane.ofComplex_apply, hact, hInvΦ] using
    poincareEnergy_comp_moebius hA z hψ' hΦ'
private theorem poincareEnergy_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℂ →L[ℝ] ℂ) (G : ℂ →L[ℝ] ℂ) (z : ℍ) :
    poincareEnergy z (∑ i ∈ s, F i) G = ∑ i ∈ s, poincareEnergy z (F i) G := by
  simp only [poincareEnergy, _root_.sum_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
theorem gamma0PoincareEnergy_density_eq_series {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z) (z : ℍ) :
    poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z =
      gamma0PoincareSeries q (poincareEnergyDensity ψ Φ) z := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have hLoc : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), ∀ i ∉ s, f i w = 0 := by
    have ht := hC.tendsto
    rw [UpperHalfPlane.ofComplex_apply] at ht
    exact ht.eventually hs
  have hD (i : Gamma0CuspIndex q) : DifferentiableAt ℝ (f i) (z : ℂ) :=
    differentiableAt_effectiveGamma0_pullback (r i) ψ z (hDiffψ (r i • z))
  have hfderiv : poincareDifferential (gamma0PoincareSeries q ψ) z =
      ∑ i ∈ s, fderiv ℝ (f i) (z : ℂ) := by
    have hsum := HasFDerivAt.fun_sum (u := s) (fun i _ => (hD i).hasFDerivAt)
    unfold poincareDifferential
    refine (hsum.congr_of_eventuallyEq (hLoc.mono fun w hw => ?_)).fderiv
    exact tsum_eq_sum hw
  have hterm (i : Gamma0CuspIndex q) :
      poincareEnergy z (fderiv ℝ (f i) (z : ℂ)) (poincareDifferential Φ z) =
        poincareEnergyDensity ψ Φ (r i • z) :=
    poincareEnergyDensity_pullback_invariant (r i) z
      (hDiffψ (r i • z)) (hDiffΦ (r i • z)) hInvΦ
  have hzero (i : Gamma0CuspIndex q) (hi : i ∉ s) :
      poincareEnergyDensity ψ Φ (r i • z) = 0 := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)
    have hdi := (hconst.congr_of_eventuallyEq (hLoc.mono fun w hw => hw i hi)).fderiv
    rw [← hterm i, hdi]
    simp [poincareEnergy]
  unfold poincareEnergyDensity
  change poincareEnergy z (poincareDifferential (gamma0PoincareSeries q ψ) z)
    (poincareDifferential Φ z) = _
  rw [hfderiv, poincareEnergy_finset_sum]
  change _ = ∑' i, poincareEnergyDensity ψ Φ (r i • z)
  rw [tsum_eq_sum hzero]
  exact Finset.sum_congr rfl fun i _ => hterm i
theorem gamma0PoincareEnergy_integrableOn {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hMeasGlobal : Measurable (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    IntegrableOn (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ) (gamma0PoincareDomain q) volume := by
  let r := poincareCosetRep (translationSubgroup q)
  let E := poincareEnergyDensity ψ Φ
  have hInv (h : translationSubgroup q) (z : ℍ) : ‖E (h • z)‖ₑ = ‖E z‖ₑ := by
    change ‖poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z)‖ₑ =
      ‖poincareEnergyDensity ψ Φ z‖ₑ
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  have hm (i : Gamma0CuspIndex q) : AEMeasurable (fun z => ‖E (r i • z)‖ₑ)
      (volume.restrict (gamma0PoincareDomain q)) :=
    ((hMeas.comp (measurable_const_smul _)).enorm).aemeasurable
  refine ⟨hMeasGlobal.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in gamma0PoincareDomain q, ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ) < ⊤
  calc
    _ ≤ ∫⁻ z in gamma0PoincareDomain q, ∑' i, ‖E (r i • z)‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ ≤ ∑' i, ‖E (r i • z)‖ₑ
      rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ z in gamma0PoincareDomain q, ‖E (r i • z)‖ₑ := lintegral_tsum hm
    _ = ∫⁻ z in translationStrip, ‖E z‖ₑ :=
      (poincare_lintegral_unfold (translationSubgroup q) r (gamma0PoincareDomain_isFundamentalDomain q)
        (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) (fun z => ‖E z‖ₑ) hInv).symm
    _ < ⊤ := hInt.hasFiniteIntegral
end H1.ShortC2
end
/- H1CShortC2PoincareRadialWeak -/
section
open Filter Function Matrix ModularGroup MeasureTheory Set UpperHalfPlane
open scoped Topology ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable def poincareRadialHalfPlane (n : ℤ) (φ : ℝ → ℂ) (z : ℍ) : ℂ :=
  poincareRadialMode n φ (z.re,z.im)
theorem radialHalfPlane_translation (q : ℕ) (n : ℤ) (φ : ℝ → ℂ)
    (h : translationSubgroup q) (z : ℍ) :
    poincareRadialHalfPlane n φ (h • z) = poincareRadialHalfPlane n φ z := by
  obtain ⟨k,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
  change poincareRadialHalfPlane n φ (T ^ k.toAdd • z) = _
  simp only [poincareRadialHalfPlane,poincareRadialMode,ModularGroup.re_T_zpow_smul,
    ModularGroup.im_T_zpow_smul,poincarePhase_add_integer]
end H1.ShortC2
end
/- H1CShortC2PoincareSmooth -/
section
open Filter Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped Topology MatrixGroups
namespace H1.ShortC2
theorem gamma0PoincareSeries_contDiffAt (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    {ψ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hSmooth : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (z : ℍ) :
    ContDiffAt ℝ 1 ((gamma0PoincareSeries q ψ) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0PoincareSeries_eventually_eq_finset_sum q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have ht := hC.tendsto
  rw [UpperHalfPlane.ofComplex_apply] at ht
  have hS (i : Gamma0CuspIndex q) : ContDiffAt ℝ 1 (f i) (z : ℂ) := by
    obtain ⟨M,_,_,hAct⟩ := effectiveGamma0_positiveLift (r i)
    let g : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ)
    have hd : g.det = 1 := SpecialLinearGroup.det_mapGL M
    have hg : 0 < g.det.val := by rw [hd]; norm_num
    have hG (w : ℍ) : g • w = r i • w := by
      change M • w = r i • w
      rw [← effectiveModular_smul, hAct] <;> rfl
    let W (w : ℂ) : ℂ := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hW : ContDiffAt ℂ 1 W (z : ℂ) :=
      (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
    have hW' : ContDiffAt ℝ 1 W (z : ℂ) := hW.restrict_scalars ℝ
    have hψ' : ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (W (z : ℂ)) := by
      simpa only [W, UpperHalfPlane.ofComplex_apply, hG] using hSmooth (r i • z)
    simpa only [f, W, Function.comp_def, UpperHalfPlane.ofComplex_apply, hG] using
      hψ'.comp (z : ℂ) hW'
  apply (ContDiffAt.sum (s := s) (fun i _ => hS i)).congr_of_eventuallyEq
  exact ht.eventually hs
end H1.ShortC2
end
/- H1S1PoincareWeak -/
section
open Filter Function Matrix MeasureTheory ModularGroup Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def rectPoint (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
private theorem rectPoint_coords (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rectPoint p).re = p.1 ∧ (rectPoint p).im = p.2 := by
  have h : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa using hp
  simp [rectPoint, UpperHalfPlane.ofComplex_apply_of_im_pos h]
private theorem rectPoint_re_im (z : ℍ) : rectPoint (z.re, z.im) = z := by
  obtain ⟨hr, hi⟩ := rectPoint_coords (z.re,z.im) z.im_pos
  apply UpperHalfPlane.coe_injective
  exact Complex.ext hr hi
private theorem continuousOn_rectPoint {a b : ℝ} (ha : 0 < a) :
    ContinuousOn rectPoint (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
  apply UpperHalfPlane.ofComplex.continuousOn.comp
  · exact (Complex.continuous_ofReal.comp continuous_fst |>.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
  · intro p hp
    have hp' : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by
      simpa using ha.trans_le hp.2.1
    exact ⟨⟨_,hp'⟩, mem_univ _, rfl⟩
theorem integrableOn_translationStrip_of_compact_height {E : Type*} [NormedAddCommGroup E] {F : ℍ → E}
    (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hZero : ∀ z : ℍ, z.im ∉ Icc a b → F z = 0) :
    IntegrableOn F translationStrip volume := by
  let rect := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hcompact : IsCompact (rectPoint '' rect) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuousOn_rectPoint ha)
  have hfirst : IntegrableOn F (translationStrip ∩ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (hF.continuousOn.integrableOn_compact hcompact).mono_set ?_
    intro z hz
    exact ⟨(z.re,z.im), ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩, rectPoint_re_im z⟩
  have hrest : IntegrableOn F (translationStrip \ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (show IntegrableOn (0 : ℍ → E) _ volume from integrable_zero _ _ _).congr_fun ?_
      (measurable_translationStrip.diff (continuous_im.measurable measurableSet_Icc))
    intro z hz
    exact (hZero z hz.2).symm
  exact (hfirst.union hrest).mono_set fun z hz =>
    if h : z.im ∈ Icc a b then Or.inl ⟨hz,h⟩ else Or.inr ⟨hz,h⟩
theorem continuous_of_upperHalfPlane_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous F := by
  have heq : (fun z : ℍ => (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) = F := by
    funext z
    simp
  rw [← heq]
  exact continuous_iff_continuousAt.mpr fun z =>
    (hF z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
theorem continuous_poincareDifferential_of_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareDifferential F) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ((hF z).continuousAt_fderiv (by norm_num)).comp UpperHalfPlane.continuous_coe.continuousAt
end H1.ShortC2
end
/- H1S1SameCuspFiniteGram -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable section
def sameCuspTranslates (R : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈R+2⌉) ⌈R+2⌉
end
end H1.ShortC2
end
/- H1TwoCuspFiniteGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩
@[simp]
theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
theorem mem_twoCuspTranslates {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s)
    (v : (ZMod c.val)ˣ) {k : ℤ} {x R : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hR : |twoCuspWidth c*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c| ≤ R) :
    k ∈ sameCuspTranslates R := by
  let C := twoCuspWidth c
  let a := C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)
  have hC := twoCuspWidth_pos hr c
  have hd : ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ) ≤ C := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact_mod_cast (ZMod.val_lt (v:ZMod c.val)).le
  have ha₀ : 0 ≤ a := add_nonneg (mul_nonneg hC.le hx.1) (by positivity)
  have ha : a ≤ 2*C := by
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left hx.2 hC.le]
  have hR₀ := (abs_nonneg _).trans hR
  have hk : |(k:ℝ)| ≤ R+2 := by
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      _ = |(a+(k:ℝ)*C)-a| := by
        rw [add_sub_cancel_left,abs_mul,abs_of_pos hC,mul_comm]
      _ ≤ |a+(k:ℝ)*C|+|a| := abs_sub _ _
      _ ≤ R+2*C := add_le_add hR (by rwa [abs_of_nonneg ha₀])
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (twoCuspWidth_one_le hr c) hR₀]
  have hk' : |(k:ℝ)| ≤ (⌈R+2⌉:ℤ) := hk.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at hk'
  exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hk' : |k| ≤ ⌈R+2⌉))
private theorem twoCusp_height_bounds (A : SL(2, ℝ)) (z : ℍ) (hc : 0 < A 1 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hy : z.im ∈ Icc lo hi) (hA : lo ≤ (A • z).im) :
    A 1 0 ≤ Real.sqrt (hi/lo)/lo ∧
      |A 1 0*z.re+A 1 1| ≤ Real.sqrt (hi/lo) := by
  let C := A 1 0
  let ξ := C*z.re+A 1 1
  let D := ξ^2+(C*z.im)^2
  have hspec : (A • z).im = z.im/D := (cuspRealSL_gram_coordinates A z hc).2.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hc z.im_pos))
  have hd : D ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    rw [hspec] at hA
    exact (by simpa only [mul_comm] using (le_div_iff₀ hD).1 hA : D*lo ≤ z.im).trans hy.2
  have hξ := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg (C*z.im))).trans hd)
  have hCy := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg ξ)).trans hd)
  rw [Real.sqrt_sq_eq_abs] at hξ
  rw [Real.sqrt_sq (mul_pos hc z.im_pos).le] at hCy
  exact ⟨(le_div_iff₀ hlo).2 ((mul_le_mul_of_nonneg_left hy.1 hc.le).trans hCy),hξ⟩
private theorem gamma0PoincareSeries_forward_invariant {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {Φ : ℍ → ℂ}
    (hΦ : ∀ k : translationSubgroup (r*s), ∀ z, Φ (k • z) = Φ z) :
    ∀ (g : effectiveGamma0 (r*s)) z,
      gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • (g • z)) =
        gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z) := by
  have hdet : (r:ℤ)*1*rb-(s:ℤ)*(-sb)*1 = 1 := by
    simpa only [mul_one,mul_neg,sub_neg_eq_add] using h
  exact cuspAtkin_pullback_invariant hr hdet (cuspEffectiveGamma0Lift (r*s))
    (cuspEffectiveGamma0Lift_surjective _) (cuspEffectiveGamma0Lift_smul _) _
    (gamma0PoincareSeries_invariant _ Φ hΦ)
theorem twoCusp_finite_gram {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ Φ : ℍ → ℂ} {lo hi : ℝ} (hlo : 0 < lo)
    (hψ : Continuous ψ) (hΦ : Continuous Φ)
    (hInvψ : ∀ g : translationSubgroup (r*s), ∀ z, ψ (g • z) = ψ z)
    (hInvΦ : ∀ g : translationSubgroup (r*s), ∀ z, Φ (g • z) = Φ z)
    (hsψ : ∀ z, ψ z ≠ 0 → z.im ∈ Icc lo hi)
    (hsΦ : ∀ z, Φ z ≠ 0 → z.im ∈ Icc lo hi) :
    let R := Real.sqrt (hi/lo)
    let C := ⌊R/lo⌋₊
    (∫ z in gamma0PoincareDomain (r*s), gamma0PoincareSeries (r*s) ψ z *
      conj (gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z))) =
      (if r = 1 then ∫ z in translationStrip, ψ z * conj (Φ z) else 0) +
      ∑ c ∈ twoCuspModuli r s C, ∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates R,
        ∫ z in translationStrip, ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z)) := by
  classical
  dsimp only
  let R := Real.sqrt (hi/lo)
  let C := ⌊R/lo⌋₊
  let t := sameCuspTranslates R
  let box : Finset (TwoCuspOrbit r s) := (twoCuspModuli r s C).sigma (fun _ => Finset.univ.product t)
  let A (p : TwoCuspOrbit r s) := twoCuspRealRepresentative hr h (Sum.inr p)
  let F (p : TwoCuspOrbit r s) (z : ℍ) := ψ z * conj (Φ (A p • z))
  let G (z : ℍ) := if r = 1 then ψ z * conj (Φ z) else 0
  let J (z : ℍ) := gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z)
  have hzero (p : TwoCuspOrbit r s) (hbox : p ∉ box) {z : ℍ} (hz : z ∈ translationStrip) :
      F p z = 0 := by
    by_contra hn
    obtain ⟨_,hc,hd⟩ := twoCuspRealRepresentative_entries hr h p.1 p.2.1 p.2.2
    change A p 1 0 = _ at hc
    change A p 1 1 = _ at hd
    have hc₀ : 0 < A p 1 0 := hc.symm ▸ twoCuspWidth_pos hr p.1
    obtain ⟨hmod,hdisp⟩ := twoCusp_height_bounds (A p) z hc₀ hlo
      (hsψ z (fun hz => hn (by simp [F,hz])))
      (hsΦ _ (fun hz => hn (by simp [F,hz]))).1
    rw [hc,hd,← add_assoc] at hdisp
    rw [hc] at hmod
    have hr₁ : 1 ≤ Real.sqrt (r:ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hr : (1:ℝ) ≤ (r:ℝ))
    have hcw : (p.1.val:ℝ) ≤ twoCuspWidth p.1 := by
      simpa only [mul_one,twoCuspWidth] using mul_le_mul_of_nonneg_left hr₁ (Nat.cast_nonneg p.1.val)
    have hC : p.1.val ≤ C := Nat.le_floor (hcw.trans hmod)
    have hk := mem_twoCuspTranslates hr p.1 p.2.1 ⟨hz.1,hz.2.le⟩ hdisp
    exact hbox (Finset.mem_sigma.mpr ⟨(mem_twoCuspModuli _).2 hC,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩⟩)
  let _ : Fintype (PLift (r = 1)) := Fintype.ofFinite _
  have hdiag (z : ℍ) :
      (∑ p : PLift (r = 1), ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inl p) • z))) = G z := by
    by_cases h₁ : r = 1
    · let p : PLift (r = 1) := ⟨h₁⟩
      have hsingle : (Finset.univ : Finset (PLift (r = 1))) = {p} := by
        ext q
        simp [Subsingleton.elim q p]
      rw [hsingle,Finset.sum_singleton,twoCuspRealRepresentative_diagonal,one_smul]
      simp [G,h₁]
    · have _ : IsEmpty (PLift (r = 1)) := ⟨fun p => h₁ p.down⟩
      simp [G,h₁]
  have hexpand (z : ℍ) (hz : z ∈ translationStrip) : ψ z * conj (J z) = G z + ∑ p ∈ box, F p z := by
    by_cases hψz : ψ z = 0
    · simp [G,F,hψz]
    have hvanish (p : TwoCuspIndex r s)
        (hp : p ∉ (Finset.univ : Finset (PLift (r = 1))).disjSum box) :
        Φ (twoCuspRealRepresentative hr h p • z) = 0 := by
      rcases p with p | p
      · exact (hp (by simp)).elim
      · have he := hzero p (by simpa using hp) hz
        apply (starRingEnd ℂ).injective
        rw [map_zero]
        exact (mul_eq_zero.mp he).resolve_left hψz
    have hJ : J z = ∑' p : TwoCuspIndex r s, Φ (twoCuspRealRepresentative hr h p • z) := by
      simp only [J,twoCuspRealRepresentative_smul]
      exact gamma0PoincareSeries_twoCusp_orbits hr h hInvΦ _
    rw [hJ,tsum_eq_sum hvanish,Finset.sum_disjSum,map_add,mul_add]
    simp only [map_sum,Finset.mul_sum,hdiag,A,F]
  have hψout (z : ℍ) (hz : z.im ∉ Icc lo hi) : ψ z = 0 := not_ne_iff.mp (mt (hsψ z) hz)
  have hFi (p : TwoCuspOrbit r s) : IntegrableOn (F p) translationStrip :=
    integrableOn_translationStrip_of_compact_height
      (hψ.mul (Complex.continuous_conj.comp (hΦ.comp (cuspRealSL_continuous (A p)))))
      hlo (b := hi) (fun z hz => by simp [F,hψout z hz])
  have hGi : IntegrableOn G translationStrip := by
    by_cases h₁ : r = 1
    · simpa only [G,h₁,if_true] using
        integrableOn_translationStrip_of_compact_height (F := fun z => ψ z * conj (Φ z))
          (hψ.mul (Complex.continuous_conj.comp hΦ))
          hlo (b := hi) (fun z hz => by simp [hψout z hz])
    · simp [G,h₁]
  have hInt : IntegrableOn (fun z => ψ z * conj (J z)) translationStrip := by
    exact (hGi.add (integrable_finsetSum box (fun p _ => hFi p))).congr_fun
      (fun z hz => (hexpand z hz).symm) measurable_translationStrip
  have hJm : Measurable J := by
    unfold J gamma0PoincareSeries poincareSeries
    exact Measurable.tsum fun _ => (hΦ.measurable.comp (measurable_const_smul _)).comp
      (cuspRealSL_continuous _).measurable
  rw [gamma0Poincare_one_sided_inner _ ψ J hψ.measurable hJm hInvψ
    (gamma0PoincareSeries_forward_invariant hr h hInvΦ) hInt]
  calc
    _ = ∫ z in translationStrip, G z + ∑ p ∈ box, F p z :=
      setIntegral_congr_fun measurable_translationStrip hexpand
    _ = (∫ z in translationStrip, G z) + ∑ p ∈ box, ∫ z in translationStrip, F p z := by
      rw [integral_add hGi (integrable_finsetSum box (fun p _ => hFi p)),
        integral_finsetSum _ (fun p _ => hFi p)]
    _ = _ := by
      have hG : (∫ z in translationStrip, G z) = if r = 1 then
          ∫ z in translationStrip, ψ z * conj (Φ z) else 0 := by
        by_cases h₁ : r = 1 <;> simp [G,h₁]
      simp only [hG,box,Finset.sum_sigma,F,A,C,R,t]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact Finset.sum_product Finset.univ _ (fun p =>
        ∫ z in translationStrip, ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inr ⟨c,p⟩) • z)))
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
private theorem phase_twoCusp_arg (j n : ℤ) (x x' C a d ξ D : ℝ)
    (hx : x = (ξ-d)/C) (hx' : x' = a/C-ξ/(C*D)) :
    poincarePhase (-n) x * conj (poincarePhase (-j) x') =
      (poincarePhase n (d/C)*poincarePhase j (a/C)) *
        gramFourierCharacter (ξ/C*(-(n:ℝ)-(j:ℝ)/D)) := by
  rw [hx,hx',poincarePhase,poincarePhase,poincarePhase,poincarePhase,gramFourierCharacter,
    ← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  push_cast
  ring
theorem twoCusp_radial_pair {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ)
    (k : ℤ) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (f g : ℝ → ℂ) (z : ℍ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    let C := twoCuspWidth c
    let ξ := C*z.re+A 1 1
    let N := (n.natAbs:ℝ)
    poincareRadialHalfPlane (-n) f z * conj (poincareRadialHalfPlane (-j) g (A • z)) =
      ((z.im^2*N:ℝ):ℂ) *
        (twoCuspOrbitPhase c v j n * twoCuspRadialIntegrand j n C f g (N*z.im) ξ) := by
  dsimp only
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
  let C := twoCuspWidth c
  let y := z.im
  let ξ := C*z.re+A 1 1
  let D := ξ^2+(C*y)^2
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hc : A 1 0 = C := (twoCuspRealRepresentative_entries hr h c v k).2.1
  have hc' : 0 < A 1 0 := hc.symm ▸ twoCuspWidth_pos hr c
  have hcoord := cuspRealSL_gram_coordinates A z hc'
  dsimp only at hcoord
  rw [hc] at hcoord
  have hphase := phase_twoCusp_arg j n z.re (A • z).re C (A 0 0) (A 1 1) ξ D hcoord.1 hcoord.2.1
  rw [twoCuspRealRepresentative_phase hr h c v k j n] at hphase
  have hh : (A • z).im = y / D := hcoord.2.2
  have hB : C*(N*y)/N = C*y := by field_simp [hN.ne']
  have hA : M*(N*y)/N = M*y := by field_simp [hN.ne']
  have hJ : (-(j:ℝ)/M)*M = -(j:ℝ) := div_mul_cancel₀ _ hM.ne'
  have hK : (-(n:ℝ)/N)*N = -(n:ℝ) := div_mul_cancel₀ _ hN.ne'
  have hrM : ((Real.sqrt N:ℝ):ℂ)*((Real.sqrt M:ℝ):ℂ) = (Real.sqrt (N*M):ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul hN.le]
  have hmass : (y^2*N)*(N/((N*y)^2*Real.sqrt (N*M))) = (Real.sqrt (N*M))⁻¹ := by
    field_simp [hN.ne',show y ≠ 0 from z.im_ne_zero,(Real.sqrt_pos.2 (mul_pos hN hM)).ne']
  simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,map_div₀,map_mul,Complex.conj_ofReal]
  change (f (N*y)*poincarePhase (-n) z.re/(Real.sqrt N:ℂ)) *
    (conj (g (M*(A • z).im))*conj (poincarePhase (-j) (A • z).re)/(Real.sqrt M:ℂ)) =
    ((y^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*twoCuspRadialIntegrand j n C f g (N*y) ξ)
  rw [div_mul_div_comm,hrM,hh]
  unfold twoCuspRadialIntegrand gramUnfoldedIntegrand gramSecondHeight gramUnfoldedPhase
  change f (N*y)*poincarePhase (-n) z.re *
      (conj (g (M*(y/D)))*conj (poincarePhase (-j) (A • z).re)) / (Real.sqrt (N*M):ℂ) =
    ((y^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*((N/((N*y)^2*Real.sqrt (N*M)):ℝ) •
      (f (N*y)*conj (g ((M*(N*y)/N)/(ξ^2+(C*(N*y)/N)^2))) *
        gramFourierCharacter (ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/(ξ^2+(C*(N*y)/N)^2))))))
  rw [hB,hA,hK,hJ,← mul_div_assoc,neg_div,← sub_eq_add_neg]
  change f (N*y)*poincarePhase (-n) z.re *
    (conj (g ((M*y)/D))*conj (poincarePhase (-j) (A • z).re)) / (Real.sqrt (N*M):ℂ) = _
  have hden : ((y^2*N:ℝ):ℂ) * ((N/((N*y)^2*Real.sqrt (N*M)):ℝ):ℂ) =
      (Real.sqrt (N*M):ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,hmass,Complex.ofReal_inv]
  rw [show f (N*y)*poincarePhase (-n) z.re *
    (conj (g ((M*y)/D))*conj (poincarePhase (-j) (A • z).re)) =
    (f (N*y)*conj (g ((M*y)/D)))*(poincarePhase (-n) z.re*conj (poincarePhase (-j) (A • z).re)) by ring,
    hphase,Complex.real_smul,div_eq_mul_inv,← hden]
  ring
end
end H1.ShortC2
end
/- H1ABackGramSingle -/
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace H1Head.BFI
def gramSingleHeight (n c u ξ : ℝ) : ℝ :=
  u / (ξ ^ 2 + (c * u / n) ^ 2)
private theorem gramSingleHeight_mul_le {n c Y a u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u)
    (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    a * (ξ ^ 2 + (c * u / n) ^ 2) ≤ Y * u := by
  let D := ξ ^ 2 + (c * u / n) ^ 2
  have hcu : 0 < c * u / n := div_pos (mul_pos hc hu) hn
  have hD : 0 < D := by
    dsimp [D]
    positivity
  apply (le_div_iff₀ hD).1
  rw [mul_div_assoc]
  exact hv
theorem gramSingleHeight_radius {n c Y a b u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (ha : 0 < a)
    (hub : Y * u ≤ b) (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    ξ ∈ Set.Icc (-Real.sqrt (b / a)) (Real.sqrt (b / a)) := by
  have hsq : ξ ^ 2 ≤ b / a := by
    apply (le_div_iff₀ ha).2
    calc
      ξ ^ 2 * a ≤ (ξ ^ 2 + (c * u / n) ^ 2) * a :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ha.le
      _ = a * (ξ ^ 2 + (c * u / n) ^ 2) := mul_comm _ _
      _ ≤ Y * u := gramSingleHeight_mul_le hn hc hu hv
      _ ≤ b := hub
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at h
  exact abs_le.mp h
end H1Head.BFI
end
end
/- H1TwoCuspKloostermanGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.BFI H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
theorem integral_translationStrip_compact_height_coords (F : ℝ × ℝ → ℂ) {lo hi : ℝ}
    (hF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi))
    (hs : ∀ p, p.2 ∉ Icc lo hi → F p = 0) :
    (∫ z in translationStrip, ((z.im^2:ℝ):ℂ)*F (z.re,z.im)) =
      (∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, F (x,y)) ∧
    IntegrableOn (fun y => ∫ x in Ico (0:ℝ) 1, F (x,y)) (Ioi (0:ℝ)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let S := Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
  let T := Ico (0:ℝ) 1 ×ˢ Icc lo hi
  have hT : MeasurableSet T := measurableSet_Ico.prod measurableSet_Icc
  have hi : IntegrableOn F T μ := (hF.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ico_subset_Icc_self Subset.rfl)
  have hrest : IntegrableOn F (S \ T) μ := by
    refine (show IntegrableOn (0 : ℝ × ℝ → ℂ) (S \ T) μ from integrable_zero _ _ _).congr_fun
      ?_ ((measurableSet_Ico.prod measurableSet_Ioi).diff hT)
    intro p hp
    exact (hs p (fun hy => hp.2 ⟨hp.1.1,hy⟩)).symm
  have hS : IntegrableOn F S μ := (hi.union hrest).mono_set (fun p hp =>
    if h : p ∈ T then Or.inl h else Or.inr ⟨hp,h⟩)
  have hr : μ.restrict S = (volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi 0)) :=
    (Measure.prod_restrict _ _).symm
  rw [IntegrableOn,hr] at hS
  refine ⟨?_,hS.swap.integral_prod_left⟩
  rw [integral_translationStrip_cancel_density F]
  change (∫ p in S, F p ∂μ) = _
  rw [hr]
  exact integral_prod_symm F hS
private def twoCuspHorizontalTerm {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ)
    (k j n : ℤ) (f g : ℝ → ℂ) (y : ℝ) : ℂ :=
  let C := twoCuspWidth c
  twoCuspOrbitPhase c v j n * ∫ x in Ico (0:ℝ) 1,
    twoCuspRadialIntegrand j n C f g ((n.natAbs:ℝ)*y)
      (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C)
private theorem twoCusp_orbit_integral {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k : ℤ)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {lo hi : ℝ} (hlo : 0 < lo) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0) :
    let U (y : ℝ) := (n.natAbs:ℝ) • twoCuspHorizontalTerm c v k j n f g y
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    (∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g (A • z))) = (∫ y in Ioi (0:ℝ), U y) ∧
      IntegrableOn U (Ioi (0:ℝ)) := by
  dsimp only
  let C := twoCuspWidth c
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let d := ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C
  let K := twoCuspRadialIntegrand j n C f g
  let F (p : ℝ × ℝ) := N • (twoCuspOrbitPhase c v j n * K (N*p.2) (C*p.1+d))
  have hC : 0 < C := twoCuspWidth_pos hr c
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hcont : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi) := by
    intro p hp
    have hpy : 0 < p.2 := hlo.trans_le hp.2.1
    let X (x : ℝ × ℝ) := C*x.1+d
    let U (x : ℝ × ℝ) := N*x.2
    let D (x : ℝ × ℝ) := (X x)^2+(C*(U x)/N)^2
    have hX : Continuous X := (continuous_const.mul continuous_fst).add continuous_const
    have hU : Continuous U := continuous_const.mul continuous_snd
    have hD : Continuous D := (hX.pow 2).add (((hU.const_mul C).div_const N).pow 2)
    have hU₀ : 0 < U p := mul_pos hN hpy
    have hden : 0 < D p :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by positivity))
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : ℝ × ℝ => N • (twoCuspOrbitPhase c v j n *
      ((N / ((U p)^2*Real.sqrt (N*M))) • (f (U p) *
        conj (g ((M*(U p)/N)/D p)) * gramFourierCharacter (X p/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/D p)))))) p
    unfold gramFourierCharacter
    fun_prop (disch := positivity)
  have hzero (p : ℝ × ℝ) (hp : p.2 ∉ Icc lo hi) : F p = 0 := by
    have hf₀ : f (N*p.2) = 0 := hfs _ hp
    simp only [F,K,twoCuspRadialIntegrand,gramUnfoldedIntegrand,hf₀,zero_mul,mul_zero,smul_zero]
  obtain ⟨hInt,hFub⟩ := integral_translationStrip_compact_height_coords F hcont hzero
  have hEq (y : ℝ) : (∫ x in Ico (0:ℝ) 1, F (x,y)) = N • twoCuspHorizontalTerm c v k j n f g y := by
    simp only [F,integral_smul,integral_const_mul,twoCuspHorizontalTerm]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ico fun x _ => by simp only [K,C,N,d,add_assoc]
  refine ⟨?_,by simpa only [hEq] using hFub⟩
  calc
    _ = ∫ z in translationStrip, ((z.im^2:ℝ):ℂ)*F (z.re,z.im) := by
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hpair := twoCusp_radial_pair hr h c v k hj hn f g z
      dsimp only at hpair
      rw [(twoCuspRealRepresentative_entries hr h c v k).2.2] at hpair
      change poincareRadialHalfPlane (-n) f z *
        conj (poincareRadialHalfPlane (-j) g (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z)) =
        ((z.im^2:ℝ):ℂ)*F (z.re,z.im)
      rw [hpair]
      change ((z.im^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*K (N*z.im) (C*z.re+d)) =
        ((z.im^2:ℝ):ℂ)*F (z.re,z.im)
      simp only [F,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
    _ = (∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, F (x,y)) := hInt
    _ = _ := by simp only [hEq,N]
private theorem twoCusp_horizontal_zero {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s)
    (v : (ZMod c.val)ˣ) (k : ℤ) {j n : ℤ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    {lo hi y : ℝ} (hlo : 0 < lo) (hy : 0 < y) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0)
    (hk : k ∉ sameCuspTranslates (Real.sqrt (hi/lo))) : twoCuspHorizontalTerm c v k j n f g y = 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let C := twoCuspWidth c
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hC : 0 < C := twoCuspWidth_pos hr c
  have hs (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      twoCuspRadialIntegrand j n C f g (N*y)
        (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C) = 0 := by
    by_contra hne
    let ξ := C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C
    let D := ξ^2+(C*y)^2
    have hB : C*(N*y)/N = C*y := by field_simp [hN.ne']
    have hA : M*(N*y)/N = M*y := by field_simp [hN.ne']
    have hz : y ∈ Icc lo hi := by
      by_contra hnot
      have hf₀ : f (N*y) = 0 := hfs _ hnot
      exact hne (by simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hf₀,zero_mul,smul_zero])
    have hz' : y/D ∈ Icc lo hi := by
      by_contra hnot
      apply hne
      change twoCuspRadialIntegrand j n C f g (N*y) ξ = 0
      have hg₀ : g (gramSecondHeight (M*(N*y)/N) (C*(N*y)/N) ξ) = 0 := by
        rw [hA,hB,gramSecondHeight]
        exact (congrArg g (mul_div_assoc M y D)).trans (hgs _ hnot)
      have hg₀' : g (gramSecondHeight ((j.natAbs:ℝ)*(N*y)/(n.natAbs:ℝ))
          (C*(N*y)/(n.natAbs:ℝ)) ξ) = 0 := hg₀
      simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hg₀',map_zero,mul_zero,zero_mul,smul_zero]
    have hrad := gramSingleHeight_radius (Y := 1) (ξ := ξ) one_pos hC hy hlo (by simpa using hz.2)
      (by simpa only [one_mul,gramSingleHeight,div_one,D] using hz'.1)
    exact hk (mem_twoCuspTranslates hr c v ⟨hx.1,hx.2.le⟩ (abs_le.mpr hrad))
  change twoCuspOrbitPhase c v j n * (∫ x in Ico (0:ℝ) 1,
    twoCuspRadialIntegrand j n C f g (N*y)
      (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C)) = 0
  rw [setIntegral_congr_fun measurableSet_Ico hs]
  simp
private theorem twoCusp_gram_one_modulus {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {lo hi : ℝ} (hlo : 0 < lo) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    (∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates (Real.sqrt (hi/lo)),
      ∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
        conj (poincareRadialHalfPlane (-j) g (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z))) =
        (twoCuspWidth c)⁻¹ •
          (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ u in Ioi (0:ℝ), ∫ ξ : ℝ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) := by
  classical
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let C := twoCuspWidth c
  let t := sameCuspTranslates (Real.sqrt (hi/lo))
  let U (v : (ZMod c.val)ˣ) (k : ℤ) (y : ℝ) := N • twoCuspHorizontalTerm c v k j n f g y
  let K := fun u => ∫ ξ : ℝ, twoCuspRadialIntegrand j n C f g u ξ
  let S := completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hInt (v : (ZMod c.val)ˣ) (k : ℤ) : IntegrableOn (U v k) (Ioi (0:ℝ)) :=
    (twoCusp_orbit_integral hr h c v k hj hn hf hg hlo hfs).2
  simp_rw [(twoCusp_orbit_integral hr h c _ _ hj hn hf hg hlo hfs).1]
  change (∑ v : (ZMod c.val)ˣ, ∑ k ∈ t, ∫ y in Ioi (0:ℝ), U v k y) = C⁻¹ • (S*∫ u in Ioi 0, K u)
  simp_rw [← integral_finsetSum t (fun k _ => hInt _ k)]
  rw [← integral_finsetSum _ (fun v _ => integrable_finsetSum t (fun k _ => hInt v k))]
  have hp (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      (∑ v : (ZMod c.val)ˣ, ∑ k ∈ t, U v k y) = N • (C⁻¹ • (S*K (N*y))) := by
    simp only [U,← Finset.smul_sum]
    congr 1
    have hH : Integrable (twoCuspRadialIntegrand j n C f g (N*y)) := by
      exact gramUnfoldedIntegrand_integrable hN (twoCuspWidth_pos hr c) (mul_pos hN hy) (mul_pos hM hlo)
        (-(n:ℝ)/N) (-(j:ℝ)/M) (fun u v => f u * conj (g v))
        (continuous_const.mul (Complex.continuous_conj.comp hg)) (fun v hv => by
          have hz : v/M ∉ Icc lo hi := fun h => (not_le_of_gt ((div_lt_iff₀ hM).2
            (by simpa only [mul_comm lo M] using hv))) h.1
          have hg₀ : g (M*(v/M)) = 0 := hgs _ hz
          rw [mul_comm M,div_mul_cancel₀ _ hM.ne'] at hg₀
          simp only [hg₀,map_zero,mul_zero])
    calc
      _ = ∑ v : (ZMod c.val)ˣ, ∑' k, twoCuspHorizontalTerm c v k j n f g y :=
        Finset.sum_congr rfl (fun v _ => (tsum_eq_sum (fun k hk =>
          twoCusp_horizontal_zero hr c v k hn hlo hy hfs hgs hk)).symm)
      _ = _ := twoCusp_horizontal_integral hr c j n hH
  rw [setIntegral_congr_fun measurableSet_Ioi hp]
  simp only [integral_smul,integral_const_mul,smul_comm N (C⁻¹)]
  have hs (z : ℂ) : N • (S*z) = S*(N • z) := by simp only [Complex.real_smul]; ring
  rw [hs,integral_comp_mul_left_Ioi' K 0 hN,mul_zero]
theorem twoCusp_kloosterman_gram {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    let ψ := poincareRadialHalfPlane (-n) f
    let Φ := poincareRadialHalfPlane (-j) g
    (∫ z in gamma0PoincareDomain (r*s), gamma0PoincareSeries (r*s) ψ z *
      conj (gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z))) =
      (if r = 1 then ∫ z in translationStrip, ψ z * conj (Φ z) else 0) +
      ∑ c ∈ twoCuspModuli r s ⌊Real.sqrt (hi/lo)/lo⌋₊,
        (twoCuspWidth c)⁻¹ •
          (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ u in Ioi (0:ℝ), ∫ ξ : ℝ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) := by
  dsimp only
  have hfc : Continuous (poincareRadialHalfPlane (-n) f) :=
    (continuous_poincareRadialMode (-n) hf).comp (continuous_re.prodMk continuous_im)
  have hgc : Continuous (poincareRadialHalfPlane (-j) g) :=
    (continuous_poincareRadialMode (-j) hg).comp (continuous_re.prodMk continuous_im)
  have hsl (z : ℍ) (h : poincareRadialHalfPlane (-n) f z ≠ 0) : z.im ∈ Icc lo hi := by
    by_contra hz
    exact h (by simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,hfs _ hz,zero_mul,zero_div])
  have hsr (z : ℍ) (h : poincareRadialHalfPlane (-j) g z ≠ 0) : z.im ∈ Icc lo hi := by
    by_contra hz
    exact h (by simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,hgs _ hz,zero_mul,zero_div])
  rw [twoCusp_finite_gram hr h hlo hfc hgc (radialHalfPlane_translation _ _ _)
    (radialHalfPlane_translation _ _ _) hsl hsr]
  congr 1
  exact Finset.sum_congr rfl (fun c _ => twoCusp_gram_one_modulus hr h c hj hn hf hg hlo hfs hgs)
end
end H1.ShortC2
end
/- H1TwoCuspRadialDiagonal -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem poincarePhase_signed_pair (j n : ℤ) (x : ℝ) :
    poincarePhase (-n) x * conj (poincarePhase (-j) x) = poincarePhase (j-n) x := by
  unfold poincarePhase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  push_cast
  ring
private theorem integral_poincarePhase_Ico (n : ℤ) :
    (∫ x in Ico (0:ℝ) 1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_poincarePhase]
theorem twoCusp_radial_diagonal {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0) :
    (∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g z)) =
    if j = n then ∫ u in Ioi (0:ℝ), f u*conj (g u)/((u^2:ℝ):ℂ) else 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  let F (p : ℝ × ℝ) :=
    (f (N*p.2)*conj (g (M*p.2))/((Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((p.2^2:ℝ):ℂ))) *
      poincarePhase (j-n) p.1
  have hFc : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi) := by
    intro p hp
    have hpy : 0 < p.2 := hlo.trans_le hp.2.1
    apply ContinuousAt.continuousWithinAt
    have hphase := continuous_poincarePhase (j-n)
    have h₁ : Continuous (fun x : ℝ × ℝ => f (N*x.2)*conj (g (M*x.2))) :=
      (hf.comp (continuous_const.mul continuous_snd)).mul
        (Complex.continuous_conj.comp (hg.comp (continuous_const.mul continuous_snd)))
    have h₂ : Continuous (fun x : ℝ × ℝ =>
        (Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((x.2^2:ℝ):ℂ)) := by fun_prop
    have hnz : (Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((p.2^2:ℝ):ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne')
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hM).ne'))
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hpy.ne'))
    exact (h₁.continuousAt.div h₂.continuousAt hnz).mul (hphase.comp continuous_fst).continuousAt
  have hFz (p : ℝ × ℝ) (hp : p.2 ∉ Icc lo hi) : F p = 0 := by
    have h : f (N*p.2) = 0 := hs _ hp
    simp only [F,h,zero_mul,zero_div]
  have hpair (z : ℍ) : poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g z) = ((z.im^2:ℝ):ℂ)*F (z.re,z.im) := by
    simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,map_div₀,map_mul,Complex.conj_ofReal]
    change (f (N*z.im)*poincarePhase (-n) z.re/(Real.sqrt N:ℂ)) *
      ((conj (g (M*z.im))*conj (poincarePhase (-j) z.re))/(Real.sqrt M:ℂ)) = _
    rw [div_mul_div_comm,show f (N*z.im)*poincarePhase (-n) z.re *
        (conj (g (M*z.im))*conj (poincarePhase (-j) z.re)) =
      (f (N*z.im)*conj (g (M*z.im)))*(poincarePhase (-n) z.re*conj (poincarePhase (-j) z.re)) by ring,
      poincarePhase_signed_pair]
    simp only [F]
    have hz : ((z.im^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ z.im_ne_zero)
    have hN' : (Real.sqrt N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne'
    have hM' : (Real.sqrt M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hM).ne'
    field_simp [hz,hN',hM']
  simp_rw [hpair]
  rw [(integral_translationStrip_compact_height_coords F hFc hFz).1]
  simp_rw [F,integral_const_mul,integral_poincarePhase_Ico]
  by_cases hEq : j = n
  · subst j
    simp only [sub_self,if_true,mul_one]
    let J (u : ℝ) := f u*conj (g u)/((u^2:ℝ):ℂ)
    have hscale (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : f (N*y)*conj (g (N*y))/
        ((Real.sqrt N:ℂ)*(Real.sqrt N:ℂ)*((y^2:ℝ):ℂ)) = N • J (N*y) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hN.le]
      unfold J
      rw [Complex.real_smul,mul_pow,Complex.ofReal_mul]
      have hN' : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
      have hy' : ((y^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (mem_Ioi.1 hy).ne')
      field_simp [hN',hy',Complex.ofReal_pow]
      simp only [Complex.ofReal_pow]
    change (∫ y in Ioi (0:ℝ), f (N*y)*conj (g (N*y))/
      ((Real.sqrt N:ℂ)*(Real.sqrt N:ℂ)*((y^2:ℝ):ℂ))) = ∫ u in Ioi (0:ℝ), J u
    rw [setIntegral_congr_fun measurableSet_Ioi hscale,integral_smul,integral_comp_mul_left_Ioi' J 0 hN,mul_zero]
  · simp only [hEq,sub_ne_zero.mpr hEq,if_false,mul_zero,integral_zero]
end
end H1.ShortC2
end
/- H1S1LevelExchange -/
section
namespace H1.ShortC2
open Finset
private theorem sum_level_moduli_eq_product {E : Type*} [AddCommMonoid E]
    (Q R : Finset ℕ) (hQ : ∀ q ∈ Q, q ≠ 0) (hR : ∀ r ∈ R, r ≠ 0)
    (K : ℕ) (f : ℕ → ℕ → ℕ → E) :
    (∑ q ∈ Q, ∑ k ∈ (Icc 1 K).filter (fun k => q ∣ k ∧ k/q ∈ R), f q (k/q) k) =
      ∑ q ∈ Q, ∑ r ∈ R.filter (fun r => q*r ≤ K), f q r (q*r) := by
  classical
  apply sum_congr rfl
  intro q hq
  refine sum_bij (fun k _ => k/q) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk,hd,hr⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hr,by rw [mul_comm,Nat.div_mul_cancel hd]; exact (mem_Icc.mp hk).2⟩
  · intro k hk l hl h
    have hkd : q ∣ k := (mem_filter.mp hk).2.1
    have hld : q ∣ l := (mem_filter.mp hl).2.1
    calc
      k = (k/q)*q := (Nat.div_mul_cancel hkd).symm
      _ = (l/q)*q := congrArg (·*q) h
      _ = l := Nat.div_mul_cancel hld
  · intro r hr
    obtain ⟨hr,hKr⟩ := mem_filter.mp hr
    have hdiv : q*r/q = r := by simp [hQ q hq]
    refine ⟨q*r, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (mul_ne_zero (hQ q hq) (hR r hr)),hKr⟩,dvd_mul_right _ _,hdiv.symm ▸ hr⟩,hdiv⟩
  · intro k hk
    rw [mul_comm q, Nat.div_mul_cancel (mem_filter.mp hk).2.1]
theorem finite_modulus_level_exchange {E : Type*} [AddCommMonoid E]
    (Q R : Finset ℕ) (hQ : ∀ q ∈ Q, q ≠ 0) (hR : ∀ r ∈ R, r ≠ 0)
    (K : ℕ) (f : ℕ → ℕ → ℕ → E) :
    (∑ q ∈ Q, ∑ k ∈ (Icc 1 K).filter (fun k => q ∣ k ∧ k/q ∈ R), f q (k/q) k) =
      ∑ r ∈ R, ∑ k ∈ (Icc 1 K).filter (fun k => r ∣ k ∧ k/r ∈ Q), f (k/r) r k := by
  classical
  rw [sum_level_moduli_eq_product Q R hQ hR, sum_level_moduli_eq_product R Q hR hQ K
    (fun r q k => f q r k)]
  simp only [Finset.sum_filter]
  rw [sum_comm]
  simp only [mul_comm]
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
private theorem cuspC2Atkin_at_infty {q : ℕ} (z : ℍ)
    (h : (1:ℤ)*(1:ℤ)+(q:ℤ)*(0:ℤ) = 1) :
    ∃ g : effectiveGamma0 q, cuspC2Atkin (r := 1) (s := q) (by decide) h • z = g • z := by
  let A := cuspChangeIntegral (r := 1) (s := q) h
  have hA : A ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change ((q:ℤ):ZMod q) = 0
    simp
  let g := cuspEffectiveGamma0Lift q ⟨A,hA⟩
  refine ⟨g,?_⟩
  have hEq : cuspC2Atkin (r := 1) (s := q) (by decide) h = (A : SL(2, ℝ)) := by
    apply Subtype.ext
    rw [cuspC2Atkin_coe]
    change !![Real.sqrt ((1:ℕ):ℝ), -(0:ℤ)/Real.sqrt ((1:ℕ):ℝ);
      (q:ℝ)*Real.sqrt ((1:ℕ):ℝ), (1:ℤ)*Real.sqrt ((1:ℕ):ℝ)] =
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,cuspChangeIntegral]
  rw [hEq,cuspEffectiveGamma0Lift_smul]
  rfl
def signedPeriodization (q : ℕ) (n : ℤ) (f : ℝ → ℂ) : ℍ → ℂ :=
  gamma0PoincareSeries q (poincareRadialHalfPlane (-n) f)
def signedSameCuspOrbitalTerm (j n : ℤ) (f g : ℝ → ℂ) (c : ℕ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact
  (c:ℝ)⁻¹ • (completeKloosterman c j n *
    ∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c f g u ξ)
def signedSameCuspRadialDiagonal (j n : ℤ) (f g : ℝ → ℂ) : ℂ :=
  if j = n then ∫ u in Ioi (0:ℝ), f u*conj (g u)/((u^2:ℝ):ℂ) else 0
private theorem twoCuspModuli_map_val_one (q K : ℕ) :
    (twoCuspModuli 1 q K).map ⟨Subtype.val,Subtype.val_injective⟩ =
      (Finset.Icc 1 K).filter (fun c => q ∣ c) := by
  classical
  ext c
  rw [Finset.mem_map,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨d.property.1,(mem_twoCuspModuli d).1 hd⟩,d.property.2.1⟩
  · intro hd
    exact ⟨⟨c,hd.1.1,hd.2,Nat.coprime_one_left _⟩,(mem_twoCuspModuli _).2 hd.1.2,rfl⟩
private theorem twoCuspOrbitalTerm_one {q : ℕ} (c : TwoCuspModulus 1 q) (j n : ℤ)
    (f g : ℝ → ℂ) :
    (twoCuspWidth c)⁻¹ •
      (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
        ∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) =
      signedSameCuspOrbitalTerm j n f g c.val := by
  have hWidth : twoCuspWidth c = (c.val:ℝ) := by simp [twoCuspWidth]
  have hU : twoCuspLevelUnit c = 1 := by
    apply Units.ext
    simp [twoCuspLevelUnit]
  unfold signedSameCuspOrbitalTerm
  simp only [hWidth,hU,inv_one,Units.val_one,mul_one,dif_neg c.property.1.ne']
theorem sameCusp_signed_frequency_gram (q : ℕ) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    (∫ z in gamma0PoincareDomain q, signedPeriodization q n f z * conj (signedPeriodization q j g z)) =
      signedSameCuspRadialDiagonal j n f g +
        ∑ c ∈ (Finset.Icc 1 ⌊Real.sqrt (hi/lo)/lo⌋₊).filter (fun c => q ∣ c),
          signedSameCuspOrbitalTerm j n f g c := by
  let h : (1:ℤ)*1+(q:ℤ)*0 = 1 := by simp
  have hGram := twoCusp_kloosterman_gram (r := 1) (s := q) (by decide) h hj hn hf hg hlo hfs hgs
  simp only [one_mul] at hGram
  have hAct (z : ℍ) :
      signedPeriodization q j g (cuspC2Atkin (r := 1) (s := q) (by decide) h • z) =
        signedPeriodization q j g z := by
    obtain ⟨k,hk⟩ := cuspC2Atkin_at_infty z h
    rw [hk]
    exact gamma0PoincareSeries_invariant q _ (radialHalfPlane_translation _ _ _) k z
  change (∫ z in gamma0PoincareDomain q, signedPeriodization q n f z *
    conj (signedPeriodization q j g (cuspC2Atkin (r := 1) (s := q) (by decide) h • z))) = _ at hGram
  simp_rw [hAct] at hGram
  rw [hGram,twoCusp_radial_diagonal hj hn hf hg hlo hfs]
  congr 1
  rw [← twoCuspModuli_map_val_one q, Finset.sum_map]
  exact Finset.sum_congr rfl (fun c _ => twoCuspOrbitalTerm_one c j n f g)
end
end H1.ShortC2
end
/- H1CSpectralResolvent -/
section
open scoped InnerProductSpace
namespace H1Spectrum
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def energyResolvent (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J ∘L J.adjoint
theorem energyResolvent_injective (J : V →L[ℂ] H) (hJ : DenseRange J) :
    Function.Injective (energyResolvent J) := by
  change Function.Injective ((J : V → H) ∘ (J.adjoint : H → V))
  apply (J.self_comp_adjoint_injective_iff).2
  intro x y hxy
  apply (ext_iff_inner_right ℂ).2
  intro v
  have hclosed : IsClosed { v : H | ⟪x, v⟫_ℂ = ⟪y, v⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply closure_minimal _ hclosed (hJ v)
  rintro _ ⟨w, rfl⟩
  change ⟪x, J w⟫_ℂ = ⟪y, J w⟫_ℂ
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hxy]
theorem energyResolvent_positive_contraction (J : V →L[ℂ] H) (hJ : ‖J‖ ≤ 1) :
    (energyResolvent J).IsPositive ∧ ‖energyResolvent J‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
      J.adjoint.isPositive_adjoint_comp_self
  · have hnorm :
        ‖energyResolvent J‖ = ‖J.adjoint‖ * ‖J.adjoint‖ := by
      simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
        J.adjoint.norm_adjoint_comp_self
    rw [hnorm, LinearIsometryEquiv.norm_map]
    simpa using mul_le_mul hJ hJ (norm_nonneg J) (zero_le_one' ℝ)
end H1Spectrum
end
/- H1CSpectralEnergyGraph -/
section
open scoped InnerProductSpace
open Set Topology
namespace H1Spectrum
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def energyGraphProjection (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    D.topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure :=
  (P.comp D.topologicalClosure.subtypeL).codRestrict
    (D.map P.toLinearMap).topologicalClosure fun x =>
      Submodule.topologicalClosure_map P D ⟨x, x.property, rfl⟩
theorem energyGraphProjection_denseRange (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    DenseRange (energyGraphProjection P D) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : H) ∈ closure (Subtype.val '' range (energyGraphProjection P D))
  have hsubset : (↑(D.map P.toLinearMap) : Set H) ⊆
      Subtype.val '' range (energyGraphProjection P D) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    let u' : D.topologicalClosure := ⟨u, D.le_topologicalClosure hu⟩
    exact ⟨energyGraphProjection P D u', ⟨u', rfl⟩, rfl⟩
  exact (closure_mono hsubset) y.property
theorem norm_energyGraphProjection_le (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    ‖energyGraphProjection P D‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact P.le_opNorm (x : E)
private theorem completeSubmoduleClosure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (D : Submodule ℂ X) :
    CompleteSpace D.topologicalClosure :=
  completeSpace_coe_iff_isComplete.mpr D.isClosed_topologicalClosure.isComplete
variable [CompleteSpace E] [CompleteSpace H]
noncomputable def energyGraphResolvent (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    (D.map P.toLinearMap).topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact energyResolvent (energyGraphProjection P D)
theorem energyGraphResolvent_properties (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (hP : ‖P‖ ≤ 1) :
    Function.Injective (energyGraphResolvent P D) ∧
    (energyGraphResolvent P D).IsPositive ∧ ‖energyGraphResolvent P D‖ ≤ 1 := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact ⟨energyResolvent_injective _ (energyGraphProjection_denseRange P D),
    energyResolvent_positive_contraction _ ((norm_energyGraphProjection_le P D).trans hP)⟩
end H1Spectrum
end
/- H1S1PoincareEnergySpace -/
section
open Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
abbrev PoincareL2 (q : ℕ) := Lp ℂ 2 (volume.restrict (gamma0PoincareDomain q))
abbrev PoincareGraph (q : ℕ) :=
  WithLp 2 (PoincareL2 q × WithLp 2 (PoincareL2 q × PoincareL2 q))
def scaledDerivative (Φ : ℍ → ℂ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * poincareDifferential Φ z v
structure PoincareEnergyTest (q : ℕ) where
  toFun : ℍ → ℂ
  smooth : ∀ z : ℍ, ContDiffAt ℝ 1 (toFun ∘ UpperHalfPlane.ofComplex) (z : ℂ)
  invariant : ∀ (g : effectiveGamma0 q) z, toFun (g • z) = toFun z
  value_mem : MemLp toFun 2 (volume.restrict (gamma0PoincareDomain q))
  x_mem : MemLp (scaledDerivative toFun 1) 2 (volume.restrict (gamma0PoincareDomain q))
  y_mem : MemLp (scaledDerivative toFun Complex.I) 2 (volume.restrict (gamma0PoincareDomain q))
def PoincareEnergyTest.vector {q : ℕ} (f : PoincareEnergyTest q) : PoincareGraph q :=
  WithLp.toLp 2 (f.value_mem.toLp f.toFun,
    WithLp.toLp 2 (f.x_mem.toLp (scaledDerivative f.toFun 1),
      f.y_mem.toLp (scaledDerivative f.toFun Complex.I)))
def poincareValueProjection (q : ℕ) : PoincareGraph q →L[ℂ] PoincareL2 q :=
  WithLp.fstL 2 ℂ _ _
def poincareGraphCore (q : ℕ) : Submodule ℂ (PoincareGraph q) :=
  Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q)))
abbrev PoincareSpectralSpace (q : ℕ) :=
  ((poincareGraphCore q).map (poincareValueProjection q).toLinearMap).topologicalClosure
def poincareResolvent (q : ℕ) : PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  H1Spectrum.energyGraphResolvent (poincareValueProjection q) (poincareGraphCore q)
theorem poincareResolvent_properties (q : ℕ) :
    Injective (poincareResolvent q) ∧ (poincareResolvent q).IsPositive ∧ ‖poincareResolvent q‖ ≤ 1 :=
  H1Spectrum.energyGraphResolvent_properties _ _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      change ‖WithLp.fst u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using WithLp.norm_fst_le (PoincareL2 q) u)
def PoincareEnergyTest.coreVector {q : ℕ} (f : PoincareEnergyTest q) :
    (poincareGraphCore q).topologicalClosure :=
  ⟨f.vector, (poincareGraphCore q).le_topologicalClosure (Submodule.subset_span (mem_range_self f))⟩
def PoincareEnergyTest.spectralVector {q : ℕ} (f : PoincareEnergyTest q) : PoincareSpectralSpace q :=
  H1Spectrum.energyGraphProjection _ _ f.coreVector
end
end H1.ShortC2
end
/- H1S1PoincareEnergySeed -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal Topology
namespace H1.ShortC2
noncomputable section
private theorem continuous_scaledDerivative {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (v : ℂ) :
    Continuous (scaledDerivative Φ v) :=
  (Complex.continuous_ofReal.comp continuous_im).mul
    ((continuous_poincareDifferential_of_chart hΦ).clm_apply continuous_const)
private theorem energyDensity_eq_scaledDerivative (Φ Ψ : ℍ → ℂ) (z : ℍ) :
    poincareEnergyDensity Φ Ψ z =
      scaledDerivative Φ 1 z * conj (scaledDerivative Ψ 1 z) +
        scaledDerivative Φ Complex.I z * conj (scaledDerivative Ψ Complex.I z) := by
  simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring
private theorem continuous_energyDensity {Φ Ψ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hΨ : ∀ z : ℍ, ContDiffAt ℝ 1 (Ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareEnergyDensity Φ Ψ) := by
  rw [show poincareEnergyDensity Φ Ψ = _ from funext (energyDensity_eq_scaledDerivative Φ Ψ)]
  exact ((continuous_scaledDerivative hΦ 1).mul
    (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ 1))).add
      ((continuous_scaledDerivative hΦ Complex.I).mul
        (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ Complex.I)))
private theorem differential_zero_of_height_support {ψ : ℍ → ℂ} {a b : ℝ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b) (z : ℍ) (hz : z.im ∉ Icc a b) :
    poincareDifferential ψ z = 0 := by
  unfold poincareDifferential
  have hN : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (UpperHalfPlane.ofComplex w).im ∉ Icc a b := by
    have hc : ContinuousAt (fun w : ℂ => (UpperHalfPlane.ofComplex w).im) (z : ℂ) :=
      continuous_im.continuousAt.comp (UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z, mem_univ z, rfl⟩))
    have hzt : (UpperHalfPlane.ofComplex (z : ℂ)).im ∈ (Icc a b)ᶜ := by
      change (UpperHalfPlane.ofComplex (z : ℂ)).im ∉ Icc a b
      rwa [UpperHalfPlane.ofComplex_apply]
    have hn := hc (isClosed_Icc.isOpen_compl.mem_nhds hzt)
    filter_upwards [hn] with w hw
    exact hw
  have he : (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (z : ℂ)] ψ ∘ UpperHalfPlane.ofComplex :=
    hN.mono fun w hw => (not_ne_iff.mp (mt (hs (UpperHalfPlane.ofComplex w)) hw)).symm
  exact ((hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)).congr_of_eventuallyEq he.symm).fderiv
def energyTestOfSeed {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 < a) {ψ : ℍ → ℂ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b)
    (hψ : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ (g : translationSubgroup q) z, ψ (g • z) = ψ z) : PoincareEnergyTest q := by
  let Φ := gamma0PoincareSeries q ψ
  have hLower (z : ℍ) (hz : ψ z ≠ 0) : a ≤ z.im := (hs z hz).1
  have hΦ := gamma0PoincareSeries_contDiffAt q ha hLower hψ
  have hInvΦ := gamma0PoincareSeries_invariant q ψ hInv
  have hCψ := continuous_of_upperHalfPlane_chart hψ
  have hCΦ : Continuous Φ := continuous_of_upperHalfPlane_chart hΦ
  have hVal : MemLp Φ 2 (volume.restrict (gamma0PoincareDomain q)) := by
    apply (memLp_two_iff_integrable_sq_norm hCΦ.aestronglyMeasurable).2
    refine ⟨(hCΦ.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hStrip : IntegrableOn (fun z => ‖ψ z‖^2) translationStrip volume :=
      integrableOn_translationStrip_of_compact_height
        (hCψ.norm.pow 2) ha fun z hz => by
          have : ψ z = 0 := not_ne_iff.mp (mt (hs z) hz)
          simp [this]
    have hStrip' : (∫⁻ z in translationStrip, poincareDensity (ψ z)) < ⊤ := by
      simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)]
        using hStrip.hasFiniteIntegral
    have hNorm := gamma0Poincare_layer_norm hq ha ψ hCψ.measurable hInv hs
    have hSphere : (∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z)) < ⊤ :=
      hNorm.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hStrip')
    simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)] using hSphere
  have hE := continuous_energyDensity hψ hΦ
  have hEΦ := continuous_energyDensity hΦ hΦ
  have hStripE : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume := by
    refine integrableOn_translationStrip_of_compact_height hE (b := b) ha fun z hz => ?_
    rw [poincareEnergyDensity, differential_zero_of_height_support hs z hz]
    simp [poincareEnergy]
  have hInt : IntegrableOn (poincareEnergyDensity Φ Φ) (gamma0PoincareDomain q) volume :=
    gamma0PoincareEnergy_integrableOn ha hLower
      (fun z => (hψ z).differentiableAt (by norm_num))
      (fun z => (hΦ z).differentiableAt (by norm_num)) hInv hInvΦ hE.measurable hEΦ.measurable hStripE
  have hReal : IntegrableOn (fun z => ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2)
      (gamma0PoincareDomain q) volume := by
    have hEq (z : ℍ) : (poincareEnergyDensity Φ Φ z).re =
        ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2 := by
      rw [energyDensity_eq_scaledDerivative]
      simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hInt.re.congr (Eventually.of_forall hEq)
  refine ⟨Φ, hΦ, hInvΦ, hVal, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ 1).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ 1).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ Complex.I z‖])
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ Complex.I).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ Complex.I).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ 1 z‖])
private theorem contDiff_ofReal_one : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := by
    funext t
    simp [A, Complex.real_smul]
  rw [← hA]
  exact A.contDiff
theorem contDiffAt_radialHalfPlane (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (z : ℍ) :
    ContDiffAt ℝ 1 (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hre : ContDiff ℝ 1 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hPhase : ContDiff ℝ 1 (fun w : ℂ => poincarePhase n w.re) := by
    change ContDiff ℝ 1 (fun w : ℂ => Complex.exp (poincareAngular n*(w.re : ℂ)))
    have harg : ContDiff ℝ 1 (fun w : ℂ => poincareAngular n*(w.re : ℂ)) :=
      contDiff_const.mul (contDiff_ofReal_one.comp hre)
    have hExp : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    exact (hExp.restrict_scalars ℝ).comp harg
  have hRad : ContDiff ℝ 1 (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) :=
    hφ.comp (contDiff_const.mul him)
  have hF : ContDiff ℝ 1 F := by
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hRad.mul hPhase).mul contDiff_const
  apply hF.contDiffAt.congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
def radialEnergyTest {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ y ∉ Icc a b, φ ((n.natAbs : ℝ)*y) = 0) :
    PoincareEnergyTest q :=
  energyTestOfSeed hq (b := b) ha (fun z hz => by
    by_contra hz'
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hs z.im hz', zero_mul, zero_div]))
    (contDiffAt_radialHalfPlane n hφ) (radialHalfPlane_translation q n φ)
end
end H1.ShortC2
end
/- H1S1RadialVector -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal InnerProductSpace
namespace H1.ShortC2
noncomputable section
def compactRadialVector {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    PoincareSpectralSpace q := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  refine (radialEnergyTest hq n (div_pos ha hN) (b := b/(n.natAbs:ℝ)) hφ ?_).spectralVector
  intro y hy
  apply hs
  intro hu
  exact hy ⟨(div_le_iff₀ hN).2 (by simpa only [mul_comm] using hu.1),
    (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hu.2)⟩
theorem PoincareEnergyTest.coe_spectralVector_ae {q : ℕ} (f : PoincareEnergyTest q) :
    (⇑f.spectralVector.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] f.toFun :=
  f.value_mem.coeFn_toLp
theorem coe_compactRadialVector_ae {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    (⇑(compactRadialVector hq hn ha hφ hs : PoincareSpectralSpace q).val : ℍ → ℂ) =ᵐ[
      volume.restrict (gamma0PoincareDomain q)] gamma0PoincareSeries q (poincareRadialHalfPlane n φ) := by
  unfold compactRadialVector
  apply PoincareEnergyTest.coe_spectralVector_ae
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
def RealRadialTest.vector {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) : PoincareSpectralSpace q :=
  compactRadialVector hq hn (b := Classical.choose φ.zero_above) ha
    (Complex.ofRealCLM.contDiff.comp φ.smooth) (fun u hu => by
      rcases lt_or_ge u a with h | h
      · simp [φ.zero_below u h]
      · have h' : Classical.choose φ.zero_above < u := lt_of_not_ge fun hh => hu ⟨h, hh⟩
        simp [Classical.choose_spec φ.zero_above u h'])
theorem RealRadialTest.vector_ae {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (⇑(φ.vector ha hq hn).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (poincareRadialHalfPlane n fun u => (φ.toFun u : ℂ)) :=
  coe_compactRadialVector_ae _ _ _ _ _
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
/- H1S1InverseResidues -/
section
open Finset
namespace H1.ShortC2
noncomputable section
private def positiveRep (K : ℕ) : Finset ℤ :=
  (Icc 1 K).map ⟨Int.ofNat, Int.ofNat_injective⟩
private def negativeRep (K : ℕ) : Finset ℤ :=
  (Icc 1 K).map ⟨fun n : ℕ => -(n : ℤ), fun _ _ h =>
    Int.ofNat_injective (neg_injective h)⟩
private def signedRep (K : ℕ) : Finset ℤ := positiveRep K ∪ negativeRep K
private theorem positiveRep_pos {K : ℕ} {a : ℤ} (ha : a ∈ positiveRep K) : 0 < a := by
  obtain ⟨n,hn,rfl⟩ := mem_map.1 ha
  change (0:ℤ) < (n:ℤ)
  exact_mod_cast (zero_lt_one.trans_le (mem_Icc.1 hn).1)
private theorem negativeRep_neg {K : ℕ} {a : ℤ} (ha : a ∈ negativeRep K) : a < 0 := by
  obtain ⟨n,hn,rfl⟩ := mem_map.1 ha
  change -(n:ℤ) < 0
  exact neg_lt_zero.mpr (by exact_mod_cast (mem_Icc.1 hn).1)
private theorem mem_signedRep {K : ℕ} {a : ℤ} :
    a ∈ signedRep K ↔ a ≠ 0 ∧ a.natAbs ≤ K := by
  constructor
  · intro ha
    rcases mem_union.1 ha with h | h
    · obtain ⟨n,hn,rfl⟩ := mem_map.1 h
      simpa [Nat.one_le_iff_ne_zero] using mem_Icc.1 hn
    · obtain ⟨n,hn,rfl⟩ := mem_map.1 h
      change -(n:ℤ) ≠ 0 ∧ (-(n:ℤ)).natAbs ≤ K
      simpa [Nat.one_le_iff_ne_zero] using mem_Icc.1 hn
  · rintro ⟨ha,hK⟩
    have h : a.natAbs ∈ Icc 1 K := mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.mpr
      (fun hz => ha (Int.natAbs_eq_zero.mp hz)),hK⟩
    rcases Int.natAbs_eq a with he | he
    · exact mem_union_left _ (mem_map.2 ⟨a.natAbs,h,he.symm⟩)
    · exact mem_union_right _ (mem_map.2 ⟨a.natAbs,h,he.symm⟩)
private theorem inv_sum_signedRep_le (K : ℕ) :
    (∑ a ∈ signedRep K, ((a.natAbs : ℝ))⁻¹) ≤ 2*(1+Real.log K) := by
  have hd : Disjoint (positiveRep K) (negativeRep K) := disjoint_left.2 fun _ hp hn =>
    (positiveRep_pos hp).not_ge (negativeRep_neg hn).le
  rw [signedRep,sum_union hd,positiveRep,negativeRep,sum_map,sum_map]
  change (∑ a ∈ Icc 1 K, (((a:ℤ).natAbs:ℝ))⁻¹)+
    (∑ a ∈ Icc 1 K, (((-(a:ℤ)).natAbs:ℝ))⁻¹) ≤ _
  simp only [Int.natAbs_neg,Int.natAbs_natCast]
  have h : (∑ a ∈ Icc 1 K, ((a:ℝ))⁻¹) = (harmonic K:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  rw [h]
  linarith only [harmonic_le_one_add_log K]
def inverseResidueWeight (c : ℕ) (M : ℝ) (a : ℤ) : ℝ :=
  min M ((c:ℝ)/(a.natAbs:ℝ))
private theorem inverseResidueWeight_nonneg (c : ℕ) {M : ℝ} (hM : 0 ≤ M) (a : ℤ) :
    0 ≤ inverseResidueWeight c M a := le_min hM (by positivity)
private def inversePairs (K c : ℕ) : Finset (ℤ × ℤ) :=
  ((signedRep K) ×ˢ (signedRep K)).filter fun ab => (c:ℤ) ∣ ab.1*ab.2-1
def inversePairTerm (M N : ℝ) (c : ℕ) (ab : ℤ × ℤ) : ℝ :=
  inverseResidueWeight c M ab.1 * inverseResidueWeight c N ab.2 / c
private theorem inversePairTerm_nonneg {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (c : ℕ) (ab : ℤ × ℤ) : 0 ≤ inversePairTerm M N c ab :=
  div_nonneg (mul_nonneg (inverseResidueWeight_nonneg c hM _) (inverseResidueWeight_nonneg c hN _))
    (Nat.cast_nonneg _)
theorem inverse_pairs_weighted_sum_le {K : ℕ} (hK : 1 ≤ K)
    {M N D : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hdiv : ∀ t : ℕ, t ≤ K^2+1 → (t.divisors.card : ℝ) ≤ D) :
    (∑ c ∈ Icc 1 K, ∑ ab ∈ inversePairs K c, inversePairTerm M N c ab) ≤
      2*M*N*(1+Real.log K)+4*D*K*(1+Real.log K)^2 := by
  classical
  let P := signedRep K ×ˢ signedRep K
  let J := Icc 1 K
  let w (ab : ℤ × ℤ) := ((ab.1.natAbs:ℝ))⁻¹ * ((ab.2.natAbs:ℝ))⁻¹
  let A := ({(1,1),(-1,-1)} : Finset (ℤ × ℤ))
  have hA : P.filter (fun ab => ab.1*ab.2 = 1) ⊆ A := by
    intro ab hab
    have hEq := (mem_filter.1 hab).2
    have hAbs : ab.1.natAbs*ab.2.natAbs = 1 := by
      simpa only [Int.natAbs_mul,Int.natAbs_one] using congrArg Int.natAbs hEq
    have h₁ : ab.1.natAbs = 1 := Nat.eq_one_of_dvd_one (Dvd.intro _ hAbs)
    obtain ha | ha := Int.natAbs_eq ab.1 <;> rw [h₁] at ha
    · have hb : ab.2 = 1 := by simpa [ha] using hEq
      simp [A,Prod.ext_iff,ha,hb]
    · have hb : ab.2 = -1 := by
        have ha' : ab.1 = -1 := ha
        rw [ha',neg_one_mul] at hEq
        linarith
      simp [A,Prod.ext_iff,ha,hb]
  have hJ (c : ℕ) (hc : c ∈ J) : 0 < (c:ℝ) := by
    exact_mod_cast (mem_Icc.1 hc).1
  have hH : (∑ c ∈ J, ((c:ℝ))⁻¹) ≤ 1+Real.log K := by
    simpa only [J,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K
  have hP₁ (ab : ℤ × ℤ) :
      (∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), inversePairTerm M N c ab) ≤
        M*N*(1+Real.log K) := by
    calc
      _ ≤ ∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), M*N*((c:ℝ))⁻¹ := by
        apply sum_le_sum
        intro c _
        simp only [inversePairTerm,div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (min_le_left _ _) (min_le_left _ _) (inverseResidueWeight_nonneg c hN _) hM)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ ∑ c ∈ J, M*N*((c:ℝ))⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = M*N*(∑ c ∈ J, ((c:ℝ))⁻¹) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (mul_nonneg hM hN)
  have hP₂ (ab : ℤ × ℤ) (hab : ab ∈ P) (hprod : ab.1*ab.2 ≠ 1) :
      (∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), inversePairTerm M N c ab) ≤ D*K*w ab := by
    let t := (ab.1*ab.2-1).natAbs
    let V := J.filter fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1
    have ht : t ≠ 0 := fun h => hprod (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h))
    have hAbs₁ := (mem_signedRep.1 (mem_product.1 hab).1).2
    have hAbs₂ := (mem_signedRep.1 (mem_product.1 hab).2).2
    have htK : t ≤ K^2+1 := by
      calc
        t ≤ (ab.1*ab.2).natAbs+(-1:ℤ).natAbs := Int.natAbs_add_le _ _
        _ ≤ K^2+1 := by simpa only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_one,pow_two]
          using Nat.add_le_add_right (Nat.mul_le_mul hAbs₁ hAbs₂) 1
    have hV : V ⊆ t.divisors := fun c hc => Nat.mem_divisors.2 ⟨Int.natCast_dvd.1 (mem_filter.1 hc).2,ht⟩
    have hcard : (V.card:ℝ) ≤ D :=
      (by exact_mod_cast card_le_card hV : (V.card:ℝ) ≤ t.divisors.card).trans (hdiv t htK)
    have hw : 0 ≤ w ab := by dsimp only [w]; positivity
    calc
      _ ≤ ∑ c ∈ V, (K:ℝ)*w ab := by
        apply sum_le_sum
        intro c hc
        have hcp := hJ c (mem_filter.1 hc).1
        have hck : (c:ℝ) ≤ K := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hc).1).2
        unfold inversePairTerm
        calc
          _ ≤ (((c:ℝ)/(ab.1.natAbs:ℝ))*((c:ℝ)/(ab.2.natAbs:ℝ)))/(c:ℝ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul (min_le_right _ _) (min_le_right _ _) (inverseResidueWeight_nonneg c hN _) (by positivity)) hcp.le
          _ = (c:ℝ)*w ab := by
            dsimp only [w]
            simp only [div_eq_mul_inv]
            field_simp [hcp.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_right hck hw
      _ = (V.card:ℝ)*((K:ℝ)*w ab) := by simp [nsmul_eq_mul]
      _ ≤ D*((K:ℝ)*w ab) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) hw)
      _ = _ := by ring
  have hSwap :
      (∑ c ∈ J, ∑ ab ∈ inversePairs K c, inversePairTerm M N c ab) =
        ∑ ab ∈ P, ∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), inversePairTerm M N c ab := by
    simp only [inversePairs,sum_filter,P]
    exact sum_comm
  rw [hSwap,← sum_filter_add_sum_filter_not P (fun ab : ℤ × ℤ => ab.1*ab.2 = 1)]
  have h₁ :
      (∑ ab ∈ P.filter (fun ab => ab.1*ab.2 = 1),
        ∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), inversePairTerm M N c ab)
      ≤ 2*M*N*(1+Real.log K) := by
    have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
    calc
      _ ≤ ∑ _ab ∈ P.filter (fun ab => ab.1*ab.2 = 1), M*N*(1+Real.log K) :=
        sum_le_sum (fun ab _ => hP₁ ab)
      _ ≤ ∑ _ab ∈ A, M*N*(1+Real.log K) := sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
      _ = _ := by simp [A,Prod.ext_iff,nsmul_eq_mul]; ring
  have h₂ :
      (∑ ab ∈ P.filter (fun ab => ¬ ab.1*ab.2 = 1),
        ∑ c ∈ J.filter (fun c : ℕ => (c:ℤ) ∣ ab.1*ab.2-1), inversePairTerm M N c ab)
      ≤ 4*D*K*(1+Real.log K)^2 := by
    calc
      _ ≤ ∑ ab ∈ P.filter (fun ab => ¬ ab.1*ab.2 = 1), D*K*w ab :=
        sum_le_sum (fun ab hab => hP₂ ab (mem_filter.1 hab).1 (mem_filter.1 hab).2)
      _ ≤ ∑ ab ∈ P, D*K*w ab := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp only [w]; positivity)
      _ = D*K*(∑ a ∈ signedRep K, ((a.natAbs:ℝ))⁻¹)^2 := by
        rw [← mul_sum,pow_two]
        congr 1
        rw [sum_mul]
        simp only [P,sum_product,w,mul_sum]
      _ ≤ D*K*(2*(1+Real.log K))^2 := by
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) (inv_sum_signedRep_le K) 2) (by positivity)
      _ = _ := by ring
  exact add_le_add h₁ h₂
theorem balanced_inverse_mem_pairs {K c : ℕ} (hc : 1 < c) (hcK : c ≤ K) (u : (ZMod c)ˣ) :
    ((u : ZMod c).valMinAbs, ((u⁻¹ : (ZMod c)ˣ) : ZMod c).valMinAbs) ∈ inversePairs K c := by
  let : NeZero c := ⟨(zero_lt_one.trans hc).ne'⟩
  let : Nontrivial (ZMod c) := ZMod.nontrivial_iff.2 (ne_of_gt hc)
  refine mem_filter.2 ⟨mem_product.2 ⟨?_,?_⟩,?_⟩
  · exact mem_signedRep.2 ⟨fun h => u.ne_zero ((ZMod.valMinAbs_eq_zero _).1 h),
      (ZMod.natAbs_valMinAbs_le _).trans ((Nat.div_le_self _ _).trans hcK)⟩
  · exact mem_signedRep.2 ⟨fun h => u⁻¹.ne_zero ((ZMod.valMinAbs_eq_zero _).1 h),
      (ZMod.natAbs_valMinAbs_le _).trans ((Nat.div_le_self _ _).trans hcK)⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    simp only [Units.mul_inv,sub_self]
def inverseUnitMass (c : ℕ) (M N : ℝ) : ℝ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact ∑ u : (ZMod c)ˣ,
    inversePairTerm M N c ((u : ZMod c).valMinAbs, ((u⁻¹ : (ZMod c)ˣ) : ZMod c).valMinAbs)
theorem inverseUnitMass_eq_sum {c : ℕ} [NeZero c] (M N : ℝ) :
    inverseUnitMass c M N = ∑ u : (ZMod c)ˣ,
      inversePairTerm M N c ((u : ZMod c).valMinAbs, ((u⁻¹ : (ZMod c)ˣ) : ZMod c).valMinAbs) := by
  rw [inverseUnitMass,dif_neg (NeZero.ne c)]
theorem inverse_units_weighted_sum_le {K : ℕ} (hK : 1 ≤ K)
    {M N D : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hdiv : ∀ t : ℕ, t ≤ K^2+1 → (t.divisors.card : ℝ) ≤ D) :
    (∑ c ∈ Icc 2 K, inverseUnitMass c M N) ≤
      2*M*N*(1+Real.log K)+4*D*K*(1+Real.log K)^2 := by
  classical
  calc
    _ ≤ ∑ c ∈ Icc 2 K, ∑ ab ∈ inversePairs K c, inversePairTerm M N c ab := by
      apply sum_le_sum
      intro c hc
      obtain ⟨hc₁,hcK⟩ := mem_Icc.1 hc
      let : NeZero c := ⟨by omega⟩
      let e : (ZMod c)ˣ ↪ ℤ × ℤ := ⟨fun u =>
        ((u : ZMod c).valMinAbs, ((u⁻¹ : (ZMod c)ˣ) : ZMod c).valMinAbs),
        fun _ _ h => Units.ext (ZMod.injective_valMinAbs (congrArg Prod.fst h))⟩
      rw [inverseUnitMass_eq_sum]
      calc
        _ = ∑ ab ∈ (Finset.univ : Finset (ZMod c)ˣ).map e, inversePairTerm M N c ab := by
          rw [sum_map]
          apply sum_congr
          · ext u
            simp
          · intro _ _
            rfl
        _ ≤ _ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => inversePairTerm_nonneg hM hN _ _)
          intro ab hab
          obtain ⟨u,_,rfl⟩ := mem_map.1 hab
          exact balanced_inverse_mem_pairs hc₁ hcK u
    _ ≤ ∑ c ∈ Icc 1 K, ∑ ab ∈ inversePairs K c, inversePairTerm M N c ab :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide)) (fun _ _ _ =>
        sum_nonneg (fun _ _ => inversePairTerm_nonneg hM hN _ _))
    _ ≤ _ := inverse_pairs_weighted_sum_le hK hM hN hD hdiv
end
end H1.ShortC2
end
/- H1S1IntervalKloosterman -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
private theorem interval_character_norm_le {c : ℕ} [NeZero c] (A : ℤ) (L : ℕ) (t : ZMod c)
    (ht : t ≠ 0) : ‖intervalFourier c A L t‖ ≤ 2*inverseResidueWeight c L t.valMinAbs := by
  let k := t.val
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (fun hz => ht ((ZMod.val_eq_zero t).1 hz))
  have hkc : k < c := ZMod.val_lt _
  have hc : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have he : (k:ZMod c) = t := ZMod.natCast_zmod_val t
  let a := t.valMinAbs.natAbs
  have ha : a = min k (c-k) := ZMod.valMinAbs_natAbs_eq_min t
  have ha₀ : (0:ℝ) < a := by
    rw [ha]
    exact_mod_cast (lt_min (zero_lt_one.trans_le hk) (Nat.sub_pos_of_lt hkc))
  have ha₁ : (a:ℝ) ≤ (k:ℝ) := by rw [ha]; exact_mod_cast min_le_left k (c-k)
  have ha₂ : (a:ℝ) ≤ ((c-k:ℕ):ℝ) := by rw [ha]; exact_mod_cast min_le_right k (c-k)
  have hgeom := intervalFourier_norm_le_reciprocals A L k hk hkc
  rw [he] at hgeom
  have hGeom : ‖intervalFourier c A L t‖ ≤ 2*((c:ℝ)/(a:ℝ)) := calc
    _ ≤ (c:ℝ)*((k:ℝ)⁻¹+((c-k:ℕ):ℝ)⁻¹) := hgeom
    _ ≤ (c:ℝ)*((a:ℝ)⁻¹+(a:ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (inv_anti₀ ha₀ ha₁) (inv_anti₀ ha₀ ha₂)) hc.le
    _ = _ := by rw [div_eq_mul_inv]; ring
  have hTriv : ‖intervalFourier c A L t‖ ≤ L := by
    unfold intervalFourier
    refine (norm_sum_le _ _).trans ?_
    have hOne (x : ZMod c) : ‖ZMod.stdAddChar x‖ = 1 :=
      (ZMod.toCircle x).norm_coe
    simp [hOne]
  unfold inverseResidueWeight
  rw [mul_min_of_nonneg (b := (L:ℝ)) (c := (c:ℝ)/(a:ℝ)) (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min (hTriv.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))) hGeom
def intervalKloosterman (c : ℕ) (A B : ℤ) (I J : ℕ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact ∑ i ∈ range I, ∑ j ∈ range J,
    completeKloosterman c ((A : ZMod c)+(i:ZMod c)) (B+(j:ℤ))
private theorem intervalKloosterman_eq_fourier {c : ℕ} [NeZero c] (A B : ℤ) (I J : ℕ) :
    intervalKloosterman c A B I J = ∑ u : (ZMod c)ˣ,
      intervalFourier c A I (u:ZMod c)*intervalFourier c B J (↑u⁻¹:ZMod c) := by
  rw [intervalKloosterman,dif_neg (NeZero.ne c)]
  let f (i : ℕ) (u : (ZMod c)ˣ) : ℂ := ZMod.stdAddChar (((A:ZMod c)+(i:ZMod c))*(u:ZMod c))
  let g (j : ℕ) (u : (ZMod c)ˣ) : ℂ := ZMod.stdAddChar (((B:ZMod c)+(j:ZMod c))*(↑u⁻¹:ZMod c))
  have he (i j : ℕ) : completeKloosterman c ((A : ZMod c)+(i:ZMod c)) (B+(j:ℤ)) =
      ∑ u : (ZMod c)ˣ, f i u*g j u := by
    rw [completeKloosterman_eq_sum_units]
    apply sum_congr rfl
    intro u _
    simp only [f,g,Int.cast_add,Int.cast_natCast,AddChar.map_add_eq_mul]
  calc
    _ = ∑ i ∈ range I, ∑ u : (ZMod c)ˣ, ∑ j ∈ range J, f i u*g j u := by
      simp_rw [he]
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ u : (ZMod c)ˣ, ∑ i ∈ range I, ∑ j ∈ range J, f i u*g j u := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      simp only [← mul_sum,← sum_mul]
      simp only [intervalFourier,f,g,mul_comm]
theorem intervalKloosterman_norm_div_le {c : ℕ} (hc : 1 < c) (A B : ℤ) {I J : ℕ}
    {M N : ℝ} (hI : (I:ℝ) ≤ M) (hJ : (J:ℝ) ≤ N) :
    ‖intervalKloosterman c A B I J‖/c ≤ 4*inverseUnitMass c M N := by
  let : NeZero c := ⟨(zero_lt_one.trans hc).ne'⟩
  let : Nontrivial (ZMod c) := ZMod.nontrivial_iff.2 (ne_of_gt hc)
  rw [intervalKloosterman_eq_fourier,inverseUnitMass_eq_sum]
  have hc₀ : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (∑ u : (ZMod c)ˣ, ‖intervalFourier c A I (u:ZMod c)‖ *
        ‖intervalFourier c B J (↑u⁻¹:ZMod c)‖)/c := by
      refine div_le_div_of_nonneg_right ?_ hc₀
      simpa only [norm_mul] using (norm_sum_le univ
        (fun u : (ZMod c)ˣ => intervalFourier c A I (u:ZMod c)*intervalFourier c B J (↑u⁻¹:ZMod c)))
    _ = ∑ u : (ZMod c)ˣ, (‖intervalFourier c A I (u:ZMod c)‖*
        ‖intervalFourier c B J (↑u⁻¹:ZMod c)‖)/c := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro u _
      let a := (u:ZMod c).valMinAbs
      let b := ((u⁻¹ : (ZMod c)ˣ):ZMod c).valMinAbs
      have ha := (interval_character_norm_le A I (u:ZMod c) u.ne_zero).trans
        (mul_le_mul_of_nonneg_left (min_le_min_right _ hI) (by norm_num : 0 ≤ (2:ℝ)))
      have hb := (interval_character_norm_le B J (↑u⁻¹:ZMod c) (u⁻¹.ne_zero)).trans
        (mul_le_mul_of_nonneg_left (min_le_min_right _ hJ) (by norm_num : 0 ≤ (2:ℝ)))
      refine (div_le_div_of_nonneg_right (mul_le_mul ha hb (norm_nonneg _)
        (le_trans (norm_nonneg _) ha)) hc₀).trans_eq ?_
      change (2*inverseResidueWeight c M a)*(2*inverseResidueWeight c N b)/c =
        4*(inverseResidueWeight c M a*inverseResidueWeight c N b/c)
      ring
end
end H1.ShortC2
end
/- H1S1KloostermanVariation -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
private theorem prefix_partial_sum (a w : ℕ → ℂ) (L : ℕ) :
    (∑ i ∈ range L, w i*a i) = w L*(∑ i ∈ range L,a i)+
      ∑ i ∈ range L, (w i-w (i+1))*(∑ s ∈ range (i+1),a s) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have he : (∑ s ∈ range (L+1), a s) = (∑ s ∈ range L,a s)+a L := sum_range_succ _ _
    rw [sum_range_succ (fun i => w i*a i),ih,sum_range_succ (fun i =>
      (w i-w (i+1))*(∑ s ∈ range (i+1),a s))]
    rw [he]
    ring
def intervalMixedDifference (w : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (w i j-w (i+1) j)-(w i (j+1)-w (i+1) (j+1))
theorem weighted_rectangle_prefix_identity (a w : ℕ → ℕ → ℂ) (I J : ℕ)
    (hI : ∀ j, w I j = 0) (hJ : ∀ i, w i J = 0) :
    (∑ i ∈ range I, ∑ j ∈ range J, w i j*a i j) =
      ∑ i ∈ range I, ∑ j ∈ range J, intervalMixedDifference w i j *
        (∑ s ∈ range (i+1), ∑ t ∈ range (j+1), a s t) := by
  have hFirst (j : ℕ) :
      (∑ i ∈ range I, w i j*a i j) =
        ∑ i ∈ range I, (w i j-w (i+1) j)*(∑ s ∈ range (i+1),a s j) := by
    simpa only [hI,zero_mul,zero_add] using prefix_partial_sum (a · j) (w · j) I
  have hSecond (i : ℕ) :
      (∑ j ∈ range J, (w i j-w (i+1) j)*(∑ s ∈ range (i+1),a s j)) =
        ∑ j ∈ range J, intervalMixedDifference w i j *
          (∑ s ∈ range (i+1), ∑ t ∈ range (j+1), a s t) := by
    simpa only [hJ,sub_self,zero_mul,zero_add,intervalMixedDifference,sum_comm (s := range _)
      (t := range (i+1))] using
      prefix_partial_sum (fun j => ∑ s ∈ range (i+1),a s j) (fun j => w i j-w (i+1) j) J
  rw [sum_comm]
  simp_rw [hFirst]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => hSecond i)
def weightedKloostermanRectangle (c : ℕ) (A B : ℤ) (I J : ℕ) (w : ℕ → ℕ → ℂ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact ∑ i ∈ range I, ∑ j ∈ range J, w i j *
    completeKloosterman c ((A : ZMod c)+(i:ZMod c)) (B+(j:ℤ))
theorem norm_weightedKloostermanRectangle_div_le {c : ℕ} (hc : 1 < c) (A B : ℤ)
    (I J : ℕ) (w : ℕ → ℕ → ℂ) (hI : ∀ j, w I j = 0) (hJ : ∀ i, w i J = 0) :
    ‖weightedKloostermanRectangle c A B I J w‖/c ≤
      4*(∑ i ∈ range I, ∑ j ∈ range J, ‖intervalMixedDifference w i j‖)*inverseUnitMass c I J := by
  let : NeZero c := ⟨(zero_lt_one.trans hc).ne'⟩
  let δ := intervalMixedDifference w
  let K (i j : ℕ) := intervalKloosterman c A B (i+1) (j+1)
  have hEq : weightedKloostermanRectangle c A B I J w =
      ∑ i ∈ range I, ∑ j ∈ range J, δ i j*K i j := by
    rw [weightedKloostermanRectangle,dif_neg (NeZero.ne c),weighted_rectangle_prefix_identity _ _ _ _ hI hJ]
    simp only [δ,K,intervalKloosterman,dif_neg (NeZero.ne c)]
  rw [hEq]
  calc
    _ ≤ (∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j‖*‖K i j‖)/c := by
      refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))) (Nat.cast_nonneg _)
      simpa only [norm_mul] using norm_sum_le (range J) (fun j => δ i j*K i j)
    _ = ∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j‖*(‖K i j‖/c) := by
      simp only [div_eq_mul_inv,sum_mul,mul_assoc]
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j‖*(4*inverseUnitMass c I J) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      refine mul_le_mul_of_nonneg_left (intervalKloosterman_norm_div_le hc A B ?_ ?_) (norm_nonneg _)
      · exact_mod_cast (Nat.succ_le_of_lt (mem_range.1 hi))
      · exact_mod_cast (Nat.succ_le_of_lt (mem_range.1 hj))
    _ = _ := by simp only [← sum_mul]; ring
theorem weightedKloostermanRectangle_moduli_average {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 1, ∀ {K : ℕ} (hK : 1 ≤ K) (I J : ℕ) (A B : ℕ → ℤ)
      (w : ℕ → ℕ → ℕ → ℂ)
      (hI : ∀ c ∈ Icc 2 K, ∀ j, w c I j = 0)
      (hJ : ∀ c ∈ Icc 2 K, ∀ i, w c i J = 0)
      {V : ℝ} (hV : 0 ≤ V)
      (hvar : ∀ c ∈ Icc 2 K,
        (∑ i ∈ range I, ∑ j ∈ range J, ‖intervalMixedDifference (w c) i j‖) ≤ V),
      (∑ c ∈ Icc 2 K, ‖weightedKloostermanRectangle c (A c) (B c) I J (w c)‖/c) ≤
        V*(8*I*J*(1+Real.log K)+16*C*((K^2+1:ℕ):ℝ)^η*K*(1+Real.log K)^2) := by
  obtain ⟨C,hC,hD⟩ := H1Head.divisorCard_powerEnvelope η hη
  refine ⟨C,hC,?_⟩
  intro K hK I J A B w hI hJ V hV hvar
  let D := C*((K^2+1:ℕ):ℝ)^η
  have hdiv (t : ℕ) (ht : t ≤ K^2+1) : (t.divisors.card:ℝ) ≤ D :=
    (hD t).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast ht) hη.le) (zero_le_one.trans hC))
  have hmass (c : ℕ) (hc : c ∈ Icc 2 K) : 0 ≤ inverseUnitMass c I J := by
    let : NeZero c := ⟨by have h := (mem_Icc.1 hc).1; omega⟩
    rw [inverseUnitMass_eq_sum]
    apply sum_nonneg
    intro u _
    exact div_nonneg (mul_nonneg (le_min (Nat.cast_nonneg _) (by positivity))
      (le_min (Nat.cast_nonneg _) (by positivity))) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ c ∈ Icc 2 K, 4*V*inverseUnitMass c I J := by
      apply sum_le_sum
      intro c hc
      exact (norm_weightedKloostermanRectangle_div_le (mem_Icc.1 hc).1 (A c) (B c) I J
        (w c) (hI c hc) (hJ c hc)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hvar c hc) (by norm_num)) (hmass c hc))
    _ = 4*V*(∑ c ∈ Icc 2 K, inverseUnitMass c I J) := by rw [mul_sum]
    _ ≤ 4*V*(2*I*J*(1+Real.log K)+4*D*K*(1+Real.log K)^2) :=
      mul_le_mul_of_nonneg_left
        (inverse_units_weighted_sum_le hK (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hdiv)
        (by positivity)
    _ = _ := by dsimp only [D]; ring
end
end H1.ShortC2
end
/- H1S1SameCuspGramAverage -/
section
open Finset MeasureTheory
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
def sameCuspIntervalOrbitalWeight (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ)
    (c i j : ℕ) : ℂ :=
  if i < I ∧ j < J then
    ∫ u in Set.Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand (A+i) (B+j) c f g u ξ
  else 0
end
end H1.ShortC2
end
/- H1S1OrbitalFixedHeight -/
section
open MeasureTheory Set
open H1Head.BFI
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
def intervalOrbitDenominator (P Y c t ξ : ℝ) : ℝ := ξ^2+(c*t/(P*Y))^2
def orbitFrequencyFactor (P : ℝ) (v : ℝ → ℝ) (t α : ℝ) (n : ℤ) : ℂ :=
  ((v ((n.natAbs:ℝ)/P*t)/Real.sqrt ((n.natAbs:ℝ)/P):ℝ):ℂ) *
    gramFourierCharacter (α*(n:ℝ))
def commonHeightOrbitIntegrand (P Y c : ℝ) (v w : ℝ → ℝ) (j n : ℤ) (t ξ : ℝ) : ℂ :=
  let D := intervalOrbitDenominator P Y c t ξ
  ((t^2:ℝ):ℂ)⁻¹ *
    (orbitFrequencyFactor P v t (-ξ/c) n *
      orbitFrequencyFactor P w (t/D) (-ξ/(c*D)) j)
theorem continuousOn_commonHeightOrbitIntegrand {P Y c : ℝ} (hP : 0 < P) (hY : 0 < Y) (hc : 0 < c)
    {v w : ℝ → ℝ} (hv : Continuous v) (hw : Continuous w) (j n : ℤ) :
    ContinuousOn (Function.uncurry (commonHeightOrbitIntegrand P Y c v w j n)) (Ioi 0 ×ˢ univ) := by
  let D (x : ℝ × ℝ) := intervalOrbitDenominator P Y c x.1 x.2
  have hD : Continuous D := by unfold D intervalOrbitDenominator; fun_prop
  have ht (x : ℝ × ℝ) (hx : x ∈ Ioi (0:ℝ) ×ˢ univ) : 0 < x.1 := hx.1
  have hd (x : ℝ × ℝ) (hx : x ∈ Ioi (0:ℝ) ×ˢ univ) : 0 < D x := by
    dsimp only [D,intervalOrbitDenominator]
    have ht' := ht x hx
    positivity
  have hch : Continuous gramFourierCharacter := by unfold gramFourierCharacter; fun_prop
  have h₀ : ContinuousOn (fun x : ℝ × ℝ => x.1/D x) (Ioi 0 ×ˢ univ) :=
    continuous_fst.continuousOn.div hD.continuousOn (fun x hx => (hd x hx).ne')
  have h₁ : ContinuousOn (fun x : ℝ × ℝ => -x.2/(c*D x)) (Ioi (0:ℝ) ×ˢ univ) :=
    continuous_snd.neg.continuousOn.div (hD.const_mul c).continuousOn
      (fun x hx => mul_ne_zero hc.ne' (hd x hx).ne')
  have h₂ : Continuous (fun x : ℝ × ℝ => -x.2/c) := continuous_snd.neg.div_const _
  have hN : ContinuousOn (fun x : ℝ × ℝ => orbitFrequencyFactor P v x.1 (-x.2/c) n) (Ioi 0 ×ˢ univ) := by
    unfold orbitFrequencyFactor
    exact ((Complex.continuous_ofReal.comp
      ((hv.comp (continuous_fst.const_mul _)).div_const _)).mul
      (hch.comp (h₂.mul_const _))).continuousOn
  have hM : ContinuousOn (fun x : ℝ × ℝ => orbitFrequencyFactor P w (x.1/D x) (-x.2/(c*D x)) j)
      (Ioi 0 ×ˢ univ) := by
    unfold orbitFrequencyFactor
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((hw.comp_continuousOn (h₀.const_mul _)).div_const _)).mul
      (hch.comp_continuousOn (h₁.mul_const _))
  have hH : ContinuousOn (fun x : ℝ × ℝ => ((x.1^2:ℝ):ℂ)⁻¹) (Ioi 0 ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp (continuous_fst.pow 2)).continuousOn).inv₀
      (fun x hx => Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ht x hx).ne'))
  exact hH.mul (hN.mul hM)
private theorem commonHeightOrbit_pointwise {P Y c : ℝ} (hP : 0 < P) (hY : 0 < Y)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (v w : ℝ → ℝ) (t ξ : ℝ) (ht : 0 < t) :
    let N := (n.natAbs:ℝ)
    let M := (j.natAbs:ℝ)
    (N/(P*Y)) • twoCuspRadialIntegrand j n c (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
      (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) ((N/(P*Y))*t) ξ =
      commonHeightOrbitIntegrand P Y c v w j n t ξ := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let D := intervalOrbitDenominator P Y c t ξ
  let J := N/(P*Y)
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hJ : 0 < J := div_pos hN (mul_pos hP hY)
  have h₁ : c*(J*t)/N = c*t/(P*Y) := by dsimp only [J]; field_simp [hN.ne',hP.ne',hY.ne']
  have h₂ : Y*(J*t) = N/P*t := by dsimp only [J]; field_simp [hP.ne',hY.ne']
  have h₃ : Y*(M*(J*t)/N/D) = M/P*(t/D) := by
    dsimp only [J]
    field_simp [hN.ne',hP.ne',hY.ne']
  have hphase : ξ/c*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/D) =
      (-ξ/c)*(n:ℝ)+(-ξ/(c*D))*(j:ℝ) := by
    rw [div_mul_cancel₀ _ hN.ne',div_mul_cancel₀ _ hM.ne']
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hAmp :
      J*(N/((J*t)^2*Real.sqrt (N*M)))*(Real.sqrt Y)⁻¹*(Real.sqrt Y)⁻¹ =
        (t^2)⁻¹*(Real.sqrt (N/P))⁻¹*(Real.sqrt (M/P))⁻¹ := by
    have hYJ : J*Y = N/P := by dsimp only [J]; field_simp [hP.ne',hY.ne']
    have hNM := Real.sqrt_pos.2 (mul_pos hN hM)
    calc
      _ = N/(t^2*Real.sqrt (N*M)*(J*Y)) := by
        rw [mul_assoc _ (Real.sqrt Y)⁻¹,← mul_inv,← pow_two,Real.sq_sqrt hY.le]
        field_simp [hJ.ne',ht.ne',hY.ne',hNM.ne']
      _ = P/(t^2*Real.sqrt (N*M)) := by rw [hYJ]; field_simp [ht.ne',hP.ne',hN.ne',hNM.ne']
      _ = _ := by
        rw [Real.sqrt_mul hN.le,Real.sqrt_div hN.le,Real.sqrt_div hM.le]
        field_simp [ht.ne',(Real.sqrt_pos.2 hN).ne',(Real.sqrt_pos.2 hM).ne',(Real.sqrt_pos.2 hP).ne']
        rw [Real.sq_sqrt hP.le]
  change J • twoCuspRadialIntegrand j n c _ _ (J*t) ξ = _
  unfold twoCuspRadialIntegrand gramUnfoldedIntegrand gramSecondHeight gramUnfoldedPhase
  change J • (N/((J*t)^2*Real.sqrt (N*M))) •
    ((((v (Y*(J*t))/Real.sqrt Y:ℝ):ℂ)) *
      conj ((w (Y*(M*(J*t)/N/(ξ^2+(c*(J*t)/N)^2)))/Real.sqrt Y:ℝ):ℂ) *
      gramFourierCharacter (ξ/c*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/(ξ^2+(c*(J*t)/N)^2)))) = _
  rw [h₁, ← show D = ξ^2+(c*t/(P*Y))^2 from rfl, h₂,h₃,hphase]
  have hChar (a b : ℝ) : gramFourierCharacter (a+b) = gramFourierCharacter a*gramFourierCharacter b := by
    rw [gramFourierCharacter,gramFourierCharacter,gramFourierCharacter,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hChar]
  let X := N/((J*t)^2*Real.sqrt (N*M))
  let A := v (N/P*t)
  let B := w (M/P*(t/D))
  let E := gramFourierCharacter ((-ξ/c)*(n:ℝ))
  let F := gramFourierCharacter ((-ξ/(c*D))*(j:ℝ))
  let G := ((A:ℂ)*(B:ℂ))*E*F
  let Y₀ := (Real.sqrt Y:ℂ)
  let N₀ := (Real.sqrt (N/P):ℂ)
  let M₀ := (Real.sqrt (M/P):ℂ)
  have hA : (J:ℂ)*(X:ℂ)*Y₀⁻¹*Y₀⁻¹ = ((t^2:ℝ):ℂ)⁻¹*N₀⁻¹*M₀⁻¹ := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_inv] using congrArg Complex.ofReal hAmp
  change J • X • (((A/Real.sqrt Y:ℝ):ℂ)*conj ((B/Real.sqrt Y:ℝ):ℂ)*(E*F)) = _
  rw [Complex.conj_ofReal]
  calc
    _ = ((J:ℂ)*(X:ℂ)*Y₀⁻¹*Y₀⁻¹)*G := by
      simp only [G,Y₀,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
      ring
    _ = _ := by
      rw [hA]
      change ((t^2:ℝ):ℂ)⁻¹*N₀⁻¹*M₀⁻¹*G =
        ((t^2:ℝ):ℂ)⁻¹ * ((((A/Real.sqrt (N/P):ℝ):ℂ)*E)*(((B/Real.sqrt (M/P):ℝ):ℂ)*F))
      simp only [G,N₀,M₀,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
      ring
theorem scaledTwoCuspOrbit_eq_commonHeight {P Y c : ℝ} (hP : 0 < P) (hY : 0 < Y)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (v w : ℝ → ℝ) :
    (∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c
      (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ)) (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) u ξ) =
      ∫ t in Ioi (0:ℝ), ∫ ξ, commonHeightOrbitIntegrand P Y c v w j n t ξ := by
  let N := (n.natAbs:ℝ)
  let J := N/(P*Y)
  let F (u : ℝ) := ∫ ξ, twoCuspRadialIntegrand j n c
      (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ)) (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) u ξ
  have hJ : 0 < J := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)) (mul_pos hP hY)
  have he (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      (∫ ξ, commonHeightOrbitIntegrand P Y c v w j n t ξ) = J • F (J*t) := by
    dsimp only [F]
    rw [← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun ξ =>
      (commonHeightOrbit_pointwise hP hY hj hn v w t ξ ht).symm))
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_smul,integral_comp_mul_left_Ioi' F 0 hJ,mul_zero]
end
end H1.ShortC2
end
/- H1S1OrbitFrequencyVariation -/
section
open Finset
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
theorem gramFourierCharacter_norm (x : ℝ) : ‖gramFourierCharacter x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
private theorem gramFourierCharacter_sub_norm_le (x y : ℝ) :
    ‖gramFourierCharacter x-gramFourierCharacter y‖ ≤ 2*Real.pi*|x-y| := by
  have hm : gramFourierCharacter (x-y)*gramFourierCharacter y = gramFourierCharacter x := by
    unfold gramFourierCharacter
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h : gramFourierCharacter x-gramFourierCharacter y =
      (gramFourierCharacter (x-y)-1)*gramFourierCharacter y := by
    rw [sub_mul,one_mul,hm]
  rw [h,norm_mul,gramFourierCharacter_norm,mul_one]
  have he : gramFourierCharacter (x-y) = Complex.exp (Complex.I*(↑(2*Real.pi*(x-y)):ℂ)) := by
    simp only [gramFourierCharacter,mul_comm]
  rw [he]
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
    using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y)))
private theorem inv_sqrt_diff_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 ≤ (Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹ ∧
      (Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹ ≤ y-x := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hX := Real.sqrt_pos.2 hx₀
  have hY := Real.sqrt_pos.2 hy₀
  have hsX : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hsY : 1 ≤ Real.sqrt y := hsX.trans (Real.sqrt_le_sqrt hxy)
  have hA : 0 ≤ Real.sqrt y-Real.sqrt x := sub_nonneg.2 (Real.sqrt_le_sqrt hxy)
  have hB : Real.sqrt y-Real.sqrt x ≤ y-x := calc
    _ ≤ (Real.sqrt y-Real.sqrt x)*(Real.sqrt y+Real.sqrt x) :=
      le_mul_of_one_le_right hA (by linarith only [hsX,hsY])
    _ = y-x := by
      calc
        _ = (Real.sqrt y)^2-(Real.sqrt x)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hx₀.le,Real.sq_sqrt hy₀.le]
  have hz : 1 ≤ Real.sqrt x*Real.sqrt y :=
    one_le_mul_of_one_le_of_one_le hsX hsY
  have h : (Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹ =
      (Real.sqrt y-Real.sqrt x)/(Real.sqrt x*Real.sqrt y) := by field_simp [hX.ne',hY.ne']
  rw [h]
  exact ⟨div_nonneg hA (by positivity), (div_le_self hA hz).trans hB⟩
theorem orbitFrequencyFactor_norm_le {P K : ℝ} (hP : 0 < P) {v : ℝ → ℝ}
    (hv : ∀ u, |v u| ≤ K) {n : ℤ} (hn : P ≤ (n.natAbs:ℝ)) (t α : ℝ) :
    ‖orbitFrequencyFactor P v t α n‖ ≤ K := by
  have hR : 1 ≤ (n.natAbs:ℝ)/P := (le_div_iff₀ hP).2 (by simpa only [one_mul] using hn)
  have hs : 1 ≤ Real.sqrt ((n.natAbs:ℝ)/P) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hR
  simp only [orbitFrequencyFactor,norm_mul,gramFourierCharacter_norm,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) hs).trans (hv _)
theorem orbitFrequencyFactor_adjacent_le {P K T U : ℝ} (hP : 0 < P) (hK : 0 ≤ K)
    {v : ℝ → ℝ} (hv : ∀ u, |v u| ≤ K) (hL : ∀ x y, |v x-v y| ≤ K*|x-y|)
    {n : ℤ} (hn : P ≤ (n:ℝ)) {t α : ℝ} (ht : |t| ≤ T) (hα : |α| ≤ U/P) :
    ‖orbitFrequencyFactor P v t α (n+1)-orbitFrequencyFactor P v t α n‖ ≤
      K*(T+1+2*Real.pi*U)/P := by
  let x := (n:ℝ)/P
  let y := ((n:ℝ)+1)/P
  have hx : 1 ≤ x := (le_div_iff₀ hP).2 (by simpa only [one_mul] using hn)
  have hxy : y-x = P⁻¹ := by dsimp only [y,x]; simp only [div_eq_mul_inv]; ring
  have hxy' : x ≤ y := sub_nonneg.1 (hxy ▸ inv_nonneg.mpr hP.le)
  have hS : 1 ≤ Real.sqrt y := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hx.trans hxy')
  have hvs : |v (y*t)-v (x*t)| ≤ K*T/P := calc
    _ ≤ K*|(y-x)*t| := by rw [sub_mul]; exact hL _ _
    _ ≤ K*(P⁻¹*T) := by rw [abs_mul,hxy,abs_of_pos (inv_pos.mpr hP)]; gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring
  have hdiff : |v (y*t)/Real.sqrt y-v (x*t)/Real.sqrt x| ≤ K*(T+1)/P := by
    let z := (Real.sqrt x)⁻¹-(Real.sqrt y)⁻¹
    have hZ := inv_sqrt_diff_le hx hxy'
    have he : v (y*t)/Real.sqrt y-v (x*t)/Real.sqrt x =
        (v (y*t)-v (x*t))/Real.sqrt y-v (x*t)*z := by
      dsimp only [z]
      simp only [div_eq_mul_inv]
      ring
    rw [he]
    calc
      _ ≤ |(v (y*t)-v (x*t))/Real.sqrt y|+|v (x*t)*z| := abs_sub _ _
      _ ≤ K*T/P+K/P := by
        rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_mul,abs_of_nonneg hZ.1]
        exact add_le_add ((div_le_self (abs_nonneg _) hS).trans hvs)
          ((mul_le_mul (hv _) (hZ.2.trans_eq hxy) hZ.1 hK).trans_eq (by rw [div_eq_mul_inv]))
      _ = _ := by ring
  have hCast (m : ℤ) (hm : 0 ≤ m) : (m.natAbs:ℝ) = (m:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hm)
  have hn₀ : 0 ≤ n := by exact_mod_cast hP.le.trans hn
  have hnp : 0 ≤ n+1 := by omega
  have hPhase : ‖gramFourierCharacter (α*((n:ℝ)+1))-gramFourierCharacter (α*(n:ℝ))‖ ≤
      2*Real.pi*(U/P) := by
    refine (gramFourierCharacter_sub_norm_le _ _).trans ?_
    rw [show α*((n:ℝ)+1)-α*(n:ℝ) = α by ring]
    exact mul_le_mul_of_nonneg_left hα (by positivity)
  let a := ((v (y*t)/Real.sqrt y:ℝ):ℂ)
  let b := ((v (x*t)/Real.sqrt x:ℝ):ℂ)
  let e := gramFourierCharacter (α*((n:ℝ)+1))
  let f := gramFourierCharacter (α*(n:ℝ))
  have hb : ‖b‖ ≤ K := by
    have h := orbitFrequencyFactor_norm_le hP hv (n := n) (by rw [hCast n hn₀]; exact hn) t α
    simpa only [b,f,orbitFrequencyFactor,hCast n hn₀,norm_mul,gramFourierCharacter_norm,mul_one] using h
  have he : ‖e‖ = 1 := gramFourierCharacter_norm _
  have hab : ‖a-b‖ ≤ K*(T+1)/P := by
    dsimp only [a,b]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hdiff
  have hchange :
      orbitFrequencyFactor P v t α (n+1)-orbitFrequencyFactor P v t α n = (a-b)*e+b*(e-f) := by
    simp only [orbitFrequencyFactor,hCast n hn₀,hCast (n+1) hnp,Int.cast_add,Int.cast_one]
    change a*e-b*f = _
    ring
  rw [hchange]
  calc
    _ ≤ ‖(a-b)*e‖+‖b*(e-f)‖ := norm_add_le _ _
    _ ≤ K*(T+1)/P+K*(2*Real.pi*(U/P)) := by
      rw [norm_mul,norm_mul,he,mul_one]
      exact add_le_add hab (mul_le_mul hb hPhase (norm_nonneg _) hK)
    _ = _ := by ring
def truncatedOrbitFrequencyFactor (P : ℝ) (v : ℝ → ℝ) (t α : ℝ) (A : ℤ) (I i : ℕ) : ℂ :=
  if i < I then orbitFrequencyFactor P v t α (A+i) else 0
theorem truncatedOrbitFrequencyFactor_totalVariation {P K T U : ℝ} (hP : 0 < P) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hU : 0 ≤ U)
    {v : ℝ → ℝ} (hv : ∀ u, |v u| ≤ K) (hL : ∀ x y, |v x-v y| ≤ K*|x-y|)
    {A : ℤ} (hA : P ≤ (A:ℝ)) {I : ℕ} (hI : (I:ℝ) ≤ 2*P) {t α : ℝ}
    (ht : |t| ≤ T) (hα : |α| ≤ U/P) :
    let f := truncatedOrbitFrequencyFactor P v t α A I
    (∑ i ∈ range I, ‖f i-f (i+1)‖) ≤ K*(1+2*(T+1+2*Real.pi*U)) := by
  let f := truncatedOrbitFrequencyFactor P v t α A I
  change (∑ i ∈ range I, ‖f i-f (i+1)‖) ≤ _
  cases I with
  | zero => simp only [range_zero,sum_empty]; positivity
  | succ m =>
    have hJ : (m:ℝ) ≤ 2*P := (by exact_mod_cast Nat.le_succ m : (m:ℝ) ≤ (m+1:ℕ)).trans hI
    let D := K*(T+1+2*Real.pi*U)
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hn (i : ℕ) : P ≤ ((A+(i:ℤ)):ℝ) := by
      push_cast
      exact hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have h₀ (i : ℕ) (hi : i ∈ range m) : ‖f i-f (i+1)‖ ≤ D/P := by
      have hi' := mem_range.1 hi
      have hi₀ : i < m+1 := hi'.trans m.lt_succ_self
      have hi₁ : i+1 < m+1 := Nat.succ_lt_succ hi'
      change ‖truncatedOrbitFrequencyFactor P v t α A (m+1) i-
        truncatedOrbitFrequencyFactor P v t α A (m+1) (i+1)‖ ≤ _
      simp only [truncatedOrbitFrequencyFactor,if_pos hi₀,if_pos hi₁]
      rw [norm_sub_rev]
      have hEq : A+((i+1:ℕ):ℤ) = (A+(i:ℤ))+1 := by push_cast; ring
      rw [hEq]
      have hN : P ≤ (Int.cast (R := ℝ) (A+(i:ℤ))) := by
        rw [Int.cast_add,Int.cast_natCast]
        exact hn i
      exact orbitFrequencyFactor_adjacent_le (P := P) (T := T) (U := U) (n := A+(i:ℤ))
        (t := t) (α := α) hP hK hv hL hN ht hα
    have h₁ : ‖f m-f (m+1)‖ ≤ K := by
      change ‖truncatedOrbitFrequencyFactor P v t α A (m+1) m-
        truncatedOrbitFrequencyFactor P v t α A (m+1) (m+1)‖ ≤ _
      simp only [truncatedOrbitFrequencyFactor,if_pos m.lt_succ_self,lt_irrefl,if_false,sub_zero]
      apply orbitFrequencyFactor_norm_le hP hv
      have hZ : 0 ≤ A+(m:ℤ) := by exact_mod_cast hP.le.trans (hn m)
      have he : ((A+(m:ℤ)).natAbs:ℝ) = ((A+(m:ℤ)):ℝ) := by
        simpa only [Int.cast_natCast,Int.cast_add] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hZ)
      rw [he]
      exact hn m
    rw [sum_range_succ]
    calc
      _ ≤ (∑ _i ∈ range m,D/P)+K := add_le_add (sum_le_sum h₀) h₁
      _ = (m:ℝ)*(D/P)+K := by simp [nsmul_eq_mul]
      _ ≤ (2*P)*(D/P)+K := add_le_add (mul_le_mul_of_nonneg_right hJ (div_nonneg hD hP.le)) le_rfl
      _ = _ := by dsimp only [D]; field_simp [hP.ne'] <;> ring
end
end H1.ShortC2
end
/- H1S1OrbitalLargeModuli -/
section
open Function MeasureTheory
open Finset
open H1Head.BFI
namespace H1.ShortC2
noncomputable section
theorem commonHeightOrbit_support {P Y c a b t ξ : ℝ}
    (hP : 0 < P) (hY : 0 < Y) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    {j n : ℤ} (hn : (n.natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2)
    (hj : (j.natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2) {v w : ℝ → ℝ}
    (hv : ∀ u ∉ Set.Icc a b, v u = 0) (hw : ∀ u ∉ Set.Icc a b, w u = 0)
    (ht : 0 < t) (hnz : commonHeightOrbitIntegrand P Y c v w j n t ξ ≠ 0) :
    let H := Real.sqrt (2*b/a)
    t ∈ Set.Icc (a/2) b ∧ ξ ∈ Set.Icc (-H) H ∧
      intervalOrbitDenominator P Y c t ξ ∈ Set.Icc (a/(2*b)) (2*b/a) := by
  let D := intervalOrbitDenominator P Y c t ξ
  let X := (n.natAbs:ℝ)/P
  let Z := (j.natAbs:ℝ)/P
  have hD : 0 < D := by dsimp only [D,intervalOrbitDenominator]; positivity
  have hv' : X*t ∈ Set.Icc a b := by
    by_contra hh
    exact hnz (by simp only [commonHeightOrbitIntegrand,orbitFrequencyFactor,X,hv _ hh,zero_div,
      Complex.ofReal_zero,zero_mul,mul_zero])
  have hw' : Z*(t/D) ∈ Set.Icc a b := by
    by_contra hh
    exact hnz (by simp only [commonHeightOrbitIntegrand,orbitFrequencyFactor,Z,D,hw _ hh,zero_div,
      Complex.ofReal_zero,zero_mul,mul_zero])
  have hT : t ∈ Set.Icc (a/2) b := ⟨(div_le_iff₀ (by norm_num : 0 < (2:ℝ))).2
    (by rw [mul_comm t]; exact hv'.1.trans (mul_le_mul_of_nonneg_right hn.2 ht.le)),
    (le_mul_of_one_le_left ht.le hn.1).trans hv'.2⟩
  have hZ₀ : 0 < t/D := div_pos ht hD
  have hDL : a/(2*b) ≤ D := (div_le_iff₀ (mul_pos (by norm_num) hb)).2 (by
    have h := (div_le_iff₀ hD).1 ((le_mul_of_one_le_left hZ₀.le hj.1).trans hw'.2)
    linarith only [h,hT.1])
  have hDU : D ≤ 2*b/a := (le_div_iff₀ ha).2 (by
    have h₀ := (le_div_iff₀ hD).1 (show a/2 ≤ t/D from
      (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).2
        (by rw [mul_comm (t/D)]; exact hw'.1.trans (mul_le_mul_of_nonneg_right hj.2 hZ₀.le)))
    nlinarith only [h₀,hT.2])
  have hXi : ξ^2 ≤ D := by dsimp only [D,intervalOrbitDenominator]; linarith only [sq_nonneg (c*t/(P*Y))]
  have hR := Real.sqrt_le_sqrt (hXi.trans hDU)
  rw [Real.sqrt_sq_eq_abs] at hR
  exact ⟨hT,abs_le.1 hR,⟨hDL,hDU⟩⟩
theorem actualOrbital_variation_large_modulus {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hsv : ∀ u ∉ Set.Icc a b, v u = 0) (hsw : ∀ u ∉ Set.Icc a b, w u = 0)
    {K : ℝ} (hK : 0 ≤ K) (hvK : ∀ u, |v u| ≤ K) (hwK : ∀ u, |w u| ≤ K)
    (hvL : ∀ x y, |v x-v y| ≤ K*|x-y|) (hwL : ∀ x y, |w x-w y| ≤ K*|x-y|) :
    ∃ M ≥ 0, ∀ {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
      {c : ℕ} (hc : P ≤ (c:ℝ)) (A B : ℤ) (I J : ℕ)
      (hA : P ≤ (A:ℝ)) (hB : P ≤ (B:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hBu : ∀ j ∈ range J, ((B+(j:ℤ)):ℝ) ≤ 2*P),
      let W := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
        (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) c
      (∑ i ∈ range I, ∑ j ∈ range J, ‖intervalMixedDifference W i j‖) ≤ M := by
  let H := Real.sqrt (2*b/a)
  let T := Set.Icc (a/2) b
  let F := Set.Icc (-H) H
  let R := T ×ˢ F
  let d := a/(2*b)
  let U := max H (H/d)
  let V := max b (b/d)
  let M₀ := K*(1+2*(V+1+2*Real.pi*U))
  let M₁ := (a/2)⁻¹^2 * M₀^2
  have hb : 0 < b := ha.trans_le hab
  have hd : 0 < d := by dsimp only [d]; positivity
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hU : 0 ≤ U := hH.trans (le_max_left _ _)
  have hV : 0 ≤ V := hb.le.trans (le_max_left _ _)
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hCompact : IsCompact R := isCompact_Icc.prod isCompact_Icc
  refine ⟨M₁*(volume R).toReal,by positivity,?_⟩
  intro P Y hP hY c hc A B I J hA hB hI hJ hAu hBu
  have hc₀ : 0 < (c:ℝ) := hP.trans_le hc
  let D (x : ℝ × ℝ) := intervalOrbitDenominator P Y c x.1 x.2
  let W := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
    (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) c
  let f (i j : ℕ) (x : ℝ × ℝ) : ℂ :=
    if i < I ∧ j < J then commonHeightOrbitIntegrand P Y c v w (A+i) (B+j) x.1 x.2 else 0
  let p (x : ℝ × ℝ) (i : ℕ) := truncatedOrbitFrequencyFactor P w (x.1/D x) (-x.2/(c*D x)) A I i
  let q (x : ℝ × ℝ) (j : ℕ) := truncatedOrbitFrequencyFactor P v x.1 (-x.2/c) B J j
  let L (x : ℝ × ℝ) := ((x.1^2:ℝ):ℂ)⁻¹
  have hf (i j : ℕ) (x : ℝ × ℝ) : f i j x = L x*(q x j*p x i) := by
    by_cases hi : i < I <;> by_cases hj : j < J <;>
      simp only [f,L,p,q,truncatedOrbitFrequencyFactor,hi,hj,and_self,if_true,if_false,
        false_and,and_false,zero_mul,mul_zero,commonHeightOrbitIntegrand,D]
  have hPos (i : ℕ) : 0 < ((A+(i:ℤ)):ℝ) :=
    hP.trans_le (hA.trans (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hPos' (j : ℕ) : 0 < ((B+(j:ℤ)):ℝ) :=
    hP.trans_le (hB.trans (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hSize {C : ℤ} (h : P ≤ (C:ℝ)) {i : ℕ} (hu : ((C+(i:ℤ)):ℝ) ≤ 2*P) :
      ((C+(i:ℤ)).natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2 := by
    have he : P ≤ ((C+(i:ℤ)):ℝ) := h.trans (by push_cast; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hz : 0 ≤ C+(i:ℤ) := by exact_mod_cast hP.le.trans he
    have hcast : ((C+(i:ℤ)).natAbs:ℝ) = ((C+(i:ℤ)):ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_add] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)
    rw [hcast]
    exact ⟨(le_div_iff₀ hP).2 (by simpa only [one_mul] using he), (div_le_iff₀ hP).2 hu⟩
  have hSupp (i j : ℕ) (x : ℝ × ℝ) (ht : 0 < x.1) (hnz : f i j x ≠ 0) :
      x ∈ R ∧ D x ∈ Set.Icc d (2*b/a) := by
    have hh : i < I ∧ j < J := by by_contra zz; exact hnz (if_neg zz)
    have he := commonHeightOrbit_support hP hY hc₀ ha hb
      (hSize hB (hBu j (mem_range.2 hh.2))) (hSize hA (hAu i (mem_range.2 hh.1)))
      hsv hsw ht (by simpa only [f,if_pos hh] using hnz)
    exact ⟨⟨he.1,he.2.1⟩,he.2.2⟩
  have hRpos (x : ℝ × ℝ) (hx : x ∈ R) : 0 < x.1 := (half_pos ha).trans_le hx.1.1
  have hInt (i j : ℕ) : IntegrableOn (f i j) R := by
    apply ContinuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hCompact
    by_cases hh : i < I ∧ j < J
    · have hSub : R ⊆ Set.Ioi (0:ℝ) ×ˢ Set.univ := fun x hx => ⟨hRpos x hx,Set.mem_univ _⟩
      have he : f i j = Function.uncurry (commonHeightOrbitIntegrand P Y c v w (A+i) (B+j)) :=
        funext (fun x => by rw [show f i j x = _ from if_pos hh]; rfl)
      rw [he]
      exact (continuousOn_commonHeightOrbitIntegrand hP hY hc₀ hv hw (A+i) (B+j)).mono hSub
    · simpa only [f,if_neg hh] using (continuousOn_const (c := (0:ℂ)) (s := R))
  have hRep (i j : ℕ) : W i j = ∫ x in R, f i j x := by
    by_cases hh : i < I ∧ j < J
    · have hNon₀ : A+(i:ℤ) ≠ 0 := by exact_mod_cast (hPos i).ne'
      have hNon₁ : B+(j:ℤ) ≠ 0 := by exact_mod_cast (hPos' j).ne'
      change (if i < I ∧ j < J then ∫ u in Set.Ioi (0:ℝ), ∫ ξ, _ else 0) = _
      rw [if_pos hh,scaledTwoCuspOrbit_eq_commonHeight hP hY hNon₀ hNon₁ v w]
      have hVprod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ ℝ
      have hInt' : IntegrableOn (f i j) (T ×ˢ F) ((volume : Measure ℝ).prod volume) :=
        hVprod ▸ hInt i j
      change _ = ∫ x in T ×ˢ F, f i j x
      rw [hVprod,setIntegral_prod _ hInt']
      let U (t : ℝ) := ∫ ξ, f i j (t,ξ)
      have hUF : (∫ t in Set.Ioi (0:ℝ), ∫ ξ, commonHeightOrbitIntegrand P Y c v w (A+i) (B+j) t ξ) =
          ∫ t in Set.Ioi (0:ℝ), U t := by simp only [U,f,if_pos hh]
      rw [hUF]
      calc
        _ = ∫ t in T,U t := by
          refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := U) (μ := volume) measurableSet_Ioi
            (fun t ht => (half_pos ha).trans_le ht.1) ?_
          intro t ht
          have he (ξ : ℝ) : f i j (t,ξ) = 0 := not_ne_iff.1 fun hnz => ht.2 (hSupp i j (t,ξ) ht.1 hnz).1.1
          simp only [U,he,integral_zero]
        _ = _ := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro t ht
          dsimp only [U]
          conv_lhs => rw [← setIntegral_univ]
          exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun ξ => f i j (t,ξ))
            (μ := volume) MeasurableSet.univ (Set.subset_univ _) (fun ξ hξ =>
              not_ne_iff.1 (fun hnz => hξ.2 (hSupp i j (t,ξ) ((half_pos ha).trans_le ht.1) hnz).1.2))
    · simp only [W,sameCuspIntervalOrbitalWeight,hh,if_false,f,integral_zero]
  let δ (i j : ℕ) (x : ℝ × ℝ) := intervalMixedDifference (fun i j => f i j x) i j
  have hδInt (i j : ℕ) : IntegrableOn (δ i j) R :=
    ((hInt i j).sub (hInt (i+1) j)).sub ((hInt i (j+1)).sub (hInt (i+1) (j+1)))
  have hδ (i j : ℕ) :
      intervalMixedDifference W i j = ∫ x in R,δ i j x := by
    change (W i j-W (i+1) j)-(W i (j+1)-W (i+1) (j+1)) =
      ∫ x in R, ((f i j-f (i+1) j)-(f i (j+1)-f (i+1) (j+1))) x
    rw [hRep i j,hRep (i+1) j,hRep i (j+1),hRep (i+1) (j+1)]
    change _ = ∫ x in R, f i j x - f (i+1) j x - (f i (j+1) x - f (i+1) (j+1) x)
    exact ((integral_sub ((hInt i j).sub (hInt (i+1) j)) ((hInt i (j+1)).sub (hInt (i+1) (j+1)))).trans
      (congrArg₂ (· - ·) (integral_sub (hInt i j) (hInt (i+1) j))
        (integral_sub (hInt i (j+1)) (hInt (i+1) (j+1))))).symm
  have hPoint (x : ℝ × ℝ) (hx : x ∈ R) : ∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j x‖ ≤ M₁ := by
    by_cases hg : D x ∈ Set.Icc d (2*b/a)
    · have ht := hRpos x hx
      have hD : 0 < D x := hd.trans_le hg.1
      have hξ : |x.2| ≤ H := abs_le.2 hx.2
      have hα : |-x.2/(c:ℝ)| ≤ U/P := by
        rw [abs_div,abs_neg,abs_of_pos hc₀]
        exact div_le_div₀ hU (hξ.trans (le_max_left _ _)) hP hc
      have hβ : |-x.2/((c:ℝ)*D x)| ≤ U/P := by
        rw [abs_div,abs_neg,abs_of_pos (mul_pos hc₀ hD),mul_comm,← div_div]
        exact div_le_div₀ hU (div_le_div₀ hH hξ hd hg.1 |>.trans (le_max_right _ _)) hP hc
      have ht₁ : |x.1| ≤ V := by rw [abs_of_pos ht]; exact hx.1.2.trans (le_max_left _ _)
      have ht₂ : |x.1/D x| ≤ V := by
        rw [abs_of_pos (div_pos ht hD)]
        exact (div_le_div₀ hb.le hx.1.2 hd hg.1).trans (le_max_right _ _)
      have hp := truncatedOrbitFrequencyFactor_totalVariation hP hK hV hU hwK hwL hA hI ht₂ hβ
      have hq := truncatedOrbitFrequencyFactor_totalVariation hP hK hV hU hvK hvL hB hJ ht₁ hα
      have hLx : ‖L x‖ ≤ (a/2)⁻¹^2 := by
        rw [show L x = ((x.1^2:ℝ):ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg x.1),← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr ht.le) (inv_anti₀ (half_pos ha) hx.1.1) _
      have he (i j : ℕ) : δ i j x = L x*((p x i-p x (i+1))*(q x j-q x (j+1))) := by
        simp only [δ,intervalMixedDifference,hf]
        ring
      calc
        _ = ‖L x‖*((∑ i ∈ range I,‖p x i-p x (i+1)‖)*(∑ j ∈ range J,‖q x j-q x (j+1)‖)) := by
          simp only [he,norm_mul,← Finset.mul_sum,Finset.sum_mul]
        _ ≤ _ := by
          dsimp only [M₁]
          rw [pow_two M₀]
          exact mul_le_mul hLx (mul_le_mul hp hq (sum_nonneg (fun _ _ => norm_nonneg _)) hM₀)
            (mul_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) (sum_nonneg (fun _ _ => norm_nonneg _))) (by positivity)
    · have hz (i j : ℕ) : f i j x = 0 :=
        not_ne_iff.1 (fun h => hg (hSupp i j x (hRpos x hx) h).2)
      simpa only [δ,intervalMixedDifference,hz,sub_self,norm_zero,sum_const_zero] using hM₁
  have hIS : IntegrableOn (fun x => ∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j x‖) R :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hδInt i j).norm))
  calc
    _ ≤ ∑ i ∈ range I, ∑ j ∈ range J, ∫ x in R, ‖δ i j x‖ := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [hδ]
      exact norm_integral_le_integral_norm _
    _ = ∫ x in R, ∑ i ∈ range I, ∑ j ∈ range J, ‖δ i j x‖ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hδInt i j).norm))]
      exact sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => (hδInt i j).norm)).symm)
    _ ≤ ∫ _x in R,M₁ := setIntegral_mono_on hIS
      (continuous_const.continuousOn.integrableOn_compact hCompact) hCompact.measurableSet hPoint
    _ = M₁*(volume R).toReal := by rw [setIntegral_const,smul_eq_mul,mul_comm]; rfl
end
end H1.ShortC2
end
/- BombieriVinogradov.Proof.LargeSieve.AdditiveOrthogonality -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.LargeSieve
theorem star_stdAddChar_apply {q : Nat} [NeZero q] (x : ZMod q) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.pos_of_ne_zero (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := ZMod.stdAddChar) x)
end BombieriVinogradov.LargeSieve
end
end
/- H1S1KloostermanBilinear -/
section
open Finset
open BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
private theorem complete_character_sum {c : ℕ} [NeZero c] (a : ZMod c) :
    (∑ t : ZMod c, ZMod.stdAddChar (a*t)) = if a = 0 then (c:ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod c) ℂ)) a
    (ZMod.isPrimitive_stdAddChar c)
  by_cases ha : a = 0 <;> simpa [ha,ZMod.card,mul_comm] using h
private def coefficientFourier {c : ℕ} [NeZero c] (f : ZMod c → ℂ) (t : ZMod c) : ℂ :=
  ∑ m : ZMod c, f m*ZMod.stdAddChar (m*t)
private theorem coefficientFourier_parseval {c : ℕ} [NeZero c] (f : ZMod c → ℂ) :
    (∑ t, ‖coefficientFourier f t‖^2) = (c:ℝ)*∑ m, ‖f m‖^2 := by
  have hnorm (z : ℂ) : z*star z = ((‖z‖^2:ℝ):ℂ) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj z
  have he : (∑ t, coefficientFourier f t * star (coefficientFourier f t)) =
      (c:ℂ)*∑ m, f m*star (f m) := by
    calc
      _ = ∑ m : ZMod c, ∑ n : ZMod c, (f m*star (f n))*∑ t : ZMod c, ZMod.stdAddChar ((m-n)*t) := by
        simp_rw [coefficientFourier,star_sum,star_mul,star_stdAddChar_apply,sum_mul_sum]
        rw [sum_comm (s := (univ : Finset (ZMod c))) (t := (univ : Finset (ZMod c)))]
        apply sum_congr rfl
        intro m _
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        simp_rw [complete_character_sum,sub_eq_zero,mul_ite,mul_zero]
        rw [mul_sum]
        apply sum_congr rfl
        intro m _
        rw [Fintype.sum_eq_single m (fun n hn => if_neg (Ne.symm hn)),if_pos rfl,mul_comm]
  simp_rw [hnorm] at he
  exact_mod_cast he
private theorem coefficientFourier_units_bound {c : ℕ} [NeZero c] (f : ZMod c → ℂ) :
    (∑ u : (ZMod c)ˣ, ‖coefficientFourier f u‖^2) ≤ (c:ℝ)*∑ m, ‖f m‖^2 := by
  rw [← coefficientFourier_parseval f]
  let e : (ZMod c)ˣ ↪ ZMod c := ⟨Units.val,fun _ _ h => Units.ext h⟩
  have he : (∑ u : (ZMod c)ˣ, ‖coefficientFourier f u‖^2) =
      ∑ u ∈ univ.map e, ‖coefficientFourier f u‖^2 :=
    (sum_map univ e (fun u => ‖coefficientFourier f u‖^2)).symm
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
private theorem groupedCoefficient_sq {ι : Type*} {c : ℕ} [NeZero c]
    (s : Finset ι) (key : ι → ZMod c) (f : ι → ℂ) (B : ℕ)
    (hB : ∀ x, (s.filter (fun i => key i = x)).card ≤ B) :
    (∑ x : ZMod c, ‖∑ i ∈ s.filter (fun i => key i = x), f i‖^2) ≤ (B:ℝ)*∑ i ∈ s, ‖f i‖^2 := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (fun i _ => mem_univ (key i)) (fun i => ‖f i‖^2),mul_sum]
  apply sum_le_sum
  intro x _
  let t := s.filter (fun i => key i = x)
  calc
    _ ≤ (∑ i ∈ t, ‖f i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (t.card:ℝ)*(∑ i ∈ t, ‖f i‖^2) := by
      simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
        sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (fun i => ‖f i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB x) (sum_nonneg (fun _ _ => sq_nonneg _))
private theorem coefficientFourier_fibers {ι : Type*} {c : ℕ} [NeZero c]
    (v : Finset ι) (k : ι → ZMod c) (w : ι → ℂ) (z : ZMod c) :
    (∑ i ∈ v, w i*ZMod.stdAddChar (k i*z)) = coefficientFourier
      (fun x => ∑ i ∈ v.filter (fun i => k i = x), w i) z := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (fun i _ => mem_univ (k i)) (fun i => w i*ZMod.stdAddChar (k i*z)),
     coefficientFourier]
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  exact sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2])
private theorem completeBilinear_eq_fourier {ι κ : Type*} {c : ℕ} [NeZero c]
    (s : Finset ι) (t : Finset κ) (a : ι → ZMod c) (b : κ → ℤ)
    (f : ι → ℂ) (g : κ → ℂ) :
    let F (x : ZMod c) := ∑ i ∈ s.filter (fun i => a i = x), f i
    let G (x : ZMod c) := ∑ j ∈ t.filter (fun j => (b j:ZMod c) = x), g j
    (∑ i ∈ s, ∑ j ∈ t, f i*g j*completeKloosterman c (a i) (b j)) =
      ∑ u : (ZMod c)ˣ, coefficientFourier F u * coefficientFourier G (↑u⁻¹:ZMod c) := by
  dsimp only
  simp_rw [completeKloosterman_eq_sum_units,AddChar.map_add_eq_mul,mul_sum]
  rw [sum_comm (s := s) (t := t)]
  simp_rw [sum_comm (s := s) (t := (univ : Finset (ZMod c)ˣ))]
  rw [sum_comm (s := t) (t := (univ : Finset (ZMod c)ˣ))]
  apply sum_congr rfl
  intro u _
  rw [← coefficientFourier_fibers s a f (u:ZMod c),
    ← coefficientFourier_fibers t (fun j => (b j:ZMod c)) g (↑u⁻¹:ZMod c)]
  simp only [sum_mul_sum,sum_comm (s := s) (t := t)]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => by ring))
theorem completeKloosterman_bilinear_div_le {ι κ : Type*} {c : ℕ} [NeZero c]
    (s : Finset ι) (t : Finset κ) (a : ι → ZMod c) (b : κ → ℤ)
    (f : ι → ℂ) (g : κ → ℂ) (M N : ℕ)
    (hM : ∀ x, (s.filter (fun i => a i = x)).card ≤ M)
    (hN : ∀ x, (t.filter (fun j => (b j:ZMod c) = x)).card ≤ N) :
    ‖∑ i ∈ s, ∑ j ∈ t, f i*g j*completeKloosterman c (a i) (b j)‖/(c:ℝ) ≤
      Real.sqrt ((M:ℝ)*∑ i ∈ s, ‖f i‖^2)*Real.sqrt ((N:ℝ)*∑ j ∈ t, ‖g j‖^2) := by
  let F (x : ZMod c) := ∑ i ∈ s.filter (fun i => a i = x), f i
  let G (x : ZMod c) := ∑ j ∈ t.filter (fun j => (b j:ZMod c) = x), g j
  let A (u : (ZMod c)ˣ) := ‖coefficientFourier F u‖
  let B (u : (ZMod c)ˣ) := ‖coefficientFourier G (↑u⁻¹:ZMod c)‖
  have hc : 0 < (c:ℝ) := Nat.cast_pos.2 (NeZero.pos c)
  rw [completeBilinear_eq_fourier]
  change ‖∑ u : (ZMod c)ˣ, coefficientFourier F u * coefficientFourier G (↑u⁻¹:ZMod c)‖/(c:ℝ) ≤ _
  apply (div_le_iff₀ hc).2
  have hA : (∑ u, (A u)^2) ≤ (c:ℝ)*((M:ℝ)*∑ i ∈ s, ‖f i‖^2) :=
    (coefficientFourier_units_bound F).trans (mul_le_mul_of_nonneg_left (groupedCoefficient_sq s a f M hM) hc.le)
  have hinv : (∑ u, (B u)^2) = ∑ u : (ZMod c)ˣ, ‖coefficientFourier G u‖^2 :=
    Equiv.sum_comp (Equiv.inv ((ZMod c)ˣ)) (fun u => ‖coefficientFourier G (u:ZMod c)‖^2)
  have hB : (∑ u, (B u)^2) ≤ (c:ℝ)*((N:ℝ)*∑ j ∈ t, ‖g j‖^2) := by
    rw [hinv]
    exact (coefficientFourier_units_bound G).trans
      (mul_le_mul_of_nonneg_left (groupedCoefficient_sq t (fun j => (b j:ZMod c)) g N hN) hc.le)
  have hCS : (∑ u, A u*B u) ≤ Real.sqrt (∑ u, (A u)^2)*Real.sqrt (∑ u, (B u)^2) := by
    rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))]
    apply (Real.le_sqrt (sum_nonneg (fun _ _ => by dsimp only [A,B]; positivity)) (by positivity)).2
    exact sum_mul_sq_le_sq_mul_sq univ A B
  have hTriangle : ‖∑ u : (ZMod c)ˣ, coefficientFourier F u*coefficientFourier G (↑u⁻¹:ZMod c)‖ ≤
      ∑ u, A u*B u := by
    simpa only [A,B,norm_mul] using (norm_sum_le univ
      (fun u : (ZMod c)ˣ => coefficientFourier F u*coefficientFourier G (↑u⁻¹:ZMod c)))
  calc
    _ ≤ ∑ u, A u*B u := hTriangle
    _ ≤ _ := hCS.trans ((mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (by
      rw [Real.sqrt_mul hc.le,Real.sqrt_mul hc.le]
      calc
        _ = (Real.sqrt c)^2*(Real.sqrt ((M:ℝ)*∑ i ∈ s, ‖f i‖^2)*
            Real.sqrt ((N:ℝ)*∑ j ∈ t, ‖g j‖^2)) := by ring
        _ = _ := by rw [Real.sq_sqrt hc.le]; ring))
private theorem interval_residue_card_le {c : ℕ} [NeZero c] (A : ℤ) (I : ℕ) (x : ZMod c) :
    ((range I).filter (fun i : ℕ => (A:ZMod c)+(i:ZMod c) = x)).card ≤ I/c+1 := by
  rw [← card_range (I/c+1)]
  apply card_le_card_of_injOn (fun i => i/c)
  · intro i hi
    apply mem_range.2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 hi).1).le)
  · intro i hi j hj he
    have hz : (i:ZMod c) = (j:ZMod c) := add_left_cancel ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    have hmod := congrArg ZMod.val hz
    rw [ZMod.val_natCast,ZMod.val_natCast] at hmod
    change i/c = j/c at he
    calc
      i = i%c+c*(i/c) := (Nat.mod_add_div i c).symm
      _ = j%c+c*(j/c) := by rw [hmod,he]
      _ = j := Nat.mod_add_div j c
theorem completeKloosterman_interval_bilinear_div_le {c : ℕ} [NeZero c]
    (A B : ℤ) (I J : ℕ) (f g : ℕ → ℂ) :
    ‖∑ i ∈ range I, ∑ j ∈ range J, f i*g j*completeKloosterman c ((A:ZMod c)+(i:ZMod c)) (B+(j:ℤ))‖/(c:ℝ) ≤
      Real.sqrt (((I/c+1:ℕ):ℝ)*∑ i ∈ range I, ‖f i‖^2)*
        Real.sqrt (((J/c+1:ℕ):ℝ)*∑ j ∈ range J, ‖g j‖^2) := by
  apply completeKloosterman_bilinear_div_le _ _ _ _ _ _ _ _ (interval_residue_card_le A I)
  intro x
  simpa only [Int.cast_add,Int.cast_natCast] using interval_residue_card_le (c := c) B J x
end
end H1.ShortC2
end
/- H1S1OrbitalShortModuli -/
section
open Function Finset MeasureTheory Set
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1.ShortC2
noncomputable section
private def commonHeightOrbitRectangle (a b : ℝ) : Set (ℝ × ℝ) :=
  Icc (a/2) b ×ˢ Icc (-Real.sqrt (2*b/a)) (Real.sqrt (2*b/a))
private theorem commonHeightOrbitRectangle_compact (a b : ℝ) : IsCompact (commonHeightOrbitRectangle a b) :=
  isCompact_Icc.prod isCompact_Icc
private theorem commonHeightOrbit_integrableOn_rectangle {P Y c a b : ℝ}
    (hP : 0 < P) (hY : 0 < Y) (hc : 0 < c) (ha : 0 < a)
    {v w : ℝ → ℝ} (hv : Continuous v) (hw : Continuous w) (j n : ℤ) :
    IntegrableOn (uncurry (commonHeightOrbitIntegrand P Y c v w j n)) (commonHeightOrbitRectangle a b) :=
  ((continuousOn_commonHeightOrbitIntegrand hP hY hc hv hw j n).mono
    (fun _ hx => ⟨(half_pos ha).trans_le hx.1.1,mem_univ _⟩)).integrableOn_compact
    (commonHeightOrbitRectangle_compact a b)
private theorem commonHeightOrbit_integral_rectangle {P Y c a b : ℝ}
    (hP : 0 < P) (hY : 0 < Y) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
    {v w : ℝ → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hvs : ∀ u ∉ Icc a b, v u = 0) (hws : ∀ u ∉ Icc a b, w u = 0)
    {j n : ℤ} (hj : (j.natAbs:ℝ)/P ∈ Icc (1:ℝ) 2) (hn : (n.natAbs:ℝ)/P ∈ Icc (1:ℝ) 2) :
    (∫ t in Ioi (0:ℝ), ∫ ξ, commonHeightOrbitIntegrand P Y c v w j n t ξ) =
      ∫ x in commonHeightOrbitRectangle a b, uncurry (commonHeightOrbitIntegrand P Y c v w j n) x := by
  let F := commonHeightOrbitIntegrand P Y c v w j n
  let R := Real.sqrt (2*b/a)
  have hInt := commonHeightOrbit_integrableOn_rectangle hP hY hc ha (b := b) hv hw j n
  have hvProd : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := Measure.volume_eq_prod ℝ ℝ
  change (∫ t in Ioi (0:ℝ), ∫ ξ,F t ξ) = ∫ x in Icc (a/2) b ×ˢ Icc (-R) R,uncurry F x
  rw [hvProd,setIntegral_prod _ (hvProd ▸ hInt)]
  calc
    _ = ∫ t in Icc (a/2) b, ∫ ξ,F t ξ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun t ht => (half_pos ha).trans_le ht.1)
      intro t ht
      have hz (ξ : ℝ) : F t ξ = 0 := not_ne_iff.1 (fun h => ht.2
        (commonHeightOrbit_support hP hY hc ha hb hn hj hvs hws ht.1 h).1)
      simp only [hz,integral_zero]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      change (∫ ξ,F t ξ) = ∫ ξ in Icc (-R) R,F t ξ
      conv_lhs => rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _) (fun ξ hξ =>
        not_ne_iff.1 (fun h => hξ.2 (commonHeightOrbit_support hP hY hc ha hb hn hj hvs hws
          ((half_pos ha).trans_le ht.1) h).2.1))
theorem sameCusp_orbital_bilinear_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y) {c : ℕ} [NeZero c]
      (A B : ℤ) (I J : ℕ)
      (hA : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ)/P ∈ Icc (1:ℝ) 2)
      (hB : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ)/P ∈ Icc (1:ℝ) 2)
      (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
      (hvs : ∀ u ∉ Icc a b, v u = 0) (hws : ∀ u ∉ Icc a b, w u = 0)
      {V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W) (hvV : ∀ u, |v u| ≤ V) (hwW : ∀ u, |w u| ≤ W)
      (f g : ℕ → ℂ),
      let K := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
        (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) c
      ‖weightedKloostermanRectangle c A B I J (fun i j => f i*g j*K i j)‖/(c:ℝ) ≤
        C*W*V*Real.sqrt (((I/c+1:ℕ):ℝ)*∑ i ∈ range I, ‖f i‖^2)*
          Real.sqrt (((J/c+1:ℕ):ℝ)*∑ j ∈ range J, ‖g j‖^2) := by
  let R := commonHeightOrbitRectangle a b
  let L := (a/2)⁻¹^2
  have hR : IsCompact R := commonHeightOrbitRectangle_compact a b
  have hL : 0 ≤ L := sq_nonneg _
  refine ⟨L*(volume R).toReal,by positivity,?_⟩
  intro P Y hP hY c hcz A B I J hA hB v w hv hw hvs hws V W hV hW hvV hwW f g
  have hc : (0:ℝ) < c := Nat.cast_pos.2 (NeZero.pos c)
  let O (i j : ℕ) (x : ℝ × ℝ) := commonHeightOrbitIntegrand P Y c v w (A+i) (B+j) x.1 x.2
  let K := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
    (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ)) c
  let S (i j : ℕ) := completeKloosterman c ((A:ZMod c)+(i:ZMod c)) (B+(j:ℤ))
  have hRep (i : ℕ) (hi : i ∈ range I) (j : ℕ) (hj : j ∈ range J) : K i j = ∫ x in R,O i j x := by
    have hnz {n : ℤ} (h : (n.natAbs:ℝ)/P ∈ Icc (1:ℝ) 2) : n ≠ 0 := by
      intro hn
      have h₀ := h.1
      rw [hn,Int.natAbs_zero,Nat.cast_zero,zero_div] at h₀
      norm_num at h₀
    change (if i < I ∧ j < J then ∫ u in Ioi (0:ℝ), ∫ ξ, _ else 0) = _
    rw [if_pos ⟨mem_range.1 hi,mem_range.1 hj⟩,
      scaledTwoCuspOrbit_eq_commonHeight hP hY (hnz (hA i hi)) (hnz (hB j hj)) v w]
    exact commonHeightOrbit_integral_rectangle hP hY hc ha (ha.trans_le hab) hv hw hvs hws (hA i hi) (hB j hj)
  have hI (i j : ℕ) : IntegrableOn (O i j) R :=
    commonHeightOrbit_integrableOn_rectangle hP hY hc ha hv hw _ _
  let F (x : ℝ × ℝ) := ∑ i ∈ range I, ∑ j ∈ range J, (f i*g j*S i j)*O i j x
  have hF : IntegrableOn F R := integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hI i j).const_mul _))
  have hFI : weightedKloostermanRectangle c A B I J (fun i j => f i*g j*K i j) = ∫ x in R,F x := by
    rw [weightedKloostermanRectangle,dif_neg (NeZero.ne c)]
    change (∑ i ∈ range I, ∑ j ∈ range J, (f i*g j*K i j)*S i j) = _
    rw [show F = _ from rfl,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hI i j).const_mul _))]
    apply sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (fun j _ => (hI i j).const_mul _)]
    apply sum_congr rfl
    intro j hj
    rw [hRep i hi j hj,integral_const_mul]
    ring
  let M₁ : ℝ := (((I/c+1:ℕ):ℝ)*∑ i ∈ range I, ‖f i‖^2)
  let M₂ : ℝ := (((J/c+1:ℕ):ℝ)*∑ j ∈ range J, ‖g j‖^2)
  have hM₁ : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  let T := L*(W*Real.sqrt M₁)*(V*Real.sqrt M₂)
  have hPoint (x : ℝ × ℝ) (hx : x ∈ R) : ‖F x‖ ≤ (c:ℝ)*T := by
    let D := intervalOrbitDenominator P Y c x.1 x.2
    let t (i : ℕ) := f i*orbitFrequencyFactor P w (x.1/D) (-x.2/(c*D)) (A+i)
    let s (j : ℕ) := g j*orbitFrequencyFactor P v x.1 (-x.2/c) (B+j)
    let Lx := ((x.1^2:ℝ):ℂ)⁻¹
    have hLx : ‖Lx‖ ≤ L := by
      have hx₀ : 0 < x.1 := (half_pos ha).trans_le hx.1.1
      rw [show Lx = ((x.1^2:ℝ):ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _),← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) (inv_anti₀ (half_pos ha) hx.1.1) _
    have hEq : F x = Lx*(∑ i ∈ range I, ∑ j ∈ range J,t i*s j*S i j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [O,t,s,Lx,D,commonHeightOrbitIntegrand]
      ring
    have hf (i : ℕ) (hi : i ∈ range I) : ‖t i‖ ≤ W*‖f i‖ := by
      have hp := (le_div_iff₀ hP).1 (hA i hi).1
      rw [show t i = _ from rfl,norm_mul,mul_comm W]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact orbitFrequencyFactor_norm_le hP hwW (by simpa only [one_mul] using hp) _ _
    have hg (j : ℕ) (hj : j ∈ range J) : ‖s j‖ ≤ V*‖g j‖ := by
      have hp := (le_div_iff₀ hP).1 (hB j hj).1
      rw [show s j = _ from rfl,norm_mul,mul_comm V]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact orbitFrequencyFactor_norm_le hP hvV (by simpa only [one_mul] using hp) _ _
    have h₁ : Real.sqrt ((((I/c+1:ℕ):ℝ))*∑ i ∈ range I, ‖t i‖^2) ≤ W*Real.sqrt M₁ := by
      have hs := sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)
      simp only [mul_pow,← mul_sum] at hs
      calc
        _ ≤ Real.sqrt (W^2*M₁) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (by
          dsimp only [M₁]; ring))
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hW]
    have h₂ : Real.sqrt ((((J/c+1:ℕ):ℝ))*∑ j ∈ range J, ‖s j‖^2) ≤ V*Real.sqrt M₂ := by
      have hs := sum_le_sum (fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hg j hj) 2)
      simp only [mul_pow,← mul_sum] at hs
      calc
        _ ≤ Real.sqrt (V^2*M₂) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans_eq (by
          dsimp only [M₂]; ring))
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hV]
    have hBil := (div_le_iff₀ hc).1 (completeKloosterman_interval_bilinear_div_le (c := c) A B I J t s)
    rw [hEq,norm_mul]
    refine (mul_le_mul hLx (hBil.trans (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂
      (Real.sqrt_nonneg _) (by positivity)) hc.le)) (norm_nonneg _) hL).trans_eq ?_
    dsimp only [T]; ring
  change ‖weightedKloostermanRectangle c A B I J (fun i j => f i*g j*K i j)‖/(c:ℝ) ≤ _
  rw [hFI]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ∫ x in R, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x in R, (c:ℝ)*T := setIntegral_mono_on hF.norm
      (continuous_const.continuousOn.integrableOn_compact hR) hR.measurableSet hPoint
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul]
      change (volume R).toReal*((c:ℝ)*T) = L*(volume R).toReal*W*V*Real.sqrt M₁*Real.sqrt M₂*(c:ℝ)
      dsimp only [T]
      ring
theorem sameCusp_orbital_short_moduli_sum_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C ≥ 0, ∀ {P Y : ℝ} (hP : 1 ≤ P) (hY : 0 < Y) (Q : Finset ℕ)
      (hQ : Q ⊆ Finset.Icc 1 ⌊P⌋₊) (A B : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hA : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ)/P ∈ Icc (1:ℝ) 2)
      (hB : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ)/P ∈ Icc (1:ℝ) 2)
      (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
      (hvs : ∀ u ∉ Icc a b, v u = 0) (hws : ∀ u ∉ Icc a b, w u = 0)
      {V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W) (hvV : ∀ u, |v u| ≤ V) (hwW : ∀ u, |w u| ≤ W)
      (f g : ℕ → ℕ → ℂ) {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
      (hf : ∀ c ∈ Q, ∑ i ∈ range I, ‖f c i‖^2 ≤ F) (hg : ∀ c ∈ Q, ∑ j ∈ range J, ‖g c j‖^2 ≤ G),
      let K := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
        (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ))
      (∑ c ∈ Q, ‖weightedKloostermanRectangle c A B I J (fun i j => f c i*g c j*K c i j)‖/(c:ℝ)) ≤
        C*W*V*Real.sqrt F*Real.sqrt G*P*(1+Real.log P) := by
  obtain ⟨C,hC,hBound⟩ := sameCusp_orbital_bilinear_div_le ha hab
  refine ⟨3*C,by positivity,?_⟩
  intro P Y hP hY Q hQ A B I J hI hJ hA hB v w hv hw hvs hws V W hV hW hvV hwW f g F G hF hG hf hg
  dsimp only
  let K := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/Real.sqrt Y:ℝ):ℂ))
    (fun u => ((w (Y*u)/Real.sqrt Y:ℝ):ℂ))
  let T := 3*C*W*V*Real.sqrt F*Real.sqrt G*P
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hEach (c : ℕ) (hc : c ∈ Q) :
      ‖weightedKloostermanRectangle c A B I J (fun i j => f c i*g c j*K c i j)‖/(c:ℝ) ≤ T*(c:ℝ)⁻¹ := by
    have hmem := Finset.mem_Icc.1 (hQ hc)
    letI : NeZero c := ⟨Nat.ne_of_gt hmem.1⟩
    have hc₀ : (0:ℝ) < c := Nat.cast_pos.2 hmem.1
    have hcP : (c:ℝ) ≤ P := (show (c:ℝ) ≤ ⌊P⌋₊ by exact_mod_cast hmem.2).trans
      (Nat.floor_le (zero_le_one.trans hP))
    have card_scale (N : ℕ) (hN : (N:ℝ) ≤ 2*P) : ((N/c+1:ℕ):ℝ) ≤ 3*P/(c:ℝ) := by
      have hdiv : ((N/c:ℕ):ℝ)*c ≤ N := by exact_mod_cast Nat.div_mul_le_self N c
      rw [Nat.cast_add,Nat.cast_one,le_div_iff₀ hc₀,add_mul,one_mul]
      linarith only [hdiv,hN,hcP]
    have hP₀ := zero_lt_one.trans_le hP
    have hL (N : ℕ) (hN : (N:ℝ) ≤ 2*P) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
        Real.sqrt (((N/c+1:ℕ):ℝ)*x) ≤ Real.sqrt (3*P/c)*Real.sqrt y := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (mul_le_mul (card_scale N hN) hxy hx (by positivity))
    have h := hBound (zero_lt_one.trans_le hP) hY (c := c) A B I J hA hB v w hv hw hvs hws
      hV hW hvV hwW (f c) (g c)
    refine h.trans ?_
    have h₁ := hL I hI _ _ (sum_nonneg (fun _ _ => sq_nonneg _)) (hf c hc)
    have h₂ := hL J hJ _ _ (sum_nonneg (fun _ _ => sq_nonneg _)) (hg c hc)
    calc
      _ ≤ C*W*V*(Real.sqrt (3*P/c)*Real.sqrt F)*(Real.sqrt (3*P/c)*Real.sqrt G) := by gcongr
      _ = _ := by
        dsimp only [T]
        rw [show C*W*V*(Real.sqrt (3*P/c)*Real.sqrt F)*(Real.sqrt (3*P/c)*Real.sqrt G) =
          C*W*V*Real.sqrt F*Real.sqrt G*(Real.sqrt (3*P/c))^2 by ring,
          Real.sq_sqrt (by positivity)]
        ring
  have hH : (∑ c ∈ Q,(c:ℝ)⁻¹) ≤ 1+Real.log P := calc
    _ ≤ ∑ c ∈ Finset.Icc 1 ⌊P⌋₊,(c:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hQ (by intros; positivity)
    _ ≤ 1+Real.log (⌊P⌋₊:ℝ) := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log ⌊P⌋₊
    _ ≤ _ := by
      have hp : 0 < (⌊P⌋₊:ℝ) := Nat.cast_pos.2 (Nat.le_floor (by simpa only [Nat.cast_one] using hP))
      exact add_le_add le_rfl (Real.log_le_log hp (Nat.floor_le (zero_le_one.trans hP)))
  calc
    _ ≤ ∑ c ∈ Q,T*(c:ℝ)⁻¹ := sum_le_sum hEach
    _ = T*(∑ c ∈ Q,(c:ℝ)⁻¹) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hH hT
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
theorem interval_kloosterman_level_sum_split {a b η : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η) :
    ∃ C ≥ 1, ∀ {P Y : ℝ} (hP : 1 ≤ P) (hY : 0 < Y) {K : ℕ} (hK : 1 ≤ K)
      (Q : Finset ℕ) (A B : ℤ) (I J : ℕ) (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hA : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2)
      (hB : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2)
      (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
      (hvs : ∀ u ∉ Set.Icc a b, v u = 0) (hws : ∀ u ∉ Set.Icc a b, w u = 0)
      {V W Z : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
      (hvV : ∀ u, |v u| ≤ V) (hwW : ∀ u, |w u| ≤ W),
      let O := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/sqrt Y:ℝ):ℂ))
        (fun u => ((w (Y*u)/sqrt Y:ℝ):ℂ))
      (∀ c ∈ Icc 2 K, (⌊P⌋₊ < c) →
        (∑ i ∈ range I,∑ j ∈ range J,‖intervalMixedDifference (O c) i j‖) ≤ Z) →
      (∑ q ∈ Q,∑ c ∈ (Icc 1 K).filter (fun c => q ∣ c),‖weightedKloostermanRectangle c A B I J (O c)‖/(c:ℝ)) ≤
        C*(K:ℝ)^η*(W*V*sqrt I*sqrt J*P*(1+log P)+
          Z*(8*I*J*(1+log K)+16*C*((K^2+1:ℕ):ℝ)^η*K*(1+log K)^2)) := by
  obtain ⟨S,hS,hShort⟩ := sameCusp_orbital_short_moduli_sum_le ha hab
  obtain ⟨D,hD,hDiv⟩ := H1Head.divisorCard_powerEnvelope η hη
  obtain ⟨L,hL,hLong⟩ := weightedKloostermanRectangle_moduli_average hη
  let C := D*max 1 (max S L)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD (le_max_left _ _)
  have hCS : D*S ≤ C := mul_le_mul_of_nonneg_left
    ((le_max_left S L).trans (le_max_right 1 _)) (zero_le_one.trans hD)
  have hCL : D*L ≤ C := mul_le_mul_of_nonneg_left
    ((le_max_right S L).trans (le_max_right 1 _)) (zero_le_one.trans hD)
  have hL' : L ≤ C := (le_mul_of_one_le_left (zero_le_one.trans hL) hD).trans hCL
  refine ⟨C,hC,?_⟩
  intro P Y hP hY K hK Q A B I J hI hJ hA hB v w hv hw hvs hws V W Z hV hW hZ hvV hwW
  dsimp only
  intro hvar
  let O := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/sqrt Y:ℝ):ℂ))
    (fun u => ((w (Y*u)/sqrt Y:ℝ):ℂ))
  let h (c : ℕ) := ‖weightedKloostermanRectangle c A B I J (O c)‖/(c:ℝ)
  let lo := (Icc 1 K).filter (fun c => c ≤ ⌊P⌋₊)
  let hi := (Icc 1 K).filter (fun c => ⌊P⌋₊ < c)
  have hDR (c : ℕ) (hc : c ∈ Icc 1 K) : (c.divisors.card:ℝ) ≤ D*(K:ℝ)^η := (hDiv c).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (mem_Icc.1 hc).2) hη.le) (zero_le_one.trans hD))
  have h₀ := sum_moduli_with_level_multiplicity (Q := Q) K h (fun _ => by dsimp only [h]; positivity) hDR
  have he : (∑ c ∈ Icc 1 K,h c) = (∑ c ∈ lo,h c)+(∑ c ∈ hi,h c) := by
    dsimp only [lo,hi]
    rw [← sum_filter_add_sum_filter_not (s := Icc 1 K) (p := fun c => c ≤ ⌊P⌋₊)]
    simp only [not_le]
  let U := W*V*sqrt I*sqrt J*P*(1+log P)
  let T₁ := 8*(I:ℝ)*J*(1+log K)
  let T₂ := 16*((K^2+1:ℕ):ℝ)^η*K*(1+log K)^2
  have hU : 0 ≤ U := by dsimp only [U]; have := log_nonneg hP; positivity
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; have := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK); positivity
  have hT₂ : 0 ≤ T₂ := by dsimp only [T₂]; positivity
  have hLo : (∑ c ∈ lo,h c) ≤ S*U := by
    have hlo : lo ⊆ Icc 1 ⌊P⌋₊ := fun _ hc => mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hc).1).1,(mem_filter.1 hc).2⟩
    have hs := hShort hP hY lo hlo A B I J hI hJ hA hB v w hv hw hvs hws hV hW hvV hwW
      (fun _ _ => (1:ℂ)) (fun _ _ => (1:ℂ)) (Nat.cast_nonneg I) (Nat.cast_nonneg J)
      (fun _ _ => by simp) (fun _ _ => by simp)
    simpa only [h,U,O,mul_one,one_mul,mul_assoc] using hs
  let O' (c : ℕ) := if ⌊P⌋₊ < c then O c else 0
  have hVar (c : ℕ) (hc : c ∈ Icc 2 K) :
      (∑ i ∈ range I,∑ j ∈ range J,‖intervalMixedDifference (O' c) i j‖) ≤ Z := by
    by_cases h : ⌊P⌋₊ < c
    · simpa only [O',if_pos h] using hvar c hc h
    · simpa only [O',if_neg h,intervalMixedDifference,Pi.zero_apply,sub_self,norm_zero,sum_const_zero] using hZ
  have hEdge₁ (c i : ℕ) : O' c i J = 0 := by
    by_cases hc : ⌊P⌋₊ < c <;> simp [O',hc,O,sameCuspIntervalOrbitalWeight]
  have hEdge₂ (c j : ℕ) : O' c I j = 0 := by
    by_cases hc : ⌊P⌋₊ < c <;> simp [O',hc,O,sameCuspIntervalOrbitalWeight]
  have hLong' := hLong hK I J (fun _ => A) (fun _ => B) O'
    (fun c _ => hEdge₂ c) (fun c _ => hEdge₁ c) hZ hVar
  have hHi : (∑ c ∈ hi,h c) ≤ Z*(T₁+L*T₂) := calc
    _ = ∑ c ∈ hi,‖weightedKloostermanRectangle c A B I J (O' c)‖/(c:ℝ) := by
      apply sum_congr rfl
      intro c hc
      simp only [h,O',if_pos (mem_filter.1 hc).2]
    _ ≤ ∑ c ∈ Icc 2 K,‖weightedKloostermanRectangle c A B I J (O' c)‖/(c:ℝ) :=
      sum_le_sum_of_subset_of_nonneg
        (fun c hc => mem_Icc.2 ⟨(Nat.le_floor (by simpa only [Nat.cast_one] using hP) : 1 ≤ ⌊P⌋₊).trans_lt
          (mem_filter.1 hc).2,(mem_Icc.1 (mem_filter.1 hc).1).2⟩) (fun _ _ _ => by positivity)
    _ ≤ _ := hLong'.trans_eq (by dsimp only [T₁,T₂]; ring)
  rw [he] at h₀
  refine h₀.trans ?_
  have hDC : D ≤ C := by
    dsimp only [C]
    exact le_mul_of_one_le_right (zero_le_one.trans hD) (le_max_left _ _)
  have hDLC : D*L ≤ C^2 := hCL.trans (by
    rw [pow_two]
    exact le_mul_of_one_le_right (zero_le_one.trans hC) hC)
  have hH : D*(S*U+Z*(T₁+L*T₂)) ≤ C*(U+Z*(T₁+C*T₂)) := by
    calc
      _ = D*S*U+Z*(D*T₁+(D*L)*T₂) := by ring
      _ ≤ C*U+Z*(C*T₁+C^2*T₂) := add_le_add (mul_le_mul_of_nonneg_right hCS hU)
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hDC hT₁)
          (mul_le_mul_of_nonneg_right hDLC hT₂)) hZ)
      _ = _ := by ring
  calc
    _ ≤ D*(K:ℝ)^η*(S*U+Z*(T₁+L*T₂)) := mul_le_mul_of_nonneg_left (add_le_add hLo hHi) (by positivity)
    _ = (K:ℝ)^η*(D*(S*U+Z*(T₁+L*T₂))) := by ring
    _ ≤ (K:ℝ)^η*(C*(U+Z*(T₁+C*T₂))) := mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by dsimp only [U,T₁,T₂]; ring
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
theorem swapLevelCutoff_mem (u : ℝ) : swapLevelCutoff u ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩
theorem swapLevelCutoff_zero {u : ℝ} (hu : u ∉ Icc (1/2:ℝ) 2) : swapLevelCutoff u = 0 := by
  rcases le_or_gt (1/2:ℝ) u with h | h
  · have h₂ : 2 < u := lt_of_not_ge (fun h₂ => hu ⟨h,h₂⟩)
    simp only [swapLevelCutoff,smoothTransition.zero_of_nonpos (by linarith only [h₂] : 4-2*u ≤ 0),mul_zero]
  · simp only [swapLevelCutoff,smoothTransition.zero_of_nonpos (by linarith only [h] : 4*u-2 ≤ 0),zero_mul]
theorem swapLevelCutoff_one {u : ℝ} (hu : u ∈ Icc (3/4:ℝ) (3/2)) : swapLevelCutoff u = 1 := by
  rw [swapLevelCutoff,smoothTransition.one_of_one_le (by linarith only [hu.1]),
    smoothTransition.one_of_one_le (by linarith only [hu.2]),one_mul]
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
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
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
end
end H1.ShortC2
end
/- H1S1ExceptionalBand -/
section
namespace H1Spectrum
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def resolventBesselOrder (r : ℝ) : ℝ := Real.sqrt (5/4 - (max r (1/2))⁻¹)
theorem continuous_resolventBesselOrder : Continuous resolventBesselOrder := by
  apply Real.continuous_sqrt.comp
  exact continuous_const.sub ((continuous_id.max continuous_const).inv₀
    (fun r => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right r _)).ne'))
def exceptionalCutoffWeight (T : H →L[ℂ] H) (cutoff : C(spectrum ℝ T, ℝ))
    (Y : ℝ) (hY : 0 < Y) : C(spectrum ℝ T, ℝ) :=
  cutoff * ⟨fun r => Y ^ resolventBesselOrder (r : ℝ),
    continuous_const.rpow (continuous_resolventBesselOrder.comp continuous_subtype_val)
      (fun _ => Or.inl hY.ne')⟩
end
end H1Spectrum
end
/- H1S1ExceptionalMultiplier -/
section
open Filter Set Topology
open scoped InnerProductSpace
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def hilbertRealMultiplier {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (g : C(spectrum ℝ T,ℝ)) : H →L[ℂ] H :=
  cfcHom hT g
def poincareSpectralMultiplier (q : ℕ) (g : C(spectrum ℝ (poincareResolvent q),ℝ)) :
    PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  hilbertRealMultiplier (poincareResolvent q) (poincareResolvent_properties q).2.1.isSelfAdjoint g
end
end H1Spectrum
end
/- H1S1ExceptionalCuspBound -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal NNReal
open H1.ShortC2
namespace H1Spectrum
noncomputable section
def finiteRadialVector {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) : PoincareSpectralSpace q :=
  ∑ i ∈ s.attach, c i.val • φ.vector ha hq (hs i.val i.property)
end
end H1Spectrum
end
/- H1S1IntervalGramVector -/
section
open Finset MeasureTheory
open H1Spectrum
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
theorem inner_radial_vectors_eq_gram {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    (φ ψ : RealRadialTest a) :
    ⟪ψ.vector ha hq (neg_ne_zero.mpr hj),φ.vector ha hq (neg_ne_zero.mpr hn)⟫_ℂ =
      ∫ z in gamma0PoincareDomain q,
        signedPeriodization q n (fun u => (φ.toFun u:ℂ)) z *
          conj (signedPeriodization q j (fun u => (ψ.toFun u:ℂ)) z) := by
  change ⟪(ψ.vector ha hq (neg_ne_zero.mpr hj)).val,(φ.vector ha hq (neg_ne_zero.mpr hn)).val⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.vector_ae ha hq (neg_ne_zero.mpr hn),ψ.vector_ae ha hq (neg_ne_zero.mpr hj)]
    with z hz₀ hz₁
  rw [hz₀,hz₁]
  rfl
def negativeIntervalFrequencies (A : ℤ) (I : ℕ) : Finset ℤ :=
  (range I).map ⟨fun i : ℕ => -(A+(i:ℤ)), by
    intro i j h
    have h' : -(A+(i:ℤ)) = -(A+(j:ℤ)) := h
    omega⟩
theorem negativeIntervalFrequencies_ne_zero {A : ℤ} {I : ℕ}
    (hA : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) :
    ∀ n ∈ negativeIntervalFrequencies A I, n ≠ 0 := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_map.1 hn
  exact neg_ne_zero.mpr (hA i hi)
end
end H1.ShortC2
end
/- H1S1ExceptionalIntervalAverage -/
section
open Finset MeasureTheory Real Filter
open scoped Topology
open H1Spectrum
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem radialDilation_diagonal_eq (v : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    let f (u : ℝ) := ((v (Y*u)/sqrt Y:ℝ):ℂ)
    (∫ u in Set.Ioi (0:ℝ), f u*conj (f u)/((u^2:ℝ):ℂ)) =
      ∫ u in Set.Ioi (0:ℝ), ((v u^2/u^2:ℝ):ℂ) := by
  let F (t : ℝ) := ((v t^2/t^2:ℝ):ℂ)
  let f (u : ℝ) := ((v (Y*u)/sqrt Y:ℝ):ℂ)
  change (∫ u in Set.Ioi (0:ℝ), f u*conj (f u)/((u^2:ℝ):ℂ)) = _
  have he (u : ℝ) (hu : u ∈ Set.Ioi (0:ℝ)) : f u*conj (f u)/((u^2:ℝ):ℂ) = Y • F (Y*u) := by
    change f u*conj ((v (Y*u)/sqrt Y:ℝ):ℂ)/((u^2:ℝ):ℂ) = _
    rw [Complex.conj_ofReal]
    simp only [f,F,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_div]
    congr 1
    have hs : sqrt Y ≠ 0 := (sqrt_pos.2 hY).ne'
    have hU : u ≠ 0 := (show 0 < u from hu).ne'
    rw [← pow_two,div_pow,sq_sqrt hY.le]
    field_simp [hs,hY.ne',hU]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_smul,
    integral_comp_mul_left_Ioi' F 0 hY,mul_zero]
def intervalGramModulusLimit (a b P Y : ℝ) : ℕ :=
  ⌊(2*sqrt (2*b/a)/a)*(P*Y)⌋₊
theorem intervalGramModulusLimit_pos {a b P Y : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hab : a ≤ b)
    (hP : 1 ≤ P) (hY : 1 ≤ Y) :
    1 ≤ intervalGramModulusLimit a b P Y := by
  have hx : 1 ≤ 2*b/a := (le_div_iff₀ ha).2 (by linarith only [ha,hab])
  have hs : 1 ≤ sqrt (2*b/a) := by simpa only [sqrt_one] using sqrt_le_sqrt hx
  have hC : 1 ≤ 2*sqrt (2*b/a)/a :=
    (le_div_iff₀ ha).2 (by linarith only [ha₁,hs])
  unfold intervalGramModulusLimit
  exact Nat.le_floor (by simpa only [Nat.cast_one] using
    one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hP hY))
end
end H1.ShortC2
end
/- H1S1ExceptionalIntervalWeights -/
section
open Finset Real
open H1Spectrum
namespace H1.ShortC2
noncomputable section
def intervalPoincareMode {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (i : ℕ) : PoincareSpectralSpace q :=
  if h : A+(i:ℤ) = 0 then 0 else φ.vector ha hq (neg_ne_zero.mpr h)
theorem intervalPoincare_weighted_vector_eq {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (I : ℕ) (hA : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (w : ℕ → ℂ) :
    (∑ i ∈ range I,w i • intervalPoincareMode hq ha φ A i) =
      finiteRadialVector ha hq (negativeIntervalFrequencies A I) (negativeIntervalFrequencies_ne_zero hA)
        (fun n => w (Int.toNat (-n-A))) φ := by
  let V (n : ℤ) : PoincareSpectralSpace q := if h : n = 0 then 0 else φ.vector ha hq h
  let W (n : ℤ) := w (Int.toNat (-n-A)) • V n
  have h₀ : finiteRadialVector ha hq (negativeIntervalFrequencies A I) (negativeIntervalFrequencies_ne_zero hA)
      (fun n => w (Int.toNat (-n-A))) φ = ∑ n ∈ (negativeIntervalFrequencies A I).attach, W n.val := by
    unfold finiteRadialVector
    apply sum_congr rfl
    intro n _
    dsimp only [W,V]
    rw [dif_neg (negativeIntervalFrequencies_ne_zero hA n.val n.property)]
  rw [h₀,sum_attach (negativeIntervalFrequencies A I) W,negativeIntervalFrequencies,sum_map]
  apply sum_congr rfl
  intro i hi
  change w i • intervalPoincareMode hq ha φ A i = W (-(A+(i:ℤ)))
  simp only [W,V,intervalPoincareMode,dif_neg (hA i hi),dif_neg (neg_ne_zero.mpr (hA i hi)),neg_neg]
  rw [show A+(i:ℤ)-A = (i:ℤ) by ring,Int.toNat_natCast]
end
end H1.ShortC2
end
open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

noncomputable def geometricIntervalMassFor {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val)
    (A : ℤ) (I : ℕ) (Y : ℝ) (hY : 0 < Y) : ℝ :=
  ∑ q ∈ Q.attach,‖∑ i ∈ range I,intervalPoincareMode (hq q)
    (div_pos ha hY) (φ.dilate hY) A i‖^2

noncomputable abbrev geometricIntervalMass :=
  geometricIntervalMassFor (by norm_num : (0:ℝ)<1/4096) swappedSliceReference
/- H1S1SwappedIntervalGram -/
section
open Finset MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private theorem signedSameCuspOrbitalTerm_zero_of_large {lo hi : ℝ} (hlo : 0 < lo)
    {j n : ℤ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0)
    {c : ℕ} (hc : 0 < c) (hK : ⌊sqrt (hi/lo)/lo⌋₊ < c) :
    signedSameCuspOrbitalTerm j n f g c = 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hc₀ : 0 < (c:ℝ) := Nat.cast_pos.2 hc
  have hzero (u ξ : ℝ) (hu : 0 < u) : twoCuspRadialIntegrand j n c f g u ξ = 0 := by
    by_contra hne
    let y := u/N
    let D := ξ^2+((c:ℝ)*y)^2
    have hy : 0 < y := div_pos hu hN
    have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hc₀ hy))
    have hfy : y ∈ Icc lo hi := by
      by_contra hn
      have hz : f u = 0 := by
        have he : N*(u/N) = u := by field_simp [hN.ne']
        exact (congrArg f he.symm).trans (hfs y hn)
      exact hne (by simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hz,zero_mul,smul_zero])
    have hgy : y/D ∈ Icc lo hi := by
      by_contra hn
      have he : gramSecondHeight (M*u/N) ((c:ℝ)*u/N) ξ = M*(y/D) := by
        rw [gramSecondHeight,mul_div_assoc M,mul_div_assoc (c:ℝ),← mul_div_assoc M (u/N) D]
      have hz := (congrArg g he).trans (hgs (y/D) hn)
      exact hne (by
        unfold twoCuspRadialIntegrand gramUnfoldedIntegrand
        dsimp only
        rw [show g (gramSecondHeight ((j.natAbs:ℝ)*u/(n.natAbs:ℝ)) ((c:ℝ)*u/(n.natAbs:ℝ)) ξ) = 0 from hz]
        simp)
    have hDle : D ≤ hi/lo := by
      apply (le_div_iff₀ hlo).2
      rw [mul_comm]
      exact ((le_div_iff₀ hD).1 hgy.1).trans hfy.2
    have hsq : ((c:ℝ)*lo)^2 ≤ hi/lo := calc
      _ ≤ ((c:ℝ)*y)^2 := pow_le_pow_left₀ (mul_nonneg hc₀.le hlo.le)
        (mul_le_mul_of_nonneg_left hfy.1 hc₀.le) 2
      _ ≤ D := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ _ := hDle
    have hc' : (c:ℝ) ≤ sqrt (hi/lo)/lo := (le_div_iff₀ hlo).2 (by
      have h := sqrt_le_sqrt hsq
      rwa [sqrt_sq (mul_nonneg hc₀.le hlo.le)] at h)
    exact hK.not_ge (Nat.le_floor hc')
  unfold signedSameCuspOrbitalTerm
  rw [dif_neg hc.ne']
  have hInt : (∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c f g u ξ) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun u hu => by
      simp only [hzero u _ hu,integral_zero]),integral_zero]
  simp only [hInt,mul_zero,smul_zero]
private theorem dilated_test_on_strip {a b P Y N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hP : 0 < P) (hY : 0 < Y) (hN : N ∈ Icc P (2*P))
    (φ : RealRadialTest a) (hφ : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (y : ℝ) (hy : y ∉ Icc (a/(2*P*Y)) (b/(P*Y))) : (φ.dilate hY).toFun (N*y) = 0 := by
  have hN₀ := hP.trans_le hN.1
  have hLow : a/(2*P*Y) ≤ a/(Y*N) := by
    apply div_le_div_of_nonneg_left ha.le (mul_pos hY hN₀)
    rw [mul_comm Y N,mul_assoc 2 P Y]
    linarith only [mul_le_mul_of_nonneg_right hN.2 hY.le]
  have hHigh : b/(Y*N) ≤ b/(P*Y) := by
    apply div_le_div_of_nonneg_left (ha.le.trans hab) (mul_pos hP hY)
    rw [mul_comm P Y]
    exact mul_le_mul_of_nonneg_left hN.1 hY.le
  have hz : Y*(N*y) ∉ Icc a b := by
    rintro ⟨hl,hh⟩
    rw [← mul_assoc] at hl hh
    exact hy ⟨hLow.trans ((div_le_iff₀ (mul_pos hY hN₀)).2 (by rwa [mul_comm])),
      ((le_div_iff₀ (mul_pos hY hN₀)).2 (by rwa [mul_comm])).trans hHigh⟩
  rw [RealRadialTest.dilate_apply,hφ _ hz,zero_div]
theorem sameCusp_interval_pair_eq_diagonal_add_orbital {q : ℕ} (hq : 0 < q)
    {a b P Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hP : 0 < P) (hY : 0 < Y)
    (A B : ℤ) (I J : ℕ) (hn : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (hm : ∀ j ∈ range J, B+(j:ℤ) ≠ 0)
    (hI : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
    (hJ : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
    (φ ψ : RealRadialTest a) (hφs : ∀ u ∉ Icc a b, φ.toFun u = 0) (hψs : ∀ u ∉ Icc a b, ψ.toFun u = 0)
    {K : ℕ} (hK : intervalGramModulusLimit a b P Y ≤ K) :
    let u := finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (ψ.dilate hY)
    let v := finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies B J)
      (negativeIntervalFrequencies_ne_zero hm) (fun _ => 1) (φ.dilate hY)
    let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
    let g (x : ℝ) := ((ψ.dilate hY).toFun x:ℂ)
    ⟪u,v⟫_ℂ = (∑ i ∈ range I, ∑ j ∈ range J, signedSameCuspRadialDiagonal (A+i) (B+j) f g) +
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        signedSameCuspOrbitalTerm (A+i) (B+j) f g c := by
  dsimp only
  let lo := a/(2*P*Y)
  let hi := b/(P*Y)
  let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
  let g (x : ℝ) := ((ψ.dilate hY).toFun x:ℂ)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hK₀ : ⌊sqrt (hi/lo)/lo⌋₊ = intervalGramModulusLimit a b P Y := by
    have he : hi/lo = 2*b/a := by dsimp only [hi,lo]; field_simp
    rw [intervalGramModulusLimit,he]
    congr 1
    dsimp only [lo]
    field_simp
  have hf : Continuous f := Complex.continuous_ofReal.comp (φ.dilate hY).smooth.continuous
  have hg : Continuous g := Complex.continuous_ofReal.comp (ψ.dilate hY).smooth.continuous
  have hfS (j : ℕ) (hj : j ∈ range J) (y : ℝ) (hy : y ∉ Icc lo hi) :
      f (((B+(j:ℤ)).natAbs:ℝ)*y) = 0 := by
    simp only [f,dilated_test_on_strip ha hab hP hY (hJ j hj) φ hφs y hy,Complex.ofReal_zero]
  have hgS (i : ℕ) (hi' : i ∈ range I) (y : ℝ) (hy : y ∉ Icc lo hi) :
      g (((A+(i:ℤ)).natAbs:ℝ)*y) = 0 := by
    simp only [g,dilated_test_on_strip ha hab hP hY (hI i hi') ψ hψs y hy,Complex.ofReal_zero]
  rw [← show _ = finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (ψ.dilate hY) from
        by simpa only [one_smul] using intervalPoincare_weighted_vector_eq hq (div_pos ha hY) (ψ.dilate hY) A I hn (fun _ => 1),
    ← show _ = finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies B J)
      (negativeIntervalFrequencies_ne_zero hm) (fun _ => 1) (φ.dilate hY) from
        by simpa only [one_smul] using intervalPoincare_weighted_vector_eq hq (div_pos ha hY) (φ.dilate hY) B J hm (fun _ => 1),
    sum_inner]
  simp_rw [inner_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi'
  apply sum_congr rfl
  intro j hj
  simp only [intervalPoincareMode,dif_neg (hn i hi'),dif_neg (hm j hj)]
  rw [inner_radial_vectors_eq_gram hq (div_pos ha hY) (hn i hi') (hm j hj)]
  change (∫ z in gamma0PoincareDomain q, signedPeriodization q (B+j) f z *
    conj (signedPeriodization q (A+i) g z)) = _
  rw [sameCusp_signed_frequency_gram q (hn i hi') (hm j hj) hf hg hlo (hfS j hj) (hgS i hi')]
  congr 1
  apply sum_subset
  · intro c hc
    exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hc).1).1,
      ((mem_Icc.1 (mem_filter.1 hc).1).2.trans (hK₀.symm ▸ hK))⟩,(mem_filter.1 hc).2⟩
  · intro c hc hnot
    have hc' := mem_Icc.1 (mem_filter.1 hc).1
    exact signedSameCuspOrbitalTerm_zero_of_large hlo (hm j hj) (hfS j hj) (hgS i hi')
      (zero_lt_one.trans_le hc'.1) (lt_of_not_ge fun hcK => hnot (mem_filter.2 ⟨mem_Icc.2 ⟨hc'.1,hcK⟩,(mem_filter.1 hc).2⟩))
private theorem radialDilation_crossDiagonal_eq (f g : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    (∫ u in Ioi (0:ℝ), ((f (Y*u)/sqrt Y:ℝ):ℂ)*conj ((g (Y*u)/sqrt Y:ℝ):ℂ)/((u^2:ℝ):ℂ)) =
      ∫ u in Ioi (0:ℝ), ((f u*g u/u^2:ℝ):ℂ) := by
  let F (u : ℝ) := ((f u*g u/u^2:ℝ):ℂ)
  have h (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) :
      ((f (Y*u)/sqrt Y:ℝ):ℂ)*conj ((g (Y*u)/sqrt Y:ℝ):ℂ)/((u^2:ℝ):ℂ) = Y • F (Y*u) := by
    rw [Complex.conj_ofReal]
    simp only [F,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_div]
    congr 1
    have hs : sqrt Y ≠ 0 := (sqrt_pos.2 hY).ne'
    have hu₀ : u ≠ 0 := (show 0 < u from hu).ne'
    rw [div_mul_div_comm,← pow_two,sq_sqrt hY.le]
    field_simp [hs,hY.ne',hu₀]
  rw [setIntegral_congr_fun measurableSet_Ioi h,integral_smul,integral_comp_mul_left_Ioi' F 0 hY,mul_zero]
theorem norm_sameCusp_interval_crossDiagonal_le {a b Y M N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hY : 0 < Y) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (φ ψ : RealRadialTest a) (hφs : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (hφM : ∀ u, |φ.toFun u| ≤ M) (hψN : ∀ u, |ψ.toFun u| ≤ N)
    (A B : ℤ) (I J : ℕ) :
    ‖∑ i ∈ range I, ∑ j ∈ range J, signedSameCuspRadialDiagonal (A+i) (B+j)
      (fun u => ((φ.dilate hY).toFun u:ℂ)) (fun u => ((ψ.dilate hY).toFun u:ℂ))‖ ≤
      I*((b-a)/a^2)*(M*N) := by
  let F (u : ℝ) := ((φ.toFun u*ψ.toFun u/u^2:ℝ):ℂ)
  let D := ∫ u in Ioi (0:ℝ), F u
  have hDm : ‖D‖ ≤ ((b-a)/a^2)*(M*N) := by
    have he : D = ∫ u in Icc a b,F u := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun u hu => ha.trans_le hu.1)
      intro u hu
      simp only [F,hφs u hu.2,zero_mul,zero_div,Complex.ofReal_zero]
    rw [he]
    have h (u : ℝ) (hu : u ∈ Icc a b) : ‖F u‖ ≤ M*N/a^2 := by
      simp only [F,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg u)]
      exact div_le_div₀ (by positivity) (mul_le_mul (hφM u) (hψN u) (abs_nonneg _) hM)
        (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hu.1 2)
    exact (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top h).trans_eq (by
      rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      ring)
  have hEach (i : ℕ) : ‖∑ j ∈ range J, signedSameCuspRadialDiagonal (A+i) (B+j)
      (fun u => ((φ.dilate hY).toFun u:ℂ)) (fun u => ((ψ.dilate hY).toFun u:ℂ))‖ ≤ ‖D‖ := by
    have he (j : ℕ) : signedSameCuspRadialDiagonal (A+i) (B+j)
        (fun u => ((φ.dilate hY).toFun u:ℂ)) (fun u => ((ψ.dilate hY).toFun u:ℂ)) =
        if A+(i:ℤ) = B+(j:ℤ) then D else 0 := by
      unfold signedSameCuspRadialDiagonal
      split <;> simp only [RealRadialTest.dilate_apply,radialDilation_crossDiagonal_eq φ.toFun ψ.toFun hY,D,F]
    simp_rw [he]
    by_cases h : ∃ j ∈ range J, A+(i:ℤ) = B+(j:ℤ)
    · obtain ⟨j,hj,hj'⟩ := h
      rw [sum_eq_single_of_mem j hj]
      · rw [if_pos hj']
      · intro k _ hk
        rw [if_neg (fun he => hk (by omega))]
    · rw [sum_eq_zero (fun j hj => if_neg fun hj' => h ⟨j,hj,hj'⟩)]
      simpa only [norm_zero] using norm_nonneg D
  calc
    _ ≤ ∑ _i ∈ range I, ‖D‖ := (norm_sum_le _ _).trans (sum_le_sum fun i _ => hEach i)
    _ = (I:ℝ)*‖D‖ := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hDm (Nat.cast_nonneg _)).trans_eq (by ring)
end
end H1.ShortC2
end
/- H1S1SwappedOrbitalSpectral -/
section
open Finset Real Set
open H1Spectrum
open scoped InnerProductSpace
namespace H1.ShortC2
noncomputable section
def intervalExceptionalMassBound {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (A : ℤ) (I : ℕ) (Z : ℝ) (hZ : 0 < Z) (E : ℝ) : Prop :=
  ∀ (g : (q : Q) → C(spectrum ℝ (poincareResolvent q.val),ℝ)),
    (∀ q r, 0 ≤ g q r ∧ g q r ≤ 1) →
    (∀ (q : Q) (r : spectrum ℝ (poincareResolvent q.val)), (r:ℝ) ∉ Icc (4/5:ℝ) 1 → g q r = 0) →
    (∑ q ∈ Q.attach, ‖poincareSpectralMultiplier q.val
      (exceptionalCutoffWeight (poincareResolvent q.val) (g q) Z hZ)
      (∑ i ∈ range I, intervalPoincareMode (hq q) ha φ A i)‖^2) ≤ E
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
theorem intervalOrbitalRectangle_eq_weighted {c : ℕ} (hc : 0 < c)
    (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) :
    intervalOrbitalRectangle c A B I J f g =
      (c:ℝ)⁻¹ • weightedKloostermanRectangle c A B I J
        (sameCuspIntervalOrbitalWeight A B I J f g c) := by
  letI : NeZero c := ⟨hc.ne'⟩
  rw [intervalOrbitalRectangle,weightedKloostermanRectangle,dif_neg hc.ne',Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [signedSameCuspOrbitalTerm,dif_neg hc.ne',sameCuspIntervalOrbitalWeight,
    mem_range.1 hi,mem_range.1 hj,and_self,if_true,Int.cast_add,Int.cast_natCast]
  rw [mul_comm]
def switchedIntervalGram (Q : Finset ℕ) (K : ℕ) (R : ℝ) (γ : ℝ → ℝ)
    (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) : ℂ :=
  ∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
    (γ ((c:ℝ)/(R*q)):ℂ)*intervalOrbitalRectangle c A B I J f g
theorem sum_masked_level_eq_switchedIntervalGram {R : ℝ} (hR : 0 < R)
    (γ : ℝ → ℝ) (hγ : ∀ u ∉ Set.Icc (1/2:ℝ) 2, γ u = 0)
    (K : ℕ) (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) :
    (∑ q ∈ Finset.Icc 1 ⌊2*R⌋₊, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
      (γ ((q:ℝ)/R):ℂ)*intervalOrbitalRectangle c A B I J f g) =
      switchedIntervalGram (Finset.Icc 1 K) K R γ A B I J f g := by
  let S := Finset.Icc 1 ⌊2*R⌋₊
  let T := Finset.Icc 1 K
  let F (q _ c : ℕ) := (γ ((q:ℝ)/R):ℂ)*intervalOrbitalRectangle c A B I J f g
  have hPos {L q : ℕ} (h : q ∈ Finset.Icc 1 L) : 0 < q :=
    (mem_Icc.1 h).1
  have hDiv {q c : ℕ} (hc : c ∈ T) (hd : q ∣ c) (hq : 0 < q) : c/q ∈ T :=
    mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd (hPos hc) hd) hq,
      (Nat.div_le_self c q).trans (mem_Icc.1 hc).2⟩
  have hLeft (q : ℕ) (hq : q ∈ S) :
      T.filter (fun c => q ∣ c ∧ c/q ∈ T) = T.filter (fun c => q ∣ c) := by
    ext c
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1,h.2.1⟩
    · exact fun h => ⟨h.1,h.2,hDiv h.1 h.2 (hPos hq)⟩
  change (∑ q ∈ S, ∑ c ∈ T.filter (fun c => q ∣ c), F q (c/q) c) = _
  calc
    _ = ∑ q ∈ S, ∑ c ∈ T.filter (fun c => q ∣ c ∧ c/q ∈ T), F q (c/q) c :=
      sum_congr rfl (fun q hq => by rw [hLeft q hq])
    _ = ∑ q ∈ T, ∑ c ∈ T.filter (fun c => q ∣ c ∧ c/q ∈ S), F (c/q) q c :=
      finite_modulus_level_exchange S T (fun _ h => (hPos h).ne')
        (fun _ h => (hPos h).ne') K F
    _ = switchedIntervalGram T K R γ A B I J f g := by
      unfold switchedIntervalGram
      apply sum_congr rfl
      intro q hq
      have hq' : 0 < (q:ℝ) := Nat.cast_pos.2 (hPos hq)
      let U := T.filter (fun c => q ∣ c)
      let V := T.filter (fun c => q ∣ c ∧ c/q ∈ S)
      have hSub : V ⊆ U := fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1,(mem_filter.1 hc).2.1⟩
      have hCast {c : ℕ} (hd : q ∣ c) : ((c/q:ℕ):ℝ)/R = (c:ℝ)/(R*q) := by
        have hc : ((c/q:ℕ):ℝ)*(q:ℝ) = c := by exact_mod_cast Nat.div_mul_cancel hd
        calc
          _ = (((c/q:ℕ):ℝ)*(q:ℝ))/(R*q) := by
            field_simp [hR.ne',hq'.ne'] <;> ring
          _ = _ := by rw [hc]
      calc
        _ = ∑ c ∈ U, F (c/q) q c := by
          apply sum_subset hSub
          intro c hc hnot
          obtain ⟨hc,hd⟩ := mem_filter.1 hc
          have hlt : 2*R < ((c/q:ℕ):ℝ) := lt_of_not_ge fun h =>
            hnot (mem_filter.2 ⟨hc,hd,mem_Icc.2 ⟨(mem_Icc.1 (hDiv hc hd (hPos hq))).1,Nat.le_floor h⟩⟩)
          have hg : γ (((c/q:ℕ):ℝ)/R) = 0 :=
            hγ _ (fun h => ((lt_div_iff₀ hR).2 hlt).not_ge h.2)
          simp only [F,hg,Complex.ofReal_zero,zero_mul]
        _ = _ := sum_congr rfl (fun c hc => by dsimp only [F]; rw [hCast (mem_filter.1 hc).2])
theorem geometricIntervalMassBound_of_switched_gram {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (φ : RealRadialTest a) (hφs : ∀ u ∉ Set.Icc a b, φ.toFun u = 0)
    (hφ : ∀ u, 0 ≤ φ.toFun u) (hφpos : ∃ u ∈ Set.Icc a b, 0 < φ.toFun u) :
    ∃ C ≥ 0, ∀ {P R Y D : ℝ} (hP : 0 < P) (hR : 0 < R) (hY : 1 ≤ Y)
      (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val)
      (γ : ℝ → ℝ) (hγ : ∀ u, γ u ∈ Set.Icc (0:ℝ) 1)
      (hγs : ∀ u ∉ Set.Icc (1/2:ℝ) 2, γ u = 0)
      (hQ : ∀ q ∈ Q, (q:ℝ) ≤ 2*R ∧ γ ((q:ℝ)/R) = 1)
      (A : ℤ) (I : ℕ) (hI : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P))
      (K : ℕ) (hK : intervalGramModulusLimit a b P Y ≤ K),
      let hY₀ := zero_lt_one.trans_le hY
      let f := fun u => ((φ.dilate hY₀).toFun u:ℂ)
      ‖switchedIntervalGram (Finset.Icc 1 K) K R γ A A I I f f‖ ≤ D →
      geometricIntervalMassFor ha φ Q hq A I Y hY₀ ≤ C*(R*I+D) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image φ.smooth.continuous.abs :
    IsCompact ((fun u => |φ.toFun u|) '' Set.Icc a b)).bddAbove
  let N := max 0 M
  have hN : 0 ≤ N := le_max_left _ _
  have hφN (u : ℝ) : |φ.toFun u| ≤ N := by
    by_cases hu : u ∈ Set.Icc a b
    · exact (hM ⟨u, hu, rfl⟩).trans (le_max_right _ _)
    · rw [hφs _ hu,abs_zero]
      exact hN
  let D₀ := ((b-a)/a^2)*(N*N)
  have hD₀ : 0 ≤ D₀ := mul_nonneg (div_nonneg (sub_nonneg.2 hab.le) (sq_nonneg _)) (mul_nonneg hN hN)
  let C := max 1 (2*D₀)
  refine ⟨C,zero_le_one.trans (le_max_left _ _),?_⟩
  intro P R Y D hP hR hY Q hq γ hγ hγs hQ A I hI K hK
  dsimp only
  intro hD
  have hY₀ := zero_lt_one.trans_le hY
  let f := fun u => ((φ.dilate hY₀).toFun u:ℂ)
  have hne (i : ℕ) (hi : i ∈ range I) : A+(i:ℤ) ≠ 0 := by
    intro h
    have h' := hP.trans_le (hI i hi).1
    simpa only [h,Int.natAbs_zero,Nat.cast_zero,lt_irrefl] using h'
  let S := Finset.Icc 1 ⌊2*R⌋₊
  let V (q : ℕ) (hq : 0 < q) :=
    finiteRadialVector (div_pos ha hY₀) hq (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hne) (fun _ => 1) (φ.dilate hY₀)
  let G (q : ℕ) : ℝ := if hq : 0 < q then ‖V q hq‖^2 else 0
  let Δ := ∑ i ∈ range I, ∑ j ∈ range I, signedSameCuspRadialDiagonal (A+i) (A+j) f f
  let O (q : ℕ) := ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c), intervalOrbitalRectangle c A A I I f f
  have hGram (q : ℕ) (hq' : 0 < q) : (G q:ℂ) = Δ+O q := by
    have h := sameCusp_interval_pair_eq_diagonal_add_orbital hq' ha hab.le hP hY₀ A A I I hne hne
      hI hI φ φ hφs hφs hK
    have hReorder :
        (∑ i ∈ range I, ∑ j ∈ range I, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
          signedSameCuspOrbitalTerm (A+i) (A+j) f f c) = O q := by
      unfold O intervalOrbitalRectangle
      calc
        _ = ∑ i ∈ range I, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c), ∑ j ∈ range I,
            signedSameCuspOrbitalTerm (A+i) (A+j) f f c :=
          sum_congr rfl (fun _ _ => sum_comm)
        _ = _ := sum_comm
    have huv : ⟪V q hq',V q hq'⟫_ℂ = ((‖V q hq'‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (V q hq')
    change ⟪V q hq',V q hq'⟫_ℂ = _ at h
    rw [huv] at h
    simpa only [G,dif_pos hq',V,Δ,f,hReorder] using h
  let w (q : ℕ) := γ ((q:ℝ)/R)
  have hG₀ (q : ℕ) : 0 ≤ G q := by
    unfold G
    split <;> positivity
  have hSub : Q ⊆ S := fun q hq' => mem_Icc.2 ⟨hq ⟨q,hq'⟩,Nat.le_floor (hQ q hq').1⟩
  have hMajor : (∑ q ∈ Q, G q) ≤ ∑ q ∈ S, w q*G q := by
    calc
      _ = ∑ q ∈ Q,w q*G q :=
        sum_congr rfl (fun q hq' => by simp only [w,(hQ q hq').2,one_mul])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun q _ _ => mul_nonneg (hγ _).1 (hG₀ q))
  have hNorm :
      ((∑ q ∈ S, w q*G q:ℝ):ℂ) =
        (∑ q ∈ S,(w q:ℂ))*Δ+switchedIntervalGram (Finset.Icc 1 K) K R γ A A I I f f := by
    push_cast
    calc
      _ = ∑ q ∈ S,(w q:ℂ)*(Δ+O q) :=
        sum_congr rfl (fun q hq' => by rw [hGram q (mem_Icc.1 hq').1])
      _ = (∑ q ∈ S,(w q:ℂ))*Δ+
          (∑ q ∈ S,∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
            (w q:ℂ)*intervalOrbitalRectangle c A A I I f f) := by
        simp only [mul_add,sum_add_distrib,sum_mul,O,mul_sum]
      _ = _ := by rw [sum_masked_level_eq_switchedIntervalGram hR γ hγs]
  have hCard : (S.card:ℝ) ≤ 2*R := by
    have he : S.card = ⌊2*R⌋₊ := by simp [S,Nat.card_Icc]
    rw [he]
    exact Nat.floor_le (by positivity)
  have hΔ : ‖Δ‖ ≤ I*D₀ := by
    simpa only [Δ,f,D₀,mul_assoc] using
      norm_sameCusp_interval_crossDiagonal_le ha hab.le hY₀ hN hN φ φ hφs hφN hφN A A I I
  have hW : ‖∑ q ∈ S,(w q:ℂ)‖ ≤ 2*R := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _q ∈ S,(1:ℝ) := sum_le_sum (fun q _ => by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hγ _).1]
        exact (hγ _).2)
      _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,mul_one] using hCard
  have hBound : (∑ q ∈ S,w q*G q) ≤ 2*R*(I*D₀)+D := by
    have hp : 0 ≤ ∑ q ∈ S,w q*G q := sum_nonneg (fun q _ => mul_nonneg (hγ _).1 (hG₀ q))
    calc
      _ = ‖((∑ q ∈ S,w q*G q:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg hp]
      _ ≤ ‖∑ q ∈ S,(w q:ℂ)‖*‖Δ‖+‖switchedIntervalGram (Finset.Icc 1 K) K R γ A A I I f f‖ := by
        rw [hNorm]
        simpa only [norm_mul] using norm_add_le ((∑ q ∈ S,(w q:ℂ))*Δ)
          (switchedIntervalGram (Finset.Icc 1 K) K R γ A A I I f f)
      _ ≤ _ := add_le_add (mul_le_mul hW hΔ (norm_nonneg _) (by positivity)) hD
  have hD' : 0 ≤ D := (norm_nonneg _).trans hD
  unfold geometricIntervalMassFor
  have heq (q : Q) : (∑ i ∈ range I,intervalPoincareMode (hq q) (div_pos ha hY₀) (φ.dilate hY₀) A i) =
      V q.val (hq q) := by
    simpa only [V,one_smul] using intervalPoincare_weighted_vector_eq (hq q) (div_pos ha hY₀)
      (φ.dilate hY₀) A I hne (fun _ => 1)
  simp_rw [heq]
  have he (q : Q) : ‖V q.val (hq q)‖^2 = G q.val := by
    simp only [G, dif_pos (hq q)]
  simp_rw [he]
  rw [sum_attach]
  refine hMajor.trans (hBound.trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right (le_max_right 1 (2*D₀))
    (mul_nonneg hR.le (Nat.cast_nonneg I))
  have h₂ := mul_le_mul_of_nonneg_right (le_max_left 1 (2*D₀)) hD'
  calc
    _ = (2*D₀)*(R*I)+1*D := by ring
    _ ≤ C*(R*I)+C*D := add_le_add h₁ h₂
    _ = C*(R*I+D) := (mul_add ..).symm
theorem swapLevelCutoff_covers_dyadic {R q : ℝ} (hR : 0 < R) (hq : q ∈ Set.Icc R (2*R)) :
    swapLevelCutoff (q/((4/3:ℝ)*R)) = 1 := by
  have h : 0 < (4/3:ℝ)*R := by positivity
  apply swapLevelCutoff_one
  exact ⟨(le_div_iff₀ h).2 (by linarith only [hq.1]),
    (div_le_iff₀ h).2 (by linarith only [hq.2])⟩
end
end H1.ShortC2
end
open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

private theorem interval_box_abs {P : ℝ} (hP : 0 < P) {A : ℤ} {I : ℕ}
    (hA : P ≤ (A:ℝ)) (hI : ∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P) :
    ∀ i∈range I,((A+(i:ℤ)).natAbs:ℝ)∈Set.Icc P (2*P) := by
  intro i hi
  have h : P ≤ ((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) i))
  have h₀ : 0 ≤ A+(i:ℤ) := by exact_mod_cast (hP.trans_le h).le
  have hn : ((A+(i:ℤ)).natAbs:ℝ) = ((A+(i:ℤ)):ℝ) := by
    simpa only [Int.cast_add,Int.cast_natCast] using congrArg (Int.cast (R:=ℝ)) (Int.natAbs_of_nonneg h₀)
  exact ⟨h.trans_eq hn.symm,hn.trans_le (hI i hi)⟩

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

private theorem reference_diagonal {Y : ℝ} (hY : 0 < Y) :
    let ρ := swappedSliceReference.toFun
    let f (x : ℝ) := ((swappedSliceReference.dilate hY).toFun x:ℂ)
    (∫ x in Set.Ioi (0:ℝ), f x*conj (f x)/((x^2:ℝ):ℂ)) =
      (∫ x in Set.Ioi (0:ℝ), (ρ x^2/x^2:ℝ):ℂ) :=
  radialDilation_diagonal_eq swappedSliceReference.toFun hY

private theorem geometricIntervalMass_eq {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (A : ℤ) (I : ℕ)
    (hI : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)) :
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
    let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
     let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
      let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
      ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
        ∑ c∈(Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
    M P Y Q A I = geometricIntervalMass Q hq A I Y hY := by
  intro k ρ G cap M
  classical
  have hn (i : ℕ) (hi : i ∈ range I) : A+(i:ℤ) ≠ 0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hI i hi).1))
  obtain ⟨hs,h₀,h₁⟩ := swappedSliceReference_properties
  let K := intervalGramModulusLimit (1/4096) 64 P Y
  let φ := swappedSliceReference
  let a : ℝ := 1/4096
  have ha : 0 < a := by norm_num [a]
  let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
  let z := ∫ x in Set.Ioi (0:ℝ),((φ.toFun x^2/x^2:ℝ):ℂ)
  have hρ (x : ℝ) : ρ x = φ.toFun x := arithmeticReference_eq x
  have hdiag : (∑ i ∈ range I,∑ j ∈ range I,signedSameCuspRadialDiagonal (A+i) (A+j) f f) = I*z := by
    have hd (i j : ℕ) : signedSameCuspRadialDiagonal (A+i) (A+j) f f = if i=j then z else 0 := by
      have hEq : A+(i:ℤ) = A+(j:ℤ) ↔ i=j := by omega
      simpa only [signedSameCuspRadialDiagonal,hEq,show
        (∫ x in Set.Ioi (0:ℝ), f x*conj (f x)/((x^2:ℝ):ℂ))=z from reference_diagonal hY]
    simp_rw [hd]
    calc
      _ = ∑ i ∈ range I,z := sum_congr rfl (fun i hi => by simp [hi])
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hvec (q : Q) :
      let v := ∑ i ∈ range I,intervalPoincareMode (hq q) (div_pos ha hY) (φ.dilate hY) A i
      (‖v‖^2:ℝ) = ‖I*z+∑ i ∈ range I,∑ j ∈ range I,
        ∑ c ∈ (Icc 1 K).filter (fun c=>q.val∣c),signedSameCuspOrbitalTerm (A+i) (A+j) f f c‖ := by
    intro v
    have hh := sameCusp_interval_pair_eq_diagonal_add_orbital (hq q) ha
      (by norm_num [a] : a ≤ 64) hP hY A A I I hn hn hI hI φ φ hs hs (K := K) le_rfl
    dsimp only at hh
    rw [← show v = finiteRadialVector (div_pos ha hY) (hq q) (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (φ.dilate hY) by
        simpa only [v,one_smul] using intervalPoincare_weighted_vector_eq
          (hq q) (div_pos ha hY) (φ.dilate hY) A I hn (fun _ => 1)] at hh
    change ⟪v,v⟫_ℂ = (∑ i ∈ range I,∑ j ∈ range I,signedSameCuspRadialDiagonal (A+i) (A+j) f f) + _ at hh
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v,hdiag] at hh
    rw [← hh]
    change ‖v‖^2 = ‖((‖v‖:ℝ):ℂ)^2‖
    rw [norm_pow,Complex.norm_of_nonneg (norm_nonneg v)]
  unfold geometricIntervalMass geometricIntervalMassFor
  dsimp only [M]
  rw [← sum_attach Q]
  refine sum_congr rfl (fun q _ => ?_)
  have he (c : ℕ) (j n : ℤ) : G c j n Y = signedSameCuspOrbitalTerm j n f f c :=
    reference_orbital c j n Y hY
  simp_rw [hρ,show cap P Y=K from gram_cap P Y,he]
  exact (hvec q).symm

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
/- H1S1HighSwapReturn -/
section
open Finset Function MeasureTheory Real Set
open H1Spectrum H1Head.BFI
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
section
theorem geometric_switchedIntervalGram_high_le (hEst : TranslatedHighGram) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ {P R L Y : ℝ}, 1 ≤ P → P ≤ R → P ≤ L → 16 ≤ R → (hY : 1 ≤ Y) →
      ∀ {Z E : ℝ} (hZ : 1 ≤ Z), Z ≤ R*L/P → 0 ≤ E →
      ∀ (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val),
      (∀ q : Q, (q.val:ℝ) ∈ Set.Icc L (2*L)) → (∀ q : Q, 2 ≤ q.val) →
      ∀ (A : ℤ) (I : ℕ), P ≤ (A:ℝ) → (I:ℝ) ≤ 2*P →
      (∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P) →
      (∀ i ∈ range I, geometricIntervalMass Q hq A (i+1) Z (zero_lt_one.trans_le hZ) ≤ E) →
      ∀ (K : ℕ), intervalGramModulusLimit (1/4096) 64 P (R*L/P) ≤ K →
      let f := fun u => ((swappedSliceReference.dilate (zero_lt_one.trans_le hY)).toFun u:ℂ)
      ‖switchedIntervalGram Q K R swapLevelCutoff A A I I f f‖ ≤
        C*((1+log (R*L/P))^2*(L*P+sqrt ((R*L/P)/Z)*E)+P^2*(2*P)^η) :=
  by
    obtain ⟨C,hC,h⟩ := hEst.high η hη
    refine ⟨C,hC,?_⟩
    intro P R L Y hP hPR hPL hR hY Z E hZ hZY hE Q hq hQ hQ₂ A I hA hI hAu hME K hK
    have hP₀ := zero_lt_one.trans_le hP
    have hY₀ := zero_lt_one.trans_le hY
    have hZ₀ := zero_lt_one.trans_le hZ
    have hIS (i : ℕ) (hi : i ∈ range I) : ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P) := by
      exact interval_box_abs hP₀ hA hAu i hi
    have hdata : (∀ q ∈ Q, 2 ≤ q ∧ (q:ℝ) ∈ Set.Icc L (2*L)) := by
      intro q hq'
      exact ⟨hQ₂ ⟨q,hq'⟩,hQ ⟨q,hq'⟩⟩
    have hmass (i : ℕ) (hi : i ∈ range I) := geometricIntervalMass_eq hP₀ hZ₀ Q hq A (i+1)
      (fun j hj => hIS j (range_mono (mem_range.mp hi) hj))
    dsimp only at hmass
    have hCap : ⌊8192*sqrt (524288:ℝ)*(P*(R*L/P))⌋₊ ≤ K := by
      simpa only [gram_cap] using hK
    have hs := h P R L Y Z E Q A I K ⟨hP,hPL,hdata,hA,hI,
      (fun i hi => by simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi)⟩
        hPR hR hY hZ hZY hE hCap (fun i hi => (hmass i hi).trans_le (hME i hi))
    have he := switched_explicit hY₀ R Q A I K
    dsimp only at he
    exact (congrArg norm he).symm.trans_le hs
end
end
end H1.ShortC2
end
/- H1S1IntervalSwapNormalize -/
section
open Real
namespace H1Spectrum
noncomputable section
theorem interval_swap_normalization {P R Y R' a b K : ℝ}
    (hP : 1 ≤ P) (hPR : P ≤ R) (hY : R ≤ Y) (hR' : 0 < R')
    (hK : 1 ≤ K) (ha : 1 ≤ a) (ha₂ : a ≤ 2) (hb : b ≤ 2) (hab : (3-a)*b ≤ 4-a)
    (hY' : Y ≤ P*(R/P)^b) (hSwap : R' ≤ K*(P*Y/R)) :
    let B := max P R'
    B * (Y/min Y (P*(B/P)^a))^(1/2:ℝ) ≤ K*R := by
  let Z := R/P
  let V := Y/P
  let U := max P R'/P
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hY₀ := hR₀.trans_le hY
  have hZ : 1 ≤ Z := (one_le_div hP₀).2 hPR
  have hZ₀ := zero_lt_one.trans_le hZ
  have hVZ : Z ≤ V := div_le_div_of_nonneg_right hY hP₀.le
  have hV := hZ.trans hVZ
  have hV₀ := zero_lt_one.trans_le hV
  have hU : 1 ≤ U := (one_le_div hP₀).2 (le_max_left _ _)
  have hU₀ := zero_lt_one.trans_le hU
  have hVB : V ≤ Z^b := (div_le_iff₀ hP₀).2 (by simpa only [mul_comm P] using hY')
  have hVU : U ≤ K*(V/Z) := by
    have h₁ : P ≤ K*(P*Y/R) := by
      have he : 1 ≤ Y/R := (one_le_div hR₀).2 hY
      have h := mul_le_mul hK he zero_le_one (zero_le_one.trans hK)
      have h' := mul_le_mul_of_nonneg_left (show 1 ≤ K*(Y/R) by simpa only [one_mul] using h) hP₀.le
      linarith only [h',show P*(K*(Y/R)) = K*(P*Y/R) by ring]
    apply (div_le_iff₀ hP₀).2
    refine (max_le h₁ hSwap).trans_eq ?_
    dsimp only [V,Z]
    field_simp [hP₀.ne',hR₀.ne']
  have hUle : U ≤ K*Z := by
    apply hVU.trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    apply (div_le_iff₀ hZ₀).2
    refine hVB.trans ?_
    exact (rpow_le_rpow_of_exponent_le hZ hb).trans_eq (by rw [rpow_two,pow_two])
  have hFactor : V/(U^a) = Y/(P*U^a) := by dsimp only [V]; rw [div_div]
  have hVpower : V^((3-a)/2) ≤ Z^((4-a)/2) := by
    have hp : 0 ≤ (3-a)/2 := by linarith only [ha₂]
    calc
      _ ≤ (Z^b)^((3-a)/2) := rpow_le_rpow hV₀.le hVB hp
      _ = Z^(b*((3-a)/2)) := (rpow_mul hZ₀.le _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le hZ (by nlinarith only [hab])
  have hAmplified : U*(V/U^a)^(1/2:ℝ) ≤ K*Z := by
    have hα : 0 ≤ 1-a/2 := by linarith only [ha₂]
    have hK₀ := zero_lt_one.trans_le hK
    have hForm : U*(V/U^a)^(1/2:ℝ) = V^(1/2:ℝ)*U^(1-a/2) := by
      calc
        _ = V^(1/2:ℝ)*(U*U^(-(a*(1/2:ℝ)))) := by
          rw [div_rpow hV₀.le (rpow_nonneg hU₀.le _),← rpow_mul hU₀.le,div_eq_mul_inv,rpow_neg hU₀.le]
          ring
        _ = _ := by
          nth_rw 1 [← rpow_one U]
          rw [← rpow_add hU₀]
          congr 2
          ring
    have hPowers : V^(1/2:ℝ)*(K*(V/Z))^(1-a/2) = K^(1-a/2)*V^((3-a)/2)*Z^(-(1-a/2)) := by
      rw [mul_rpow hK₀.le (div_nonneg hV₀.le hZ₀.le),div_rpow hV₀.le hZ₀.le,
        div_eq_mul_inv (V^(1-a/2)),← rpow_neg hZ₀.le]
      rw [show V^(1/2:ℝ)*(K^(1-a/2)*(V^(1-a/2)*Z^(-(1-a/2)))) =
        K^(1-a/2)*(V^(1/2:ℝ)*V^(1-a/2))*Z^(-(1-a/2)) by ring,
        ← rpow_add hV₀]
      ring
    have hScale := rpow_le_rpow_of_exponent_le hK (show 1-a/2 ≤ 1 by linarith only [ha])
    rw [rpow_one] at hScale
    calc
      _ = _ := hForm
      _ ≤ V^(1/2:ℝ)*(K*(V/Z))^(1-a/2) := mul_le_mul_of_nonneg_left (rpow_le_rpow hU₀.le hVU hα) (by positivity)
      _ = _ := hPowers
      _ ≤ K*Z^((4-a)/2)*Z^(-(1-a/2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hScale hVpower (by positivity) hK₀.le) (by positivity)
      _ = _ := by rw [mul_assoc,← rpow_add hZ₀,show (4-a)/2+(-(1-a/2))=1 by ring,rpow_one]
  have hBound : U*(Y/min Y (P*U^a))^(1/2:ℝ) ≤ K*Z := by
    rcases le_total Y (P*U^a) with h | h
    · simpa only [min_eq_left h,div_self hY₀.ne',one_rpow,mul_one] using hUle
    · simpa only [min_eq_right h,← hFactor] using hAmplified
  change max P R'*(Y/min Y (P*U^a))^(1/2:ℝ) ≤ _
  have h := mul_le_mul_of_nonneg_left hBound hP₀.le
  have hPU : P*U = max P R' := by dsimp only [U]; field_simp [hP₀.ne']
  have hPZ : P*Z = R := by dsimp only [Z]; field_simp [hP₀.ne']
  rw [← mul_assoc,hPU,show P*(K*Z)=K*(P*Z) by ring,hPZ] at h
  exact h
end
end H1Spectrum
end
/- H1S1HighSwapReferenceScale -/
section
open Real
namespace H1Spectrum
private theorem div_min_eq_max_one_div {Y U : ℝ} (hY : 0 < Y) (hU : 0 < U) :
    Y/min Y U = max 1 (Y/U) := by
  rcases le_total Y U with h | h
  · rw [min_eq_left h,div_self hY.ne',max_eq_left ((div_le_one hU).2 h)]
  · rw [min_eq_right h,max_eq_right ((one_le_div hU).2 h)]
theorem interval_high_swap_reference_scale_le {P R Y L a b K : ℝ}
    (hP : 1 ≤ P) (hPR : P ≤ R) (hY : R ≤ Y) (hPL : P ≤ L) (hK : 1 ≤ K)
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) (hb : b ≤ 2) (hab : (3-a)*b ≤ 4-a)
    (hY' : Y ≤ P*(R/P)^b) (hSwap : L ≤ K*(P*Y/R)) :
    let Y₀ := R*L/P
    let Z := min Y₀ (P*(L/P)^a)
    1 ≤ Z ∧ L*sqrt (Y₀/Z) ≤ K*sqrt K*R := by
  let Y₀ := R*L/P
  let U := P*(L/P)^a
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hY₀ := hR₀.trans_le hY
  have hL₀ := hP₀.trans_le hPL
  have hU₁ : 1 ≤ U := one_le_mul_of_one_le_of_one_le hP
    (one_le_rpow ((one_le_div hP₀).2 hPL) (zero_le_one.trans ha))
  have hU₀ := zero_lt_one.trans_le hU₁
  have hNewR : R ≤ Y₀ := by
    apply (le_div_iff₀ hP₀).2
    exact mul_le_mul_of_nonneg_left hPL hR₀.le
  have hNew₁ : 1 ≤ Y₀ := hP.trans (hPR.trans hNewR)
  have hNew₀ : 0 < Y₀ := zero_lt_one.trans_le hNew₁
  have hNew : Y₀ ≤ K*Y := by
    change R*L/P ≤ _
    apply (div_le_iff₀ hP₀).2
    refine (mul_le_mul_of_nonneg_left hSwap hR₀.le).trans_eq ?_
    field_simp <;> ring
  have hK₀ := zero_le_one.trans hK
  have hRatio : Y₀/min Y₀ U ≤ K*(Y/min Y U) := by
    rw [div_min_eq_max_one_div hNew₀ hU₀,div_min_eq_max_one_div hY₀ hU₀]
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le hK (le_max_left _ _)
    · calc
        _ ≤ (K*Y)/U := div_le_div_of_nonneg_right hNew hU₀.le
        _ = K*(Y/U) := mul_div_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hK₀
  have hOld := interval_swap_normalization hP hPR hY hL₀ hK ha ha₂ hb hab hY' hSwap
  dsimp only at hOld
  rw [max_eq_right hPL,← sqrt_eq_rpow] at hOld
  refine ⟨le_min hNew₁ hU₁,?_⟩
  change L*sqrt (Y₀/min Y₀ U) ≤ K*sqrt K*R
  calc
    _ ≤ L*sqrt (K*(Y/min Y U)) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hRatio) hL₀.le
    _ = (L*sqrt (Y/min Y U))*sqrt K := by rw [sqrt_mul hK₀]; ring
    _ ≤ (K*R)*sqrt K := mul_le_mul_of_nonneg_right hOld (sqrt_nonneg _)
    _ = _ := by ring
end H1Spectrum
end
/- H1S1HighSwapBudget -/
section
open Real
namespace H1Spectrum
theorem interval_high_swap_budget_le {P R Y L a b K A E F η : ℝ}
    (hP : 1 ≤ P) (hPR : P ≤ R) (hY : R ≤ Y) (hPL : P ≤ L) (hK : 1 ≤ K)
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) (hb : b ≤ 2) (hab : (3-a)*b ≤ 4-a)
    (hY' : Y ≤ P*(R/P)^b) (hSwap : L ≤ K*(P*Y/R))
    (hA : 0 ≤ A) (hη : 0 ≤ η) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hE' : E ≤ A*(L*P)*(L*P)^η) (hF' : F ≤ A*(L*P)*(L*P)^η) :
    let Y₀ := R*L/P
    let Z := min Y₀ (P*(L/P)^a)
    let M := K*sqrt K
    (1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) ≤
      M*(1+A*M^η)*(R*P)*(R*P)^η*(1+log (K*Y))^2 := by
  let Y₀ := R*L/P
  let Z := min Y₀ (P*(L/P)^a)
  let M := K*sqrt K
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hL₀ := hP₀.trans_le hPL
  have hY₀ := hR₀.trans_le hY
  have hY₀' : 0 < Y₀ := div_pos (mul_pos hR₀ hL₀) hP₀
  have hKY : Y₀ ≤ K*Y := by
    change R*L/P ≤ _
    apply (div_le_iff₀ hP₀).2
    refine (mul_le_mul_of_nonneg_left hSwap hR₀.le).trans_eq ?_
    field_simp <;> ring
  obtain ⟨hZ,hScale⟩ := interval_high_swap_reference_scale_le hP hPR hY hPL hK ha ha₂ hb hab hY' hSwap
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have hZY : Z ≤ Y₀ := min_le_left _ _
  have hRat : 0 ≤ Y₀/Z := div_nonneg hY₀'.le hZ₀.le
  have hS : 1 ≤ sqrt (Y₀/Z) := by rw [← sqrt_one]; exact sqrt_le_sqrt ((one_le_div hZ₀).2 hZY)
  have hL : L ≤ M*R := (le_mul_of_one_le_right hL₀.le hS).trans hScale
  have hLP : L*P ≤ M*(R*P) := (mul_le_mul_of_nonneg_right hL hP₀.le).trans_eq (by ring)
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans hK) (sqrt_nonneg _)
  have hPow : (L*P)^η ≤ M^η*(R*P)^η :=
    (rpow_le_rpow (mul_nonneg hL₀.le hP₀.le) hLP hη).trans_eq (mul_rpow hM (by positivity))
  let B := A*(L*P)*(L*P)^η
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hRoot : sqrt ((Y₀/Z)*E*F) ≤ sqrt (Y₀/Z)*B := by
    rw [mul_assoc,sqrt_mul hRat]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    have hh : E*F ≤ B^2 := (mul_le_mul hE' hF' hF hB).trans_eq (pow_two B).symm
    exact (sqrt_le_sqrt hh).trans_eq (sqrt_sq hB)
  have hExc : sqrt ((Y₀/Z)*E*F) ≤ A*M^η*(M*(R*P))*(R*P)^η := by
    have hMul : sqrt (Y₀/Z)*(L*P) ≤ M*(R*P) := by
      have h := mul_le_mul_of_nonneg_right hScale hP₀.le
      calc
        _ = (L*sqrt (Y₀/Z))*P := by ring
        _ ≤ _ := h.trans_eq (by dsimp only [M]; ring)
    calc
      _ ≤ sqrt (Y₀/Z)*B := hRoot
      _ = A*(sqrt (Y₀/Z)*(L*P))*(L*P)^η := by dsimp only [B]; ring
      _ ≤ A*(M*(R*P))*(M^η*(R*P)^η) := mul_le_mul
        (mul_le_mul_of_nonneg_left hMul hA) hPow (rpow_nonneg (by positivity) _) (by positivity)
      _ = _ := by ring
  have hRP : 1 ≤ R*P := one_le_mul_of_one_le_of_one_le (hP.trans hPR) hP
  have hCombined : L*P+sqrt ((Y₀/Z)*E*F) ≤ M*(1+A*M^η)*(R*P)*(R*P)^η := by
    calc
      _ ≤ M*(R*P)+A*M^η*(M*(R*P))*(R*P)^η := add_le_add hLP hExc
      _ ≤ (M*(R*P))*(R*P)^η+A*M^η*(M*(R*P))*(R*P)^η :=
        add_le_add (le_mul_of_one_le_right (by positivity) (one_le_rpow hRP hη)) le_rfl
      _ = _ := by ring
  have hLOG : (1+log Y₀)^2 ≤ (1+log (K*Y))^2 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg (hZ.trans hZY)))
      (add_le_add le_rfl (log_le_log hY₀' hKY)) 2
  change (1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*F)) ≤ _
  exact (mul_le_mul hLOG hCombined (add_nonneg (mul_nonneg hL₀.le hP₀.le) (sqrt_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
end H1Spectrum
end
/- H1S1HighSwapApplied -/
section
open Finset Real Set
open H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
section
theorem geometric_switchedIntervalGram_high_of_previous (hEst : TranslatedHighGram) {η A₀ D α β : ℝ}
    (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hD : 1 ≤ D)
    (hα : 1 ≤ α) (hα₂ : α ≤ 2) (hβ : β ≤ 2) (hαβ : (3-α)*β ≤ 4-α) :
    ∃ C ≥ 0, ∀ {P R L Y : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hPL : P ≤ L)
      (hR : 16 ≤ R) (hRY : R ≤ Y) (hY : Y ≤ P*(R/P)^β) (hL : L ≤ D*(P*Y/R)),
      let Y₀ := R*L/P
      let Z := min Y₀ (P*(L/P)^α)
      ∀ (hZ : 1 ≤ Z) (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val)
      (hQ : ∀ q : Q, (q.val:ℝ) ∈ Set.Icc L (2*L)) (hCard : (Q.card:ℝ) ≤ 2*L) (hQ₂ : ∀ q : Q, 2 ≤ q.val)
      (A : ℤ) (I : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P)
      (hME : ∀ i ∈ range I, geometricIntervalMass Q hq A (i+1) Z (zero_lt_one.trans_le hZ) ≤ A₀*(L*P)*(L*P)^η)
      (K : ℕ) (hK : intervalGramModulusLimit (1/4096) 64 P Y₀ ≤ K),
      let f := fun u => ((swappedSliceReference.dilate (zero_lt_one.trans_le ((hP.trans hPR).trans hRY))).toFun u:ℂ)
      ‖switchedIntervalGram Q K R swapLevelCutoff A A I I f f‖ ≤ C*(R*P)*(R*P)^(3*η) := by
  obtain ⟨C,hC,hHigh⟩ := (geometric_switchedIntervalGram_high_le (hEst := hEst)) hη
  let T := (1+(η/2)⁻¹)*D^(η/2)
  let M := D*sqrt D
  let J := M*(1+A₀*M^η)
  have hJ : 0 ≤ J := by dsimp only [J,M]; positivity
  refine ⟨C*(J*T^2+2^η),by positivity,?_⟩
  intro P R L Y hP hPR hPL hR hRY hY hL
  dsimp only
  intro hZ Q hq hQ _hCard hQ₂ A I hA hI hAu hME K hK
  let Y₀ := R*L/P
  let Z := min Y₀ (P*(L/P)^α)
  let E := A₀*(L*P)*(L*P)^η
  let S := R*P
  have hP₀ := zero_lt_one.trans_le hP
  have hR₁ := hP.trans hPR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hL₀ := hP₀.trans_le hPL
  have hY₁ := hR₁.trans hRY
  have hYp := zero_lt_one.trans_le hY₁
  have hSY : Y ≤ S^2 := by
    have hRP : 1 ≤ R/P := (one_le_div hP₀).2 hPR
    have hYcap : Y ≤ P*(R/P)^2 :=
      (hY.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hRP hβ) hP₀.le)).trans_eq (by rw [rpow_two])
    have hPY : P*Y ≤ R^2 := (mul_le_mul_of_nonneg_left hYcap hP₀.le).trans_eq (by field_simp <;> ring)
    exact (le_mul_of_one_le_left hYp.le hP).trans (hPY.trans
      (pow_le_pow_left₀ hR₀.le (le_mul_of_one_le_right hR₀.le hP) 2))
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hR₁ hP
  have hS₀ := zero_le_one.trans hS
  have hLog : (1+log (D*Y))^2 ≤ (T*S^η)^2 := by
    have hε : 0 < η/2 := half_pos hη
    have hDY : 1 ≤ D*Y := one_le_mul_of_one_le_of_one_le hD hY₁
    have h := half_power_of_quadratic_bound (zero_le_one.trans hDY) (zero_le_one.trans hD) hS₀ hη.le
      (mul_le_mul_of_nonneg_left hSY (zero_le_one.trans hD))
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hDY)) _ 2
    exact (one_add_log_le_power hε hDY).trans
      ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [T]; ring))
  have hE : 0 ≤ E := mul_nonneg (mul_nonneg hA₀ (mul_nonneg hL₀.le hP₀.le)) (rpow_nonneg (by positivity) _)
  have hZ' : Z ≤ Y₀ := min_le_left _ _
  have hNormalized := hHigh hP hPR hPL hR hY₁
    hZ hZ' hE Q hq hQ hQ₂ A I hA hI hAu hME K hK
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hMain := interval_high_swap_budget_le hP hPR hRY hPL hD hα hα₂ hβ hαβ hY hL
    hA₀ hη.le hE hE (show E ≤ A₀*(L*P)*(L*P)^η from le_rfl) (show E ≤ A₀*(L*P)*(L*P)^η from le_rfl)
  change (1+log Y₀)^2*(L*P+sqrt ((Y₀/Z)*E*E)) ≤ J*S*S^η*(1+log (D*Y))^2 at hMain
  have hRoot : sqrt ((Y₀/Z)*E*E) = sqrt (Y₀/Z)*E := by
    rw [mul_assoc, ← sq E, sqrt_mul (by positivity : 0 ≤ Y₀/Z), sqrt_sq hE]
  rw [hRoot] at hMain
  have hPow : S^η*(S^η)^2 = S^(3*η) := by
    rw [← rpow_mul_natCast hS₀,← rpow_add (zero_lt_one.trans_le hS)]
    congr 1
    push_cast
    ring
  have hMain' : (1+log Y₀)^2*(L*P+sqrt (Y₀/Z)*E) ≤ (J*T^2)*S*S^(3*η) := calc
    _ ≤ _ := hMain
    _ ≤ J*S*S^η*(T*S^η)^2 := mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = (J*T^2)*S*(S^η*(S^η)^2) := by ring
    _ = _ := by rw [hPow]
  have hPT : P ≤ S := le_mul_of_one_le_left hP₀.le hR₁
  have hTail : P^2*(2*P)^η ≤ 2^η*S*S^(3*η) := calc
    _ ≤ S*((2:ℝ)^η*S^η) := by
      have hPP : P^2 ≤ S := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hPR hP₀.le
      have hEP := rpow_le_rpow (show 0 ≤ 2*P by positivity) (mul_le_mul_of_nonneg_left hPT (by norm_num : (0:ℝ) ≤ 2)) hη.le
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hS₀] at hEP
      exact mul_le_mul hPP hEP (rpow_nonneg (by positivity) _) hS₀
    _ = 2^η*S*S^η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hS (by linarith only [hη])) (by positivity)
  refine hNormalized.trans ((mul_le_mul_of_nonneg_left (add_le_add hMain' hTail) hC).trans_eq ?_)
  ring
end
end
end H1.ShortC2
end
/- H1S1SwapLowLevels -/
section
open Finset Real
namespace H1.ShortC2
noncomputable section
theorem norm_swapped_low_level_orbital_sum_le {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 < η)
    (v w : ℝ → ℝ) (hv : Continuous v) (hw : Continuous w)
    (hvs : ∀ u ∉ Set.Icc a b, v u = 0) (hws : ∀ u ∉ Set.Icc a b, w u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hvW : ∀ u, |v u| ≤ W) (hwW : ∀ u, |w u| ≤ W)
    (hvL : ∀ x y, |v x-v y| ≤ W*|x-y|) (hwL : ∀ x y, |w x-w y| ≤ W*|x-y|) :
    ∃ C ≥ 1, ∃ Z ≥ 0, ∀ {P R Y : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hY : 0 < Y)
      (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ P) (K₀ : ℕ)
      (A B : ℤ) (I J : ℕ) (hA : P ≤ (A:ℝ)) (hB : P ≤ (B:ℝ))
      (hI : (I:ℝ) ≤ 2*P) (hJ : (J:ℝ) ≤ 2*P)
      (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P) (hBu : ∀ j ∈ range J, ((B+(j:ℤ)):ℝ) ≤ 2*P)
      (γ : ℝ → ℝ) (hγ : ∀ u, |γ u| ≤ 1) (hγs : ∀ u ∉ Set.Icc (1/2:ℝ) 2, γ u = 0),
      let K := ⌊2*R*P⌋₊
      let O := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/sqrt Y:ℝ):ℂ))
        (fun u => ((w (Y*u)/sqrt Y:ℝ):ℂ))
      ‖∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K₀).filter (fun c => q ∣ c),
        (γ ((c:ℝ)/(R*q)):ℂ)*((c:ℝ)⁻¹ • weightedKloostermanRectangle c A B I J (O c))‖ ≤
        C*(K:ℝ)^η*(W*W*sqrt I*sqrt J*P*(1+log P)+
          Z*(8*I*J*(1+log K)+16*C*((K^2+1:ℕ):ℝ)^η*K*(1+log K)^2)) := by
  obtain ⟨C,hC,hSplit⟩ := interval_kloosterman_level_sum_split ha hab hη
  obtain ⟨Z,hZ,hVar⟩ := actualOrbital_variation_large_modulus ha hab v w hv hw hvs hws hW hvW hwW hvL hwL
  refine ⟨C,hC,Z,hZ,?_⟩
  intro P R Y hP hPR hY Q hQ K₀ A B I J hA hB hI hJ hAu hBu γ hγ hγs
  dsimp only
  let K := ⌊2*R*P⌋₊
  let O := sameCuspIntervalOrbitalWeight A B I J (fun u => ((v (Y*u)/sqrt Y:ℝ):ℂ))
    (fun u => ((w (Y*u)/sqrt Y:ℝ):ℂ))
  have hP₀ := zero_lt_one.trans_le hP
  have hR₀ := hP₀.trans_le hPR
  have hK : 1 ≤ K := Nat.le_floor (by
    simpa only [Nat.cast_one] using one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) (hP.trans hPR)) hP)
  have hFreq {U : ℤ} {L : ℕ} (hU : P ≤ (U:ℝ)) (hU' : ∀ i ∈ range L, ((U+(i:ℤ)):ℝ) ≤ 2*P)
      (i : ℕ) (hi : i ∈ range L) : ((U+(i:ℤ)).natAbs:ℝ)/P ∈ Set.Icc (1:ℝ) 2 := by
    have h₁ : P ≤ ((U+(i:ℤ)):ℝ) := by
      simp only [Int.cast_natCast]
      exact hU.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hz : 0 ≤ U+(i:ℤ) := by exact_mod_cast hP₀.le.trans h₁
    rw [show ((U+(i:ℤ)).natAbs:ℝ) = ((U+(i:ℤ)):ℝ) by
      simpa only [Int.cast_natCast,Int.cast_add] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natAbs_of_nonneg hz)]
    exact ⟨(one_le_div hP₀).2 h₁,(div_le_iff₀ hP₀).2 (hU' i hi)⟩
  have hVariation (c : ℕ) (_hc : c ∈ Finset.Icc 2 K) (hcP : ⌊P⌋₊ < c) :
      (∑ i ∈ range I, ∑ j ∈ range J, ‖intervalMixedDifference (O c) i j‖) ≤ Z :=
    hVar hP₀ hY (lt_of_not_ge (fun h => (not_le_of_gt hcP) (Nat.le_floor h))).le A B I J hA hB hI hJ hAu hBu
  let f (c : ℕ) := (c:ℝ)⁻¹ • weightedKloostermanRectangle c A B I J (O c)
  let M (q c : ℕ) := (γ ((c:ℝ)/(R*q)):ℂ)*f c
  have hCut (q : ℕ) (hq : q ∈ Q) (c : ℕ) (hc : K < c) : M q c = 0 := by
    have hq₀ : (0:ℝ) < q := Nat.cast_pos.2 (hQ q hq).1
    have h : 2*R*P < (c:ℝ) := lt_of_not_ge (fun hh => (not_le_of_gt hc) (Nat.le_floor hh))
    have hp : 2 < (c:ℝ)/(R*q) := (lt_div_iff₀ (mul_pos hR₀ hq₀)).2 (by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hQ q hq).2 (by positivity)).trans_lt h)
    simp only [M,hγs _ (fun hz => hp.not_ge hz.2),Complex.ofReal_zero,zero_mul]
  change ‖∑ q ∈ Q,∑ c ∈ (Finset.Icc 1 K₀).filter (fun c => q ∣ c), M q c‖ ≤ _
  calc
    _ ≤ ∑ q ∈ Q,∑ c ∈ (Finset.Icc 1 K₀).filter (fun c => q ∣ c), ‖M q c‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ q ∈ Q,∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        ‖weightedKloostermanRectangle c A B I J (O c)‖/(c:ℝ) := by
      apply sum_le_sum
      intro q hq
      let S := (Finset.Icc 1 K₀).filter (fun c => q ∣ c)
      let T := (Finset.Icc 1 K).filter (fun c => q ∣ c)
      change (∑ c ∈ S, ‖M q c‖) ≤ ∑ c ∈ T, ‖weightedKloostermanRectangle c A B I J (O c)‖/(c:ℝ)
      have he : (∑ c ∈ S, ‖M q c‖) = ∑ c ∈ S.filter (fun c => c ≤ K), ‖M q c‖ := by
        conv_rhs => rw [sum_filter]
        exact sum_congr rfl (fun c _ => by
          split_ifs with h
          · rfl
          · rw [hCut q hq c (lt_of_not_ge h),norm_zero])
      have hLe (c : ℕ) : ‖M q c‖ ≤ ‖weightedKloostermanRectangle c A B I J (O c)‖/(c:ℝ) := by
        calc
          _ ≤ ‖f c‖ := by
            rw [show M q c = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
            exact mul_le_of_le_one_left (norm_nonneg _) (hγ _)
          _ = _ := by
            rw [show f c = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),div_eq_inv_mul]
      rw [he]
      refine (sum_le_sum (fun c _ => hLe c)).trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      intro c hc
      obtain ⟨hc,hcK⟩ := mem_filter.1 hc
      obtain ⟨hc,d⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hc).1,hcK⟩,d⟩
    _ ≤ _ := hSplit hP hY hK Q A B I J hI hJ (hFreq hA hAu) (hFreq hB hBu)
      v w hv hw hvs hws hW hW hZ hvW hwW hVariation
end
end H1.ShortC2
end
/- H1S1LowSwapBudget -/
section
open Finset Real Set
open scoped Topology
namespace H1.ShortC2
noncomputable section
theorem compact_radial_bounds {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    {a b : ℝ} (hs : ∀ u ∉ Set.Icc a b, φ u = 0) :
    ∃ V ≥ 0, (∀ u, |φ u| ≤ V) ∧ (∀ u v, |φ u-φ v| ≤ V*|u-v|) := by
  obtain ⟨A,hA⟩ := (isCompact_Icc.image hφ.continuous.norm).bddAbove
  obtain ⟨B,hB⟩ := (isCompact_Icc.image hφ.continuous_deriv_one.norm).bddAbove
  let V := max 0 (max A B)
  have hV : 0 ≤ V := le_max_left _ _
  refine ⟨V,hV,?_,?_⟩
  · intro u
    by_cases hu : u ∈ Set.Icc a b
    · simpa only [Real.norm_eq_abs] using (hA (mem_image_of_mem _ hu)).trans
        ((le_max_left A B).trans (le_max_right 0 _))
    · rw [hs _ hu,abs_zero]
      exact hV
  · intro u v
    have hD (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) : ‖deriv φ x‖ ≤ V := by
      by_cases hx : x ∈ Set.Icc a b
      · exact (hB (mem_image_of_mem _ hx)).trans ((le_max_right A B).trans (le_max_right 0 _))
      · have he : φ =ᶠ[𝓝 x] fun _ => 0 :=
          Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) hs
        rw [he.deriv_eq,deriv_const,norm_zero]
        exact hV
    simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hφ.differentiable (by simp) x) hD (mem_univ v) (mem_univ u)
theorem low_swap_budget_le {η P R I V C Z : ℝ} {K : ℕ}
    (hη : 0 < η) (hP : 1 ≤ P) (hPR : P ≤ R) (hI₀ : 0 ≤ I) (hI : I ≤ 2*P)
    (hK : 1 ≤ K) (hK' : (K:ℝ) ≤ 2*(R*P)) (hC : 0 ≤ C) (hZ : 0 ≤ Z) :
    let L := 1+η⁻¹
    C*(K:ℝ)^η*(V*V*sqrt I*sqrt I*P*(1+log P)+
      Z*(8*I*I*(1+log K)+16*C*((K^2+1:ℕ):ℝ)^η*K*(1+log K)^2)) ≤
      C*(2*V^2*L+Z*(32*L+32*C*2^η*L^2))*2^(5*η)*(R*P)*(R*P)^(5*η) := by
  let S := R*P
  let L := 1+η⁻¹
  let U := (2*S)^η
  have hR := hP.trans hPR
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hR hP
  have hS₀ := zero_le_one.trans hS
  have hT : 1 ≤ 2*S := by linarith only [hS]
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hU : 1 ≤ U := one_le_rpow hT hη.le
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hK₀ := zero_le_one.trans hK₁
  have hKU : (K:ℝ)^η ≤ U := rpow_le_rpow hK₀ hK' hη.le
  have hKpow : (((K^2+1:ℕ):ℝ))^η ≤ (2:ℝ)^η*U^2 := by
    have h₁ : (K:ℝ)^2+1 ≤ 2*(K:ℝ)^2 := by
      have hh := pow_le_pow_left₀ zero_le_one hK₁ 2
      nlinarith only [hh]
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    calc
      _ ≤ (2*(K:ℝ)^2)^η := rpow_le_rpow (by positivity) h₁ hη.le
      _ = (2:ℝ)^η*((K:ℝ)^η)^2 := by
        rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),← rpow_natCast_mul hK₀,← rpow_mul_natCast hK₀]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg hK₀ _) hKU 2) (by positivity)
  have hPU : P^η ≤ U := rpow_le_rpow (zero_le_one.trans hP)
    ((le_mul_of_one_le_left (zero_le_one.trans hP) hR).trans (by linarith only [hS])) hη.le
  have hLP : 1+log P ≤ L*U := (one_add_log_le_power hη hP).trans (mul_le_mul_of_nonneg_left hPU hL)
  have hLK : 1+log K ≤ L*U := (one_add_log_le_power hη hK₁).trans (mul_le_mul_of_nonneg_left hKU hL)
  have hLp : 0 ≤ 1+log P := add_nonneg zero_le_one (log_nonneg hP)
  have hLk : 0 ≤ 1+log K := add_nonneg zero_le_one (log_nonneg hK₁)
  have hIP : I*P ≤ 2*S := calc
    _ ≤ (2*P)*P := mul_le_mul_of_nonneg_right hI (zero_le_one.trans hP)
    _ = 2*(P*P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPR (zero_le_one.trans hP)) (by norm_num)
  have hII : I*I ≤ 4*S := calc
    _ ≤ I*(2*P) := mul_le_mul_of_nonneg_left hI hI₀
    _ = 2*(I*P) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hIP (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  let D₁ := 2*V^2*L
  let D₂ := 32*L
  let D₃ := 32*C*2^η*L^2
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hD₂ : 0 ≤ D₂ := mul_nonneg (by norm_num) hL
  have hD₃ : 0 ≤ D₃ := by dsimp only [D₃]; positivity
  have h₁ : V*V*sqrt I*sqrt I*P*(1+log P) ≤ D₁*S*U := by
    rw [show V*V*sqrt I*sqrt I*P = V^2*(I*P) by
      calc
        _ = V^2*(sqrt I*sqrt I)*P := by ring
        _ = _ := by rw [mul_self_sqrt hI₀]; ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hIP (sq_nonneg _)) hLP hLp
      (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hS₀))).trans_eq ?_
    dsimp only [D₁]
    ring
  have h₂ : 8*I*I*(1+log K) ≤ D₂*S*U := by
    rw [show 8*I*I = 8*(I*I) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hII (by norm_num : (0:ℝ) ≤ 8)) hLK hLk
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hS₀))).trans_eq ?_
    dsimp only [D₂]
    ring
  have h₃ : 16*C*((K^2+1:ℕ):ℝ)^η*K*(1+log K)^2 ≤ D₃*S*U^4 := by
    have hC' : 0 ≤ 16*C := by positivity
    have hL' := pow_le_pow_left₀ hLk hLK 2
    have hC₂ : 0 ≤ 16*C*((2:ℝ)^η*U^2) := by positivity
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hKpow hC') hK' hK₀ hC₂)
      hL' (sq_nonneg _) (mul_nonneg hC₂ (by positivity))).trans_eq ?_
    dsimp only [D₃]
    ring
  have hU₂ : U^2 ≤ U^5 := pow_le_pow_right₀ hU (by decide)
  have hU₅ : U^5 = 2^(5*η)*S^(5*η) := by
    dsimp only [U]
    rw [← rpow_mul_natCast (by positivity),show η*((5:ℕ):ℝ) = 5*η by norm_num; ring]
    exact mul_rpow (by norm_num) hS₀
  have hsum : 0 ≤ D₁*S*U+Z*(D₂*S*U+D₃*S*U^4) := by positivity
  dsimp only
  calc
    _ ≤ C*U*(D₁*S*U+Z*(D₂*S*U+D₃*S*U^4)) := by
      have h := add_le_add h₁ (mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hZ)
      exact (mul_le_mul_of_nonneg_left h (mul_nonneg hC (rpow_nonneg hK₀ _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKU hC) hsum)
    _ = C*S*((D₁+Z*D₂)*U^2+Z*D₃*U^5) := by ring
    _ ≤ C*S*((D₁+Z*D₂)*U^5+Z*D₃*U^5) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hU₂ (add_nonneg hD₁ (mul_nonneg hZ hD₂))) le_rfl)
        (mul_nonneg hC hS₀)
    _ = _ := by rw [hU₅]; dsimp only [D₁,D₂,D₃,S,L]; ring
theorem norm_switchedIntervalGram_low_le {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε)
    (φ : RealRadialTest a) (hφs : ∀ u ∉ Set.Icc a b, φ.toFun u = 0) :
    ∃ C ≥ 0, ∀ {P R Y : ℝ} (hP : 1 ≤ P) (hPR : P ≤ R) (hY : 0 < Y)
      (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ P) (K : ℕ)
      (A : ℤ) (I : ℕ) (hA : P ≤ (A:ℝ)) (hI : (I:ℝ) ≤ 2*P) (hAu : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P),
      let f := fun u => ((φ.dilate hY).toFun u:ℂ)
      ‖switchedIntervalGram Q K R swapLevelCutoff A A I I f f‖ ≤ C*(R*P)*(R*P)^ε := by
  let η := ε/5
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨V,hV,hAbs,hLip⟩ := compact_radial_bounds φ.smooth hφs
  obtain ⟨D,hD,Z,hZ,hBound⟩ := norm_swapped_low_level_orbital_sum_le ha hab hη φ.toFun φ.toFun
    φ.smooth.continuous φ.smooth.continuous hφs hφs hV hAbs hAbs hLip hLip
  let L := 1+η⁻¹
  let C := D*(2*V^2*L+Z*(32*L+32*D*2^η*L^2))*2^(5*η)
  have hD₀ := zero_le_one.trans hD
  refine ⟨C,by dsimp only [C,L]; positivity,?_⟩
  intro P R Y hP hPR hY Q hQ K A I hA hI hAu
  let f := fun u => ((φ.dilate hY).toFun u:ℂ)
  have h := hBound hP hPR hY Q hQ K A A I I hA hA hI hI hAu hAu swapLevelCutoff
    (fun u => by rw [abs_of_nonneg (swapLevelCutoff_mem u).1]; exact (swapLevelCutoff_mem u).2)
    (fun _ h => swapLevelCutoff_zero h)
  let k := ⌊2*R*P⌋₊
  have hRP := one_le_mul_of_one_le_of_one_le (hP.trans hPR) hP
  have hk₀ : 1 ≤ k := Nat.le_floor (by simp only [Nat.cast_one,k]; nlinarith only [hRP])
  have hk : (k:ℝ) ≤ 2*(R*P) :=
    (Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans (hP.trans hPR)))
      (zero_le_one.trans hP))).trans_eq (by ring)
  have hEq : switchedIntervalGram Q K R swapLevelCutoff A A I I f f =
      ∑ q ∈ Q, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        (swapLevelCutoff ((c:ℝ)/(R*q)):ℂ)*((c:ℝ)⁻¹ •
          weightedKloostermanRectangle c A A I I (sameCuspIntervalOrbitalWeight A A I I f f c)) := by
    unfold switchedIntervalGram
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro c hc
    rw [intervalOrbitalRectangle_eq_weighted (mem_Icc.1 (mem_filter.1 hc).1).1]
  change ‖switchedIntervalGram Q K R swapLevelCutoff A A I I f f‖ ≤ _
  rw [hEq]
  have hScale := low_swap_budget_le hη hP hPR (Nat.cast_nonneg I) hI (V := V) hk₀ hk hD₀ hZ
  have he : 5*η = ε := by dsimp only [η]; ring
  exact h.trans (by simpa only [← he,C,L] using hScale)
end
end H1.ShortC2
end
/- H1S1IntervalMassBase -/
section
open Finset Real Set
open H1Spectrum
namespace H1.ShortC2
noncomputable section
theorem intervalExceptionalMassBound_mono {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (A : ℤ) (I : ℕ)
    {Y E F : ℝ} (hY : 0 < Y) (hEF : E ≤ F) :
    intervalExceptionalMassBound ha φ Q hq A I Y hY E →
      intervalExceptionalMassBound ha φ Q hq A I Y hY F := by
  intro h g hg hgs
  exact (h g hg hgs).trans hEF
section
theorem geometricIntervalMassBound_base (hEst : TranslatedHighGram) {η : ℝ} (hη : 0 < η) :
    ∃ C≥(0:ℝ),∀ {P R Y:ℝ},1≤P→P≤R→(hY:1≤Y)→Y≤R→
      ∀ (Q:Finset ℕ) (hq:∀ q:Q,0<q.val), (Q.card:ℝ)≤2*R→(∀ q∈Q,2≤q∧P≤(q:ℝ))→
      ∀ (A:ℤ)(I:ℕ), P≤(A:ℝ)→(I:ℝ)≤2*P→(∀ i∈range I,((A+(i:ℤ)):ℝ)≤2*P)→
      geometricIntervalMass Q hq A I Y (zero_lt_one.trans_le hY) ≤ C*(R*P)*(R*P)^η :=
  by
    obtain ⟨C,hC,h⟩ := hEst.base η hη
    refine ⟨C,hC,?_⟩
    intro P R Y hP hPR hY hYR Q hq hCard hQ A I hA hI hAu
    have hAu' (i : ℕ) (hi : i ∈ range I) : (A:ℝ)+i ≤ 2*P := by
      simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi
    have hh := h P R Y Q A I hP hPR hY hYR hCard hQ hA hI hAu'
    have he := geometricIntervalMass_eq (zero_lt_one.trans_le hP) (zero_lt_one.trans_le hY) Q hq A I
      (interval_box_abs (zero_lt_one.trans_le hP) hA hAu)
    exact (le_of_eq he.symm).trans hh
end
end
end H1.ShortC2
end
/- H1S1ComplementaryGramCutoff -/
section
open Finset Real Set
open H1Spectrum
namespace H1.ShortC2
noncomputable section
theorem intervalGramModulusLimit_mono_dilation {a b P Y Y' : ℝ} (ha : 0 < a) (hP : 0 ≤ P)
    (hY : Y ≤ Y') : intervalGramModulusLimit a b P Y ≤ intervalGramModulusLimit a b P Y' :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hP) (by positivity))
private theorem signed_dilated_orbital_zero {a b P Y : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hP : 0 < P) (hY : 0 < Y)
    (φ ψ : RealRadialTest a) (hφ : ∀ u ∉ Set.Icc a b, φ.toFun u = 0)
    (hψ : ∀ u ∉ Set.Icc a b, ψ.toFun u = 0)
    {m n : ℤ} (hm : (m.natAbs:ℝ) ∈ Set.Icc P (2*P)) (hn : (n.natAbs:ℝ) ∈ Set.Icc P (2*P))
    {c : ℕ} (hc : intervalGramModulusLimit a b P Y < c) :
    signedSameCuspOrbitalTerm m n (fun u => ((φ.dilate hY).toFun u:ℂ)) (fun u => ((ψ.dilate hY).toFun u:ℂ)) c = 0 := by
  let K := intervalGramModulusLimit a b P Y
  have hc₀ : 0 < c := Nat.zero_lt_of_lt hc
  have hm₀ : m ≠ 0 := Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le hm.1))
  have hn₀ : n ≠ 0 := Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le hn.1))
  have hmem {n : ℤ} (hn : (n.natAbs:ℝ) ∈ Set.Icc P (2*P)) (i : ℕ) (hi : i ∈ range 1) :
      ((n+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P) := by
    have he : i = 0 := by have := mem_range.1 hi; omega
    simpa only [he,Nat.cast_zero,add_zero] using hn
  have hne {n : ℤ} (hn : n ≠ 0) (i : ℕ) (hi : i ∈ range 1) : n+(i:ℤ) ≠ 0 := by
    have he : i = 0 := by have := mem_range.1 hi; omega
    simpa only [he,Nat.cast_zero,add_zero] using hn
  have h₀ := sameCusp_interval_pair_eq_diagonal_add_orbital hc₀ ha hab hP hY m n 1 1
    (hne hm₀) (hne hn₀) (hmem hm) (hmem hn) φ ψ hφ hψ (K := K) le_rfl
  have h₁ := sameCusp_interval_pair_eq_diagonal_add_orbital hc₀ ha hab hP hY m n 1 1
    (hne hm₀) (hne hn₀) (hmem hm) (hmem hn) φ ψ hφ hψ (K := c) hc.le
  have hempty : (Finset.Icc 1 K).filter (fun k => c ∣ k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro k hk
    obtain ⟨hk,hd⟩ := mem_filter.1 hk
    exact hc.not_ge ((Nat.le_of_dvd (mem_Icc.1 hk).1 hd).trans (mem_Icc.1 hk).2)
  have hsingle : (Finset.Icc 1 c).filter (fun k => c ∣ k) = {c} := by
    ext k
    simp only [mem_filter,Finset.mem_Icc,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk,hkc⟩,hd⟩
      exact hkc.antisymm (Nat.le_of_dvd hk hd)
    · rintro rfl
      exact ⟨⟨hc₀,le_rfl⟩,dvd_refl _⟩
  simp only [hempty,Finset.range_one,sum_singleton,Nat.cast_zero,add_zero,sum_empty] at h₀
  simp only [hsingle,Finset.range_one,sum_singleton,Nat.cast_zero,add_zero] at h₁
  exact add_left_cancel ((h₁.symm.trans h₀).trans (add_zero _).symm)
theorem switchedIntervalGram_widen_moduli {a b P Y : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hP : 0 < P) (hY : 0 < Y)
    (φ ψ : RealRadialTest a) (hφ : ∀ u ∉ Set.Icc a b, φ.toFun u = 0)
    (hψ : ∀ u ∉ Set.Icc a b, ψ.toFun u = 0)
    (Q : Finset ℕ) {K : ℕ} (hK : intervalGramModulusLimit a b P Y ≤ K)
    (R : ℝ) (γ : ℝ → ℝ) (A B : ℤ) (I J : ℕ)
    (hA : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P))
    (hB : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)) :
    let f := fun u => ((φ.dilate hY).toFun u:ℂ)
    let g := fun u => ((ψ.dilate hY).toFun u:ℂ)
    switchedIntervalGram Q (intervalGramModulusLimit a b P Y) R γ A B I J f g =
      switchedIntervalGram Q K R γ A B I J f g := by
  unfold switchedIntervalGram
  apply sum_congr rfl
  intro q _
  refine sum_subset (fun c hc => ?_) (fun c hc hnot => ?_)
  · obtain ⟨hc,hd⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hc).1,(mem_Icc.1 hc).2.trans hK⟩,hd⟩
  · obtain ⟨hc,hd⟩ := mem_filter.1 hc
    have hlt : intervalGramModulusLimit a b P Y < c :=
      lt_of_not_ge (fun h => hnot (mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hc).1,h⟩,hd⟩))
    have he : intervalOrbitalRectangle c A B I J
        (fun u => ((φ.dilate hY).toFun u:ℂ)) (fun u => ((ψ.dilate hY).toFun u:ℂ)) = 0 := by
      unfold intervalOrbitalRectangle
      exact sum_eq_zero (fun i hi => sum_eq_zero (fun j hj =>
        signed_dilated_orbital_zero ha hab hP hY φ ψ hφ hψ (hA i hi) (hB j hj) hlt))
    rw [he,mul_zero]
theorem switchedIntervalGram_prune_levels {R : ℝ} (hR : 0 < R)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 0 < q) (K : ℕ)
    (γ : ℝ → ℝ) (hγ : ∀ u ∉ Set.Icc (1/2:ℝ) 2, γ u = 0)
    (A B : ℤ) (I J : ℕ) (f g : ℝ → ℂ) :
    switchedIntervalGram Q K R γ A B I J f g =
      switchedIntervalGram (Q.filter (fun q : ℕ => (q:ℝ) ≤ 2*K/R)) K R γ A B I J f g := by
  unfold switchedIntervalGram
  symm
  refine sum_subset (filter_subset _ _) (fun q hq hnot => ?_)
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.2 (hQ q hq)
  have hq' : 2*(K:ℝ)/R < q := lt_of_not_ge (fun h => hnot (mem_filter.2 ⟨hq,h⟩))
  apply sum_eq_zero
  intro c hc
  have hcK : (c:ℝ) ≤ K := by exact_mod_cast (mem_Icc.1 (mem_filter.1 hc).1).2
  have hlt : (c:ℝ)/(R*q) < 1/2 := (div_lt_iff₀ (mul_pos hR hq₀)).2 (by
    have h := (div_lt_iff₀ hR).1 hq'
    linarith only [hcK,h,show (q:ℝ)*R = R*q by ring])
  simp only [hγ _ (fun h => hlt.not_ge h.1),Complex.ofReal_zero,zero_mul]
end
end H1.ShortC2
end
open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate
private theorem gram_range_positive_interval_data {P : ℝ} (hP : 0 < P) {A : ℤ} {I : ℕ}
    (hA : P ≤ (A:ℝ)) (hI : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P) :
    (∀ i ∈ range I, ((A:ℝ)+i) ∈ Set.Icc P (2*P)) ∧
    (∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)) ∧
    (∀ i ∈ range I, A+(i:ℤ) ≠ 0) := by
  have h (i : ℕ) (hi : i ∈ range I) : (A:ℝ)+i ∈ Set.Icc P (2*P) :=
    ⟨hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)),
      by simpa only [Int.cast_add,Int.cast_natCast] using hI i hi⟩
  have hPos (i : ℕ) (hi : i ∈ range I) : 0 < A+(i:ℤ) := by exact_mod_cast hP.trans_le (h i hi).1
  refine ⟨h,?_,fun i hi => (hPos i hi).ne'⟩
  intro i hi
  have he := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (hPos i hi).le)
  simp only [Int.cast_natCast,Int.cast_add] at he
  exact he.symm ▸ h i hi
/- H1S1SwapIteration -/
section
open Finset Real Set
open H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
def GeometricIntervalMassRange (α ε C : ℝ) : Prop :=
  ∀ {P R Y : ℝ}, 1 ≤ P → P ≤ R → (hY : 1 ≤ Y) → Y ≤ P*(R/P)^α →
    (Q : Finset ℕ) → (hq : ∀ q : Q, 0 < q.val) →
    ((Q.card:ℝ) ≤ 2*R) → (∀ q : Q, 2 ≤ q.val ∧ (q.val:ℝ) ∈ Set.Icc R (2*R)) →
    (A : ℤ) → (I : ℕ) → P ≤ (A:ℝ) → (I:ℝ) ≤ 2*P →
    (∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P) →
    geometricIntervalMass Q hq A I Y (zero_lt_one.trans_le hY) ≤ C*(R*P)*(R*P)^ε
private theorem physical_range_quadratic {P R Y β : ℝ} (hP : 0 < P) (hPR : P ≤ R)
    (hβ : β ≤ 2) (hY : Y ≤ P*(R/P)^β) : P*Y ≤ R^2 := by
  have hRP : 1 ≤ R/P := (one_le_div hP).2 hPR
  have he := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hRP hβ) hP.le
  refine (mul_le_mul_of_nonneg_left (hY.trans he) hP.le).trans_eq ?_
  rw [rpow_two]
  field_simp [hP.ne']
private theorem positive_interval_data {P : ℝ} (hP : 0 < P) {A : ℤ} {I : ℕ}
    (hA : P ≤ (A:ℝ)) (hI : ∀ i ∈ range I, ((A+(i:ℤ)):ℝ) ≤ 2*P) :
    (∀ i ∈ range I, ((A:ℝ)+i) ∈ Set.Icc P (2*P)) ∧
    (∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)) ∧
    (∀ i ∈ range I, A+(i:ℤ) ≠ 0) := by
  have h (i : ℕ) (hi : i ∈ range I) : (A:ℝ)+i ∈ Set.Icc P (2*P) :=
    ⟨hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg i)),
      by simpa only [Int.cast_add,Int.cast_natCast] using hI i hi⟩
  have hPos (i : ℕ) (hi : i ∈ range I) : 0 < A+(i:ℤ) := by exact_mod_cast hP.trans_le (h i hi).1
  refine ⟨h,?_,fun i hi => (hPos i hi).ne'⟩
  intro i hi
  have he := congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (hPos i hi).le)
  simp only [Int.cast_natCast,Int.cast_add] at he
  exact he.symm ▸ h i hi
section
theorem geometric_interval_mass_range_base (hEst : TranslatedHighGram) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, GeometricIntervalMassRange 1 ε C := by
  obtain ⟨C,hC,h⟩ := (geometricIntervalMassBound_base (hEst := hEst)) hε
  refine ⟨C,hC,?_⟩
  intro P R Y hP hPR hY hYR Q hq hCard hQ A I hA hI hAu
  have hYR' : Y ≤ R := hYR.trans_eq (by rw [rpow_one]; field_simp)
  exact h hP hPR hY hYR' Q hq hCard (fun q hq' => ⟨(hQ ⟨q,hq'⟩).1,hPR.trans (hQ ⟨q,hq'⟩).2.1⟩)
    A I hA hI (by simpa only [Int.cast_add,Int.cast_natCast] using hAu)
end
section
theorem geometric_interval_mass_range_step (hEst : TranslatedHighGram) {α β ε : ℝ} (hε : 0 < ε)
    (hα : 1 ≤ α) (hα₂ : α ≤ 2) (hβ₁ : 1 ≤ β) (hβ₂ : β ≤ 2) (hαβ : (3-α)*β ≤ 4-α)
    (hPrev : ∃ A ≥ 0, GeometricIntervalMassRange α (ε/4) A) :
    ∃ C ≥ 0, GeometricIntervalMassRange β ε C := by
  let η := ε/4
  have hη : 0 < η := div_pos hε (by norm_num)
  let a : ℝ := 1/4096
  let b : ℝ := 64
  let φ := swappedSliceReference
  have ha : 0 < a := by norm_num [a]
  have hab : a < b := by norm_num [a,b]
  have hφSmooth : ContDiff ℝ ∞ φ.toFun := swapAbelRatio_smooth
  obtain ⟨hφs,hφ,hφpos⟩ := swappedSliceReference_properties
  let d : ℝ := 4/3
  have hd : 1 ≤ d := by norm_num [d]
  let B := max 1 (2*sqrt (2*b/a)/a)
  let D := 2*B
  have hB : 1 ≤ B := le_max_left _ _
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  obtain ⟨A₀,hA₀,hOld⟩ := hPrev
  obtain ⟨C₀,hC₀,hBase⟩ := (geometricIntervalMassBound_base (hEst := hEst)) hε
  obtain ⟨C₁,hC₁,hGram⟩ := geometricIntervalMassBound_of_switched_gram ha hab φ hφs hφ hφpos
  obtain ⟨C₂,hC₂,hLow⟩ := norm_switchedIntervalGram_low_le ha hab.le hη φ hφs
  obtain ⟨C₃,hC₃,hHigh⟩ := (geometric_switchedIntervalGram_high_of_previous (hEst := hEst)) hη hA₀ hD hα hα₂ hβ₂ hαβ
  let J := (1+((η/2)*log 2)⁻¹)*B^(η/2)
  have hJ : 0 ≤ J := by
    dsimp only [J]
    have h : 0 < log 2 := log_pos (by norm_num)
    positivity
  let C := (C₀*(16:ℝ)*(16:ℝ)^ε)+C₁*(2+C₂+J*C₃)*d*d^ε
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hCbase : C₀*(16:ℝ)*(16:ℝ)^ε ≤ C := le_add_of_nonneg_right (by positivity)
  have hCmain : C₁*(2+C₂+J*C₃)*d*d^ε ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C,hC,?_⟩
  intro P R Y hP hPR hY hRange Q hq hCard hQ A I hA hI hAu
  let R' := d*R
  let S := R'*P
  have hPp := zero_lt_one.trans_le hP
  have hR₁ := hP.trans hPR
  have hRp := zero_lt_one.trans_le hR₁
  have hRR' : R ≤ R' := le_mul_of_one_le_left hRp.le hd
  have hPR' := hPR.trans hRR'
  have hR'₀ := hRp.trans_le hRR'
  have hY₀ := zero_lt_one.trans_le hY
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (hR₁.trans hRR') hP
  have hS₀ := zero_le_one.trans hS
  obtain ⟨hIS,hAbs,hne⟩ := gram_range_positive_interval_data hPp hA hAu
  have hPrevRange : Y ≤ P*(R'/P)^β :=
    hRange.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hRR' hPp.le) (zero_le_one.trans hβ₁)) hPp.le)
  have hYQuad := physical_range_quadratic hPp hPR' hβ₂ hPrevRange
  by_cases hLarge : 16 ≤ R' ∧ R' ≤ Y
  · let K := intervalGramModulusLimit a b P Y
    have hK : 1 ≤ K := intervalGramModulusLimit_pos ha (by norm_num [a]) hab.le hP hY
    have hK' : (K:ℝ) ≤ B*(P*Y) := (Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hKBound : (K:ℝ) ≤ B*S^2 := hK'.trans (mul_le_mul_of_nonneg_left
      (hYQuad.trans (pow_le_pow_left₀ hR'₀.le (le_mul_of_one_le_right hR'₀.le hP) 2)) (zero_le_one.trans hB))
    have hCount : ((Nat.log 2 K:ℕ):ℝ)+1 ≤ J*S^η := by
      have h := half_power_of_quadratic_bound (Nat.cast_nonneg K) (zero_le_one.trans hB) hS₀ hη.le hKBound
      exact (binary_box_count_le_power (half_pos hη) hK).trans
        ((mul_le_mul_of_nonneg_left h (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity)).trans_eq
          (by simp only [J,mul_assoc]))
    let f := fun u => ((φ.dilate hY₀).toFun u:ℂ)
    let T := (Finset.Icc 1 K).filter (fun q : ℕ => (q:ℝ) ≤ 2*K/R')
    let T₀ := T.filter (fun q : ℕ => (q:ℝ) ≤ P)
    let box (j : ℕ) := complementaryLevelBox P j T
    let G (U : Finset ℕ) (k : ℕ) := switchedIntervalGram U k R' swapLevelCutoff A A I I f f
    have hT (q : ℕ) (hq' : q ∈ T) : 0 < q ∧ q ≤ K ∧ (q:ℝ) ≤ 2*(K:ℝ)/R' := by
      obtain ⟨hk,hq'⟩ := mem_filter.1 hq'
      exact ⟨(mem_Icc.1 hk).1,(mem_Icc.1 hk).2,hq'⟩
    have hEq : G (Finset.Icc 1 K) K = G T₀ K + ∑ j ∈ range (Nat.log 2 K+1),G (box j) K := by
      unfold G
      rw [switchedIntervalGram_prune_levels hR'₀ _ (fun _ h => (mem_Icc.1 h).1) K _
        (fun _ h => swapLevelCutoff_zero h)]
      unfold switchedIntervalGram
      exact sum_split_complementary_dyadic hP T (fun q h => (hT q h).2.1) _
    have hLow' : ‖G T₀ K‖ ≤ C₂*S*S^η := by
      exact hLow hP hPR' hY₀ T₀ (fun q h => ⟨(hT q (mem_filter.1 h).1).1,(mem_filter.1 h).2⟩) K A I hA hI hAu
    have hBox (j : ℕ) : ‖G (box j) K‖ ≤ C₃*S*S^(3*η) := by
      classical
      rcases (box j).eq_empty_or_nonempty with hEmpty | ⟨q,hqj⟩
      · rw [hEmpty]
        simp only [G,switchedIntervalGram,sum_empty,norm_zero]
        positivity
      let L := P*(2:ℝ)^j
      have hPL : P ≤ L := le_mul_of_one_le_right hPp.le (one_le_pow₀ (by norm_num))
      have hL₀ := hPp.trans_le hPL
      have hL : L ≤ D*(P*Y/R') := by
        have h₀ := (mem_filter.1 hqj).2.1.le.trans ((hT q (mem_filter.1 hqj).1).2.2)
        have h₁ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK' (by norm_num : (0:ℝ) ≤ 2)) hR'₀.le
        exact h₀.trans (h₁.trans_eq (by dsimp only [D]; ring))
      let Y' := R'*L/P
      let Z := min Y' (P*(L/P)^α)
      have hZ : 1 ≤ Z := (H1Spectrum.interval_high_swap_reference_scale_le hP hPR' hLarge.2 hPL hD
        hα hα₂ hβ₂ hαβ hPrevRange hL).1
      have hZ₀ := zero_lt_one.trans_le hZ
      let U := box j
      have hU (q : U) : L < (q.val:ℝ) ∧ (q.val:ℝ) ≤ 2*L := (mem_filter.1 q.property).2
      have hU₂ (q : U) : 2 ≤ q.val := by
        have h : (1:ℝ) < q.val := (hP.trans hPL).trans_lt (hU q).1
        exact (show 1 < q.val by exact_mod_cast h)
      let hqU (q : U) : 0 < q.val := (by decide : 0 < 2).trans_le (hU₂ q)
      have hUCard : (U.card:ℝ) ≤ 2*L := complementaryLevelBox_card_le P j T hPp.le (fun q h => (hT q h).1)
      have hMass (i : ℕ) (hi : i ∈ range I) : geometricIntervalMass U hqU A (i+1) Z hZ₀ ≤ A₀*(L*P)*(L*P)^η := by
        have hLen : i+1 ≤ I := mem_range.1 hi
        exact hOld hP hPL hZ (min_le_right _ _) U hqU hUCard
          (fun q => ⟨hU₂ q,(hU q).1.le,(hU q).2⟩) A (i+1) hA
          ((by exact_mod_cast hLen : ((i+1:ℕ):ℝ) ≤ I).trans hI)
          (fun k hk => hAu k (mem_range.2 ((mem_range.1 hk).trans_le hLen)))
      have hY' : Y' ≤ D*Y := (div_le_iff₀ hPp).2
        ((mul_le_mul_of_nonneg_left hL hR'₀.le).trans_eq (by field_simp))
      let K' := intervalGramModulusLimit a b P (D*Y)
      have hKwide : K ≤ K' := intervalGramModulusLimit_mono_dilation ha hPp.le
        (le_mul_of_one_le_left hY₀.le hD)
      have hKY' : intervalGramModulusLimit a b P Y' ≤ K' :=
        intervalGramModulusLimit_mono_dilation ha hPp.le hY'
      have hWide : G U K = G U K' := switchedIntervalGram_widen_moduli ha hab.le hPp hY₀ φ φ
        hφs hφs U hKwide R' swapLevelCutoff A A I I hAbs hAbs
      rw [hWide]
      exact hHigh hP hPR' hPL hLarge.1 hLarge.2 hPrevRange hL hZ U hqU
        (fun q => ⟨(hU q).1.le,(hU q).2⟩) hUCard hU₂ A I hA hI hAu hMass K' hKY'
    have hPower : S^η*S^(3*η) = S^ε := by
      rw [← rpow_add (zero_lt_one.trans_le hS)]
      congr 1
      dsimp only [η]
      ring
    have hηle : η ≤ ε := by dsimp only [η]; linarith only [hε]
    have hAcross : ‖∑ j ∈ range (Nat.log 2 K+1), G (box j) K‖ ≤ (J*C₃)*S*S^ε := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ range (Nat.log 2 K+1), C₃*S*S^(3*η) := sum_le_sum (fun j _ => hBox j)
        _ ≤ (J*C₃)*S*S^ε := by
          rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          exact (mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq (by
            rw [← hPower]
            ring)
    have hSum : ‖G (Finset.Icc 1 K) K‖ ≤ (C₂+J*C₃)*S*S^ε := by
      rw [hEq]
      refine ((norm_add_le _ _).trans (add_le_add hLow' hAcross)).trans ?_
      have h := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hS hηle) (mul_nonneg hC₂ hS₀)
      exact (add_le_add h (le_refl ((J*C₃)*S*S^ε))).trans_eq (by ring)
    have hMass := hGram hPp hR'₀ hY Q hq swapLevelCutoff swapLevelCutoff_mem (fun _ h => swapLevelCutoff_zero h)
      (fun q hq' => ⟨(hQ ⟨q,hq'⟩).2.2.trans (mul_le_mul_of_nonneg_left hRR' (by norm_num)),
        swapLevelCutoff_covers_dyadic hRp (hQ ⟨q,hq'⟩).2⟩) A I hAbs K le_rfl hSum
    refine hMass.trans ?_
    have hdiag : R'*(I:ℝ) ≤ 2*S := (mul_le_mul_of_nonneg_left hI hR'₀.le).trans_eq (by dsimp only [S]; ring)
    have hDiag : 2*S ≤ 2*S*S^ε := le_mul_of_one_le_right (by positivity) (one_le_rpow hS hε.le)
    have he : S*S^ε = (d*d^ε)*(R*P)*(R*P)^ε := by
      rw [show S = d*(R*P) by dsimp only [S,R']; ring,mul_rpow (zero_le_one.trans hd) (by positivity)]
      ring
    calc
      _ ≤ C₁*(2*S*S^ε+(C₂+J*C₃)*S*S^ε) :=
        mul_le_mul_of_nonneg_left (add_le_add (hdiag.trans hDiag) le_rfl) hC₁
      _ = (C₁*(2+C₂+J*C₃))*(S*S^ε) := by ring
      _ = (C₁*(2+C₂+J*C₃)*d*d^ε)*(R*P)*(R*P)^ε := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmain (by positivity)) (by positivity)
  · have hYsmall : Y ≤ 16*R := by
      by_cases hsmall : Y ≤ R'
      · refine hsmall.trans ?_
        unfold R'
        exact mul_le_mul_of_nonneg_right (by norm_num [d]) hRp.le
      · have hRsmall : R ≤ 16 := hRR'.trans (le_of_not_ge (fun h => hLarge ⟨h,(le_of_not_ge hsmall)⟩))
        have hPY := physical_range_quadratic hPp hPR hβ₂ hRange
        have hY' : Y ≤ R^2 := (le_mul_of_one_le_left hY₀.le hP).trans hPY
        exact hY'.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right hRsmall hRp.le)
    have hRscale : R ≤ 16*R := le_mul_of_one_le_left hRp.le (by norm_num)
    have hh := hBase hP (hPR.trans hRscale) hY hYsmall Q hq
      (hCard.trans (mul_le_mul_of_nonneg_left hRscale (by norm_num)))
      (fun q h => ⟨(hQ ⟨q,h⟩).1,hPR.trans (hQ ⟨q,h⟩).2.1⟩) A I hA hI hAu
    refine hh.trans ?_
    rw [show 16*R*P = 16*(R*P) by ring, mul_rpow (by norm_num : (0:ℝ) ≤ 16) (by positivity)]
    have he : C₀*(16*(R*P))*((16:ℝ)^ε*(R*P)^ε) =
        (C₀*16*(16:ℝ)^ε)*(R*P)*(R*P)^ε := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbase (by positivity)) (by positivity)
end
end
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiSmallFactorSwap -/
section
namespace H1.ShortC2
section
theorem geometric_interval_mass_range_iterate (hEst : TranslatedHighGram) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, GeometricIntervalMassRange (2-((n : ℝ)+1)⁻¹) ε C := by
  induction n generalizing ε with
  | zero =>
      simpa only [Nat.cast_zero,zero_add,inv_one,show (2:ℝ)-1 = 1 by norm_num]
        using (geometric_interval_mass_range_base (hEst := hEst)) hε
  | succ n ih =>
      let m : ℝ := (n : ℝ)+1
      have hm : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg n)
      have hm₀ : 0 < m := zero_lt_one.trans_le hm
      have hm' : 1 ≤ m+1 := by linarith only [hm]
      have hm'₀ : 0 < m+1 := zero_lt_one.trans_le hm'
      have hα : 1 ≤ 2-m⁻¹ := by linarith only [(inv_le_one₀ hm₀).2 hm]
      have hβ : 1 ≤ 2-(m+1)⁻¹ := by linarith only [(inv_le_one₀ hm'₀).2 hm']
      have hStep : (3-(2-m⁻¹))*(2-(m+1)⁻¹) = 4-(2-m⁻¹) := by
        field_simp [hm₀.ne',hm'₀.ne'] <;> ring
      rw [Nat.cast_succ]
      exact (geometric_interval_mass_range_step (hEst := hEst)) hε hα (sub_le_self _ (inv_nonneg.mpr hm₀.le))
        hβ (sub_le_self _ (inv_nonneg.mpr hm'₀.le)) hStep.le
        (ih (div_pos hε (by norm_num)))
end
end H1.ShortC2
end

open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
set_option maxRecDepth 4500 in
set_option maxHeartbeats 5500000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3]
  intro hBase h n e he
  let ev_hEst : TranslatedHighGram := ⟨h,hBase⟩
  obtain ⟨C,hC,he'⟩ := (geometric_interval_mass_range_iterate (hEst := ev_hEst)) n he
  refine ⟨C,hC,?_⟩
  intro P L Y Q A I hdata hY hScale
  obtain ⟨hP,hPL,hQ,hA,hI,hAu⟩ := hdata
  have hP₀ := zero_lt_one.trans_le hP
  let hq (q : Q) : 0 < q.val := (by decide : 0 < 2).trans_le (hQ q q.property).1
  have hCard : (Q.card:ℝ) ≤ 2*L := by
    have hsub : Q ⊆ Icc 1 ⌊2*L⌋₊ := fun q hq => mem_Icc.mpr
      ⟨by have h := (hQ q hq).1; omega,Nat.le_floor (hQ q hq).2.2⟩
    have h₀ : (Q.card:ℝ) ≤ ((Icc 1 ⌊2*L⌋₊).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h₀
    exact h₀.trans (Nat.floor_le (by have := hP₀.trans_le hPL; positivity))
  have hAu' (i : ℕ) (hi : i ∈ range I) : ((A+(i:ℤ)):ℝ) ≤ 2*P := by
    simpa only [Int.cast_add,Int.cast_natCast] using hAu i hi
  have hEq := geometricIntervalMass_eq hP₀ (zero_lt_one.trans_le hY) Q hq A I
    (interval_box_abs hP₀ hA hAu')
  dsimp only at hEq
  rw [hEq]
  exact he' hP hPL hY hScale Q hq hCard (fun q => hQ q q.property) A I hA hI hAu'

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
