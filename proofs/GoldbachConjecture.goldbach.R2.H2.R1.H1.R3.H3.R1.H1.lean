import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
-- Credit: @signal-y-observatory
section

open Finset ArithmeticFunction
namespace GoldbachMobiusLogAffine

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
noncomputable def A (k : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 k, (moebius j : ℝ)/(j:ℝ)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
noncomputable def B (k : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 k, ((moebius j : ℝ)/(j:ℝ))*Real.log j
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
noncomputable def residual (k : ℕ) (t : ℝ) : ℝ := A k * t - B k - 1

/- Within a fixed floor cell only the real logarithmic coordinate moves. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem log_affine (y : ℝ) (hy : 0 < y) :
    (∑ j ∈ Ioc 0 ⌊y⌋₊, ((moebius j : ℝ)/(j:ℝ))*Real.log (y/(j:ℝ))) - 1 =
      residual ⌊y⌋₊ (Real.log y) := by
  unfold residual A B
  congr 1
  calc
    _ = ∑ j ∈ Ioc 0 ⌊y⌋₊,
        (((moebius j : ℝ)/(j:ℝ))*Real.log y -
          ((moebius j : ℝ)/(j:ℝ))*Real.log j) := by
      apply sum_congr rfl
      intro j hj
      have hjpos : 0 < j := (mem_Ioc.mp hj).1
      have hjreal : (j:ℝ) ≠ 0 := by exact_mod_cast hjpos.ne'
      rw [Real.log_div hy.ne' hjreal]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul]

/- An absolute affine residual on an interval is enclosed by its endpoints. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem abs_affine_endpoints (a b l x u : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    |a*x-b| ≤ max |a*l-b| |a*u-b| := by
  have hL : |a*l-b| ≤ max |a*l-b| |a*u-b| := le_max_left _ _
  have hU : |a*u-b| ≤ max |a*l-b| |a*u-b| := le_max_right _ _
  rw [abs_le] at hL hU ⊢
  by_cases ha : 0 ≤ a
  · have h1 := mul_le_mul_of_nonneg_left hl ha
    have h2 := mul_le_mul_of_nonneg_left hu ha
    exact ⟨by linarith [hL.1],by linarith [hU.2]⟩
  · have h1 := mul_le_mul_of_nonpos_left hl (le_of_not_ge ha)
    have h2 := mul_le_mul_of_nonpos_left hu (le_of_not_ge ha)
    exact ⟨by linarith [hU.1],by linarith [hL.2]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem residual_box (k : ℕ) (l y u : ℝ) (hl : 0 < l) (hly : l ≤ y)
    (hyu : y ≤ u) :
    Real.sqrt y * |residual k (Real.log y)| ≤
      Real.sqrt u * max |residual k (Real.log l)| |residual k (Real.log u)| := by
  have hy : 0 < y := hl.trans_le hly
  have h1 := Real.log_le_log hl hly
  have h2 := Real.log_le_log hy hyu
  have h := abs_affine_endpoints (A k) (B k+1) _ _ _ h1 h2
  have hb : |residual k (Real.log y)| ≤
      max |residual k (Real.log l)| |residual k (Real.log u)| := by
    simpa only [residual, sub_sub] using h
  exact mul_le_mul (Real.sqrt_le_sqrt hyu) hb (abs_nonneg _) (Real.sqrt_nonneg _)

/- On the first nontrivial cell use the sign of the actual motion, not a
  loose rectangle: sqrt y * (1 - log y) cannot rise above its value at 1. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem first_cell (y : ℝ) (h1 : 1 ≤ y) (h2 : y ≤ 2) :
    Real.sqrt y * |Real.log y - 1| ≤ 1 := by
  have hy : 0 < y := by linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg h1
  have htop : Real.log y ≤ 1 := (Real.log_le_sub_one_of_pos hy).trans (by linarith)
  have hh := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv, Real.log_sqrt hy.le] at hh
  have hv : 1 - Real.log y ≤ (Real.sqrt y)⁻¹ := by linarith
  rw [abs_of_nonpos (sub_nonpos.mpr htop)]
  calc
    _ = Real.sqrt y * (1 - Real.log y) := by ring
    _ ≤ Real.sqrt y * (Real.sqrt y)⁻¹ := mul_le_mul_of_nonneg_left hv hs.le
    _ = 1 := mul_inv_cancel₀ hs.ne'

/- A finite row consists of the two exact endpoint bounds for the same
  affine residual and the constant-prefix bound. This discharges the real
  continuum once each numerical row has an independently proved receipt. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem continuum_gate
    (hc : ∀ k : ℕ, 2 ≤ k → k ≤ 49152 →
      let u : ℝ := min (k+1:ℕ) (49152:ℕ)
      Real.sqrt u * |A k| ≤ Real.sqrt 2 ∧
      Real.sqrt u * max |residual k (Real.log k)| |residual k (Real.log u)| ≤ 1 ∧
      (4 ≤ k → Real.sqrt u * |A k| ≤ (0.56:ℝ))) :
    ∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56) := by
  intro y hy hymax
  rw [log_affine y hy]
  change (Real.sqrt y * |A ⌊y⌋₊| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |residual ⌊y⌋₊ (Real.log y)| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A ⌊y⌋₊| ≤ 0.56)
  by_cases hsmall : y < 1
  · have hk : ⌊y⌋₊ = 0 := by have hh := (Nat.floor_lt_one hy.le).2 hsmall; omega
    rw [hk]
    have hsq : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt hsmall.le
    simp [A,B,residual,hsq,show ¬ 4 ≤ y by linarith]
  by_cases htwo : y < 2
  · have hk1 : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).2 (by norm_num; linarith)
    have hk2 : ⌊y⌋₊ < 2 := (Nat.floor_lt hy.le).2 (by norm_num; exact htwo)
    have hk : ⌊y⌋₊ = 1 := by omega
    rw [hk]
    have hA : A 1 = 1 := by norm_num [A,ArithmeticFunction.moebius_apply_one,show Ioc (0:ℕ) 1 = {1} by decide]
    have hB : B 1 = 0 := by norm_num [B,ArithmeticFunction.moebius_apply_one,show Ioc (0:ℕ) 1 = {1} by decide]
    rw [hA]
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa using Real.sqrt_le_sqrt htwo.le
    · simpa [residual,hA,hB] using first_cell y (le_of_not_gt hsmall) htwo.le
    · intro h; linarith
  have hk2 : 2 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).2 (by norm_num; linarith)
  have hkMax : ⌊y⌋₊ ≤ 49152 := Nat.floor_le_of_le (by norm_num; exact hymax)
  let k := ⌊y⌋₊
  let u : ℝ := min (k+1:ℕ) (49152:ℕ)
  have hku : (k:ℝ) ≤ y := Nat.floor_le hy.le
  have hyu : y ≤ u := by
    dsimp [u]
    exact le_min (by simpa [k,Nat.cast_add] using (Nat.lt_floor_add_one y).le) hymax
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hA,hB,hC⟩ := hc k hk2 hkMax
  have hmul : Real.sqrt y * |A k| ≤ Real.sqrt u * |A k| :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hyu) (abs_nonneg _)
  refine ⟨⟨hmul.trans hA,(residual_box k k y u hkpos hku hyu).trans hB⟩,?_⟩
  intro h4
  exact hmul.trans (hC ((Nat.le_floor_iff hy.le).2 (by norm_num; exact h4)))

end GoldbachMobiusLogAffine
end

section


open Finset ArithmeticFunction
namespace GoldbachMobiusDyadic

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def Q : ℕ := 2^48

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem Qpos : 0 < Q := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem nat_div_round (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').2
    have hh := (Nat.lt_mul_div_succ a hb).le
    have hh' : (a:ℝ) ≤ (b:ℝ)*((a/b:ℕ):ℝ)+b := by
      exact_mod_cast (show a ≤ b*(a/b)+b by simpa [Nat.mul_add] using hh)
    linarith

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem int_div_round (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℤ):ℝ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply (div_le_iff₀ hb').2
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def numerator (a b i : ℕ) : ℕ := 2*Q*(a-b)^(2*i+1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def denominator (a b i : ℕ) : ℕ := (2*i+1)*(a+b)^(2*i+1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def ratioTerm (a b i : ℕ) : ℕ := numerator a b i / denominator a b i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def ratioApprox (a b : ℕ) : ℕ := ∑ i ∈ range 19, ratioTerm a b i

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem ratio_term_round (a b i : ℕ) (hb : 0 < b) (hab : b ≤ a) :
    (ratioTerm a b i : ℝ) ≤
      2*(Q:ℝ)*(((a:ℝ)-b)/((a:ℝ)+b))^(2*i+1)/(2*(i:ℝ)+1) ∧
    2*(Q:ℝ)*(((a:ℝ)-b)/((a:ℝ)+b))^(2*i+1)/(2*(i:ℝ)+1) ≤
      (ratioTerm a b i : ℝ)+1 := by
  have hden : 0 < denominator a b i := by unfold denominator; positivity
  have hr := nat_div_round (numerator a b i) (denominator a b i) hden
  have heq : ((numerator a b i : ℕ):ℝ)/((denominator a b i : ℕ):ℝ) =
      2*(Q:ℝ)*(((a:ℝ)-b)/((a:ℝ)+b))^(2*i+1)/(2*(i:ℝ)+1) := by
    unfold numerator denominator
    push_cast [Nat.cast_sub hab]
    rw [div_pow]
    have h1 : (0:ℝ) < (a:ℝ)+b := by positivity
    have h2 : (0:ℝ) < 2*(i:ℝ)+1 := by positivity
    field_simp [h1.ne',h2.ne'] <;> ring
  rwa [heq] at hr

/- Integer dyadic enclosure of log(a/b), uniformly on the canonical cell [1,2]. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem ratio_bounds (a b : ℕ) (hb : 0 < b) (hab : b ≤ a) (ha2 : a ≤ 2*b) :
    (ratioApprox a b : ℝ) ≤ (Q:ℝ)*Real.log ((a:ℝ)/b) ∧
      (Q:ℝ)*Real.log ((a:ℝ)/b) ≤ (ratioApprox a b : ℝ)+20 := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast Qpos
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hab' : (b:ℝ) ≤ a := by exact_mod_cast hab
  have ha2' : (a:ℝ) ≤ 2*(b:ℝ) := by exact_mod_cast ha2
  let x : ℝ := ((a:ℝ)-b)/((a:ℝ)+b)
  have hden : 0 < (a:ℝ)+b := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx3 : x ≤ 1/3 := by
    dsimp [x]
    apply (div_le_iff₀ hden).2
    linarith
  have hx : x < 1 := by linarith
  have heq : (1+x)/(1-x) = (a:ℝ)/b := by
    have hne : 1-x ≠ 0 := by linarith
    dsimp [x]
    field_simp [hden.ne',hb'.ne'] <;> ring
  have hlow := Real.sum_range_le_log_div hx0 hx 19
  have hupp := Real.log_div_le_sum_range_add hx0 hx 19
  rw [heq] at hlow hupp
  have ht : 2*(Q:ℝ)*(x^39/(1-x^2)) ≤ 1 := by
    have hpow : x^39 ≤ (1/3:ℝ)^39 := pow_le_pow_left₀ hx0 hx3 _
    have hsq : x^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hx0 hx3 _
    have hdiv : x^39/(1-x^2) ≤ (1/3:ℝ)^39/(1-(1/3:ℝ)^2) := by
      apply div_le_div_of_nonneg_right hpow (by linarith) |>.trans
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans (by norm_num [Q])
  have hsumL : (ratioApprox a b : ℝ) ≤ ∑ i ∈ range 19, 2*(Q:ℝ)*x^(2*i+1)/(2*(i:ℝ)+1) := by
    unfold ratioApprox
    push_cast
    apply sum_le_sum
    intro i _
    exact (ratio_term_round a b i hb hab).1
  have hsumU : (∑ i ∈ range 19, 2*(Q:ℝ)*x^(2*i+1)/(2*(i:ℝ)+1)) ≤
      (ratioApprox a b : ℝ)+19 := by
    calc
      _ ≤ ∑ i ∈ range 19, ((ratioTerm a b i:ℝ)+1) := by
        apply sum_le_sum
        intro i _
        exact (ratio_term_round a b i hb hab).2
      _ = _ := by
        rw [sum_add_distrib]
        unfold ratioApprox
        push_cast
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_ofNat]
  have hscale : (∑ i ∈ range 19, 2*(Q:ℝ)*x^(2*i+1)/(2*(i:ℝ)+1)) =
      2*(Q:ℝ)*(∑ i ∈ range 19, x^(2*i+1)/(2*(i:ℝ)+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hscale] at hsumL hsumU
  have hl := mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2*(Q:ℝ) by positivity)
  have hu := mul_le_mul_of_nonneg_left hupp (show 0 ≤ 2*(Q:ℝ) by positivity)
  constructor <;> linarith

end GoldbachMobiusDyadic
end

section

open Finset ArithmeticFunction
open GoldbachMobiusLogAffine GoldbachMobiusDyadic

namespace GoldbachMobiusPrefix

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def muFast (j : ℕ) : ℤ :=
  if j = 0 then 0 else if j.primeFactorsList.Nodup then (-1)^j.primeFactorsList.length else 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem muFast_correct (j : ℕ) : muFast j = moebius j := by
  by_cases h : j = 0
  · subst j
    simp [muFast]
  · simp [muFast,h,ArithmeticFunction.moebius, Nat.squarefree_iff_nodup_primeFactorsList h,
      ArithmeticFunction.cardFactors_apply]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def aStep (j : ℕ) : ℤ := muFast j * (Q:ℤ) / (j:ℤ)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def prefixA : ℕ → ℤ
  | 0 => 0
  | k+1 => prefixA k + aStep (k+1)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem a_step_error (j : ℕ) (hj : 0 < j) :
    |(Q:ℝ)*((moebius j:ℝ)/(j:ℝ))-(aStep j:ℝ)| ≤ 1 := by
  have hj' : (0:ℤ) < j := by exact_mod_cast hj
  have h := int_div_round (muFast j*(Q:ℤ)) (j:ℤ) hj'
  push_cast at h
  rw [muFast_correct] at h
  unfold aStep
  rw [muFast_correct]
  have he : (Q:ℝ)*((moebius j:ℝ)/(j:ℝ)) =
      (moebius j:ℝ)*(Q:ℝ)/(j:ℝ) := by ring
  rw [he,abs_le]
  constructor <;> linarith [h.1,h.2]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem prefix_a_error (k : ℕ) :
    |(Q:ℝ)*A k - (prefixA k:ℝ)| ≤ (k:ℝ) := by
  induction k with
  | zero => simp [A,prefixA]
  | succ k ih =>
    have h := a_step_error (k+1) (by omega)
    unfold A at *
    rw [sum_Ioc_succ_top (Nat.zero_le k),prefixA,Int.cast_add]
    have he : (Q:ℝ)*((∑ j ∈ Ioc 0 k, (moebius j:ℝ)/(j:ℝ))+
        (moebius (k+1):ℝ)/((k+1:ℕ):ℝ)) - ((prefixA k:ℝ)+(aStep (k+1):ℝ)) =
        ((Q:ℝ)*(∑ j ∈ Ioc 0 k, (moebius j:ℝ)/(j:ℝ))-(prefixA k:ℝ))+
        ((Q:ℝ)*((moebius (k+1):ℝ)/((k+1:ℕ):ℝ))-(aStep (k+1):ℝ)) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by exact_mod_cast add_le_add ih h)

end GoldbachMobiusPrefix
end

section

open Finset ArithmeticFunction
open GoldbachMobiusDyadic GoldbachMobiusLogAffine GoldbachMobiusPrefix
namespace GoldbachMobiusRow

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def aBound (k : ℕ) (a : ℤ) : ℕ := a.natAbs + k
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem cast_natAbs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  simp only [Nat.cast_natAbs, Int.cast_abs]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem aBound_sound (k : ℕ) :
    (Q:ℝ)*|A k| ≤ (aBound k (prefixA k):ℝ) := by
  have h := prefix_a_error k
  have hQ : 0 ≤ (Q:ℝ) := by positivity
  unfold aBound
  push_cast
  rw [cast_natAbs]
  calc
    _ = |(Q:ℝ)*A k| := by rw [abs_mul,abs_of_nonneg hQ]
    _ = |((Q:ℝ)*A k-(prefixA k:ℝ))+(prefixA k:ℝ)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem sqrt_scaled_bound (u v S L C : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hS : 0 < S) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (h : S*v ≤ L) (h2 : u*L^2 ≤ S^2*C^2) :
    Real.sqrt u * v ≤ C := by
  have hsq : (Real.sqrt u * L)^2 ≤ (S*C)^2 := by
    rw [mul_pow, Real.sq_sqrt hu,mul_pow]
    exact h2
  have hb := sq_le_sq.mp hsq
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hL), abs_of_nonneg (mul_nonneg hS.le hC)] at hb
  have hh := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg u)
  apply (mul_le_mul_iff_right₀ hS).mp
  calc
    _ = Real.sqrt u*(S*v) := by ring
    _ ≤ Real.sqrt u*L := hh
    _ ≤ _ := hb

end GoldbachMobiusRow
end

section

open Finset ArithmeticFunction GoldbachMobiusLogAffine GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusRow
namespace GoldbachMobiusFullTransport
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
noncomputable def R (k : ℕ) : ℝ := GoldbachMobiusLogAffine.residual k (Real.log k)

/- Adding the next Möbius term contributes zero at its own anchor.
The GoldbachMobiusLogAffine.residual moves along the old slope; no new logarithmic prefix is needed. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem residual_succ (k : ℕ) (hk : 0 < k) :
    R (k+1) = R k + A k * Real.log (((k+1:ℕ):ℝ)/k) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk1 : (((k+1:ℕ):ℝ)) ≠ 0 := by positivity
  unfold R GoldbachMobiusLogAffine.residual
  rw [Real.log_div hk1 hk']
  unfold A B
  rw [sum_Ioc_succ_top (Nat.zero_le k),sum_Ioc_succ_top (Nat.zero_le k)]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem log_step_bounds (k : ℕ) (hk : 0 < k) :
    (1:ℝ)/((k:ℝ)+1) ≤ Real.log (((k+1:ℕ):ℝ)/k) ∧
    Real.log (((k+1:ℕ):ℝ)/k) ≤ 1/(k:ℝ) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have h' : 0 < (k:ℝ)+1 := by positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos h' h)
  have hl := Real.log_le_sub_one_of_pos (div_pos h h')
  rw [Real.log_div h.ne' h'.ne'] at hl
  rw [Real.log_div h'.ne' h.ne'] at hu
  have eq1 : (k:ℝ)/((k:ℝ)+1)-1 = -(1/((k:ℝ)+1)) := by field_simp; ring
  have eq2 : ((k:ℝ)+1)/(k:ℝ)-1 = 1/(k:ℝ) := by field_simp; ring
  rw [eq1] at hl
  rw [eq2] at hu
  push_cast
  rw [Real.log_div h'.ne' h.ne']
  constructor <;> linarith

/- Two terms of the logarithmic series in the relative midpoint coordinate. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def deltaLog (k : ℕ) : ℕ := 2*Q/(2*k+1)+2*Q/(3*(2*k+1)^3)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def tail (k : ℕ) : ℕ := 3*Q/(2*k+1)^5
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def transport (k : ℕ) (a r : ℤ) : ℤ := r+a*(deltaLog k:ℤ)/(Q:ℤ)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def allowance (k : ℕ) : ℕ := tail k+5

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem delta_log_bounds (k : ℕ) (hk : 2 ≤ k) :
    (deltaLog k:ℝ) ≤ (Q:ℝ)*Real.log (((k+1:ℕ):ℝ)/k) ∧
    (Q:ℝ)*Real.log (((k+1:ℕ):ℝ)/k) ≤ (deltaLog k:ℝ)+(tail k:ℝ)+3 := by
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast Qpos
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let d : ℝ := 2*(k:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  let x : ℝ := 1/d
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx5 : x ≤ 1/5 := by
    dsimp [x]
    apply (div_le_iff₀ hd).2
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [d]
    linarith
  have hx : x < 1 := by linarith
  have heq : (1+x)/(1-x) = (((k+1:ℕ):ℝ)/k) := by
    have hne : 1-x ≠ 0 := by linarith
    have hd0 : d ≠ 0 := hd.ne'
    push_cast
    dsimp [x,d] at *
    field_simp <;> ring
  have hlo := Real.sum_range_le_log_div hx0 hx 2
  have hup := Real.log_div_le_sum_range_add hx0 hx 2
  rw [heq] at hlo hup
  have hs : (∑ i ∈ range 2, x^(2*i+1)/(2*(i:ℝ)+1)) = x+x^3/3 := by norm_num [Finset.sum_range_succ] <;> ring
  rw [hs] at hlo hup
  have h1 := nat_div_round (2*Q) (2*k+1) (by positivity)
  have h2 := nat_div_round (2*Q) (3*(2*k+1)^3) (by positivity)
  have h3 := nat_div_round (3*Q) ((2*k+1)^5) (by positivity)
  push_cast at h1 h2 h3
  have hsq : x^2 ≤ (1/5:ℝ)^2 := pow_le_pow_left₀ hx0 hx5 _
  have htail : 2*(Q:ℝ)*(x^5/(1-x^2)) ≤ 3*(Q:ℝ)*x^5 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 1-x^2 by linarith)).2
    have hp : 0 ≤ (1-3*x^2)*(Q:ℝ)*x^5 := mul_nonneg (mul_nonneg (by linarith [hsq]) hQ.le) (by positivity)
    nlinarith only [hp]
  have hd1 : 2*(Q:ℝ)*x = (2*(Q:ℝ))/(2*(k:ℝ)+1) := by dsimp [x,d]; ring
  have hd2 : 2*(Q:ℝ)*(x^3/3) = (2*(Q:ℝ))/(3*(2*(k:ℝ)+1)^3) := by
    dsimp [x,d]
    field_simp <;> ring
  have hd3 : 3*(Q:ℝ)*x^5 = (3*(Q:ℝ))/(2*(k:ℝ)+1)^5 := by
    dsimp [x,d]
    field_simp <;> ring
  have hl := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*(Q:ℝ) by positivity)
  have hu := mul_le_mul_of_nonneg_left hup (show 0 ≤ 2*(Q:ℝ) by positivity)
  push_cast at hl hu
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at hu
  have hl' : 2*(Q:ℝ)*x+2*(Q:ℝ)*(x^3/3) ≤ (Q:ℝ)*Real.log (((k:ℝ)+1)/k) := by linarith only [hl]
  have hu' : (Q:ℝ)*Real.log (((k:ℝ)+1)/k) ≤ 2*(Q:ℝ)*x+2*(Q:ℝ)*(x^3/3)+3*(Q:ℝ)*x^5 := by linarith only [hu,htail]
  rw [hd1,hd2] at hl' hu'
  rw [hd3] at hu'
  unfold deltaLog tail
  push_cast
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.2]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem step_error (k : ℕ) (a r : ℤ) (E : ℕ)
    (hk : 2 ≤ k) (ha : a = prefixA k) (hab : a.natAbs ≤ Q)
    (hr : |(Q:ℝ)*R k-(r:ℝ)| ≤ E) :
    |(Q:ℝ)*R (k+1)-(transport k a r:ℝ)| ≤ (E+allowance k:ℕ) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hQ : (0:ℝ) < Q := by exact_mod_cast Qpos
  let L := Real.log (((k+1:ℕ):ℝ)/k)
  have hL : 1/((k:ℝ)+1) ≤ L ∧ L ≤ 1/(k:ℝ) := log_step_bounds k (by omega)
  have hL0 : 0 ≤ L := (by positivity : (0:ℝ) ≤ 1/((k:ℝ)+1)).trans hL.1
  have haerr : |(Q:ℝ)*A k-(a:ℝ)| ≤ k := by rw [ha]; exact prefix_a_error k
  have hab' : |(a:ℝ)| ≤ (Q:ℝ) := by rw [←cast_natAbs]; exact_mod_cast hab
  have hd := delta_log_bounds k hk
  have hf := int_div_round (a*(deltaLog k:ℤ)) (Q:ℤ) (by exact_mod_cast Qpos)
  push_cast at hf
  have hf' : |(a:ℝ)*(deltaLog k:ℝ)/(Q:ℝ)-((a*(deltaLog k:ℤ)/(Q:ℤ):ℤ):ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hf.1,hf.2]
  have h1 : |((Q:ℝ)*A k-(a:ℝ))*L| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hL0]
    calc
      _ ≤ (k:ℝ)*(1/(k:ℝ)) := mul_le_mul haerr hL.2 hL0 (by positivity)
      _ = 1 := by field_simp
  have hh : |L-(deltaLog k:ℝ)/(Q:ℝ)| ≤ ((tail k:ℝ)+3)/(Q:ℝ) := by
    rw [abs_le]
    constructor
    · have hh : (deltaLog k:ℝ)/(Q:ℝ) ≤ L := (div_le_iff₀ hQ).mpr (by dsimp [L]; linarith [hd.1])
      have ht : 0 ≤ ((tail k:ℝ)+3)/(Q:ℝ) := by positivity
      linarith
    · apply (le_div_iff₀ hQ).2
      have hh : (L-(deltaLog k:ℝ)/(Q:ℝ))*(Q:ℝ) = (Q:ℝ)*L-(deltaLog k:ℝ) := by field_simp <;> ring
      rw [hh]
      linarith [hd.2]
  have h2 : |(a:ℝ)*(L-(deltaLog k:ℝ)/(Q:ℝ))| ≤ (tail k:ℝ)+3 := by
    rw [abs_mul]
    calc
      _ ≤ (Q:ℝ)*(((tail k:ℝ)+3)/(Q:ℝ)) := mul_le_mul hab' hh (abs_nonneg _) hQ.le
      _ = _ := by field_simp
  have heq : (Q:ℝ)*R (k+1)-(transport k a r:ℝ) =
      ((Q:ℝ)*R k-(r:ℝ)) + ((Q:ℝ)*A k-(a:ℝ))*L +
       (a:ℝ)*(L-(deltaLog k:ℝ)/(Q:ℝ)) +
       ((a:ℝ)*(deltaLog k:ℝ)/(Q:ℝ)-((a*(deltaLog k:ℤ)/(Q:ℤ):ℤ):ℝ)) := by
    rw [residual_succ k (by omega)]
    unfold transport L
    push_cast
    ring
  rw [heq]
  unfold allowance
  push_cast
  have ht1 := abs_add_le ((Q:ℝ)*R k-(r:ℝ)) (((Q:ℝ)*A k-(a:ℝ))*L)
  have ht2 := abs_add_le (((Q:ℝ)*R k-(r:ℝ))+((Q:ℝ)*A k-(a:ℝ))*L) ((a:ℝ)*(L-(deltaLog k:ℝ)/(Q:ℝ)))
  have ht3 := abs_add_le (((Q:ℝ)*R k-(r:ℝ))+((Q:ℝ)*A k-(a:ℝ))*L+(a:ℝ)*(L-(deltaLog k:ℝ)/(Q:ℝ))) ((a:ℝ)*(deltaLog k:ℝ)/(Q:ℝ)-((a*(deltaLog k:ℤ)/(Q:ℤ):ℤ):ℝ))
  linarith

end GoldbachMobiusFullTransport
end

section
open Finset ArithmeticFunction GoldbachMobiusLogAffine GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusRow GoldbachMobiusFullTransport
namespace GoldbachMobiusFullRows

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def row (k : ℕ) (a r : ℤ) (E : ℕ) : Prop :=
  a.natAbs ≤ Q ∧
  let u := min (k+1) 49152
  let w := max (r.natAbs+E) ((transport k a r).natAbs+E+allowance k)
  u*(aBound k a)^2 ≤ 2*Q^2 ∧
  u*w^2 ≤ Q^2 ∧
  (4 ≤ k → 625*u*(aBound k a)^2 ≤ 196*Q^2)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
instance (k : ℕ) (a r : ℤ) (E : ℕ) : Decidable (row k a r E) := by
  unfold row
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem residual_at_next (k : ℕ) (hk : 0 < k) :
    GoldbachMobiusLogAffine.residual k (Real.log (↑(k+1):ℝ)) = R (k+1) := by
  unfold R GoldbachMobiusLogAffine.residual A B
  rw [sum_Ioc_succ_top (Nat.zero_le k),sum_Ioc_succ_top (Nat.zero_le k)]
  ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem bound_from_error (k : ℕ) (r : ℤ) (E : ℕ)
    (h : |(Q:ℝ)*R k-(r:ℝ)| ≤ E) :
    (Q:ℝ)*|R k| ≤ (r.natAbs+E:ℕ) := by
  rw [← abs_of_nonneg (show (0:ℝ) ≤ Q by positivity),← abs_mul]
  push_cast
  rw [cast_natAbs]
  calc
    _ = |((Q:ℝ)*R k-(r:ℝ))+(r:ℝ)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem row_sound (k : ℕ) (a r : ℤ) (E : ℕ) (hk : 2 ≤ k) (hmax : k ≤ 49152)
    (ha : a = prefixA k) (hr : |(Q:ℝ)*R k-(r:ℝ)| ≤ E) (hc : row k a r E) :
    let u : ℝ := min (k+1:ℕ) (49152:ℕ)
    Real.sqrt u * |A k| ≤ Real.sqrt 2 ∧
      Real.sqrt u * max |GoldbachMobiusLogAffine.residual k (Real.log k)| |GoldbachMobiusLogAffine.residual k (Real.log u)| ≤ 1 ∧
      (4 ≤ k → Real.sqrt u * |A k| ≤ (0.56:ℝ)) := by
  let U := min (k+1) 49152
  let u : ℝ := U
  let L : ℝ := aBound k a
  let W : ℝ := max (r.natAbs+E) ((transport k a r).natAbs+E+allowance k)
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast Qpos
  have hA : (Q:ℝ)*|A k| ≤ L := by change (Q:ℝ)*|A k| ≤ (aBound k a:ℝ); rw [ha]; exact aBound_sound k
  have hR := bound_from_error k r E hr
  have hr' := step_error k a r E hk ha hc.1 hr
  have hR' := bound_from_error (k+1) (transport k a r) (E+allowance k) hr'
  have h1 : (Q:ℝ)*|R k| ≤ W := hR.trans (by dsimp [W]; exact_mod_cast le_max_left (r.natAbs+E) ((transport k a r).natAbs+E+allowance k))
  have h2 : (Q:ℝ)*|R (k+1)| ≤ W := hR'.trans (by
    dsimp [W]
    exact_mod_cast (show (transport k a r).natAbs+(E+allowance k) ≤ max (r.natAbs+E) ((transport k a r).natAbs+E+allowance k) by rw [←Nat.add_assoc]; exact le_max_right _ _))
  have hU : U = k ∨ U = k+1 := by dsimp [U]; omega
  have hEnd : (Q:ℝ)*|GoldbachMobiusLogAffine.residual k (Real.log u)| ≤ W := by
    rcases hU with h | h
    · simpa [u,h,R] using h1
    · rw [show u = ((k+1:ℕ):ℝ) by simp [u,h], residual_at_next k (by omega)]; exact h2
  have he : (Q:ℝ)*max |GoldbachMobiusLogAffine.residual k (Real.log k)| |GoldbachMobiusLogAffine.residual k (Real.log u)| ≤ W := by
    rw [mul_max_of_nonneg _ _ hQ.le]
    exact max_le (by simpa [R] using h1) hEnd
  obtain ⟨_,hc1,hc2,hc3⟩ := hc
  have hsq1 : u*L^2 ≤ (Q:ℝ)^2*(Real.sqrt 2)^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_comm ((Q:ℝ)^2)]
    have h : ((U*(aBound k a)^2:ℕ):ℝ) ≤ ((2*Q^2:ℕ):ℝ) := by exact_mod_cast hc1
    push_cast at h
    exact h
  have hsq2 : u*W^2 ≤ (Q:ℝ)^2*(1:ℝ)^2 := by
    rw [one_pow,mul_one]
    dsimp [W,u]
    exact_mod_cast hc2
  have hsq3 (h4 : 4 ≤ k) : u*L^2 ≤ (Q:ℝ)^2*(0.56:ℝ)^2 := by
    have hh : ((625*U*(aBound k a)^2:ℕ):ℝ) ≤ ((196*Q^2:ℕ):ℝ) := by exact_mod_cast hc3 h4
    push_cast at hh
    apply (mul_le_mul_iff_right₀ (show (0:ℝ)<625 by norm_num)).mp
    calc
      625*(u*L^2) = 625*u*L^2 := by ring
      _ ≤ 196*(Q:ℝ)^2 := hh
      _ = 625*((Q:ℝ)^2*(0.56:ℝ)^2) := by ring
  have huEq : u = min ((k+1:ℕ):ℝ) ((49152:ℕ):ℝ) := by simp [u,U,Nat.cast_min]
  dsimp only
  rw [← huEq]
  exact ⟨sqrt_scaled_bound u _ _ L _ (by positivity) (abs_nonneg _) hQ (Real.sqrt_nonneg _) (by positivity) hA hsq1,
    sqrt_scaled_bound u _ _ W 1 (by positivity) ((abs_nonneg _).trans (le_max_left _ _)) hQ (by norm_num) (by positivity) he hsq2,
    fun h4 => sqrt_scaled_bound u _ _ L _ (by positivity) (abs_nonneg _) hQ (by norm_num) (by positivity) hA (hsq3 h4)⟩

end GoldbachMobiusFullRows
end

section

open GoldbachMobiusLogAffine GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusFullTransport GoldbachMobiusFullRows
namespace GoldbachMobiusFullChunk

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def run : ℕ → ℕ → ℤ → ℤ → ℕ → Bool × ℤ × ℤ × ℕ
  | 0, _, a,r,E => (true,a,r,E)
  | len+1,k,a,r,E =>
    let next := run len (k+1) (a+aStep (k+1)) (transport k a r) (E+allowance k)
    (decide (row k a r E) && next.1,next.2)

-- Only the small, carried state is computed. In particular, no logApprox
-- evaluation occurs anywhere in this recurrence.
/- Bind each numerical row back to the real continuum statement. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def gate (k : ℕ) : Prop :=
  let u : ℝ := min (k+1:ℕ) (49152:ℕ)
  Real.sqrt u * |A k| ≤ Real.sqrt 2 ∧
    Real.sqrt u * max |GoldbachMobiusLogAffine.residual k (Real.log k)|
      |GoldbachMobiusLogAffine.residual k (Real.log u)| ≤ 1 ∧
    (4 ≤ k → Real.sqrt u * |A k| ≤ (0.56:ℝ))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem chunk_correct (len k : ℕ) (a r : ℤ) (E : ℕ)
    (hk : 2 ≤ k) (hmax : k+len ≤ 49153)
    (ha : a = prefixA k) (hr : |(Q:ℝ)*R k-(r:ℝ)| ≤ E)
    (h : (run len k a r E).1 = true) :
    (run len k a r E).2.1 = prefixA (k+len) ∧
      |(Q:ℝ)*R (k+len)-((run len k a r E).2.2.1:ℝ)| ≤ (run len k a r E).2.2.2 ∧
      ∀ j, k ≤ j → j < k+len → gate j := by
  induction len generalizing k a r E with
  | zero =>
    simp only [run,Nat.add_zero]
    exact ⟨ha,hr,fun j h1 h2 => False.elim (by omega)⟩
  | succ len ih =>
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨hrow,hrun⟩ := h
    have hc := of_decide_eq_true hrow
    have ha' : a+aStep (k+1) = prefixA (k+1) := by rw [ha,prefixA]
    have hr' := step_error k a r E hk ha hc.1 hr
    obtain ⟨hA,hR,hAll⟩ := ih (k+1) _ _ _ (by omega) (by omega) ha' hr' hrun
    have heq : k+1+len = k+(len+1) := by omega
    refine ⟨by simpa only [run,heq] using hA,by simpa only [run,heq] using hR,?_⟩
    intro j hj hlt
    by_cases he : j = k
    · subst j
      exact row_sound k a r E hk (by omega) ha hr hc
    · exact hAll j (by omega) (by omega)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem chunk_receipt (len k : ℕ) (a r a' r' : ℤ) (E E' : ℕ)
    (hk : 2 ≤ k) (hmax : k+len ≤ 49153)
    (ha : a = prefixA k) (hr : |(Q:ℝ)*R k-(r:ℝ)| ≤ E)
    (hc : run len k a r E = (true,a',r',E')) :
    a' = prefixA (k+len) ∧ |(Q:ℝ)*R (k+len)-(r':ℝ)| ≤ E' ∧
    ∀ j, k ≤ j → j < k+len → gate j := by
  have h : (run len k a r E).1 = true := by rw [hc]
  have hh := chunk_correct len k a r E hk hmax ha hr h
  simpa only [hc] using hh

end GoldbachMobiusFullChunk
end

section
open Finset ArithmeticFunction GoldbachMobiusLogAffine GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusFullTransport GoldbachMobiusFullChunk
namespace GoldbachMobiusFullStart
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem startA : (140737488355328:ℤ) = prefixA 2 := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem startR : R 2 = Real.log 2 - 1 := by
  have hA : A 1 = 1 := by norm_num [A,ArithmeticFunction.moebius_apply_one,show Ioc (0:ℕ) 1 = {1} by decide]
  have hB : B 1 = 0 := by norm_num [B,ArithmeticFunction.moebius_apply_one,show Ioc (0:ℕ) 1 = {1} by decide]
  have hh := residual_succ 1 (by decide)
  norm_num [R,GoldbachMobiusLogAffine.residual,hA,hB] at hh
  norm_num [R,GoldbachMobiusLogAffine.residual]
  linarith only [hh]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem start_error : |(Q:ℝ)*R 2-((-86371390205497:ℤ):ℝ)| ≤ (20:ℝ) := by
  have h := ratio_bounds 2 1 (by decide) (by decide) (by decide)
  have hval : ratioApprox 2 1 = 195103586505159 := by decide +kernel
  rw [hval] at h
  rw [startR]
  norm_num [Q] at h ⊢
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem covered : (140737488355328:ℤ) = prefixA 2 ∧ |(Q:ℝ)*R 2-((-86371390205497:ℤ):ℝ)| ≤ ((20:ℕ):ℝ) ∧ ∀ j, 2 ≤ j → j < 2 → gate j := ⟨startA,by simpa using start_error,fun j hj hjlt => False.elim (by omega)⟩
end GoldbachMobiusFullStart
end

section
open GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusFullTransport GoldbachMobiusFullChunk
namespace GoldbachMobiusCompactChain

/- One locked relation shared by every checkpoint. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
def Locked (k : ℕ) (a r : ℤ) (E : ℕ) : Prop :=
  a = prefixA k ∧ |(Q:ℝ)*R k-(r:ℝ)| ≤ E ∧ ∀ j, 2 ≤ j → j < k → gate j
/- Reuse the proof of a checked transition, not a new proof script per anchor. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem carry (len k : ℕ) (a r a' r' : ℤ) (E E' : ℕ)
    (hk : 2 ≤ k) (hmax : k+len ≤ 49153)
    (prev : a = prefixA k ∧ |(Q:ℝ)*R k-(r:ℝ)| ≤ E ∧ ∀ j, 2 ≤ j → j < k → gate j)
    (hc : run len k a r E = (true,a',r',E')) :
    a' = prefixA (k+len) ∧ |(Q:ℝ)*R (k+len)-(r':ℝ)| ≤ E' ∧ ∀ j, 2 ≤ j → j < k+len → gate j := by
  obtain ⟨ha,hr,hOld⟩ := prev
  obtain ⟨ha',hr',hNew⟩ := chunk_receipt len k a r a' r' E E' hk hmax ha hr hc
  refine ⟨ha',hr',?_⟩
  intro j hj hj'
  by_cases h : j < k
  · exact hOld j hj h
  · exact hNew j (by omega) hj'
end GoldbachMobiusCompactChain
end

section
open GoldbachMobiusDyadic GoldbachMobiusPrefix GoldbachMobiusFullTransport GoldbachMobiusFullChunk GoldbachMobiusCompactChain
namespace GoldbachMobiusCompactProof
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c0 : Locked 514 (-737001302259) (-208096843606) 344978371961 := carry 512 2 (140737488355328) (-86371390205497) (-737001302259) (-208096843606) 20 344978371961 (by decide) (by decide) GoldbachMobiusFullStart.covered (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c1 : Locked 1026 (-420797603851) (109687380362) 344978374521 := carry 512 514 (-737001302259) (-208096843606) (-420797603851) (109687380362) 344978371961 344978374521 (by decide) (by decide) c0 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c2 : Locked 1538 (656880227484) (87137957053) 344978377081 := carry 512 1026 (-420797603851) (109687380362) (656880227484) (87137957053) 344978374521 344978377081 (by decide) (by decide) c1 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c3 : Locked 2050 (1340506839787) (-56479631486) 344978379641 := carry 512 1538 (656880227484) (87137957053) (1340506839787) (-56479631486) 344978377081 344978379641 (by decide) (by decide) c2 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c4 : Locked 2562 (-91699317001) (-165664881) 344978382201 := carry 512 2050 (1340506839787) (-56479631486) (-91699317001) (-165664881) 344978379641 344978382201 (by decide) (by decide) c3 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c5 : Locked 3074 (-190477261556) (-119207659507) 344978384761 := carry 512 2562 (-91699317001) (-165664881) (-190477261556) (-119207659507) 344978382201 344978384761 (by decide) (by decide) c4 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c6 : Locked 3586 (309191991729) (50857336040) 344978387321 := carry 512 3074 (-190477261556) (-119207659507) (309191991729) (50857336040) 344978384761 344978387321 (by decide) (by decide) c5 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c7 : Locked 4098 (-1158817599092) (-7243862449) 344978389881 := carry 512 3586 (309191991729) (50857336040) (-1158817599092) (-7243862449) 344978387321 344978389881 (by decide) (by decide) c6 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c8 : Locked 4610 (74131627465) (-67450137576) 344978392441 := carry 512 4098 (-1158817599092) (-7243862449) (74131627465) (-67450137576) 344978389881 344978392441 (by decide) (by decide) c7 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c9 : Locked 5122 (-6065044212) (-28511475511) 344978395001 := carry 512 4610 (74131627465) (-67450137576) (-6065044212) (-28511475511) 344978392441 344978395001 (by decide) (by decide) c8 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c10 : Locked 5634 (874844496921) (3438448750) 344978397561 := carry 512 5122 (-6065044212) (-28511475511) (874844496921) (3438448750) 344978395001 344978397561 (by decide) (by decide) c9 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c11 : Locked 6146 (-141746989242) (22718652152) 344978400121 := carry 512 5634 (874844496921) (3438448750) (-141746989242) (22718652152) 344978397561 344978400121 (by decide) (by decide) c10 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c12 : Locked 6658 (-509207420624) (-18788060418) 344978402681 := carry 512 6146 (-141746989242) (22718652152) (-509207420624) (-18788060418) 344978400121 344978402681 (by decide) (by decide) c11 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c13 : Locked 7170 (30418499177) (-66837133672) 344978405241 := carry 512 6658 (-509207420624) (-18788060418) (30418499177) (-66837133672) 344978402681 344978405241 (by decide) (by decide) c12 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c14 : Locked 7682 (83797441789) (-47464064211) 344978407801 := carry 512 7170 (30418499177) (-66837133672) (83797441789) (-47464064211) 344978405241 344978407801 (by decide) (by decide) c13 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c15 : Locked 8194 (809103569247) (-38293358910) 344978410361 := carry 512 7682 (83797441789) (-47464064211) (809103569247) (-38293358910) 344978407801 344978410361 (by decide) (by decide) c14 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c16 : Locked 8706 (616804349422) (12366341943) 344978412921 := carry 512 8194 (809103569247) (-38293358910) (616804349422) (12366341943) 344978410361 344978412921 (by decide) (by decide) c15 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c17 : Locked 9218 (49244541870) (29297071874) 344978415481 := carry 512 8706 (616804349422) (12366341943) (49244541870) (29297071874) 344978412921 344978415481 (by decide) (by decide) c16 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c18 : Locked 9730 (-836840936130) (13426162216) 344978418041 := carry 512 9218 (49244541870) (29297071874) (-836840936130) (13426162216) 344978415481 344978418041 (by decide) (by decide) c17 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c19 : Locked 10242 (-390656609325) (-23014545765) 344978420601 := carry 512 9730 (-836840936130) (13426162216) (-390656609325) (-23014545765) 344978418041 344978420601 (by decide) (by decide) c18 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c20 : Locked 10754 (-531659348850) (-52518192524) 344978423161 := carry 512 10242 (-390656609325) (-23014545765) (-531659348850) (-52518192524) 344978420601 344978423161 (by decide) (by decide) c19 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c21 : Locked 11266 (-89567857423) (-59575786066) 344978425721 := carry 512 10754 (-531659348850) (-52518192524) (-89567857423) (-59575786066) 344978423161 344978425721 (by decide) (by decide) c20 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c22 : Locked 11778 (1028449197881) (-44569058100) 344978428281 := carry 512 11266 (-89567857423) (-59575786066) (1028449197881) (-44569058100) 344978425721 344978428281 (by decide) (by decide) c21 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c23 : Locked 12290 (481971291360) (-20876307577) 344978430841 := carry 512 11778 (1028449197881) (-44569058100) (481971291360) (-20876307577) 344978428281 344978430841 (by decide) (by decide) c22 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c24 : Locked 12802 (319696424430) (-9699444356) 344978433401 := carry 512 12290 (481971291360) (-20876307577) (319696424430) (-9699444356) 344978430841 344978433401 (by decide) (by decide) c23 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c25 : Locked 13314 (-266993337971) (-13287550253) 344978435961 := carry 512 12802 (319696424430) (-9699444356) (-266993337971) (-13287550253) 344978433401 344978435961 (by decide) (by decide) c24 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c26 : Locked 13826 (49567574523) (-11995911796) 344978438521 := carry 512 13314 (-266993337971) (-13287550253) (49567574523) (-11995911796) 344978435961 344978438521 (by decide) (by decide) c25 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c27 : Locked 14338 (254347505682) (-1626547378) 344978441081 := carry 512 13826 (49567574523) (-11995911796) (254347505682) (-1626547378) 344978438521 344978441081 (by decide) (by decide) c26 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c28 : Locked 14850 (-203558985626) (4303717752) 344978443641 := carry 512 14338 (254347505682) (-1626547378) (-203558985626) (4303717752) 344978441081 344978443641 (by decide) (by decide) c27 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c29 : Locked 15362 (-106014947657) (3401146705) 344978446201 := carry 512 14850 (-203558985626) (4303717752) (-106014947657) (3401146705) 344978443641 344978446201 (by decide) (by decide) c28 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c30 : Locked 15874 (-306226249657) (-5280776345) 344978448761 := carry 512 15362 (-106014947657) (3401146705) (-306226249657) (-5280776345) 344978446201 344978448761 (by decide) (by decide) c29 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c31 : Locked 16386 (-552433681177) (-20789191430) 344978451321 := carry 512 15874 (-306226249657) (-5280776345) (-552433681177) (-20789191430) 344978448761 344978451321 (by decide) (by decide) c30 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c32 : Locked 16898 (-197039274130) (-32130607498) 344978453881 := carry 512 16386 (-552433681177) (-20789191430) (-197039274130) (-32130607498) 344978451321 344978453881 (by decide) (by decide) c31 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c33 : Locked 17410 (-232667476322) (-41357751524) 344978456441 := carry 512 16898 (-197039274130) (-32130607498) (-232667476322) (-41357751524) 344978453881 344978456441 (by decide) (by decide) c32 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c34 : Locked 17922 (-41962477605) (-45855669462) 344978459001 := carry 512 17410 (-232667476322) (-41357751524) (-41962477605) (-45855669462) 344978456441 344978459001 (by decide) (by decide) c33 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c35 : Locked 18434 (-322198262958) (-52483123302) 344978461561 := carry 512 17922 (-41962477605) (-45855669462) (-322198262958) (-52483123302) 344978459001 344978461561 (by decide) (by decide) c34 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c36 : Locked 18946 (457352958821) (-54263735237) 344978464121 := carry 512 18434 (-322198262958) (-52483123302) (457352958821) (-54263735237) 344978461561 344978464121 (by decide) (by decide) c35 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c37 : Locked 19458 (606393186121) (-37632457666) 344978466681 := carry 512 18946 (457352958821) (-54263735237) (606393186121) (-37632457666) 344978464121 344978466681 (by decide) (by decide) c36 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c38 : Locked 19970 (535005095900) (-22820360053) 344978469241 := carry 512 19458 (606393186121) (-37632457666) (535005095900) (-22820360053) 344978466681 344978469241 (by decide) (by decide) c37 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c39 : Locked 20482 (365912246028) (-13510994029) 344978471801 := carry 512 19970 (535005095900) (-22820360053) (365912246028) (-13510994029) 344978469241 344978471801 (by decide) (by decide) c38 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c40 : Locked 20994 (531430219642) (203656853) 344978474361 := carry 512 20482 (365912246028) (-13510994029) (531430219642) (203656853) 344978471801 344978474361 (by decide) (by decide) c39 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c41 : Locked 21506 (346828620539) (11636212939) 344978476921 := carry 512 20994 (531430219642) (203656853) (346828620539) (11636212939) 344978474361 344978476921 (by decide) (by decide) c40 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c42 : Locked 22018 (34233472225) (13958492973) 344978479481 := carry 512 21506 (346828620539) (11636212939) (34233472225) (13958492973) 344978476921 344978479481 (by decide) (by decide) c41 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c43 : Locked 22530 (-195628814565) (9715340963) 344978482041 := carry 512 22018 (34233472225) (13958492973) (-195628814565) (9715340963) 344978479481 344978482041 (by decide) (by decide) c42 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c44 : Locked 23042 (-306025168785) (4862590752) 344978484601 := carry 512 22530 (-195628814565) (9715340963) (-306025168785) (4862590752) 344978482041 344978484601 (by decide) (by decide) c43 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c45 : Locked 23554 (-330656348208) (-2602821618) 344978487161 := carry 512 23042 (-306025168785) (4862590752) (-330656348208) (-2602821618) 344978484601 344978487161 (by decide) (by decide) c44 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c46 : Locked 24066 (-566619797891) (-11773209708) 344978489721 := carry 512 23554 (-330656348208) (-2602821618) (-566619797891) (-11773209708) 344978487161 344978489721 (by decide) (by decide) c45 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c47 : Locked 24578 (-568508686576) (-25615177358) 344978492281 := carry 512 24066 (-566619797891) (-11773209708) (-568508686576) (-25615177358) 344978489721 344978492281 (by decide) (by decide) c46 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c48 : Locked 25090 (-137281230433) (-32379937521) 344978494841 := carry 512 24578 (-568508686576) (-25615177358) (-137281230433) (-32379937521) 344978492281 344978494841 (by decide) (by decide) c47 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c49 : Locked 25602 (-102459155739) (-33295358570) 344978497401 := carry 512 25090 (-137281230433) (-32379937521) (-102459155739) (-33295358570) 344978494841 344978497401 (by decide) (by decide) c48 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c50 : Locked 26114 (38137558650) (-34851530991) 344978499961 := carry 512 25602 (-102459155739) (-33295358570) (38137558650) (-34851530991) 344978497401 344978499961 (by decide) (by decide) c49 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c51 : Locked 26626 (144243667593) (-33718910330) 344978502521 := carry 512 26114 (38137558650) (-34851530991) (144243667593) (-33718910330) 344978499961 344978502521 (by decide) (by decide) c50 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c52 : Locked 27138 (-171213240031) (-35301628256) 344978505081 := carry 512 26626 (144243667593) (-33718910330) (-171213240031) (-35301628256) 344978502521 344978505081 (by decide) (by decide) c51 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c53 : Locked 27650 (208758659325) (-35166512440) 344978507641 := carry 512 27138 (-171213240031) (-35301628256) (208758659325) (-35166512440) 344978505081 344978507641 (by decide) (by decide) c52 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c54 : Locked 28162 (36330369777) (-33867425512) 344978510201 := carry 512 27650 (208758659325) (-35166512440) (36330369777) (-33867425512) 344978507641 344978510201 (by decide) (by decide) c53 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c55 : Locked 28674 (-81570252520) (-33315817345) 344978512761 := carry 512 28162 (36330369777) (-33867425512) (-81570252520) (-33315817345) 344978510201 344978512761 (by decide) (by decide) c54 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c56 : Locked 29186 (-73359339510) (-36207855767) 344978515321 := carry 512 28674 (-81570252520) (-33315817345) (-73359339510) (-36207855767) 344978512761 344978515321 (by decide) (by decide) c55 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c57 : Locked 29698 (174544068485) (-36001827094) 344978517881 := carry 512 29186 (-73359339510) (-36207855767) (174544068485) (-36001827094) 344978515321 344978517881 (by decide) (by decide) c56 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c58 : Locked 30210 (53722897212) (-32707993384) 344978520441 := carry 512 29698 (174544068485) (-36001827094) (53722897212) (-32707993384) 344978517881 344978520441 (by decide) (by decide) c57 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c59 : Locked 30722 (285068482690) (-29499121137) 344978523001 := carry 512 30210 (53722897212) (-32707993384) (285068482690) (-29499121137) 344978520441 344978523001 (by decide) (by decide) c58 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c60 : Locked 31234 (332075611710) (-22824545326) 344978525561 := carry 512 30722 (285068482690) (-29499121137) (332075611710) (-22824545326) 344978523001 344978525561 (by decide) (by decide) c59 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c61 : Locked 31746 (386537265027) (-16156503163) 344978528121 := carry 512 31234 (332075611710) (-22824545326) (386537265027) (-16156503163) 344978525561 344978528121 (by decide) (by decide) c60 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c62 : Locked 32258 (484876151455) (-7597743260) 344978530681 := carry 512 31746 (386537265027) (-16156503163) (484876151455) (-7597743260) 344978528121 344978530681 (by decide) (by decide) c61 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c63 : Locked 32770 (267892260387) (-2222046871) 344978533241 := carry 512 32258 (484876151455) (-7597743260) (267892260387) (-2222046871) 344978530681 344978533241 (by decide) (by decide) c62 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c64 : Locked 33282 (130711767208) (56804661) 344978535801 := carry 512 32770 (267892260387) (-2222046871) (130711767208) (56804661) 344978533241 344978535801 (by decide) (by decide) c63 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c65 : Locked 33794 (-154918276000) (-399841413) 344978538361 := carry 512 33282 (130711767208) (56804661) (-154918276000) (-399841413) 344978535801 344978538361 (by decide) (by decide) c64 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c66 : Locked 34306 (-204253979414) (-2836558909) 344978540921 := carry 512 33794 (-154918276000) (-399841413) (-204253979414) (-2836558909) 344978538361 344978540921 (by decide) (by decide) c65 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c67 : Locked 34818 (-196197439153) (-5888182572) 344978543481 := carry 512 34306 (-204253979414) (-2836558909) (-196197439153) (-5888182572) 344978540921 344978543481 (by decide) (by decide) c66 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c68 : Locked 35330 (-203064268393) (-7644926836) 344978546041 := carry 512 34818 (-196197439153) (-5888182572) (-203064268393) (-7644926836) 344978543481 344978546041 (by decide) (by decide) c67 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c69 : Locked 35842 (-68718756776) (-9721284760) 344978548601 := carry 512 35330 (-203064268393) (-7644926836) (-68718756776) (-9721284760) 344978546041 344978548601 (by decide) (by decide) c68 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c70 : Locked 36354 (-6221050178) (-10135816897) 344978551161 := carry 512 35842 (-68718756776) (-9721284760) (-6221050178) (-10135816897) 344978548601 344978551161 (by decide) (by decide) c69 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c71 : Locked 36866 (-28969666890) (-10063956504) 344978553721 := carry 512 36354 (-6221050178) (-10135816897) (-28969666890) (-10063956504) 344978551161 344978553721 (by decide) (by decide) c70 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c72 : Locked 37378 (-225819615708) (-11526239609) 344978556281 := carry 512 36866 (-28969666890) (-10063956504) (-225819615708) (-11526239609) 344978553721 344978556281 (by decide) (by decide) c71 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c73 : Locked 37890 (-248256622935) (-14749384801) 344978558841 := carry 512 37378 (-225819615708) (-11526239609) (-248256622935) (-14749384801) 344978556281 344978558841 (by decide) (by decide) c72 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c74 : Locked 38402 (-262350909365) (-17512057575) 344978561401 := carry 512 37890 (-248256622935) (-14749384801) (-262350909365) (-17512057575) 344978558841 344978561401 (by decide) (by decide) c73 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c75 : Locked 38914 (-108720325713) (-19243639751) 344978563961 := carry 512 38402 (-262350909365) (-17512057575) (-108720325713) (-19243639751) 344978561401 344978563961 (by decide) (by decide) c74 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c76 : Locked 39426 (-158170358719) (-20134187291) 344978566521 := carry 512 38914 (-108720325713) (-19243639751) (-158170358719) (-20134187291) 344978563961 344978566521 (by decide) (by decide) c75 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c77 : Locked 39938 (-79711678925) (-21238176661) 344978569081 := carry 512 39426 (-158170358719) (-20134187291) (-79711678925) (-21238176661) 344978566521 344978569081 (by decide) (by decide) c76 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c78 : Locked 40450 (-37736095841) (-22027679177) 344978571641 := carry 512 39938 (-79711678925) (-21238176661) (-37736095841) (-22027679177) 344978569081 344978571641 (by decide) (by decide) c77 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c79 : Locked 40962 (-44290536749) (-22183072755) 344978574201 := carry 512 40450 (-37736095841) (-22027679177) (-44290536749) (-22183072755) 344978571641 344978574201 (by decide) (by decide) c78 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c80 : Locked 41474 (-50970684085) (-22625238603) 344978576761 := carry 512 40962 (-44290536749) (-22183072755) (-50970684085) (-22625238603) 344978574201 344978576761 (by decide) (by decide) c79 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c81 : Locked 41986 (-253026338056) (-24189464935) 344978579321 := carry 512 41474 (-50970684085) (-22625238603) (-253026338056) (-24189464935) 344978576761 344978579321 (by decide) (by decide) c80 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c82 : Locked 42498 (-406080311014) (-27977984166) 344978581881 := carry 512 41986 (-253026338056) (-24189464935) (-406080311014) (-27977984166) 344978579321 344978581881 (by decide) (by decide) c81 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c83 : Locked 43010 (-498675126871) (-33818316540) 344978584441 := carry 512 42498 (-406080311014) (-27977984166) (-498675126871) (-33818316540) 344978581881 344978584441 (by decide) (by decide) c82 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c84 : Locked 43522 (-205856565463) (-37927657010) 344978587001 := carry 512 43010 (-498675126871) (-33818316540) (-205856565463) (-37927657010) 344978584441 344978587001 (by decide) (by decide) c83 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c85 : Locked 44034 (-154207250759) (-39822236620) 344978589561 := carry 512 43522 (-205856565463) (-37927657010) (-154207250759) (-39822236620) 344978587001 344978589561 (by decide) (by decide) c84 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c86 : Locked 44546 (30182140912) (-40455042347) 344978592121 := carry 512 44034 (-154207250759) (-39822236620) (30182140912) (-40455042347) 344978589561 344978592121 (by decide) (by decide) c85 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c87 : Locked 45058 (-7545095902) (-40356648478) 344978594681 := carry 512 44546 (30182140912) (-40455042347) (-7545095902) (-40356648478) 344978592121 344978594681 (by decide) (by decide) c86 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c88 : Locked 45570 (-26212506393) (-40580239401) 344978597241 := carry 512 45058 (-7545095902) (-40356648478) (-26212506393) (-40580239401) 344978594681 344978597241 (by decide) (by decide) c87 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c89 : Locked 46082 (194711095988) (-39838829169) 344978599801 := carry 512 45570 (-26212506393) (-40580239401) (194711095988) (-39838829169) 344978597241 344978599801 (by decide) (by decide) c88 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c90 : Locked 46594 (207039063104) (-37440156313) 344978602361 := carry 512 46082 (194711095988) (-39838829169) (207039063104) (-37440156313) 344978599801 344978602361 (by decide) (by decide) c89 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c91 : Locked 47106 (296937560320) (-34908581573) 344978604921 := carry 512 46594 (207039063104) (-37440156313) (296937560320) (-34908581573) 344978602361 344978604921 (by decide) (by decide) c90 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c92 : Locked 47618 (338877558106) (-31133948145) 344978607481 := carry 512 47106 (296937560320) (-34908581573) (338877558106) (-31133948145) 344978604921 344978607481 (by decide) (by decide) c91 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c93 : Locked 48130 (409249578360) (-27315924061) 344978610041 := carry 512 47618 (338877558106) (-31133948145) (409249578360) (-27315924061) 344978607481 344978610041 (by decide) (by decide) c92 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c94 : Locked 48642 (485417804119) (-22039388332) 344978612601 := carry 512 48130 (409249578360) (-27315924061) (485417804119) (-22039388332) 344978610041 344978612601 (by decide) (by decide) c93 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem c95 : Locked 49153 (456462710539) (-17290405492) 344978615156 := carry 511 48642 (485417804119) (-22039388332) (456462710539) (-17290405492) 344978612601 344978615156 (by decide) (by decide) c94 (by decide +kernel)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem complete : ∀ j, 2 ≤ j → j ≤ 49152 → gate j :=
  fun j hj hj' => c95.2.2 j hj (by omega)
end GoldbachMobiusCompactProof

end



open Finset ArithmeticFunction

/- The exact published statement, over every real y in the specified interval. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem GoldbachMobiusCompactAllRows : ∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56) := by
  exact GoldbachMobiusLogAffine.continuum_gate GoldbachMobiusCompactProof.complete



theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H1 := GoldbachMobiusCompactAllRows
