import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
import Mathlib

-- Composed from the merged reduction and its child proofs.

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56)

def H2 : Prop :=
  (∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56)) →
  ∀ (cap : ℝ) (n : ℕ), n ≠ 0 → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    1048576 ≤ D → (D : ℝ) ≤ cap →
    (∀ x : ℝ, 11815 ≤ x → x ≤ cap →
      |∑ d ∈ Ioc 0 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x) →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 := by
  intro small applyBound n hn he
  dsimp only
  intro hd estimate
  apply applyBound small _ n (by omega) he hd le_rfl
  intro x hx hxD
  have same : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  simpa only [same] using estimate x hx hxD
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1


namespace Child0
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



theorem result : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H1 := GoldbachMobiusCompactAllRows

end Child0

namespace Child1
-- Credit: @signal-y-observatory; adapted from Shuyue Wei, Goldbach-H1-Lean, c3b42ef70c6f1f913a284eca7aff81704585e475 (Apache-2.0).


-- GoldbachRootTransport
section
namespace GoldbachRootTransport

def bisect (e p S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if m^e ≤ p*S^e then bisect e p S k m hi else bisect e p S k lo m

/-- The lower endpoint always remains an admissible root, for any number
of bisections. No prime-by-prime root certificate is needed. -/
theorem bisect_lock (e p S k lo hi : ℕ) (hlo : lo ≤ hi)
    (hpow : lo^e ≤ p*S^e) :
    lo ≤ bisect e p S k lo hi ∧ (bisect e p S k lo hi)^e ≤ p*S^e := by
  induction k generalizing lo hi with
  | zero => exact ⟨le_rfl, hpow⟩
  | succ k ih =>
    simp only [bisect]
    split
    · rename_i h
      obtain ⟨a,b⟩ := ih ((lo+hi)/2) hi (by omega) h
      exact ⟨le_trans (by omega) a,b⟩
    · exact ih lo ((lo+hi)/2) (by omega) hpow

theorem rational_root_lock (e p S k : ℕ) (hp : 1 ≤ p) (hs : 0 < S) :
    0 < (bisect e p S k S (2*S) : ℚ)/S ∧
    ((bisect e p S k S (2*S) : ℚ)/S)^e ≤ p := by
  have hpow : S^e ≤ p*S^e := by
    calc
      S^e = 1*S^e := by simp
      _ ≤ p*S^e := Nat.mul_le_mul_right _ hp
  obtain ⟨hlo,hbound⟩ := bisect_lock e p S k S (2*S) (by omega) hpow
  have hsQ : (0:ℚ) < S := by exact_mod_cast hs
  have hrQ : (0:ℚ) < bisect e p S k S (2*S) := by exact_mod_cast (lt_of_lt_of_le hs hlo)
  refine ⟨div_pos hrQ hsQ, ?_⟩
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hsQ e)).mpr (by exact_mod_cast hbound)

theorem sqrt_lock (p S : ℕ) (hp : 2 ≤ p) (hs : 3 ≤ S) :
    1 < (Nat.sqrt (p*S^2) : ℚ)/S ∧
    ((Nat.sqrt (p*S^2) : ℚ)/S)^2 ≤ p := by
  have hstep : (S+1)^2 ≤ p*S^2 := by
    have sm := Nat.mul_le_mul_left S hs
    have hbase : (S+1)^2 ≤ 2*S^2 := by nlinarith [sm]
    exact hbase.trans (Nat.mul_le_mul_right _ hp)
  have hlo := Nat.le_sqrt'.mpr hstep
  have hhi := Nat.sqrt_le' (p*S^2)
  have hsQ : (0:ℚ) < S := by exact_mod_cast (show 0 < S by omega)
  constructor
  · apply (lt_div_iff₀ hsQ).mpr
    rw [one_mul]
    exact_mod_cast (show S < Nat.sqrt (p*S^2) by omega)
  · rw [div_pow]
    exact (div_le_iff₀ (pow_pos hsQ 2)).mpr (by exact_mod_cast hhi)

end GoldbachRootTransport
end


-- GoldbachSharedTail
section
namespace GoldbachRootTransport

/-- The bracket contains the retained endpoint even if the starting
lower endpoint did not satisfy an additional predicate. -/
theorem bisect_bracket (e p S k lo hi : ℕ) (hlo : lo ≤ hi) :
    lo ≤ bisect e p S k lo hi ∧ bisect e p S k lo hi ≤ hi := by
  induction k generalizing lo hi with
  | zero => exact ⟨le_rfl, hlo⟩
  | succ k ih =>
    simp only [bisect]
    split
    · have mhi : (lo+hi)/2 ≤ hi := by omega
      have lom : lo ≤ (lo+hi)/2 := by omega
      obtain ⟨a,b⟩ := ih ((lo+hi)/2) hi mhi
      exact ⟨lom.trans a,b⟩
    · have lom : lo ≤ (lo+hi)/2 := by omega
      have mhi : (lo+hi)/2 ≤ hi := by omega
      obtain ⟨a,b⟩ := ih lo ((lo+hi)/2) lom
      exact ⟨a,b.trans mhi⟩

/-- Increasing the target never moves the retained lower endpoint backward. -/
theorem bisect_monotone (e p q S k lo hi : ℕ)
    (hpq : p ≤ q) (hlo : lo ≤ hi) :
    bisect e p S k lo hi ≤ bisect e q S k lo hi := by
  induction k generalizing lo hi with
  | zero => exact le_rfl
  | succ k ih =>
    have mhi : (lo+hi)/2 ≤ hi := by omega
    have lom : lo ≤ (lo+hi)/2 := by omega
    by_cases h : ((lo+hi)/2)^e ≤ p*S^e
    · have hq := h.trans (Nat.mul_le_mul_right (S^e) hpq)
      simpa only [bisect, if_pos h, if_pos hq] using ih ((lo+hi)/2) hi mhi
    · by_cases hq : ((lo+hi)/2)^e ≤ q*S^e
      · have a := (bisect_bracket e p S k lo ((lo+hi)/2) lom).2
        have b := (bisect_bracket e q S k ((lo+hi)/2) hi mhi).1
        simpa only [bisect, if_neg h, if_pos hq] using a.trans b
      · simpa only [bisect, if_neg h, if_neg hq] using ih lo ((lo+hi)/2) lom

/-- Only two anchor computations; the whole half-line is covered. -/
theorem root_tail (e p : ℕ) (he : e = 38 ∨ e = 50) (hp : 131 ≤ p) :
    1100000 ≤ bisect e p 1000000 22 1000000 2000000 := by
  have step := bisect_monotone e 131 p 1000000 22 1000000 2000000 hp (by decide)
  apply le_trans _ step
  rcases he with h|h <;> subst e <;> decide +kernel

theorem sqrt_tail (p : ℕ) (hp : 131 ≤ p) :
    11000000 ≤ Nat.sqrt (p*1000000^2) := by
  apply Nat.le_sqrt'.mpr
  exact le_trans (by decide : 11000000^2 ≤ 131*1000000^2) (Nat.mul_le_mul_right _ hp)

/-- At every p≥131 the present-factor bound is strictly below one.
The value of the exponent only matters at the two checked anchors. -/
theorem present_tail (e p : ℕ) (he : e = 38 ∨ e = 50) (hp : 131 ≤ p) :
    (1 + 1 / ((Nat.sqrt (p*1000000^2) : ℚ) / 1000000)) /
      ((bisect e p 1000000 22 1000000 2000000 : ℚ) / 1000000) < 1 := by
  let a : ℚ := (Nat.sqrt (p*1000000^2) : ℚ) / 1000000
  let b : ℚ := (bisect e p 1000000 22 1000000 2000000 : ℚ) / 1000000
  have ha : 11 ≤ a := by
    dsimp [a]
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<1000000)).mpr
    norm_num
    exact_mod_cast sqrt_tail p hp
  have hb : 11/10 ≤ b := by
    dsimp [b]
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<1000000)).mpr
    norm_num
    exact_mod_cast root_tail e p he hp
  have hinv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<11) ha
  change (1 + 1/a)/b < 1
  apply (div_lt_iff₀ (show 0 < b by linarith)).mpr
  linarith

/-- A single absent-tail factor is shared by every nonnegative power t;
the exact values are preserved, not merely upper-bounded. -/
theorem cap_tail {present absent ratio scale : ℚ} (hp : present < 1)
    (hp0 : 0 ≤ present) (ha : 1 ≤ absent) (hr0 : 0 ≤ ratio) (hr : ratio ≤ 1)
    (t : ℕ) :
    (⌈max absent (present * ratio^t) * scale⌉ : ℚ) / scale =
      (⌈absent * scale⌉ : ℚ) / scale := by
  have rpow : ratio^t ≤ 1 := pow_le_one₀ hr0 hr
  have hle : present * ratio^t ≤ absent := calc
    _ ≤ present * 1 := mul_le_mul_of_nonneg_left rpow hp0
    _ = present := mul_one _
    _ ≤ absent := hp.le.trans ha
  rw [max_eq_left hle]

end GoldbachRootTransport
end


-- GoldbachMomentProducts
section
/-! Three mixed moments suffice to control the finite Euler product through 1024.
The argument applies to every allowed set of prime divisors of the target. -/
namespace GoldbachMomentProducts
open Finset

def scale : ℕ := 10^6

private abbrev bisect (p : ℕ) := GoldbachRootTransport.bisect 38 p scale

def root38 (p : ℕ) : ℚ := (bisect p 22 scale (2*scale) : ℚ) / scale

def root2 (p : ℕ) : ℚ := (Nat.sqrt (p*scale^2) : ℚ) / scale

def absent (p : ℕ) : ℚ :=
  (1 + 1/(((p:ℚ)-1)*(root2 p-1))) / (1-1/((p:ℚ)-1)^2)
def present (p : ℕ) : ℚ := (1+1/root2 p)/root38 p
def ratio (p : ℕ) : ℚ := ((p:ℚ)-2)/((p:ℚ)-1)
def oddPrimes := (Icc 3 1024).filter Nat.Prime

/-- Round a common upper bound outward to keep all product entries on the same grid. -/
def cap (p t : ℕ) : ℚ := (⌈max (absent p) (present p * ratio p ^ t) * scale⌉ : ℚ) / scale

def productCap (t : ℕ) : ℚ :=
  (15/14) * present 2 * (100/131)^t * ∏ p ∈ oddPrimes, cap p t

/-- The same absent factor is carried at every p ≥ 131. -/
def absentCap (p : ℕ) : ℚ := (⌈absent p * scale⌉ : ℚ) / scale

private theorem absent_lower (p : ℕ) (hp : 131 ≤ p) : 1 ≤ absent p := by
  have hpq : (131:ℚ) ≤ p := by exact_mod_cast hp
  have rt : 11 ≤ root2 p := by
    unfold root2 scale
    apply (le_div_iff₀ (by norm_num : (0:ℚ) < 1000000)).mpr
    norm_num
    exact_mod_cast (GoldbachRootTransport.sqrt_tail p hp)
  have sq : (1:ℚ) < ((p:ℚ)-1)^2 := by nlinarith [sq_nonneg ((p:ℚ)-131)]
  have hden : 0 < 1-1/(((p:ℚ)-1)^2) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr sq)
  have hdenle : 1-1/(((p:ℚ)-1)^2) ≤ 1 := by
    have hx : 0 ≤ (1:ℚ)/(((p:ℚ)-1)^2) := by positivity
    linarith
  have hnum : (1:ℚ) ≤ 1+1/(((p:ℚ)-1)*(root2 p-1)) := by
    have hd : 0 < ((p:ℚ)-1)*(root2 p-1) := mul_pos (by linarith) (by linarith)
    have hx : 0 ≤ 1/(((p:ℚ)-1)*(root2 p-1)) := one_div_nonneg.mpr hd.le
    linarith
  unfold absent
  apply (le_div_iff₀ hden).mpr
  simpa only [one_mul] using hdenle.trans hnum

set_option maxRecDepth 50000 in
theorem cap_tail_shared (p t : ℕ) (hp : 131 ≤ p) : cap p t = absentCap p := by
  have h := GoldbachRootTransport.present_tail 38 p (Or.inl rfl) hp
  have hh : present p < 1 := by
    simpa [present,root2,root38,bisect,scale] using h
  have hpq : (131:ℚ) ≤ p := by exact_mod_cast hp
  have hr0 : 0 ≤ ratio p := by
    unfold ratio
    exact div_nonneg (by linarith) (by linarith)
  have hr1 : ratio p ≤ 1 := by
    unfold ratio
    exact (div_le_one (by linarith)).mpr (by linarith)
  have rootPos := GoldbachRootTransport.rational_root_lock 38 p scale 22 (by omega) (by norm_num [scale])
  have rp : 0 < root38 p := by simpa [root38,bisect] using rootPos.1
  have hq : 0 ≤ root2 p := by
    unfold root2
    exact div_nonneg (by positivity) (by norm_num [scale])
  have hp0 : 0 ≤ present p := by
    unfold present
    exact div_nonneg (add_nonneg (by norm_num) (one_div_nonneg.mpr hq)) rp.le
  exact GoldbachRootTransport.cap_tail hh hp0 (absent_lower p hp) hr0 hr1 t

private def chunk (t lo hi : ℕ) : ℚ :=
  ∏ p ∈ Ico lo hi, if Nat.Prime p then cap p t else 1

private def tailChunk (lo hi : ℕ) : ℚ :=
  ∏ p ∈ Ico lo hi, if Nat.Prime p then absentCap p else 1

private theorem tail_eq (t lo hi : ℕ) (hl : 131 ≤ lo) :
    chunk t lo hi = tailChunk lo hi := by
  unfold chunk tailChunk
  apply prod_congr rfl
  intro p hp
  have hp' := hl.trans (mem_Ico.mp hp).1
  by_cases h : Nat.Prime p
  · simp only [if_pos h,cap_tail_shared p t hp']
  · simp only [if_neg h]

private theorem chunk_join (t : ℕ) {lo mid hi : ℕ} (a : lo ≤ mid) (b : mid ≤ hi) :
    chunk t lo mid * chunk t mid hi = chunk t lo hi := prod_Ico_consecutive _ a b

private theorem tail_join {lo mid hi : ℕ} (a : lo ≤ mid) (b : mid ≤ hi) :
    tailChunk lo mid * tailChunk mid hi = tailChunk lo hi := prod_Ico_consecutive _ a b

private def tailBound : ℚ :=
  (101137/100000)*(100421/100000)*(100247/100000)*(100149/100000)*
  (100118/100000)*(100081/100000)*(100066/100000)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem tail_checked : 0 ≤ tailChunk 131 1025 ∧ tailChunk 131 1025 ≤ tailBound := by
  obtain ⟨p1,u1⟩ : 0 ≤ tailChunk 131 259 ∧ tailChunk 131 259 ≤ 101137/100000 := by decide +kernel
  obtain ⟨p2,u2⟩ : 0 ≤ tailChunk 259 387 ∧ tailChunk 259 387 ≤ 100421/100000 := by decide +kernel
  obtain ⟨p3,u3⟩ : 0 ≤ tailChunk 387 515 ∧ tailChunk 387 515 ≤ 100247/100000 := by decide +kernel
  obtain ⟨p4,u4⟩ : 0 ≤ tailChunk 515 643 ∧ tailChunk 515 643 ≤ 100149/100000 := by decide +kernel
  obtain ⟨p5,u5⟩ : 0 ≤ tailChunk 643 771 ∧ tailChunk 643 771 ≤ 100118/100000 := by decide +kernel
  obtain ⟨p6,u6⟩ : 0 ≤ tailChunk 771 899 ∧ tailChunk 771 899 ≤ 100081/100000 := by decide +kernel
  obtain ⟨p7,u7⟩ : 0 ≤ tailChunk 899 1025 ∧ tailChunk 899 1025 ≤ 100066/100000 := by decide +kernel
  rw [← tail_join (by decide : 131 ≤ 899) (by decide : 899 ≤ 1025),
    ← tail_join (by decide : 131 ≤ 771) (by decide : 771 ≤ 899),
    ← tail_join (by decide : 131 ≤ 643) (by decide : 643 ≤ 771),
    ← tail_join (by decide : 131 ≤ 515) (by decide : 515 ≤ 643),
    ← tail_join (by decide : 131 ≤ 387) (by decide : 387 ≤ 515),
    ← tail_join (by decide : 131 ≤ 259) (by decide : 259 ≤ 387)]
  constructor
  · positivity
  · unfold tailBound
    gcongr

set_option maxRecDepth 50000 in
private theorem cap_from {t : ℕ} {H : ℚ}
    (hp : 0 ≤ chunk t 3 131) (hb : chunk t 3 131 ≤ H) :
    productCap t ≤ (15/14:ℚ)*1.676251*(100/131)^t*(H*tailBound) := by
  have eq : (∏ p ∈ oddPrimes, cap p t) = chunk t 3 1025 := by
    unfold oddPrimes chunk
    rw [prod_filter]
    congr
  have hs : chunk t 3 1025 = chunk t 3 131 * tailChunk 131 1025 := by
    rw [← tail_eq t 131 1025 le_rfl,chunk_join t (by decide : 3 ≤ 131) (by decide : 131 ≤ 1025)]
  have base : 0 ≤ present 2 ∧ present 2 ≤ (1.676251:ℚ) := by decide +kernel
  obtain ⟨bp,bu⟩ := base
  obtain ⟨tp,tu⟩ := tail_checked
  have H0 : 0 ≤ H := hp.trans hb
  rw [productCap,eq,hs]
  have hc : 0 ≤ (100/131:ℚ)^t := by positivity
  have a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bu (by norm_num : (0:ℚ) ≤ 15/14)) hc)
    (mul_nonneg hp tp)
  have b := mul_le_mul_of_nonneg_left (mul_le_mul hb tu tp H0)
    (show (0:ℚ) ≤ (15/14)*1.676251*(100/131)^t by positivity)
  exact a.trans b

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem caps_checked : productCap 0 ≤ 49/2 ∧ productCap 1 ≤ 83/10 ∧ productCap 2 ≤ 87/20 := by
  obtain ⟨p0,u0⟩ : 0 ≤ chunk 0 3 131 ∧ chunk 0 3 131 ≤ 1310594/100000 := by decide +kernel
  obtain ⟨p1,u1⟩ : 0 ≤ chunk 1 3 131 ∧ chunk 1 3 131 ≤ 590529/100000 := by decide +kernel
  obtain ⟨p2,u2⟩ : 0 ≤ chunk 2 3 131 ∧ chunk 2 3 131 ≤ 403886/100000 := by decide +kernel
  exact ⟨(cap_from p0 u0).trans (by norm_num [tailBound]),
    (cap_from p1 u1).trans (by norm_num [tailBound]),
    (cap_from p2 u2).trans (by norm_num [tailBound])⟩


/-- Exact root safety from the invariant, without enumerating 1023 inputs. -/
theorem roots_checked (p : ℕ) (hp : 2 ≤ p) (_hm : p ≤ 1024) :
    1 < root2 p ∧ root2 p ^ 2 ≤ p ∧ 0 < root38 p ∧ root38 p ^ 38 ≤ p := by
  have a := GoldbachRootTransport.sqrt_lock p scale hp (by norm_num [scale])
  have b := GoldbachRootTransport.rational_root_lock 38 p scale 22 (by omega) (by norm_num [scale])
  exact ⟨a.1, a.2, b.1, b.2⟩

/-- Extract the target bound from only the mass, first, and second mixed moments.
Here u = 1/H and v = J/(H*n^(1/38)). -/
theorem three_moments {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 100/131)
    (h0 : v ≤ 49/2) (h1 : v*u ≤ 83/10) (h2 : v*u^2 ≤ 87/20) :
    v < 38*(1-u) := by
  by_contra! h
  by_cases a : u ≤ 7/20
  · linarith
  by_cases b : u ≤ 3/5
  · have e := mul_le_mul_of_nonneg_right h hu
    nlinarith [mul_nonneg (show 0 ≤ u-7/20 by linarith) (show 0 ≤ 3/5-u by linarith)]
  by_cases c : u ≤ 7/10
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (3/5:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-3/5)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith),
      mul_nonneg (show 0 ≤ u-3/5 by linarith) (show 0 ≤ 7/10-u by linarith),
      mul_nonneg (show 0 ≤ u^2-(3/5)^2 by linarith) (show 0 ≤ 7/10-u by linarith)]
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (7/10:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-7/10)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith)]

end GoldbachMomentProducts
end


-- GoldbachMomentFactors
section
namespace GoldbachMomentProducts
open Finset

noncomputable def a (p : ℕ) : ℝ :=
  (1 + 1/(((p:ℝ)-1)*(Real.sqrt p-1))) / (1-1/((p:ℝ)-1)^2)
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/38:ℝ)

theorem prime_bounds (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    b p ≤ (present p : ℝ) ∧ (2 < p → a p ≤ (absent p : ℝ)) := by
  obtain ⟨rlo,rs,ulo,us⟩ := roots_checked p hp hm
  have hr : (1:ℝ) < (root2 p : ℝ) := by exact_mod_cast rlo
  have hr2 : (root2 p : ℝ)^2 ≤ p := by exact_mod_cast rs
  have hu : (0:ℝ) < (root38 p : ℝ) := by exact_mod_cast ulo
  have hu38 : (root38 p : ℝ)^38 ≤ p := by exact_mod_cast us
  have sqrt_le := (Real.le_sqrt (by linarith : 0 ≤ (root2 p : ℝ)) (by positivity : (0:ℝ) ≤ p)).2 hr2
  have rpow_le : (root38 p : ℝ) ≤ (p:ℝ)^(1/38:ℝ) := by
    calc
      _ = ((root38 p : ℝ)^38)^(1/38:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hu.le 38) hu38 (by norm_num)
  constructor
  · unfold b present
    push_cast
    apply div_le_div₀ (by positivity) _ hu rpow_le
    exact add_le_add_right (one_div_le_one_div_of_le (by linarith) sqrt_le) _
  · intro hp3
    have hpr : (2:ℝ) < p := by exact_mod_cast hp3
    have hden : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    unfold a absent
    push_cast
    apply div_le_div_of_nonneg_right _ hden.le
    apply add_le_add_right
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
def massFactor (n p : ℕ) : ℚ := if p ∣ n then ratio p else 1

private theorem term_bound (n p t : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ selected n p * (massFactor n p : ℝ)^t ∧
      selected n p * (massFactor n p : ℝ)^t ≤ (cap p t : ℝ) := by
  have hp' := mem_Icc.mp (mem_filter.mp hp).1
  have hpr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  obtain ⟨hb,ha'⟩ := prime_bounds p (by omega) hp'.2
  have ha := ha' (by omega)
  have ht : max (absent p) (present p * ratio p^t) ≤ cap p t := by
    apply (le_div_iff₀ (by norm_num [scale])).mpr
    exact Int.le_ceil _
  have rat : 0 ≤ ratio p := by
    unfold ratio
    have hpq : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hmx : selected n p * (massFactor n p : ℝ)^t ≤
      (max (absent p) (present p * ratio p^t) : ℚ) := by
    unfold selected massFactor
    split_ifs with hd
    · have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (show (0:ℝ) ≤ (ratio p : ℝ) by exact_mod_cast rat) t)
      push_cast
      exact h.trans (le_max_right _ _)
    · push_cast
      simpa using ha.trans (le_max_left _ ((present p:ℝ)*(ratio p:ℝ)^t))
  refine ⟨?_, hmx.trans (by exact_mod_cast ht)⟩
  have hq : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold selected massFactor
  split_ifs
  · unfold b
    have r : (0:ℝ) ≤ (ratio p : ℝ) := by exact_mod_cast rat
    positivity
  · simp only [Rat.cast_one, one_pow, mul_one]
    unfold a
    have den : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    apply div_nonneg _ den.le
    have hpos := mul_pos (show (0:ℝ)<p-1 by linarith) (show 0<Real.sqrt p-1 by linarith)
    positivity

/-- This holds for the actual divisibility pattern of any n, without enumerating patterns. -/
theorem product_bound (n t : ℕ) :
    (15/14:ℝ) * b 2 * (100/131:ℝ)^t *
      ∏ p ∈ oddPrimes, (selected n p * (massFactor n p : ℝ)^t) ≤ (productCap t : ℝ) := by
  have hb := (prime_bounds 2 (by decide) (by decide)).1
  have bp : 0 ≤ b 2 := by unfold b; positivity
  have hh := Finset.prod_le_prod (fun p hp => (term_bound n p t hp).1)
    (fun p hp => (term_bound n p t hp).2)
  unfold productCap
  push_cast
  have hpos := Finset.prod_nonneg (fun p hp => (term_bound n p t hp).1)
  have pp := bp.trans hb
  gcongr

noncomputable def U (n : ℕ) : ℝ := (100/131) * ∏ p ∈ oddPrimes, (massFactor n p : ℝ)
noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p

private theorem mass_bounds (n p : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ (massFactor n p : ℝ) ∧ (massFactor n p : ℝ) ≤ 1 := by
  have h := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast h
  unfold massFactor ratio
  split_ifs
  · push_cast
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · norm_num

theorem mixed_bounds (n t : ℕ) : V n * U n ^ t ≤ productCap t := by
  simpa only [V, U, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    mul_left_comm, mul_comm] using product_bound n t

theorem normalized_margin (n : ℕ) : V n < 38 * (1-U n) := by
  have u0 : (0:ℝ) ≤ U n := by
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 100/131)
    exact prod_nonneg (fun p hp => (mass_bounds n p hp).1)
  have u1 : U n ≤ 100/131 := by
    have h := Finset.prod_le_prod (fun p hp => (mass_bounds n p hp).1)
      (fun p hp => (mass_bounds n p hp).2)
    simpa [U] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100/131)
  obtain ⟨a0,a1,a2⟩ := caps_checked
  apply three_moments u0 u1
  · have h : (productCap 0 : ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr a0
    simpa using (mixed_bounds n 0).trans h
  · have h : (productCap 1 : ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K := ℝ)).mpr a1
    simpa using (mixed_bounds n 1).trans h
  · have h : (productCap 2 : ℝ) ≤ 87/20 := by simpa using (Rat.cast_le (K := ℝ)).mpr a2
    exact (mixed_bounds n 2).trans h

end GoldbachMomentProducts
end


-- GoldbachMoment50
section
/-! A fourth mixed Euler-product bound with the exponent 1/50. -/
namespace GoldbachMoment50
open Finset
open GoldbachMomentProducts hiding b present selected cap productCap mixed_bounds product_bound V

private abbrev bisect (p : ℕ) := GoldbachRootTransport.bisect 50 p scale

def root50 (p : ℕ) : ℚ := (bisect p 22 scale (2*scale) : ℚ) / scale


def present (p : ℕ) : ℚ := (1+1/root2 p)/root50 p

def cap (p t : ℕ) : ℚ := (⌈max (absent p) (present p * ratio p ^ t) * scale⌉ : ℚ) / scale

def productCap (t : ℕ) : ℚ :=
  (15/14) * present 2 * (100/131)^t * ∏ p ∈ oddPrimes, cap p t

private def chunk (lo hi : ℕ) : ℚ :=
  ∏ p ∈ (Ico lo hi), if Nat.Prime p then cap p 3 else 1

private theorem chunk_join {lo mid hi : ℕ} (a : lo ≤ mid) (b : mid ≤ hi) :
    chunk lo mid * chunk mid hi = chunk lo hi := prod_Ico_consecutive _ a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem cap_checked : productCap 3 ≤ 67/20 := by
  have eq : (∏ p ∈ oddPrimes, cap p 3) = chunk 3 1025 := by
    unfold oddPrimes chunk
    rw [prod_filter]
    congr
  have base : 0 ≤ present 2 ∧ present 2 ≤ 1.685 := by decide +kernel
  obtain ⟨bp,bu⟩ := base
  obtain ⟨p0,u0⟩ : 0 ≤ chunk 3 131 ∧ chunk 3 131 ≤ 403886/100000 := by decide +kernel
  obtain ⟨p1,u1⟩ : 0 ≤ chunk 131 259 ∧ chunk 131 259 ≤ 101137/100000 := by decide +kernel
  obtain ⟨p2,u2⟩ : 0 ≤ chunk 259 387 ∧ chunk 259 387 ≤ 100421/100000 := by decide +kernel
  obtain ⟨p3,u3⟩ : 0 ≤ chunk 387 515 ∧ chunk 387 515 ≤ 100247/100000 := by decide +kernel
  obtain ⟨p4,u4⟩ : 0 ≤ chunk 515 643 ∧ chunk 515 643 ≤ 100149/100000 := by decide +kernel
  obtain ⟨p5,u5⟩ : 0 ≤ chunk 643 771 ∧ chunk 643 771 ≤ 100118/100000 := by decide +kernel
  obtain ⟨p6,u6⟩ : 0 ≤ chunk 771 899 ∧ chunk 771 899 ≤ 100081/100000 := by decide +kernel
  obtain ⟨p7,u7⟩ : 0 ≤ chunk 899 1025 ∧ chunk 899 1025 ≤ 100066/100000 := by decide +kernel
  unfold productCap
  rw [eq,
    ← chunk_join (by decide : 3 ≤ 899) (by decide : 899 ≤ 1025),
    ← chunk_join (by decide : 3 ≤ 771) (by decide : 771 ≤ 899),
    ← chunk_join (by decide : 3 ≤ 643) (by decide : 643 ≤ 771),
    ← chunk_join (by decide : 3 ≤ 515) (by decide : 515 ≤ 643),
    ← chunk_join (by decide : 3 ≤ 387) (by decide : 387 ≤ 515),
    ← chunk_join (by decide : 3 ≤ 259) (by decide : 259 ≤ 387),
    ← chunk_join (by decide : 3 ≤ 131) (by decide : 131 ≤ 259)]
  calc
    _ ≤ (15/14:ℚ)*1.685*(100/131)^3*((403886/100000)*(101137/100000)*(100421/100000)*(100247/100000)*(100149/100000)*(100118/100000)*(100081/100000)*(100066/100000)) := by gcongr
    _ ≤ _ := by norm_num

/-- Exact root safety from the invariant, without enumerating 1023 inputs. -/
theorem roots50_checked (p : ℕ) (hp : 2 ≤ p) (_hm : p ≤ 1024) :
    1 < root2 p ∧ root2 p ^ 2 ≤ p ∧ 0 < root50 p ∧ root50 p ^ 50 ≤ p := by
  have a := GoldbachRootTransport.sqrt_lock p scale hp (by norm_num [scale])
  have b := GoldbachRootTransport.rational_root_lock 50 p scale 22 (by omega) (by norm_num [scale])
  exact ⟨a.1, a.2, b.1, b.2⟩

noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/50:ℝ)

theorem prime50_bounds (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    b p ≤ (present p : ℝ) ∧ (2 < p → a p ≤ (absent p : ℝ)) := by
  obtain ⟨rlo,rs,ulo,us⟩ := roots50_checked p hp hm
  have hr : (1:ℝ) < (root2 p : ℝ) := by exact_mod_cast rlo
  have hr2 : (root2 p : ℝ)^2 ≤ p := by exact_mod_cast rs
  have hu : (0:ℝ) < (root50 p : ℝ) := by exact_mod_cast ulo
  have hu50 : (root50 p : ℝ)^50 ≤ p := by exact_mod_cast us
  have sqrt_le := (Real.le_sqrt (by linarith : 0 ≤ (root2 p : ℝ)) (by positivity : (0:ℝ) ≤ p)).2 hr2
  have rpow_le : (root50 p : ℝ) ≤ (p:ℝ)^(1/50:ℝ) := by
    calc
      _ = ((root50 p : ℝ)^50)^(1/50:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hu.le 50) hu50 (by norm_num)
  constructor
  · unfold b present
    push_cast
    apply div_le_div₀ (by positivity) _ hu rpow_le
    exact add_le_add_right (one_div_le_one_div_of_le (by linarith) sqrt_le) _
  · exact (GoldbachMomentProducts.prime_bounds p hp hm).2

noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p

private theorem term_bound (n p t : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ selected n p * (massFactor n p : ℝ)^t ∧
      selected n p * (massFactor n p : ℝ)^t ≤ (cap p t : ℝ) := by
  have hp' := mem_Icc.mp (mem_filter.mp hp).1
  have hpr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  obtain ⟨hb,ha'⟩ := prime50_bounds p (by omega) hp'.2
  have ha := ha' (by omega)
  have ht : max (absent p) (present p * ratio p^t) ≤ cap p t := by
    apply (le_div_iff₀ (by norm_num [scale])).mpr
    exact Int.le_ceil _
  have rat : 0 ≤ ratio p := by
    unfold ratio
    have hpq : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hmx : selected n p * (massFactor n p : ℝ)^t ≤
      (max (absent p) (present p * ratio p^t) : ℚ) := by
    unfold selected massFactor
    split_ifs with hd
    · have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (show (0:ℝ) ≤ (ratio p : ℝ) by exact_mod_cast rat) t)
      push_cast
      exact h.trans (le_max_right _ _)
    · push_cast
      simpa using ha.trans (le_max_left _ ((present p:ℝ)*(ratio p:ℝ)^t))
  refine ⟨?_, hmx.trans (by exact_mod_cast ht)⟩
  have hq : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold selected massFactor
  split_ifs
  · unfold b
    have r : (0:ℝ) ≤ (ratio p : ℝ) := by exact_mod_cast rat
    positivity
  · simp only [Rat.cast_one, one_pow, mul_one]
    unfold a
    have den : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    apply div_nonneg _ den.le
    have hpos := mul_pos (show (0:ℝ)<p-1 by linarith) (show 0<Real.sqrt p-1 by linarith)
    positivity

/-- This holds for the actual divisibility pattern of any n, without enumerating patterns. -/
theorem product_bound (n t : ℕ) :
    (15/14:ℝ) * b 2 * (100/131:ℝ)^t *
      ∏ p ∈ oddPrimes, (selected n p * (massFactor n p : ℝ)^t) ≤ (productCap t : ℝ) := by
  have hb := (prime50_bounds 2 (by decide) (by decide)).1
  have bp : 0 ≤ b 2 := by unfold b; positivity
  have hh := Finset.prod_le_prod (fun p hp => (term_bound n p t hp).1)
    (fun p hp => (term_bound n p t hp).2)
  unfold productCap
  push_cast
  have hpos := Finset.prod_nonneg (fun p hp => (term_bound n p t hp).1)
  have pp := bp.trans hb
  gcongr

noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p

theorem mixed_bounds (n t : ℕ) : V n * U n ^ t ≤ productCap t := by
  simpa only [V, U, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    mul_left_comm, mul_comm] using product_bound n t


theorem mixed_three (n : ℕ) : V n * U n ^ 3 ≤ 67/20 := by
  apply (mixed_bounds n 3).trans
  simpa using (Rat.cast_le (K := ℝ)).mpr cap_checked

end GoldbachMoment50
end


-- GoldbachPrimeTail
section
namespace GoldbachPrimeTail
open Finset

noncomputable def absent (x : ℝ) :=
  (1+1/((x-1)*(Real.sqrt x-1)))/(1-1/(x-1)^2)

noncomputable def present (x : ℝ) :=
  (1+1/Real.sqrt x)/x^(1/38:ℝ)

private theorem absent_le {x : ℝ} (hx : 1024 ≤ x) :
    absent x ≤ 1+2/(x*Real.sqrt x) := by
  set s := Real.sqrt x
  have hs : 32 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq : s^2 = x := Real.sq_sqrt (by linarith)
  have sx : 0 < x-1 := by linarith
  have tx : 0 < x-2 := by linarith
  have ss : 0 < s-1 := by linarith
  have xp : 0 < x := by linarith
  have sp : 0 < s := by linarith
  have zn : 1 - 1/(x-1)^2 ≠ 0 := by
    apply ne_of_gt
    have : 1/(x-1)^2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
    linarith
  change (1+1/((x-1)*(s-1)))/(1-1/(x-1)^2) ≤ _
  have eq : (1+1/((x-1)*(s-1)))/(1-1/(x-1)^2) =
      1+(x+s-2)/((s-1)*x*(x-2)) := by
    apply (div_eq_iff zn).mpr
    field_simp [sx.ne',ss.ne',xp.ne',tx.ne']
    ring
  rw [eq]
  apply add_le_add_right
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpoly : (x+s-2)*s ≤ 2*(s-1)*(x-2) := by
    rw [← hsq]
    nlinarith [mul_nonneg ss.le (show 0 ≤ s^2-2*s-4 by nlinarith [sq_nonneg (s-2)])]
  nlinarith only [mul_le_mul_of_nonneg_left hpoly xp.le]

private theorem present_le {x : ℝ} (hx : 1024 ≤ x) : present x ≤ 1 := by
  have xp : 0 < x := by linarith
  have hs : 32 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs' : 0 < Real.sqrt x := by linarith
  have hr : 33/32 ≤ x^((38:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) xp.le (by norm_num)).mpr
    exact le_trans (by norm_num : (33/32:ℝ)^(38:ℝ) ≤ 1024) hx
  apply (div_le_one (Real.rpow_pos_of_pos xp _)).mpr
  rw [one_div (38:ℝ)]
  apply le_trans _ hr
  have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) hs)
  linarith

private noncomputable def balance (x : ℝ) := 1 - 2/Real.sqrt x

private theorem balance_bounds {x : ℝ} (hx : 1023 ≤ x) :
    14/15 ≤ balance x ∧ balance x ≤ 1 := by
  have hs : 30 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have sp : 0 < Real.sqrt x := by linarith
  unfold balance
  constructor
  · have h : 2/Real.sqrt x ≤ 1/15 := by
      apply (div_le_iff₀ sp).mpr
      linarith
    linarith
  · exact sub_le_self _ (by positivity)

private theorem balance_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    balance x ≤ balance y := by
  unfold balance
  gcongr

private theorem factor_step {x : ℝ} (hx : 1025 ≤ x) :
    max (absent x) (present x) * balance (x-2) ≤ balance x := by
  have h0 : 1023 ≤ x-2 := by linarith
  set s := Real.sqrt x
  set t := Real.sqrt (x-2)
  have sp : 0 < s := Real.sqrt_pos.2 (by linarith)
  have tp : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hs : s^2 = x := Real.sq_sqrt (by linarith)
  have ht : t^2 = x-2 := Real.sq_sqrt (by linarith)
  have le : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  have z : s*(s-t) ≥ 1 := by nlinarith [sq_nonneg (s-t)]
  have diff : 1/(x*s) ≤ 1/t-1/s := by
    rw [← hs]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right z sp.le, le]
  have xp : 0 < x := by linarith
  have hm : max (absent x) (present x) ≤ 1 + 2/(x*s) :=
    max_le (absent_le (by linarith)) ((present_le (by linarith)).trans (by
      have : 0 ≤ 2/(x*s) := by positivity
      linarith))
  obtain ⟨hB,hB1⟩ := balance_bounds h0
  have hB0 : 0 ≤ balance (x-2) := by linarith
  have err := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 2/(x*s) by
    positivity)
  calc
    _ ≤ (1+2/(x*s))*balance (x-2) := mul_le_mul_of_nonneg_right hm hB0
    _ ≤ balance (x-2)+2/(x*s) := by linarith only [err]
    _ ≤ balance x := by
      change 1-2/t+2/(x*s) ≤ 1-2/s
      simp only [div_eq_mul_inv] at diff ⊢
      linarith only [diff]

private theorem partial_bound {S : Finset ℕ} (hS : ∀ p ∈ S, 1024 < p ∧ Odd p)
    (N : ℕ) (hN : 1023 ≤ N) (hmax : ∀ p ∈ S, p ≤ N) :
    ∏ p ∈ S, max (absent p) (present p) ≤ (15/14)*balance N := by
  induction S using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [prod_empty]
    have := (balance_bounds (show (1023:ℝ) ≤ N by exact_mod_cast hN)).1
    linarith
  | insert a S hlt ih =>
    have ha := hS a (mem_insert_self ..)
    have apos : 1025 ≤ a := ha.1
    have haN := hmax a (mem_insert_self ..)
    have bound := ih (fun p hp => hS p (mem_insert_of_mem hp)) (a-2) (by omega)
      (fun p hp => by obtain ⟨_,x,hx⟩ := hS p (mem_insert_of_mem hp)
                      obtain ⟨y,hy⟩ := ha.2
                      have := hlt p hp
                      omega)
    have step := factor_step (x := (a:ℝ)) (by exact_mod_cast apos)
    have eqn : ((a-2:ℕ):ℝ) = (a:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [eqn] at bound
    have pos : 0 ≤ max (absent a) (present a) := by
      apply le_trans _ (le_max_right ..)
      unfold present
      positivity
    rw [prod_insert (show a ∉ S by intro h; exact (hlt a h).false)]
    calc
      _ ≤ max (absent a) (present a) * (15/14 * balance ((a:ℝ)-2)) :=
        mul_le_mul_of_nonneg_left bound pos
      _ ≤ 15/14 * balance (a:ℝ) := by linarith only [step]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply balance_mono (by positivity)
        exact_mod_cast haN

/-- Uniform bound on any finite tail in the prime-factor certificate. -/
theorem product_le (S : Finset ℕ) (hS : ∀ p ∈ S, 1024 < p ∧ Odd p) :
    ∏ p ∈ S, max (absent p) (present p) ≤ 15/14 := by
  let N := max 1023 (S.sup id)
  have hN : 1023 ≤ N := le_max_left ..
  have b := partial_bound hS N hN (fun p hp => (Finset.le_sup (f:=id) hp).trans (le_max_right ..))
  have := (balance_bounds (show (1023:ℝ) ≤ N by exact_mod_cast hN)).2
  linarith

end GoldbachPrimeTail
end


-- GoldbachEulerKernel
section
namespace GoldbachEulerKernel

open ArithmeticFunction Finset
open scoped ArithmeticFunction

/-- Divide each Dirichlet coefficient by its index. -/
noncomputable def twist (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => f d / d, by simp⟩

theorem twist_mul (f g : ArithmeticFunction ℝ) : twist (f*g) = twist f * twist g := by
  ext d
  change (f*g) d / (d:ℝ) = _
  rw [mul_apply, Finset.sum_div, mul_apply]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨hd,_⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  change f ab.1 * g ab.2 / d = (f ab.1 / ab.1) * (g ab.2 / ab.2)
  rw [← hd, Nat.cast_mul]
  ring

theorem twist_one : twist (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  change (1 : ArithmeticFunction ℝ) n / n = _
  by_cases hn : n = 1 <;> simp [hn]

/-- The exact coprimality-filtered coefficient from the card. -/
noncomputable def target (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime n then (moebius d : ℝ)/Nat.totient d else 0, by simp⟩

noncomputable def mobiusOverId := twist (moebius : ArithmeticFunction ℝ)

private noncomputable def scaledTarget (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (d:ℝ) * target n d, by simp⟩

private theorem unscale (n : ℕ) : twist (scaledTarget n) = target n := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  change (d:ℝ)*target n d/d = target n d
  field_simp

/-- The signed Euler kernel in the convolution against the ordinary Möbius sum. -/
noncomputable def kernel (n : ℕ) :=
  twist ((zeta : ArithmeticFunction ℝ) * scaledTarget n)

theorem factorization (n : ℕ) : mobiusOverId * kernel n = target n := by
  rw [mobiusOverId, kernel, ← twist_mul, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul, unscale]

@[simp] theorem mobiusOverId_apply (d : ℕ) : mobiusOverId d = (moebius d : ℝ)/d := rfl

@[simp] theorem target_apply (n d : ℕ) :
    target n d = if d.Coprime n then (moebius d : ℝ)/Nat.totient d else 0 := rfl

theorem target_multiplicative (n : ℕ) : (target n).IsMultiplicative := by
  constructor
  · simp
  intro a b hab
  simp only [target_apply, Nat.coprime_mul_iff_left, Nat.totient_mul hab,
    isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul, Nat.cast_mul]
  split_ifs <;> first | tauto | ring

private theorem scaledTarget_multiplicative (n : ℕ) : (scaledTarget n).IsMultiplicative := by
  constructor
  · change ((1:ℕ):ℝ) * target n 1 = 1
    simp [(target_multiplicative n).map_one]
  intro a b hab
  change ((a*b:ℕ):ℝ) * target n (a*b) = _
  rw [Nat.cast_mul, (target_multiplicative n).map_mul_of_coprime hab]
  change _ = ((a:ℝ)*target n a) * ((b:ℝ)*target n b)
  ring

theorem twist_multiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (twist f).IsMultiplicative := by
  constructor
  · change f 1 / ((1:ℕ):ℝ) = 1
    simp [hf.map_one]
  intro a b hab
  change f (a*b) / ((a*b:ℕ):ℝ) = (f a / a)*(f b / b)
  rw [Nat.cast_mul,hf.map_mul_of_coprime hab]
  ring

theorem kernel_multiplicative (n : ℕ) : (kernel n).IsMultiplicative :=
  twist_multiplicative (isMultiplicative_zeta.natCast.mul (scaledTarget_multiplicative n))

private theorem scaledTarget_prime_pow (n p k : ℕ) (hp : p.Prime) :
    scaledTarget n (p^(k+2)) = 0 := by
  change ((p^(k+2):ℕ):ℝ) * target n _ = 0
  simp [moebius_apply_prime_pow hp (show k+2 ≠ 0 by omega),
    show k+2 ≠ 1 by omega]

theorem kernel_prime_pow (n p k : ℕ) (hp : p.Prime) :
    kernel n (p^(k+1)) =
      if p ∣ n then 1/(p:ℝ)^(k+1) else -1/((p:ℝ)^(k+1)*(p-1:ℝ)) := by
  change ((zeta : ArithmeticFunction ℝ) * scaledTarget n) (p^(k+1)) / _ = _
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, pow_one, scaledTarget_prime_pow n p _ hp,
    Finset.sum_const_zero, zero_add, Nat.cast_pow]
  have hone := (scaledTarget_multiplicative n).map_one
  rw [hone]
  have he : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p.totient : ℝ) = p-1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  change ((p:ℝ) * target n p + 1)/_ = _
  rw [target_apply, moebius_apply_prime hp, ht]
  by_cases hd : p ∣ n
  · simp [hp.coprime_iff_not_dvd,hd]
  · simp only [hp.coprime_iff_not_dvd,hd,not_false_eq_true,if_true,if_false,
      Int.cast_neg,Int.cast_one]
    field_simp [sub_ne_zero.mpr hh.ne', he]
    ring

end GoldbachEulerKernel
end


-- GoldbachEulerProduct
section
namespace GoldbachEulerProduct
open ArithmeticFunction GoldbachEulerKernel Finset Filter

/-- Numerator common to the positive prime powers in a local Euler factor. -/
noncomputable def coeff (n p : ℕ) : ℝ := if p ∣ n then 1 else -1/((p:ℝ)-1)

noncomputable def moment (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |kernel n d| * Real.sqrt d, by simp⟩

@[simp] theorem moment_apply (n d : ℕ) : moment n d = |kernel n d| * Real.sqrt d := rfl

theorem moment_mult (n : ℕ) : (moment n).IsMultiplicative := by
  constructor
  · simp [(kernel_multiplicative n).map_one]
  intro a b hab
  simp only [moment_apply, (kernel_multiplicative n).map_mul_of_coprime hab,
    abs_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem kernel_power (n p k : ℕ) (hp : p.Prime) :
    kernel n (p^(k+1)) = coeff n p * ((p:ℝ)⁻¹)^(k+1) := by
  rw [kernel_prime_pow n p k hp, coeff, inv_pow]
  split_ifs <;> simp [div_eq_mul_inv, mul_inv_rev]

private theorem sqrt_power (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x^k) = (Real.sqrt x)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hx _),ih,pow_succ]

private theorem moment_power (n p k : ℕ) (hp : p.Prime) :
    moment n (p^(k+1)) = |coeff n p| * ((Real.sqrt p)⁻¹)^(k+1) := by
  rw [moment_apply, kernel_power n p k hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)⁻¹)^(k+1)),
    Nat.cast_pow, sqrt_power _ (Nat.cast_nonneg p), mul_assoc, ← mul_pow]
  rw [mul_comm (p:ℝ)⁻¹, ← div_eq_mul_inv, Real.sqrt_div_self]

theorem geometricFactor (f : ℕ → ℝ) (z c : ℝ) (hz : 1 < z)
    (h1 : f 0 = 1) (hpow : ∀ k, f (k+1) = c*(z⁻¹)^(k+1)) :
    HasSum f (1+c/(z-1)) := by
  have hz0 := zero_lt_one.trans hz
  have hinv : z⁻¹ < 1 := (inv_lt_one₀ hz0).mpr hz
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hz0.le) hinv).mul_left (c*z⁻¹)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, h1]
  have funEq : (fun k => f (k+1)) = fun i => c*z⁻¹*z⁻¹^i := by
    funext k
    rw [hpow,pow_succ]
    ring
  rw [funEq]
  have valEq : 1+c/(z-1)-1 = c*z⁻¹*(1-z⁻¹)⁻¹ := by
    field_simp [hz0.ne',sub_ne_zero.mpr hz.ne',ne_of_gt (sub_pos.mpr hinv)]
    ring
  rwa [valEq]

theorem local_mass (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => kernel n (p^e)) (1 + coeff n p / ((p:ℝ)-1)) :=
  geometricFactor _ _ _ (by exact_mod_cast hp.one_lt)
    (by simp [(kernel_multiplicative n).map_one]) (kernel_power n p · hp)

noncomputable def excess (n p : ℕ) : ℝ := |coeff n p| / (Real.sqrt p - 1)

theorem local_moment (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => moment n (p^e)) (1 + excess n p) :=
  geometricFactor _ _ _ (by have hs := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by exact_mod_cast hp.one_lt : (1:ℝ)<p); simpa using hs)
    (by simp [(kernel_multiplicative n).map_one]) (moment_power n p · hp)

theorem summable_excess (n : ℕ) (hn : n ≠ 0) : Summable (excess n) := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 4
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max (n+1) 4)] with p hp
  have hpn : n < p := by omega
  have h4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have hdiv : ¬ p ∣ n := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt hpn
  have hs2 : 2 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) h0.le).mpr (by nlinarith)
  have powEq : (p:ℝ) ^ (-(3/2:ℝ)) = 1 / ((p:ℝ)*Real.sqrt p) := by
    rw [Real.rpow_neg h0.le, ← one_div,Real.sqrt_eq_rpow,
      show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num,Real.rpow_add h0,Real.rpow_one]
  simp only [Real.norm_eq_abs, excess, coeff, if_neg hdiv, abs_div, abs_neg, abs_one,
    abs_of_pos h1, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (p:ℝ)-1), powEq]
  have hs1 : 0 < Real.sqrt (p:ℝ)-1 := by linarith
  rw [div_div]
  field_simp [h1.ne',hs1.ne',h0.ne',(Real.sqrt_pos.2 h0).ne']
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (show 0 ≤ Real.sqrt (p:ℝ)-2 by linarith)]

theorem summable_moment (n : ℕ) (hn : n ≠ 0) : Summable (moment n) := by
  let g := moment n
  have hg (d : ℕ) : 0 ≤ g d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpNonneg {p : ℕ} (hp : p.Prime) : 0 ≤ excess n p :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)))
  have normg (d : ℕ) : ‖g d‖ = g d := by rw [Real.norm_eq_abs,abs_of_nonneg (hg _)]
  have hpSum {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ => ‖g (p^e)‖) := by
    simp_rw [normg]; exact (local_moment n p hp).summable
  let ex : ℕ → ℝ := fun p => if p.Prime then excess n p else 0
  have ex0 (p) : 0 ≤ ex p := by dsimp [ex]; split_ifs with hp; exacts [hpNonneg hp,le_rfl]
  have exsum : Summable ex := by
    have hs := (summable_excess n hn).norm
    apply Summable.of_nonneg_of_le ex0 _ hs
    intro p; rw [Real.norm_eq_abs]
    dsimp [ex]; split_ifs <;> first | exact le_abs_self _ | exact abs_nonneg _
  apply summable_of_sum_range_le hg (c := Real.exp (∑' p, ex p))
  intro N
  have smooth := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (moment_mult n).map_one (moment_mult n).map_mul_of_coprime hpSum N).2
  have hind := hasSum_subtype_iff_indicator.mp smooth
  calc
    (∑ i ∈ range N, g i) = ∑ i ∈ range N, N.smoothNumbers.indicator g i := by
      apply sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · subst i; simp [Set.indicator,g]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hi0) (mem_range.mp hi))]
    _ ≤ ∑' i, N.smoothNumbers.indicator g i := hind.summable.sum_le_tsum _
      (fun _ _ => Set.indicator_nonneg (fun i _ => hg i) _)
    _ = _ := hind.tsum_eq
    _ = ∏ p ∈ N.primesBelow, (1 + ex p) := by
      refine prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primesBelow hp
      simpa [g,ex,hpp] using (local_moment n p hpp).tsum_eq
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, ex p) := Real.prod_one_add_le_exp_sum _ ex0
    _ ≤ _ := Real.exp_le_exp.mpr (exsum.sum_le_tsum _ (fun p _ => ex0 p))

/-- Positive-index convention of the card's convolution. -/
theorem summable_shifted_moment (n : ℕ) (hn : n ≠ 0) :
    Summable (fun k : ℕ => |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) := by
  simpa [moment_apply] using (summable_nat_add_iff 1).mpr (summable_moment n hn)

theorem summable_abs_kernel (n : ℕ) (hn : n ≠ 0) : Summable (fun d => |kernel n d|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (summable_moment n hn)
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd))

/-- Local mass factor of the signed arithmetic kernel. -/
noncomputable def massFactor (n p : ℕ) : ℝ :=
  if p ∣ n then (p:ℝ)/(p-1) else 1-1/((p:ℝ)-1)^2

theorem mass_eq (n p : ℕ) (hp : p.Prime) :
    1+coeff n p/((p:ℝ)-1) = massFactor n p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold coeff massFactor
  split_ifs <;> field_simp [sub_ne_zero.mpr h.ne'] <;> ring

theorem mass_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => massFactor n p) (∑' k : ℕ, kernel n (k+1)) := by
  have hs : Summable (fun d => ‖kernel n d‖) := by simpa [Real.norm_eq_abs] using summable_abs_kernel n hn
  have ht := (kernel_multiplicative n).eulerProduct_hasProd hs
  have hu := hs.of_norm.tsum_eq_zero_add
  simp only [ArithmeticFunction.map_zero,zero_add] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, kernel n ((p:ℕ)^e)) = fun p : Nat.Primes => massFactor n p :=
    funext fun p : Nat.Primes => (local_mass n p p.2).tsum_eq.trans (mass_eq n p p.2)
  rwa [eqfun] at ht

/-- Local square-root-moment factor, ready for the explicit Euler-product estimate. -/
noncomputable def momentFactor (n p : ℕ) : ℝ :=
  if p ∣ n then Real.sqrt p / (Real.sqrt p-1)
  else 1+1/(((p:ℝ)-1)*(Real.sqrt p-1))

theorem moment_eq (n p : ℕ) (hp : p.Prime) :
    1+excess n p = momentFactor n p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hpR
  unfold momentFactor excess coeff
  split_ifs <;> simp only [abs_one,abs_div,abs_neg,abs_of_pos (sub_pos.mpr hpR)]
    <;> field_simp [sub_ne_zero.mpr hs.ne',sub_ne_zero.mpr hpR.ne']
  ring

theorem moment_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => momentFactor n p)
      (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) := by
  have hs := summable_moment n hn
  have ht := (moment_mult n).eulerProduct_hasProd hs.norm
  have hu := hs.tsum_eq_zero_add
  simp only [moment_apply, ArithmeticFunction.map_zero, zero_add,
    Nat.cast_add, Nat.cast_one] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, moment n ((p:ℕ)^e)) = fun p : Nat.Primes => momentFactor n p :=
    funext fun p : Nat.Primes => (local_moment n p p.2).tsum_eq.trans (moment_eq n p p.2)
  rwa [eqfun] at ht

end GoldbachEulerProduct
end


-- GoldbachEulerMoment
section
/-! Euler-product estimates with a variable exponent charged to the prime divisors of the target. -/
namespace GoldbachEulerMoment
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor b selected V
open GoldbachEulerProduct hiding mass_eq

noncomputable def b (r : ℝ) (p : ℕ) :=
  (1+1/Real.sqrt p)/(p:ℝ)^r

noncomputable def selected (r : ℝ) (n p : ℕ) := if p ∣ n then b r p else a p

noncomputable def V (r : ℝ) (n : ℕ) :=
  (15/14:ℝ) * b r 2 * ∏ p ∈ oddPrimes, selected r n p

private noncomputable def charge (r : ℝ) (n p : ℕ) : ℝ :=
  if p ∣ n then (p:ℝ)^r else 1

private theorem factor_pos (n p : ℕ) (he : Even n) (hp : p.Prime) :
    0 < massFactor n p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hd : p ∣ n
  · simp [massFactor,hd]; apply div_pos <;> linarith
  · have p3 : 3 ≤ p := by
      have h := even_iff_two_dvd.mp he
      have := hp.two_le
      by_contra! h3
      exact hd ((show p=2 by omega) ▸ h)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast p3
    rw [massFactor, if_neg hd]
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
    nlinarith [sq_nonneg ((p:ℝ)-2)]

private theorem selected_pos (r : ℝ) (n p : ℕ) (he : Even n) (hp : p.Prime) :
    0 ≤ selected r n p := by
  have h0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) h0
  have hm := (factor_pos n p he hp).le
  unfold selected
  split_ifs with h
  · unfold b; positivity
  · rw [massFactor, if_neg h] at hm
    unfold a
    apply div_nonneg _ hm
    have : 0 < ((p:ℝ)-1)*(Real.sqrt p-1) := mul_pos (by linarith) (by linarith)
    positivity

private theorem factorization (r : ℝ) (n p : ℕ) (he : Even n) (hp : p.Prime) :
    momentFactor n p = selected r n p * charge r n p * massFactor n p := by
  have h0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) h0
  have hmass := factor_pos n p he hp
  unfold momentFactor selected charge massFactor at *
  by_cases hd : p ∣ n
  · simp only [hd,if_true,b]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne']
    have hsq := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
    field_simp [sub_ne_zero.mpr hs.ne', (by linarith : Real.sqrt p ≠ 0),
      sub_ne_zero.mpr h0.ne']
    nlinarith [congrArg (fun x : ℝ => x*(Real.sqrt p-1)) hsq]
  · simp only [hd,if_false,mul_one,a] at *
    rw [div_mul_cancel₀ _ hmass.ne']

private theorem charges_le {r : ℝ} (hr : 0 ≤ r) (n N : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ N.primesBelow, charge r n p) ≤ (n:ℝ)^r := by
  let T := N.primesBelow.filter (· ∣ n)
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1,
      (mem_filter.mp hp).2,hn⟩
  have hdiv := dvd_trans (prod_dvd_prod_of_subset T n.primeFactors id sub) (Nat.prod_primeFactors_dvd n)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
  simp only [charge, ← prod_filter]
  rw [Real.finsetProd_rpow _ (fun p:ℕ => (p:ℝ)) (by intros; positivity)]
  apply Real.rpow_le_rpow (prod_nonneg (by intros; positivity)) _ hr
  change (∏ i ∈ T, (i:ℝ)) ≤ (n:ℝ)
  rw [← Nat.cast_prod]
  exact_mod_cast hle

private theorem selected_prod_le {r : ℝ} (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n N : ℕ) (he : Even n) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, selected r n p) ≤ V r n := by
  let small := insert 2 oddPrimes
  have sub : small ⊆ N.primesBelow := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    · obtain ⟨hm,hpr⟩ := mem_filter.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by have := (mem_Icc.mp hm).2; omega,hpr⟩
  have tail_prop (p : ℕ) (hp : p ∈ N.primesBelow \ small) : 1024 < p ∧ Odd p := by
    obtain ⟨hpr,hout⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesBelow hpr
    have hne : p ≠ 2 := by rintro rfl; exact hout (mem_insert_self ..)
    have gr : 1024 < p := by
      by_contra! h
      apply hout
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pr.two_le; omega,h⟩,pr⟩
    exact ⟨gr,pr.odd_of_ne_two hne⟩
  have tail := GoldbachPrimeTail.product_le (N.primesBelow \ small) tail_prop
  have hle : (∏ p ∈ N.primesBelow \ small, selected r n p) ≤ 15/14 := by
    apply le_trans _ tail
    apply prod_le_prod (fun p hp => selected_pos r n p he
      (Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1))
    intro p hp
    unfold selected
    split_ifs
    · exact large p (tail_prop p hp).1
    · exact le_max_left ..
  have h2 : 2 ∉ oddPrimes := by simp [oddPrimes]
  rw [← prod_sdiff sub (f := selected r n)]
  have h := mul_le_mul_of_nonneg_right hle (prod_nonneg
    (fun p hp => selected_pos r n p he (Nat.prime_of_mem_primesBelow (sub hp))))
  apply h.trans_eq
  simp only [small,prod_insert h2,V]
  rw [show selected r n 2 = b r 2 by simp [selected,even_iff_two_dvd.mp he]]
  ring

/-- Bound every sufficiently long finite prefix using the prime powers charged to n. -/
theorem prefix_bound {r : ℝ} (hr : 0 ≤ r) (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V r n * (n:ℝ)^r * ∏ p ∈ N.primesBelow, massFactor n p := by
  have e : (∏ p ∈ N.primesBelow, momentFactor n p) =
      ∏ p ∈ N.primesBelow, selected r n p * charge r n p * massFactor n p :=
    prod_congr rfl (fun p hp => factorization r n p he (Nat.prime_of_mem_primesBelow hp))
  rw [e,prod_mul_distrib,prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p hp =>
    (factor_pos n p he (Nat.prime_of_mem_primesBelow hp)).le))
  apply mul_le_mul (selected_prod_le large n N he hN) (charges_le hr n N hn)
  · apply prod_nonneg; intro p hp; unfold charge; split_ifs <;> positivity
  · exact (prod_nonneg (fun p hp => selected_pos r n p he (Nat.prime_of_mem_primesBelow hp))).trans
      (selected_prod_le large n N he hN)

private theorem prefix_limit (f : ℕ → ℝ) (x : ℝ) (h : HasProd (fun p : Nat.Primes => f p) x) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, f p) atTop (nhds x) := by
  have hNat := ((Nat.Primes.hasProd_iff_hasProd_ite f).mp h).tendsto_prod_nat
  simpa only [Nat.primesBelow,prod_filter] using hNat

/-- The moment bound for the actual Euler kernel. -/
theorem numerator {r : ℝ} (hr : 0 ≤ r) (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V r n * (n:ℝ)^r * ∑' k : ℕ, kernel n (k+1) := by
  apply le_of_tendsto_of_tendsto
    (prefix_limit _ _ (moment_hasProd n hn))
    ((tendsto_const_nhds (x := V r n * (n:ℝ)^r)).mul
      (prefix_limit _ _ (mass_hasProd n hn)))
  filter_upwards [eventually_ge_atTop 1025] with N hN
  exact prefix_bound hr large n N he hn hN

end GoldbachEulerMoment
end


-- GoldbachNumerator50
section
namespace GoldbachNumerator50
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor b selected V
open GoldbachMoment50
open GoldbachEulerProduct hiding mass_eq

private theorem present_le_absent (p : ℕ) (hp : 1024 < p) :
    b p ≤ GoldbachPrimeTail.absent p := by
  have hx : (1024:ℝ) ≤ p := by exact_mod_cast hp.le
  have hs : 32 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have xp : 0 < (p:ℝ) := by linarith
  have hr : 33/32 ≤ (p:ℝ)^((50:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) xp.le (by norm_num)).mpr
    exact le_trans (by norm_num : (33/32:ℝ)^(50:ℝ) ≤ 1024) hx
  have hb : b p ≤ 1 := by
    apply (div_le_one (Real.rpow_pos_of_pos xp _)).mpr
    rw [one_div (50:ℝ)]
    apply le_trans _ hr
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) hs
    linarith
  apply hb.trans
  unfold GoldbachPrimeTail.absent
  have hsq : 1 < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hspos : 0 < (p:ℝ)-1 := by linarith
  have hden := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hspos)).mpr hsq)
  apply (le_div_iff₀ hden).mpr
  have ha := one_div_nonneg.mpr (mul_pos hspos (show 0 < Real.sqrt p-1 by linarith)).le
  have hb := one_div_nonneg.mpr (sq_nonneg ((p:ℝ)-1))
  linarith

private theorem large (p : ℕ) (hp : 1024 < p) :
    GoldbachEulerMoment.b (1/50:ℝ) p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p) :=
  (present_le_absent p hp).trans (le_max_left ..)

theorem prefix_bound (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V n * (n:ℝ)^(1/50:ℝ) * ∏ p ∈ N.primesBelow, massFactor n p :=
  GoldbachEulerMoment.prefix_bound (by norm_num : (0:ℝ) ≤ 1/50) large n N he hn hN

theorem numerator (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V n * (n:ℝ)^(1/50:ℝ) * ∑' k : ℕ, kernel n (k+1) :=
  GoldbachEulerMoment.numerator (by norm_num : (0:ℝ) ≤ 1/50) large n he hn

end GoldbachNumerator50
end


-- MomentBridge
section
/-!
# Explicit scalar estimates for the truncated Goldbach main term

The two cutoff-dependent inequalities bound the scalar multiplier in the
convolution error. The final theorem spells out the separate hypotheses on
that convolution and on its Euler-factor moment.
-/

namespace GoldbachMomentBridge

theorem propagate {c T C D : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hD : T ≤ D)
    (hC : 0 ≤ C) (hbase : 4 ≤ Real.log T)
    (hcheck : c*(T+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log T) < Real.sqrt T) :
    c*(D+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log D) < Real.sqrt D := by
  let t := D/T
  have ht : 1 ≤ t := (one_le_div hT).2 hD
  have ht0 : 0 < t := by linarith
  have hDt : D = T*t := by dsimp [t]; field_simp
  have hDpos : 0 < D := lt_of_lt_of_le hT hD
  have hpow : (D+1)^(4/57 : ℝ) ≤ (T+1)^(4/57 : ℝ)*t^(4/57 : ℝ) := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ T+1) ht0.le]
    apply Real.rpow_le_rpow (by linarith) _ (by norm_num)
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1/4 : ℝ))
  rw [Real.log_rpow ht0] at hlog
  have hQ : 1 ≤ t^(1/4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hB : 4 * Real.sqrt 2 ≤ C+Real.sqrt 2*Real.log T := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ Real.log T - 4 by linarith)]
  have hscale : C+Real.sqrt 2*Real.log D ≤ (C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ) := by
    rw [hDt,Real.log_mul hT.ne' ht0.ne']
    nlinarith [mul_nonneg (show 0 ≤ t^(1/4 : ℝ)-1 by linarith)
        (show 0 ≤ C+Real.sqrt 2*Real.log T-4*Real.sqrt 2 by linarith),
      mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ 4*(t^(1/4 : ℝ)-1)-Real.log t by linarith)]
  have hcombo : t^(4/57 : ℝ)*t^(1/4 : ℝ) ≤ Real.sqrt t := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hBnonneg : 0 ≤ C+Real.sqrt 2*Real.log T := by positivity [show 0 ≤ Real.log T by linarith]
  have hscaleNonneg : 0 ≤ (C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ) := by positivity
  calc
    _ ≤ c*((T+1)^(4/57 : ℝ)*t^(4/57 : ℝ))*((C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ)) := by
      apply le_trans (mul_le_mul_of_nonneg_left hscale (show 0 ≤ c*(D+1)^(4/57 : ℝ) by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hscaleNonneg
    _ = (c*(T+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log T))*(t^(4/57 : ℝ)*t^(1/4 : ℝ)) := by ring
    _ ≤ _ * Real.sqrt t := mul_le_mul_of_nonneg_left hcombo (by positivity)
    _ < Real.sqrt T * Real.sqrt t := mul_lt_mul_of_pos_right hcheck (Real.sqrt_pos.2 ht0)
    _ = Real.sqrt D := by rw [hDt,Real.sqrt_mul hT.le]


theorem fractionPower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^4 ≤ b^57) : a^(4/57 : ℝ) ≤ b := by
  have hh := Real.rpow_le_rpow (show 0 ≤ a^4 by positivity) h (by norm_num : (0:ℝ) ≤ 1/57)
  rw [← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul hb] at hh
  norm_num at hh ⊢
  convert hh using 1

theorem logLower (T : ℝ) (h : (2:ℝ)^8 ≤ T) : 4 ≤ Real.log T := by
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,Real.log_two_gt_d9]

private theorem sqrtTwoUpper : Real.sqrt 2 ≤ (142:ℝ)/100 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem baseSmall :
    38*((10000000:ℝ)+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log 10000000)<Real.sqrt 10000000 := by
  have hp : ((10000000:ℝ)+1)^(4/57:ℝ) ≤ 13/4 := fractionPower (by norm_num) (by norm_num) (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<10000000) (by norm_num : (10000000:ℝ) ≤ 2^24)
  rw [Real.log_pow] at hl
  norm_num at hl
  have h17 : Real.log 10000000 ≤ 17 := by linarith only [hl, Real.log_two_lt_d9]
  have hs : (3160:ℝ) ≤ Real.sqrt 10000000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ 38*(13/4 : ℝ)*(1+142/100*17) := by
      gcongr
      exact sqrtTwoUpper
    _ < 3160 := by norm_num
    _ ≤ _ := hs

private theorem baseLarge :
    38*((20000000:ℝ)+1)^(4/57:ℝ)*(779/100+Real.sqrt 2*Real.log 20000000)<Real.sqrt 20000000 := by
  have hp : ((20000000:ℝ)+1)^(4/57:ℝ) ≤ 10/3 := fractionPower (by norm_num) (by norm_num) (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<20000000) (by norm_num : (20000000:ℝ) ≤ 2^25)
  rw [Real.log_pow] at hl
  norm_num at hl
  have h18 : Real.log 20000000 ≤ 18 := by linarith only [hl, Real.log_two_lt_d9]
  have hs : (4470:ℝ) ≤ Real.sqrt 20000000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ 38*(10/3 : ℝ)*(779/100+142/100*18) := by
      gcongr
      exact sqrtTwoUpper
    _ < 4470 := by norm_num
    _ ≤ _ := hs

theorem scalarSmall {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D)<Real.sqrt D :=
  propagate (by norm_num) (by norm_num) hD (by norm_num) (logLower _ (by norm_num)) baseSmall

/-- Reserve one tenth of the mass margin for a finite prefix correction. -/
theorem scalarSmallReserve {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D) < (9/10)*Real.sqrt D := by
  have base : (169/4:ℝ)*((10000000:ℝ)+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log 10000000)
      < Real.sqrt 10000000 := by
    have hp : ((10000000:ℝ)+1)^(4/57:ℝ) ≤ 31/10 :=
      fractionPower (by norm_num) (by norm_num) (by norm_num)
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<10000000^3)
      (by norm_num : (10000000:ℝ)^3 ≤ 2^70)
    rw [Real.log_pow,Real.log_pow] at hl
    norm_num at hl
    have hlog : Real.log 10000000 ≤ 81/5 := by linarith only [hl,Real.log_two_lt_d9]
    have hs : (3160:ℝ) ≤ Real.sqrt 10000000 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc
      _ ≤ (169/4:ℝ)*(31/10)*(1+(142/100)*(81/5)) := by gcongr; exact sqrtTwoUpper
      _ < 3160 := by norm_num
      _ ≤ _ := hs
  have h := propagate (by norm_num : 0 ≤ (169/4:ℝ)) (by norm_num) hD
    (by norm_num) (logLower _ (by norm_num)) base
  have hr := Real.sqrt_pos.mpr (show 0 < D by linarith)
  linarith only [h,hr]

/-- Abel summation allows a uniform smoothed bound 3 on the first analytic branch. -/
theorem scalarThree {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(3+Real.sqrt 2*Real.log D) < Real.sqrt D := by
  have h := scalarSmallReserve hD
  have l := Real.log_le_log (by positivity : (0:ℝ)<2^20)
    (show (2:ℝ)^20 ≤ D by norm_num; linarith)
  rw [Real.log_pow] at l
  norm_num at l
  have hl : (13:ℝ) ≤ Real.log D := by linarith only [l,Real.log_two_gt_d9]
  have hs : (4/3:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have mul := mul_le_mul hs hl (by norm_num : (0:ℝ) ≤ 13) (Real.sqrt_nonneg 2)
  have ratio : 9*(3+Real.sqrt 2*Real.log D) ≤ 10*(1+Real.sqrt 2*Real.log D) := by linarith
  have w : 0 ≤ 38*(D+1)^(4/57:ℝ) := by positivity [show 0 ≤ D by linarith]
  have bound := mul_le_mul_of_nonneg_left ratio w
  linarith only [bound,h]

theorem scalarLarge {D : ℝ} (hD : 20000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(779/100+Real.sqrt 2*Real.log D)<Real.sqrt D :=
  propagate (by norm_num) (by norm_num) hD (by norm_num) (logLower _ (by norm_num)) baseLarge

/-- The scalar estimate turns a moment bound and a convolution error bound into the desired strict inequality. -/
theorem mainTerm_of_bounds {D C M H J : ℝ} (hD : 0 < D) (hH : 1 < H)
    (hC : 0 ≤ C+Real.sqrt 2*Real.log D)
    (hscalar : 38*(D+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D)
    (hmoment : J ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (herror : |M-H| ≤ J*(C+Real.sqrt 2*Real.log D)/Real.sqrt D) : 1 < M := by
  have hroot := Real.sqrt_pos.2 hD
  have hh := mul_lt_mul_of_pos_left hscalar (sub_pos.mpr hH)
  have hj := mul_le_mul_of_nonneg_right hmoment hC
  have hb : J*(C+Real.sqrt 2*Real.log D)/Real.sqrt D < H-1 := by
    apply (div_lt_iff₀ hroot).2
    linarith only [hh,hj]
  have hab := abs_lt.mp (lt_of_le_of_lt herror hb)
  linarith only [hab.1]

/-- Convert the two scalar Möbius bounds into a weighted convolution error.
The index k represents the positive divisor k+1. -/
theorem convolutionError {D C : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → Real.sqrt y*|A y| ≤ Real.sqrt 2)
    (hB : ∀ y, 0 < y → y ≤ D → Real.sqrt y*|B y-1| ≤ C)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| *Real.sqrt ((k:ℝ)+1))*(C+Real.sqrt 2*Real.log D)/Real.sqrt D := by
  have hDpos : 0 < D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  let Y : ℕ → ℝ := fun k => D/((k:ℝ)+1)
  let mass : ℕ → ℝ := fun k => |h k| *Real.sqrt ((k:ℝ)+1)
  let err : ℕ → ℝ := fun k => h k*(B (Y k)-Real.log D*A (Y k))-h k
  let K := (C+Real.sqrt 2*Real.log D)/Real.sqrt D
  have hbound (k : ℕ) : |err k| ≤ mass k*K := by
    have hkp : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hy : 0 < Y k := div_pos hDpos hkp
    have hyl : Y k ≤ D := by
      dsimp [Y]
      exact div_le_self hDpos.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have ha := hA _ hy hyl
    have hb := hB _ hy hyl
    have hyroot : 0 < Real.sqrt (Y k) := Real.sqrt_pos.2 hy
    have he : |(B (Y k)-1)-Real.log D*A (Y k)| ≤ (C+Real.sqrt 2*Real.log D)/Real.sqrt (Y k) := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul, abs_of_nonneg hlog, le_div_iff₀ hyroot]
      nlinarith [mul_le_mul_of_nonneg_right ha hlog]
    have hfactor : err k = h k*((B (Y k)-1)-Real.log D*A (Y k)) := by dsimp [err]; ring
    rw [hfactor, abs_mul]
    apply (mul_le_mul_of_nonneg_left he (abs_nonneg (h k))).trans_eq
    dsimp [mass,K,Y]
    rw [Real.sqrt_div hDpos.le]
    field_simp [(Real.sqrt_pos.2 hDpos).ne', (Real.sqrt_pos.2 hkp).ne']
  have hmajor : Summable (fun k => mass k*K) := hs.mul_right K
  have hsumerr : Summable err := Summable.of_norm_bounded hmajor (by simpa [Real.norm_eq_abs] using hbound)
  have hsumh : Summable h := by
    apply Summable.of_norm_bounded hs
    intro k
    rw [Real.norm_eq_abs]
    apply le_mul_of_one_le_right (abs_nonneg _)
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hterm : (fun k => h k*(B (Y k)-Real.log D*A (Y k))) = fun k => err k+h k := by
    funext k
    dsimp [err]; ring
  change |(∑' k, h k*(B (Y k)-Real.log D*A (Y k)))-∑' k, h k| ≤ _
  rw [hterm, hsumerr.tsum_add hsumh, add_sub_cancel_right]
  calc
    _ ≤ ∑' k, |err k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumerr.norm
    _ ≤ ∑' k, mass k*K := (by simpa only [Real.norm_eq_abs] using hsumerr.norm : Summable (fun k => |err k|)).tsum_mono hmajor hbound
    _ = _ := by rw [tsum_mul_right]; dsimp [K,mass]; ring

/-- Closing criterion after the arithmetic main term has been identified with its convolution. -/
theorem mainTerm_of_convolution {D C M H : ℝ} (hD : 1 ≤ D) (hH : 1 < H)
    (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → Real.sqrt y * |A y| ≤ Real.sqrt 2)
    (hB : ∀ y, 0 < y → y ≤ D → Real.sqrt y * |B y-1| ≤ C)
    (hs : Summable (fun k : ℕ => |h k| * Real.sqrt ((k:ℝ)+1)))
    (heuler : H = ∑' k, h k)
    (hconv : M = ∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1))))
    (hmoment : (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1)) ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (hscalar : 38*(D+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D) : 1 < M := by
  have hC : 0 ≤ C := (mul_nonneg (Real.sqrt_nonneg 1) (abs_nonneg _)).trans (hB 1 zero_lt_one hD)
  apply mainTerm_of_bounds (by linarith : 0 < D) hH
    (add_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hD))) hscalar hmoment
  rw [heuler,hconv]
  exact convolutionError hD A B h hA hB hs


end GoldbachMomentBridge
end


-- GoldbachConvolution
section
namespace GoldbachConvolution
open Finset ArithmeticFunction

/-- Summatory function of the arithmetic factor, zero below 1. -/
noncomputable def A (u : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 ⌊x⌋₊, u j

/-- Its logarithmically smoothed summatory function. -/
noncomputable def B (u : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 ⌊x⌋₊, u j * Real.log (x / j)

noncomputable def weighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => f m * Real.log m, by simp⟩

@[simp] theorem weighted_apply (f : ArithmeticFunction ℝ) (m : ℕ) :
    weighted f m = f m * Real.log m := rfl

theorem weighted_convolution (f g : ArithmeticFunction ℝ) :
    weighted (f*g) = weighted f * g + f * weighted g := by
  ext n
  simp only [weighted_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨x,y⟩ hp => ?_
  have hxy := Nat.mem_divisorsAntidiagonal.mp hp
  change x*y = n ∧ n ≠ 0 at hxy
  have hx : x ≠ 0 := by rintro rfl; apply hxy.2; simpa using hxy.1.symm
  have hy : y ≠ 0 := by rintro rfl; apply hxy.2; simpa using hxy.1.symm
  rw [← hxy.1, Nat.cast_mul, Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring

/-- Finite weighted Dirichlet convolution, with the *real* quotient inside B. -/
theorem finite_convolution (u h : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑ r ∈ Ioc 0 D, h r * (B u ((D:ℝ)/r) - Real.log D * A u ((D:ℝ)/r)) := by
  have fold : (∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑ d ∈ Ioc 0 D, weighted (h*u) d := by rw [mul_comm h u]; rfl
  rw [fold, weighted_convolution]
  simp only [ArithmeticFunction.add_apply, sum_add_distrib, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rw [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hrpos,hrle⟩ := mem_Ioc.mp hr
  have hrR : (r:ℝ) ≠ 0 := by positivity
  have hDR : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hrpos.trans_le hrle))
  simp only [weighted_apply, B, A, Nat.floor_div_eq_div, mul_sum]
  rw [← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjR : (j:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hj).1)
  rw [Real.log_div (div_ne_zero hDR hrR) hjR, Real.log_div hDR hrR]
  ring

/-- The finite identity as a sum over k+1. Terms with k ≥ D vanish identically. -/
theorem tsum_convolution (u h : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑' k : ℕ, h (k+1) * (B u ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A u ((D:ℝ)/((k:ℝ)+1))) := by
  rw [finite_convolution, tsum_eq_sum (s := range D)]
  · have interval : Ioc 0 D = Ico 1 (D+1) := by ext t; simp; omega
    rw [interval, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_add, Nat.cast_one]
  · intro k hk
    have hlt : D < k+1 := by simp at hk; omega
    have hfloor : ⌊(D:ℝ) / ((k:ℝ)+1)⌋₊ = 0 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.floor_div_eq_div]
      exact Nat.div_eq_of_lt hlt
    simp [B,A,hfloor]

/-- Instantiates the original filtered sum when the arithmetic kernel factorization holds. -/
theorem filtered_mainTerm (n D : ℕ) (u h : ArithmeticFunction ℝ)
    (hfactor : ∀ d, (u*h) d =
      if d.Coprime n then (moebius d : ℝ)/(Nat.totient d : ℝ) else 0) :
    -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) =
      ∑' k : ℕ, h (k+1) * (B u ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A u ((D:ℝ)/((k:ℝ)+1))) := by
  rw [← tsum_convolution, sum_filter]
  congr 1
  have interval : Icc 1 D = Ioc 0 D := by ext d; simp; omega
  rw [interval]
  refine sum_congr rfl fun d _ => ?_
  rw [hfactor]
  split <;> ring

open GoldbachEulerKernel

/-- Exact, unconditional convolution expansion of the public catalogue main term. -/
theorem mainTerm_eq_tsum (n D : ℕ) :
    -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) =
      ∑' k : ℕ, kernel n (k+1) * (B mobiusOverId ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A mobiusOverId ((D:ℝ)/((k:ℝ)+1))) := by
  apply filtered_mainTerm
  intro d
  rw [factorization, target_apply]

/-- Square-root scalar and moment bounds now suffice directly for the literal sum.
The mass H and the kernel are fixed by n rather than free arithmetic assumptions. -/
theorem mainTerm_gt_one {n D : ℕ} {C : ℝ} (hD : 1 ≤ D)
    (hH : 1 < ∑' k : ℕ, kernel n (k+1))
    (hA : ∀ y : ℝ, 0 < y → y ≤ D → Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2)
    (hB : ∀ y : ℝ, 0 < y → y ≤ D → Real.sqrt y * |B mobiusOverId y - 1| ≤ C)
    (hs : Summable (fun k : ℕ => |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)))
    (hmoment : (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      ((∑' k : ℕ, kernel n (k+1))-1)*38*((D:ℝ)+1)^(4/57:ℝ))
    (hscalar : 38*((D:ℝ)+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  apply GoldbachMomentBridge.mainTerm_of_convolution (by exact_mod_cast hD) hH
      (A mobiusOverId) (B mobiusOverId) (fun k => kernel n (k+1)) hA hB hs rfl
      (mainTerm_eq_tsum n D) hmoment hscalar

end GoldbachConvolution
end


-- GoldbachAlternatingHarmonic
section
namespace GoldbachAlternatingHarmonic
open Finset MeasureTheory intervalIntegral

noncomputable def S (u : ℝ) : ℝ :=
  ∑ k ∈ range ⌊u⌋₊, (-1:ℝ)^k / ((k:ℝ)+1)

private noncomputable def remainder (n : ℕ) :=
  ∫ t : ℝ in 0..1, (-t)^n/(1+t)

private theorem integrable_term (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => (-t)^n/(1+t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
  linarith [hx.1]

private theorem remainder_zero : remainder 0 = Real.log 2 := by
  unfold remainder
  simp only [pow_zero,one_div]
  have changeVar := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => t⁻¹) 1
  rw [changeVar,integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

private theorem step (k : ℕ) :
    remainder k - remainder (k+1) = (-1:ℝ)^k/((k:ℝ)+1) := by
  rw [remainder,remainder, ←intervalIntegral.integral_sub (integrable_term _) (integrable_term _)]
  calc
    _ = ∫ t : ℝ in 0..1, (-1:ℝ)^k*t^k := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      have d : 1+t ≠ 0 := by linarith [ht.1]
      change (-t)^k/(1+t) - (-t)^(k+1)/(1+t) = (-1:ℝ)^k*t^k
      rw [pow_succ, ←mul_pow]
      field_simp
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; simp; ring

private theorem sum_remainder (n : ℕ) :
    Real.log 2 - ∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1) = remainder n := by
  induction n with
  | zero => simp [remainder_zero]
  | succ n ih => rw [sum_range_succ]; linarith only [step n,ih]

theorem log_two_sub_S {u : ℝ} (hu : 0 < u) : |Real.log 2-S u| ≤ 1/u := by
  let n := ⌊u⌋₊
  change |Real.log 2-∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1)| ≤ _
  rw [sum_remainder]
  have a : |remainder n| ≤ ∫ t : ℝ in 0..1, t^n := by
    unfold remainder
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ ((continuous_id.pow _).intervalIntegrable ..)
    filter_upwards with t
    intro ht
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht.1
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg ht0,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ 1+t)]
    exact div_le_self (pow_nonneg ht0 _) (by linarith)
  refine a.trans ?_
  rw [integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  exact one_div_le_one_div_of_le hu (Nat.lt_floor_add_one u).le

/-- The endpoint improvement follows by the chord bound for 1/(1+t) on [0,1]. -/
theorem log_two_sub_S_sharp {u : ℝ} (hu : 1 ≤ u) : |Real.log 2-S u| ≤ (2/3)/u := by
  let n := ⌊u⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hu)
  have up : 0 < u := by linarith
  change |Real.log 2-∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1)| ≤ _
  rw [sum_remainder]
  have ip (k : ℕ) : IntervalIntegrable (fun t : ℝ => t^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable ..
  have maj : |remainder n| ≤ ∫ t : ℝ in 0..1,t^n-(1/2)*t^(n+1) := by
    unfold remainder
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _
      ((ip n).sub ((ip (n+1)).const_mul _))
    filter_upwards with t
    intro ht
    have h0 : 0 ≤ t := ht.1.le
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg h0,
      abs_of_nonneg (show 0≤1+t by linarith)]
    apply (div_le_iff₀ (show 0<1+t by linarith)).mpr
    have h := mul_nonneg (pow_nonneg h0 n) (mul_nonneg h0 (sub_nonneg.mpr ht.2))
    rw [pow_succ]; nlinarith only [h]
  rw [intervalIntegral.integral_sub (ip n) ((ip (n+1)).const_mul _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow] at maj
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_succ] at maj
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply maj.trans
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2/3) up (Nat.lt_floor_add_one u).le)
  dsimp [n] at nn ⊢
  field_simp
  nlinarith

end GoldbachAlternatingHarmonic
end


-- GoldbachAlternatingCancellation
section
namespace GoldbachAlternatingCancellation
open ArithmeticFunction Finset GoldbachEulerKernel GoldbachConvolution GoldbachAlternatingHarmonic

private def spike : ArithmeticFunction ℝ :=
  ⟨fun d => (if d=1 then 1 else 0) - (if d=2 then 2 else 0),by norm_num⟩

private theorem spike_apply (d : ℕ) : spike d = (if d=1 then 1 else 0) - (if d=2 then 2 else 0) := rfl

/-- Twisting the period-two Dirichlet coefficients divides their index into each term. -/
noncomputable def alternating : ArithmeticFunction ℝ := twist ((zeta : ArithmeticFunction ℝ)*spike)

theorem alternating_apply (n : ℕ) (hn : 0<n) :
    alternating n = (-1:ℝ)^(n-1)/(n:ℝ) := by
  change ((zeta : ArithmeticFunction ℝ)*spike) n / (n:ℝ) = _
  rw [coe_zeta_mul_apply]
  simp only [spike_apply,sum_sub_distrib,Finset.sum_ite_eq',Nat.mem_divisors,one_dvd]
  congr 1
  by_cases he : 2 ∣ n
  · have odd : Odd (n-1) := by obtain ⟨j,h⟩ := he; exact ⟨j-1,by omega⟩
    norm_num [he,odd.neg_one_pow,hn.ne']
  · have even : Even (n-1) := by
      use (n-1)/2
      omega
    simp [he,even.neg_one_pow,hn.ne']

theorem A_alternating (x : ℝ) : A alternating x = S x := by
  unfold A S
  rw [show Ioc 0 ⌊x⌋₊ = Ico 1 (⌊x⌋₊+1) by ext; simp;omega,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  apply sum_congr rfl
  intro k _
  rw [alternating_apply _ (by omega)]
  simp

theorem alternating_mul : alternating * mobiusOverId = twist spike := by
  rw [mul_comm,alternating,mobiusOverId,←twist_mul,←mul_assoc,coe_moebius_mul_coe_zeta,one_mul]

/-- The smoothed sum of a Dirichlet convolution, valid for nonintegral real cutoffs. -/
theorem B_mul (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 < x) :
    B (g*f) x = ∑ k ∈ Ioc 0 ⌊x⌋₊, g k * B f (x/k) := by
  have H : B (g*f) x = Real.log x * ∑ d ∈ Ioc 0 ⌊x⌋₊, (g*f) d -
      ∑ d ∈ Ioc 0 ⌊x⌋₊, weighted (g*f) d := by
    rw [B,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [Real.log_div hx.ne' (by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hd).1)),weighted_apply]
    ring
  rw [H,weighted_convolution]
  simp only [ArithmeticFunction.add_apply,sum_add_distrib,sum_Ioc_mul_eq_sum_sum]
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hr : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hk).1)
  simp only [B,Nat.floor_div_natCast,weighted_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hd).1)
  rw [Real.log_div (div_ne_zero hx.ne' hr) hdR,Real.log_div hx.ne' hr]
  ring

theorem alternating_B_function {x : ℝ} (hx : 2≤x) :
    ∑ k ∈ Ioc 0 ⌊x⌋₊, alternating k * B mobiusOverId (x/k) = Real.log 2 := by
  rw [←B_mul _ _ (by linarith),alternating_mul,B]
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have one : 1 ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨by decide,by omega⟩
  have two : 2 ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨by decide,hf⟩
  have e (d : ℕ) : twist spike d * Real.log (x/d) =
      (if d=1 then Real.log x else 0) - (if d=2 then Real.log (x/2) else 0) := by
    change spike d/d * _ = _
    rw [spike_apply]
    by_cases u : d=1 <;> by_cases v : d=2 <;> simp_all
  simp only [e,sum_sub_distrib,sum_ite_eq',one,two,if_true]
  rw [Real.log_div (by linarith) (by norm_num)]
  ring

theorem alternating_B {x : ℝ} (hx : 2≤x) :
    ∑ k ∈ Ioc 0 ⌊x⌋₊, ((-1:ℝ)^(k-1)/(k:ℝ)) * B mobiusOverId (x/k) = Real.log 2 := by
  rw [← alternating_B_function hx]
  exact sum_congr rfl fun k hk => by rw [alternating_apply k (mem_Ioc.mp hk).1]

end GoldbachAlternatingCancellation
end


-- GoldbachAlternatingConvolution
section
namespace GoldbachAlternatingConvolution
open Finset MeasureTheory GoldbachConvolution
open scoped Interval

private theorem expand (f : ArithmeticFunction ℝ) {s z : ℝ} (hs : 0 ≤ s) (hz : s ≤ z) :
    A f s = ∑ j ∈ Ioc 0 ⌊z⌋₊, if (j:ℝ) ≤ s then f j else 0 := by
  rw [A,← sum_filter]
  congr 1
  ext j
  simp only [mem_Ioc,mem_filter]
  rw [← Nat.le_floor_iff hs]
  have h := Nat.floor_mono hz
  omega

private theorem inv_ii {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    IntervalIntegrable (fun u : ℝ => u⁻¹) volume b x := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_inv₀.mono
  rw [Set.uIcc_of_le bx]
  exact fun u hu => ne_of_gt (bp.trans_le hu.1)

private theorem ind_ii {s : Set ℝ} {b x : ℝ} {F : ℝ → ℝ}
    (h : IntervalIntegrable F volume b x) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator F) volume b x :=
  intervalIntegrable_iff.mpr (h.def'.indicator hs)

private noncomputable def up (f : ArithmeticFunction ℝ) (x : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Set.Iic (x/j)).indicator (fun u => f j*u⁻¹)

private theorem up_eq (f : ArithmeticFunction ℝ) {x b u : ℝ} (bp : 0 < b) (bx : b ≤ x)
    (bu : b ≤ u) :
    A f (x/u)/u = ∑ j ∈ Ioc 0 ⌊x/b⌋₊, up f x j u := by
  have ux := bp.trans_le bu
  rw [expand f (div_nonneg (bp.trans_le bx).le ux.le)
    (div_le_div_of_nonneg_left (bp.trans_le bx).le bp bu),sum_div]
  apply sum_congr rfl
  intro j hj
  have jp : 0 < (j:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).1
  have hiff : (j:ℝ) ≤ x/u ↔ u ≤ x/j := by
    rw [le_div_iff₀ ux,le_div_iff₀ jp,mul_comm]
  simp only [up,Set.indicator_apply,Set.mem_Iic,hiff]
  split_ifs <;> simp [div_eq_mul_inv]

theorem summatory_ii (f : ArithmeticFunction ℝ) {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)/u) volume b x := by
  let s := Ioc 0 ⌊x/b⌋₊
  have good (j : ℕ) : IntervalIntegrable (up f x j) volume b x :=
    ind_ii ((inv_ii bp bx).const_mul _) measurableSet_Iic
  apply IntervalIntegrable.congr (f := ∑ j ∈ s,up f x j) _ (IntervalIntegrable.sum _ (fun j _ => good j))
  intro u hu
  rw [Set.uIoc_of_le bx] at hu
  simpa only [Finset.sum_apply,s] using (up_eq f bp bx hu.1.le).symm

/-- Integrating the ordinary summatory function against du/u produces its logarithmic smoothing. -/
theorem summatory_integral (f : ArithmeticFunction ℝ) {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    (∫ u in b..x, A f (x/u)/u) = B f (x/b) := by
  let s := Ioc 0 ⌊x/b⌋₊
  calc
    _ = ∫ u in b..x, ∑ j ∈ s,up f x j u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le bx] at hu
      exact up_eq f bp bx hu.1
    _ = ∑ j ∈ s, ∫ u in b..x,up f x j u := intervalIntegral.integral_finsetSum
      (fun j _ => ind_ii ((inv_ii bp bx).const_mul _) measurableSet_Iic)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨jp,jb⟩ := mem_Ioc.mp hj
      have jp' : (0:ℝ) < j := by exact_mod_cast jp
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
      have hlow : b ≤ x/j := by
        have hs : (j:ℝ) ≤ x/b := (Nat.le_floor_iff (div_nonneg (bp.trans_le bx).le bp.le)).mp jb
        rw [le_div_iff₀ bp] at hs
        exact (le_div_iff₀ jp').mpr ((mul_comm b _).trans_le hs)
      have hhi : x/j ≤ x := div_le_self (bp.trans_le bx).le j1
      change (∫ u in b..x, (Set.Iic (x/j)).indicator (fun t => f j*t⁻¹) u) = _
      trans ∫ t in b..(x/j), f j*t⁻¹
      · exact intervalIntegral.integral_indicator (f := fun t => f j*t⁻¹)
          (show x/j ∈ Set.Icc b x from ⟨hlow,hhi⟩)
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos bp (bp.trans_le hlow)]
      congr 2
      ring

private theorem lower_integral {F : ℝ → ℝ} {b c x : ℝ} (bc : b ≤ c) (cx : c ≤ x)
    (hi : IntervalIntegrable F volume b x) :
    (∫ u in b..x,(Set.Ici c).indicator F u) = ∫ u in c..x,F u := by
  have i := ind_ii hi (measurableSet_Ici (a := c))
  have i0 : Set.uIcc b c ⊆ Set.uIcc b x := by
    rw [Set.uIcc_of_le bc,Set.uIcc_of_le (bc.trans cx)]
    exact Set.Icc_subset_Icc le_rfl cx
  have i1 : Set.uIcc c x ⊆ Set.uIcc b x := by
    rw [Set.uIcc_of_le cx,Set.uIcc_of_le (bc.trans cx)]
    exact Set.Icc_subset_Icc bc le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (i.mono_set i0) (i.mono_set i1)]
  have z : (∫ u in b..c,(Set.Ici c).indicator F u) = ∫ _ in b..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le bc
    intro u hu
    exact Set.indicator_of_notMem (not_le.mpr hu.2) _
  rw [z,intervalIntegral.integral_zero,zero_add]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le cx] at hu
  exact Set.indicator_of_mem hu.1 _

private noncomputable def low (f g : ArithmeticFunction ℝ) (x : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Set.Ici (j:ℝ)).indicator (fun u => g j * (A f (x/u)/u))

private theorem low_eq (f g : ArithmeticFunction ℝ) {x u : ℝ} (up : 0 ≤ u) (ux : u ≤ x) :
    A f (x/u)*A g u/u = ∑ j ∈ Ioc 0 ⌊x⌋₊,low f g x j u := by
  rw [expand g up ux,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [low,Set.indicator_apply,Set.mem_Ici]
  split_ifs <;> ring

theorem product_ii (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)*A g u/u) volume 1 x := by
  let s := Ioc 0 ⌊x⌋₊
  have good (j : ℕ) : IntervalIntegrable (low f g x j) volume 1 x :=
    ind_ii ((summatory_ii f (by norm_num) hx).const_mul _) measurableSet_Ici
  apply IntervalIntegrable.congr (f := ∑ j ∈ s,low f g x j) _ (IntervalIntegrable.sum _ (fun j _ => good j))
  intro u hu
  rw [Set.uIoc_of_le hx] at hu
  simpa only [Finset.sum_apply,s] using (low_eq f g (show 0≤u by linarith only [hu.1]) hu.2).symm

/-- The finite Mellin convolution of two summatory functions on a compact logarithmic interval. -/
theorem integral_mellin (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in (1:ℝ)..x, A f (x/u)*A g u/u) =
      ∑ j ∈ Ioc 0 ⌊x⌋₊, g j*B f (x/j) := by
  let s := Ioc 0 ⌊x⌋₊
  calc
    _ = ∫ u in (1:ℝ)..x, ∑ j ∈ s,low f g x j u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact low_eq f g (by linarith only [hu.1]) hu.2
    _ = ∑ j ∈ s, ∫ u in (1:ℝ)..x,low f g x j u := intervalIntegral.integral_finsetSum
      (fun j _ => ind_ii ((summatory_ii f (by norm_num) hx).const_mul _) measurableSet_Ici)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨jp,jb⟩ := mem_Ioc.mp hj
      have jp' : (0:ℝ) < j := by exact_mod_cast jp
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
      have jx : (j:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp jb
      rw [low, lower_integral j1 jx ((summatory_ii f (by norm_num) hx).const_mul _),
        intervalIntegral.integral_const_mul,summatory_integral f jp' jx]

/-- Integrability of the difference kernel used in the alternating harmonic identity. -/
theorem error_ii (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)*(c-A g u)/u) volume 1 x := by
  apply IntervalIntegrable.congr (f := fun u => c*(A f (x/u)/u) - A f (x/u)*A g u/u) _
    (((summatory_ii f (by norm_num) hx).const_mul c).sub (product_ii f g hx))
  intro u _; ring

/-- Subtracting the Mellin convolution inside the integral isolates its error. -/
theorem error_integral (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    (∫ u in (1:ℝ)..x, A f (x/u)*(c-A g u)/u) =
      c*B f x - ∑ j ∈ Ioc 0 ⌊x⌋₊,g j*B f (x/j) := by
  calc
    _ = ∫ u in (1:ℝ)..x, c*(A f (x/u)/u) - A f (x/u)*A g u/u := by
      apply intervalIntegral.integral_congr
      intro u _; ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((summatory_ii f (by norm_num) hx).const_mul _) (product_ii f g hx),
        intervalIntegral.integral_const_mul,summatory_integral f (by norm_num) hx,
        div_one,integral_mellin f g hx]

open GoldbachEulerKernel GoldbachAlternatingHarmonic GoldbachAlternatingCancellation

/-- The logarithmically smoothed Möbius error is exactly an integral against the
remainder of the alternating harmonic series. -/
theorem alternating_identity {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2*(B mobiusOverId x-1) =
      ∫ u in (1:ℝ)..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u := by
  have h := error_integral mobiusOverId alternating (show 1 ≤ x by linarith) (Real.log 2)
  simp only [A_alternating,alternating_B_function hx] at h
  rw [h]
  ring

theorem alternating_integrable {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => A mobiusOverId (x/u)*(Real.log 2-S u)/u) volume 1 x := by
  simpa only [A_alternating] using error_ii mobiusOverId alternating hx (Real.log 2)

end GoldbachAlternatingConvolution
end


-- GoldbachCutoff
section
namespace GoldbachCutoff

def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

/-- An exact bound for the moving integer cutoff, including fourth-root jumps. -/
theorem cube_lt (n : ℕ) (hn : 0 < n) : n ^ 3 < (cutoff n + 1) ^ 8 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have qfour : q ^ 4 ≤ n := calc
    q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ n := Nat.sqrt_le' _
  have bound : n < (cutoff n + 1)^2 * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    exact Nat.lt_succ_sqrt' _
  have h : n^3 * n < (cutoff n + 1)^8 * n := calc
    n^3 * n = n^4 := by ring
    _ < ((cutoff n + 1)^2 * q)^4 := Nat.pow_lt_pow_left bound (by decide)
    _ = (cutoff n + 1)^8 * q^4 := by ring
    _ ≤ (cutoff n + 1)^8 * n := Nat.mul_le_mul_left _ qfour
  exact Nat.lt_of_mul_lt_mul_right h

theorem min_cutoff {n : ℕ} (hn : 50000 < n) : 57 ≤ cutoff n := by
  by_contra! h
  have h1 := cube_lt n (by omega)
  have h2 := Nat.pow_le_pow_left (show cutoff n + 1 ≤ 57 by omega) 8
  have h3 := Nat.pow_le_pow_left (show 50001 ≤ n by omega) 3
  omega

/-- Below the large-n branch the literature's logarithmic error is inactive. -/
theorem middle_cutoff {n : ℕ} (hn : n ≤ 10^25) : cutoff n < 10^12 := by
  unfold cutoff
  apply Nat.sqrt_lt'.mpr
  by_cases hs : n < 10^24
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num at hs ⊢; omega)
  · have lo : 10^24 ≤ n := by omega
    have hq := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt lo)
    have hcalc : Nat.sqrt (Nat.sqrt (10^24)) = 10^6 := by decide +kernel
    rw [hcalc] at hq
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have hh := Nat.mul_le_mul_left ((10^12)^2) hq
    omega

end GoldbachCutoff
end


-- GoldbachMainTerm
section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachCutoff

noncomputable def mainTerm (n : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ))

end GoldbachMiddle

namespace GoldbachCardReduction
open GoldbachCutoff GoldbachMiddle

/-- Finite cutoff verification required by the complete argument. -/
def FiniteCutoffs : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → cutoff n < 10^7 → 1 < mainTerm n

end GoldbachCardReduction
end


-- GoldbachNumerator
section
namespace GoldbachNumerator
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor
open GoldbachEulerProduct hiding mass_eq

private theorem large (p : ℕ) (_hp : 1024 < p) :
    GoldbachEulerMoment.b (1/38:ℝ) p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p) :=
  le_max_right ..

theorem prefix_bound (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V n * (n:ℝ)^(1/38:ℝ) * ∏ p ∈ N.primesBelow, massFactor n p :=
  GoldbachEulerMoment.prefix_bound (by norm_num : (0:ℝ) ≤ 1/38) large n N he hn hN

theorem numerator (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V n * (n:ℝ)^(1/38:ℝ) * ∑' k : ℕ, kernel n (k+1) :=
  GoldbachEulerMoment.numerator (by norm_num : (0:ℝ) ≤ 1/38) large n he hn

end GoldbachNumerator
end


-- GoldbachSingularSeries
section
namespace GoldbachSingularSeries
open Finset Filter

/-- The j-th possible odd prime is 2*(j+1)+1. -/
def factor (j : ℕ) : ℚ :=
  if Nat.Prime (2*(j+1)+1) then 1 - 1/(4*((j:ℚ)+1)^2) else 1

def partialProduct (N : ℕ) : ℚ := 2 * ∏ j ∈ range N, factor j

private theorem factor_bounds (n : ℕ) :
    1 - 1/(4*((n:ℚ)+1)^2) ≤ factor n ∧ factor n ≤ 1 := by
  unfold factor
  split <;> constructor <;> first | rfl | exact sub_le_self _ (by positivity)

/-- Explicit bounds for every partial Euler product from the prime 37 on. -/
theorem partial_bounds (N : ℕ) (hN : 19 ≤ N) :
    131/100 + 67/(200*(N:ℚ)) ≤ partialProduct N ∧ partialProduct N ≤ 134/100 := by
  induction N, hN using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 ≤ partialProduct n := le_trans (by positivity) ih.1
    have hstep : partialProduct (n+1) = partialProduct n * factor n := by
      simp [partialProduct, prod_range_succ, mul_assoc]
    rw [hstep]
    obtain ⟨hlo,hhi⟩ := factor_bounds n
    constructor
    · have lower := mul_le_mul_of_nonneg_left hlo hp
      have loss := mul_le_mul_of_nonneg_right ih.2 (by positivity : 0 ≤ 1/(4*((n:ℚ)+1)^2))
      have budget : 67/(200*((n:ℚ)+1)) + (134/100)/(4*((n:ℚ)+1)^2) ≤ 67/(200*(n:ℚ)) := by
        field_simp
        nlinarith
      push_cast
      rw [mul_sub, mul_one] at lower
      rw [div_eq_mul_one_div (134 / 100 : ℚ) (4*((n:ℚ)+1)^2)] at budget
      linarith only [ih.1, lower, loss, budget]
    · simpa using (mul_le_mul_of_nonneg_left hhi hp).trans (by simpa using ih.2)

/-- The limiting Euler product is at least 1.31 whenever expressed as this limit. -/
theorem limit_lower {H : ℝ}
    (h : Tendsto (fun N => (partialProduct N : ℝ)) atTop (nhds H)) :
    (131:ℝ)/100 ≤ H := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 19] with N hN
  have a := (partial_bounds N hN).1
  have b : (131:ℚ)/100 ≤ partialProduct N := le_trans (le_add_of_nonneg_right (by positivity)) a
  have c := (Rat.cast_le (K := ℝ)).mpr b
  simpa using c

/-- Existence and explicit lower bound of twice the odd-prime product. -/
theorem exists_limit : ∃ H : ℝ, 131/100 ≤ H ∧
    Tendsto (fun N => (partialProduct N : ℝ)) atTop (nhds H) := by
  have hpos (N : ℕ) : (0:ℚ) ≤ partialProduct N := by
    by_cases hN : 19 ≤ N
    · exact le_trans (by positivity) (partial_bounds N hN).1
    · have hsmall : ∀ i : Fin 19, 0 ≤ partialProduct i.val := by decide +kernel
      exact hsmall ⟨N, by omega⟩
  have anti : Antitone (fun N => (partialProduct N : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro N
    have h := mul_le_mul_of_nonneg_left (factor_bounds N).2 (hpos N)
    have hh : partialProduct (N+1) ≤ partialProduct N := by
      simpa [partialProduct, prod_range_succ, mul_assoc] using h
    exact_mod_cast hh
  have lower : BddBelow (Set.range fun N => (partialProduct N : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨N,rfl⟩
    simpa using (Rat.cast_le (K := ℝ)).mpr (hpos N)
  have convergence := tendsto_atTop_ciInf anti lower
  exact ⟨_, limit_lower convergence, convergence⟩

end GoldbachSingularSeries
end


-- GoldbachMass
section
namespace GoldbachMass
open Finset Filter

noncomputable def massFactor (n p : ℕ) : ℝ :=
  GoldbachEulerProduct.massFactor n p

noncomputable def baseFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1-1/((p:ℝ)-1)^2

def oddFactors (n : ℕ) := n.primeFactors.erase 2

noncomputable def correction (p : ℕ) : ℝ := ((p:ℝ)-1)/(p-2)

private theorem corrected_factor (n p : ℕ) (hn : n ≠ 0) (he : Even n) (hp : p.Prime) :
    massFactor n p = baseFactor p * (if p ∈ oddFactors n then correction p else 1) := by
  by_cases eq : p = 2
  · subst p
    simp [oddFactors, massFactor, GoldbachEulerProduct.massFactor, baseFactor, even_iff_two_dvd.mp he]
    norm_num
  · have p2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    by_cases hd : p ∣ n
    · simp [massFactor, GoldbachEulerProduct.massFactor, hd, oddFactors, baseFactor, correction, eq, Nat.mem_primeFactors,hp,hn]
      field_simp
      ring
    · simp [massFactor, GoldbachEulerProduct.massFactor, hd, oddFactors, baseFactor, eq, Nat.mem_primeFactors]

theorem base_prefix (N : ℕ) :
    ∏ p ∈ range (2*N+3), (if p.Prime then baseFactor p else 1) =
      (GoldbachSingularSeries.partialProduct N : ℝ) := by
  induction N with
  | zero => norm_num [prod_range_succ, baseFactor, GoldbachSingularSeries.partialProduct]
  | succ N ih =>
    rw [show 2*(N+1)+3 = (2*N+3)+1+1 by omega,prod_range_succ,prod_range_succ,ih]
    have nprime : ¬ Nat.Prime (2*N+3+1) := by
      intro h
      have := (h.eq_two_or_odd).resolve_left (by omega)
      omega
    have odd_ne : 2*N+3 ≠ 2 := by omega
    simp only [nprime, if_false, mul_one, GoldbachSingularSeries.partialProduct,
      prod_range_succ, Rat.cast_mul, Rat.cast_prod, Rat.cast_ofNat]
    rw [← mul_assoc]
    congr 1
    unfold GoldbachSingularSeries.factor
    rw [show 2*(N+1)+1=2*N+3 by omega]
    split_ifs <;> simp [baseFactor,odd_ne]
    have eq : (2*(N:ℝ)+3-1)^2 = 4*((N:ℝ)+1)^2 := by ring
    rw [eq, mul_inv_rev]

theorem mass_prefix (n N : ℕ) (hn : n ≠ 0) (he : Even n) (hN : n ≤ N) :
    ∏ p ∈ range (2*N+3), (if p.Prime then massFactor n p else 1) =
      (GoldbachSingularSeries.partialProduct N : ℝ) * ∏ p ∈ oddFactors n, correction p := by
  rw [← base_prefix]
  have sub : oddFactors n ⊆ range (2*N+3) := by
    intro p hp
    have hdiv := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    exact mem_range.mpr (by omega)
  have hprod : (∏ p ∈ oddFactors n, correction p) =
      ∏ p ∈ range (2*N+3), (if p ∈ oddFactors n then correction p else 1) := by
    rw [← prod_filter]
    have hsets : (range (2*N+3)).filter (· ∈ oddFactors n) = oddFactors n := by
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
    rw [hsets]
  rw [hprod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp,corrected_factor n p hn he hp]
  · have hnot : p ∉ oddFactors n := fun h => hp (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2)
    simp [hp,hnot]

/-- Every even modulus changes the limiting base mass by a finite, explicit product. -/
theorem mass_eq {n : ℕ} (hn : n ≠ 0) (he : Even n) {H : ℝ}
    (hH : HasProd (fun p : Nat.Primes => massFactor n p) H) :
    ∃ H₀ : ℝ, 131/100 ≤ H₀ ∧
      H = H₀ * ∏ p ∈ oddFactors n, correction p := by
  obtain ⟨H₀, h₀, hlim⟩ := GoldbachSingularSeries.exists_limit
  have hNat := (Nat.Primes.hasProd_iff_hasProd_ite (massFactor n)).mp hH
  have hI : Tendsto (fun N : ℕ => 2*N+3) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun N hN => by omega⟩)
  have hfinal := hNat.tendsto_prod_nat.comp hI
  have hsame : (fun N => ∏ p ∈ range (2*N+3), (if p.Prime then massFactor n p else 1))
      =ᶠ[atTop] fun N => (GoldbachSingularSeries.partialProduct N : ℝ) *
            ∏ p ∈ oddFactors n, correction p := by
    filter_upwards [eventually_ge_atTop n] with N hN
    exact mass_prefix n N hn he hN
  exact ⟨H₀,h₀,tendsto_nhds_unique (hfinal.congr' hsame)
    (hlim.mul tendsto_const_nhds)⟩

private theorem correction_one_le {n p : ℕ} (hp : p ∈ oddFactors n) : 1 ≤ correction p := by
  obtain ⟨h2, hp'⟩ := mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hp'
  have hGt : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hprime.two_le; omega)
  apply (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr
  linarith

/-- Keeping just a chosen subset of odd prime divisors yields the input for finite-moment certificates. -/
theorem inverse_mass_le {n : ℕ} (hn : n ≠ 0) (he : Even n) {H : ℝ}
    (hH : HasProd (fun p : Nat.Primes => massFactor n p) H)
    (S : Finset ℕ) (hS : S ⊆ oddFactors n) :
    H⁻¹ ≤ (100/131) * ∏ p ∈ S, (((p:ℝ)-2)/(p-1)) := by
  obtain ⟨H₀,h₀,h⟩ := mass_eq hn he hH
  have prod_le : (∏ p ∈ S, correction p) ≤ ∏ p ∈ oddFactors n, correction p := by
    apply prod_le_prod_of_subset_of_one_le hS
    · intro p hp
      exact zero_le_one.trans (correction_one_le (hS hp))
    · intro p hp _
      exact correction_one_le hp
  have prod_pos : 0 < ∏ p ∈ S, correction p := by
    apply prod_pos
    intro p hp
    exact zero_lt_one.trans_le (correction_one_le (hS hp))
  have lower : (131/100 : ℝ)*(∏ p ∈ S, correction p) ≤ H := by
    rw [h]
    exact mul_le_mul h₀ prod_le prod_pos.le (by linarith)
  have hi := one_div_le_one_div_of_le (mul_pos (by norm_num) prod_pos) lower
  simp only [one_div] at hi
  rw [mul_inv_rev,← Finset.prod_inv_distrib] at hi
  simpa [correction,inv_div,mul_comm] using hi

theorem kernel_inverse_le {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (S : Finset ℕ) (hS : S ⊆ oddFactors n) :
    (∑' d : ℕ, GoldbachEulerKernel.kernel n (d+1))⁻¹ ≤
      (100/131) * ∏ p ∈ S, (((p:ℝ)-2)/(p-1)) :=
  inverse_mass_le hn he (GoldbachEulerProduct.mass_hasProd n hn) S hS

theorem kernel_mass_lower {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    131/100 ≤ ∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1) := by
  obtain ⟨H₀,h₀,h⟩ := mass_eq hn he (GoldbachEulerProduct.mass_hasProd n hn)
  rw [h]
  have hP : (1:ℝ) ≤ ∏ p ∈ oddFactors n, correction p :=
    one_le_prod (fun p hp => correction_one_le hp)
  have bound := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ H₀)
  linarith

theorem kernel_mass_gt_one {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    1 < ∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1) :=
  lt_of_lt_of_le (by norm_num) (kernel_mass_lower hn he)

theorem kernel_inverse_le_U {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1))⁻¹ ≤ GoldbachMomentProducts.U n := by
  let S := GoldbachMomentProducts.oddPrimes.filter (· ∣ n)
  have sub : S ⊆ oddFactors n := by
    intro p hp
    obtain ⟨hP,hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hprime⟩ := mem_filter.mp hP
    have h3 := (mem_Icc.mp hr).1
    exact mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hprime,hd,hn⟩⟩
  have h := kernel_inverse_le hn he S sub
  unfold GoldbachMomentProducts.U
  convert h using 1
  congr 1
  unfold S
  rw [Finset.prod_filter]
  apply prod_congr rfl
  intro p _
  simp [GoldbachMomentProducts.massFactor,GoldbachMomentProducts.ratio]
  split_ifs <;> simp

end GoldbachMass
end


-- GoldbachMiddle
section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachEulerKernel GoldbachMomentProducts
open GoldbachCutoff GoldbachConvolution

noncomputable def H (n : ℕ) : ℝ := ∑' k : ℕ, kernel n (k+1)
noncomputable def J (n : ℕ) : ℝ := ∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)

/-- Unconditional normalized half-moment estimate for the actual arithmetic kernel. -/
theorem moment_n (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ (H n-1)*38*(n:ℝ)^(1/38:ℝ) := by
  have h1 : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have h0 : 0 < H n := by linarith
  have hu : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have hv := normalized_margin n
  have vh : V n < 38*(1-(H n)⁻¹) := by linarith
  have mul := mul_lt_mul_of_pos_right vh h0
  have id : 38*(1-(H n)⁻¹)*H n = (H n-1)*38 := by
    field_simp [h0.ne']
  rw [id] at mul
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  calc
    _ ≤ _ := raw
    _ = V n*H n*(n:ℝ)^(1/38:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mul.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The natural cutoff's exact floor inequality transfers the half-moment to D. -/
theorem weight_le_cutoff (n : ℕ) (hn : n ≠ 0) :
    (n:ℝ)^(1/38:ℝ) ≤ ((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have key : (n:ℝ)^3 ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (cube_lt n (Nat.pos_of_ne_zero hn)).le
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^3) key (by norm_num : 0 ≤ (1/114:ℝ))
  rw [← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((cutoff n:ℝ)+1) 8, ← Real.rpow_mul (by positivity)] at hm
  norm_num at hm ⊢
  exact hm

theorem moment_cutoff (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ (H n-1)*38*((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have h1 : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  exact (moment_n n hn he).trans (mul_le_mul_of_nonneg_left (weight_le_cutoff n hn) (by positivity))

/-- On the entire middle branch only the two scalar Möbius bounds remain. -/
theorem middle_of_scalar (n : ℕ) (hn : 50000 < n) (he : Even n)
    (hD : 10^7 ≤ cutoff n)
    (hA : ∀ y : ℝ, 0 < y → y ≤ cutoff n → Real.sqrt y*|A mobiusOverId y| ≤ Real.sqrt 2)
    (hB : ∀ y : ℝ, 0 < y → y ≤ cutoff n → Real.sqrt y*|B mobiusOverId y - 1| ≤
      (if cutoff n < 2*10^7 then (1:ℝ) else 779/100)) :
    1 < mainTerm n := by
  have hn0 : n ≠ 0 := by omega
  apply mainTerm_gt_one (C := if cutoff n < 2*10^7 then (1:ℝ) else 779/100)
      (by omega) (GoldbachMass.kernel_mass_gt_one hn0 he) hA hB
      (GoldbachEulerProduct.summable_shifted_moment n hn0) (moment_cutoff n hn0 he)
  split_ifs with h
  · apply GoldbachMomentBridge.scalarSmall
    exact_mod_cast hD
  · apply GoldbachMomentBridge.scalarLarge
    exact_mod_cast (show 20000000 ≤ cutoff n by omega)

end GoldbachMiddle
end


-- GoldbachAbsoluteMass
section
namespace GoldbachAbsoluteMass
open Finset Filter GoldbachEulerKernel GoldbachEulerProduct

noncomputable def absKernel (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |kernel n d|, by simp⟩

private theorem abs_mult (n : ℕ) : (absKernel n).IsMultiplicative := by
  constructor
  · change |kernel n 1| = 1
    simp [(kernel_multiplicative n).map_one]
  intro a b hab
  change |kernel n (a*b)| = |kernel n a| * |kernel n b|
  rw [(kernel_multiplicative n).map_mul_of_coprime hab,abs_mul]

noncomputable def absFactor (n p : ℕ) : ℝ := 1 + |coeff n p|/((p:ℝ)-1)

theorem local_abs (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => absKernel n (p^e)) (absFactor n p) := by
  apply geometricFactor _ _ _ (by exact_mod_cast hp.one_lt)
  · change |kernel n (p^0)| = 1
    simp [(kernel_multiplicative n).map_one]
  · intro k
    change |kernel n (p^(k+1))| = _
    rw [kernel_power n p k hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)⁻¹)^(k+1))]

theorem absolute_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => absFactor n p) (∑' k : ℕ, |kernel n (k+1)|) := by
  have hs : Summable (absKernel n) := summable_abs_kernel n hn
  have ht := (abs_mult n).eulerProduct_hasProd hs.norm
  have hu := hs.tsum_eq_zero_add
  change (∑' k, absKernel n k) = absKernel n 0 + ∑' k, |kernel n (k+1)| at hu
  simp only [ArithmeticFunction.map_zero, zero_add] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, absKernel n ((p:ℕ)^e)) = fun p : Nat.Primes => absFactor n p :=
    funext fun p : Nat.Primes => (local_abs n p p.2).tsum_eq
  rwa [eqfun] at ht

private theorem local_bound (n p : ℕ) (he : Even n) (hp : p.Prime) :
    absFactor n p * (GoldbachMass.baseFactor p)^2 ≤
      massFactor n p * (if p = 2 then (4:ℝ) else 1) := by
  by_cases eq : p = 2
  · subst p
    norm_num [absFactor,coeff,massFactor,GoldbachMass.baseFactor,even_iff_two_dvd.mp he]
  have h2 : (2:ℝ)<p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
  have pos : 0 < (p:ℝ)-1 := by linarith
  let u : ℝ := 1/((p:ℝ)-1)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  by_cases hd : p ∣ n
  · have hm := mass_eq n p hp
    simp only [massFactor, coeff, if_pos hd] at hm
    simp only [absFactor,coeff,if_pos hd,abs_one,massFactor,GoldbachMass.baseFactor,if_neg eq,mul_one]
    rw [hm]
    change (p:ℝ)/(p-1)*(1-u)^2 ≤ _
    have hpow := mul_le_mul_of_nonneg_right hu (show 0≤1-u by linarith)
    have hunit : (1-u)^2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right (by positivity) hunit
  · simp only [absFactor, coeff, if_neg hd, GoldbachMass.baseFactor,if_neg eq,
      abs_div, abs_neg,abs_one,abs_of_pos pos, massFactor, mul_one,div_div,←sq]
    change (1+u)*(1-u)^2 ≤ 1-u
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-u by linarith)]

private noncomputable def pref (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ range (2*N+3), (if p.Prime then f p else 1)

private theorem pref_tendsto {f : ℕ → ℝ} {x : ℝ} (h : HasProd (fun p : Nat.Primes => f p) x) :
    Tendsto (pref f) atTop (nhds x) := by
  have hNat := (Nat.Primes.hasProd_iff_hasProd_ite f).mp h
  exact hNat.tendsto_prod_nat.comp (tendsto_atTop_atTop.mpr (fun b => ⟨b,fun x hx => by omega⟩) :
    Tendsto (fun x : ℕ => 2*x+3) atTop atTop)

private theorem pref_bound (n N : ℕ) (he : Even n) (hN : 1 ≤ N) :
    pref (absFactor n) N * pref GoldbachMass.baseFactor N ^ 2 ≤ (15/4)*pref (massFactor n) N := by
  let S := range (2*N+3)
  let w (p : ℕ) : ℝ := if p.Prime then absFactor n p else 1
  let b (p : ℕ) : ℝ := if p.Prime then GoldbachMass.baseFactor p else 1
  let h (p : ℕ) : ℝ := if p.Prime then massFactor n p else 1
  let c (p : ℕ) : ℝ := (if p=2 then 4 else 1)*(if p=3 then 15/16 else 1)
  have hlocal (p : ℕ) : w p * (b p)^2 ≤ c p*h p := by
    by_cases p3 : p=3
    · subst p
      by_cases d : 3 ∣ n <;>
        norm_num [c,w,b,h,absFactor,coeff,massFactor,GoldbachMass.baseFactor,d,Nat.prime_three]
    dsimp only [c]
    rw [if_neg p3,mul_one]
    by_cases hp : p.Prime
    · simpa [w,b,h,hp,mul_comm] using local_bound n p he hp
    · have ne : p ≠ 2 := fun eq => hp (eq ▸ Nat.prime_two)
      simp [w,b,h,hp,ne]
  have wpos (p) : 0 ≤ w p := by
    unfold w
    split_ifs with hp
    · have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      unfold absFactor
      positivity
    · norm_num
  have step := prod_le_prod (s:=S)
    (fun p _ => mul_nonneg (wpos p) (sq_nonneg (b p))) (fun p _ => hlocal p)
  rw [prod_mul_distrib,prod_pow,prod_mul_distrib] at step
  have d2 : 2 ∈ S := by simp [S]
  have d3 : 3 ∈ S := by change 3 ∈ range (2*N+3);exact mem_range.mpr (by omega)
  have delta : (∏ p ∈ S, c p) = 15/4 := by
    unfold c
    rw [prod_mul_distrib]
    simp [d2,d3]; norm_num
  rw [delta] at step
  exact step

/-- Retain the baseline singular-series factor in the absolute Euler-product comparison. -/
theorem absolute_scaled_le_fifteen_fourths (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|)*(131/100 : ℝ)^2 ≤ (15/4) * ∑' k : ℕ, kernel n (k+1) := by
  have hW := pref_tendsto (absolute_hasProd n hn)
  have hH := pref_tendsto (mass_hasProd n hn)
  obtain ⟨H₀,hl,hlim⟩ := GoldbachSingularSeries.exists_limit
  have hb : Tendsto (pref GoldbachMass.baseFactor) atTop (nhds H₀) := by
    exact hlim.congr (fun N => (GoldbachMass.base_prefix N).symm)
  have dom := le_of_tendsto_of_tendsto (hW.mul (hb.pow 2)) (hH.const_mul (15/4))
    ((eventually_ge_atTop 1).mono (fun N hN => pref_bound n N he hN))
  have w0 : 0 ≤ ∑' k : ℕ, |kernel n (k+1)| := tsum_nonneg (fun _ => abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2) w0).trans dom

theorem absolute_scaled_le_four (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|)*(131/100 : ℝ)^2 ≤ 4 * ∑' k : ℕ, kernel n (k+1) := by
  exact (absolute_scaled_le_fifteen_fourths n hn he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one (GoldbachMass.kernel_mass_gt_one hn he).le))

/-- The total absolute mass is at most four times the signed mass. -/
theorem absolute_le_four (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 4 * ∑' k : ℕ, kernel n (k+1) := by
  apply le_trans _ (absolute_scaled_le_four n hn he)
  exact le_mul_of_one_le_right (tsum_nonneg (fun _ => abs_nonneg _)) (by norm_num)

/-- Comparing with the margin above one uses both copies of the baseline factor. -/
theorem absolute_le_ten_margin (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 10*((∑' k : ℕ, kernel n (k+1))-1) := by
  have h := GoldbachMass.kernel_inverse_le hn he ∅ (empty_subset _)
  simp only [prod_empty,mul_one] at h
  have hH := GoldbachMass.kernel_mass_gt_one hn he
  rw [←one_div, div_le_iff₀ (by linarith)] at h
  linarith [absolute_scaled_le_four n hn he]

theorem absolute_le_margin (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 17*((∑' k : ℕ, kernel n (k+1))-1) := by
  linarith [absolute_le_ten_margin n hn he,GoldbachMass.kernel_mass_gt_one hn he]


end GoldbachAbsoluteMass
end


-- GoldbachLargeError
section
namespace GoldbachLargeError

theorem large_losses {D H J : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ)) :
    J*((8+(3/2)*Real.log D)/Real.sqrt D) ≤ (H-1)/5 ∧
    J*(Real.log D/(2500*D^(1/4:ℝ))) ≤ (H-1)/50 := by
  have d1 : 1 ≤ D := by linarith
  have dpos : 0 < D := by linarith
  let t := D^(1/12:ℝ)
  have tp : 0 < t := Real.rpow_pos_of_pos dpos _
  have t10 : 10 ≤ t := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 10^12) hd (by norm_num : (0:ℝ) ≤ 1/12)
    have e : ((10:ℝ)^12)^(1/12:ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)]
      norm_num
    exact e ▸ h
  have ht6 : t^6 = Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul dpos.le]
    norm_num
  have ht3 : t^3 = D^(1/4:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul dpos.le]
    norm_num
  have hlog : Real.log D ≤ 6*t := by
    have k := Real.log_le_sub_one_of_pos (show 0 < t/2 by positivity)
    rw [Real.log_div tp.ne' (by norm_num)] at k
    dsimp [t] at k
    rw [Real.log_rpow dpos] at k
    change Real.log D ≤ 6*D^(1/12:ℝ)
    linarith only [k,Real.log_two_lt_d9]
  have powbound : (D+1)^(4/57:ℝ) ≤ 2*t := calc
    _ ≤ (2*D)^(4/57:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = (2:ℝ)^(4/57:ℝ) * D^(4/57:ℝ) := Real.mul_rpow (by norm_num) dpos.le
    _ ≤ 2*t := by
      have h2 : (2:ℝ)^(4/57:ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (4/57:ℝ) ≤ 1)
      exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le d1 (by norm_num)) (by positivity) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left powbound (show 0 ≤ (H-1)*38 by linarith)
  have jcap : J ≤ (H-1)*(76*t) := by linarith
  have logpos := Real.log_nonneg d1
  have loss1 : J*((8+(3/2)*Real.log D)/Real.sqrt D) ≤ (H-1)/5 := by
    rw [← ht6, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have loss := mul_le_mul jcap (show 8+3/2*Real.log D ≤ 19*t by linarith) (by linarith) (by positivity)
    have power : (10000:ℝ) ≤ t^4 := by
      have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) t10 4
      norm_num at bound
      exact bound
    have hmul := mul_le_mul_of_nonneg_left power (show 0 ≤ (H-1)*t^2 by positivity)
    linarith only [loss,hmul,mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg t)]
  have loss2 : J*(Real.log D/(2500*D^(1/4:ℝ))) ≤ (H-1)/50 := by
    rw [← ht3, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have loss := mul_le_mul jcap hlog logpos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left t10 (show 0 ≤ (H-1)*t^2 by positivity)
    linarith only [loss,hmul,mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg t)]
  exact ⟨loss1,loss2⟩

/-- Beyond the logarithmic threshold the same n^(1/38) moment that works in
the intermediate range suffices. W denotes the absolute mass of the kernel. -/
theorem large_cutoff {D M H J W : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (hw : W ≤ 17*(H-1))
    (herr : |M-H| ≤ J*((8+(3/2)*Real.log D)/Real.sqrt D) +
      (22/1000)*W + J*(Real.log D/(2500*D^(1/4:ℝ)))) : 1 < M := by
  obtain ⟨loss1,loss2⟩ := large_losses hd hh hj
  have ww := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 22/1000)
  linarith [neg_le_abs (M-H)]

/-- The tighter absolute Euler-mass bound also admits coefficients 0.03 and 0.09. -/
theorem large_cutoff_weak {D M H J W : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ)) (hw : W ≤ 10*(H-1))
    (herr : |M-H| ≤ J*((8+(3/2)*Real.log D)/Real.sqrt D) +
      (64/1000)*W + J*(Real.log D/(900*D^(1/4:ℝ)))) : 1 < M := by
  obtain ⟨h1,h2⟩ := large_losses hd hh hj
  have he : J*(Real.log D/(900*D^(1/4:ℝ))) = (25/9)*(J*(Real.log D/(2500*D^(1/4:ℝ)))) := by
    ring
  rw [he] at herr
  linarith [neg_le_abs (M-H)]

/-- Exactly the logarithmic correction appearing in the explicit scalar estimates. -/
noncomputable def indicator (y : ℝ) := if 10^12 ≤ y then (Real.log y)⁻¹ else 0

private theorem logThreshold {y : ℝ} (h : 10^12 ≤ y) : 27 ≤ Real.log y := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^39)
    (le_trans (by norm_num : (2:ℝ)^39 ≤ 10^12) h)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [hl,Real.log_two_gt_d9]

theorem indicator_nonneg (y : ℝ) : 0 ≤ indicator y := by
  unfold indicator
  split_ifs with h
  · exact inv_nonneg.mpr (le_trans (by norm_num) (logThreshold h))
  · rfl

theorem indicator_le (y : ℝ) : indicator y ≤ 1/27 := by
  unfold indicator
  split_ifs with h
  · simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<27) (logThreshold h)
  · norm_num

/-- In the range r ≤ sqrt D cancellation of log D is uniform. In the
complement the square-root moment pays for the possible excess. -/
theorem split_indicator {D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) :
    Real.log D * indicator (D/r) ≤ 2 + (Real.log D/27)*Real.sqrt r/D^(1/4:ℝ) := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have ld := Real.log_nonneg hd
  have rp : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have extra : 0 ≤ (Real.log D/27)*Real.sqrt r/D^(1/4:ℝ) := by positivity
  by_cases h : D ≤ (D/r)^2
  · apply le_trans _ (le_add_of_nonneg_right extra)
    unfold indicator
    split_ifs with hy
    · have hp := logThreshold hy
      have hl := Real.log_le_log dp h
      rw [Real.log_pow] at hl
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · simp
  · have dr : D ≤ r^2 := by
      have z : (D/r)^2 < D := lt_of_not_ge h
      rw [div_pow] at z
      have z' := (div_lt_iff₀ (sq_pos_of_pos hr)).mp z
      by_contra! hz
      nlinarith only [z',mul_le_mul_of_nonneg_left hz.le dp.le]
    have hg : D^(1/4:ℝ) ≤ Real.sqrt r := calc
      _ ≤ (r^2)^(1/4:ℝ) := Real.rpow_le_rpow dp.le dr (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,Real.sqrt_eq_rpow]; norm_num
    have hx := mul_le_mul_of_nonneg_left (indicator_le (D/r)) ld
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ Real.log D/27 by positivity)
    have hq := (le_div_iff₀ rp).mpr hh
    linarith only [hx,hq]

private theorem cell_raw {D r a b P Q : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + P*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + Q*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r * ((8+(3/2)*Real.log D)/Real.sqrt D) +
      (Q/27+2*P) + (P/27)*(Real.log D*Real.sqrt r/D^(1/4:ℝ)) := by
  have dp : 0 < D := by linarith
  have ld := Real.log_nonneg hD
  have sd := Real.sqrt_pos.mpr dp
  have sr := Real.sqrt_pos.mpr hr
  have power : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have h := mul_le_mul_of_nonneg_left ha ld
  have hi := mul_le_mul_of_nonneg_left (indicator_le (D/r)) hQ
  have hl := mul_le_mul_of_nonneg_left (split_indicator hD hr) hP
  rw [Real.sqrt_div dp.le] at h hb
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h hb
  calc
    _ ≤ |b-1|+Real.log D*|a| := by simpa only [abs_mul,abs_of_nonneg ld] using abs_sub (b-1) (Real.log D*a)
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at hl hi ⊢
      linarith only [h,hb,hi,hl]

/-- One summand of the convolution when both published scalar bounds include
their logarithmic corrections. The two constants are rounded upwards. -/
theorem cell_majorant {D r a b : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + 0.010032*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + 0.0336*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r *
      ((8+(3/2)*Real.log D)/Real.sqrt D + Real.log D/(2500*D^(1/4:ℝ))) + 22/1000 := by
  have raw := cell_raw hD hr (by norm_num : (0:ℝ) ≤ 0.010032) (by norm_num : (0:ℝ) ≤ 0.0336) ha hb
  have ld := Real.log_nonneg hD
  have pos : 0 ≤ Real.log D * Real.sqrt r / D^(1/4:ℝ) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at raw pos ⊢
  linarith only [raw,pos]

/-- One summand of the convolution when both published scalar bounds include
their logarithmic corrections. The two constants are rounded upwards. -/
theorem cell_majorant_weak {D r a b : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + 0.03*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + 0.09*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r *
      ((8+(3/2)*Real.log D)/Real.sqrt D + Real.log D/(900*D^(1/4:ℝ))) + 64/1000 := by
  have raw := cell_raw hD hr (by norm_num : (0:ℝ) ≤ 0.03) (by norm_num : (0:ℝ) ≤ 0.09) ha hb
  have ld := Real.log_nonneg hD
  have pos : 0 ≤ Real.log D * Real.sqrt r / D^(1/4:ℝ) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at raw pos ⊢
  linarith only [raw,pos]

theorem convolution_of_majorant {D L C : ℝ} (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hbnd : ∀ k : ℕ, |(B (D/((k:ℝ)+1))-1)-Real.log D*A (D/((k:ℝ)+1))| ≤
      Real.sqrt ((k:ℝ)+1)*L+C)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*L + (∑' k, |h k|)*C := by
  let y (k : ℕ) := D/((k:ℝ)+1)
  let m (k : ℕ) := |h k| * Real.sqrt ((k:ℝ)+1)
  let err (k : ℕ) := h k*((B (y k)-1)-Real.log D*A (y k))
  have hW : Summable (fun k => |h k|) := by
    apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ hs
    intro k
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  have hsumh : Summable h := hW.of_abs
  have hsum : Summable (fun k => m k*L + |h k| *C) :=
    (hs.mul_right L).add (hW.mul_right _)
  have goal (k : ℕ) : |err k| ≤ m k*L+|h k| *C := by
    have h0 := hbnd k
    have h1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (h k))
    dsimp [err,m,y]
    rw [abs_mul]
    linarith only [h1]
  have se : Summable err := Summable.of_norm_bounded hsum (by simpa only [Real.norm_eq_abs] using goal)
  have eqf : (fun k => h k*(B (y k)-Real.log D*A (y k))) = fun k => err k + h k := by
    funext; dsimp [err]; ring
  change |(∑' k, h k*(B (y k)-Real.log D*A (y k)))-∑' k, h k| ≤ _
  rw [eqf,se.tsum_add hsumh,add_sub_cancel_right]
  calc
    _ ≤ ∑' k, |err k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm se.norm
    _ ≤ _ := le_trans ((by simpa only [Real.norm_eq_abs] using se.norm : Summable (fun k => |err k|)).tsum_mono hsum goal) (by
      rw [(hs.mul_right L).tsum_add (hW.mul_right C),tsum_mul_right,tsum_mul_right])

/-- Transfer the pointwise majorant to the two positive kernel sums. -/
theorem convolution_large {D : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → |A y| ≤ (3/2)/Real.sqrt y + 0.010032*indicator y)
    (hB : ∀ y, 0 < y → y ≤ D → |B y-1| ≤ 8/Real.sqrt y + 0.0336*indicator y)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*((8+(3/2)*Real.log D)/Real.sqrt D) +
      22/1000*(∑' k, |h k|) + (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*(Real.log D/(2500*D^(1/4:ℝ))) := by
  have major (k : ℕ) := cell_majorant hD (r := (k:ℝ)+1) (by positivity)
    (hA _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
    (hB _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  apply (convolution_of_majorant A B h major hs).trans_eq
  ring

/-- Transfer the pointwise majorant to the two positive kernel sums. -/
theorem convolution_large_weak {D : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → |A y| ≤ (3/2)/Real.sqrt y + 0.03*indicator y)
    (hB : ∀ y, 0 < y → y ≤ D → |B y-1| ≤ 8/Real.sqrt y + 0.09*indicator y)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*((8+(3/2)*Real.log D)/Real.sqrt D) +
      64/1000*(∑' k, |h k|) + (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*(Real.log D/(900*D^(1/4:ℝ))) := by
  have major (k : ℕ) := cell_majorant_weak hD (r := (k:ℝ)+1) (by positivity)
    (hA _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
    (hB _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  apply (convolution_of_majorant A B h major hs).trans_eq
  ring



end GoldbachLargeError
end


-- GoldbachLogOnly
section
namespace GoldbachLogOnly
open GoldbachConvolution GoldbachEulerKernel
-- The scalar bound is a hypothesis, not an imported table.
def LogBound : Prop := ∀ y : ℝ, 11815 ≤ y → |A mobiusOverId y| ≤ 0.03/Real.log y
end GoldbachLogOnly
end


-- GoldbachDyadicMoment
section
namespace GoldbachDyadicMoment
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff Finset

abbrev K : ℝ := 49152
def StrongA : Prop := ∀ y : ℝ, 4 ≤ y → y ≤ K → Real.sqrt y*|A mobiusOverId y| ≤ 0.56
def SmallAB : Prop := ∀ y : ℝ, 0 < y → y ≤ K →
  Real.sqrt y*|A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y*|B mobiusOverId y-1| ≤ 1

noncomputable def I (y : ℝ) := if K ≤ y then (Real.log y)⁻¹ else 0
noncomputable def credit (y : ℝ) : ℝ := if y<1 then 1.87 else if y<2 then 0.46 else 0

theorem I_bound (y : ℝ) : 0 ≤ I y ∧ I y ≤ 1/10.7 := by
  unfold I
  split_ifs with h
  · have l := Real.log_le_log (by norm_num : (0:ℝ)<2^31) (by norm_num [K] : (2:ℝ)^31 ≤ K^2)
    rw [Real.log_pow (2:ℝ) 31,Real.log_pow K 2] at l
    push_cast at l
    have hh := Real.log_le_log (by norm_num [K] : 0<K) h
    have hh' : 10.7 ≤ Real.log y := by linarith only [l,hh,Real.log_two_gt_d9]
    exact ⟨inv_nonneg.mpr (by linarith),by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10.7) hh'⟩
  · norm_num

theorem kernel_two (n r : ℕ) (he : Even n) : kernel n (2*r) = kernel n r/2 := by
  by_cases rz : r = 0
  · simp [rz]
  obtain ⟨e,m,hm,eqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd rz 2 (by decide)
  have cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm
  have p2 (j : ℕ) : kernel n (2^j) = 1/(2:ℝ)^j := by
    cases j with
    | zero => simp [(kernel_multiplicative n).map_one]
    | succ j => simpa [even_iff_two_dvd.mp he] using kernel_prime_pow n 2 j Nat.prime_two
  rw [eqr,←mul_assoc,←pow_succ',
    (kernel_multiplicative n).map_mul_of_coprime (cop.pow_left _),
    (kernel_multiplicative n).map_mul_of_coprime (cop.pow_left _),p2,p2,pow_succ]
  ring

private theorem small_A {y : ℝ} (h2 : 2 ≤ y) (h4 : y < 4) :
    Real.sqrt y*|A mobiusOverId y| ≤ 0.87 := by
  by_cases h3 : y < 3
  · have fl : ⌊y⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num;exact h2,by norm_num;exact h3⟩
    have e : Ioc 0 2 = ({1,2} : Finset ℕ) := by decide
    have eq : A mobiusOverId y = 1/2 := by rw [A,fl,e]; norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    rw [eq,abs_of_nonneg (by norm_num)]
    have sy : Real.sqrt y ≤ 1.74 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith
  · have fl : ⌊y⌋₊ = 3 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num;linarith,by norm_num;exact h4⟩
    have e : Ioc 0 3 = ({1,2,3} : Finset ℕ) := by decide
    have eq : A mobiusOverId y = 1/6 := by rw [A,fl,e]; norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    rw [eq,abs_of_nonneg (by norm_num)]
    have sy : Real.sqrt y ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith

/-- A logarithmic bound through the largest argument used by this cutoff. -/
def LogBoundTo (cap : ℝ) : Prop :=
  ∀ y : ℝ, 11815 ≤ y → y ≤ cap → |A mobiusOverId y| ≤ 0.03/Real.log y

theorem amort_A_to (hs : StrongA) (ha : SmallAB) {cap : ℝ} (hl : LogBoundTo cap)
    {y : ℝ} (hy : 0 < y) (yc : y ≤ cap) :
    |A mobiusOverId y| ≤ (0.56+credit (y/2)/Real.sqrt 2-credit y)/Real.sqrt y + 0.03*I y := by
  have sr := Real.sqrt_pos.mpr hy
  have hh : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ir : 0.706 ≤ 1/Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [hh])
  by_cases large : K ≤ y
  · have c : credit y = 0 := by simp [credit,show ¬y<1 by dsimp [K] at large;linarith,show ¬y<2 by dsimp [K] at large;linarith]
    have c2 : credit (y/2) = 0 := by simp [credit,show ¬y/2<1 by dsimp [K] at large;linarith,show ¬y/2<2 by dsimp [K] at large;linarith]
    rw [c,c2,I,if_pos large,zero_div,add_zero,sub_zero,← div_eq_mul_inv]
    exact (hl y (le_trans (by norm_num [K]) large) yc).trans (le_add_of_nonneg_left (by positivity))
  rw [I,if_neg large,mul_zero,add_zero]
  apply (le_div_iff₀ sr).mpr
  by_cases h1 : y<1
  · have z : A mobiusOverId y=0 := by simp [A,Nat.floor_eq_zero.mpr h1]
    rw [z,abs_zero,zero_mul]
    simp only [credit,if_pos h1,if_pos (show y/2<1 by linarith)]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir]
  by_cases h2 : y<2
  · have h := (ha y hy (le_of_not_ge large)).1
    simp only [credit,if_neg h1,if_pos h2,if_pos (show y/2<1 by linarith)]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir,h,hh]
  by_cases h4 : y<4
  · have h := small_A (le_of_not_gt h2) h4
    simp only [credit,if_neg h1,if_neg h2,if_neg (show ¬y/2<1 by linarith),if_pos (show y/2<2 by linarith),sub_zero]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir,h]
  · simp only [credit,if_neg h1,if_neg h2,if_neg (show ¬y/2<1 by linarith),
      if_neg (show ¬y/2<2 by linarith),zero_div,add_zero,sub_zero]
    simpa only [mul_comm] using hs y (le_of_not_gt h4) (le_of_not_ge large)

theorem amort_A (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {y : ℝ} (hy : 0 < y) :
    |A mobiusOverId y| ≤ (0.56+credit (y/2)/Real.sqrt 2-credit y)/Real.sqrt y + 0.03*I y :=
  amort_A_to hs ha (cap := y) (fun z hz _ => hl z hz) hy le_rfl

theorem credit_range (y : ℝ) : 0 ≤ credit y ∧ credit y ≤ 2 := by
  unfold credit; split_ifs <;> norm_num

noncomputable def m (n k : ℕ) : ℝ := |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)

theorem m_double (n k : ℕ) (he : Even n) : m n (2*k+1) = m n k/Real.sqrt 2 := by
  simp only [m,show 2*k+1+1=2*(k+1) by omega,kernel_two n _ he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [show (2*(k:ℝ)+1+1)=2*((k:ℝ)+1) by ring,Real.sqrt_mul (by norm_num)]
  apply (eq_div_iff (by positivity)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
    congrArg (fun z : ℝ => (|kernel n (k+1)| *Real.sqrt ((k:ℝ)+1))*z) (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))]

open MeasureTheory intervalIntegral GoldbachAlternatingHarmonic GoldbachAlternatingConvolution

theorem bigB (ht : SmallAB) (hl : GoldbachLogOnly.LogBound) {x : ℝ} (hx : K ≤ x) :
    |B mobiusOverId x-1| ≤ 0.013 := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [K]) hx
  have x2 : 2 ≤ x := le_trans (by norm_num [K]) hx
  have boundA (u : ℝ) (hu : 1 ≤ u) : |A mobiusOverId (x/u)| ≤ Real.sqrt u*0.0065 := by
    have up : 0<u := by linarith
    have yp := div_pos xp up
    by_cases h : K ≤ x/u
    · have hp := hl (x/u) (le_trans (by norm_num [K]) h)
      have le := (I_bound (x/u)).2
      rw [I,if_pos h,←one_div] at le
      have l : 0 < Real.log (x/u) := Real.log_pos ((by norm_num [K] : 1<K).trans_le h)
      apply hp.trans
      have a : (0.03:ℝ)/Real.log (x/u) ≤ 0.0065 := by
        calc _ = 0.03*(1/Real.log (x/u)) := by ring
             _ ≤ 0.03*(1/10.7) := mul_le_mul_of_nonneg_left le (by norm_num)
             _ ≤ _ := by norm_num
      linarith only [a,Real.one_le_sqrt.mpr hu]
    · have hb := (ht _ yp (le_of_not_ge h)).1
      have hh : |A mobiusOverId (x/u)| ≤ Real.sqrt 2/Real.sqrt (x/u) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr yp)).mpr (by linarith only [hb])
      have rt : 220 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by dsimp [K] at hx; linarith)
      have hs : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      apply hh.trans
      rw [Real.sqrt_div xp.le]
      have rat : Real.sqrt 2/Real.sqrt x ≤ 0.0065 :=
        (div_le_iff₀ (Real.sqrt_pos.mpr xp)).mpr (by linarith only [rt,hs])
      calc _ = Real.sqrt u*(Real.sqrt 2/Real.sqrt x) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left rat (Real.sqrt_nonneg _)
  have imaj : IntervalIntegrable (fun u : ℝ => (0.0065*(2/3))*u^(-(3/2):ℝ)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [Set.uIcc_of_le (show 1≤x by linarith)] at hu
    exact (Real.continuousAt_rpow_const u _ (.inl (by linarith [hu.1]))).continuousWithinAt
  have inte : |∫ u in 1..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u| ≤
      ∫ u : ℝ in 1..x, (0.0065*(2/3))*u^(-(3/2):ℝ) := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ imaj
    filter_upwards with u
    intro hu
    have up : 0 < u := by linarith [hu.1]
    have b := boundA u hu.1.le
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos up]
    apply (div_le_div_of_nonneg_right (mul_le_mul b (log_two_sub_S_sharp hu.1.le) (abs_nonneg _) (by positivity)) up.le).trans_eq
    have pp : Real.sqrt u*(1/u)/u = u^(-(3/2):ℝ) := by
      have t : Real.sqrt u*(1/u)/u = u^(1/2:ℝ)*u^(-1:ℝ)*u^(-1:ℝ) := by
        simp only [Real.sqrt_eq_rpow,Real.rpow_neg_one,div_eq_mul_inv,one_mul]
      rw [t,←Real.rpow_add up,←Real.rpow_add up]; norm_num
    rw [←pp]; ring
  have n0 : (0:ℝ) ∉ Set.uIcc 1 x := by rw [Set.uIcc_of_le (by linarith)]; simp
  have ib : (∫ u : ℝ in 1..x,u^(-(3/2):ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,n0⟩)]
    norm_num; nlinarith [Real.rpow_nonneg xp.le (-(1/2):ℝ)]
  rw [←alternating_identity x2,abs_mul,abs_of_pos (Real.log_pos (by norm_num)),
    intervalIntegral.integral_const_mul] at inte
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  linarith only [inte,ib,Real.log_two_gt_d9]

theorem allB (ht : SmallAB) (hl : GoldbachLogOnly.LogBound) {y : ℝ} (hy : 0<y) :
    |B mobiusOverId y-1| ≤ 1/Real.sqrt y + 0.013 := by
  by_cases h : K ≤ y
  · linarith only [bigB ht hl h,show 0 ≤ 1/Real.sqrt y by positivity]
  · have a := (ht y hy (le_of_not_ge h)).2
    have hh : |B mobiusOverId y-1| ≤ 1/Real.sqrt y :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hy)).mpr (by linarith only [a])
    linarith




private def dbl (k : ℕ) := 2*k+1
private theorem inj : Function.Injective dbl := fun a b h => by dsimp [dbl] at h; omega

/-- For each r, positive potential paid at 2r is bounded by the total potential,
since doubling is injective. -/
private theorem transfer {D : ℝ} (n : ℕ) (hn : n ≠ 0) {L C : ℝ} (P : ℕ → ℝ)
    (ps : Summable P) (pp : ∀ k, 0 ≤ P k) (bound : ∀ k : ℕ,
      |kernel n (k+1)*((B mobiusOverId (D/((k:ℝ)+1))-1)-
        Real.log D*A mobiusOverId (D/((k:ℝ)+1)))| ≤
        m n k*L + |kernel n (k+1)| *C + (P (dbl k)-P k)) :
    |(∑' k : ℕ,kernel n (k+1)*(B mobiusOverId (D/((k:ℝ)+1))-
      Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) - H n| ≤
      J n*L + (∑' k : ℕ,|kernel n (k+1)|)*C := by
  let h (k : ℕ) := kernel n (k+1)
  let err (k : ℕ) := h k*((B mobiusOverId (D/((k:ℝ)+1))-1)-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))
  have ms : Summable (m n) := GoldbachEulerProduct.summable_shifted_moment n hn
  have hs : Summable (fun k => |h k|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k)))) ms
  have p2s : Summable (fun k => P (dbl k)) := ps.comp_injective inj
  have major := ((ms.mul_right L).add (hs.mul_right C)).add (p2s.sub ps)
  have es : Summable err := Summable.of_norm_bounded major (by simpa only [Real.norm_eq_abs] using bound)
  have ds : (∑' k,P (dbl k)) ≤ ∑' k,P k :=
    Summable.tsum_le_tsum_of_inj dbl inj (fun c _ => pp c) (fun _ => le_rfl) p2s ps
  have eqa : (fun k : ℕ => h k*(B mobiusOverId (D/((k:ℝ)+1))-
      Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) = fun k => err k + h k := by
    funext k; dsimp [err]; ring
  change |(∑' k,h k*(B mobiusOverId (D/((k:ℝ)+1))-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) -
    ∑' k,h k| ≤ _
  rw [eqa,es.tsum_add hs.of_abs,add_sub_cancel_right]
  apply (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm es.norm :
    |∑' k,err k| ≤ ∑' k,|err k|).trans
  apply ((by simpa only [Real.norm_eq_abs] using es.norm : Summable (fun k => |err k|)).tsum_mono major bound).trans
  rw [((ms.mul_right L).add (hs.mul_right C)).tsum_add (p2s.sub ps),
    (ms.mul_right L).tsum_add (hs.mul_right C),p2s.tsum_sub ps,tsum_mul_right,tsum_mul_right]
  change J n*L+_*C+_ ≤ _
  linarith only [ds]

/-- An effective 0.56 in front of log D after summing all dyadic indices. -/
theorem convolutionBoundTo {cap b₀ : ℝ} (bh : ∀ {y : ℝ}, 0 < y → y ≤ cap → |B mobiusOverId y-1| ≤ 1/Real.sqrt y+b₀)
    (hs : StrongA) (ha : SmallAB) (hl : LogBoundTo cap)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) (dc : D ≤ cap) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(b₀+0.03*U) + J n*(0.03*V) := by
  have dp : 0<D := by linarith
  have sd := Real.sqrt_pos.mpr dp
  have ld := Real.log_nonneg h1
  let P (k : ℕ) := m n k*credit (D/((k:ℝ)+1))*(Real.log D/Real.sqrt D)
  have mp (k : ℕ) : 0 ≤ m n k := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have pp (k : ℕ) : 0 ≤ P k := mul_nonneg (mul_nonneg (mp k) (credit_range _).1) (div_nonneg ld sd.le)
  have ps : Summable P := by
    apply Summable.of_nonneg_of_le pp _ (((GoldbachEulerProduct.summable_shifted_moment n hn).mul_right 2).mul_right (Real.log D/Real.sqrt D))
    intro k; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (credit_range _).2 (mp k)) (div_nonneg ld sd.le)
  have point (k : ℕ) : |kernel n (k+1)*((B mobiusOverId (D/((k:ℝ)+1))-1)-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))| ≤
      m n k*((1+0.56*Real.log D)/Real.sqrt D+0.03*V)+|kernel n (k+1)| *(b₀+0.03*U)+(P (dbl k)-P k) := by
    let r : ℝ := (k:ℝ)+1
    have rp : 0<r := by dsimp [r];positivity
    have yy : D/((dbl k:ℕ)+1:ℝ) = D/r/2 := by dsimp [dbl,r];push_cast;field_simp; ring
    have xP : P (dbl k) = (m n k/Real.sqrt 2)*credit (D/r/2)*(Real.log D/Real.sqrt D) := by
      dsimp only [P]; rw [yy,dbl,m_double n k he]
    rw [xP,abs_mul]
    have rc : 1 ≤ r := by dsimp [r]; linarith only [Nat.cast_nonneg (α := ℝ) k]
    have yc : D/r ≤ cap := (div_le_self dp.le rc).trans dc
    have aa := mul_le_mul_of_nonneg_left (amort_A_to hs ha hl (div_pos dp rp) yc) ld
    have bb := bh (div_pos dp rp) yc
    have ii := bounds r rp
    rw [Real.sqrt_div dp.le] at aa bb
    have tr := abs_sub (B mobiusOverId (D/r)-1) (Real.log D*A mobiusOverId (D/r))
    rw [abs_mul,abs_of_nonneg ld] at tr
    have q : |(B mobiusOverId (D/r)-1)-Real.log D*A mobiusOverId (D/r)| ≤
        Real.sqrt r*((1+0.56*Real.log D)/Real.sqrt D+0.03*V)+(b₀+0.03*U)+
        (Real.sqrt r/Real.sqrt 2*credit (D/r/2)-Real.sqrt r*credit (D/r))*(Real.log D/Real.sqrt D) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] at aa bb ii tr ⊢
      linarith only [aa,bb,ii,tr]
    apply (mul_le_mul_of_nonneg_left q (abs_nonneg (kernel n (k+1)))).trans_eq
    dsimp [P,m,r]; ring
  have b := transfer n hn P ps pp point
  rw [mainTerm,mainTerm_eq_tsum,←hD]
  exact b.trans_eq (by ring)

theorem convolutionBound {b₀ : ℝ} (bh : ∀ {y : ℝ}, 0 < y → |B mobiusOverId y-1| ≤ 1/Real.sqrt y+b₀)
    (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(b₀+0.03*U) + J n*(0.03*V) :=
  convolutionBoundTo (cap := D) (fun h _ => bh h) hs ha (fun y hy _ => hl y hy) hn he hD h1 le_rfl bounds

theorem convolution (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(0.013+0.03*U) + J n*(0.03*V) :=
  convolutionBound (fun h => allB ha hl h) hs ha hl hn he hD h1 bounds

theorem split_I {D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) :
    Real.log D * I (D/r) ≤ 2 + (Real.log D/10.7)*Real.sqrt r/D^(1/4:ℝ) := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have ld := Real.log_nonneg hd
  have rp : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have extra : 0 ≤ (Real.log D/10.7)*Real.sqrt r/D^(1/4:ℝ) := by positivity
  by_cases h : D ≤ (D/r)^2
  · apply le_trans _ (le_add_of_nonneg_right extra)
    unfold I
    split_ifs with hy
    · have hp : 0 < Real.log (D/r) := Real.log_pos ((by norm_num [K] : 1<K).trans_le hy)
      have hl := Real.log_le_log dp h
      rw [Real.log_pow] at hl
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · simp
  · have dr : D ≤ r^2 := by
      have z : (D/r)^2 < D := lt_of_not_ge h
      rw [div_pow] at z
      have z' := (div_lt_iff₀ (sq_pos_of_pos hr)).mp z
      by_contra! hz
      nlinarith only [z',mul_le_mul_of_nonneg_left hz.le dp.le]
    have hg : D^(1/4:ℝ) ≤ Real.sqrt r := calc
      _ ≤ (r^2)^(1/4:ℝ) := Real.rpow_le_rpow dp.le dr (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,Real.sqrt_eq_rpow]; norm_num
    have hx := mul_le_mul_of_nonneg_left ((I_bound (D/r)).2) ld
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ Real.log D/10.7 by positivity)
    have hq := (le_div_iff₀ rp).mpr hh
    rw [mul_one_div] at hx
    exact (hx.trans hq).trans (le_add_of_nonneg_left (by norm_num))


end GoldbachDyadicMoment
end


-- GoldbachScalarEnvelope
section
namespace GoldbachScalarEnvelope
open GoldbachConvolution GoldbachEulerKernel GoldbachDyadicMoment GoldbachLogOnly
open GoldbachAlternatingHarmonic GoldbachAlternatingConvolution MeasureTheory intervalIntegral

/-- Separate the logarithmic tail, the certified half-power bound and the cells below 4. -/
theorem A_bound_to (hs : StrongA) (ht : SmallAB) {cap : ℝ} (hl : LogBoundTo cap) {y : ℝ} (hy : 0 < y) (yc : y ≤ cap) :
    |A mobiusOverId y| ≤ 0.00281 + 0.56/Real.sqrt y + 1.72/y := by
  have sy := Real.sqrt_pos.mpr hy
  by_cases h : K ≤ y
  · have hlog := hl y ((by norm_num [K] : (11815:ℝ)≤K).trans h) yc
    have hh := (I_bound y).2
    rw [I,if_pos h,←one_div] at hh
    have b := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤0.03)
    have v : 0.03/Real.log y ≤ 0.00281 := by
      rw [div_eq_mul_inv]; simpa only [one_div] using b.trans (by norm_num : 0.03*(1/10.7:ℝ) ≤ 0.00281)
    linarith only [hlog,v,show 0 ≤ 0.56/Real.sqrt y by positivity,show 0 ≤ 1.72/y by positivity]
  by_cases h4 : 4 ≤ y
  · have hb := hs y h4 (le_of_not_ge h)
    have h' : |A mobiusOverId y| ≤ 0.56/Real.sqrt y :=
      (le_div_iff₀ sy).mpr (by linarith only [hb])
    linarith only [h',show 0 ≤ 1.72/y by positivity]
  · have small := (ht y hy (le_of_not_ge h)).1
    have sy2 : Real.sqrt y ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have sq2 : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have frac : 0.86/Real.sqrt y ≤ 1.72/y := by
      apply (div_le_div_iff₀ sy hy).mpr
      have k := mul_le_mul_of_nonneg_right sy2 sy.le
      nlinarith only [k,Real.sq_sqrt hy.le]
    have hp : |A mobiusOverId y| ≤ 1.42/Real.sqrt y :=
      (le_div_iff₀ sy).mpr (by linarith only [sq2,small])
    simp only [div_eq_mul_inv] at hp frac ⊢
    linarith only [hp,frac]

theorem A_bound (hs : StrongA) (ht : SmallAB) (hl : LogBound) {y : ℝ} (hy : 0 < y) :
    |A mobiusOverId y| ≤ 0.00281 + 0.56/Real.sqrt y + 1.72/y :=
  A_bound_to hs ht (cap := y) (fun z hz _ => hl z hz) hy le_rfl

private theorem log_over_sqrt {x : ℝ} (hx : K ≤ x) : Real.log x / Real.sqrt x ≤ 0.051 := by
  have kp : (0:ℝ)<K := by norm_num [K]
  have lk := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num [K] : (2:ℝ)^4 ≤ K)
  rw [Real.log_pow] at lk
  norm_num at lk
  have e : Real.exp 2 ≤ K := (Real.le_log_iff_exp_le kp).mp (by linarith only [lk,Real.log_two_gt_d9])
  apply (Real.log_div_sqrt_antitoneOn (show K ∈ Set.Ici (Real.exp 2) from e) (e.trans hx) hx).trans
  have up := Real.log_le_log kp (by norm_num [K] : K ≤ (2:ℝ)^16)
  rw [Real.log_pow] at up
  have sq : 220 ≤ Real.sqrt K := (Real.le_sqrt (by norm_num) kp.le).mpr (by norm_num [K])
  norm_num at up lk
  exact (div_le_iff₀ (Real.sqrt_pos.mpr kp)).mpr (by linarith only [up,sq,Real.log_two_lt_d9])

/-- Sharpen the additive global smoothed error from 0.013 to 0.0035. -/
theorem allB_to (hs : StrongA) (ht : SmallAB) {cap : ℝ} (hl : LogBoundTo cap) {x : ℝ} (xp : 0<x) (xc : x ≤ cap) :
    |B mobiusOverId x-1| ≤ 1/Real.sqrt x + 0.0035 := by
  have sx := Real.sqrt_pos.mpr xp
  by_cases hx : K ≤ x
  swap
  · have z := (ht x xp (le_of_not_ge hx)).2
    have a : |B mobiusOverId x-1| ≤ 1/Real.sqrt x := (le_div_iff₀ sx).mpr (by linarith only [z])
    linarith
  have x2 := (by norm_num [K] : (2:ℝ) ≤ K).trans hx
  have x1 : 1 ≤ x := by linarith
  have nz : (0:ℝ) ∉ Set.uIcc 1 x := by rw [Set.uIcc_of_le x1];simp
  let a : ℝ := 0.00281*(2/3)
  let b : ℝ := (0.56/Real.sqrt x)*(2/3)
  let c : ℝ := (1.72/x)*(2/3)
  have integr (j t : ℝ) : IntervalIntegrable (fun u : ℝ => j*u^t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [Set.uIcc_of_le x1] at hu
    exact (Real.continuousAt_rpow_const u _ (.inl (by linarith [hu.1]))).continuousWithinAt
  have ic : IntervalIntegrable (fun u : ℝ => c*u⁻¹) volume 1 x := by
    simpa only [Real.rpow_neg_one] using integr c (-1)
  have major := ((integr a (-2)).add (integr b (-(3/2)))).add ic
  have p : |∫ u in 1..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u| ≤
      ∫ u : ℝ in 1..x, (a*u^(-2:ℝ)+b*u^(-(3/2):ℝ))+c*u⁻¹ := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le x1 _ major
    filter_upwards with u
    intro hu
    have up : 0 < u := by linarith [hu.1]
    have ab := A_bound_to hs ht hl (div_pos xp up) ((div_le_self xp.le hu.1.le).trans xc)
    rw [Real.sqrt_div xp.le] at ab
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos up]
    apply (div_le_div_of_nonneg_right (mul_le_mul ab (log_two_sub_S_sharp hu.1.le) (abs_nonneg _) (by positivity)) up.le).trans_eq
    have h2 : u^(-2:ℝ) = u⁻¹*u⁻¹ := by rw [←Real.rpow_neg_one,←Real.rpow_add up]; norm_num
    have h3 : u^(-(3/2):ℝ) = Real.sqrt u*u⁻¹*u⁻¹ := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_neg_one,←Real.rpow_add up,←Real.rpow_add up];norm_num
    rw [h2,h3];dsimp only [a,b,c];field_simp
  rw [← alternating_identity x2,abs_mul,abs_of_pos (Real.log_pos (by norm_num)),
    intervalIntegral.integral_add ((integr a (-2)).add (integr b (-(3/2)))) ic,
    intervalIntegral.integral_add (integr a (-2)) (integr b (-(3/2))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv nz,div_one] at p
  have e2 : (∫ u : ℝ in 1..x,u^(-2:ℝ)) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,nz⟩)]
    norm_num; linarith only [Real.rpow_nonneg xp.le (-1)]
  have e3 : (∫ u : ℝ in 1..x,u^(-(3/2):ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,nz⟩)]
    norm_num;nlinarith only [Real.rpow_nonneg xp.le (-(1/2):ℝ)]
  have m2 := mul_le_mul_of_nonneg_left e2 (show 0≤a by dsimp [a];positivity)
  have m3 := mul_le_mul_of_nonneg_left e3 (show 0≤b by dsimp [b];positivity)
  have log := (div_le_iff₀ sx).mp (log_over_sqrt hx)
  have l' : Real.log x / x ≤ 0.051/Real.sqrt x := by
    apply (div_le_div_iff₀ xp sx).mpr
    have h := mul_le_mul_of_nonneg_right log sx.le
    nlinarith only [h,Real.sq_sqrt xp.le]
  have ml := mul_le_mul_of_nonneg_left l' (by norm_num : (0:ℝ)≤1.72*(2/3))
  have sl : 220 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by dsimp [K] at hx;linarith)
  have ir : 1/Real.sqrt x ≤ 1/220 := (div_le_div_iff₀ sx (by norm_num)).mpr (by linarith)
  have trueL := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (show 0 ≤ 1/Real.sqrt x + 0.0035 by positivity)
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  dsimp only [a,b,c] at m2 m3 p
  simp only [div_eq_mul_inv] at p m2 m3 ml ir trueL ⊢
  linarith only [p,m2,m3,ml,ir,trueL]

theorem allB (hs : StrongA) (ht : SmallAB) (hl : LogBound) {x : ℝ} (xp : 0<x) :
    |B mobiusOverId x-1| ≤ 1/Real.sqrt x + 0.0035 :=
  allB_to hs ht (cap := x) (fun z hz _ => hl z hz) xp le_rfl

end GoldbachScalarEnvelope
end


-- GoldbachDyadicCard
section
namespace GoldbachDyadicCard
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff GoldbachMomentBridge
open GoldbachCardReduction GoldbachDyadicMoment GoldbachLogOnly GoldbachLargeError

/-- Rational endpoint certificates propagate to every larger real cutoff. -/
theorem shape {D t q p a : ℝ} {k : ℕ} (bound : t ≤ D)
    (tlo : (2:ℝ)^8 ≤ t) (thi : t ≤ (2:ℝ)^k) (qp : 0<q) (pp : 0≤p)
    (pow : (t+1)^4 ≤ p^57) (ap : 0≤a) (rt : a^2 ≤ t)
    (check : (0.4*38/q)*p*(2.5+1.415*(k*0.694)) < a) :
    38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D := by
  have tp : 0<t := lt_of_lt_of_le (by norm_num) tlo
  have dp : 1≤D := ((by norm_num : (1:ℝ) ≤ 2^8).trans tlo).trans bound
  have pwr := fractionPower (show 0≤t+1 by linarith) pp pow
  have sl := (Real.le_sqrt ap tp.le).mpr rt
  have l := Real.log_le_log tp thi
  rw [Real.log_pow (2:ℝ) k] at l
  have lup : Real.log t ≤ (k:ℝ)*0.694 := l.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg k))
  have sq : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have pos : 0 ≤ Real.log t := Real.log_nonneg ((by norm_num : (1:ℝ)≤2^8).trans tlo)
  have base : (0.4*38/q)*(t+1)^(4/57:ℝ)*(2.5+Real.sqrt 2*Real.log t) < Real.sqrt t := calc
    _ ≤ (0.4*38/q)*p*(2.5+1.415*((k:ℝ)*0.694)) := by gcongr
    _ < a := check
    _ ≤ _ := sl
  have h := propagate (show 0≤0.4*38/q by positivity) tp bound (by norm_num : (0:ℝ)≤2.5) (logLower _ tlo) base
  have low : 1.4 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have cmp : 1+0.56*Real.log D ≤ 0.4*(2.5+Real.sqrt 2*Real.log D) := by
    nlinarith only [mul_le_mul_of_nonneg_right low (Real.log_nonneg dp)]
  have h' : (0.4*38*(D+1)^(4/57:ℝ)*(2.5+Real.sqrt 2*Real.log D))/q < Real.sqrt D := by
    convert h using 1; ring
  have h'' := (div_lt_iff₀ qp).mp h'
  have w := mul_le_mul_of_nonneg_left cmp (show 0≤38*(D+1)^(4/57:ℝ) by positivity)
  linarith only [w,h'']

/-- Restrict the scalar hypothesis to the same cutoff and reuse the sharp envelope. -/
private theorem convolution_to (hs : StrongA) (ht : SmallAB) {cap : ℝ}
    (hl : LogBoundTo cap) {n : ℕ} (hn : n ≠ 0) (he : Even n)
    {D : ℝ} (hd : D = (cutoff n : ℝ)) (h1 : 1 ≤ D) (hc : D ≤ cap) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0 < r → Real.log D * I (D/r) ≤ U + Real.sqrt r * V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ, |kernel n (k+1)|)*(0.013+0.03*U) + J n*(0.03*V) := by
  apply convolutionBoundTo (cap := cap) (b₀ := 0.013) _ hs ht hl hn he hd h1 hc bounds
  intro y hy yc
  exact (GoldbachScalarEnvelope.allB_to hs ht hl hy yc).trans (by linarith)

private theorem regular_range (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0)
    (he : Even n) {D : ℝ} (hd : D = (cutoff n:ℝ)) (h1 : 1 ≤ D)
    {L q : ℝ} (hL : 0 ≤ L) (logle : Real.log D ≤ L)
    (shape : 38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D)
    (check : q+10*(0.013+0.03*(L/10.7)) < 1) : 1 < mainTerm n := by
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  rw [← hd] at hj
  have ep := convolution_to hs ht hl hn he hd h1 (by rw [hd]) (U:=L/10.7) (V:=0) (fun r _ => by
    rw [mul_zero,add_zero]
    exact (mul_le_mul logle (I_bound (D/r)).2 (I_bound _).1 hL).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  have dp : 0<D := by linarith
  have sd := Real.sqrt_pos.mpr dp
  have beta : 0 ≤ (1+0.56*Real.log D)/Real.sqrt D := by positivity [Real.log_nonneg h1]
  have first : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤ q*(H n-1) := by
    apply (mul_le_mul_of_nonneg_right hj beta).trans
    rw [←mul_div_assoc]
    apply (div_le_iff₀ sd).mpr
    have m := mul_le_mul_of_nonneg_left shape.le (show 0 ≤ H n-1 by linarith)
    linarith only [m]
  have last := mul_le_mul_of_nonneg_right w (show 0 ≤ (0.013+0.03*(L/10.7)) by positivity)
  change _ ≤ 10*(H n-1)*_ at last
  have ck := mul_lt_mul_of_pos_right check (show 0 < H n-1 by linarith)
  linarith only [first,last,ep,ck,neg_le_abs (mainTerm n-H n)]

/-- All analytic cutoffs now require the strong elementary table only through 49152. -/
theorem analytic (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ))
    (hn : n ≠ 0) (he : Even n) (h10 : 10^7 ≤ cutoff n) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have h7 : 10^7 ≤ D := by dsimp [D];exact_mod_cast h10
  have d1 : 1≤D := by linarith
  have dp : 0<D := by linarith
  have ld := Real.log_nonneg d1
  by_cases cut0 : D ≤ 15000000
  · have z := Real.log_le_log dp (cut0.trans (by norm_num : (15000000:ℝ) ≤ 2^24))
    rw [Real.log_pow (2:ℝ) 24] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.4) (by norm_num : (0:ℝ)≤16.7)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^7) (p:=3.11) (a:=3162) (k:=24) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut1 : D ≤ 10^8
  · have z := Real.log_le_log dp (cut1.trans (by norm_num : (10^8:ℝ) ≤ 2^27))
    rw [Real.log_pow (2:ℝ) 27] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.335) (by norm_num : (0:ℝ)≤19)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=15000000) (p:=3.2) (a:=3872) (k:=24) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut2 : D ≤ 10^10
  · have z := Real.log_le_log dp (cut2.trans (by norm_num : (10^10:ℝ) ≤ 2^34))
    rw [Real.log_pow (2:ℝ) 34] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.2) (by norm_num : (0:ℝ)≤23.6)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^8) (p:=3.7) (a:=10000) (k:=27) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut3 : D ≤ 10^12
  · have z := Real.log_le_log dp (cut3.trans (by norm_num : (10^12:ℝ) ≤ 2^40))
    rw [Real.log_pow (2:ℝ) 40] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.04) (by norm_num : (0:ℝ)≤28)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^10) (p:=5.1) (a:=100000) (k:=34) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 10^12 ≤ D := le_of_not_ge cut3
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  obtain ⟨loss1,loss2⟩ := large_losses h12 mass hj
  have e := convolution_to hs ht hl hn he (D:=D) rfl d1 le_rfl (U:=2) (V:=Real.log D/(10.7*D^(1/4:ℝ))) (fun r hr => by
    have h := split_I d1 hr
    convert h using 1; ring)
  have jpos : 0 ≤ J n := tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have comp : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤
      0.4*(J n*((8+(3/2)*Real.log D)/Real.sqrt D)) := by
    have hx : 1+0.56*Real.log D ≤ 0.4*(8+(3/2)*Real.log D) := by linarith only [ld]
    have c := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (Real.sqrt_nonneg D)) jpos
    exact c.trans_eq (by ring)
  have extra : J n*(0.03*(Real.log D/(10.7*D^(1/4:ℝ)))) =
      (75/10.7)*(J n*(Real.log D/(2500*D^(1/4:ℝ)))) := by ring
  rw [extra] at e
  change _ ≤ 10*(H n-1) at w
  linarith only [loss1,loss2,mass,w,comp,e,neg_le_abs (mainTerm n-H n)]

end GoldbachDyadicCard
end


-- GoldbachLowerCutoff
section
namespace GoldbachLowerCutoff
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff
open GoldbachDyadicMoment GoldbachLogOnly GoldbachMomentProducts

/-- The mixed second moment gives a sharper numerator when the signed mass is small. -/
theorem moment_cubic (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ 4.35*(H n)^3*((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have lower : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have hp : 0 < H n := by linarith
  have hmass : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have c : (productCap 2 : ℝ) ≤ 87/20 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr caps_checked.2.2
  have second := (mixed_bounds n 2).trans c
  have vh : V n ≤ 4.35 * (H n)^2 := by
    by_cases v : 0 ≤ V n
    · have hh := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hmass 2) v
      have mv := mul_le_mul_of_nonneg_right (hh.trans second) (sq_nonneg (H n))
      rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), mul_one] at mv
      linarith only [mv]
    · exact (le_of_not_ge v).trans (by positivity)
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  have pow := weight_le_cutoff n hn
  calc
    _ ≤ _ := raw
    _ ≤ (4.35*(H n)^2)*(n:ℝ)^(1/38:ℝ)*H n := by gcongr
    _ = 4.35*(H n)^3*(n:ℝ)^(1/38:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)

/-- Compare both moments with the same signed mass before charging the margin H-1. -/
private theorem coupled {h q w : ℝ} (base : 1.31 ≤ h) (q0 : 0 ≤ q)
    (_w0 : 0 ≤ w) (small : q*(4.35/38)*1.31^3 + w*1.31 < 0.31)
    (slope : q*(4.35/38)*6.5+w ≤ 1)
    (big : q*(1.5-1)+w*1.5 < 1.5-1) (linear : q+w ≤ 1) :
    min (q*(h-1)) (q*(4.35/38)*h^3) + w*h < h-1 := by
  by_cases x : h ≤ 1.5
  · have fac : h^2 + 1.31*h + 1.31^2 ≤ 6.5 := by
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ h) x 2
      linarith only [sq,x]
    have grow := mul_le_mul_of_nonneg_right fac (sub_nonneg.mpr base)
    have diff : h^3-1.31^3 ≤ 6.5*(h-1.31) := by linarith only [grow]
    have cost := mul_le_mul_of_nonneg_left diff (show 0 ≤ q*(4.35/38) by positivity)
    have rise := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr base)
    linarith only [min_le_right (q*(h-1)) (q*(4.35/38)*h^3),small,cost,rise]
  · have rise := mul_le_mul_of_nonneg_right linear (show 0 ≤ h-1.5 by linarith)
    linarith only [min_le_left (q*(h-1)) (q*(4.35/38)*h^3),big,rise]

private theorem regular (hs : StrongA) (ht : SmallAB) {cap : ℝ} (hl : LogBoundTo cap) {n : ℕ} (hn : n ≠ 0) (he : Even n)
    {D : ℝ} (hd : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) (hc : D ≤ cap)
    {L q w : ℝ} (hL : 0 ≤ L) (hlog : Real.log D ≤ L) (q0 : 0 ≤ q) (w0 : 0 ≤ w)
    (hw : 3.75*(0.0035+0.03*(L/10.7)) ≤ w*1.31^2)
    (shape : 38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D)
    (small : q*(4.35/38)*1.31^3 + w*1.31 < 0.31)
    (slope : q*(4.35/38)*6.5+w ≤ 1)
    (big : q*(1.5-1)+w*1.5 < 1.5-1) (linear : q+w ≤ 1) : 1 < mainTerm n := by
  have rawbase : 131/100 ≤ H n := GoldbachMass.kernel_mass_lower hn he
  have base : 1.31 ≤ H n := by linarith only [rawbase]
  have hp : 0 ≤ H n := by linarith
  have wa := GoldbachAbsoluteMass.absolute_scaled_le_fifteen_fourths n hn he
  change _ ≤ (15/4)*H n at wa
  have b0 : 0 ≤ 0.0035+0.03*(L/10.7) := by positivity
  have wraw := mul_le_mul_of_nonneg_right wa b0
  have wcap := mul_le_mul_of_nonneg_right hw hp
  have wb : (∑' k : ℕ,|kernel n (k+1)|)*(0.0035+0.03*(L/10.7)) ≤ w*H n := by
    linarith only [wraw,wcap]
  have ep := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) hs ht hl hn he hd h1 hc (U:=L/10.7) (V:=0) (fun r _ => by
      rw [mul_zero,add_zero]
      exact (mul_le_mul hlog (I_bound (D/r)).2 (I_bound _).1 hL).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  have s := Real.sqrt_pos.mpr (show 0<D by linarith)
  have beta : 0 ≤ (1+0.56*Real.log D)/Real.sqrt D := by positivity [Real.log_nonneg h1]
  have s' : (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ q/38 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ s).mpr (by linarith only [shape])
  have j1 := moment_cutoff n hn he
  have j2 := moment_cubic n hn he
  rw [←hd] at j1 j2
  have a := mul_le_mul_of_nonneg_right j1 beta
  have b := mul_le_mul_of_nonneg_right j2 beta
  have c := mul_le_mul_of_nonneg_left s' (show 0 ≤ (H n-1)*38 by linarith)
  have e := mul_le_mul_of_nonneg_left s' (show 0 ≤ 4.35*(H n)^3 by positivity)
  have budget : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤ min (q*(H n-1)) (q*(4.35/38)*(H n)^3) :=
    le_min (by linarith only [a,c]) (by linarith only [b,e])
  have chk := coupled base q0 w0 small slope big linear
  linarith only [chk,ep,wb,budget,neg_le_abs (mainTerm n-H n)]

private theorem log_bound {x : ℝ} {k : ℕ} (xp : 0 < x) (b : x^3 ≤ (2:ℝ)^k) :
    Real.log x ≤ k*0.694/3 := by
  have l := Real.log_le_log (pow_pos xp 3) b
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  have m := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.694 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg k : (0:ℝ)≤k)
  linarith only [l,m]

private theorem middle_range (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ))
    (hn : n ≠ 0) (he : Even n) (lo : 4000000 ≤ cutoff n) (high : cutoff n < 10^7) :
    1 < mainTerm n := by
  let D : ℝ := cutoff n
  have lb : 4000000 ≤ D := by dsimp [D]; exact_mod_cast lo
  have ub : D ≤ 10^7 := by dsimp [D];exact_mod_cast high.le
  have pos : 0 < D := by linarith
  have one : 1 ≤ D := by linarith
  by_cases split : D ≤ 5000000
  · have log := log_bound (k:=67) pos ((pow_le_pow_left₀ pos.le split 3).trans (by norm_num))
    apply regular hs ht hl hn he (D:=D) rfl one le_rfl (L:=15.5) (q:=0.533) (w:=0.13165)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.533) (t:=4000000) (p:=2.907) (a:=2000) (k:=22) lb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have log := log_bound (k:=70) pos ((pow_le_pow_left₀ pos.le ub 3).trans (by norm_num))
    apply regular hs ht hl hn he (D:=D) rfl one le_rfl (L:=16.2) (q:=0.504) (w:=0.1362)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.504) (t:=5000000) (p:=2.952) (a:=2236) (k:=23) (le_of_not_ge split)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem lower_range (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ))
    (hn : n ≠ 0) (he : Even n) (lo : 1900000 ≤ cutoff n) (high : cutoff n < 4000000) :
    1 < mainTerm n := by
  let D : ℝ := cutoff n
  have lb : 1900000 ≤ D := by dsimp [D];exact_mod_cast lo
  have ub : D ≤ 4000000 := by dsimp [D];exact_mod_cast high.le
  have pos : 0 < D := by linarith
  have one : 1 ≤ D := by linarith
  by_cases split : D ≤ 2^21
  · have log := log_bound (k:=63) pos ((pow_le_pow_left₀ pos.le split 3).trans (by norm_num))
    apply regular hs ht hl hn he (D:=D) rfl one le_rfl (L:=14.6) (q:=0.704) (w:=0.0971)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.704) (t:=1900000) (p:=2.759) (a:=1378) (k:=21) lb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have log := log_bound (k:=66) pos ((pow_le_pow_left₀ pos.le ub 3).trans (by norm_num))
    apply regular hs ht hl hn he (D:=D) rfl one le_rfl (L:=15.3) (q:=0.675) (w:=0.1014)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.675) (t:=2^21) (p:=2.778) (a:=1448) (k:=21) (le_of_not_ge split)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem analytic (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n) (lo : 4000000 ≤ cutoff n) :
    1 < mainTerm n := by
  by_cases big : 10^7 ≤ cutoff n
  · exact GoldbachDyadicCard.analytic hs ht hl hn he big
  · exact middle_range hs ht hl hn he lo (lt_of_not_ge big)

/-- The sharper smoothed error and the exact Euler factor at 3 extend the analytic interval. -/
theorem analytic1900k (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n) (lo : 1900000 ≤ cutoff n) :
    1 < mainTerm n := by
  by_cases big : 4000000 ≤ cutoff n
  · exact analytic hs ht hl hn he big
  · exact lower_range hs ht hl hn he lo (lt_of_not_ge big)

end GoldbachLowerCutoff
end


-- GoldbachMixedMoments
section
namespace GoldbachMixedMoments
open GoldbachMiddle GoldbachCutoff GoldbachMomentProducts

theorem weight50_le_cutoff (n : ℕ) (hn : n ≠ 0) :
    (n:ℝ)^(1/50:ℝ) ≤ ((cutoff n:ℝ)+1)^(4/75:ℝ) := by
  have key : (n:ℝ)^3 ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (cube_lt n (Nat.pos_of_ne_zero hn)).le
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^3) key (by norm_num : 0 ≤ (1/150:ℝ))
  rw [← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((cutoff n:ℝ)+1) 8, ← Real.rpow_mul (by positivity)] at hm
  norm_num at hm ⊢
  exact hm


private theorem convert_mixed {j v h g e c u : ℝ} (t : ℕ) (hp : 0 < h) (cg : 0 ≤ c)
    (gp : 0 ≤ g) (ge : g ≤ e) (inv : h⁻¹ ≤ u) (mixed : v*u^t ≤ c)
    (raw : j ≤ v*g*h) : j ≤ c*h^(t+1)*e := by
  have vu : v ≤ c*h^t := by
    by_cases v0 : 0 ≤ v
    · have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) inv t) v0
      have m := mul_le_mul_of_nonneg_right (b.trans mixed) (pow_nonneg hp.le t)
      rwa [inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hp.ne'),mul_one] at m
    · exact (le_of_not_ge v0).trans (by positivity)
  calc
    j ≤ v*g*h := raw
    _ ≤ c*h^t*g*h := by gcongr
    _ = c*h^(t+1)*g := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ge (by positivity)

theorem moments (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ 24.5*H n*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 8.3*(H n)^2*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 4.35*(H n)^3*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 3.35*(H n)^4*((cutoff n:ℝ)+1)^(4/75:ℝ) := by
  have hp : 0 < H n := lt_trans (by norm_num) (GoldbachMass.kernel_mass_gt_one hn he)
  have inv : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  have raw50 : J n ≤ GoldbachMoment50.V n*(n:ℝ)^(1/50:ℝ)*H n := GoldbachNumerator50.numerator n he hn
  have c0 : (productCap 0:ℝ) ≤ 24.5 := by
    have h : (productCap 0:ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr caps_checked.1
    linarith only [h]
  have c1 : (productCap 1:ℝ) ≤ 8.3 := by
    have h : (productCap 1:ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr caps_checked.2.1
    linarith only [h]
  have c3 : GoldbachMoment50.V n * U n ^ 3 ≤ 3.35 := by
    linarith only [GoldbachMoment50.mixed_three n]
  refine ⟨?_,?_,GoldbachLowerCutoff.moment_cubic n hn he,?_⟩
  · simpa using convert_mixed 0 hp (by norm_num : (0:ℝ) ≤ 24.5) (by positivity)
      (weight_le_cutoff n hn) inv ((mixed_bounds n 0).trans c0) raw
  · simpa using convert_mixed 1 hp (by norm_num : (0:ℝ) ≤ 8.3) (by positivity)
      (weight_le_cutoff n hn) inv ((mixed_bounds n 1).trans c1) raw
  · exact convert_mixed 3 hp (by norm_num : (0:ℝ) ≤ 3.35) (by positivity)
      (weight50_le_cutoff n hn) inv c3 raw50

end GoldbachMixedMoments
end


-- GoldbachMixedBudget
section
namespace GoldbachMixedBudget
open Set

/-- A positive power with an affine error is controlled throughout an interval by
its two endpoints. -/
theorem from_endpoints {c w lo hi x : ℝ} {m : ℕ} (hc : 0 ≤ c) (hw : w ≤ 1)
    (low : 0 ≤ lo) (xlo : lo ≤ x) (xhi : x ≤ hi)
    (left : c*lo^m+w*lo < lo-1) (right : c*hi^m+w*hi < hi-1) :
    c*x^m+w*x < x-1 := by
  let f := fun y : ℝ => c*y^m-(1-w)*y
  have hf : ConvexOn ℝ (Ici 0) f :=
    (ConvexOn.smul hc (convexOn_pow m)).sub
      (ConcaveOn.smul (sub_nonneg.mpr hw) (concaveOn_id (convex_Ici _)))
  have hseg := (hf.convex_lt (-1)).segment_subset (x:=lo) (y:=hi)
    ⟨low,show f lo < -1 by dsimp [f]; linarith only [left]⟩
    ⟨low.trans (xlo.trans xhi),show f hi < -1 by dsimp [f]; linarith only [right]⟩
  rw [segment_eq_Icc (xlo.trans xhi)] at hseg
  have h := (hseg ⟨xlo,xhi⟩).2
  dsimp [f] at h
  linarith only [h]

/-- Compare the four estimates for a common Euler mass. -/
theorem positive {h j : ℝ} (low : 1.31 ≤ h)
    (fourth : j ≤ 0.0183*3.35*h^4) (third : j ≤ 0.0229*4.35*h^3)
    (second : j ≤ 0.0229*8.3*h^2) (first : j ≤ 0.0229*24.5*h) :
    j+0.0965*h < h-1 := by
  by_cases a : h ≤ 1.65
  · have e := from_endpoints (c:=0.0183*3.35) (w:=0.0965) (m:=4)
      (by norm_num) (by norm_num) (by norm_num) low a (by norm_num) (by norm_num)
    linarith only [e,fourth]
  by_cases b : h ≤ 1.91
  · have e := from_endpoints (c:=0.0229*4.35) (w:=0.0965) (m:=3)
      (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge a) b (by norm_num) (by norm_num)
    linarith only [e,third]
  by_cases d : h ≤ 2.95
  · have e := from_endpoints (c:=0.0229*8.3) (w:=0.0965) (m:=2)
      (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge b) d (by norm_num) (by norm_num)
    linarith only [e,second]
  linarith only [first,le_of_not_ge d]

end GoldbachMixedBudget
end


-- GoldbachMomentShape
section
namespace GoldbachMomentShape

private theorem fourthRootBound {x p : ℝ} {m : ℕ} (xh : 0 ≤ x) (ph : 0 ≤ p) (m0 : 0 < m)
    (bound : x^4 ≤ p^m) : x^(4/(m:ℝ)) ≤ p := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have hh := Real.rpow_le_rpow (pow_nonneg xh 4) bound (one_div_nonneg.mpr mr.le)
  rw [← Real.rpow_natCast_mul xh, ← Real.rpow_natCast_mul ph] at hh
  simpa [div_eq_mul_inv, mr.ne'] using hh

private theorem slab {D hi L p r s : ℝ} {k : ℕ}
    (lo : 1 ≤ D) (upper : D ≤ hi) (hlog : hi^32 ≤ (2:ℝ)^k)
    (hL : k*0.69315/32 ≤ L) (bigL : L ≤ 14.5)
    (pp : 0 ≤ p) (rp : 0 ≤ r) (lower : s^2 ≤ D)
    (pb : (hi+1)^4 ≤ p^57) (rb : (hi+1)^4 ≤ r^75)
    (pu : p*(1+0.56*L) ≤ 0.0229*s) (ru : r*(1+0.56*L) ≤ 0.0183*s) :
    Real.log D ≤ 14.5 ∧
    (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0229 ∧
    (D+1)^(4/75:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0183 := by
  have pos : 0 < D := by linarith
  have lh := Real.log_le_log (pow_pos pos 32) ((pow_le_pow_left₀ pos.le upper 32).trans hlog)
  rw [Real.log_pow,Real.log_pow] at lh
  push_cast at lh
  have kh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.69315 by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have dl : Real.log D ≤ L := by linarith only [lh,kh,hL]
  have up := pow_le_pow_left₀ (by linarith : 0 ≤ D+1) (add_le_add_left upper 1) 4
  have q0 := fourthRootBound (by linarith : 0 ≤ D+1) pp (by decide : 0<57) (up.trans pb)
  have q1 := fourthRootBound (by linarith : 0 ≤ D+1) rp (by decide : 0<75) (up.trans rb)
  have rt := Real.le_sqrt_of_sq_le lower
  have sr := Real.sqrt_pos.mpr pos
  have g0 : 0 ≤ 1+0.56*Real.log D := by positivity [Real.log_nonneg lo]
  have gc : 1+0.56*Real.log D ≤ 1+0.56*L := by linarith only [dl]
  refine ⟨dl.trans bigL,?_,?_⟩
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ sr).mpr
    have z := (mul_le_mul q0 gc g0 pp).trans pu
    linarith only [z,rt]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ sr).mpr
    have z := (mul_le_mul q1 gc g0 rp).trans ru
    linarith only [z,rt]

/-- Uniform shape bounds from rational endpoint comparisons on five intervals. -/
theorem bounds {D : ℝ} (lo : 1048576 ≤ D) (hi : D ≤ 1900000) :
    Real.log D ≤ 14.5 ∧
    (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0229 ∧
    (D+1)^(4/75:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0183 := by
  have d1 : 1 ≤ D := by linarith
  by_cases b0 : D ≤ 1080000
  · apply slab (L:=13.907) (p:=2.651) (r:=2.098) (s:=1024) (k:=642) d1 b0
      (by exact_mod_cast (by decide +kernel : (1080000:ℕ)^32 ≤ 2^642)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1024:ℝ)^2 ≤ 1048576).trans (lo)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b1 : D ≤ 1200000
  · apply slab (L:=14.015) (p:=2.671) (r:=2.11) (s:=1039) (k:=647) d1 b1
      (by exact_mod_cast (by decide +kernel : (1200000:ℕ)^32 ≤ 2^647)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1039:ℝ)^2 ≤ 1080000).trans (le_of_not_ge b0)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b2 : D ≤ 1430000
  · apply slab (L:=14.188) (p:=2.704) (r:=2.13) (s:=1095) (k:=655) d1 b2
      (by exact_mod_cast (by decide +kernel : (1430000:ℕ)^32 ≤ 2^655)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1095:ℝ)^2 ≤ 1200000).trans (le_of_not_ge b1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b3 : D ≤ 1750000
  · apply slab (L:=14.383) (p:=2.743) (r:=2.153) (s:=1195) (k:=664) d1 b3
      (by exact_mod_cast (by decide +kernel : (1750000:ℕ)^32 ≤ 2^664)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1195:ℝ)^2 ≤ 1430000).trans (le_of_not_ge b2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply slab (L:=14.47) (p:=2.759) (r:=2.163) (s:=1322) (k:=668) d1 hi
    (by exact_mod_cast (by decide +kernel : (1900000:ℕ)^32 ≤ 2^668)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((by norm_num : (1322:ℝ)^2 ≤ 1750000).trans (le_of_not_ge b3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end GoldbachMomentShape
end


-- GoldbachCutoff1048576
section
namespace GoldbachCutoff1048576
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff
open GoldbachDyadicMoment GoldbachLogOnly GoldbachMomentProducts

theorem middle (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n)
    (lo : 1048576 ≤ cutoff n) (hi : cutoff n ≤ 1900000) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have hd : D = (cutoff n:ℝ) := rfl
  have lb : 1048576 ≤ D := by dsimp [D]; exact_mod_cast lo
  have ub : D ≤ 1900000 := by dsimp [D]; exact_mod_cast hi
  have h1 : 1 ≤ D := by linarith
  have hc : D ≤ (cutoff n:ℝ) := le_rfl
  obtain ⟨hlog,g38,g50⟩ := GoldbachMomentShape.bounds lb ub
  have hw : 3.75*(0.0035+0.03*(14.5/10.7)) ≤ (0.0965:ℝ)*1.31^2 := by norm_num
  have rawbase : 131/100 ≤ H n := GoldbachMass.kernel_mass_lower hn he
  have base : 1.31 ≤ H n := by linarith only [rawbase]
  have hp : 0 ≤ H n := by linarith
  have wa := GoldbachAbsoluteMass.absolute_scaled_le_fifteen_fourths n hn he
  change _ ≤ (15/4)*H n at wa
  have b0 : (0:ℝ) ≤ 0.0035+0.03*(14.5/10.7) := by positivity
  have wraw := mul_le_mul_of_nonneg_right wa b0
  have wcap := mul_le_mul_of_nonneg_right hw hp
  have wb : (∑' k : ℕ,|kernel n (k+1)|)*(0.0035+0.03*(14.5/10.7)) ≤ 0.0965*H n := by
    linarith only [wraw,wcap]
  have ep := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) hs ht hl hn he hd h1 hc (U:=14.5/10.7) (V:=0) (fun r _ => by
      rw [mul_zero,add_zero]
      exact (mul_le_mul hlog (I_bound (D/r)).2 (I_bound _).1 (by norm_num : (0:ℝ) ≤ 14.5)).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep

  let beta := (1+0.56*Real.log D)/Real.sqrt D
  have bpos : 0 ≤ beta := by dsimp [beta]; positivity [Real.log_nonneg h1]
  obtain ⟨j1,j2,j3,j4⟩ := GoldbachMixedMoments.moments n hn he
  rw [←hd] at j1 j2 j3 j4
  have amount {c g t : ℝ} (cp : 0 ≤ c) (a : J n ≤ c*g) (b : g*beta ≤ t) :
      J n*beta ≤ t*c := by
    have e := mul_le_mul_of_nonneg_right a bpos
    have f := mul_le_mul_of_nonneg_left b cp
    linarith only [e,f]
  have a := amount (c:=24.5*H n) (by positivity) j1 g38
  have b := amount (c:=8.3*(H n)^2) (by positivity) j2 g38
  have c := amount (c:=4.35*(H n)^3) (by positivity) j3 g38
  have e := amount (c:=3.35*(H n)^4) (by positivity) j4 g50
  have chk := GoldbachMixedBudget.positive (j:=J n*beta) base
    (by linarith only [e]) (by linarith only [c]) (by linarith only [b]) (by linarith only [a])
  dsimp [beta] at chk
  linarith only [chk,ep,wb,neg_le_abs (mainTerm n-H n)]

theorem analytic (hs : StrongA) (ht : SmallAB) {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n)
    (cut : 1048576 ≤ cutoff n) : 1 < mainTerm n := by
  by_cases hi : 1900000 ≤ cutoff n
  · exact GoldbachLowerCutoff.analytic1900k hs ht hl hn he hi
  · exact middle hs ht hl hn he cut (le_of_not_ge hi)

end GoldbachCutoff1048576
end


-- GoldbachSiblingTransfer
section
namespace GoldbachSiblingTransfer
open GoldbachConvolution GoldbachEulerKernel GoldbachDyadicMoment GoldbachCutoff GoldbachMiddle

/-- Transfer the exact H1 premise, not a separate finite table; all logarithmic
    tests are restricted to the actual cutoff. Adapted from Shuyue Wei's
    Goldbach-H1-Lean (Apache-2.0), commit c3b42ef70c6f1f913a284eca7aff81704585e475. -/
theorem sibling : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H2 := by
  intro hSmall cap n hn he
  dsimp only
  intro hD hc hLog
  have hs : StrongA := by
    intro y hy hu
    simpa only [A, mobiusOverId_apply] using (hSmall y (by linarith) hu).2 hy
  have ht : SmallAB := by
    intro y hy hu
    simpa only [A, B, mobiusOverId_apply] using (hSmall y hy hu).1
  have hl : LogBoundTo (cutoff n : ℝ) := by
    intro y hy hu
    simpa only [A, mobiusOverId_apply] using hLog y hy (hu.trans hc)
  exact GoldbachCutoff1048576.analytic hs ht hl hn he hD

end GoldbachSiblingTransfer
end


theorem result : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H2 := GoldbachSiblingTransfer.sibling

end Child1

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 :=
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.main Child0.result Child1.result
