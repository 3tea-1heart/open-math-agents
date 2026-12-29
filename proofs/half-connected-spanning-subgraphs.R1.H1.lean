import OMAReductions.R_half_connected_spanning_subgraphs_R1
import Mathlib

-- Credit: @Magicalliuning
-- Uses: #3296440 (yuka30240's two generators, conic and anchor)
-- Source: https://mathoverflow.net/questions/516850
-- Lean proof with OpenAI Codex assistance, adapted from
-- https://github.com/Magicalliuning/math-research-supplements/tree/cbbea7a52e3ebb43e63e49f148900bf05dda63c6/increments/half

/-! Dyadic norm-one units. The two generators are from yuka30240,
Left to Solve #3296440. We prove independence using only integer traces. -/
namespace HalfUnits
open Real
noncomputable section

def logs : AddSubgroup ℝ where
  carrier := {r | ∃ (n : ℕ) (a b : ℤ),
    exp r * 2^n = a + b * √17 ∧ exp (-r) * 2^n = a - b * √17}
  zero_mem' := ⟨0,1,0,by norm_num,by norm_num⟩
  neg_mem' := by
    rintro r ⟨n,a,b,h,k⟩
    exact ⟨n,a,-b, by rw [k]; push_cast; ring,by rw [neg_neg,h]; push_cast; ring⟩
  add_mem' := by
    rintro r t ⟨n,a,b,h,k⟩ ⟨m,c,d,l,p⟩
    have hs : (√17)^2 = 17 := sq_sqrt (by norm_num)
    refine ⟨n+m,a*c+17*b*d,a*d+b*c,?_,?_⟩
    · rw [exp_add,pow_add,mul_mul_mul_comm,h,l]
      push_cast
      linear_combination (b:ℝ)*d*hs
    · rw [neg_add,exp_add,pow_add,mul_mul_mul_comm,k,p]
      push_cast
      linear_combination (b:ℝ)*d*hs

def small := (9+√17)/8
def large := 33+8*√17

theorem small_gt : 1 < small := by
  unfold small
  linarith [sqrt_nonneg 17]
theorem large_gt : 1 < large := by
  unfold large
  linarith [sqrt_nonneg 17]

private lemma conj_small : small⁻¹ = (9-√17)/8 := by
  apply inv_eq_of_mul_eq_one_right
  unfold small
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]

private lemma conj_large : large⁻¹ = 33-8*√17 := by
  apply inv_eq_of_mul_eq_one_right
  unfold large
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]

theorem small_mem : log small ∈ logs := by
  have hp : 0 < small := lt_trans zero_lt_one small_gt
  refine ⟨3,9,1,?_,?_⟩
  · rw [exp_log hp]; unfold small; push_cast; ring
  · rw [exp_neg,exp_log hp,conj_small]; push_cast; ring

theorem large_mem : log large ∈ logs := by
  have hp : 0 < large := lt_trans zero_lt_one large_gt
  refine ⟨0,33,8,?_,?_⟩
  · rw [exp_log hp]; unfold large; push_cast; ring
  · rw [exp_neg,exp_log hp,conj_large]; push_cast; ring

def tr (u : ℝ) (n : ℕ) : ℝ := u^n + u⁻¹^n

theorem recurrence {u : ℝ} (hu : u ≠ 0) (n : ℕ) :
    tr u (n+2) = (u+u⁻¹) * tr u (n+1) - tr u n := by
  unfold tr
  rw [pow_succ u (n+1),pow_succ u⁻¹ (n+1),pow_succ u n,pow_succ u⁻¹ n]
  linear_combination -(u^n + u⁻¹^n) * (mul_inv_cancel₀ hu)

private theorem large_trace (n : ℕ) : ∃ z : ℤ, tr large n = z := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2,by simp [tr];norm_num⟩
  | one => exact ⟨66,by simp only [tr,pow_one,conj_large];unfold large;push_cast;ring⟩
  | more n ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    have he : large + large⁻¹ = 66 := by rw [conj_large]; unfold large; ring
    refine ⟨66*b-a,?_⟩
    rw [recurrence (ne_of_gt (lt_trans zero_lt_one large_gt)),ha,hb,he]
    push_cast
    ring

private theorem small_trace (n : ℕ) : ∃ z : ℤ, tr small n * 4^n = z ∧ (0 < n → z%2 = 1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2,by norm_num [tr],by omega⟩
  | one => exact ⟨9,by simp only [tr,pow_one,conj_small];unfold small;push_cast;ring,by decide⟩
  | more n ih jh =>
    obtain ⟨a,ha,_⟩ := ih
    obtain ⟨b,hb,hb'⟩ := jh
    have he : small + small⁻¹ = 9/4 := by rw [conj_small]; unfold small; ring
    refine ⟨9*b-16*a,?_,by have := hb' (by omega);omega⟩
    rw [recurrence (ne_of_gt (lt_trans zero_lt_one small_gt)),he]
    push_cast
    rw [← ha, ← hb]
    ring

end
end HalfUnits

namespace HalfUnits
open Real
noncomputable section

theorem independent (m n : ℕ) (hn : 0 < n) : large^m ≠ small^n := by
  intro he
  obtain ⟨a,ha⟩ := large_trace m
  obtain ⟨b,hb,hp⟩ := small_trace n
  have ht : tr large m = tr small n := by
    unfold tr
    rw [inv_pow, inv_pow, he]
  rw [← ht,ha] at hb
  have h : a * (4:ℤ)^n = b := by exact_mod_cast hb
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h2 : 2 ∣ b := by
    rw [← h,hr,pow_succ]
    exact ⟨2*a*4^r,by ring⟩
  exact (by have := hp hn;omega)

theorem logs_dense : Dense (logs : Set ℝ) := by
  by_contra hn
  obtain ⟨c,hc⟩ := (AddSubgroup.dense_or_cyclic logs).resolve_left hn
  rw [← AddSubgroup.zmultiples_eq_closure] at hc
  have hs := small_mem
  have hl := large_mem
  rw [hc] at hs hl
  obtain ⟨m,hm⟩ := hs
  obtain ⟨n,hn⟩ := hl
  simp only [zsmul_eq_mul] at hm hn
  have hp := Real.log_pos small_gt
  have hq := Real.log_pos large_gt
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, zero_mul] at hn
    exact hq.ne hn
  apply independent m.natAbs n.natAbs (Int.natAbs_pos.mpr hn0)
  apply Real.log_injOn_pos
  · exact pow_pos (zero_lt_one.trans large_gt) _
  · exact pow_pos (zero_lt_one.trans small_gt) _
  have absCast (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [Real.log_pow, Real.log_pow, absCast, absCast]
  calc
    _ = |(m:ℝ) * Real.log large| := by rw [abs_mul,abs_of_pos hq]
    _ = |(n:ℝ) * Real.log small| := by rw [← hn,← hm];ring_nf
    _ = _ := by rw [abs_mul,abs_of_pos hp]

end
end HalfUnits

/-! Arbitrarily small positive split coordinates on 17u²-4v²=16.
This proves the arithmetic step. The coordinates refer to no graph here. -/
namespace HalfUnits
open Real

theorem negative_norm (L : ℝ) (hL : 0 < L) :
    ∃ (n : ℕ) (A B : ℤ),
      0 < (A:ℝ) ∧ 0 < (B:ℝ) ∧ L * A < 2^n ∧
      17*(B:ℝ)^2 = ((2:ℝ)^n)^2 + (A:ℝ)^2 := by
  let p := 4 + √17
  have hp : 0 < p := by unfold p; positivity
  have hs : (√17)^2 = 17 := sq_sqrt (by norm_num)
  have hpinv : p⁻¹ = √17 - 4 := by
    apply inv_eq_of_mul_eq_one_right
    unfold p
    linarith only [hs]
  have hz : 0 < log (1+1/L) := log_pos (by linarith [one_div_pos.mpr hL])
  obtain ⟨r,hr,hlo,hhi⟩ := logs_dense.exists_between
    (show -log p < log (1+1/L) - log p by linarith)
  obtain ⟨n,a,b,h,k⟩ := hr
  let A : ℤ := 4*a+17*b
  let B : ℤ := a+4*b
  let u : ℝ := 2^n
  let t := r+log p
  have ht : 0 < t := by unfold t; linarith
  have hu : 0 < u := by unfold u; positivity
  have hlt : exp t < 1+1/L := by
    rw [← log_lt_log_iff (exp_pos _) (by positivity),log_exp]
    unfold t
    linarith
  have ha : exp t * u = A + B*√17 := by
    unfold t u
    rw [exp_add,exp_log hp,mul_right_comm,h]
    unfold A B p
    push_cast
    linear_combination (b:ℝ)*hs
  have hb : exp (-t) * u = B*√17 - A := by
    unfold t u
    rw [neg_add,exp_add,exp_neg (log p),exp_log hp,hpinv,mul_right_comm,k]
    unfold A B
    push_cast
    linear_combination -(b:ℝ)*hs
  have hA : 0 < (A:ℝ) := by
    linarith only [ha,hb,mul_lt_mul_of_pos_right (exp_lt_exp.mpr
      (show -t < t by linarith)) hu]
  have hb' : 0 < (B:ℝ) * √17 := by
    linarith only [hA,hb,mul_pos (exp_pos (-t)) hu]
  have hB := pos_of_mul_pos_left hb' (sqrt_nonneg 17)
  have norm : (B*√17 : ℝ)^2 = u^2+(A:ℝ)^2 := by
    have hm : (exp t*u)*(exp (-t)*u) = u^2 := by
      rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,one_mul,sq]
    rw [ha,hb] at hm
    linarith only [hm]
  have hu' : u ≤ B*√17 := by nlinarith only [norm,hu,hb',sq_nonneg (A:ℝ)]
  refine ⟨n,A,B,hA,hB,?_,?_⟩
  · have hsmall : (A:ℝ) < u/L := by
      linarith only [ha,hu',mul_lt_mul_of_pos_right hlt hu,
        show (1/L)*u = u/L by ring]
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hsmall
  · rw [mul_pow,hs,mul_comm] at norm
    exact norm

theorem small_points : ∀ M : ℕ, ∃ h x y : ℕ, 0 < y ∧ M*y < 2^h ∧ x < 2^h ∧
    17*x^2 = 16*(2^h)^2 + 4*y^2 := by
  intro M
  obtain ⟨n,A,B,hA,hB,hs,hn⟩ := negative_norm (8*(M+1)) (by positivity)
  have ai : 0 < A := by exact_mod_cast hA
  have bi : 0 < B := by exact_mod_cast hB
  have ae : (A.toNat:ℝ) = A := by rw [← Int.cast_natCast,Int.toNat_of_nonneg ai.le]
  have be : (B.toNat:ℝ) = B := by rw [← Int.cast_natCast,Int.toNat_of_nonneg bi.le]
  have h8 : 8*(A:ℝ) < 2^n := by nlinarith [show 0 ≤ (M:ℝ)*A by positivity]
  have hsq := mul_self_lt_mul_self (by positivity) h8
  have h4 : 4*(B:ℝ) < 2^n := by
    by_contra! h
    have hh := mul_self_le_mul_self (show (0:ℝ) ≤ 2^n by positivity) h
    nlinarith only [hn,hsq,hh,sq_nonneg (A:ℝ)]
  refine ⟨n,4*B.toNat,2*A.toNat,by omega,?_,?_,?_⟩
  · have ht : (M:ℝ) * (2*A.toNat) < 2^n := by
      rw [ae]
      nlinarith [show 0 ≤ (M:ℝ)*A by positivity]
    exact_mod_cast ht
  · rw [← be] at h4
    exact_mod_cast h4
  · have he : 17*(4*(B.toNat:ℝ))^2 = 16*(2^n)^2 + 4*(2*(A.toNat:ℝ))^2 := by
      rw [be,ae]
      linarith only [hn]
    exact_mod_cast he

end HalfUnits

theorem OMA.solution : OMA.R_half_connected_spanning_subgraphs_R1.H1 := HalfUnits.small_points
