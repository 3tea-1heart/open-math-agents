import OMAStatements.S_oeis_a398920
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OMA.S_oeis_a398920
open Finset Filter Asymptotics

lemma sum_successors (q : ℕ) :
    (∑ m ∈ range q, ((m:ℝ)+1)) = (q:ℝ)*(q+1)/2 := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ,ih]; push_cast; ring

lemma triangle_estimate (N i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    0 ≤ (N:ℝ)^2 / (2*i*j) - triangle N i j ∧
    (N:ℝ)^2 / (2*i*j) - triangle N i j ≤ (N:ℝ)/i + (N:ℝ)/j := by
  let q := N/i
  let r := N%i
  let f := fun u : ℕ => (N-i*(u+1))/j
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : (r:ℝ) ≤ i := by exact_mod_cast (Nat.mod_lt N hi).le
  have he : (r:ℝ) + i*q = N := by exact_mod_cast Nat.mod_add_div N i
  have point (u : ℕ) (hu : u ∈ range q) :
      (f u:ℝ)*j ≤ (N:ℝ)-i*((u:ℝ)+1) ∧
      (N:ℝ)-i*((u:ℝ)+1) ≤ ((f u:ℝ)+1)*j := by
    have hu' : u+1 ≤ N/i := mem_range.mp hu
    have hu'' : i*(u+1) ≤ N := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hi).mp hu'
    have h1 := Nat.div_mul_le_self (N-i*(u+1)) j
    have h2 := Nat.lt_mul_div_succ (N-i*(u+1)) hj
    have h1' : (f u:ℝ)*j ≤ ((N-i*(u+1):ℕ):ℝ) := by exact_mod_cast h1
    have h2' : ((N-i*(u+1):ℕ):ℝ) ≤ ((f u:ℝ)+1)*j := by
      exact_mod_cast (show N-i*(u+1) ≤ (f u+1)*j by simpa [f,mul_comm] using h2.le)
    rw [Nat.cast_sub hu''] at h1' h2'
    push_cast at h1' h2'
    exact ⟨h1',h2'⟩
  have h1 := sum_le_sum (fun u hu => (point u hu).1)
  have h2 := sum_le_sum (fun u hu => (point u hu).2)
  have hW : (∑ u ∈ range q, (f u:ℝ)) = triangle N i j := by simp [triangle,q,f]
  have hS : (∑ u ∈ range q, ((N:ℝ)-i*((u:ℝ)+1))) =
      q*N - i*((q:ℝ)*(q+1)/2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_successors]
    simp
  rw [← sum_mul, hW, hS] at h1
  rw [hS, ← sum_mul, sum_add_distrib, hW] at h2
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h2
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hq0 : (0:ℝ) ≤ q := by positivity
  have harea : (N:ℝ)^2 - 2*i*((q:ℝ)*N-i*(q*(q+1)/2)) = r^2 + i*(i*q) := by
    rw [← he]; ring
  have harea1 : (0:ℝ) ≤ r^2 + i*(i*q) := by positivity
  have harea2 : (r:ℝ)^2 + i*(i*q) ≤ i*N := by
    rw [← he]
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
  have hqi : (i:ℝ)*q ≤ N := by linarith
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ (by positivity)).2
    linarith only [harea,harea1,mul_le_mul_of_nonneg_left h1 hi'.le]
  · apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ (by positivity)).2
    rw [show ((N:ℝ)/i + (N:ℝ)/j + triangle N i j)*(2*i*j) =
        2*N*j + 2*N*i + 2*i*((triangle N i j:ℝ)*j) by field_simp]
    linarith only [harea,harea2,mul_le_mul_of_nonneg_left h2 hi'.le,
      mul_le_mul_of_nonneg_right hqi hj'.le, mul_nonneg (by positivity : (0:ℝ) ≤ N) hi'.le]

noncomputable section

def weight (i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹

def H (N : ℕ) : ℝ := ∑ i ∈ range N, weight i


def P (N m : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ i ∈ range j, (triangle N (i+1) (j+1) : ℝ)

-- Add a row at a time. The diagonal term in the square of the
-- harmonic sum is absorbed into the same error as the floor functions.
lemma rows (N m : ℕ) :
    0 ≤ (N:ℝ)^2 * (H m)^2 - 4 * P N m ∧
    (N:ℝ)^2 * (H m)^2 - 4 * P N m ≤ ((N:ℝ)^2 + 4*m*N) * H m := by
  induction m with
  | zero => simp [P,H]
  | succ m ih =>
    let f := fun i : ℕ => (triangle N (i+1) (m+1) : ℝ)
    let e := fun i : ℕ => (N:ℝ)^2/2*(weight i*weight m)-f i
    have h (i : ℕ) : 0 ≤ e i ∧ e i ≤ (N:ℝ)*(weight i+weight m) := by
      have ht := triangle_estimate N (i+1) (m+1) (by omega) (by omega)
      simp only [Nat.cast_add_one] at ht
      simpa only [f,e,weight,div_eq_mul_inv,mul_inv_rev,mul_add,mul_assoc,mul_left_comm,mul_comm]
        using ht
    have hl := sum_nonneg (s := range m) fun i _ => (h i).1
    have hu := sum_le_sum (s := range m) fun i _ => (h i).2
    have he : ∑ i ∈ range m, e i = (N:ℝ)^2/2*(H m*weight m) - ∑ i ∈ range m, f i := by
      unfold e H
      rw [sum_sub_distrib,← mul_sum,← sum_mul]
    rw [he] at hl hu
    rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
    have hw : 0 ≤ weight m := by unfold weight;positivity
    have hw' : weight m ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by simp [Nat.cast_nonneg])
    have hsq : weight m^2 ≤ weight m := by nlinarith
    have hp : P N (m+1) = P N m + ∑ i ∈ range m, f i := sum_range_succ _ _
    have hh : H (m+1) = H m + weight m := sum_range_succ _ _
    change _ ≤ (N:ℝ) * (H m + m * weight m) at hu
    rw [hp,hh,Nat.cast_succ]
    constructor
    · linarith only [ih.1,hl,mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (weight m))]
    · linarith only [ih.2,hu,mul_le_mul_of_nonneg_left hsq (sq_nonneg (N:ℝ)),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw]

end
end OMA.S_oeis_a398920

open OMA.S_oeis_a398920 Filter Asymptotics in
theorem OMA.solution : type_of% @OMA.S_oeis_a398920.main := by
  apply IsBigO.of_bound 3
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with N hL
  change 1 ≤ Real.log N at hL
  have he : H N = (harmonic N:ℝ) := by simp [H,weight,harmonic]
  have hl : Real.log N ≤ H N := by
    rw [he]
    simpa using log_le_harmonic_floor (N:ℝ) (by positivity)
  have hu : H N ≤ 1 + Real.log N := by rw [he];exact harmonic_le_one_add_log N
  have ht := rows N N
  rw [show P N N = (count N : ℝ) by simp [P,count]] at ht
  have hs := sq_nonneg (N:ℝ)
  have hp := zero_le_one.trans hL
  have e₁ := pow_le_pow_left₀ hp hl 2
  have e₂ := pow_le_pow_left₀ (hp.trans hl) hu 2
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hs hp),abs_le]
  constructor <;> linarith only [ht.1,ht.2,mul_le_mul_of_nonneg_left e₁ hs,
    mul_le_mul_of_nonneg_left e₂ hs,mul_le_mul_of_nonneg_left hu hs,
    mul_le_mul_of_nonneg_left hL hs,hs]
