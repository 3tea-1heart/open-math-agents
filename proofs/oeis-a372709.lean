import OMAStatements.S_oeis_a372709
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Table
open OMA.S_oeis_a372709 Finset Filter Topology

-- Every divisor belongs to a pair containing a number in [1,n].
lemma count_le {m n : ℕ} (h : m ≤ n*n) : count m ≤ 2*n := by
  let s := Icc 1 n
  have incl : m.divisors ⊆ s ∪ s.image (m / ·) := by
    intro e he
    have hp := Nat.pos_of_mem_divisors he
    rw [mem_union]
    by_cases b : e ≤ n
    · exact .inl (mem_Icc.mpr ⟨hp,b⟩)
    obtain ⟨⟨c,rfl⟩,hne⟩ := Nat.mem_divisors.mp he
    have hc : 0<c := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    have le : c ≤ n := by
      by_contra! a
      exact (Nat.mul_lt_mul_of_lt_of_lt (by omega : n < e) a).not_ge h
    exact .inr (mem_image.mpr ⟨c,mem_Icc.mpr ⟨hc,le⟩,Nat.mul_div_cancel _ hc⟩)
  have hc : s.card = n := by simp [s]
  exact (card_le_card incl).trans ((card_union_le ..).trans
    ((Nat.add_le_add_left card_image_le _).trans_eq (by rw [hc,two_mul])))

-- Count the multiples of e+1 in each row, then exchange the sums.
lemma sq_ge (n : ℕ) : n * ∑ e ∈ range n, n / (e+1) ≤ square count n := by
  have h : n * ∑ e ∈ range n, n / (e+1) =
      ∑ _j ∈ range n, ∑ e ∈ range n, ∑ k ∈ range n, if e+1 ∣ k+1 then 1 else 0 := by
    simp [sum_boole,Nat.card_multiples]
  rw [h]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_boole]
  exact card_le_card_of_injOn Nat.succ
    (fun e he => Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (mem_filter.mp he).2 _,by positivity⟩)
    (fun _ _ _ _ h => Nat.succ.inj h)

def D (n : ℕ) := ∑ j ∈ range n, count ((j+1)*(j+1))

lemma bound (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i ∈ range n, f i ≤ n*n) :
    ∑ i ∈ range n, count (f i) ≤ 2*n*n := by
  simpa [mul_comm,mul_left_comm,mul_assoc] using
    sum_le_sum (s:=range n) (fun i hi => count_le (hf i hi))

lemma key (f : ℕ → ℕ → ℕ) (hf : ∀ a b, f a b = f b a) (n : ℕ) :
    2 * ∑ j ∈ range n, ∑ k ∈ range (j+1), f j k =
      ∑ j ∈ range n, ∑ k ∈ range n, f j k + ∑ j ∈ range n, f j j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun j => ∑ k ∈ range (j+1), f j k), mul_add, ih,
        sum_range_succ (fun j => ∑ k ∈ range (n+1), f j k),
        sum_range_succ (fun j => f j j)]
    have e2 : ∑ j ∈ range n, ∑ k ∈ range (n+1), f j k =
        ∑ j ∈ range n, ∑ k ∈ range n, f j k + ∑ j ∈ range n, f n j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [sum_range_succ, hf j n]
    rw [e2, sum_range_succ (fun k => f n k)]
    ring

lemma two_tri (n : ℕ) : 2 * triangle count n = square count n + D n := by
  have := key (fun j k => count ((j+1)*(k+1))) (fun a b => by simp only [mul_comm]) n
  simpa [triangle, row, square, D] using this

lemma growth :
    Tendsto (fun n : ℕ => (square count n : ℝ) / (n:ℝ)^2) atTop atTop := by
  apply tendsto_atTop_mono' atTop _
    (tendsto_atTop_add_const_right atTop (-1:ℝ) Real.tendsto_sum_range_one_div_nat_succ_atTop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity)]
  have h : ((n * ∑ e ∈ range n, n / (e+1) : ℕ) : ℝ) ≤ square count n := by exact_mod_cast sq_ge n
  push_cast at h
  have b (e : ℕ) (_ : e ∈ range n) :
      (n:ℝ) * (1 / (e+1:ℝ)) - 1 ≤ ↑(n / (e+1) : ℕ) := by
    rw [mul_one_div,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul (Nat.succ_pos e)).mp (Nat.lt_succ_self _)).le
  have a := sum_le_sum b
  rw [sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) n)]

lemma ratio (a : ℕ → ℕ) (ha : ∀ n, a n ≤ 2*n*n) :
    Tendsto (fun n : ℕ => (a n : ℝ) / square count n) atTop (𝓝 0) := by
  have ht := growth.inv_tendsto_atTop.const_mul 2
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => ?_) (fun n => ?_)
  · positivity
  rw [Pi.inv_apply,inv_div,←mul_div_assoc,sq,←mul_assoc]
  have h := Nat.cast_le (α:=ℝ) |>.mpr (ha n)
  push_cast at h
  exact div_le_div_of_nonneg_right h (by positivity)

end Table

open Table OMA.S_oeis_a372709 Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a372709.main := by
  refine ⟨ratio _ (fun n => bound n (fun k => n*(k+1)) fun k hk =>
    Nat.mul_le_mul_left _ (mem_range.mp hk)), ?_⟩
  have hD := ratio D (fun n => bound n (fun k => (k+1)*(k+1)) fun k hk =>
    Nat.mul_le_mul (mem_range.mp hk) (mem_range.mp hk))
  have hlim : Tendsto (fun n : ℕ => 1/2 + 1/2 * ((D n : ℝ) / square count n)) atTop (𝓝 (1/2)) := by
    have := (hD.const_mul (1/2:ℝ)).const_add (1/2:ℝ)
    simpa using this
  apply hlim.congr'
  have hpos := growth.eventually_gt_atTop 0
  filter_upwards [hpos] with n hn
  have hS : (square count n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hn
    exact lt_irrefl _ hn
  have hT : (2:ℝ) * (triangle count n : ℝ) = square count n + D n := by
    exact_mod_cast two_tri n
  field_simp
  linarith
