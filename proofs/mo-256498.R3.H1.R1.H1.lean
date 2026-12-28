import OMAReductions.R_mo_256498_R3_H1_R1
import Mathlib

-- Step mo-256498.R3.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
/-!
# Polynomiality of the orbit product

For each positive d, count the factors with exponent divisible by d,
taking numerator minus denominator. Sum over the smallest coordinate
i of a sorted triple i ≤ j ≤ k first. The differences telescope,
leaving just the two exponents k+2+2j and k+1+j.

A shift of k by d adds a full block. It contributes zero for odd d.
For even d its contribution alternates, starting at +1. In the first
block each negative row has value -1 and can be matched injectively
to an earlier positive row by a reflection or a single backward step.
Thus every prefix has nonnegative sum. Factoring X^n - 1 into
cyclotomic polynomials turns these inequalities into divisibility.

This addresses the polynomiality step of @minimumnz's reduction.
-/

namespace Tri
open Finset
noncomputable section

def pulse (d u : ℕ) : ℤ := if d ∣ u then 1 else 0

def stepVal (d k j : ℕ) := pulse d (k+2+2*j) - pulse d (k+1+j)

def row (d k : ℕ) := ∑ j ∈ range (k+1), stepVal d k j

theorem pulse_add (d u v : ℕ) (h : d ∣ v) : pulse d (u+v) = pulse d u := by
  simp only [pulse, Nat.dvd_add_left h]

theorem pulse_under {d u : ℕ} (pos : 0 < u) (small : u < 3*d) :
    pulse d u = (if u=d then 1 else 0) + (if u=2*d then 1 else 0) := by
  have h : d ∣ u ↔ u = d ∨ u = 2*d := by
    constructor
    · rintro ⟨k,rfl⟩
      have lt := Nat.lt_of_mul_lt_mul_right (show k*d < 3*d by rwa [Nat.mul_comm k])
      interval_cases k <;> simp_all [Nat.mul_two,two_mul]
    · rintro (rfl|rfl)
      · exact dvd_rfl
      · exact dvd_mul_left _ _
  simp only [pulse,h]
  split_ifs <;> omega

theorem stride (x y n : ℕ) :
    (∑ j ∈ range n, if x+2*j = y then (1 : ℤ) else 0) =
      if x ≤ y ∧ y < x+2*n ∧ x%2 = y%2 then 1 else 0 := by
  by_cases h : x ≤ y ∧ x%2 = y%2
  · have e : ∀ j, x+2*j = y ↔ j = (y-x)/2 := fun j => by omega
    simp only [e, sum_ite_eq', mem_range]
    split_ifs <;> omega
  · rw [sum_eq_zero (fun j _ => if_neg (by omega)), if_neg (by omega)]

theorem blockSum {d k l : ℕ} (hk : k < d) (hl : l ≤ d) :
    (∑ j ∈ range l, stepVal d k j) =
     (if d ≤ k+2*l ∧ k%2 = d%2 then 1 else 0) +
     (if 2*d ≤ k+2*l ∧ k%2 = 0 then 1 else 0) -
     (if d ≤ k+l then 1 else 0) := by
  have e (j : ℕ) (hj : j ∈ range l) : stepVal d k j =
      (if k+2+2*j = d then 1 else 0) + (if k+2+2*j = 2*d then 1 else 0) -
      (if j = d-(k+1) then 1 else 0) := by
    have := mem_range.mp hj
    rw [stepVal,pulse_under (by omega) (by omega),pulse_under (by omega) (by omega)]
    rw [if_neg (by omega : k+1+j ≠ 2*d), add_zero]
    simp only [show k+1+j = d ↔ j = d-(k+1) by omega]
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, stride, stride, sum_ite_eq']
  simp only [mem_range]
  have h : (k+2 ≤ d ∧ d < k+2+2*l ∧ (k+2)%2 = d%2) ↔ d ≤ k+2*l ∧ k%2=d%2 := by omega
  have h' : (k+2 ≤ 2*d ∧ 2*d < k+2+2*l ∧ (k+2)%2 = (2*d)%2) ↔
      2*d ≤ k+2*l ∧ k%2=0 := by omega
  simp only [h,h',show d-(k+1)<l ↔ d ≤ k+l by omega]

def swing (d k : ℕ) : ℤ :=
  if d%2 = 1 then 0 else if k%2 = 0 then 1 else -1

theorem cycle (d k : ℕ) (hd : 0 < d) :
    (∑ j ∈ range d, stepVal d k j) = swing d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < d
    · rw [blockSum h le_rfl]
      unfold swing
      split_ifs <;> omega
    · have z := ih (k-d) (by omega)
      rw [show swing d k = swing d (k-d) by unfold swing; split_ifs <;> omega, ← z]
      apply sum_congr rfl
      intro j _
      unfold stepVal
      rw [show k+2+2*j = (k-d+2+2*j)+d by omega, pulse_add _ _ d dvd_rfl,
          show k+1+j = (k-d+1+j)+d by omega, pulse_add _ _ d dvd_rfl]

theorem row_add (d k : ℕ) (hd : 0 < d) : row d (d+k) = swing d k + row d k := by
  unfold row
  rw [Nat.add_assoc,sum_range_add]
  congr 1
  · rw [← cycle _ _ hd]
    apply sum_congr rfl
    intro j _
    unfold stepVal
    rw [show d+k+2+2*j = (k+2+2*j)+d by omega,pulse_add _ _ _ dvd_rfl,
      show d+k+1+j = (k+1+j)+d by omega,pulse_add _ _ _ dvd_rfl]
  · apply sum_congr rfl
    intro j _
    unfold stepVal
    rw [show d+k+2+2*(d+j) = (k+2+2*j)+3*d by omega,pulse_add _ _ _ (dvd_mul_left _ _),
      show d+k+1+(d+j) = (k+1+j)+2*d by omega,pulse_add _ _ _ (dvd_mul_left _ _)]

/-! Match the negative rows of a partial block. -/

def mate (d k : ℕ) : ℕ :=
  if d%2 = 1 then d-k-2 else if 3*k < 2*d then d-k-1 else k-1

theorem deficit {d k : ℕ} (lt : k < d) (neg : row d k < 0) :
    d ≤ 2*k+1 ∧ k%2 ≠ d%2 ∧ (k%2 ≠ 0 ∨ 3*k+2 < 2*d) := by
  rw [row, blockSum lt (by omega)] at neg
  split_ifs at neg <;> omega

theorem matched {d k : ℕ} (lt : k < d) (neg : row d k < 0) :
    mate d k < k ∧ 0 < row d (mate d k) := by
  have a := deficit lt neg
  have h : mate d k < k := by unfold mate; split_ifs <;> omega
  refine ⟨h, ?_⟩
  rw [row, blockSum (h.trans lt) (by omega)]
  unfold mate
  split_ifs <;> omega

theorem prefixCount {d m : ℕ} (le : m ≤ d) :
    0 ≤ ∑ k ∈ range m, row d k := by
  have c : #{k ∈ range m | row d k < 0} ≤ #{k ∈ range m | 0 < row d k} := by
    apply card_le_card_of_injOn (mate d)
    · intro k hk
      obtain ⟨u,v⟩ := mem_filter.mp hk
      obtain ⟨x,y⟩ := matched ((mem_range.mp u).trans_le le) v
      exact mem_filter.mpr ⟨mem_range.mpr (x.trans (mem_range.mp u)),y⟩
    · intro k hk i hi e
      obtain ⟨u,v⟩ := mem_filter.mp hk
      obtain ⟨x,y⟩ := mem_filter.mp hi
      have lk := (mem_range.mp u).trans_le le
      have li := (mem_range.mp x).trans_le le
      have k0 := deficit lk v
      have i0 := deficit li y
      unfold mate at e
      split_ifs at e <;> omega
  calc
    0 ≤ ∑ k ∈ range m, ((if 0 < row d k then (1 : ℤ) else 0) -
        if row d k < 0 then 1 else 0) := by
          rw [sum_sub_distrib,sum_boole,sum_boole]
          omega
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      have small := (mem_range.mp hk).trans_le le
      have lo : -1 ≤ row d k := by
        rw [row,blockSum small (by omega)]
        split_ifs <;> omega
      split_ifs <;> omega

theorem swingCount (d m : ℕ) : 0 ≤ ∑ k ∈ range m, swing d k := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [swing]; split <;> omega
  | more k h _ =>
    rw [sum_range_succ,sum_range_succ]
    have : swing d k + swing d (k+1) = 0 := by unfold swing; split_ifs <;> omega
    omega

theorem allCount {d : ℕ} (hd : 0 < d) (m : ℕ) : 0 ≤ ∑ k ∈ range m, row d k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases le : m ≤ d
    · exact prefixCount le
    · have h := ih (m-d) (by omega)
      rw [show m = d+(m-d) by omega, sum_range_add]
      simp only [row_add d _ hd, sum_add_distrib]
      exact add_nonneg (prefixCount le_rfl) (add_nonneg (swingCount _ _) h)

/-! Collect the cyclotomic factors. -/

open Polynomial

variable {ι : Type} [Fintype ι]

theorem factor (n : ι → ℕ) (b : ℕ) (pos : ∀ i, 0 < n i) (ub : ∀ i, n i < b) :
    (∏ i, (1 - X ^ n i : ℤ[X])) =
      (∏ _i : ι, (-1 : ℤ[X])) *
        ∏ d ∈ range b, (cyclotomic d ℤ) ^ #{i | d ∣ n i} := by
  have one (i : ι) : (1 - X ^ n i : ℤ[X]) = -1 *
      ∏ d ∈ range b, if d ∣ n i then cyclotomic d ℤ else 1 := by
    rw [← prod_filter]
    have e : {d ∈ range b | d ∣ n i} = (n i).divisors := by
      ext d
      simp only [mem_filter,mem_range,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,(pos i).ne'⟩,fun h => ⟨(Nat.le_of_dvd (pos i) h.1).trans_lt (ub i),h.1⟩⟩
    rw [e,prod_cyclotomic_eq_X_pow_sub_one (pos i)]
    ring
  simp_rw [one]
  rw [prod_mul_distrib,prod_comm (s := univ) (t := range b)]
  congr 1
  apply prod_congr rfl
  intro d _
  rw [← prod_filter,prod_const]

theorem criterion (n : ι → ℕ) (b : ℕ) (pos : ∀ i, 0 < n i) (ub : ∀ i, n i+1 < b)
    (good : ∀ d, 0 < d → 0 ≤ ∑ i, (pulse d (n i+1) - pulse d (n i))) :
    (∏ i, (1 - X ^ n i : ℤ[X])) ∣ (∏ i, (1 - X ^ (n i+1) : ℤ[X])) := by
  rw [factor n b pos (fun i => by have := ub i; omega),
    factor (fun i => n i + 1) b (fun i => Nat.succ_pos _) ub]
  apply mul_dvd_mul_left
  apply prod_dvd_prod_of_dvd
  intro d _
  apply pow_dvd_pow
  by_cases hd : 0 < d
  · have h := good d hd
    unfold pulse at h
    rw [sum_sub_distrib,sum_boole,sum_boole] at h
    exact_mod_cast (sub_nonneg.mp h)
  · have z : d = 0 := by omega
    have hn (i) : n i ≠ 0 := (pos i).ne'
    simp [z,hn]

/-! Telescope the innermost sum over sorted triples. -/

open OMA.S_mo_256498

local instance (m : ℕ) : Fintype (Orbit m) := Fintype.ofFinite _

theorem transposeSum {ι : Type} [Fintype ι] (f : ι → ι → ι → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  rw [sum_comm]
  apply Eq.trans (b := ∑ j, ∑ k, ∑ i, f i j k)
  · exact sum_congr rfl fun _ _ => sum_comm
  · exact sum_comm

theorem truncate {m : ℕ} (j : Fin m) (f : ℕ → ℤ) :
    (∑ i : Fin m, if i ≤ j then f i.val else 0) = ∑ i ∈ range (j.val+1), f i := by
  change (∑ i : Fin m, (fun x : ℕ => if x ≤ j.val then f x else 0) i.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ≤ j.val then f x else 0) m]
  rw [← sum_filter]
  have e : {i ∈ range m | i ≤ j.val} = range (j.val+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

theorem telescope (j k d : ℕ) :
    (∑ i ∈ range (j+1), (pulse d (i+j+k+1+1) - pulse d (i+j+k+1))) =
      stepVal d k j := by
  convert sum_range_sub (fun i => pulse d (i+j+k+1)) (j+1) using 1
  · apply sum_congr rfl
    intro i _
    rw [show i+1+j+k+1 = i+j+k+1+1 by omega]
  · unfold stepVal
    rw [show j+1+j+k+1 = k+2+2*j by omega,show 0+j+k+1 = k+1+j by omega]

theorem countRows (m d : ℕ) :
    (∑ p : Orbit m, (pulse d (orbitIndex p+1) - pulse d (orbitIndex p))) =
    ∑ k ∈ range m, row d k := by
  let P (u : Fin m × Fin m × Fin m) := u.1 ≤ u.2.1 ∧ u.2.1 ≤ u.2.2
  let t (i j k : ℕ) := pulse d (i+j+k+1+1) - pulse d (i+j+k+1)
  let W (u : Fin m × Fin m × Fin m) := t u.1.val u.2.1.val u.2.2.val
  have eq := sum_subtype (p := P) (F := (inferInstance : Fintype (Orbit m))) (univ.filter P) (by simp) W
  change (∑ p : Orbit m, W p.val) = _
  rw [← eq,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  change (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m,
    if i ≤ j ∧ j ≤ k then t i.val j.val k.val else 0) = _
  rw [transposeSum, ← Fin.sum_univ_eq_sum_range (row d) m]
  apply sum_congr rfl
  intro k _
  rw [row, ← truncate k (stepVal d k.val)]
  apply sum_congr rfl
  intro j _
  by_cases h : j ≤ k
  · simp only [h, and_true, if_true]
    rw [truncate j (fun i => t i j.val k.val)]
    exact telescope _ _ _
  · simp [h]

theorem result (m : ℕ) : (∏ p : Orbit m, (1-X^orbitIndex p : ℤ[X])) ∣
    ∏ p : Orbit m, (1-X^(orbitIndex p+1) : ℤ[X]) := by
  apply criterion orbitIndex (3*m+3)
  · intro i
    exact Nat.succ_pos _
  · intro i
    unfold orbitIndex
    omega
  · intro d hd
    rw [countRows]
    exact allCount hd m

end
end Tri

theorem OMA.solution : OMA.R_mo_256498_R3_H1_R1.H1 :=
  fun m _ => Tri.result m
