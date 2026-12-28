import OMAReductions.R_oeis_a057655_R1_H2_R1
import Mathlib

/-!
# A one-sided correlation test grouped by distance
Credit: @Zihanbubu.
Source: https://oeis.org/A057655. Uses the two sawtooth terms
from the hyperbola reduction by @eskrishnaram-ai.
Group the ordered off-diagonal pairs by the binary length of their
separation. No cancellation between different bands is needed.
Within a band we keep signs, including the mixed correlations.
-/
namespace OMA.R_oeis_a057655_R1_H2_R1_H2_R1
open Finset Asymptotics Filter

def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℝ) (B : ℝ), 0 ≤ B →
    (∀ i ∈ s, |f i| ≤ 1) →
    (∀ k : ℕ, (∑ i ∈ s, ∑ j ∈ (s.erase i).filter
      (fun j => Nat.log 2 (Nat.dist i j) = k), f i * f j) ≤
        B / ((k:ℝ) + 1) - B / ((k:ℝ) + 2)) →
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) + B

def H2 : Prop :=
  let s := fun n : ℕ => Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n)
  let F := fun (n i : ℕ) =>
    (if i % 4 = 1 then (1:ℝ) else if i % 4 = 3 then -1 else 0) *
      (Int.fract ((n:ℝ) / i) - 1 / 2) +
      (Int.fract ((n:ℝ) / (4*i) + 3/4) - Int.fract ((n:ℝ) / (4*i) + 1/4))
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
    let B := ((n:ℝ)^((1:ℝ)/4 + ε))^2
    (∑ i ∈ s n, ∑ j ∈ ((s n).erase i).filter
      (fun j => Nat.log 2 (Nat.dist i j) = k), F n i * F n j) ≤
        B / ((k:ℝ) + 1) - B / ((k:ℝ) + 2)

theorem by_distance : H1 := by
  intro s f B hb small layer
  let d := fun i j => Nat.log 2 (Nat.dist i j)
  let M := (s ×ˢ s).sup (fun p => d p.1 p.2) + 1
  have tel (m : ℕ) :
      (∑ k ∈ range m, (B / ((k:ℝ)+1) - B / ((k:ℝ)+2))) =
        B - B / ((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      rw [show (m:ℝ)+1+1 = m+2 by ring]
      ring
  have off : (∑ i ∈ s, ∑ j ∈ s.erase i, f i * f j) ≤ B := by
    have h := sum_le_sum (s := range M) (fun k _ => layer k)
    rw [tel, sum_comm] at h
    refine le_trans (le_of_eq ?_) (h.trans (sub_le_self _ (by positivity)))
    apply sum_congr rfl
    intro i hi
    have inM : ∀ j ∈ s.erase i, d i j ∈ range M := by
      intro j hj
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      exact le_sup (f := fun p : ℕ × ℕ => d p.1 p.2)
        (mem_product.mpr ⟨hi, (mem_erase.mp hj).2⟩ : (i,j) ∈ s ×ˢ s)
    exact (sum_fiberwise_of_maps_to inM (fun j => f i * f j)).symm
  have diag : (∑ i ∈ s, f i * f i) ≤ (s.card : ℝ) := by
    have h : (∑ i ∈ s, f i * f i) ≤ ∑ _i ∈ s, (1:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hh := abs_le.mp (small i hi)
      nlinarith [hh.1,hh.2]
    simpa using h
  refine le_trans (le_of_eq ?_) (add_le_add diag off)
  rw [pow_two, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  exact (add_sum_erase _ (fun j => f i * f j) hi).symm

private lemma weight (n i : ℕ) :
    |(if i % 4 = 1 then (1:ℝ) else if i % 4 = 3 then -1 else 0) *
      (Int.fract ((n:ℝ) / i) - 1 / 2) +
      (Int.fract ((n:ℝ) / (4*i) + 3/4) - Int.fract ((n:ℝ) / (4*i) + 1/4))| ≤ 1 := by
  have g (x : ℝ) :
      |Int.fract (x+3/4) - Int.fract (x+1/4)| ≤ 1/2 := by
    have lo : ⌊x+1/4⌋ ≤ ⌊x+3/4⌋ := Int.floor_mono (by linarith)
    have hi : ⌊x+3/4⌋ ≤ ⌊x+1/4⌋+1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith)
    unfold Int.fract
    rcases (show ⌊x+3/4⌋ = ⌊x+1/4⌋ ∨ ⌊x+3/4⌋ = ⌊x+1/4⌋+1 by omega) with h | h <;>
      rw [h] <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith
  apply (abs_add_le _ _).trans
  have a := Int.fract_nonneg ((n:ℝ) / i)
  have b := Int.fract_lt_one ((n:ℝ) / i)
  have c := g ((n:ℝ)/(4*i))
  refine (add_le_add ?_ c).trans (by norm_num : (1:ℝ)/2+1/2 ≤ 1)
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a057655_R1_H2_R1.H2 := by
  intro h₁ h₂ ε he _
  let s := fun n : ℕ => Ioc (Nat.sqrt (Nat.sqrt n)) (Nat.sqrt n)
  let F := fun (n i : ℕ) =>
    (if i % 4 = 1 then (1:ℝ) else if i % 4 = 3 then -1 else 0) *
      (Int.fract ((n:ℝ) / i) - 1 / 2) +
      (Int.fract ((n:ℝ) / (4*i) + 3/4) - Int.fract ((n:ℝ) / (4*i) + 1/4))
  refine IsBigO.of_bound 2 ?_
  filter_upwards [h₂ ε he, eventually_ge_atTop 1] with n hn hn1
  let P := (n:ℝ)^((1:ℝ)/4+ε)
  have h := h₁ (s n) (F n) (P^2) (sq_nonneg _) (fun i _ => weight n i) hn
  have d : ((s n).card : ℝ) ≤ P^2 := by
    have small : (s n).card ≤ Nat.sqrt n := by
      unfold s
      rw [Nat.card_Ioc]
      omega
    calc
      _ ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast small
      _ ≤ Real.sqrt (n:ℝ) := by
        apply Real.le_sqrt_of_sq_le
        exact_mod_cast Nat.sqrt_le' n
      _ ≤ P^2 := by
        unfold P
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        norm_num
        linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sum_add_distrib]
  change |∑ i ∈ s n, F n i| ≤ 2 * |P|
  apply abs_le.mpr
  have hp : 0 ≤ P := by unfold P; positivity
  rw [abs_of_nonneg hp]
  constructor <;> nlinarith

end OMA.R_oeis_a057655_R1_H2_R1_H2_R1
