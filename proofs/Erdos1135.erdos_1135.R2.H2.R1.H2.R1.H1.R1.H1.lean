import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Round each term up to the next even integer, counting an even integer
as its own rounding. At an odd step the rounded value grows by at most
3/2. At an even step it halves, with one unit of possible loss precisely
on the even-to-odd transitions. A uniform lower bound on the orbit
converts this additive loss to a factor of at most 24001/24000.
-/
open Finset Function

private def nextVal (v : ℕ) := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def falls (n x : ℕ) : ℕ → Bool
  | 0 => decide (x < n)
  | t+1 => decide (x < n) || falls n (nextVal x) t

private theorem stays (n : ℕ) (h : ∀ i : ℕ, n ≤ nextVal^[i] n) (t i : ℕ) :
    falls n (nextVal^[i] n) t = false := by
  induction t generalizing i with
  | zero => simp [falls, (h i).not_gt]
  | succ t ih =>
    rw [falls, ← Function.iterate_succ_apply' nextVal, ih]
    simp [ (h i).not_gt]

private def small (i : ℕ) :=
  let n := 8195 + 4*i
  decide (n%3 = 0) || falls n n 105

set_option maxHeartbeats 5500000 in
private theorem smallOrbits :
    ∀ a : Fin 62, ∀ b : Fin 64, small (64*a.val+b.val) = true := by
  decide +kernel

private theorem lower (n : ℕ) (lo : 8192 < n) (r : n % 4 = 3) (t : n % 3 ≠ 0)
    (h : ∀ i : ℕ, n ≤ nextVal^[i] n) : 24000 ≤ n := by
  by_contra! hh
  let j := (n - 8195)/4
  have k := smallOrbits ⟨j/64,by dsimp [j]; omega⟩ ⟨j%64,by omega⟩
  change small (64*(j/64)+j%64) = true at k
  unfold small at k
  rw [show 8195 + 4*(64*(j/64)+j%64) = n by dsimp [j]; omega] at k
  have q : falls n n 105 = false := stays n h 105 0
  simp [q,t] at k

private def allowed : List ℕ :=
  [306, 612, 971, 1277, 1636, 1942, 2301, 2607, 2966, 3272, 3631, 3937, 4296, 4602]

private def threshold (s : ℕ) : Bool :=
  let a := 1054*s/665
  decide (2^a ≤ 3^s ∧ (3:ℕ)^s * 24001^18 < 2^(a+1) * 24000^18)

private theorem gaps : allowed.all threshold = true := by decide +kernel

private theorem gap (s k : ℕ) (h : s ∈ allowed) (hk : 3^s < 2^k) :
    3^s * 24001^18 < 2^k * 24000^18 := by
  have e := List.all_eq_true.mp gaps s h
  unfold threshold at e
  dsimp only at e
  obtain ⟨l,r⟩ := of_decide_eq_true e
  have lt : 1054*s/665 < k := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
    (lt_of_le_of_lt l hk)
  exact lt_of_lt_of_le r
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) lt))

private def rounded (x : ℕ) := x + x%2

private theorem oneStep (x : ℕ) (hy : 24000 ≤ nextVal x) :
    let z := nextVal x
    let b : ℕ := if x % 2 = 0 ∧ z % 2 = 1 then 1 else 0
    let c : ℕ := if x % 2 = 1 then 1 else 0
    2 * 24000^b * rounded z ≤ 3^c * 24001^b * rounded x := by
  dsimp only [nextVal, rounded] at hy ⊢
  split_ifs at * <;> norm_num <;> omega

private theorem advance (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    ((range (i+1)).filter p).card =
      ((range i).filter p).card + (if p i then 1 else 0) := by
  rw [range_add_one, filter_insert]
  have hi : i ∉ (range i).filter p := by simp
  split <;> simp [hi]

private def rises (n i : ℕ) := ((range i).filter fun j =>
  nextVal^[j] n % 2 = 0 ∧ nextVal^[j+1] n % 2 = 1).card

private def odds (n i : ℕ) := ((range i).filter fun j => nextVal^[j] n % 2 = 1).card

private theorem estimate (n : ℕ) (h : ∀ i : ℕ, 24000 ≤ nextVal^[i] n) (i : ℕ) :
    2^i * 24000^(rises n i) * rounded (nextVal^[i] n) ≤
      3^(odds n i) * 24001^(rises n i) * rounded n := by
  induction i with
  | zero => unfold odds rises; rw [range_zero, filter_empty, filter_empty]; simp
  | succ i ih =>
    have step := oneStep (nextVal^[i] n) (by rw [← iterate_succ_apply' nextVal]; exact h _)
    dsimp only at step
    have r : rises n (i+1) = rises n i +
        (if nextVal^[i] n % 2 = 0 ∧ nextVal (nextVal^[i] n) % 2 = 1 then 1 else 0) := by
      unfold rises
      rw [advance, iterate_succ_apply']
    have o : odds n (i+1) = odds n i + (if nextVal^[i] n % 2 = 1 then 1 else 0) :=
      advance _ i
    rw [r, o, pow_succ, pow_add, pow_add, pow_add, iterate_succ_apply']
    let a := 2^i * 24000^(rises n i)
    let b := (if nextVal^[i] n % 2 = 0 ∧ nextVal (nextVal^[i] n) % 2 = 1 then 1 else 0 : ℕ)
    let c := (if nextVal^[i] n % 2 = 1 then 1 else 0 : ℕ)
    calc
      _ = a * (2 * 24000^b * rounded (nextVal (nextVal^[i] n))) := by unfold a b; ring
      _ ≤ a * (3^c * 24001^b * rounded (nextVal^[i] n)) := Nat.mul_le_mul_left _ step
      _ = 3^c * 24001^b * (a * rounded (nextVal^[i] n)) := by ring
      _ ≤ 3^c * 24001^b * (3^(odds n i) * 24001^(rises n i) * rounded n) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by unfold b c; ring

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n k lo r t _ stay _
  dsimp only
  intro _ hk _ _ hm hs cycle
  change ∀ i : ℕ, n ≤ nextVal^[i] n at stay
  change nextVal^[k] n = n at cycle
  change rises n k ≤ 18 at hm
  change odds n k ∈ allowed at hs
  change 3^(odds n k) < 2^k at hk
  have big := lower n lo r t stay
  have e := estimate n (fun i => le_trans big (stay i)) k
  rw [cycle] at e
  have scaled := Nat.le_of_mul_le_mul_right e (by unfold rounded; omega)
  apply (gap _ _ hs hk).not_ge
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  rw [hd, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul scaled (Nat.pow_le_pow_left (by decide) d)
