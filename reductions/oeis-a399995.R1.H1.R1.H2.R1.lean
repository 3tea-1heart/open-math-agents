import OMAReductions.R_oeis_a399995_R1_H1_R1

/-!
Count visits to each value starting at one. A visit numbered 1 mod 3
turns on a flag, and a visit numbered 2 mod 3 turns it off. Every flag
that is still on but does not represent a singleton has survived at
least four visits. Charge these false positives to completed groups
of four. Both statistics can be updated from visit numbers modulo 12.
-/
namespace OMA.R_oeis_a399995_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a399995

/-- Net gain in the three-phase process at a high record. -/
def H1 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let c := fun i : ℕ => (l.take i).count (l.getD i 0)
    3*r + 14 * (max 1 (r/22 - 3) + (∑ i ∈ range l.length, if c i % 3 = 1 then 1 else 0)) ≤
      14 * ((∑ i ∈ range l.length, if c i % 3 = 0 then 1 else 0) + 2)

/-- The number of visits completing a group of four. -/
def H2 : Prop :=
  let t := fun i : ℕ => (lists i).getLast?.getD 0
  ∀ r : ℕ, 0 < r → (∀ k < r, t k < t r) → 54 < t r →
    let l := lists (r-1)
    let c := fun i : ℕ => (l.take i).count (l.getD i 0)
    (∑ i ∈ range l.length, if c i % 4 = 3 then 1 else 0) ≤ max 1 (r/22 - 3)

theorem append_charge (p : ℕ → ℕ) (l : List ℕ) (x : ℕ) :
    (∑ i ∈ range (l ++ [x]).length,
      p (((l ++ [x]).take i).count ((l ++ [x]).getD i 0))) =
    (∑ i ∈ range l.length, p ((l.take i).count (l.getD i 0))) + p (l.count x) := by
  rw [List.length_append, List.length_singleton, sum_range_succ]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [List.take_append_of_le_length h.le]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.take_append_of_le_length le_rfl]
    simp [List.getD_eq_getElem?_getD]

/-- Transfer a balance law on one counter to the entire stream. -/
theorem transfer (p q w : ℕ → ℕ) (hz : w 0 = 0)
    (step : ∀ n, w n + p n = w (n+1) + q n) (l : List ℕ) :
    (∑ i ∈ range l.length, p ((l.take i).count (l.getD i 0))) =
    (∑ i ∈ range l.length, q ((l.take i).count (l.getD i 0))) +
      ∑ x ∈ l.toFinset, w (l.count x) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have change := OMA.R_oeis_a399995_R1_H1_R1.update_weight l x w hz
    have localStep := step (l.count x)
    rw [append_charge, append_charge, ih]
    omega

/-- A three-phase surplus overcounts singletons by at most the number
of completed four-visit groups. This holds for every finite list. -/
theorem sieve (l : List ℕ) :
    let c := fun i : ℕ => (l.take i).count (l.getD i 0)
    (∑ i ∈ range l.length, if c i % 3 = 0 then 1 else 0) ≤
      (∑ i ∈ range l.length, if c i % 3 = 1 then 1 else 0) +
      (∑ i ∈ range l.length, if c i % 4 = 3 then 1 else 0) +
      ∑ x ∈ l.toFinset, if l.count x = 1 then 1 else 0 := by
  have flags := transfer (fun n => if n % 3 = 0 then 1 else 0)
    (fun n => if n % 3 = 1 then 1 else 0) (fun n => if n % 3 = 1 then 1 else 0)
    rfl (by intro n; split_ifs <;> omega) l
  have groups := transfer (fun n => if n % 4 = 3 then 1 else 0)
    (fun _ => 0) (fun n => n / 4) rfl (by intro n; split_ifs <;> omega) l
  have bound : (∑ x ∈ l.toFinset, if l.count x % 3 = 1 then 1 else 0) ≤
      (∑ x ∈ l.toFinset, l.count x / 4) +
      ∑ x ∈ l.toFinset, if l.count x = 1 then 1 else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split_ifs <;> omega
  simp only [sum_const_zero, zero_add] at groups
  dsimp only
  omega

theorem main : H1 → H2 → OMA.R_oeis_a399995_R1_H1_R1.H2 := by
  intro gain loss r hr record high
  have a := gain r hr record high
  have b := loss r hr record high
  have h := sieve (lists (r-1))
  dsimp only at a b h ⊢
  omega

end OMA.R_oeis_a399995_R1_H1_R1_H2_R1
