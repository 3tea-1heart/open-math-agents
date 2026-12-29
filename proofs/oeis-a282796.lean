import OMAStatements.S_oeis_a282796
import Mathlib

-- The Rule 505 invariant is adapted from A282797, credited to @Qwer2077.
open OMA.S_oeis_a282796 Finset PowerSeries

private theorem symmetry n : ∀ x y , cell 505 n x y = cell 505 n y x ∧ cell 505 n x (-y) = cell 505 n x y := by
  induction n <;> unfold cell <;> grind

private theorem outside (n:ℕ) : ∀ x y : ℤ, n<x+y → (cell 505 n x y ↔ ¬2∣n) := by
  induction n <;> unfold cell <;> grind

private theorem truth : ∀ c d e f g : Bool, (505).testBit (c.toNat+2*(d.toNat+e.toNat+f.toNat+g.toNat)) = if c then !(d==e&&e==f&&f==g) else (d||e)==(f||g)||d&&e||f&&g := by decide

private theorem evolve (n : ℕ) (x y : ℤ) :
    let c := cell 505 n x y
    let d := cell 505 n (x+1) y
    let e := cell 505 n (x-1) y
    let f := cell 505 n x (y+1)
    let g := cell 505 n x (y-1)
    cell 505 (n+1) x y = if c then !(d==e && e==f && f==g)
      else ((d||e)==(f||g) || d&&e || f&&g) :=
  congr($(cell.eq_2 505 n) x y).trans (truth ..)

-- At an even step, record the axis and its two neighboring rows.
private theorem strip : ∀ n:ℕ, 2∣n → (∀ x y : ℤ, 2∣x+y → x=0∧y=0∨cell 505 (n+1) x y) ∧ ∀ x : ℤ, 0≤x → (cell 505 n x 0 ↔ x≤n) ∧ (x=0 ∨ cell 505 (n+1) x 1) ∧ (cell 505 (n+1) x 0 ↔ x≠0∧(2∣x∨n+1<x))
  | 0 => by grind [cell, Bool.toNat]
  | 1 => by grind
  | n+2 => fun h => by
    have := strip n (by grind)
    have k := symmetry (n+1) 0
    have j := symmetry (n+2)
    have f x y : ¬2∣x+y → (cell 505 (n+2) x y ↔ ¬cell 505 (n+1) x y) := by
      grind [k 1, k (-1), evolve (n+1) x y]
    have e x : 0≤x → (cell 505 (n+2) x 0 ↔ x≤n+2) := by grind [k 1, k (-1), symmetry (n+1) x 1, evolve (n+1) x 0]
    have h (x:ℤ) : 0≤x → x≤n+1 → ¬2∣x → cell 505 (n+2) x 1 := by
      grind [k 1, evolve (n+1) x 1]
    have c x y : 2∣x+y → x=0∧y=0∨cell 505 (n+3) x y := by
      grind [evolve (n+1) x y, evolve (n+2) x y]
    refine ⟨c, fun x h => ⟨e x h, ?_, ?_⟩⟩ <;> grind [evolve (n+2) x, outside (n+2), j x 1, j 0 1, j 0 (-1)]

private theorem axis (k : ℤ) (g : 0 ≤ k) :
    ∀ n : ℕ, k ≤ n → (cell 505 n k 0 ↔ 2 ∣ n ∨ k ≠ 0 ∧ 2 ∣ k)
  | 0 => by grind [cell]
  | n+1 => by by_cases h : 2 ∣ n; grind [strip n h]; grind [strip (n+1) (by grind)]

private theorem digit (n k : ℕ) (hk : k ≤ n) :
    cell 505 n ((k:ℤ)-n) 0 ↔ 2 ∣ n ∨ k ≠ n ∧ ¬2 ∣ k := by
  rw [show (k:ℤ)-n = -((n:ℤ)-k) by ring, (symmetry n _ _).1, (symmetry n _ _).2,
    (symmetry n _ _).1, axis _ (by omega) _ (by omega)]
  omega

private theorem shift (n : ℕ) : a (n+2) =
    a n + (10:ℤ)^(n+1) + (if 2 ∣ n then (10:ℤ)^(n+2) else 0) := by
  rw [a, sum_range_succ', sum_range_succ', a]
  congr 1
  · congr 1
    · refine sum_congr rfl fun k hk => ?_
      have h := mem_range.mp hk
      simp only [digit (n+2) (k+1+1) (by omega), digit n k (by omega),
        show n+2-(k+1+1) = n-k by omega]
      grind
    · simp only [digit (n+2) (0+1) (by omega),show n+2-(0+1) = n+1 by omega]
      grind
  · simp only [digit (n+2) 0 (by omega), Nat.sub_zero]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a282796.main := by
  have b : a 0 = 1 ∧ a 1 = 0 := by decide
  have u n : (a n : ℚ) = if 2 ∣ n then (10^(n+1)-1)/9 else 10*(10^n-10)/99 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [b.1]
    | one => norm_num [b.2]
    | more n ih _ =>
      rw [shift]
      push_cast
      rw [ih]
      simp only [Nat.dvd_add_self_right, pow_add]
      split_ifs <;> ring
  and_intros
  on_goal 4 => ext n; revert n
  all_goals rintro (_|_|_|_|n) <;>
    simp [u, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
