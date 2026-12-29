import OMAStatements.S_oeis_a282799
import Mathlib

-- The Rule 505 invariant is adapted from A282797, credited to @Qwer2077.
open OMA.S_oeis_a282799 Finset PowerSeries

private def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

private theorem state_eq_cell (t : ℕ) (x y : ℤ) :
    state t (x, y) = cell 505 t x y := by
  induction t generalizing x y with
  | zero => simp [state, cell]
  | succ t ih =>
    simp only [state, rule, nbrs, List.countP_cons, List.countP_nil, ih, cell]
    cases cell 505 t x y <;> cases cell 505 t (x + 1) y <;>
      cases cell 505 t (x - 1) y <;> cases cell 505 t x (y + 1) <;>
      cases cell 505 t x (y - 1) <;> rfl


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

private theorem shift (n : ℕ) : a (n+2) = 4*a n + if 2 ∣ n then 3 else 2 := by
  rw [a, sum_range_succ, sum_range_succ, a, mul_sum, add_assoc]
  congr 1
  · refine sum_congr rfl fun k h => ?_
    have := mem_range.mp h
    simp only [state_eq_cell, axis _ (by omega : (0:ℤ) ≤ k) (n+2) (by omega),
      axis _ (by omega : (0:ℤ) ≤ k) n (by omega),show n+2-k = n-k+2 by omega, pow_add]
    grind
  · simp only [state_eq_cell, axis ((n+1:ℕ):ℤ) (by omega) (n+2) (by omega),
      axis ((n+2:ℕ):ℤ) (by omega) (n+2) (by omega), Nat.sub_self,
      show n+2-(n+1)=1 by omega, pow_zero, pow_one]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a282799.main := by
  have b : a 0 = 1 ∧ a 1 = 0 := by decide
  have u n : (a n : ℚ) = if 2 ∣ n then 2^(n+1)-1 else (2^n-2)/3 := by
    induction n using Nat.twoStepInduction <;> simp_all [shift] <;> grind
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    qify
    simpa [even_iff_two_dvd.mp hn] using u n
  · intro n hn
    simpa [show ¬2 ∣ n by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hn] using u n
  · intro n hn
    qify
    obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
    simp [u] ; grind
  · rw [eq_mul_inv_iff_mul_eq (by simp [map_ofNat])]
    ext n
    revert n
    rintro (_|_|_|_|n) <;>
      simp [A, u, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
