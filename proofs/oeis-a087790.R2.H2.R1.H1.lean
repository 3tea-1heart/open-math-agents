import OMAReductions.R_oeis_a087790_R2_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Bound the number of starts missing an integer in the first h iterates.
In any block of length 3^h there are at most 2^h such starts, by lifting
one residue at a time and using that 4^h is congruent to 1 modulo 3.
-/

open OMA.S_oeis_a087790 Finset

private def hit (h n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ h ∧ ∃ m : ℤ, step^[k] (n : ℚ) = m

open scoped Classical in
private noncomputable def miss (h n : ℕ) : ℕ := if hit h n then 0 else 1

private theorem shift_iterate (k t : ℕ) (x : ℚ) :
    step^[k] (x + ↑(3 ^ k * t : ℕ)) = step^[k] x + ↑(4 ^ k * t : ℕ) := by
  induction k generalizing t x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : step (x + ↑(3 ^ (k+1) * t : ℕ)) = step x + ↑(3 ^ k * (4 * t) : ℕ) := by
      unfold step
      rw [Int.ceil_add_natCast]
      push_cast
      ring
    rw [h, ih]
    push_cast
    ring

private theorem lift_hit {h n : ℕ} (a : hit h n) (t : ℕ) :
    hit (h + 1) (n + 3 ^ h * t) := by
  obtain ⟨k, h1, hk, m, hm⟩ := a
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨k, h1, by omega, m + ↑(4 ^ k * (3 ^ r * t) : ℕ), ?_⟩
  rw [Nat.cast_add, pow_add, mul_assoc, shift_iterate, hm]
  push_cast
  rfl

private theorem last_hit (h n t : ℕ)
    (hdiv : (3 : ℤ) ∣ ⌈step^[h] (n : ℚ)⌉ + ↑(4 ^ h * t : ℕ)) :
    hit (h+1) (n + 3 ^ h * t) := by
  obtain ⟨m, hm⟩ := hdiv
  refine ⟨h+1, by omega, le_rfl, 4 * m, ?_⟩
  rw [Function.iterate_succ_apply', Nat.cast_add, shift_iterate]
  change 4 / 3 * (↑⌈step^[h] (n : ℚ) + ↑(4 ^ h * t : ℕ)⌉ : ℚ) = _
  rw [Int.ceil_add_natCast, hm]
  push_cast
  ring

private theorem three_lifts (h n : ℕ) :
    miss (h+1) n + miss (h+1) (n + 3^h) + miss (h+1) (n + 3^h + 3^h) ≤
      2 * miss h n := by
  classical
  have eq : n + 3^h + 3^h = n + 3^h * 2 := by ring
  rw [eq]
  by_cases a : hit h n
  · have h0 : hit (h+1) n := by simpa using lift_hit a 0
    have h1 : hit (h+1) (n + 3^h) := by simpa using lift_hit a 1
    simp [miss, a, h0, h1, lift_hit a 2]
  have h4 : (4 ^ h : ℕ) % 3 = 1 := by
    clear a eq
    induction h with
    | zero => decide
    | succ h ih => rw [pow_succ, Nat.mul_mod, ih]
  have hx : hit (h+1) n ∨ hit (h+1) (n + 3^h) ∨ hit (h+1) (n + 3^h * 2) := by
    set z := ⌈step^[h] (n : ℚ)⌉
    have hz : (3:ℤ) ∣ z ∨ (3:ℤ) ∣ z + ↑(4^h : ℕ) ∨ (3:ℤ) ∣ z + ↑(4^h : ℕ) * 2 := by
      omega
    rcases hz with hz | hz | hz
    · left
      simpa using last_hit h n 0 (by simpa using hz)
    · right; left
      simpa using last_hit h n 1 (by simpa using hz)
    · right; right
      exact last_hit h n 2 (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hz)
  unfold miss
  split_ifs <;> first | omega | tauto

private theorem block (h z : ℕ) :
    ∑ i ∈ range (3^h), miss h (z+i) ≤ 2^h := by
  induction h with
  | zero => simp [miss]; split <;> omega
  | succ h ih =>
    rw [show 3^(h+1) = (3:ℕ)^h + 3^h + 3^h by ring, sum_range_add, sum_range_add,
      ← sum_add_distrib, ← sum_add_distrib]
    apply le_trans (b := ∑ i ∈ range (3^h), 2 * miss h (z+i))
    · apply sum_le_sum
      intro i _
      rw [show z + (3^h + i) = z + i + 3^h by omega,
        show z + (3^h + 3^h + i) = z + i + 3^h + 3^h by omega]
      exact three_lifts h (z+i)
    rw [← mul_sum, pow_succ']
    exact Nat.mul_le_mul_left 2 ih

private theorem blocks (h m : ℕ) :
    ∑ i ∈ range (m * 3^h), miss h i ≤ m * 2^h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul, sum_range_add]
    exact Nat.add_le_add ih (block h _)

private theorem comparison (h n : ℕ) :
    (if b n = -1 ∨ (h:ℤ) < b n then (1:ℕ) else 0) ≤ miss h n := by
  classical
  by_cases a : hit h n
  · obtain ⟨k, h1, hk, hm⟩ := a
    have he : ∃ j : ℕ, 1 ≤ j ∧ ∃ m : ℤ, step^[j] (n : ℚ) = m := ⟨k, h1, hm⟩
    have hl : Nat.find he ≤ k := Nat.find_min' he ⟨h1, hm⟩
    rw [b, dif_pos he, if_neg (by omega)]
    exact Nat.zero_le _
  · simp only [miss, if_neg a]
    split <;> omega

theorem OMA.solution : OMA.R_oeis_a087790_R2_H2_R1.H1 := by
  intro h N hN
  let m := N / 3^h + 1
  have hn : N ≤ m * 3^h := by
    unfold m
    rw [Nat.add_mul, one_mul]
    exact (Nat.lt_div_mul_add (by positivity : 0 < 3^h)).le
  have hM : m * 3^h ≤ 2 * N := by
    unfold m
    rw [Nat.add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hN
  apply le_trans (b := 3^h * (m * 2^h))
  · apply Nat.mul_le_mul_left
    apply le_trans (b := ∑ i ∈ range N, miss h i)
    · exact sum_le_sum fun i _ => comparison h i
    apply le_trans _ (blocks h m)
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) fun _ _ _ => Nat.zero_le _
  calc
    _ = 2^h * (m * 3^h) := by ring
    _ ≤ 2^h * (2 * N) := Nat.mul_le_mul_left _ hM
    _ = _ := by ring
