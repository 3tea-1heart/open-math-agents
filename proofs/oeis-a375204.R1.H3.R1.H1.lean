import OMAReductions.R_oeis_a375204_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Three squares can sum to a multiple of four only when all three
coordinates are even. Descend to 142, where the search is finite.
-/

open OMA.S_oeis_a375204

private theorem square_mod (x : ℤ) : x^2 % 4 = x % 2 := by
  have h : x = 2 * (x/2) + x%2 := by omega
  have e : x^2 = 4 * ((x/2)^2 + (x/2)*(x%2)) + (x%2)^2 := by
    calc
      x^2 = (2 * (x/2) + x%2)^2 := congrArg (· ^ 2) h
      _ = _ := by ring
  rw [e, Int.mul_add_emod_self_left]
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with h | h <;> rw [h] <;> decide

private theorem base_check : ∀ x : Fin 5, ∀ y z : Fin 23,
    (142 : ℤ) ≠ (x.val : ℤ)^2 + ((y.val : ℤ)-11)^2 + ((z.val : ℤ)-11)^2 := by
  decide +kernel

private theorem lower_bound (k : ℕ) (x y z : ℤ) (hx : 0 ≤ x)
    (h : 142 * 4^k = x^2 + y^2 + z^2) : 5 * 2^k ≤ x := by
  induction k generalizing x y z with
  | zero =>
    norm_num at h ⊢
    by_contra! hl
    have hy : -11 ≤ y ∧ y ≤ 11 := by
      constructor <;> by_contra! ht <;> nlinarith [sq_nonneg x, sq_nonneg z]
    have hz : -11 ≤ z ∧ z ≤ 11 := by
      constructor <;> by_contra! ht <;> nlinarith [sq_nonneg x, sq_nonneg y]
    have hb := base_check ⟨x.toNat, by omega⟩ ⟨(y+11).toNat, by omega⟩
      ⟨(z+11).toNat, by omega⟩
    dsimp only at hb
    rw [show (x.toNat : ℤ) = x by omega, show ((y+11).toNat : ℤ)-11 = y by omega,
      show ((z+11).toNat : ℤ)-11 = z by omega] at hb
    exact hb h
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at h
    have e : x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2) := by
      have := square_mod x
      have hy := square_mod y
      have hz := square_mod z
      omega
    have hh : 142 * 4^k = (x/2)^2 + (y/2)^2 + (z/2)^2 := by
      rw [e.1, e.2.1, e.2.2] at h
      linarith
    have hl := ih (x/2) (y/2) (z/2) (by omega) hh
    rw [pow_succ]
    linarith [e.1]

theorem OMA.solution : OMA.R_oeis_a375204_R1_H3_R1.H1 := by
  intro k
  have he : (142 : ℤ) * 4^k = ((↑(5 * 2^k : ℕ)) : ℤ)^2 +
      (6 * 2^k)^2 + (9 * 2^k)^2 := by
    push_cast
    rw [show (4 : ℤ)^k = (2^k)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
    ring
  have hw : ∃ x : ℕ, ∃ y z : ℤ, (↑(142 * 4^k : ℕ) : ℤ) = (x : ℤ)^2 + y^2 + z^2 :=
    ⟨5 * 2^k, 6 * 2^k, 9 * 2^k, by push_cast at he ⊢; exact he⟩
  classical
  unfold a
  rw [dif_pos hw]
  apply le_antisymm
  · have := Nat.find_min' hw (m := 5 * 2^k) ⟨6 * 2^k, 9 * 2^k, by push_cast at he ⊢; exact he⟩
    exact_mod_cast this
  · obtain ⟨y, z, h⟩ := Nat.find_spec hw
    push_cast at h
    exact lower_bound k _ y z (by positivity) h
