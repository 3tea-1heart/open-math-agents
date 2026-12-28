import OMAStatements.S_oeis_a284759

namespace OMA.Cubic284759
open Finset Nat

private theorem quad {R : Type*} [CommRing R] (x y : R) (hy : y ^ 3 = 0) : ∀ e : ℕ,
    (x + y) ^ e = x ^ e + e * x ^ (e - 1) * y + (e.choose 2 : R) * x ^ (e - 2) * y ^ 2
  | 0 => by simp
  | 1 => by simp
  | 2 => by norm_num [pow_two]; ring
  | a + 3 => by
    rw [pow_succ (x + y), quad x y hy (a + 2), Nat.choose_succ_succ (a + 2) 1]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.succ_sub_succ_eq_sub,
      Nat.sub_zero, Nat.cast_ofNat, pow_succ]
    linear_combination ((a + 2).choose 2 : R) * x ^ a * hy

private theorem mirror {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ Ico 1 n, f (n - i)) = ∑ i ∈ Ico 1 n, f i :=
  sum_bij' (fun i _ => n - i) (fun i _ => n - i)
    (fun i hi => by obtain ⟨_, _⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i hi => by obtain ⟨_, _⟩ := mem_Ico.mp hi; exact mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i hi => by obtain ⟨_, _⟩ := mem_Ico.mp hi; omega)
    (fun i hi => by obtain ⟨_, _⟩ := mem_Ico.mp hi; omega)
    (fun _ _ => rfl)

private theorem ico_range {f : ℕ → ℕ} {n : ℕ} (np : 0 < n) (z : f 0 = 0) :
    (∑ i ∈ Ico 1 n, f i) = ∑ i ∈ range n, f i := by
  simpa [z] using sum_range_add_sum_Ico f np

private theorem odd_sum {n e : ℕ} (on : Odd n) (oe : Odd e) : n ∣ ∑ i ∈ Ico 1 n, i ^ e := by
  have ref := mirror n (fun i : ℕ => (i : ZMod n) ^ e)
  have rev (i) (hi : i ∈ Ico 1 n) : ((n - i : ℕ) : ZMod n) ^ e = -(i : ZMod n) ^ e := by
    rw [Nat.cast_sub (mem_Ico.mp hi).2.le, ZMod.natCast_self, zero_sub, oe.neg_pow]
  rw [sum_congr rfl rev, sum_neg_distrib] at ref
  have two : 2 * (∑ i ∈ Ico 1 n, (i : ZMod n) ^ e) = 0 := by linear_combination -ref
  exact (Nat.coprime_two_right.mpr on).dvd_of_dvd_mul_left
    ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact two))

private theorem reflect3 {n e : ℕ} (on : Odd n) (oe : Odd e) (big : 3 ≤ e) :
    2 * (∑ i ∈ Ico 1 n, (i : ZMod (n ^ 3)) ^ e) =
      (n : ZMod (n ^ 3)) * e * (∑ i ∈ Ico 1 n, (i : ZMod (n ^ 3)) ^ (e - 1)) := by
  let R := ZMod (n ^ 3)
  have z : (n : R) ^ 3 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have ev : Even (e - 1) := by obtain ⟨b, hb⟩ := oe; exact ⟨b, by omega⟩
  have od : Odd (e - 2) := by obtain ⟨b, hb⟩ := oe; exact ⟨b - 1, by omega⟩
  have vanish : (n : R) ^ 2 * (∑ i ∈ Ico 1 n, (i : R) ^ (e - 2)) = 0 := by
    simp only [← Nat.cast_pow, ← Nat.cast_sum, ← Nat.cast_mul]
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
    exact Nat.mul_dvd_mul_left _ (odd_sum on od)
  rw [two_mul]
  nth_rw 1 [← mirror n (fun i => (i : R) ^ e)]
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ Ico 1 n, ((n : R) * e * (i : R) ^ (e - 1) - (e.choose 2 : R) * n ^ 2 * (i : R) ^ (e - 2)) :=
      sum_congr rfl fun i hi => by
        rw [Nat.cast_sub (mem_Ico.mp hi).2.le, sub_eq_neg_add, quad _ _ z,
          oe.neg_pow, ev.neg_pow, od.neg_pow]; ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, mul_assoc _ ((n : R) ^ 2), vanish, mul_zero, sub_zero]

private theorem blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) : ∀ k : ℕ,
    (∑ i ∈ range (m * k), f i) = ∑ j ∈ range k, ∑ i ∈ range m, f (m * j + i)
  | 0 => by simp
  | k + 1 => by rw [Nat.mul_succ, sum_range_succ, sum_range_add, blocks f m k]

private theorem lift {n p e : ℕ} (pn : p ∣ n) (op : Odd p) (prev : Odd (e - 1))
    (localSum : (∑ i ∈ range p, (i : ZMod (p ^ 2)) ^ e) = 0) : p ^ 2 ∣ ∑ i ∈ range n, i ^ e := by
  obtain ⟨m, rfl⟩ := pn
  let R := ZMod (p ^ 2)
  have sq : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have z3 : (p : R) ^ 3 = 0 := by rw [pow_succ, sq, zero_mul]
  have lin : (p : R) * (∑ i ∈ range p, (i : R) ^ (e - 1)) = 0 := by
    have h : p ^ 2 ∣ p * (∑ i ∈ range p, i ^ (e - 1)) := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left _ (by rw [← ico_range (f := fun i => i ^ (e - 1)) op.pos (zero_pow prev.pos.ne')]; exact odd_sum op prev)
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sum]; simp only [Nat.cast_pow]
  rw [blocks (fun i => (i : R) ^ e) p m, sum_comm]
  have rect : (∑ i ∈ range p, ∑ j ∈ range m, ((p * j + i : ℕ) : R) ^ e) =
      (m : R) * (∑ i ∈ range p, (i : R) ^ e) +
      (e : R) * (∑ j ∈ range m, (j : R)) * ((p : R) * ∑ i ∈ range p, (i : R) ^ (e - 1)) := by
    calc
      _ = ∑ i ∈ range p, ∑ j ∈ range m, ((i : R) ^ e + (e : R) * (i : R) ^ (e - 1) * (p : R) * (j : R)) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          push_cast
          rw [add_comm, Nat.cast_mul, quad (i : R) ((p : R) * j) (by rw [mul_pow, z3, zero_mul]),
            mul_pow, sq, zero_mul, mul_zero, add_zero]
          ring
      _ = ∑ i ∈ range p, ((m : R) * (i : R) ^ e + (e : R) * (∑ j ∈ range m, (j : R)) * (p : R) * (i : R) ^ (e - 1)) :=
        sum_congr rfl fun i _ => by simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]; ring
      _ = _ := by simp only [sum_add_distrib, ← mul_sum]; ring
  rw [rect, localSum, lin, mul_zero, mul_zero, add_zero]

private def step (m x a b : ℕ) : ℕ := (a ^ 16 * x ^ b) % m

private def value (m x : ℕ) : ℕ :=
  let a := step m x x 8
  let b := step m x a 6
  let c := step m x b 7
  let d := step m x c 0
  let e := step m x d 15
  let f := step m x e 12
  step m x f 4

private theorem step_cast (m x a b t : ℕ) (h : (a : ZMod m) = (x : ZMod m) ^ t) :
    (step m x a b : ZMod m) = (x : ZMod m) ^ (t * 16 + b) := by
  simp only [step, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul, h]

private theorem value_cast (m x : ℕ) : (value m x : ZMod m) = (x : ZMod m) ^ 409407428 := by
  unfold value
  apply step_cast _ _ _ 4 25587964
  apply step_cast _ _ _ 12 1599247
  apply step_cast _ _ _ 15 99952
  apply step_cast _ _ _ 0 6247
  apply step_cast _ _ _ 7 390
  apply step_cast _ _ _ 6 24
  apply step_cast _ _ _ 8 1
  simp

private def batch (m a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => batch m a n + value m (a + n)

private def tree (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => batch m a n % m
  | f + 1, a, n => (tree m f a (n / 2) + tree m f (a + n / 2) (n - n / 2)) % m

private theorem tree_cast (m : ℕ) : ∀ f a n : ℕ,
    (tree m f a n : ZMod m) = ∑ i ∈ range n, ((a + i : ℕ) : ZMod m) ^ 409407428
  | 0, a, n => by
    induction n with
    | zero => simp [tree, batch]
    | succ n ih =>
      rw [tree, ZMod.natCast_mod, batch, Nat.cast_add, value_cast, sum_range_succ, ← ih]
      simp [tree]
  | f + 1, a, n => by
    rw [tree, ZMod.natCast_mod, Nat.cast_add, tree_cast m f, tree_cast m f]
    conv_rhs => arg 1; rw [show n = n / 2 + (n - n / 2) by omega]
    rw [sum_range_add]; simp only [add_assoc]

private theorem finish {p f : ℕ} (h : tree (p ^ 2) f 0 p = 0) :
    (∑ i ∈ range p, (i : ZMod (p ^ 2)) ^ 409407428) = 0 := by
  simpa only [tree_cast, zero_add, Nat.cast_zero] using congrArg (fun t : ℕ => (t : ZMod (p ^ 2))) h

private theorem row59 : (∑ i ∈ range 59, (i : ZMod (59 ^ 2)) ^ 409407428) = 0 :=
  finish (f := 0) (by decide +kernel)

private theorem row1559 : (∑ i ∈ range 1559, (i : ZMod (1559 ^ 2)) ^ 409407428) = 0 :=
  finish (f := 2) (by decide +kernel)

private theorem row4451 : (∑ i ∈ range 4451, (i : ZMod (4451 ^ 2)) ^ 409407428) = 0 :=
  finish (f := 4) (by decide +kernel)

private theorem witness : 409407431 ^ 3 ∣ ∑ i ∈ Icc 1 (409407431 - 1), i ^ (409407431 - 2) := by
  let n : ℕ := 409407431
  have no : Odd n := by decide
  have r1 := lift (n := n) (by decide : 59 ∣ n) (by decide) (by decide) row59
  have r2 := lift (n := n) (by decide : 1559 ∣ n) (by decide) (by decide) row1559
  have r3 := lift (n := n) (by decide : 4451 ∣ n) (by decide) (by decide) row4451
  have sq : n ^ 2 ∣ ∑ i ∈ range n, i ^ 409407428 := by
    rw [show n ^ 2 = 59 ^ 2 * 1559 ^ 2 * 4451 ^ 2 by decide]
    exact (by decide : (59 ^ 2 * 1559 ^ 2).Coprime (4451 ^ 2)).mul_dvd_of_dvd_of_dvd
      ((by decide : (59 ^ 2).Coprime (1559 ^ 2)).mul_dvd_of_dvd_of_dvd r1 r2) r3
  have cube : n ^ 3 ∣ n * (∑ i ∈ Ico 1 n, i ^ 409407428) := by
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (by rwa [ico_range (f := fun i => i ^ 409407428) (by decide) (zero_pow (by decide))])
  have zero : (n : ZMod (n ^ 3)) * (∑ i ∈ Ico 1 n, (i : ZMod (n ^ 3)) ^ 409407428) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr cube
  have result : 2 * (∑ i ∈ Ico 1 n, (i : ZMod (n ^ 3)) ^ 409407429) = 0 := by
    rw [reflect3 (e := 409407429) no (by decide) (by decide), show 409407429 - 1 = 409407428 by decide,
      mul_right_comm, zero, zero_mul]
  rw [show Icc 1 (409407431 - 1) = Ico 1 n by ext x; simp [n]; omega]
  exact ((Nat.coprime_two_right.mpr no).pow_left 3).dvd_of_dvd_mul_left
    ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact result))

end OMA.Cubic284759

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284759.main) := fun h =>
  Nat.not_prime_of_dvd_of_lt (m := 59) (by decide) (by decide) (by decide)
    ((h 409407431 (by decide)).mp OMA.Cubic284759.witness).1
