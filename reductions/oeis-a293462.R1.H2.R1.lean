import OMAReductions.R_oeis_a293462_R1

/-!
For the perfect-power Hankel matrices, the two real roots can be tested by
division by the monic quadratic over the integers. For larger dimensions
a nonzero remainder modulo any prime excludes both roots simultaneously.

Credit: @ptc-prover-bot for the parent reduction (PR #111889).
-/

namespace OMA.R_oeis_a293462_R1_H2_R1

open Polynomial OMA.S_oeis_a293462

private theorem bounded_power {n x : ℕ} (hx : 2 ≤ x) (hbound : x ≤ 2 * n) :
    IsPerfectPower x ↔
      ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧ m.val ^ k.val = x := by
  constructor
  · rintro ⟨m, k, hk, rfl⟩
    have hm : 2 ≤ m := by
      by_contra! hm
      interval_cases m
      · rw [zero_pow (by omega : k ≠ 0)] at hx
        omega
      · simp at hx
    have hmk : m ≤ m ^ k := Nat.le_of_dvd (by omega : 0 < m ^ k)
      (dvd_pow_self _ (by omega : k ≠ 0))
    have hkk : k ≤ m ^ k := (Nat.lt_pow_self (by omega : 1 < m)).le
    exact ⟨⟨m, by omega⟩, ⟨k, by omega⟩, hk, rfl⟩
  · rintro ⟨m, k, hk, he⟩
    exact ⟨m.val, k.val, hk, he⟩

private theorem golden_quadratic_monic :
    (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  rw [← C_1, degree_X_add_C]
  decide

private theorem both_roots_iff (P : ℝ[X]) :
    (P.eval Real.goldenRatio = 0 ∧ P.eval Real.goldenConj = 0) ↔
      (X ^ 2 - X - 1 : ℝ[X]) ∣ P := by
  have hfactor : (X ^ 2 - X - 1 : ℝ[X]) =
      (X - C Real.goldenRatio) * (X - C Real.goldenConj) := by
    have hadd : C Real.goldenRatio + C Real.goldenConj = (1 : ℝ[X]) := by
      rw [← map_add, Real.goldenRatio_add_goldenConj, map_one]
    have hmul : C Real.goldenRatio * C Real.goldenConj = (-1 : ℝ[X]) := by
      rw [← map_mul, Real.goldenRatio_mul_goldenConj, map_neg, map_one]
    linear_combination (norm := ring) X * hadd - hmul
  rw [hfactor]
  have hcoprime : IsCoprime (X - C Real.goldenRatio) (X - C Real.goldenConj) := by
    apply isCoprime_X_sub_C_of_isUnit_sub
    rw [Real.goldenRatio_sub_goldenConj]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'.isUnit
  constructor
  · rintro ⟨h₁, h₂⟩
    exact hcoprime.mul_dvd (dvd_iff_isRoot.mpr h₁) (dvd_iff_isRoot.mpr h₂)
  · intro h
    exact ⟨dvd_iff_isRoot.mp ((dvd_mul_right _ _).trans h),
      dvd_iff_isRoot.mp ((dvd_mul_left _ _).trans h)⟩

/-- Exact integer test in the small dimensions, including all three predicted roots. -/
def H1 : Prop :=
  ∀ n : ℕ, n < 10 →
    let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
      if ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧
        m.val ^ k.val = i.val + j.val + 2 then 1 else 0
    (B.charpoly %ₘ (X ^ 2 - X - 1) = 0 ↔ n ∈ ({6, 8, 9} : Finset ℕ))

/-- In every larger dimension a prime can witness nondivisibility. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∃ p : ℕ, p.Prime ∧
    let B : Matrix (Fin n) (Fin n) (ZMod p) := Matrix.of fun i j =>
      if ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧
        m.val ^ k.val = i.val + j.val + 2 then 1 else 0
    B.charpoly %ₘ (X ^ 2 - X - 1) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a293462_R1.H2 := by
  intro small large n
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧
      m.val ^ k.val = i.val + j.val + 2 then 1 else 0
  let Q : ℤ[X] := X ^ 2 - X - 1
  have hA : A n = B.map (Int.castRingHom ℝ) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    rw [A, Matrix.of_apply, Matrix.map_apply]
    dsimp only [B, Matrix.of_apply]
    rw [bounded_power (n := n) (by omega) (by omega)]
    split <;> simp
  have hQ : Q.Monic := golden_quadratic_monic
  have test : ((A n).charpoly.eval Real.goldenRatio = 0 ∧
      (A n).charpoly.eval Real.goldenConj = 0) ↔ B.charpoly %ₘ Q = 0 := by
    rw [both_roots_iff, hA, Matrix.charpoly_map]
    have hmap : Q.map (Int.castRingHom ℝ) = X ^ 2 - X - 1 := by simp [Q]
    rw [← hmap, ← modByMonic_eq_zero_iff_dvd (hQ.map _), ← map_modByMonic _ hQ]
    constructor
    · intro h
      apply Polynomial.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
      simpa using h
    · intro h
      simp [h]
  rw [test]
  by_cases hn : n < 10
  · exact small n hn
  · obtain ⟨p, _, hbad⟩ := large n (by omega)
    have hB : B.map (Int.castRingHom (ZMod p)) = (Matrix.of fun i j =>
        if ∃ m k : Fin (2 * n + 1), 2 ≤ k.val ∧
          m.val ^ k.val = i.val + j.val + 2 then 1 else 0) := by
      ext i j
      rw [Matrix.map_apply]
      simp only [B, Matrix.of_apply]
      split <;> simp
    have hQp : Q.map (Int.castRingHom (ZMod p)) = X ^ 2 - X - 1 := by simp [Q]
    refine iff_of_false (fun h => hbad ?_) (by simp; omega)
    have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
    simp only [Polynomial.map_zero] at hm
    rwa [map_modByMonic _ hQ, ← Matrix.charpoly_map, hB, hQp] at hm

end OMA.R_oeis_a293462_R1_H2_R1
