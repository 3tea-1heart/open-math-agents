import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R2

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R2.H2.R1
-- Credit: @iKzN

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H2_R1

open Finset

private theorem convert_score {n : ℕ} (C : Fin n → Fin n → ℕ)
    (diag : ∀ a, C a a = 0) (s t : Fin n → ℕ) (mass : ∑ a, s a = ∑ a, t a) :
    let m := ∑ a, t a
    let w (a : Fin n → ℕ) (b : Fin n) := ∑ j, a j * C b j
    let q (a b : Fin n → ℕ) := ∑ j, a j * w b j
    let G (j a b : Fin n) : ℤ := (C j a : ℤ) + C j b - C a b
    let score (j : Fin n) := ∑ b, (t b : ℤ) *
      ((∑ d, (t d : ℤ) * G j d b) - G j b b - ∑ a, (s a : ℤ) * G j a b)
    (∀ i, score i = (m : ℤ) * w t i + q s t - m * (w s i : ℤ) - q t t - 2 * w t i) ∧
    (∑ a, (s a : ℤ) * score a) =
      2 * (m : ℤ) * q s t - m * ((q s s : ℤ) + q t t) - 2 * q s t := by
  intro m w q G score
  have calcG (j : Fin n) (v : Fin n → ℕ) :
      (∑ b, (t b : ℤ) * (∑ a, (v a : ℤ) * G j a b)) =
        (m : ℤ) * w v j + (∑ a, (v a : ℤ)) * w t j - q v t := by
    have swap : (∑ b, (t b : ℤ) * (∑ a, (v a : ℤ) * C a b)) = (q v t : ℤ) := by
      simp only [q, w, Nat.cast_sum, Nat.cast_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [G, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [swap, ← sum_mul]
    simp_rw [← sum_mul (f := fun a => (v a : ℤ))]
    simp only [m, w, Nat.cast_sum, Nat.cast_mul]
    rw [mul_sum (a := ∑ a, (v a : ℤ))]
    congr 2
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have one (i : Fin n) : score i = (m : ℤ) * w t i + q s t - m * (w s i : ℤ) -
      q t t - 2 * w t i := by
    have self : (∑ b, (t b : ℤ) * G i b b) = 2 * w t i := by
      simp only [G, diag, Nat.cast_zero, sub_zero, mul_add, sum_add_distrib, w,
        Nat.cast_sum, Nat.cast_mul, two_mul]
    dsimp [score]
    simp only [mul_sub, sum_sub_distrib]
    rw [calcG, calcG, self]
    simp only [← Nat.cast_sum, mass, m]
    ring
  refine ⟨one, ?_⟩
  have weigh (v : Fin n → ℕ) :
      (∑ a, (s a : ℤ) * w v a) = (q s v : ℤ) := by simp [q]
  simp only [one, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  simp_rw [mul_left_comm (s _ : ℤ) (m : ℤ), mul_left_comm (s _ : ℤ) (2 : ℤ)]
  rw [← mul_sum, ← mul_sum, ← mul_sum, ← sum_mul, ← sum_mul, weigh, weigh]
  simp only [← Nat.cast_sum, mass, m]
  ring

/-- Compare the two weighted samples after removing all copies of the
anchor on one side and just the marked copy on the other. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s t : Fin n → ℕ) (i : Fin n) (g : Fin n → Fin n → ℤ),
    (∑ a, s a) = ∑ b, t b → 2 ≤ s i → (∀ b, g i b = 0) →
    let m : ℤ := ∑ b, (t b : ℤ)
    (∀ a b d, 0 < s a → 0 < t b → (if d = b then 1 else 0) < t d →
      (m - s i) * g a b ≤ (m - t b) * g d b + (t b - 1 : ℤ) * g b b) →
    0 ≤ ∑ b, (t b : ℤ) * ((∑ d, (t d : ℤ) * g d b) - g b b - ∑ a, (s a : ℤ) * g a b)

/-- Remaining case. At EVERY eligible anchor there is a violation of the
local comparison. Use the same triangle differences for the two tests:
a nonnegative score at a repeated anchor, or a nonnegative total score. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → k ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℕ,
    ((∀ i, ∑ x, A i x = k) ∧ (∀ x, ∑ i, A i x = k)) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      S.card < (S.biUnion (fun x => univ.filter (fun i => 0 < A i x))).card) →
    (∀ i x, A i x + 2 ≤ k) → (∃ i x, 2 ≤ A i x) →
    let u (x y i : Fin n) := A i x - A i y
    let C (x y a b : Fin n) := ∑ p : Equiv.Perm (Fin n),
      if p x = a ∧ p y = b then ∏ z ∈ (univ.erase x).erase y, A (p z) z else 0
    (∀ x y i, 2 ≤ u x y i →
      let s := u x y
      let t := u y x
      let m := ∑ j, t j
      ∀ l h : ℕ,
        (∀ a b, 0 < s a → 0 < t b → l ≤ C x y a b) →
        (∀ a b, a ≠ b → 0 < s a → 0 < s b → C x y a b ≤ h) →
        (∀ a b, a ≠ b → 0 < t a → 0 < t b → C x y a b ≤ h) →
        (m*m)*l + m*h + h < (m*m)*h + m*l) →
    let G (x y i a b : Fin n) : ℤ := (C x y i a : ℤ) + C x y i b - C x y a b
    (∀ x y i, 2 ≤ u x y i →
      let s := u x y
      let t := u y x
      let m : ℤ := ∑ b, (t b : ℤ)
      ∃ a b d, 0 < s a ∧ 0 < t b ∧ (if d = b then 1 else 0) < t d ∧
        (m - t b) * G x y i d b + (t b - 1 : ℤ) * G x y i b b < (m - s i) * G x y i a b) →
    ∃ x y i, 2 ≤ u x y i ∧
      let s := u x y
      let t := u y x
      let score (j : Fin n) := ∑ b, (t b : ℤ) *
        ((∑ d, (t d : ℤ) * G x y j d b) - G x y j b b - ∑ a, (s a : ℤ) * G x y j a b)
      0 ≤ score i ∨ 0 ≤ ∑ a, (s a : ℤ) * score a

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2.H2 := by
  classical
  intro avg rest n k hk hkn A reg hall cap peak u C variation
  have equal (x y : Fin n) : ∑ j, u x y j = ∑ j, u y x j := by
    have e : (∑ j, (u x y j + A j y)) = ∑ j, (u y x j + A j x) := by
      apply sum_congr rfl
      intro j _
      dsimp [u]
      omega
    rw [sum_add_distrib, sum_add_distrib, reg.2, reg.2] at e
    omega
  have diag (x y i : Fin n) (hi : 2 ≤ u x y i) : ∀ a, C x y a a = 0 := by
    have hxy : x ≠ y := by rintro rfl; simp [u] at hi
    intro a
    apply sum_eq_zero
    intro p _
    apply if_neg
    rintro ⟨e, f⟩
    exact hxy (p.injective (e.trans f.symm))
  let G (x y i a b : Fin n) : ℤ := (C x y i a : ℤ) + C x y i b - C x y a b
  let score (x y j : Fin n) := ∑ b, (u y x b : ℤ) *
    ((∑ d, (u y x d : ℤ) * G x y j d b) - G x y j b b - ∑ a, (u x y a : ℤ) * G x y j a b)
  have pick : ∃ x y i, 2 ≤ u x y i ∧
      (0 ≤ score x y i ∨ 0 ≤ ∑ a, (u x y a : ℤ) * score x y a) := by
    by_cases ok : ∃ x y i, 2 ≤ u x y i ∧
        ∀ a b d, 0 < u x y a → 0 < u y x b → (if d = b then 1 else 0) < u y x d →
          ((∑ z, (u y x z : ℤ)) - u x y i) * G x y i a b ≤
            ((∑ z, (u y x z : ℤ)) - u y x b) * G x y i d b +
              (u y x b - 1 : ℤ) * G x y i b b
    · obtain ⟨x, y, i, hi, h⟩ := ok
      refine ⟨x, y, i, hi, Or.inl (avg n _ _ i (G x y i) (equal x y) hi ?_ h)⟩
      intro b
      simp [G, diag x y i hi]
    · apply rest n k hk hkn A reg hall cap peak variation
      push Not at ok
      exact ok
  obtain ⟨x, y, i, hi, good⟩ := pick
  refine ⟨x, y, i, hi, ?_⟩
  let s := u x y
  let t := u y x
  let m := ∑ j, t j
  let w (a : Fin n → ℕ) (b : Fin n) := ∑ j, a j * C x y b j
  let q (a b : Fin n → ℕ) := ∑ j, a j * w b j
  obtain ⟨row, total⟩ := convert_score (C x y) (diag x y i hi) s t (equal x y)
  rcases good with good | good
  · right
    have e : score x y i = (m : ℤ) * w t i + q s t - m * (w s i : ℤ) -
        q t t - 2 * w t i := row i
    rw [e] at good
    have h : (m : ℤ) * w s i + q t t + 2 * w t i ≤ m * (w t i : ℤ) + q s t := by
      omega
    exact_mod_cast h
  · left
    have e : (∑ a, (u x y a : ℤ) * score x y a) =
        2 * (m : ℤ) * q s t - m * ((q s s : ℤ) + q t t) - 2 * q s t := total
    rw [e] at good
    have h : (m : ℤ) * ((q s s : ℤ) + q t t) + 2 * q s t ≤ 2 * (m : ℤ) * q s t := by
      omega
    exact_mod_cast h

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R2_H2_R1
