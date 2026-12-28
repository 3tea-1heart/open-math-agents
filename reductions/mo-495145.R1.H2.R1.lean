import OMAReductions.R_mo_495145_R1

-- Reduction mo-495145.R1.H2.R1 of step mo-495145.R1.H2
-- Credit: @qixingyiguan

namespace OMA.R_mo_495145_R1_H2_R1

open OMA.S_mo_495145

/-- Relative approximation from below by ordinary rational polynomials.
The complexity bound includes the common denominator. -/
def H1 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin n ⊕ Fin n) ℤ), n % 2 ≠ 0 →
    (∀ x : EuclideanSpace ℝ (Fin n), 0 < sineEval p x) →
    ∃ b : ℕ → ℕ, Nat.Primrec b ∧ (∀ r, 0 < b r) ∧
      ∀ r : ℕ, ∃ q : MvPolynomial (Fin n) ℤ, (∀ m ∈ q.support, (q.coeff m).natAbs ≤ b r ∧ ∀ i, m i ≤ b r) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ (r : ℝ) + 1 →
          q.eval₂ (Int.castRingHom ℝ) (fun i => x i) ≤ sineEval p x * b r ∧ sineEval p x * b r ≤ 2 * q.eval₂ (Int.castRingHom ℝ) (fun i => x i)

/-- Purely algebraic separation on balls, uniform over polynomials of
bounded complexity. No effective choice of approximant is needed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (b : ℕ → ℕ), Nat.Primrec b →
    ∃ h : ℕ → ℕ, Nat.Primrec h ∧ (∀ r, 0 < h r) ∧
      ∀ (r : ℕ) (q : MvPolynomial (Fin n) ℤ), (∀ m ∈ q.support, (q.coeff m).natAbs ≤ b r ∧ ∀ i, m i ≤ b r) →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ (r : ℝ) + 1 → 0 < q.eval₂ (Int.castRingHom ℝ) (fun i => x i)) →
        ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ (r : ℝ) + 1 →
          1 / (h r : ℝ) < q.eval₂ (Int.castRingHom ℝ) (fun i => x i)

theorem main : H1 → H2 → OMA.R_mo_495145_R1.H2 := by
  intro approx separate n p hn hp
  obtain ⟨b, pb, pos, models⟩ := approx n p hn hp
  obtain ⟨h, ph, hh, sep⟩ := separate n b pb
  refine ⟨fun r => h r * b r, Primrec.nat_iff.mp
    (Primrec.nat_mul.comp (Primrec.nat_iff.mpr ph) (Primrec.nat_iff.mpr pb)),
    fun r => Nat.mul_pos (hh r) (pos r), ?_⟩
  intro x
  let r := Nat.floor ‖x‖
  obtain ⟨q, hq, sandwich⟩ := models r
  have hb : (0 : ℝ) < b r := by exact_mod_cast pos r
  have positive (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ (r : ℝ) + 1) :
      0 < q.eval₂ (Int.castRingHom ℝ) (fun i => y i) := by
    have ht := lt_of_lt_of_le (mul_pos (hp y) hb) (sandwich y hy).2
    rw [two_mul] at ht
    exact lt_of_not_ge fun hle => ht.not_ge (add_nonpos hle hle)
  have hx : ‖x‖ ≤ (r : ℝ) + 1 := (Nat.lt_floor_add_one ‖x‖).le
  change 1 / ((h r * b r : ℕ) : ℝ) < sineEval p x
  rw [Nat.cast_mul, div_mul_eq_div_div, div_lt_iff₀ hb]
  exact lt_of_lt_of_le (sep r q hq positive x hx) (sandwich x hx).1

end OMA.R_mo_495145_R1_H2_R1
