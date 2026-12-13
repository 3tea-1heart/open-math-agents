import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1

/-!
The index (p - 1)(p + 1) works for both splitting types. Divisibility of
the recurrence term makes the two conjugate powers equal modulo p².
Their product is one, so doubling the index gives a power congruent to one.
A first-order expansion then removes the excess exponent using only a
congruence modulo p at the desired index.
-/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1

open NumberField

/-- An integral quadratic equation for the generator, with unit constant
term and discriminant in the square class of the radicand. -/
def H1 : Prop :=
  ∀ (d : ℤ), 2 ≤ d → ∀ [Fact (Squarefree d)] [Fact (d ≠ 1)], ¬ d ≡ 1 [ZMOD 4] →
    let R := RingOfIntegers (QuadraticAlgebra ℚ (d : ℚ) 0)
    ∀ η : Rˣ, η ≠ 1 → η ≠ -1 →
      ∃ T N u : ℤ, N ^ 2 = 1 ∧ u ≠ 0 ∧ T ^ 2 - 4 * N = d * u ^ 2 ∧
        (η : R) * ((T : R) - (η : R)) = (N : R)

/-- The first-order residue-field statement, allowing finitely many bad primes. -/
def H2 : Prop :=
  ∀ (d : ℤ), 2 ≤ d → ∀ [Fact (Squarefree d)] [Fact (d ≠ 1)], ¬ d ≡ 1 [ZMOD 4] →
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → Odd p →
      ¬ (p : ℤ) ∣ discr K ∧
      ∀ η : (RingOfIntegers K)ˣ, (p : RingOfIntegers K) ∣
        (η : RingOfIntegers K) ^ (if jacobiSym (discr K) p = 1 then p - 1 else 2 * p + 2) - 1

/-- The prime distribution problem now involves only a second-order
integer recurrence. The square class restricts it to the same radicands. -/
def H3 : Prop :=
  ∀ d : ℤ, 2 ≤ d → Squarefree d → ¬ d ≡ 1 [ZMOD 4] →
    ∀ T N u : ℤ, N ^ 2 = 1 → u ≠ 0 → T ^ 2 - 4 * N = d * u ^ 2 → ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ p.Prime ∧ (p : ℤ) ^ 2 ∣ LucasSequence.U T N ((p - 1) * (p + 1))

section
variable {R : Type*} [CommRing R]

private theorem expansion (x : R) (k : ℕ) :
    ∃ z : R, x ^ k - 1 = (k : R) * (x - 1) + (x - 1) ^ 2 * z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨x * z + k, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination x * hz

private theorem lower_index {x : R} {p k : ℕ}
    (h : (p : R) ∣ x - 1) (hpow : (p : R) ^ 2 ∣ x ^ k - 1)
    (a b : R) (hab : a * (k : R) + b * (p : R) = 1) :
    (p : R) ^ 2 ∣ x - 1 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := hpow
  obtain ⟨z, hz⟩ := expansion x k
  refine ⟨a * (v - u ^ 2 * z) + b * u, ?_⟩
  calc
    x - 1 = (a * (k : R) + b * (p : R)) * (x - 1) := by rw [hab, one_mul]
    _ = a * ((x ^ k - 1) - (x - 1) ^ 2 * z) + b * (p : R) * (x - 1) := by rw [hz]; ring
    _ = _ := by rw [hv, hu]; ring

private theorem conjugate_difference {x y : R} {T N : ℤ}
    (hs : x + y = (T : R)) (hn : x * y = (N : R)) (n : ℕ) :
    x ^ n - y ^ n = (LucasSequence.U T N n : R) * (x - y) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.U]
  | one => simp [LucasSequence.U]
  | more n h₀ h₁ =>
    have hu : LucasSequence.U T N (n + 2) =
        T * LucasSequence.U T N (n + 1) - N * LucasSequence.U T N n := by
      simp [LucasSequence.U]
    rw [hu, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← hs, ← hn]
    linear_combination (x + y) * h₁ - x * y * h₀

private theorem double_index {x y : R} {T N : ℤ} {n p : ℕ}
    (hs : x + y = (T : R)) (hn : x * y = (N : R)) (hN : N ^ 2 = 1)
    (he : Even n) (hu : (p : ℤ) ^ 2 ∣ LucasSequence.U T N n) :
    (p : R) ^ 2 ∣ x ^ (n * 2) - 1 := by
  have hprod : x ^ n * y ^ n = 1 := by
    rw [← mul_pow, hn]
    obtain ⟨m, hm⟩ := he
    rw [hm, ← two_mul, pow_mul, ← Int.cast_pow, hN, Int.cast_one, one_pow]
  have hd : (p : R) ^ 2 ∣ (LucasSequence.U T N n : R) := by
    simpa only [Int.cast_pow, Int.cast_natCast] using (Int.cast_dvd_cast (α := R) _ _ hu)
  rw [show x ^ (n * 2) - 1 = x ^ n * (x ^ n - y ^ n) by
    rw [pow_mul, sq, mul_sub, hprod], conjugate_difference hs hn]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

private theorem descend {x : R} {p : ℕ} (hp : Odd p) (D : ℤ)
    (h : (p : R) ∣ x ^ (if jacobiSym D p = 1 then p - 1 else 2 * p + 2) - 1)
    (hbig : (p : R) ^ 2 ∣ x ^ ((p - 1) * (p + 1) * 2) - 1) :
    (p : R) ^ 2 ∣ x ^ (if jacobiSym D p = 1 then p - 1 else 2 * p + 2) - 1 := by
  split_ifs at h ⊢
  · rw [mul_assoc, pow_mul] at hbig
    obtain ⟨m, rfl⟩ := hp
    apply lower_index h hbig ((m : R) + 1) (-((2 * (m : R) + 1) + 2))
    push_cast
    ring
  · rw [show (p - 1) * (p + 1) * 2 = (2 * p + 2) * (p - 1) by ring, pow_mul] at hbig
    apply lower_index h hbig (-1) 1
    rw [Nat.cast_sub hp.pos, Nat.cast_one]
    ring

end

theorem main : H1 → H2 → H3 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1.H2 := by
  intro hpoly hres hseq d hd _ _ hmod η hpos hneg _
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  let x : RingOfIntegers K := η
  obtain ⟨T, N, u, hN, hne, hdisc, hprod⟩ := hpoly d hd hmod η hpos hneg
  obtain ⟨B, hB⟩ := hres d hd hmod
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨p, hbound, hprime, hu⟩ :=
    hseq d hd (Fact.out : Squarefree d) hmod T N u hN hne hdisc (max 2 (max A B))
  have ho : Odd p := hprime.odd_of_ne_two (by omega)
  obtain ⟨hunram, hfirst⟩ := hB p (by omega) hprime ho
  refine ⟨p, ⟨hprime, ho, hunram, ?_⟩, by omega⟩
  apply descend ho (discr K) (hfirst η)
  have he : Even (p - 1) := by
    obtain ⟨m, hm⟩ := ho
    exact ⟨m, by omega⟩
  exact double_index (show x + ((T : RingOfIntegers K) - x) = T by ring)
    hprod hN (he.mul_right _) hu

end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1
