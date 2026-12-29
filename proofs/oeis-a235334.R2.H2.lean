import OMAReductions.R_oeis_a235334_R2
import Mathlib

-- Step oeis-a235334.R2.H2: t^4 + 12 = 7 w^2 has only the solution t = 2 in natural numbers.

/-!
The equation t^4 + 12 = 7 w^2 has only the solution t = 2 in natural numbers.

Both t and w are even: t = 2 s, w = 2 b, and X = 2 s^2 satisfies X^2 + 3 = 7 b^2.
Let z = 8 + 3 sqrt 7, a unit of norm 1. By descent, a solution of X^2 + 3 = 7 B^2 has
X = 5 mod 7 (never twice a square) or X + B sqrt 7 = (2 + sqrt 7) z^n. Odd n gives an odd X.
For even n > 0 write n = S c with S a power of 3 and c = 2 or 4 mod 6, and let N = 1 + 28 V^2,
where V is the irrational part of z^S. Then N = 5 mod 8 and z^(6 S) = -1 mod N, so
z^n = +- y^2 with y = z^S or its conjugate U + V' sqrt 7. Hence twice a square is
+- (U - 7 V')^2 mod N, which is impossible for the Jacobi symbol over N.
-/

namespace A235H2

def z : ℤ√7 := ⟨8, 3⟩

lemma par : ∀ n : ℕ, (z ^ n).re % 2 = (n + 1) % 2 ∧ (z ^ n).im % 2 = n % 2
  | 0 => by decide
  | n + 1 => by
    have := par n
    simp [pow_succ, z] at this ⊢
    omega

lemma even_case (n : ℕ) (hn : 0 < n) (h2 : n % 2 = 0) (s : ℤ) :
    (⟨2, 1⟩ * z ^ n : ℤ√7).re ≠ 2 * s ^ 2 := by
  intro hs
  obtain ⟨r, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by norm_num)
  have hc2 : c % 2 = 0 := by simpa [Nat.mul_mod, Nat.pow_mod] using h2
  have hv : (z ^ 3 ^ r).im % 2 = 1 := by
    rw [(par _).2]
    exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ r % 2 = 1)
  have ht := (pow_mem (show z ∈ unitary _ from ⟨rfl, rfl⟩) (3 ^ r)).2
  rw [pow_mul] at hs
  generalize z ^ 3 ^ r = t at hs hv ht
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 28 * t.im ^ 2 + 1 by positivity)
  have h8 : N % 8 = 5 := by
    have := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.2 hv)
    omega
  have key : ((N : ℤ) : ℤ√7) ∣ t ^ 6 - ((-1 : ℤ) : ℤ√7) := by
    refine ⟨t ^ 2 * (t ^ 2 + 1), ?_⟩
    have e : ((N : ℤ) : ℤ√7) = t ^ 2 + star t ^ 2 - 1 := by
      have := congrArg Zsqrtd.re ht
      rw [← hN]
      ext <;> simp [sq] at this ⊢
      · linear_combination (-2) * this
      · ring
    rw [e]
    push_cast
    linear_combination (-(t ^ 2 + 1) * (t * star t + 1)) * ht
  obtain ⟨y, m, hy, hv', e⟩ : ∃ y m, y * star y = 1 ∧ y.im ^ 2 = t.im ^ 2 ∧ t ^ c = (t ^ 6) ^ m * y ^ 2 := by
    obtain ⟨q, rfl | rfl⟩ : ∃ q, c = 6 * q + 2 ∨ c = 6 * q + 4 := ⟨c / 6, by omega⟩
    · exact ⟨t, q, ht, rfl, by ring⟩
    · exact ⟨star t, q + 1, by rw [star_star, mul_comm, ht], by simp,
        by linear_combination (-(t ^ (6 * q + 4) * (t * star t + 1))) * ht⟩
  rw [← hv'] at hN
  have hU := congrArg Zsqrtd.re hy
  simp at hU
  have hg : (y.re - 7 * y.im).gcd N = 1 := by
    have h5 : ¬((5 : ℕ) : ℤ) ∣ 28 * y.im ^ 2 + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact (by decide : ∀ a : ZMod 5, 28 * a ^ 2 + 1 ≠ 0) _
    rw [← Int.isCoprime_iff_gcd_eq_one]
    have c5 := (Nat.prime_iff_prime_int.1 Nat.prime_five).coprime_iff_not_dvd.2 h5
    rw [hN, show ((5 : ℕ) : ℤ) = (y.re - 7 * y.im) * (2 * (y.re + 7 * y.im)) + 3 * N by
      push_cast; linear_combination (-2) * hU + 3 * hN] at c5
    exact c5.of_add_mul_right_left.of_mul_left_left
  have h := ((Zsqrtd.intCast_dvd _ _).1
    (((key.trans (sub_dvd_pow_sub_pow _ _ m)).mul_right (y ^ 2)).mul_left ⟨2, 1⟩)).1
  rw [sub_mul, ← e, mul_sub, ← Int.cast_pow, mul_left_comm, Zsqrtd.re_sub, Zsqrtd.re_smul, hs] at h
  obtain ⟨k, hk⟩ := h
  have j := jacobiSym.mod_left' (Int.modEq_iff_dvd.2 (show (N : ℤ) ∣
      2 * s ^ 2 - (-1) ^ (m + 1) * (y.re - 7 * y.im) ^ 2 from ⟨k + 3 * (-1) ^ m, by
    simp [sq] at hk ⊢
    linear_combination hk + 3 * (-1) ^ m * hU + 3 * (-1) ^ m * hN⟩))
  have ho : Odd N := Nat.odd_iff.2 (by omega)
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_one_mod_four (by omega), one_pow, one_mul, jacobiSym.sq_one hg, jacobiSym.at_two ho,
    jacobiSym.pow_left, ZMod.χ₈_nat_mod_eight, h8, show ZMod.χ₈ (5 : ℕ) = -1 from rfl] at j
  nlinarith [sq_nonneg (jacobiSym s N)]

lemma param : ∀ B X : ℕ, X ^ 2 + 3 = 7 * B ^ 2 → X % 7 = 5 ∨ ∃ n, (⟨X, B⟩ : ℤ√7) = ⟨2, 1⟩ * z ^ n := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro X h
    by_cases hB : B < 6
    · have : X < 16 := by nlinarith
      interval_cases B <;> interval_cases X <;> first | omega | exact Or.inl rfl | exact Or.inr ⟨0, rfl⟩
    · have h1 : 21 * B ≤ 8 * X := by nlinarith
      have h2 : 3 * X ≤ 8 * B := by nlinarith
      have h3 : 7 * B < 3 * X := by nlinarith
      refine (ih (8 * B - 3 * X) (by omega) (8 * X - 21 * B)
          (by zify [h1, h2] at h ⊢; linear_combination h)).imp
        (fun _ => by omega) (fun ⟨n, hn⟩ => ⟨n + 1, ?_⟩)
      rw [pow_succ, ← mul_assoc, ← hn]
      ext <;> simp [z] <;> omega

end A235H2

theorem OMA.solution : OMA.R_oeis_a235334_R2.H2 := fun t w h => by
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' t <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' w <;>
    ring_nf at h <;> try omega
  obtain h7 | ⟨n, hn⟩ := A235H2.param b (2 * s ^ 2) (by ring_nf; omega)
  · have := congrArg (Nat.cast : ℕ → ZMod 7) h7
    simp at this
    exact absurd this ((by decide : ∀ a : ZMod 7, 2 * a ^ 2 ≠ 5) _)
  replace hn := congrArg Zsqrtd.re hn
  obtain rfl | hn0 := n.eq_zero_or_pos
  · simp at hn
    nlinarith
  obtain h2 | h2 := Nat.mod_two_eq_zero_or_one n
  · exact (A235H2.even_case n hn0 h2 s (by simpa using hn.symm)).elim
  · have := (A235H2.par n).2
    simp at hn
    omega
