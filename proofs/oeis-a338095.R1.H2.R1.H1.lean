import OMAReductions.R_oeis_a338095_R1_H2_R1
import Mathlib

-- Step oeis-a338095.R1.H2.R1.H1: every R ≡ 1 (mod 6) is v^2 + 6*u^2 + 3*w^2
-- Credit: @chrisneeley
-- Reuses ThreeSquares.caseE (Legendre's three-square theorem for m ≡ 2 (mod 4))
-- from proofs/oeis-a003679.R2.H1.lean (commit 8f28ef159670fc0b6fca72fc12a84ca132752313).

namespace ThreeSquares

theorem round_ex (f a : ℤ) (ha : 0 < a) : ∃ k : ℤ, 4 * (f + k * a) ^ 2 ≤ a ^ 2 := by
  have := Int.ediv_mul_le (2 * f + a) (b := 2 * a) (by omega)
  have := Int.lt_ediv_add_one_mul_self (2 * f + a) (b := 2 * a) (by omega)
  exact ⟨-((2 * f + a) / (2 * a)), by nlinarith⟩

/-- Reduction of positive ternary forms of determinant one (Gauss, in Dirichlet's short form). -/
theorem red (a b c d e f : ℤ) (ha : 0 < a) (hA : 0 < a * b - f ^ 2)
    (hdet : a * b * c + 2 * d * e * f - a * d ^ 2 - b * e ^ 2 - c * f ^ 2 = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2
      = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + 2 * d * y * z + 2 * e * x * z + 2 * f * x * y := by
  by_cases h1 : 4 * (a * b - f ^ 2) < 3 * a ^ 2
  · obtain ⟨k, hk⟩ := round_ex f a ha
    have hpos : 0 < b + 2 * k * f + k ^ 2 * a :=
      pos_of_mul_pos_right (by linarith [sq_nonneg (f + k * a)]) ha.le
    have hlt : b + 2 * k * f + k ^ 2 * a < a := lt_of_mul_lt_mul_left (by linarith) ha.le
    obtain ⟨u, v, w, h⟩ := red (b + 2 * k * f + k ^ 2 * a) a c e (d + k * e) (f + k * a) hpos
      (by linarith) (by linear_combination hdet) y (x - k * y) z
    exact ⟨u, v, w, h.trans (by ring)⟩
  · by_cases h2 : 4 * a < 3 * (a * b - f ^ 2) ^ 2
    · obtain ⟨k, hk⟩ := round_ex (a * d - e * f) (a * b - f ^ 2) hA
      have hid : (a * b - f ^ 2) * (a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2)
          = a + (a * d - e * f + k * (a * b - f ^ 2)) ^ 2 := by
        linear_combination a * hdet
      have hpos : 0 < a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 :=
        pos_of_mul_pos_right (by rw [hid]; positivity) hA.le
      have hlt : a * (c + 2 * k * d + k ^ 2 * b) - (e + k * f) ^ 2 < a * b - f ^ 2 :=
        lt_of_mul_lt_mul_left (by linarith) hA.le
      obtain ⟨u, v, w, h⟩ := red a (c + 2 * k * d + k ^ 2 * b) b (d + k * b) f (e + k * f) ha hpos
        (by linear_combination hdet) x z (y - k * z)
      exact ⟨u, v, w, h.trans (by ring)⟩
    · obtain rfl : a = 1 := by
        by_contra
        have : 2 ≤ a := by omega
        have : 3 ≤ a * b - f ^ 2 := by nlinarith
        nlinarith
      obtain rfl : b = 1 + f ^ 2 := by nlinarith
      exact ⟨x + f * y + e * z, y + (d - e * f) * z, z, by linear_combination -z ^ 2 * hdet⟩
termination_by (a + (a * b - f ^ 2)).toNat
decreasing_by all_goals ring_nf at *; omega

open ZMod

/-- Dirichlet's construction, for `m = 2 mod 4`. -/
theorem caseE (m : ℕ) (hm : m % 4 = 2) : ∃ u v w : ℤ, u ^ 2 + v ^ 2 + w ^ 2 = m := by
  have hc : Nat.Coprime (m - 1) (4 * m) :=
    .mul_right ((Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))).pow_right 2)
      ((Nat.coprime_self_sub_left (by omega)).2 (Nat.coprime_one_left m))
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (q := 4 * m) (by omega) hc
  have h1 : p % (4 * m) = m - 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h4 : p % 4 = 1 := by rw [← Nat.mod_mul_right_mod p 4 m, h1]; omega
  have h2 := Nat.div_add_mod p (4 * m)
  generalize hδ : 4 * (p / (4 * m)) + 1 = δ
  have hz : (δ : ℤ) * m = p + 1 := by
    norm_cast
    rw [← hδ]
    ring_nf at h1 h2 ⊢
    omega
  have hpo : Odd p := Nat.odd_iff.2 (by omega)
  have hδ4 : δ % 4 = 1 := by omega
  have hJ : jacobiSym (-δ) p = 1 := by
    rw [jacobiSym.neg _ hpo, χ₄_nat_one_mod_four h4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hδ4 hpo,
      jacobiSym.mod_left' (show (p : ℤ) ≡ -1 [ZMOD δ] from
        Int.modEq_iff_dvd.2 ⟨-m, by linear_combination hz⟩),
      jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), χ₄_nat_one_mod_four hδ4]
  have := Fact.mk hp
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨s, h⟩ : (p : ℤ) ∣ t ^ 2 + δ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by
    push_cast at hr ⊢
    rw [sq, ← hr]
    ring)
  obtain ⟨u, v, w, h'⟩ := red p s m 1 0 t (mod_cast hp.pos) (by omega)
    (by linear_combination hz - m * h) 0 0 1
  exact ⟨u, v, w, by simpa using h'⟩

end ThreeSquares

theorem OMA.solution : OMA.R_oeis_a338095_R1_H2_R1.H1 :=
  by
  intro R hR
  have h4 (t : ℤ) : t ^ 2 % 4 = t % 2 := by
    rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
  have h3 (t : ℤ) : t % 3 = 0 ∧ t ^ 2 % 3 = 0 ∨ (t % 3 = 1 ∨ t % 3 = 2) ∧ t ^ 2 % 3 = 1 := by
    rw [sq, Int.mul_emod]
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;> simp [h]
  obtain ⟨x, y, z, h⟩ := ThreeSquares.caseE (2 * R) (by omega)
  push_cast at h
  obtain ⟨a, b, c, h, hc⟩ : ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 2 * R ∧ c % 2 = 0 := by
    have := h4 x
    have := h4 y
    have := h4 z
    rcases (by omega : x % 2 = 0 ∨ y % 2 = 0 ∨ z % 2 = 0) with hs | hs | hs
    exacts [⟨y, z, x, by linarith, hs⟩, ⟨x, z, y, by linarith, hs⟩, ⟨x, y, z, h, hs⟩]
  obtain ⟨d, e, h, hs⟩ : ∃ d e : ℤ, d ^ 2 + e ^ 2 + c ^ 2 = 2 * R ∧ (d + e + c) % 3 = 0 := by
    have := h3 a
    have := h3 b
    have := h3 c
    rcases (by omega : (a + b + c) % 3 = 0 ∨ (-a + b + c) % 3 = 0 ∨ (a + -b + c) % 3 = 0) with
      hs | hs | hs
    exacts [⟨a, b, h, hs⟩, ⟨-a, b, neg_sq a ▸ h, hs⟩, ⟨a, -b, neg_sq b ▸ h, hs⟩]
  have := h4 d
  have := h4 e
  have := h4 c
  obtain ⟨V, U, W, rfl, rfl, rfl⟩ :
      ∃ V U W : ℤ, d = 2 * U + W + V ∧ e = 2 * U + W - V ∧ c = 2 * U - 2 * W :=
    ⟨(d - e) / 2, (d + e + c) / 6, (d + e - 2 * c) / 6, by omega, by omega, by omega⟩
  refine ⟨V.natAbs, U.natAbs, W.natAbs, ?_⟩
  zify
  simp only [sq_abs]
  linarith
