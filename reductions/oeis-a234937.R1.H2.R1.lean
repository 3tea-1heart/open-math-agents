import OMAReductions.R_oeis_a234937_R1

-- Reduction oeis-a234937.R1.H2.R1 of step oeis-a234937.R1.H2
-- Credit: @SirMacke

/-!
# Lehmer's conjecture at primes: reduce to primes `p ≡ -1 (mod 691)`

* `H1` is Ramanujan's congruence (1916) at primes: `tau p ≡ 1 + p ^ 11 (mod 691)`.
  Known (it follows from `691 E₁₂ = 441 E₄³ + 250 E₆²` and `dim M₁₂ = 2`); not in Mathlib.
* `H2` is the remaining open core: `tau p ≠ 0` for primes `p ≡ 690 (mod 691)`.

If `tau p = 0` then `p ^ 11 ≡ -1 (mod 691)`; since `gcd(11, 690) = 1`, this forces
`p ≡ -1 (mod 691)` (from `x ^ 22 = 1` and `x ^ 690 = 1` one gets `x ^ 2 = 1`).
-/

namespace OMA.R_oeis_a234937_R1_H2_R1

open OMA.S_oeis_a234937

/-- Ramanujan's congruence modulo 691 at prime arguments. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → (691 : ℤ) ∣ tau p - (1 + (p : ℤ) ^ 11)

/-- Open core: Lehmer's conjecture for primes `p ≡ -1 (mod 691)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 691 = 690 → tau p ≠ 0

lemma zmod691_pow11 (x : ZMod 691) (hx : x ^ 11 = -1) : x = -1 := by
  have : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have h690 : x ^ 690 = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h22 : x ^ 22 = 1 := by
    rw [show 22 = 11 * 2 by rfl, pow_mul, hx]; norm_num
  have h2 : x ^ 2 = 1 := by
    have e1 : x ^ 2070 = 1 := by rw [show 2070 = 690 * 3 by rfl, pow_mul, h690, one_pow]
    have e2 : x ^ 2070 = (x ^ 22) ^ 94 * x ^ 2 := by rw [← pow_mul, ← pow_add]
    rw [e2, h22, one_pow, one_mul] at e1
    exact e1
  have : (x - 1) * (x + 1) = 0 := by ring_nf; rw [h2]; ring
  rcases mul_eq_zero.mp this with h | h
  · have hx1 : x = 1 := sub_eq_zero.mp h
    subst hx1
    rw [one_pow] at hx
    exact hx
  · exact eq_neg_of_add_eq_zero_left h

theorem main : H1 → H2 → OMA.R_oeis_a234937_R1.H2 := by
  intro h1 h2 p hp h0
  by_cases hm : p % 691 = 690
  · exact h2 p hp hm h0
  · apply hm
    have hd := h1 p hp
    rw [h0, zero_sub, dvd_neg] at hd
    have hz : ((1 + (p : ℤ) ^ 11 : ℤ) : ZMod 691) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 691).mpr hd
    push_cast at hz
    have hx : (p : ZMod 691) ^ 11 = -1 := by linear_combination hz
    have hp1 := zmod691_pow11 _ hx
    have := congrArg ZMod.val hp1
    rw [ZMod.val_natCast] at this
    rw [this]; rfl

end OMA.R_oeis_a234937_R1_H2_R1
