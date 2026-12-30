import OMAReductions.R_oeis_a242248_R1
import Mathlib

/-!
Proof of the step oeis-a242248.R1.H1.

For a prime `p > 3` that is a Fermat prime, a safe prime `2 q + 1`, or of the form `4 q + 1`
with `q` prime, the listed residues are primitive roots. A non-square `g` in `ZMod p` has order
`p - 1` once `g ^ n ≠ 1`, where every odd prime `r ∣ p - 1` has `(p - 1) / r ∣ n`. The
non-residue facts come from the supplementary law for `-2`, and from a cube root of unity for
`-3` when `p ≡ 2 (mod 3)`.
-/

namespace OMAa242248R1H1

lemma nz (p a b : ℕ) [hp : Fact p.Prime] (h : (a : ZMod p) * b = 0) (ha : 0 < a := by norm_num)
    (hb : 0 < b := by norm_num) : p ≤ a ∨ p ≤ b := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hp.out.dvd_mul] at h
  exact h.imp (Nat.le_of_dvd ha) (Nat.le_of_dvd hb)

lemma ord_full {p n : ℕ} [hp : Fact p.Prime]
    (key : ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 → 6 < p ∧ (p - 1) / r ∣ n)
    (g : ZMod p) (hns : ¬ IsSquare g) (hg : 6 < p → g ^ n ≠ 1) : orderOf g = p - 1 := by
  have hg0 : g ≠ 0 := fun h => hns (h ▸ IsSquare.zero)
  have h1 := hp.out.one_lt
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hg0)
    fun r hr hrd h => ?_
  by_cases h2 : r = 2
  · subst h2
    have := hp.out.eq_two_or_odd
    exact hns ((ZMod.euler_criterion p hg0).2 (by rwa [show p / 2 = (p - 1) / 2 by omega]))
  · obtain ⟨h6, k, hk⟩ := key r hr hrd h2
    exact hg h6 (by rw [hk, pow_mul, h, one_pow])

end OMAa242248R1H1

open OMAa242248R1H1 in
theorem OMA.solution : OMA.R_oeis_a242248_R1.H1 := by
  intro p hp hp3 hcase
  have hF : Fact p.Prime := ⟨hp⟩
  have hodd := hp.eq_two_or_odd
  have key : ∀ n, 2 ∣ n → (p % 8 = 5 → 4 ∣ n) →
      ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ≠ 2 → 6 < p ∧ (p - 1) / r ∣ n := by
    intro n h2n h4n r hr hrd hr2
    have := hr.two_le
    have := hr.eq_two_or_odd
    have red : ∀ k q : ℕ, q.Prime → p - 1 = 2 ^ k * q → p - 1 = 2 ^ k * r := by
      intro k q hq e
      rw [e] at hrd ⊢
      rw [(Nat.prime_dvd_prime_iff_eq hr hq).1
        ((((Nat.coprime_primes hr Nat.prime_two).2 hr2).pow_right k).dvd_of_dvd_mul_left hrd)]
    rcases hcase with ⟨e, he⟩ | hq | ⟨h4, hq⟩
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1
        (hr.dvd_of_dvd_pow (he ▸ hrd))) hr2
    · have e := red 1 _ hq (by omega)
      rw [e, Nat.mul_div_cancel _ hr.pos]
      exact ⟨by omega, h2n⟩
    · have e := red 2 _ hq (by omega)
      rw [e, Nat.mul_div_cancel _ hr.pos]
      exact ⟨by omega, h4n (by omega)⟩
  split_ifs with h8
  · have kA := key 4 (by norm_num) fun _ => dvd_rfl
    have h15 : 6 < p → (-2 : ZMod p) ^ 4 ≠ 1 := fun _ h => by
      have := nz p 3 5 (by push_cast; linear_combination h)
      omega
    have n2 : ¬ IsSquare (-2 : ZMod p) := by
      rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]; omega
    refine ⟨ord_full kA _ n2 h15, ?_⟩
    rw [show -(1 : ZMod p) * 2⁻¹ = (-2)⁻¹ by simp [inv_neg]]
    exact ord_full kA _ (by rwa [isSquare_inv]) (by simpa only [inv_pow, inv_ne_one] using h15)
  · have h2 : (2 : ZMod p) ≠ 0 := fun h => by
      have := nz p 2 1 (by push_cast; linear_combination h)
      omega
    have h3 : p % 3 = 2 := by
      have h0 : ¬ 3 ∣ p := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h
        omega
      have h1 : ¬ 3 ∣ p - 1 := fun h => by
        have := Nat.le_of_dvd two_pos (key 2 dvd_rfl (by omega) 3 Nat.prime_three h (by norm_num)).2
        omega
      omega
    have n3 : ¬ IsSquare (-3 : ZMod p) := by
      rintro ⟨x, hx⟩
      have h1 : ((x - 1) / 2) ^ 2 + (x - 1) / 2 + 1 = 0 := by
        field_simp
        linear_combination -hx
      have hw : ((x - 1) / 2) ^ 3 = 1 := by linear_combination ((x - 1) / 2 - 1) * h1
      have := ZMod.orderOf_dvd_card_sub_one (p := p) (a := (x - 1) / 2) fun h => by simp [h] at hw
      rw [orderOf_eq_prime hw] at this
      · omega
      · intro h
        rw [h] at h1
        have := nz p 3 1 (by push_cast; linear_combination h1)
        omega
    have n6 : ¬ IsSquare (6 : ZMod p) := fun h => n3 (by
      have := h.div ((ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).2 (by omega))
      rwa [show (6 : ZMod p) / -2 = -3 by rw [div_eq_iff (neg_ne_zero.2 h2)]; ring] at this)
    have kB := key 2 dvd_rfl (by omega)
    refine ⟨ord_full kB _ n3 fun _ h => ?_, ord_full kB _ (fun h => n3 ?_) fun _ h => ?_,
      ord_full kB _ (by rwa [isSquare_inv]) fun _ h => ?_⟩
    · have := nz p 2 4 (by push_cast; linear_combination h)
      omega
    · have := h.mul (IsSquare.sq (2 : ZMod p))
      rwa [show -(3 : ZMod p) * 4⁻¹ * 2 ^ 2 = -3 by
        rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, inv_mul_cancel_right₀ (pow_ne_zero 2 h2)]] at this
    · rw [show (4 : ZMod p) = 2 ^ 2 by norm_num] at h
      field_simp at h
      have := nz p 7 1 (by push_cast; linear_combination -h)
      omega
    · rw [inv_pow, inv_eq_one] at h
      have := nz p 5 7 (by push_cast; linear_combination h)
      omega
