import OMAReductions.R_Green66_green_66_R2
import Mathlib

/-!
Restrict the interval to numbers congruent to one modulo four. Complementary
divisors then have the same character. In the absence of a square, it suffices
to count just the divisors below the hyperbola diagonal.

The first estimate is uniform in the starting point of a progression. Its
cutoff permits an error of one per odd modulus when counting residue classes.
The second asks for one-sided cancellation only between this cutoff and the
diagonal, in progressions ending just below the prescribed endpoint.
-/

namespace OMA.R_Green66_green_66_R2_H2_R1

open Finset ArithmeticFunction

/-- Lower bound for the contribution from short moduli. -/
def H1 : Prop :=
  ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ a : ℕ, a % 4 = 1 →
    (h : ℤ) ≤ 2 * ∑ j ∈ range h,
      ∑ d ∈ (a + 4*j).divisors with d ≤ h / 8, ZMod.χ₄ d

/-- Negative fluctuations from the remaining moduli below the diagonal. -/
def H2 : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    let width := M.sqrt.sqrt / 50;
    let start := 4 * (M / 4 - width) + 1;
    -(width : ℤ) < 2 * ∑ j ∈ range width,
      ∑ d ∈ (start + 4*j).divisors with
        width / 8 < d ∧ d < (start + 4*j) / d, ZMod.χ₄ d

section

private lemma zero_sum {n : ℕ} (hn : ¬ Green66.IsSumOfTwoSquares n) :
    (∑ d ∈ n.divisors, ZMod.χ₄ d) = 0 := by
  let chi : ArithmeticFunction ℤ := ⟨fun m => ZMod.χ₄ m, by simp⟩
  have mult : IsMultiplicative chi := by
    constructor
    · change ZMod.χ₄ (↑(1 : ℕ)) = 1
      simp
    · intro a b _
      change ZMod.χ₄ (↑(a*b)) = ZMod.χ₄ a * ZMod.χ₄ b
      rw [Nat.cast_mul, map_mul]
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, 0, by simp⟩
  unfold Green66.IsSumOfTwoSquares at hn
  rw [Nat.eq_sq_add_sq_iff] at hn
  push Not at hn
  obtain ⟨p, hp, hmod, ho⟩ := hn
  have hprime := (Nat.mem_primeFactors.mp hp).1
  have he : Even (n.factorization p + 1) := by
    rw [Nat.factorization_def n hprime, Nat.even_add_one]
    exact ho
  have hc : ZMod.χ₄ p = -1 := by
    rw [← ZMod.natCast_mod p 4, hmod]
    decide
  have hpow : ((↑zeta : ArithmeticFunction ℤ) * chi) (p ^ n.factorization p) = 0 := by
    rw [coe_zeta_mul_apply, Nat.divisors_prime_pow hprime, sum_map]
    change (∑ i ∈ range (n.factorization p + 1), ZMod.χ₄ (↑(p ^ i))) = 0
    simp only [Nat.cast_pow, map_pow, hc]
    have h := geom_sum_mul (-1 : ℤ) (n.factorization p + 1)
    rw [he.neg_one_pow] at h
    linarith
  change (∑ d ∈ n.divisors, chi d) = 0
  rw [← coe_zeta_mul_apply]
  have hh := (isMultiplicative_zeta.natCast.mul mult).map_mul_of_coprime
    ((Nat.coprime_ordCompl hprime hn0).pow_left (n.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self, hpow, zero_mul] at hh
  exact hh

private lemma below {n : ℕ} (hm : n % 4 = 1) (hn : ¬ Green66.IsSumOfTwoSquares n) :
    (∑ d ∈ n.divisors with d < n / d, ZMod.χ₄ d) = 0 := by
  let f := fun d : ℕ => if d < n / d then ZMod.χ₄ d else 0
  have h : (∑ d ∈ n.divisors, f d) + (∑ d ∈ n.divisors, f (n/d)) =
      ∑ d ∈ n.divisors, ZMod.χ₄ d := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hprod := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    have he : d ≠ n / d := by
      intro e
      apply hn
      exact ⟨d, 0, by simpa [pow_two, ← e] using hprod.symm⟩
    have hc : ZMod.χ₄ d = ZMod.χ₄ (↑(n/d)) := by
      have hh : (d : ZMod 4) * ↑(n / d) = 1 := by
        rw [← Nat.cast_mul, hprod, ← ZMod.natCast_mod n 4, hm, Nat.cast_one]
      exact congrArg ZMod.χ₄ ((by decide : ∀ x y : ZMod 4, x * y = 1 → x = y) _ _ hh)
    have hdiv : n / (n / d) = d := Nat.div_div_self (Nat.mem_divisors.mp hd).1
      (by omega)
    dsimp only [f]
    rw [hdiv]
    rcases lt_or_gt_of_ne he with hlt | hgt
    · simp [hlt, not_lt.mpr hlt.le]
    · simp [hgt, not_lt.mpr hgt.le, hc]
  rw [Nat.sum_div_divisors n f, zero_sum hn] at h
  rw [sum_filter]
  change (∑ d ∈ n.divisors, f d) = 0
  linarith only [h]

private lemma split_sum {n h : ℕ} (hs : (h+1)*h ≤ n) :
    (∑ d ∈ n.divisors with d ≤ h / 8, ZMod.χ₄ d) +
      (∑ d ∈ n.divisors with h / 8 < d ∧ d < n / d, ZMod.χ₄ d) =
    ∑ d ∈ n.divisors with d < n / d, ZMod.χ₄ d := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases hd' : d ≤ h / 8
  · have hdh : d ≤ h := by omega
    have hlt : d < n / d := by
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors hd)).mpr
      exact (Nat.mul_le_mul (Nat.succ_le_succ hdh) hdh).trans hs
    simp only [hd', not_lt.mpr hd', false_and, if_false, hlt, if_true, add_zero]
  · simp only [hd', if_false, lt_of_not_ge hd', true_and, zero_add]

end

theorem main : H1 → H2 → OMA.R_Green66_green_66_R2.H2 := by
  rintro ⟨h₀, hsmall⟩ ⟨M₀, hlarge⟩
  let t := 50 * (h₀ + 4)
  refine ⟨max M₀ (t*t*(t*t)), ?_⟩
  intro M hM
  obtain ⟨hM₀, hbound⟩ := max_le_iff.mp hM
  have ht : 50 * (h₀ + 4) ≤ M.sqrt.sqrt := by
    rw [Nat.le_sqrt, Nat.le_sqrt]
    exact hbound
  let width := M.sqrt.sqrt / 50
  let start := 4 * (M / 4 - width) + 1
  have hmin : h₀ + 4 ≤ width := by omega
  have ht' : 50 * width ≤ M.sqrt.sqrt := by omega
  have hw : 50 * width ≤ M := ht'.trans
    ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  have hw2 := (Nat.mul_le_mul ht' ht').trans
    ((Nat.sqrt_le _).trans (Nat.sqrt_le_self _))
  have ha : start % 4 = 1 := by omega
  specialize hsmall width (by omega) start ha
  have htlarge : -(width : ℤ) < 2 * ∑ j ∈ range width,
    ∑ d ∈ (start + 4*j).divisors with width / 8 < d ∧ d < (start + 4*j) / d, ZMod.χ₄ d := hlarge M hM₀
  have hex : ∃ j ∈ range width, Green66.IsSumOfTwoSquares (start + 4*j) := by
    by_contra! hnone
    have hc : (∑ j ∈ range width,
        ∑ d ∈ (start + 4*j).divisors with d ≤ width / 8, ZMod.χ₄ d) +
        (∑ j ∈ range width,
        ∑ d ∈ (start + 4*j).divisors with
          width / 8 < d ∧ d < (start + 4*j) / d, ZMod.χ₄ d) = 0 := by
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      have hs : (width + 1) * width ≤ start + 4*j := by
        have hh : 2500 * (width * width) ≤ M := by nlinarith only [hw2]
        rw [add_mul, one_mul]
        omega
      rw [split_sum hs]
      exact below (by omega) (hnone j hj)
    linarith only [hc, hsmall, htlarge]
  obtain ⟨j, hj, hn⟩ := hex
  have hj' := mem_range.mp hj
  refine ⟨start + 4*j, by omega, hn, ?_⟩
  have hg : 10 * (M + 1 - (start + 4*j)) ≤ M.sqrt.sqrt := by
    omega
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left hg 4).trans
  have hsq := Nat.sqrt_le M.sqrt
  have hfour := (Nat.mul_le_mul hsq hsq).trans (Nat.sqrt_le M)
  convert hfour using 1
  ring

end OMA.R_Green66_green_66_R2_H2_R1
