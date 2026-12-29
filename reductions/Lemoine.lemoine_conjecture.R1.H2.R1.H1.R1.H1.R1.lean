import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-!
# A second logarithmic divisor sum for the binary prime-power count

For q = 6b + 1 and m = 6(k - 2b) - 1 we have 2q + m = 6k + 1.
Weight each row by Λ(q). On the other coordinate, the convolution of μ
with the pointwise square of log splits into Λ(m) log m and (Λ * Λ)(m).
The second term can be estimated on the half of the divisor hyperbola
where the first factor is at most the second. Doubling that half only
overcounts diagonal terms, which have the correct sign for an upper bound.

The two proposed estimates are open. Their difference leaves enough
weight for at least floor(√k) distinct rows even at the uniform upper
bound log(6k)^3 per row. Prime powers of every exponent are retained.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius Classical

private lemma divisor_identity (m : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℝ) * Real.log ((m / d : ℕ) : ℝ) ^ 2) =
      Real.log m * Λ m + (Λ * Λ) m := by
  let D (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun n => Real.log n * f n, by simp⟩
  -- Pointwise multiplication by log differentiates divisor convolutions.
  have product_rule (f g : ArithmeticFunction ℝ) :
      D (f * g) = D f * g + f * D g := by
    apply ArithmeticFunction.ext
    intro n
    change Real.log n * (f * g) n = (D f * g) n + (f * D g) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨h, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have ha : x.1 ≠ 0 := left_ne_zero_of_mul (h.trans_ne hn)
    have hb : x.2 ≠ 0 := right_ne_zero_of_mul (h.trans_ne hn)
    change Real.log n * (f x.1 * g x.2) =
      Real.log x.1 * f x.1 * g x.2 + f x.1 * (Real.log x.2 * g x.2)
    rw [← h, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

  have second_identity :
      D log * (μ : ArithmeticFunction ℝ) = D Λ + Λ * Λ := by
    have hz : D (zeta : ArithmeticFunction ℝ) = log := by
      apply ArithmeticFunction.ext
      intro n
      change Real.log n * (zeta : ArithmeticFunction ℝ) n = Real.log n
      by_cases h : n = 0 <;> simp [h, ArithmeticFunction.zeta_apply]
    calc
      D log * (μ : ArithmeticFunction ℝ) =
          D (Λ * (zeta : ArithmeticFunction ℝ)) * (μ : ArithmeticFunction ℝ) := by
            rw [vonMangoldt_mul_zeta]
      _ = D Λ + Λ * Λ := by
        rw [product_rule, hz, add_mul, mul_assoc, coe_zeta_mul_coe_moebius, mul_one,
          mul_assoc, log_mul_moebius_eq_vonMangoldt]
  have h := DFunLike.congr_fun second_identity m
  rw [mul_comm (D log), ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => (μ : ArithmeticFunction ℝ) a * D log b)] at h
  rw [← show (D Λ + Λ * Λ) m = Real.log m * Λ m + (Λ * Λ) m from rfl, ← h]
  simp only [sq, intCoe_apply]
  rfl

private lemma half_bound (m : ℕ) :
    (Λ * Λ) m ≤ 2 * ∑ d ∈ m.divisors with d ≤ m / d, Λ d * Λ (m / d) := by
  let F (a b : ℕ) : ℝ := if a ≤ b then Λ a * Λ b else 0
  rw [ArithmeticFunction.mul_apply, two_mul, Finset.sum_filter]
  change _ ≤ (∑ d ∈ m.divisors, F d (m / d)) + ∑ d ∈ m.divisors, F d (m / d)
  have h := Nat.sum_divisorsAntidiagonal (n := m) F
  have h' := Nat.sum_divisorsAntidiagonal' (n := m) (fun a b => F b a)
  conv_rhs => lhs; rw [← h]
  conv_rhs => rhs; rw [← h']
  rw [← Finset.sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hn : 0 ≤ Λ x.1 * Λ x.2 := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  dsimp [F]
  rw [mul_comm (Λ x.2) (Λ x.1)]
  split_ifs <;> first | omega | linarith
private lemma row_bound {k b : ℕ} (hb : b ∈ Icc 2 ((k - 2) / 2)) :
    Λ (6 * b + 1) * (Real.log (↑(6 * (k - 2 * b) - 1 : ℕ)) * Λ (6 * (k - 2 * b) - 1)) ≤
      Real.log (6 * (k : ℝ)) ^ 3 := by
  obtain ⟨_, h⟩ := mem_Icc.mp hb
  have hq : 6 * b + 1 ≤ 6 * k := by omega
  have hm : 6 * (k - 2 * b) - 1 ≤ 6 * k := by omega
  have hp : 1 ≤ 6 * (k - 2 * b) - 1 := by omega
  have hq' : Real.log (↑(6 * b + 1 : ℕ)) ≤ Real.log (6 * (k : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hq)
  have hm' : Real.log (↑(6 * (k - 2 * b) - 1 : ℕ)) ≤ Real.log (6 * (k : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ ↑(6 * (k - 2 * b) - 1 : ℕ) by exact_mod_cast hp)
  rw [show Real.log (6 * (k : ℝ)) ^ 3 = Real.log (6 * (k : ℝ)) *
      (Real.log (6 * (k : ℝ)) * Real.log (6 * (k : ℝ))) by ring]
  exact mul_le_mul (vonMangoldt_le_log.trans hq')
    (mul_le_mul hm' (vonMangoldt_le_log.trans hm') vonMangoldt_nonneg (hn.trans hm'))
    (mul_nonneg hn vonMangoldt_nonneg) (hn.trans hm')

-- At primes dividing 6k+1 the two forbidden residues coincide.
-- The product in both estimates accounts for this local multiplier.
/-- Lower estimate for the signed divisor sum. -/
def H1 : Prop :=
  ∀ k : ℕ, 1667 ≤ k →
    let budget := (k : ℝ) * (9 / 2 * Real.log (6 * (k : ℝ)) - 14) *
      ∏ p ∈ (6 * k + 1).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    budget + (Nat.sqrt k : ℝ) * Real.log (6 * (k : ℝ)) ^ 3 ≤
      ∑ b ∈ Icc 2 ((k - 2) / 2), Λ (6 * b + 1) *
        ∑ d ∈ (6 * (k - 2 * b) - 1).divisors,
          (μ d : ℝ) * Real.log (((6 * (k - 2 * b) - 1) / d : ℕ) : ℝ) ^ 2

/-- Upper estimate for the bilinear contribution, with the smaller factor first. -/
def H2 : Prop :=
  ∀ k : ℕ, 1667 ≤ k →
    let budget := (k : ℝ) * (9 / 2 * Real.log (6 * (k : ℝ)) - 14) *
      ∏ p ∈ (6 * k + 1).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
    (∑ b ∈ Icc 2 ((k - 2) / 2), Λ (6 * b + 1) *
      (2 * ∑ d ∈ (6 * (k - 2 * b) - 1).divisors with d ≤ (6 * (k - 2 * b) - 1) / d,
        Λ d * Λ ((6 * (k - 2 * b) - 1) / d))) ≤ budget

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ k hk
  let budget := (k : ℝ) * (9 / 2 * Real.log (6 * (k : ℝ)) - 14) *
      ∏ p ∈ (6 * k + 1).primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let S := Icc 2 ((k - 2) / 2)
  let q (b : ℕ) := 6 * b + 1
  let m (b : ℕ) := 6 * (k - 2 * b) - 1
  let L := Real.log (6 * (k : ℝ))
  let W (b : ℕ) := Λ (q b) * (Real.log (m b) * Λ (m b))
  let pp := fun a : ℕ => ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e = a
  let A := S.filter fun b => pp (q b) ∧ pp (m b)
  change Nat.sqrt k ≤ A.card
  have low : (Nat.sqrt k : ℝ) * L ^ 3 ≤ ∑ b ∈ S, W b := by
    have h := h₁ k hk
    dsimp only at h
    simp_rw [divisor_identity, mul_add] at h
    rw [sum_add_distrib] at h
    have error : (∑ b ∈ S, Λ (q b) * (Λ * Λ) (m b)) ≤ budget := by
      refine le_trans ?_ (h₂ k hk)
      exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (half_bound (m b)) vonMangoldt_nonneg
    change budget + (Nat.sqrt k : ℝ) * L ^ 3 ≤
      (∑ b ∈ S, W b) + ∑ b ∈ S, Λ (q b) * (Λ * Λ) (m b) at h
    linarith only [h, error]
  have support : ∑ b ∈ A, W b = ∑ b ∈ S, W b := by
    refine sum_subset (filter_subset _ _) ?_
    intro b hb hout
    by_contra hn
    have hq := left_ne_zero_of_mul hn
    have hm := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
    exact hout (mem_filter.mpr ⟨hb, (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hq),
      (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hm)⟩)
  have upper : ∑ b ∈ S, W b ≤ (A.card : ℝ) * L ^ 3 := by
    rw [← support, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => row_bound (mem_filter.mp hb).1
  have hl : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < 6 * k by omega))
  have hc := le_of_mul_le_mul_right (low.trans upper) (pow_pos hl 3)
  exact_mod_cast hc

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H1_R1_H1_R1
