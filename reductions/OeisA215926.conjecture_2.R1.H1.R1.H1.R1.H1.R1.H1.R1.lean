import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1

-- Reduction OeisA215926.conjecture_2.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step OeisA215926.conjecture_2.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma
open OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1

-- Source: https://lifeofresearch.com/articles/144/files/152/Shnoudi_prime_factors_odd_almost_perfect.pdf
-- Credit: Ibrahim Amin Nicola Shnoudi for the admissible-prime sieve in Section 5.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249264
-- Credit: @para1lel for the ratio decomposition and the initial cutoff.

/-- Finite product. Only trial divisors up to 512 have to be checked. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p%24=5 ∨ p%24=23)) →
    (∀ p ∈ S, p ≤ 16000) →
    (∀ p ∈ S, ∀ d : ℕ, d ≤ 512 → d ∣ p^2+p+1 → d%8=1 ∨ d%8=7) →
    ∏ p ∈ S, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) ≤ 149/100

/-- Uniform reciprocal bound for the admissible tail, independent of the
    square, the divisor sum and the dyadic prime interval. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p%24=5 ∨ p%24=23)) →
    (∀ p ∈ S, 16000 < p) →
    (∀ p ∈ S, ∀ d : ℕ, d ∣ p^2+p+1 → d%8=1 ∨ d%8=7) →
    ∑ p ∈ S, 1 / ((p:ℚ) - 1) ≤ 29/100

theorem tail187 (S : Finset ℕ) (large : ∀ p ∈ S, 16000 < p)
    (h : ∑ p ∈ S, 1 / ((p:ℚ) - 1) ≤ 29/100) :
    ∏ p ∈ S, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) ≤ 134/100 := by
  let d (p : ℕ) := 1 / ((p:ℚ)-1)
  have pos (p : ℕ) (hp : p ∈ S) : (1:ℚ) < p := by
    exact_mod_cast (show 1 < p by have := large p hp; omega)
  have nonneg (p : ℕ) (hp : p ∈ S) : 0 ≤ d p := by
    unfold d
    exact div_nonneg zero_le_one (sub_nonneg.mpr (pos p hp).le)
  have factor (p : ℕ) (hp : p ∈ S) :
      1 + 1/(p:ℚ) + 1/(p:ℚ)^2 ≤ (1 + d p / 32)^32 := by
    calc
      _ ≤ 1 + d p := by
        have h1 := pos p hp
        have h2 : (0:ℚ) < p := by linarith
        have h3 : 0 < (p:ℚ) - 1 := by linarith
        unfold d
        field_simp
        linarith
      _ ≤ _ := by
        have z := one_add_mul_le_pow (show -2 ≤ d p / 32 by linarith [nonneg p hp]) 32
        norm_num at z
        linarith
  have aux (T : Finset ℕ) (nn : ∀ p ∈ T, 0 ≤ d p) :
      (1 - (∑ p ∈ T, d p)/32) * (∏ p ∈ T, (1 + d p/32)) ≤ 1 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T fresh ih =>
      have dp := nn p (mem_insert_self _ _)
      have good (q : ℕ) (hq : q ∈ T) := nn q (mem_insert_of_mem hq)
      have ds : 0 ≤ ∑ q ∈ T, d q := sum_nonneg good
      have prod : 0 ≤ ∏ q ∈ T, (1 + d q / 32) :=
        prod_nonneg fun q hq => by linarith [good q hq]
      rw [sum_insert fresh,prod_insert fresh,← mul_assoc]
      apply le_trans _ (ih good)
      apply mul_le_mul_of_nonneg_right _ prod
      nlinarith [mul_nonneg dp ds,sq_nonneg (d p)]
  have nonnegP : 0 ≤ ∏ p ∈ S, (1 + d p/32) :=
    prod_nonneg fun p hp => by linarith [nonneg p hp]
  have bound : (∏ p ∈ S, (1 + d p/32)) ≤ 3200/3171 := by
    have low : (3171:ℚ)/3200 ≤ 1 - (∑ p ∈ S, d p)/32 := by
      change ∑ p ∈ S, d p ≤ 29/100 at h
      linarith
    linarith only [mul_le_mul_of_nonneg_right low nonnegP,aux S nonneg]
  calc
    _ ≤ ∏ p ∈ S, (1 + d p/32)^32 := prod_le_prod (fun p _ => by positivity) factor
    _ = (∏ p ∈ S, (1 + d p/32))^32 := Finset.prod_pow _ _ _
    _ ≤ (3200/3171:ℚ)^32 := pow_le_pow_left₀ nonnegP bound _
    _ ≤ _ := by norm_num

theorem local187 (b : ℕ) (hb : Squarefree b) (hs : σ 1 (b^2)+1 = 2*b^2)
    (p : ℕ) (hp : p ∈ b.primeFactors) (d : ℕ) (hd : d ∣ p^2+p+1) :
    d%8=1 ∨ d%8=7 := by
  have full : d ∣ σ 1 (b^2) := by
    rw [sigma_square b hb]
    exact hd.trans (dvd_prod_of_mem _ hp)
  have odd : Odd (σ 1 (b^2)) := Nat.odd_iff.mpr (by omega)
  apply divisor_eight (x := b) (odd.of_dvd_nat full)
  rw [← hs]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr full).add_right 1

theorem ratio187 (b : ℕ) (hb : Squarefree b) :
    ((σ 1 (b ^ 2) : ℕ) : ℚ) = (b : ℚ) ^ 2 * ∏ p ∈ b.primeFactors, (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) := by
  have hprod := congrArg (fun t : ℕ => (t : ℚ)) (Nat.prod_primeFactors_of_squarefree hb)
  rw [Nat.cast_prod] at hprod
  rw [sigma_square b hb, Nat.cast_prod]
  calc
    _ = ∏ p ∈ b.primeFactors, (p : ℚ) ^ 2 * (1 + 1/(p:ℚ) + 1/(p:ℚ)^2) := by
      apply prod_congr rfl
      intro p hp
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      push_cast
      field_simp
    _ = _ := by rw [prod_mul_distrib, prod_pow, hprod]

theorem obstruction187 (h₁ : H1) (b : ℕ) (hb : Squarefree b) (large : 20 ≤ b)
    (classes : ∀ p ∈ b.primeFactors, p%24=5 ∨ p%24=23) (hs : σ 1 (b^2)+1 = 2*b^2) :
    29/100 < ∑ p ∈ b.primeFactors.filter (fun p => 16000 < p), 1 / ((p:ℚ) - 1) := by
  let R (p : ℕ) := 1 + 1/(p:ℚ) + 1/(p:ℚ)^2
  let A := b.primeFactors.filter (fun p => p ≤ 16000)
  let B := b.primeFactors.filter (fun p => 16000 < p)
  have early : ∏ p ∈ A, R p ≤ 149/100 := by
    refine h₁ A (fun p hp => ?_) (fun _ hp => (mem_filter.mp hp).2) ?_
    · have h := (mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors h, classes p h⟩
    · exact fun p hp d _ => local187 b hb hs p (mem_filter.mp hp).1 d
  by_contra! h
  have late : ∏ p ∈ B, R p ≤ 134/100 :=
    tail187 B (fun _ hp => (mem_filter.mp hp).2) h
  have both : (∏ p ∈ b.primeFactors, R p) ≤ 9983/5000 := by
    have e : (∏ p ∈ A, R p) * (∏ p ∈ B, R p) = ∏ p ∈ b.primeFactors, R p := by
      simpa only [A, B, not_le] using
        prod_filter_mul_prod_filter_not b.primeFactors (fun p => p ≤ 16000) R
    rw [← e]
    exact (mul_le_mul early late (prod_nonneg fun p _ => by unfold R; positivity)
      (by norm_num)).trans (by norm_num)
  have eq : ((σ 1 (b^2) : ℕ) : ℚ)+1 = 2*(b:ℚ)^2 := by exact_mod_cast hs
  rw [ratio187 b hb] at eq
  have sq : (400:ℚ) ≤ (b:ℚ)^2 := by
    have y : (20:ℚ) ≤ b := by exact_mod_cast large
    nlinarith
  unfold R at both
  linarith only [sq, eq, mul_le_mul_of_nonneg_left both (sq_nonneg (b:ℚ))]

theorem exclude187 (h₁ : H1) (h₂ : H2) (b : ℕ) (hb : Squarefree b) (large : 20 ≤ b)
    (classes : ∀ p ∈ b.primeFactors, p%24=5 ∨ p%24=23) (hs : σ 1 (b^2)+1 = 2*b^2) :
    False := by
  apply (obstruction187 h₁ b hb large classes hs).not_ge
  refine h₂ _ (fun p hp => ?_) (fun _ hp => (mem_filter.mp hp).2) ?_
  · have h := (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors h, classes p h⟩
  · exact fun p hp => local187 b hb hs p (mem_filter.mp hp).1

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ b _ hb size _ _ classes hs
  have lb : 20 ≤ b := (show 20 ≤ 23 by decide).trans
    ((Nat.le_self_pow (by decide : 222 ≠ 0) 23).trans size)
  exact (exclude187 h₁ h₂ b hb lb classes hs).elim

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R1_H1_R1_H1_R1
