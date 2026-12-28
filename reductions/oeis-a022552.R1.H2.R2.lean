import OMAReductions.R_oeis_a022552_R1
import Mathlib

-- Reduction oeis-a022552.R1.H2.R2
-- Credit: @kumagi
-- Source: https://oeis.org/A022552

/-!
# Two character sum estimates for the shifted cube problem

For both shifts remove the powers of two from the residual n − z³ − e.
Keep odd parts m congruent to 1 modulo 4. Sum χ₄ over the smaller
members d of strict divisor pairs of m. The short range ends at d³ ≤ m.
Write L for its signed sum and M for the rest, over all the residuals.

The two open estimates are L ≥ 0 and 8L + 9M > 0. The second gives
a small extra weight to the divisors near the square root. The weights
are chosen empirically. These are sufficient conditions, not an assertion
of equivalence. The strict pairs omit the diagonal because a square odd
part gives a representation immediately.

If there is no representation, multiplicativity and the geometric series
at a bad prime annihilate the full divisor sum for each retained m.
The complementary divisors have equal character, hence L + M = 0.
-/

namespace OMA.R_oeis_a022552_R1_H2_R2

/-- Nonnegativity of the short divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 500 < n →
    0 ≤ ∑ z ∈ Finset.range (n+1), ∑ e ∈ ({0, 2} : Finset ℕ),
      let t := n - (z ^ 3 + e)
      let m := t / 2 ^ t.factorization 2
      if m % 4 = 1 then
        ∑ p ∈ m.divisorsAntidiagonal,
          if p.1 < p.2 ∧ p.1 ^ 3 ≤ m then ZMod.χ₄ p.1 else 0
      else 0

/-- Positivity with an extra unit of weight on the middle range. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 < n →
    0 < ∑ z ∈ Finset.range (n+1), ∑ e ∈ ({0, 2} : Finset ℕ),
      let t := n - (z ^ 3 + e)
      let m := t / 2 ^ t.factorization 2
      if m % 4 = 1 then
        ∑ p ∈ m.divisorsAntidiagonal,
          if p.1 < p.2 then (if p.1 ^ 3 ≤ m then 8 else 9) * ZMod.χ₄ p.1 else 0
      else 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/282fc59fa8d39ec56651e20d999d8c65147d030c/proofs/oeis-a057655.R1.H1.lean#L39-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a282058.R2.H1.R1.H2.R2.lean#L68-L75 (via LTS Wiki)
private lemma divSumChi4_mul {m n : ℕ} (hmn : Nat.Coprime m n) :
    (∑ d ∈ (m*n).divisors, ZMod.χ₄ d) = (∑ d ∈ m.divisors, ZMod.χ₄ d) * (∑ d ∈ n.divisors, ZMod.χ₄ d) := by
  rw [hmn.divisors_mul, Finset.sum_map]
  change ∑ p ∈ (m.divisors ×ˢ n.divisors).attach, ZMod.χ₄ ((↑(p.1.1 * p.1.2) : ZMod 4)) = _
  rw [Finset.sum_attach (s := m.divisors ×ˢ n.divisors) (f := fun p => ZMod.χ₄ (↑(p.1 * p.2) : ZMod 4)),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Nat.cast_mul, map_mul]

lemma vanish {m : ℕ} (hm : m ≠ 0) (h : ¬ ∃ x y : ℕ, m = x^2 + y^2) :
    (∑ d ∈ m.divisors, ZMod.χ₄ d) = 0 := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨q, hq, hq4, hodd⟩ := h
  have hp := Nat.prime_of_mem_primeFactors hq
  have hχ : ZMod.χ₄ q = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  have heven : Even (m.factorization q + 1) := by
    rw [Nat.factorization_def m hp]
    exact (Nat.even_add_one.mpr hodd)
  have hz : (∑ d ∈ (q ^ m.factorization q).divisors, ZMod.χ₄ d) = 0 := by
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [Nat.cast_pow, map_pow, hχ]
    have hg := geom_sum_mul (-1 : ℤ) (m.factorization q + 1)
    rw [heven.neg_one_pow] at hg
    linarith
  have hc := (Nat.coprime_ordCompl hp hm).pow_left (m.factorization q)
  have hd := divSumChi4_mul hc
  rw [Nat.ordProj_mul_ordCompl_eq_self, hz, zero_mul] at hd
  exact hd

lemma equal_chars {a b m : ℕ} (h : a*b = m) (hm : m % 4 = 1) :
    ZMod.χ₄ a = ZMod.χ₄ b := by
  have h1 : ZMod.χ₄ m = 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega
  rw [← h, Nat.cast_mul, map_mul] at h1
  rw [ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄_nat_eq_if_mod_four] at h1 ⊢
  split_ifs at * <;> norm_num at *

lemma lower_half {m : ℕ} (h1 : m % 4 = 1) (h : ¬ ∃ x y : ℕ, m = x^2 + y^2) :
    (∑ p ∈ m.divisorsAntidiagonal, if p.1 < p.2 then ZMod.χ₄ p.1 else 0) = 0 := by
  let f := fun a b : ℕ => if a < b then ZMod.χ₄ a else 0
  have flip : (∑ p ∈ m.divisorsAntidiagonal, f p.2 p.1) =
      ∑ p ∈ m.divisorsAntidiagonal, f p.1 p.2 := by
    rw [Nat.sum_divisorsAntidiagonal (fun a b => f b a),
        Nat.sum_divisorsAntidiagonal' f]
  have hz : (∑ p ∈ m.divisorsAntidiagonal, ZMod.χ₄ p.1) = 0 := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => ZMod.χ₄ a)]
    exact vanish (by omega) h
  have pair : (∑ p ∈ m.divisorsAntidiagonal, f p.1 p.2) +
      (∑ p ∈ m.divisorsAntidiagonal, f p.2 p.1) = 0 := by
    rw [← Finset.sum_add_distrib, ← hz]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    have he : a*b = m := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hn : a ≠ b := by
      intro eq
      exact h ⟨a,0,by rw [← he, ← eq];ring⟩
    change f a b + f b a = ZMod.χ₄ a
    rcases lt_or_gt_of_ne hn with hab|hab
    · simp [f,hab,not_lt.mpr hab.le]
    · simp [f,hab,not_lt.mpr hab.le,equal_chars he h1]
  rw [flip] at pair
  change (∑ p ∈ m.divisorsAntidiagonal, f p.1 p.2) = 0
  linarith


lemma two_power (k : ℕ) : ∃ x y : ℕ, 2^k = x^2 + y^2 := by
  induction k with
  | zero => exact ⟨1,0,by decide⟩
  | succ k ih =>
    obtain ⟨x,y,h⟩ := ih
    rw [pow_succ]
    exact Nat.sq_add_sq_mul h (show 2 = (1:ℕ)^2 + 1^2 by decide)

lemma recover {n z e : ℕ} (he : e = 0 ∨ e = 2)
    (t : ℕ) (ht : t = n - (z^3 + e))
    (m : ℕ) (hm : m = t / 2 ^ t.factorization 2) (h1 : m % 4 = 1)
    (h : ∃ x y : ℕ, m = x^2 + y^2) :
    ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2 := by
  have hpos : t ≠ 0 := by
    intro h0
    simp [hm,h0] at h1
  obtain ⟨a,b,hp⟩ := two_power (t.factorization 2)
  obtain ⟨u,v,hv⟩ := h
  obtain ⟨x,y,hxy⟩ := Nat.sq_add_sq_mul hp hv
  rw [hm, Nat.ordProj_mul_ordCompl_eq_self] at hxy
  exact ⟨x,y,z,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a022552_R1.H2 := by
  intro short weighted n hn
  by_contra hno
  have hpos := add_pos_of_nonneg_of_pos (short n hn) (weighted n hn)
  apply (ne_of_gt hpos)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro z _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  dsimp only
  let t := n - (z ^ 3 + e)
  let m := t / 2 ^ t.factorization 2
  by_cases h1 : m % 4 = 1
  · rw [if_pos h1, if_pos h1, ← Finset.sum_add_distrib]
    have hbad : ¬ ∃ x y : ℕ, m = x^2 + y^2 :=
      fun h => hno (recover he t rfl m rfl h1 h)
    calc
      _ = 9 * (∑ p ∈ m.divisorsAntidiagonal,
          if p.1 < p.2 then ZMod.χ₄ p.1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        change (if p.1 < p.2 ∧ p.1 ^ 3 ≤ m then ZMod.χ₄ p.1 else 0) +
            (if p.1 < p.2 then (if p.1 ^ 3 ≤ m then 8 else 9) * ZMod.χ₄ p.1 else 0) = _
        by_cases hp : p.1 < p.2
        · by_cases hc : p.1 ^ 3 ≤ m
          · simp only [hp,hc,and_self,ite_true]; ring
          · simp only [hp,hc,and_false,ite_true,ite_false,zero_add]
        · simp only [hp, false_and, ite_false, mul_zero, add_zero]
      _ = 0 := by rw [lower_half h1 hbad, mul_zero]
  · rw [if_neg h1, if_neg h1, add_zero]

end OMA.R_oeis_a022552_R1_H2_R2
