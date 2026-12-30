import OMAReductions.R_oeis_a242171_R1

-- Reduction oeis-a242171.R1.H1.R1 of step oeis-a242171.R1.H1
-- Credit: @winsid96
-- Source: https://oeis.org/A242171

/-!
An unconditional bound on the first Bell number divisible by p.
For every prime p ≥ 19, early_zero gives an index below p^⌊p/10⌋.
For large p the index is a sum of four p-powers. Generalized
Touchard turns its Bell number into an explicit polynomial in
the four exponents modulo p. The finite argument covers the rest.

Group the prime powers in B(n) by this bound. Include 2, 3 and 5
in the first group as they already occur by index 4. Removing
the first group preserves existence of a new prime (residual_iff).
H1 bounds the entire first group. H2 bounds divisors from the
second group whose primes have all occurred earlier. These size
bounds are open. They allow unrestricted multiplicities up to
the respective size limits.
-/

namespace OMA.R_oeis_a242171_R1_H1_R1

open Polynomial Finset

/-- Bound the part supported on the numerically excluded primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ d : ℕ, d ∣ Nat.bell n →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) →
    d^3 < (Nat.bell n)^2

/-- Bound the old part among all remaining prime powers. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ d : ℕ, d ∣ Nat.bell n →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ (p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) ∧
      ∃ k < n, p ∣ Nat.bell k) →
    d^3 ≤ Nat.bell n

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/proofs/oeis-a146107.lean#L14-L133 (via LTS Wiki)
-- Credit: @Stefano299. The next lemmas adapt the umbral proof of Bell periodicity.
lemma moment_exists (p : ℕ) :
    ∃ L : (ZMod p)[X] →ₗ[ZMod p] ZMod p, ∀ n, L (X ^ n) = (Nat.bell n : ZMod p) := by
  let L : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
    Polynomial.lsum fun n => (Nat.bell n : ZMod p) • LinearMap.id
  refine ⟨L, fun n => ?_⟩
  have h : L (C 1 * X ^ n) = (Nat.bell n : ZMod p) * 1 := by
    rw [C_mul_X_pow_eq_monomial]
    simp [L, Polynomial.sum_monomial_index]
  simpa using h

lemma bell_succ_sum (n : ℕ) :
    Nat.bell (n + 1) = ∑ m ∈ range (n + 1), n.choose m * Nat.bell m := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, Nat.choose_symm hj, Nat.sub_sub_self hj]

lemma L_X_mul (p : ℕ) (L : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (hL : ∀ n, L (X ^ n) = (Nat.bell n : ZMod p))
    (f : (ZMod p)[X]) : L (X * f) = L (f.comp (X + 1)) := by
  have L_C_mul_X_pow (n : ℕ) (c : ZMod p) :
      L (C c * X ^ n) = (Nat.bell n : ZMod p) * c := by
    rw [← smul_eq_C_mul, map_smul, hL, smul_eq_mul, mul_comm]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, add_comp, map_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', L_C_mul_X_pow, mul_comp, C_comp,
      X_pow_comp, add_pow, Finset.mul_sum, map_sum]
    have h : ∀ m ∈ range (n + 1), L (C c * (X ^ m * 1 ^ (n - m) * (n.choose m : (ZMod p)[X])))
        = (Nat.bell m : ZMod p) * (c * n.choose m) := by
      intro m _
      rw [one_pow, mul_one, ← C_eq_natCast, show C c * (X ^ m * C (n.choose m : ZMod p))
        = C (c * n.choose m) * X ^ m by rw [C_mul]; ring, L_C_mul_X_pow]
    rw [Finset.sum_congr rfl h, bell_succ_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring

lemma L_prod (p k : ℕ) (L : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (hL : ∀ n, L (X ^ n) = (Nat.bell n : ZMod p))
    : ∀ g : (ZMod p)[X],
    L ((∏ j ∈ range k, (X - C (j : ZMod p))) * g) = L (g.comp (X + C (k : ZMod p))) := by
  induction k with
  | zero => intro g; simp
  | succ k ih =>
    intro g
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, C_0, sub_zero]
    rw [mul_comm _ X, mul_assoc, L_X_mul p L hL, mul_comp, Polynomial.prod_comp]
    have h : ∀ j ∈ range k, (X - C ((j + 1 : ℕ) : ZMod p)).comp (X + 1) = X - C (j : ZMod p) := by
      intro j _
      simp only [sub_comp, X_comp, C_comp]
      push_cast
      simp only [map_add, map_one]
      ring
    rw [Finset.prod_congr rfl h, ih, comp_assoc]
    congr 2
    simp only [add_comp, X_comp, one_comp]
    push_cast
    simp only [map_add, map_one]
    ring

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f8133a52ae1264e0ca207f7615249a788915640f/proofs/oeis-a146107.lean#L14-L133 (via LTS Wiki)
-- Credit: @Stefano299. The next lemmas adapt the umbral proof of Bell periodicity.
lemma prod_range_eq_univ (p : ℕ) [NeZero p] {R : Type*} [CommMonoid R] (f : ZMod p → R) :
    ∏ j ∈ range p, f (j : ZMod p) = ∏ x : ZMod p, f x := by
  refine Finset.prod_nbij' (fun j => (j : ZMod p)) (fun x => x.val) (by simp) ?_ ?_ ?_ (by simp)
  · intro x _; simpa using ZMod.val_lt x
  · intro j hj; simpa using ZMod.val_cast_of_lt (Finset.mem_range.mp hj)
  · intro x _; simp

lemma prod_univ_X_sub_C (p : ℕ) [Fact p.Prime] :
    ∏ x : ZMod p, (X - C x) = (X ^ p - X : (ZMod p)[X]) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hroots := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroots
  have hmon : (X ^ p - X : (ZMod p)[X]).Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]; exact_mod_cast hp
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    (by rw [hroots, hdeg]; simp)
  rw [hroots] at this
  exact this

lemma prod_sub (p : ℕ) [Fact p.Prime] :
    ∏ j ∈ range p, (X - C (j : ZMod p)) = (X ^ p - X : (ZMod p)[X]) := by
  rw [prod_range_eq_univ p (fun x => X - C x), prod_univ_X_sub_C]

lemma vanish (p : ℕ) [Fact p.Prime] (L : (ZMod p)[X] →ₗ[ZMod p] ZMod p)
    (hL : ∀ n, L (X ^ n) = (Nat.bell n : ZMod p))
    (g : (ZMod p)[X]) : L ((X^p-X-1)*g) = 0 := by
  have h := L_prod p p L hL g
  rw [prod_sub, ZMod.natCast_self, C_0, add_zero, comp_X] at h
  rw [sub_mul, map_sub, h, one_mul, sub_self]

lemma frobenius_shift (p a : ℕ) [Fact p.Prime] :
    (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ (p ^ a) - X - C (a : ZMod p) := by
  set I := Ideal.span {(X ^ p - X - 1 : (ZMod p)[X])}
  let π := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have hx : π X ^ p = π X + 1 := by
    have h0 : π (X ^ p - X - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [map_sub, map_sub, map_pow, map_one] at h0
    linear_combination h0
  have hfrob : ∀ c : ZMod p, (π X + π (C c)) ^ p = π X ^ p + π (C c) := by
    intro c
    rw [← map_add, ← map_pow, ← ZMod.expand_card]
    simp
  have hpow : ∀ j : ℕ, π X ^ (p ^ j) = π X + π (C (j : ZMod p)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, hfrob, hx]
      push_cast
      simp only [map_add, map_one]
      ring
  change π (X ^ (p ^ a) - X - C (a : ZMod p)) = 0
  rw [map_sub,map_sub,map_pow,hpow]
  ring

end

section

/-- Generalized Touchard congruence, with arbitrary exponent a. -/
lemma bell_shift (p : ℕ) [Fact p.Prime] (a n : ℕ) :
    (Nat.bell (p^a+n) : ZMod p) =
      Nat.bell (n+1) + (a : ZMod p) * Nat.bell n := by
  obtain ⟨L,hL⟩ := moment_exists p
  obtain ⟨g,hg⟩ := frobenius_shift p a
  have h : L ((X ^ (p ^ a) - X - C (a : ZMod p))*X^n) = 0 := by
    rw [hg, mul_assoc]
    exact vanish p L hL _
  rw [sub_mul, sub_mul, ← pow_add, ← pow_succ', ← smul_eq_C_mul, map_sub, map_sub,
    map_smul, smul_eq_mul, hL, hL, hL] at h
  linear_combination h

lemma initial_bell :
    Nat.bell 2 = 2 ∧ Nat.bell 3 = 5 ∧ Nat.bell 4 = 15 := by
  have b : Nat.bell 2 = 2 := by
    rw [bell_succ_sum 1]
    norm_num [sum_range_succ]
  have c : Nat.bell 3 = 5 := by
    rw [bell_succ_sum 2]
    norm_num [sum_range_succ,b, Nat.choose]
  refine ⟨b,c,?_⟩
  rw [bell_succ_sum 3]
  norm_num [sum_range_succ,b,c,Nat.choose]

lemma four_digits (p : ℕ) [Fact p.Prime] (a b c d : ℕ) :
    (Nat.bell (p^a+(p^b+(p^c+(p^d+0)))) : ZMod p) =
      15 + 5*((a : ZMod p)+b+c+d) +
      2*((a : ZMod p)*b+a*c+a*d+b*c+b*d+c*d) +
      ((a : ZMod p)*b*c+a*b*d+a*c*d+b*c*d) + (a : ZMod p)*b*c*d := by
  obtain ⟨b2,b3,b4⟩ := initial_bell
  simp only [bell_shift, Nat.add_assoc, Nat.reduceAdd, Nat.bell_zero, Nat.bell_one, b2,b3,b4]
  push_cast
  ring

end

section

/-- A four-digit certificate for an early zero. The identity is checked
over the naturals, before passing to the residue field. -/
lemma digit_witness (p : ℕ) [Fact p.Prime] (a b c d e : ℕ)
    (hp : 19 ≤ p)
    (hs : a < p/10 ∧ b < p/10 ∧ c < p/10 ∧ d < p/10)
    (he : 15 + 5*(a+b+c+d) + 2*(a*b+a*c+a*d+b*c+b*d+c*d) +
      (a*b*c+a*b*d+a*c*d+b*c*d) + a*b*c*d = p*e) :
    ∃ n : ℕ, n < p^(p/10) ∧ p ∣ Nat.bell n := by
  refine ⟨p^a+(p^b+(p^c+(p^d+0))),?_,?_⟩
  · let t := p/10-1
    have hm (i : ℕ) (hi : i < p/10) : p^i ≤ p^t :=
      Nat.pow_le_pow_right (by omega) (by dsimp [t]; omega)
    have ht : p^(p/10) = p^t*p := by
      rw [← pow_succ, show t+1 = p/10 by dsimp [t]; omega]
    have hlt := Nat.mul_lt_mul_of_pos_left (show 4 < p by omega)
      (show 0 < p^t from Nat.pow_pos (by omega))
    have ha := hm a hs.1
    have hb := hm b hs.2.1
    have hc := hm c hs.2.2.1
    have hd := hm d hs.2.2.2
    omega
  · rw [← ZMod.natCast_eq_zero_iff, four_digits]
    have h := congrArg (fun x : ℕ => (x : ZMod p)) he
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    exact h

lemma large_digits (p : ℕ) [Fact p.Prime] (h : 19 ≤ p)
    (he : (p%10 = 1 ∧ 130 ≤ p) ∨ (p%10 = 3 ∧ 60 ≤ p) ∨
      p%10 = 7 ∨ (p%10 = 9 ∧ 320 ≤ p)) :
    ∃ n : ℕ, n < p^(p/10) ∧ p ∣ Nat.bell n := by
  rcases he with h1|h3|h7|h9
  · exact digit_witness p (p/10-2) 1 1 12 7 h (by omega) (by omega)
  · exact digit_witness p (p/10-2) 0 5 5 5 h (by omega) (by omega)
  · exact digit_witness p (p/10-2) 0 1 1 1 h (by omega) (by omega)
  · exact digit_witness p (p/10-1) 1 2 31 23 h (by omega) (by omega)

end

section

lemma few_digits (p : ℕ)
    (h : p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 53) :
    ∃ n : ℕ, n < p^(p/10) ∧ p ∣ Nat.bell n := by
  obtain ⟨b2,b3,b4⟩ := initial_bell
  have b5 : Nat.bell 5 = 52 := by
    rw [bell_succ_sum 4]
    norm_num [sum_range_succ, b2,b3,b4,Nat.choose]
  have b6 : Nat.bell 6 = 203 := by
    rw [bell_succ_sum 5]
    norm_num [sum_range_succ, b2,b3,b4,b5,Nat.choose]
  rcases h with rfl|rfl|rfl|rfl|rfl
  · refine ⟨9, by decide, ?_⟩
    have b7 : Nat.bell 7 = 877 := by
      rw [bell_succ_sum 6]
      norm_num [sum_range_succ, b2,b3,b4,b5,b6,Nat.choose]
    have b8 : Nat.bell 8 = 4140 := by
      rw [bell_succ_sum 7]
      norm_num [sum_range_succ, b2,b3,b4,b5,b6,b7,Nat.choose]
    have b9 : Nat.bell 9 = 21147 := by
      rw [bell_succ_sum 8]
      norm_num [sum_range_succ, b2,b3,b4,b5,b6,b7,b8,Nat.choose]
    rw [b9]
    decide
  · letI : Fact (Nat.Prime 23) := ⟨by decide⟩
    refine ⟨23^1+(23^1+4), by decide, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [bell_shift, Nat.add_assoc, Nat.reduceAdd, b4,b5,b6]
    decide
  · letI : Fact (Nat.Prime 29) := ⟨by decide⟩
    refine ⟨29^1+(29^1+3), by decide, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [bell_shift, Nat.add_assoc, Nat.reduceAdd, b3,b4,b5]
    decide
  · letI : Fact (Nat.Prime 31) := ⟨by decide⟩
    refine ⟨31^2+(31^2+(31^2+(31^2+1))), by decide, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [bell_shift, Nat.add_assoc, Nat.reduceAdd, Nat.bell_one, b2,b3,b4,b5]
    decide
  · letI : Fact (Nat.Prime 53) := ⟨by decide⟩
    refine ⟨53^1+(53^1+(53^2+(53^2+(53^4+0)))), by decide, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [bell_shift, Nat.add_assoc, Nat.reduceAdd, Nat.bell_zero, Nat.bell_one, b2,b3,b4,b5]
    decide

end

section

/-- A Bell number divisible by p occurs strictly before p^(p/10)
for every prime p at least 19. Division in the exponent is integral. -/
lemma early_zero (p : ℕ) (hp : p.Prime) (h : 19 ≤ p) :
    ∃ n : ℕ, n < p^(p/10) ∧ p ∣ Nat.bell n := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hbig : (p%10 = 1 ∧ 130 ≤ p) ∨ (p%10 = 3 ∧ 60 ≤ p) ∨
      p%10 = 7 ∨ (p%10 = 9 ∧ 320 ≤ p)
  · exact large_digits p h hbig
  have h2 : ¬ 2 ∣ p := fun hd => by have := (Nat.dvd_prime hp).mp hd; omega
  have h5 : ¬ 5 ∣ p := fun hd => by have := (Nat.dvd_prime hp).mp hd; omega
  have hlt : p < 320 := by
    by_contra! hge
    have e : p = 10*(p/10)+p%10 := by omega
    have ht : p%10 < 10 := by omega
    have hmod : p%10 = 1 ∨ p%10 = 3 ∨ p%10 = 7 ∨ p%10 = 9 := by
      generalize hq : p%10 = t at e ht ⊢
      interval_cases t <;> omega
    omega
  have small : ∀ j : Fin 320, let i := j.val
      19 ≤ i → ¬ ((i%10 = 1 ∧ 130 ≤ i) ∨ (i%10 = 3 ∧ 60 ≤ i) ∨
        i%10 = 7 ∨ (i%10 = 9 ∧ 320 ≤ i)) →
      i.Prime → (i = 19 ∨ i = 23 ∨ i = 29 ∨ i = 31 ∨ i = 53) ∨
        i = 41 ∨ i = 43 ∨ i = 59 ∨ i = 61 ∨ i = 71 ∨ i = 79 ∨
        i = 89 ∨ i = 101 ∨ i = 109 ∨ i = 139 ∨ i = 149 ∨ i = 179 ∨
        i = 199 ∨ i = 229 ∨ i = 239 ∨ i = 269 := by
    decide +kernel
  have hx := small ⟨p,hlt⟩ h hbig hp
  change (p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 53) ∨
        p = 41 ∨ p = 43 ∨ p = 59 ∨ p = 61 ∨ p = 71 ∨ p = 79 ∨
        p = 89 ∨ p = 101 ∨ p = 109 ∨ p = 139 ∨ p = 149 ∨ p = 179 ∨
        p = 199 ∨ p = 229 ∨ p = 239 ∨ p = 269 at hx
  rcases hx with hf|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact few_digits p hf
  · exact digit_witness 41 0 0 1 3 1 h (by decide) (by decide)
  · exact digit_witness 43 0 0 2 2 1 h (by decide) (by decide)
  · exact digit_witness 59 2 3 3 3 5 h (by decide) (by decide)
  · exact digit_witness 61 0 0 2 4 1 h (by decide) (by decide)
  · exact digit_witness 71 1 3 5 5 6 h (by decide) (by decide)
  · exact digit_witness 79 0 0 2 6 1 h (by decide) (by decide)
  · exact digit_witness 89 0 1 3 3 1 h (by decide) (by decide)
  · exact digit_witness 101 0 0 7 8 2 h (by decide) (by decide)
  · exact digit_witness 109 1 1 6 6 3 h (by decide) (by decide)
  · exact digit_witness 139 0 0 4 8 1 h (by decide) (by decide)
  · exact digit_witness 149 0 2 5 13 3 h (by decide) (by decide)
  · exact digit_witness 179 0 1 11 11 3 h (by decide) (by decide)
  · exact digit_witness 199 0 0 12 18 3 h (by decide) (by decide)
  · exact digit_witness 229 0 0 16 16 3 h (by decide) (by decide)
  · exact digit_witness 239 0 0 3 19 1 h (by decide) (by decide)
  · exact digit_witness 269 0 0 4 18 1 h (by decide) (by decide)

end

section

/-- Split a positive integer into two factors, keeping every power of
each prime on its prescribed side. -/
lemma partition_factors (S : ℕ → Prop) (m : ℕ) (hm : m ≠ 0) :
    ∃ a b : ℕ, m = a*b ∧ (∀ p : ℕ, p.Prime → p ∣ a → S p) ∧
      (∀ p : ℕ, p.Prime → p ∣ b → ¬ S p) := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one =>
    exact ⟨1,1,rfl,fun p hp hd => False.elim (hp.not_dvd_one hd),
      fun p hp hd => False.elim (hp.not_dvd_one hd)⟩
  | prime_mul p m hp ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := ih (by intro h; rw [h,mul_zero] at hm; contradiction)
    by_cases hs : S p
    · refine ⟨p*a,b,(mul_assoc _ _ _).symm,?_,hb⟩
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h|h
      · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
      · exact ha q hq h
    · refine ⟨a,p*b,mul_left_comm _ _ _,ha,?_⟩
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h|h
      · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
      · exact hb q hq h

lemma bell_positive (n : ℕ) : 0 < Nat.bell n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [bell_succ_sum]
    have h := Finset.single_le_sum (f := fun i => n.choose i * Nat.bell i)
      (s := range (n+1)) (fun _ _ => Nat.zero_le _) (show 0 ∈ range (n+1) by simp)
    simp only [Nat.choose_zero_right, Nat.bell_zero, one_mul] at h
    exact h

end

section

/-- Every prime removed by the numerical test has already occurred. -/
lemma earlier {n p : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (hs : p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) :
    ∃ k < n, p ∣ Nat.bell k := by
  rcases hs with h|⟨h,hle⟩
  · obtain ⟨e₂,e₃,e₄⟩ := initial_bell
    have hv : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h2 := hp.two_le
      have h4 : p ≠ 4 := by intro he; subst p; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    rcases hv with rfl|rfl|rfl
    · exact ⟨2,by omega,by rw [e₂]⟩
    · exact ⟨4,by omega,by rw [e₄]; decide⟩
    · exact ⟨3,by omega,by rw [e₃]⟩
  · obtain ⟨k,hk,hd⟩ := early_zero p hp h
    exact ⟨k,hk.trans_le hle,hd⟩

/-- The second factor retains precisely the possible new divisors. -/
lemma residual_iff {n a b : ℕ} (hn : 8 ≤ n) (he : Nat.bell n = a*b)
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) :
    (∃ p : ℕ, p.Prime ∧ p ∣ Nat.bell n ∧ ∀ k < n, ¬ p ∣ Nat.bell k) ↔
    (∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ∀ k < n, ¬ p ∣ Nat.bell k) := by
  constructor
  · rintro ⟨p,hp,hd,hf⟩
    rw [he] at hd
    refine ⟨p,hp, (hp.dvd_mul.mp hd).resolve_left ?_,hf⟩
    intro hpa
    obtain ⟨k,hk,hkp⟩ := earlier hn hp (ha p hp hpa)
    exact hf k hk hkp
  · rintro ⟨p,hp,hd,hf⟩
    exact ⟨p,hp,by rw [he]; exact dvd_mul_of_dvd_right hd _,hf⟩

lemma from_bounds
    (h₁ : ∀ n : ℕ, 8 ≤ n → ∀ d : ℕ, d ∣ Nat.bell n →
    (∀ p : ℕ, p.Prime → p ∣ d → p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) →
    d^3 < (Nat.bell n)^2)
    (h₂ : ∀ n : ℕ, 8 ≤ n → ∀ d : ℕ, d ∣ Nat.bell n →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬ (p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) ∧
      ∃ k < n, p ∣ Nat.bell k) →
    d^3 ≤ Nat.bell n) (n : ℕ) (hn : 8 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.bell n ∧ ∀ k < n, ¬ p ∣ Nat.bell k := by
  have hnpos := bell_positive n
  obtain ⟨a,b,he,ha,hb⟩ := partition_factors
    (fun p => p ≤ 5 ∨ (19 ≤ p ∧ p^(p/10) ≤ n)) (Nat.bell n) hnpos.ne'
  apply (residual_iff hn he ha).mpr
  by_contra! hall
  have hlt := h₁ n hn a ⟨b,he⟩ ha
  have hle := h₂ n hn b ⟨a,he.trans (mul_comm _ _)⟩
    (fun p hp hd => ⟨hb p hp hd, hall p hp hd⟩)
  have hbpos : 0 < b := by
    by_contra! h
    rw [he,show b = 0 by omega,mul_zero] at hnpos
    omega
  have bad : (Nat.bell n)^3 < (Nat.bell n)^3 := calc
    (Nat.bell n)^3 = a^3*b^3 := by rw [he,mul_pow]
    _ < (Nat.bell n)^2*b^3 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hbpos)
    _ ≤ (Nat.bell n)^2*Nat.bell n := Nat.mul_le_mul_left _ hle
    _ = (Nat.bell n)^3 := by ring
  exact (lt_irrefl _ bad)

end

lemma same_bell (n : ℕ) : OMA.S_oeis_a242171.bell n = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [OMA.S_oeis_a242171.bell, Nat.bell_zero]
    | succ n =>
      rw [OMA.S_oeis_a242171.bell, bell_succ_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i.val i.isLt]

theorem main : H1 → H2 → OMA.R_oeis_a242171_R1.H1 := by
  intro h₁ h₂ n hn
  simp only [same_bell]
  exact from_bounds h₁ h₂ n hn

end OMA.R_oeis_a242171_R1_H1_R1
