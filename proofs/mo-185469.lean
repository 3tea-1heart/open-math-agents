import OMAStatements.S_mo_185469

/-!
# Will Jagy's Lucas exceptions for a binary quadratic form plus a cubic

Source: https://mathoverflow.net/questions/185469
Formal statement by @max-otc. The reduction to the remaining representation
case is by @UlteriorAI, https://github.com/lefttosolve2/open-math-agents/pull/121565.
The prime condition was also isolated in @kumagi's reduction, PR 380457.
Siddharth Iyer, https://arxiv.org/abs/2510.25492, inspired the determinant
construction for a different form. We impose the prime divisor before taking
the cubic norm, and switch a conjugate to obtain the required form.

The Number Rosette method organizes the proof via modular orbits.
Each root of r²-r+4 has an oriented lift. Directions add modulo three, and
pairing the two directions makes their real weight multiplicative. The
Frobenius orbit of a cubic with nonsquare discriminant must have a fixed
point. Cancellation in complete blocks of 30 along the quadratic lattice
proves there are arbitrarily large primes with the two required properties.
The proof uses no unproved distribution estimate.
-/

/-!
Credit: The reduction and the exceptional direction below use the prior
proofs of @UlteriorAI and @xor2k. The reduction's final type is expanded.
The H1 theorem is renamed so the final theorem can use the required name.
The new representation argument follows the two credited sections.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0dcfb34060074b212e4aab8e7bdd03d4a2954dd/reductions/mo-185469.R1.lean
-- Credit: @UlteriorAI, PR 121565.
/-!
# A fixed cubic obstruction for Jagy's Lucas exceptions

Will Jagy identified the discriminant and the exceptional indices in the
[original question](https://mathoverflow.net/questions/185469). Kevin Buzzard
and Hendrik Lenstra used inert primes for a related form of discriminant −23
in their [MathOverflow argument](https://mathoverflow.net/questions/12486).
Here an explicit change of generator transfers roots even at primes dividing
its index. A Pell descent handles the representation side on the same
discriminant square class. Formalization by @UlteriorAI.
-/

namespace OMA.R_mo_185469_R1

open OMA.S_mo_185469

/-- For a generator `t` satisfying `t^3+3*t=1`, the element
`a*t+b*(t^2+2)` has the indicated cubic norm. The determinant `d` of this
change of basis either vanishes, giving the root `a/b`, or can be inverted. -/
private theorem base_root {K : Type*} [Field K] {a b z : K}
    (hN : a ^ 2 - a * b - b ^ 2 = 1)
    (hz : z ^ 3 + 3 * z = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) :
    ∃ t : K, t ^ 3 + 3 * t = 1 := by
  let d := a ^ 3 + 3 * a * b ^ 2 - b ^ 3
  by_cases hd : d = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      have ha : a = 0 := by simpa [d] using hd
      simp [ha] at hN
    refine ⟨a / b, ?_⟩
    field_simp [hb]
    dsimp [d] at hd
    linear_combination hd
  · let u := -b
    let v := a ^ 2 + b ^ 2
    let c := -2 * b * (a ^ 2 - a * b - b ^ 2)
    let w := u * z ^ 2 + v * z + c
    let N := a ^ 2 - a * b - b ^ 2
    let M := a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3
    have hz' : z ^ 3 + 3 * N * z - M = 0 := by
      dsimp [N, M]
      rw [hN]
      linear_combination hz
    have identity : w ^ 3 + 3 * w * d ^ 2 - d ^ 3 = 0 := by
      let q := u ^ 3 * z ^ 3 + 3 * u ^ 2 * v * z ^ 2 +
        (3 * u ^ 2 * c + 3 * u * v ^ 2 - 3 * N * u ^ 3) * z +
        v ^ 3 + 6 * u * v * c - 9 * N * u ^ 2 * v + M * u ^ 3
      linear_combination (norm := (dsimp [q, w, d, u, v, c, N, M]; ring)) q * hz'
    refine ⟨w / d, ?_⟩
    field_simp [hd]
    linear_combination identity

/-- Simultaneous coordinates for the odd Lucas sequence and its third powers. -/
private theorem lucas_coordinates (n : ℕ) : ∃ a b : ℤ,
    a ^ 2 - a * b - b ^ 2 = 1 ∧ lucas (2 * n) = 2 * a - b ∧ lucas (2 * n + 1) = a + 2 * b ∧
    lucas (6 * n) = 2 * a ^ 3 - 3 * a ^ 2 * b + 9 * a * b ^ 2 - 4 * b ^ 3 ∧
    lucas (6 * n + 1) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by
  induction n with
  | zero => exact ⟨1, 0, by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨a, b, hn, h₂, h₃, h₆, h₇⟩ := ih
    refine ⟨2 * a + b, a + b, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hn
    all_goals
      simp only [Nat.mul_succ, lucas, h₂, h₃, h₆, h₇]
      ring

private theorem lucas_data (n : ℕ) :
    (∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      lucas (6 * n + 1) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) ∧
    (∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      lucas (6 * n + 5) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) ∧
    lucas (6 * n + 3) = lucas (2 * n + 1) ^ 3 + 3 * lucas (2 * n + 1) := by
  obtain ⟨a, b, hn, _, ht, h₆, h₇⟩ := lucas_coordinates n
  refine ⟨⟨a, b, hn, h₇⟩, ⟨-a, a + b, ?_, ?_⟩, ?_⟩
  · linear_combination hn
  · simp only [lucas, h₆, h₇]
    ring
  · simp only [lucas, h₆, h₇, ht]
    linear_combination 3 * (a + 2 * b) * hn

private theorem lucas_norm (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    ∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      m = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by
  rcases hm with rfl | rfl
  · exact (lucas_data n).1
  · exact (lucas_data n).2.1

/-- Over any field the two Lucas families have exactly the same root-existence
criterion as `T^3+3*T-1`. This includes the primes dividing the discriminant. -/
theorem lucas_cubic_root_iff (K : Type*) [Field K] (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    (∃ z : K, z ^ 3 + 3 * z = (m : K)) ↔ ∃ t : K, t ^ 3 + 3 * t = 1 := by
  obtain ⟨a, b, hN, hM⟩ := lucas_norm n m hm
  have h : (a : K) ^ 2 - a * b - b ^ 2 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hN
  rw [hM]
  push_cast
  constructor
  · rintro ⟨z, hz⟩
    exact base_root h hz
  · rintro ⟨t, ht⟩
    let A : K := a
    let B : K := b
    let w := A * t + B * (t ^ 2 + 2)
    refine ⟨w, ?_⟩
    let q := B ^ 3 * t ^ 3 + 3 * A * B ^ 2 * t ^ 2 + 3 * B * (A ^ 2 + B ^ 2) * t +
      A ^ 3 + 3 * A * B ^ 2 + B ^ 3
    linear_combination (norm := (dsimp [q, w, A, B]; ring)) q * ht - 3 * w * h

/-- Every positive solution of the negative Pell equation has an odd Lucas
coordinate. The neighboring Lucas value records the inverse descent step. -/
private theorem pell_descent (m y : ℤ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (eqn : m ^ 2 + 4 = 5 * y ^ 2) :
    ∃ j : ℕ, m = lucas (2 * j + 1) ∧ 2 * lucas (2 * j + 3) = 3 * m + 5 * y := by
  by_cases small : y ≤ 1
  · interval_cases y <;> norm_num at eqn
    · nlinarith [sq_nonneg m]
    · have h : m = 1 := by nlinarith [sq_nonneg (m - 1)]
      subst m
      exact ⟨0, by decide, by decide⟩
  have ysq : 4 ≤ y ^ 2 := by
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 2) (by omega : 2 ≤ y)]
  have lower : 5 * y ≤ 3 * m := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 3 * m) h]
  have upper : m ≤ 3 * y := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 3 * y) h]
  have strict : y < m := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hm h]
  have parity : m % 2 = y % 2 := by
    have h : m ^ 2 % 2 = y ^ 2 % 2 := by omega
    have square (k : ℤ) : k ^ 2 % 2 = k % 2 := by
      rw [sq, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one k with e | e <;> simp [e]
    simpa only [square] using h
  let v := (3 * m - 5 * y) / 2
  let u := (3 * y - m) / 2
  have hv : 2 * v = 3 * m - 5 * y := by dsimp [v]; omega
  have hu : 2 * u = 3 * y - m := by dsimp [u]; omega
  have reduced : v ^ 2 + 4 = 5 * u ^ 2 := by
    nlinarith [congrArg (fun z : ℤ => z ^ 2) hv, congrArg (fun z : ℤ => z ^ 2) hu]
  obtain ⟨j, hj, hj'⟩ := pell_descent v u (by omega) (by omega) reduced
  have step : lucas (2 * j + 5) = 3 * lucas (2 * j + 3) - lucas (2 * j + 1) := by
    simp only [lucas]
    ring
  refine ⟨j + 1, ?_, ?_⟩
  · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
    omega
  · rw [show 2 * (j + 1) + 3 = 2 * j + 5 by omega]
    omega
termination_by y.toNat
decreasing_by omega

/-- Every Pell target is either represented by the cubic alone or belongs to
one of the four signed exceptional families. -/
theorem pell_cubic_or_exception {m y : ℤ} (hy : m ^ 2 + 4 = 5 * y ^ 2) :
    (∃ z : ℤ, z ^ 3 + 3 * z = m) ∨ ∃ n : ℕ,
      m = lucas (6 * n + 1) ∨ m = -lucas (6 * n + 1) ∨
      m = lucas (6 * n + 5) ∨ m = -lucas (6 * n + 5) := by
  obtain ⟨j, hj, _⟩ := pell_descent |m| |y| (abs_nonneg _) (abs_nonneg _) (by simpa using hy)
  have sign : m = lucas (2 * j + 1) ∨ m = -lucas (2 * j + 1) := by
    rcases abs_choice m with h | h <;> omega
  let n := j / 3
  have cases : 2 * j + 1 = 6 * n + 1 ∨ 2 * j + 1 = 6 * n + 3 ∨
      2 * j + 1 = 6 * n + 5 := by dsimp [n]; omega
  rcases cases with h | h | h <;> rw [h] at sign
  · exact Or.inr ⟨n, sign.imp_right Or.inl⟩
  · left
    rw [(lucas_data n).2.2] at sign
    rcases sign with pos | neg
    · exact ⟨lucas (2 * n + 1), pos.symm⟩
    · exact ⟨-lucas (2 * n + 1), by rw [neg]; ring⟩
  · exact Or.inr ⟨n, Or.inr (Or.inr sign)⟩

/-- A primitively represented value coprime to 6 has a prime divisor at
which the single cubic `T^3+3*T-1` has no root. The index-three splitting
criterion of [Spearman and Williams](https://people.math.carleton.ca/~williams/papers/pdf/233.pdf)
applies to primes greater than 3 with `(-135/p)=1`. -/
def H1 : Prop :=
  ∀ x y : ℤ, x.gcd y = 1 → ¬ (3 : ℤ) ∣ x →
    ¬ (2 : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 → ∃ p : ℕ, p.Prime ∧
    (p : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 ∧ ∀ t : ZMod p, t ^ 3 + 3 * t ≠ 1

/-- Representation for irreducible cubics outside the discriminant square class. -/
def H2 : Prop :=
  ∀ m : ℤ, (¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2) →
    (∀ t : ℤ, t ^ 3 + 3 * t ≠ m) → ∃ x y z : ℤ, f x y z = m

/-- Removing the common coordinate factor and using the root obstruction at 2
extends the primitive odd case to all quadratic values coprime to 3. -/
theorem prime_obstruction (h : H1) (x y : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 ∧
      ∀ t : ZMod p, t ^ 3 + 3 * t ≠ 1 := by
  by_cases even : (2 : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2
  · exact ⟨2, by decide, even, by decide⟩
  have hx₀ : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  obtain ⟨u, v, primitive, hu, hv⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left y hx₀)
  have divides : (4 * u ^ 2 + 3 * u * v + 9 * v ^ 2) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 := by
    refine ⟨(x.gcd y : ℤ) ^ 2, ?_⟩
    calc
      _ = 4 * (u * x.gcd y) ^ 2 + 3 * (u * x.gcd y) * (v * x.gcd y) + 9 * (v * x.gcd y) ^ 2 :=
        congrArg₂ (fun i j : ℤ => 4 * i ^ 2 + 3 * i * j + 9 * j ^ 2) hu hv
      _ = _ := by ring
  have hu₃ : ¬ (3 : ℤ) ∣ u := fun h₃ => hx (h₃.trans ⟨_, hu⟩)
  obtain ⟨p, hp, hd, ht⟩ := h u v primitive hu₃ (fun h₂ => even (h₂.trans divides))
  exact ⟨p, hp, hd.trans divides, ht⟩

private theorem cubic_congruence {d : ℕ} {m z : ℤ} (h : (d : ℤ) ∣ z ^ 3 + 3 * z - m) :
    (z : ZMod d) ^ 3 + 3 * (z : ZMod d) = (m : ZMod d) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- When 3 divides the first quadratic coordinate, 9 divides the quadratic
value. The following implication covers all 729 triples of residues modulo 9. -/
private theorem obstruction_mod_nine : ∀ a b z : ZMod 9, a ^ 2 - a * b - b ^ 2 = 1 →
    z ^ 3 + 3 * z ≠ a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by decide

private theorem exclude_lucas (obstruction : H1) (x y z : ℤ) (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    f x y z ≠ m ∧ f x y z ≠ -m := by
  have exclude (s : ℤ)
      (div : (4 * x ^ 2 + 3 * x * y + 9 * y ^ 2) ∣ s ^ 3 + 3 * s - m) : False := by
    by_cases hx : (3 : ℤ) ∣ x
    · obtain ⟨a, b, hab, hM⟩ := lucas_norm n m hm
      obtain ⟨k, rfl⟩ := hx
      have hq : (9 : ℤ) ∣ 4 * (3 * k) ^ 2 + 3 * (3 * k) * y + 9 * y ^ 2 := by
        exact ⟨4 * k ^ 2 + k * y + y ^ 2, by ring⟩
      have hz := cubic_congruence (d := 9) (hq.trans div)
      rw [hM] at hz
      push_cast at hz
      exact obstruction_mod_nine a b s (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) hab) hz
    · obtain ⟨p, hp, hd, hroot⟩ := prime_obstruction obstruction x y hx
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨t, ht⟩ := (lucas_cubic_root_iff (ZMod p) n m hm).1
        ⟨s, cubic_congruence (hd.trans div)⟩
      exact hroot t ht
  constructor
  · intro h
    apply exclude z
    exact ⟨-1, by unfold f at h; linarith⟩
  · intro h
    apply exclude (-z)
    exact ⟨1, by unfold f at h; linear_combination -h⟩

theorem main : H1 → H2 → (∀ m : ℤ, (∃ x y z : ℤ, f x y z = m) ↔
    ¬ ∃ n : ℕ, m = lucas (6 * n + 1) ∨ m = -lucas (6 * n + 1) ∨
      m = lucas (6 * n + 5) ∨ m = -lucas (6 * n + 5)) := by
  intro obstruction represent m
  constructor
  · rintro ⟨x, y, z, rfl⟩ ⟨n, hm⟩
    obtain ⟨e₁, ne₁⟩ := exclude_lucas obstruction x y z n _ (Or.inl rfl)
    obtain ⟨e₅, ne₅⟩ := exclude_lucas obstruction x y z n _ (Or.inr rfl)
    rcases hm with h | h | h | h
    · exact e₁ h
    · exact ne₁ h
    · exact e₅ h
    · exact ne₅ h
  · intro nonexceptional
    by_cases hcubic : ∃ z : ℤ, z ^ 3 + 3 * z = m
    · obtain ⟨z, hz⟩ := hcubic
      exact ⟨0, 0, z, by simpa [f] using hz⟩
    by_cases hpell : ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2
    · obtain ⟨y, hy⟩ := hpell
      rcases pell_cubic_or_exception hy with h | h
      · exact (hcubic h).elim
      · exact (nonexceptional h).elim
    · exact represent m hpell (fun t ht => hcubic ⟨t, ht⟩)

end OMA.R_mo_185469_R1

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0dcfb34060074b212e4aab8e7bdd03d4a2954dd/proofs/mo-185469.R1.H1.lean
-- Credit: @xor2k, PR 182568.
/-!
Use the cubic extension of the quadratic field of discriminant `-15` generated by
a root of the displayed sextic. Its ideal class group has exponent dividing two
by Minkowski's bound. If the cubic has a root at every prime divisor of the
quadratic form, the ideal generated by the corresponding quadratic integer
lifts under the relative ideal norm. Squaring then gives an element norm.
Reduction modulo three rules out that norm in the ring of dual numbers.
-/

open Polynomial NumberField Ideal
open scoped NumberField Matrix nonZeroDivisors

noncomputable section

namespace OMA.Mo185469H1

private def quadratic : ℤ[X] := X ^ 2 - X + C 4

private def sextic : ℤ[X] :=
  X ^ 6 - C 9 * X ^ 5 + C 33 * X ^ 4 - C 63 * X ^ 3 +
    C 69 * X ^ 2 - C 45 * X + C 15

private theorem quadratic_monic : quadratic.Monic := by unfold quadratic; monicity <;> norm_num
private theorem quadratic_degree : quadratic.natDegree = 2 := by unfold quadratic; compute_degree <;> norm_num
private theorem sextic_monic : sextic.Monic := by unfold sextic; monicity <;> norm_num
private theorem sextic_degree : sextic.natDegree = 6 := by unfold sextic; compute_degree <;> norm_num

private abbrev overRat (f : ℤ[X]) : ℚ[X] := f.map (Int.castRingHom ℚ)

private theorem quadratic_irreducible : Irreducible (overRat quadratic) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic_monic.natDegree_map, quadratic_degree]
    decide
  · intro r hr
    simp [Polynomial.IsRoot, quadratic] at hr
    nlinarith [sq_nonneg (2 * r - 1)]

private theorem sextic_eisenstein : sextic.IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  apply sextic_monic.isEisensteinAt_of_mem_of_notMem
  · exact (Ideal.span_singleton_eq_top (x := (3 : ℤ))).not.mpr (by norm_num [Int.isUnit_iff])
  · intro j hj
    rw [sextic_degree] at hj
    rw [Ideal.mem_span_singleton]
    interval_cases j <;> norm_num [sextic, coeff_X_pow, coeff_C_mul, coeff_sub, coeff_add, coeff_X, coeff_C]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [sextic, coeff_X_pow, coeff_C_mul, coeff_sub, coeff_add, coeff_X, coeff_C]

private theorem sextic_irreducible : Irreducible (overRat sextic) := by
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast sextic_monic.isPrimitive).mp
  exact sextic_eisenstein.irreducible
    ((Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr (by norm_num))
    sextic_monic.isPrimitive (by rw [sextic_degree]; decide)

private abbrev K := AdjoinRoot (overRat quadratic)
private abbrev L := AdjoinRoot (overRat sextic)

private instance : Fact (Irreducible (overRat quadratic)) := ⟨quadratic_irreducible⟩
private instance : Fact (Irreducible (overRat sextic)) := ⟨sextic_irreducible⟩
private instance : NumberField K :=
  { to_finiteDimensional := (AdjoinRoot.powerBasis' (quadratic_monic.map _)).finite }
private instance : NumberField L :=
  { to_finiteDimensional := (AdjoinRoot.powerBasis' (sextic_monic.map _)).finite }

private abbrev w : K := AdjoinRoot.root (overRat quadratic)
private abbrev b : L := AdjoinRoot.root (overRat sextic)
private abbrev a : L := b - 1
private abbrev t : L := a - a ^ 2

private theorem w_eq : w ^ 2 - w + 4 = 0 := by
  have h : aeval w (overRat quadratic) = 0 := by exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  simpa [quadratic, map_sub, map_add, Polynomial.map_pow, map_X, map_C, aeval_def] using
    h

private theorem b_eq :
    b ^ 6 - 9 * b ^ 5 + 33 * b ^ 4 - 63 * b ^ 3 + 69 * b ^ 2 - 45 * b + 15 = 0 := by
  have h : aeval b (overRat sextic) = 0 := by exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self)
  simpa [sextic, map_sub, map_add, Polynomial.map_pow, Polynomial.map_mul, map_X, map_C, aeval_def] using
    h

private theorem t_eq : t ^ 3 + 3 * t - 1 = 0 := by
  linear_combination -b_eq

private def embeddedW : L := 2 * a ^ 5 - 5 * a ^ 4 + 4 * a ^ 3 - a ^ 2 + 7 * a - 3

private theorem embeddedW_eq : embeddedW ^ 2 - embeddedW + 4 = 0 := by
  dsimp [embeddedW]
  linear_combination (4 * b ^ 4 - 24 * b ^ 3 + 53 * b ^ 2 - 51 * b + 34) * b_eq

private theorem a_eq :
    a ^ 3 - (embeddedW + 1) * a ^ 2 + (embeddedW - 2) * a + 1 = 0 := by
  dsimp [embeddedW]
  linear_combination (-2 * b + 3) * b_eq

private noncomputable def embedding : K →ₐ[ℚ] L :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ L) embeddedW (by
    simpa [quadratic, map_sub, map_add, Polynomial.map_pow, map_X, map_C] using embeddedW_eq)

private noncomputable instance : Algebra K L := embedding.toRingHom.toAlgebra
private instance : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' embedding.comp_algebraMap.symm

private theorem map_w : algebraMap K L w = embeddedW := by
  change embedding w = embeddedW
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

private def kBasis := AdjoinRoot.powerBasis' (quadratic_monic.map (Int.castRingHom ℚ))
private def lBasis := AdjoinRoot.powerBasis' (sextic_monic.map (Int.castRingHom ℚ))

private theorem kdim : kBasis.dim = 2 := by
  change (overRat quadratic).natDegree = 2
  rw [quadratic_monic.natDegree_map, quadratic_degree]

private theorem ldim : lBasis.dim = 6 := by
  change (overRat sextic).natDegree = 6
  rw [sextic_monic.natDegree_map, sextic_degree]

private theorem relRank : Module.finrank K L = 3 := by
  have h := Module.finrank_mul_finrank ℚ K L
  rw [kBasis.finrank, lBasis.finrank, kdim, ldim] at h
  omega

private theorem w_int : IsIntegral ℤ w :=
  ⟨quadratic, quadratic_monic, by
    change aeval w quadratic = 0
    rw [← aeval_map_algebraMap ℚ]
    exact (show aeval w (overRat quadratic) = 0 by exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self))⟩

private theorem b_int : IsIntegral ℤ b :=
  ⟨sextic, sextic_monic, by
    change aeval b sextic = 0
    rw [← aeval_map_algebraMap ℚ]
    exact (show aeval b (overRat sextic) = 0 by exact (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_self))⟩

private abbrev W : 𝓞 K := ⟨w, w_int⟩
private abbrev B : 𝓞 L := ⟨b, b_int⟩

private theorem W_eq : W ^ 2 - W + 4 = 0 := by
  apply RingOfIntegers.coe_injective
  push_cast
  exact w_eq

set_option maxHeartbeats 1500000 in
private theorem b_adjoin : Algebra.adjoin K ({b} : Set L) = ⊤ := by
  apply Algebra.eq_top_iff.mpr
  intro x
  have h : Algebra.adjoin ℚ ({b} : Set L) ≤
      (Algebra.adjoin K ({b} : Set L)).restrictScalars ℚ :=
    Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin hx)
  apply h
  rw [show Algebra.adjoin ℚ ({b} : Set L) = ⊤ from AdjoinRoot.adjoinRoot_eq_top]
  trivial

private def relBasis : PowerBasis K L :=
  PowerBasis.ofAdjoinEqTop (b_int.tower_top (A := K)) b_adjoin

private def relative : K[X] :=
  X ^ 3 - C (w + 4) * X ^ 2 + C (3 * w + 3) * X + C (1 - 2 * w)

private theorem relative_monic : relative.Monic := by unfold relative; monicity <;> norm_num

private theorem relative_degree : relative.natDegree = 3 := by
  unfold relative
  compute_degree <;> norm_num

private theorem relative_root : aeval b relative = 0 := by
  simp only [relative, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_w, map_one,
    map_ofNat]
  linear_combination a_eq

private theorem relative_minpoly : minpoly K b = relative := by
  have h := minpoly.dvd K b relative_root
  have hd : (minpoly K b).natDegree = 3 := by
    change (minpoly K relBasis.gen).natDegree = 3
    rw [relBasis.natDegree_minpoly, ← relBasis.finrank, relRank]
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic relBasis.isIntegral_gen) relative_monic h (by change relative.natDegree ≤ (minpoly K b).natDegree; rw [hd, relative_degree])).symm

private theorem qnorm_aux {F E : Type*} [Field F] [Field E] [Algebra F E]
    (pb : PowerBasis F E) (hd : pb.dim = 2)
    (hp : minpoly F pb.gen = X ^ 2 - X + C 4) (u v : F) :
    Algebra.norm F (u • (1 : E) + v • pb.gen) = u ^ 2 + u * v + 4 * v ^ 2 := by
  obtain ⟨x, n, basis, eq⟩ := pb
  change n = 2 at hd
  subst n
  let pb : PowerBasis F E := ⟨x, 2, basis, eq⟩
  have hm : Algebra.leftMulMatrix basis x = !![0, -4; 1, 1] := by
    rw [show Algebra.leftMulMatrix basis x = Algebra.leftMulMatrix pb.basis pb.gen from rfl,
      pb.leftMulMatrix, PowerBasis.minpolyGen_eq, hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pb, coeff_X_pow, coeff_X, coeff_add, coeff_sub, coeff_C]
  rw [Algebra.norm_eq_matrix_det basis, map_add, map_smul, map_smul, map_one, hm, Matrix.det_fin_two]
  simp
  ring

private theorem qnorm (u v : ℚ) : Algebra.norm ℚ (u • (1 : K) + v • w) =
    u ^ 2 + u * v + 4 * v ^ 2 :=
  qnorm_aux kBasis kdim (by
    calc
      minpoly ℚ kBasis.gen = overRat quadratic :=
        AdjoinRoot.minpoly_powerBasis_gen_of_monic (quadratic_monic.map _)
      _ = _ := by simp [quadratic, Polynomial.map_pow, map_X, C_ofNat]) u v

set_option maxHeartbeats 1500000 in
private theorem cnorm_aux {F E : Type*} [Field F] [Field E] [Algebra F E]
    (pb : PowerBasis F E) (hd : pb.dim = 3) (z : F) (hz : z ^ 2 - z + 4 = 0)
    (hp : minpoly F pb.gen =
      X ^ 3 - C (z + 4) * X ^ 2 + C (3 * z + 3) * X + C (1 - 2 * z))
    (u v s : F) :
    Algebra.norm F (u • (1 : E) + v • pb.gen + s • pb.gen ^ 2) =
      u ^ 3 + (4*v + 6*s)*u^2 + (3*v^2 + 3*s*v - 3*s^2)*u -
        v^3 - 12*s*v^2 - 27*s^2*v - 15*s^3 +
        (((v+3*s)*u^2 + (3*v^2+12*s*v+9*s^2)*u + 2*v^3+9*s*v^2+9*s^2*v)*z) := by
  obtain ⟨x, n, basis, eq⟩ := pb
  change n = 3 at hd
  subst n
  let pb : PowerBasis F E := ⟨x, 3, basis, eq⟩
  let M : Matrix (Fin 3) (Fin 3) F := !![0, 0, 2*z-1; 1, 0, -(3*z+3); 0, 1, z+4]
  have hm : Algebra.leftMulMatrix basis x = M := by
    rw [show Algebra.leftMulMatrix basis x = Algebra.leftMulMatrix pb.basis pb.gen from rfl,
      pb.leftMulMatrix, PowerBasis.minpolyGen_eq, hp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M, pb, coeff_C_mul, coeff_X_pow, coeff_X, coeff_add, coeff_sub, coeff_C, add_mul, coeff_one, C_ofNat] <;> ring
  rw [Algebra.norm_eq_matrix_det basis, map_add, map_add, map_smul, map_smul, map_smul,
    map_one, map_pow, hm, Matrix.det_fin_three]
  simp [M, pow_two]
  linear_combination
    (s*u^2 + (3*s*v + 5*s^2)*u + 2*s*v^2 + 6*s^2*v + 4*s^3) * hz

private theorem cnorm (u v s : K) :
    Algebra.norm K (u • (1 : L) + v • b + s • b ^ 2) =
      u ^ 3 + (4*v + 6*s)*u^2 + (3*v^2 + 3*s*v - 3*s^2)*u -
        v^3 - 12*s*v^2 - 27*s^2*v - 15*s^3 +
        (((v+3*s)*u^2 + (3*v^2+12*s*v+9*s^2)*u + 2*v^3+9*s*v^2+9*s^2*v)*w) :=
  cnorm_aux relBasis (relBasis.finrank.symm.trans relRank) w w_eq relative_minpoly u v s

private theorem kBasis_discr : Algebra.discr ℚ kBasis.basis = -15 := by
  refine (Algebra.discr_powerBasis_eq_norm (pb := kBasis)).trans ?_
  rw [kBasis.finrank, kdim]
  have hm : minpoly ℚ kBasis.gen = overRat quadratic :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (quadratic_monic.map _)
  have he : aeval kBasis.gen (overRat quadratic).derivative = (-1 : ℚ) • (1 : K) + (2 : ℚ) • w := by
    have hp : (overRat quadratic).derivative = C 2 * X - 1 := by
      simp [quadratic, Polynomial.map_pow, C_ofNat, derivative_pow]
    rw [hp]
    change aeval w (C 2 * X - 1) = _
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, Algebra.smul_def, mul_one, map_neg, map_ofNat]
    ring
  refine (congrArg (fun v : K => (-1 : ℚ) ^ (2 * (2 - 1) / 2 : ℕ) * Algebra.norm ℚ v)
    ((congrArg (fun P : ℚ[X] => aeval kBasis.gen P.derivative) hm).trans he)).trans ?_
  rw [qnorm]
  norm_num

set_option maxHeartbeats 1500000 in
private theorem lBasis_discr : Algebra.discr ℚ lBasis.basis = -273375 := by
  refine (Algebra.discr_powerBasis_eq_norm (pb := lBasis)).trans ?_
  rw [lBasis.finrank, ldim]
  have hm : minpoly ℚ lBasis.gen = overRat sextic :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic (sextic_monic.map _)
  have he : aeval lBasis.gen (overRat sextic).derivative =
      (3*w+21) • (1 : L) + (-15 : K) • b + (0 : K) • b ^ 2 := by
    have hr := relative_root
    simp only [relative, map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_w, map_one,
      map_ofNat] at hr
    have hderiv : (overRat sextic).derivative =
        C 6 * X^5 - C 45 * X^4 + C 132 * X^3 - C 189 * X^2 + C 138 * X - C 45 := by
      simp [sextic, Polynomial.map_pow, C_ofNat, derivative_mul, derivative_pow]
      ring
    rw [hderiv, show lBasis.gen = b from rfl]
    simp only [map_add, map_sub, map_pow, map_mul, aeval_C, aeval_X, map_ofNat,
      Algebra.smul_def, mul_one, zero_mul, add_zero, map_neg, map_w]
    norm_num
    linear_combination
      (6*b^2 + (6*embeddedW-21)*b + (6*embeddedW^2-15*embeddedW+30))*hr +
      ((6*embeddedW-3)*b^2 + (-18*embeddedW+21)*b + (12*embeddedW-24))*embeddedW_eq
  refine (congrArg (fun v : L => (-1 : ℚ) ^ (6 * (6 - 1) / 2 : ℕ) * Algebra.norm ℚ v)
    ((congrArg (fun P : ℚ[X] => aeval lBasis.gen P.derivative) hm).trans he)).trans ?_
  rw [← Algebra.norm_norm (S := K), cnorm]
  have hn : (3*w+21)^3 + (4*(-15)+6*0)*(3*w+21)^2 +
      (3*(-15)^2+3*0*(-15)-3*0^2)*(3*w+21) -
      (-15)^3-12*0*(-15)^2-27*0^2*(-15)-15*0^3 +
      (((-15+3*0)*(3*w+21)^2 + (3*(-15)^2+12*0*(-15)+9*0^2)*(3*w+21) +
      2*(-15)^3+9*0*(-15)^2+9*0^2*(-15))*w) =
      (135 : ℚ) • (1 : K) + (-270 : ℚ) • w := by
    simp [Algebra.smul_def]
    linear_combination ( -108*w + 54) * w_eq
  rw [hn, qnorm]
  norm_num

set_option maxHeartbeats 1500000 in
/-- The determinant of the integral power coordinates gives the index and
clears the denominators of every algebraic integer. -/
private theorem order_index {E : Type*} [Field E] [NumberField E] (pb : PowerBasis ℚ E)
    (hi : IsIntegral ℤ pb.gen) (D : ℤ)
    (hD : Algebra.discr ℚ pb.basis = D) :
    ∃ d : ℤ, D = d ^ 2 * NumberField.discr E ∧
      ∀ z : 𝓞 E, d • (z : E) ∈ Algebra.adjoin ℤ ({pb.gen} : Set E) := by
  classical
  let e := (integralBasis E).indexEquiv pb.basis
  let ib := (integralBasis E).reindex e
  let iz := (RingOfIntegers.basis E).reindex e
  let v : Fin pb.dim → 𝓞 E := fun i => ⟨pb.gen ^ i.val, hi.pow _⟩
  let M : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := Matrix.of fun i j => iz.repr (v j) i
  have hm : ib.toMatrix pb.basis = M.map (Int.castRingHom ℚ) := by
    ext i j
    simp only [ib, iz, M, Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply,
      Matrix.map_apply, Matrix.of_apply]
    rw [pb.basis_eq_pow]
    exact integralBasis_repr_apply E (v j) (e.symm i)
  refine ⟨M.det, ?_, ?_⟩
  · apply (Int.cast_injective (α := ℚ))
    push_cast
    rw [coe_discr, ← hD]
    change _ = (M.map (Int.castRingHom ℚ)).det ^ 2 * _
    rw [← hm]
    have hdi : Algebra.discr ℚ ib = Algebra.discr ℚ (integralBasis E) := by
      unfold ib
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex ℚ (integralBasis E) e]
    rw [← hdi]
    exact congrArg (Algebra.discr ℚ) (ib.toMatrix_map_vecMul pb.basis).symm |>.trans
      (Algebra.discr_of_matrix_vecMul _ _)
  · intro z
    let u : Fin pb.dim → ℤ := M.adjugate *ᵥ fun i => iz.repr z i
    have hu : M *ᵥ u = M.det • fun i => iz.repr z i := by
      dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hz : (∑ i, u i • v i) = M.det • z := by
      apply iz.repr.injective
      ext i
      simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul, mul_comm] using congrFun hu i
    have hz' := congrArg (algebraMap (𝓞 E) E) hz
    push_cast at hz'
    change (∑ i, u i • (pb.gen ^ (i : ℕ))) = M.det • (z : E) at hz'
    rw [← hz']
    exact Subalgebra.sum_mem _ (fun i _ =>
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _) _)

private theorem korder : NumberField.discr K = -15 ∧
    ∀ z : 𝓞 K, (z : K) ∈ Algebra.adjoin ℤ ({w} : Set K) := by
  obtain ⟨d, hd, hclear⟩ := order_index kBasis w_int (-15) kBasis_discr
  have hdiv : d.natAbs ^ 2 ∣ 15 := by
    have e := congrArg Int.natAbs hd
    simp only [Int.natAbs_mul, Int.natAbs_pow] at e
    exact ⟨_, e⟩
  have hle := Nat.le_of_dvd (by decide : 0 < 15) hdiv
  have hdabs : d.natAbs = 1 := by
    have : d.natAbs ≤ 3 := by nlinarith
    generalize d.natAbs = k at *
    interval_cases k <;> first | rfl | contradiction | norm_num at hdiv
  rcases Int.natAbs_eq_iff.mp hdabs with hd' | hd' <;>
    rw [hd'] at hd hclear <;> norm_num at hd hclear <;> exact ⟨hd.symm, hclear⟩

set_option maxHeartbeats 1500000 in
private theorem lorder : (NumberField.discr L).natAbs ≤ 273375 ∧
    ∀ z : 𝓞 L, (z : L) ∈ Algebra.adjoin ℤ ({b} : Set L) := by
  obtain ⟨d, hd, hclear⟩ := order_index lBasis b_int (-273375) lBasis_discr
  have hbase := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K (𝓞 K) L (𝓞 L)
  rw [korder.1, relRank] at hbase
  have e := congrArg Int.natAbs hd
  simp only [Int.natAbs_mul, Int.natAbs_pow] at e
  have hbound : (NumberField.discr L).natAbs ≤ 273375 := Nat.le_of_dvd (by decide)
    ⟨d.natAbs ^ 2, by simpa [mul_comm] using e⟩
  rw [hbase, ← mul_assoc] at e
  have h81 : 81 = d.natAbs ^ 2 * Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 3375)
    exact e
  have hdiv : d.natAbs ∣ 3 ^ 4 :=
    ⟨d.natAbs * Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)), by
      change 81 = _
      rw [h81]
      ring⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdiv
  have hpow (z : 𝓞 L) : (3 : ℤ) ^ k • (z : L) ∈ Algebra.adjoin ℤ ({b} : Set L) := by
    have hz : d • (z : L) ∈ Algebra.adjoin ℤ ({b} : Set L) := hclear z
    have hda : d.natAbs = (3 : ℕ) ^ k := hk
    rcases Int.natAbs_eq_iff.mp hda with h | h
    · simpa [h] using hz
    · simpa [h, neg_smul] using (Algebra.adjoin ℤ ({b} : Set L)).neg_mem hz
  have hmin : minpoly ℤ b = sextic := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ b).map (algebraMap ℤ ℚ) = overRat sextic
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ b_int]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (sextic_monic.map _)
  have hz (z : 𝓞 L) : (z : L) ∈ Algebra.adjoin ℤ ({b} : Set L) :=
    mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
      (B := lBasis) (by norm_num : Prime (3 : ℤ)) b_int z.isIntegral_coe (hpow z)
      (by rw [show lBasis.gen = b from rfl, hmin]; exact sextic_eisenstein)
  exact ⟨hbound, hz⟩

private theorem ring_adjoin {E : Type*} [Field E] [NumberField E] (g : 𝓞 E)
    (h : ∀ z : 𝓞 E, (z : E) ∈ Algebra.adjoin ℤ ({(g : E)} : Set E)) :
    Algebra.adjoin ℤ ({g} : Set (𝓞 E)) = ⊤ := by
  apply Algebra.eq_top_iff.mpr
  intro z
  obtain ⟨P, hP⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℤ (g : E) ▸ h z)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨P, RingOfIntegers.coe_injective ?_⟩
  exact (Polynomial.aeval_algHom_apply ((Algebra.ofId (𝓞 E) E).restrictScalars ℤ) g P).symm.trans hP

private theorem K_adjoin : Algebra.adjoin ℤ ({W} : Set (𝓞 K)) = ⊤ := ring_adjoin W korder.2
private theorem L_adjoin : Algebra.adjoin ℤ ({B} : Set (𝓞 L)) = ⊤ := ring_adjoin B lorder.2

set_option maxHeartbeats 1200000 in
private theorem L_adjoin_rel : Algebra.adjoin (𝓞 K) ({B} : Set (𝓞 L)) = ⊤ := by
  have h : Algebra.adjoin ℤ ({B} : Set (𝓞 L)) ≤
      (Algebra.adjoin (𝓞 K) ({B} : Set (𝓞 L))).restrictScalars ℤ :=
    Algebra.adjoin_le (fun _ hx => Algebra.subset_adjoin hx)
  rw [L_adjoin] at h
  exact Algebra.eq_top_iff.mpr (fun z => h (by trivial : z ∈ (⊤ : Subalgebra ℤ (𝓞 L))))

private def relativeInt : (𝓞 K)[X] :=
  X ^ 3 - C (W + 4) * X ^ 2 + C (3 * W + 3) * X + C (1 - 2 * W)

private theorem relativeInt_map :
    relativeInt.map (algebraMap (𝓞 K) K) = relative := by
  have hw : algebraMap (𝓞 K) K W = w := rfl
  simp only [relativeInt, relative, Polynomial.map_pow, Polynomial.map_mul, map_C, Polynomial.map_add,
    Polynomial.map_sub, map_X, Polynomial.map_ofNat, Polynomial.map_one, map_ofNat, map_one,
    map_add, map_sub, map_mul, hw]

private theorem Kmin : minpoly ℤ W = quadratic := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← minpoly.algebraMap_eq RingOfIntegers.coe_injective W]
  change (minpoly ℤ w).map (algebraMap ℤ ℚ) = overRat quadratic
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ w_int]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (quadratic_monic.map _)

private theorem LminRel : minpoly (𝓞 K) B = relativeInt := by
  apply Polynomial.map_injective (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  rw [relativeInt_map, ← minpoly.algebraMap_eq RingOfIntegers.coe_injective B]
  change (minpoly (𝓞 K) b).map (algebraMap (𝓞 K) K) = relative
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K
      (b_int.tower_top (A := 𝓞 K))]
  exact relative_minpoly

private def KI : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral W) K_adjoin

private def LI : PowerBasis (𝓞 K) (𝓞 L) :=
  PowerBasis.ofAdjoinEqTop' ((Algebra.IsIntegral.isIntegral (R := ℤ) B).tower_top (A := 𝓞 K))
    L_adjoin_rel

set_option maxHeartbeats 1200000 in
private theorem kcoords (k : 𝓞 K) : ∃ u v : ℤ, k = u • 1 + v • W := by
  have hd : KI.dim = 2 := by rw [KI, PowerBasis.ofAdjoinEqTop'_dim, Kmin, quadratic_degree]
  have hg : KI.gen = W := PowerBasis.ofAdjoinEqTop'_gen _ _
  let e := finCongr hd
  have h := (KI.basis.reindex e).sum_repr k
  simp only [Module.Basis.reindex_apply, KI.basis_eq_pow, hg, e, finCongr_symm_apply_coe, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  exact ⟨_, _, h.symm⟩

set_option maxHeartbeats 1200000 in
private theorem lcoords (z : 𝓞 L) : ∃ u v s : 𝓞 K, z = u • 1 + v • B + s • B ^ 2 := by
  have hd : LI.dim = 3 := by
    rw [LI, PowerBasis.ofAdjoinEqTop'_dim, LminRel, ← relative_degree, ← relativeInt_map]
    exact ((by unfold relativeInt; monicity <;> norm_num :
      relativeInt.Monic).natDegree_map _).symm
  have hg : LI.gen = B := PowerBasis.ofAdjoinEqTop'_gen _ _
  let e := finCongr hd
  have h := (LI.basis.reindex e).sum_repr z
  simp only [Module.Basis.reindex_apply, LI.basis_eq_pow, hg, e, finCongr_symm_apply_coe, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one] at h
  exact ⟨_, _, _, h.symm⟩

private theorem ZQuadLift {F : Type*} [CommRing F] (r : F) (hr : r ^ 2 - r + 4 = 0) :
    ∃ f : 𝓞 K →+* F, f W = r := by
  have hg : KI.gen = W := PowerBasis.ofAdjoinEqTop'_gen _ _
  have h : aeval r (minpoly ℤ KI.gen) = 0 := by
    rw [hg, Kmin]
    simpa only [quadratic, map_pow, map_add, map_sub, aeval_X, aeval_C, map_ofNat] using hr
  refine ⟨(KI.lift r h).toRingHom, ?_⟩
  change KI.lift r h W = r
  rw [← hg]
  exact KI.lift_gen r h

private theorem ZCubicLift {F : Type*} [CommRing F] (f : 𝓞 K →+* F)
    (r : F) (hr : r ^ 3 - (f W + 4) * r ^ 2 + (3 * f W + 3) * r + 1 - 2 * f W = 0) :
    ∃ g : 𝓞 L →+* F, g.comp (algebraMap (𝓞 K) (𝓞 L)) = f := by
  letI : Algebra (𝓞 K) F := f.toAlgebra
  have hh : aeval r (minpoly (𝓞 K) LI.gen) = 0 := by
    rw [show LI.gen = B from PowerBasis.ofAdjoinEqTop'_gen _ _, LminRel]
    simp only [relativeInt, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X]
    have hmap : algebraMap (𝓞 K) F = f := rfl
    simp only [hmap, map_ofNat, map_one]
    linear_combination hr
  refine ⟨(LI.lift r hh).toRingHom, RingHom.ext fun k => ?_⟩
  exact (LI.lift r hh).commutes k

private theorem qnormInt (u v : ℤ) :
    Algebra.norm ℤ (u • (1 : 𝓞 K) + v • W) = u ^ 2 + u*v + 4*v^2 := by
  apply (Int.cast_injective (α := ℚ))
  rw [Algebra.coe_norm_int]
  push_cast
  change Algebra.norm ℚ ((u : ℚ) • (1 : K) + (v : ℚ) • w) = _
  rw [qnorm]

private theorem normInt_eq (z : 𝓞 L) :
    algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) z) = Algebra.norm K (z : L) :=
  Algebra.algebraMap_intNorm (K := K) (L := L) z

set_option maxHeartbeats 1200000 in
private theorem cnormInt (u v s : 𝓞 K) :
    Algebra.intNorm (𝓞 K) (𝓞 L) (u • (1 : 𝓞 L) + v • B + s • B ^ 2) =
      u ^ 3 + (4*v + 6*s)*u^2 + (3*v^2 + 3*s*v - 3*s^2)*u -
        v^3 - 12*s*v^2 - 27*s^2*v - 15*s^3 +
        (((v+3*s)*u^2 + (3*v^2+12*s*v+9*s^2)*u + 2*v^3+9*s*v^2+9*s^2*v)*W) := by
  apply RingOfIntegers.coe_injective
  rw [normInt_eq]
  simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    ← IsScalarTower.algebraMap_apply]
  exact cnorm (u : K) (v : K) (s : K)

private theorem idealNorm (z : 𝓞 L) :
    Ideal.absNorm (Ideal.span {z}) = (Algebra.norm ℤ (Algebra.intNorm (𝓞 K) (𝓞 L) z)).natAbs := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_singleton, Ideal.absNorm_span_singleton]

private theorem quadNorm_cast (k : ℤ) :
    Algebra.norm ℤ (k : 𝓞 K) = k ^ 2 := by
  simpa using qnormInt k 0

private theorem absNorm_quad (e : 𝓞 K) (h : Algebra.norm ℤ e = 4) :
    Ideal.absNorm (Ideal.span {algebraMap (𝓞 K) (𝓞 L) e}) = 64 := by
  have hn : Algebra.intNorm (𝓞 K) (𝓞 L) (algebraMap (𝓞 K) (𝓞 L) e) = e ^ 3 := by
    simpa [Algebra.smul_def] using cnormInt e 0 0
  rw [idealNorm, hn, map_pow, h]
  decide

private theorem absNorm_bpoly (u v s n : ℤ)
    (h : Algebra.intNorm (𝓞 K) (𝓞 L) ((u : 𝓞 L) + (v : 𝓞 L) * B + (s : 𝓞 L) * B ^ 2) =
      (n : 𝓞 K)) :
    Ideal.absNorm (Ideal.span {(u : 𝓞 L) + (v : 𝓞 L) * B + (s : 𝓞 L) * B ^ 2}) = (n ^ 2).natAbs := by
  rw [idealNorm, h, quadNorm_cast]

private theorem square_eq_span {E : Type*} [Field E] [NumberField E] (P : Ideal (𝓞 E))
    (z : 𝓞 E) (hz : z ∈ P ^ 2) {k : ℕ} (hk : 0 < k)
    (hle : k ≤ absNorm P) (hn : absNorm (Ideal.span {z}) = k ^ 2) :
    P ^ 2 = Ideal.span {z} := by
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hz)
  have he : k ^ 2 = absNorm P ^ 2 * absNorm J := by simpa [map_mul, map_pow, hn] using congrArg absNorm hJ
  have hpos : 0 < absNorm J := by
    by_contra! h
    rw [show absNorm J = 0 by omega, mul_zero] at he
    exact (pow_pos hk 2).ne' he
  have hJ1 : absNorm J = 1 := by
    have hu := Nat.pow_le_pow_left hle 2
    by_contra hh
    have hv : absNorm P ^ 2 < absNorm P ^ 2 * absNorm J :=
      lt_mul_of_one_lt_right (pow_pos (hk.trans_le hle) 2) (by omega)
    omega
  rw [absNorm_eq_one_iff.mp hJ1, ← Ideal.one_eq_top, mul_one] at hJ
  exact hJ.symm

private theorem norm_pow (p n : ℕ) {E : Type*} [Field E] [NumberField E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] (h : absNorm P = p ^ n) (x : 𝓞 E ⧸ P) :
    x ^ (p ^ n) = x := by
  have hn : absNorm P ≠ 0 := (Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
  letI : Finite (𝓞 E ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hn
  letI := Fintype.ofFinite (𝓞 E ⧸ P)
  letI := Ideal.Quotient.field P
  have hc : Fintype.card (𝓞 E ⧸ P) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact h
  simpa only [hc] using FiniteField.pow_card x

private theorem quotientEquiv {E : Type*} [Field E] [NumberField E]
    (P : Ideal (𝓞 E)) [P.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    (hmem : (p : 𝓞 E) ∈ P) (hn : absNorm P = p) :
    Nonempty ((𝓞 E ⧸ P) ≃+* ZMod p) := by
  letI := Ideal.Quotient.field P
  letI : CharP (𝓞 E ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hmem)
  let f := ZMod.castHom (dvd_refl p) (𝓞 E ⧸ P)
  have hfin : Finite (𝓞 E ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff _).mp (hn.symm ▸ hp.out.ne_zero)
  exact ⟨(RingEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by change Nat.card (ZMod p) = absNorm P; simp [hn, Nat.card_eq_fintype_card]⟩)).symm⟩

private abbrev WL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) W

private theorem WL_eq : WL ^ 2 - WL + 4 = 0 := by
  simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
    congrArg (algebraMap (𝓞 K) (𝓞 L)) W_eq

private theorem B_eq :
    B ^ 6 - 9 * B ^ 5 + 33 * B ^ 4 - 63 * B ^ 3 + 69 * B ^ 2 - 45 * B + 15 = 0 := by
  apply RingOfIntegers.coe_injective
  push_cast
  exact b_eq

private theorem T_eq : let T := (B - 1) - (B - 1) ^ 2; T ^ 3 + 3 * T - 1 = 0 := by
  dsimp
  linear_combination -B_eq

private theorem no_quadratic_small (p n : ℕ) [hp : Fact p.Prime]
    (P : Ideal (𝓞 L)) [P.IsMaximal] (hmem : (p : 𝓞 L) ∈ P)
    (hn : absNorm P = p ^ n) (hn0 : 0 < n) (hp2 : 16 < p ^ 2)
    (hsmall : absNorm P ≤ 16) (hroot : ∀ r : ZMod p, r ^ 2 - r + 4 ≠ 0) : False := by
  have h1 : n = 1 := by
    by_contra h
    have := Nat.pow_le_pow_right hp.out.pos (show 2 ≤ n by omega)
    omega
  obtain ⟨e⟩ := quotientEquiv P hmem (by simpa [hn, h1])
  let f := e.toRingHom.comp (Ideal.Quotient.mk P)
  exact hroot (f WL) (by
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using congrArg f WL_eq)

set_option maxHeartbeats 1500000 in
private theorem small_prime_square (P : Ideal (𝓞 L)) [P.IsMaximal] (hsmall : absNorm P ≤ 16) :
    Submodule.IsPrincipal (P ^ 2) := by
  obtain ⟨p, n, hn0, hpP, hp, hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hple : p ≤ 16 := (Nat.le_pow hn0).trans (hn ▸ hsmall)
  have hchoices : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    interval_cases p <;> (first | contradiction | norm_num at hp ⊢)
  rcases hchoices with rfl | rfl | rfl | rfl | rfl | rfl
  · have hn3 : 3 ≤ n := by
      by_contra! hh
      letI := Ideal.Quotient.field P
      let r := Ideal.Quotient.mk P ((B-1)-(B-1)^2)
      have h2 : (2 : 𝓞 L ⧸ P) = 0 := by
        change ((2 : ℕ) : 𝓞 L ⧸ P) = 0
        rw [← map_natCast (Ideal.Quotient.mk P)]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hpP
      have h3 : (3 : 𝓞 L ⧸ P) = 1 := by linear_combination h2
      have hr : r ^ 3 + r - 1 = 0 := by
        have hh := congrArg (Ideal.Quotient.mk P) T_eq
        simpa only [r, map_sub, map_one, map_add, map_pow, map_mul, map_ofNat,
          map_zero, h3, one_mul] using hh
      have hpw := norm_pow 2 n P hn r
      interval_cases n
      · norm_num at hpw
        have hrr : r ^ 2 = r := hpw
        have hrr' : r ^ 3 = r := by rw [pow_succ, hrr, ← pow_two, hrr]
        have hh : (1 : 𝓞 L ⧸ P) = 0 := by linear_combination -hr + hrr' + r*h2
        exact one_ne_zero hh
      · norm_num at hpw
        have hs : r ^ 2 = 0 := by linear_combination hpw - r*hr + r^2*h2
        have hzero := eq_zero_of_pow_eq_zero hs
        simp [hzero] at hr
    letI := Ideal.Quotient.field P
    have hwm : WL ∈ P ∨ 1-WL ∈ P := by
      have h : WL * (1-WL) ∈ P := by
        have h' : (4 : 𝓞 L) ∈ P := by
          convert (P.mul_mem_left (2 : 𝓞 L) hpP) using 1 <;> norm_num
        rwa [show WL*(1-WL) = 4 by linear_combination -WL_eq]
      exact Ideal.IsPrime.mem_or_mem inferInstance h
    have hs (e : 𝓞 K) (he : e ^ 2 - e + 4 = 0) (heP : algebraMap (𝓞 K) (𝓞 L) e ∈ P)
        (hnorm : Algebra.norm ℤ e = 4) :
        Submodule.IsPrincipal (P ^ 2) := by
      let z := algebraMap (𝓞 K) (𝓞 L) e
      have he' : z = z^2 + 4 := by
        have hh : z^2 - z + 4 = 0 := by
          simpa only [z, map_add, map_sub, map_pow, map_ofNat, map_zero] using
            congrArg (algebraMap (𝓞 K) (𝓞 L)) he
        linear_combination -hh
      have hz : z ∈ P ^ 2 := by
        rw [he', pow_two, pow_two]
        exact (P*P).add_mem (Ideal.mul_mem_mul heP heP)
          (by convert Ideal.mul_mem_mul hpP hpP using 1 <;> norm_num)
      rw [square_eq_span P z hz (by decide : 0 < 8)
        (by rw [hn]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hn3) (absNorm_quad e hnorm)]
      infer_instance
    rcases hwm with h | h
    · exact hs W W_eq h (by simpa using qnormInt 0 1)
    · apply hs (1-W)
      · linear_combination W_eq
      · simpa using h
      · simpa [sub_eq_add_neg] using qnormInt 1 (-1)
  · letI := Ideal.Quotient.field P
    have hB : B ∈ P := by
      apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
      have h3 : (3 : 𝓞 L ⧸ P) = 0 := by
        have hmem : ((3 : ℕ) : 𝓞 L) ∈ P := hpP
        change ((3 : ℕ) : 𝓞 L ⧸ P) = 0
        rw [← map_natCast (Ideal.Quotient.mk P)]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hmem
      have hb : (Ideal.Quotient.mk P B) ^ 6 = 0 := by
        have hh := congrArg (Ideal.Quotient.mk P) B_eq
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hh
        simpa [show (9 : 𝓞 L ⧸ P) = 0 by linear_combination 3*h3,
          show (33 : 𝓞 L ⧸ P) = 0 by linear_combination 11*h3,
          show (63 : 𝓞 L ⧸ P) = 0 by linear_combination 21*h3,
          show (69 : 𝓞 L ⧸ P) = 0 by linear_combination 23*h3,
          show (45 : 𝓞 L ⧸ P) = 0 by linear_combination 15*h3,
          show (15 : 𝓞 L ⧸ P) = 0 by linear_combination 5*h3] using hh
      exact eq_zero_of_pow_eq_zero hb
    have h3 : (3 : 𝓞 L) ∈ P ^ 2 := by
      have hw : (2*WL-1) ∈ P := by
        apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
        apply eq_zero_of_pow_eq_zero (n := 2)
        rw [← map_pow, show (2*WL-1)^2 = -15 by linear_combination 4*WL_eq]
        apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr
        exact P.mem_of_dvd ⟨-5, by norm_num⟩ hpP
      have h15 : (-15 : 𝓞 L) ∈ P ^ 2 := by
        rw [← show (2*WL-1)^2 = -15 by linear_combination 4*WL_eq, pow_two P, pow_two]
        exact Ideal.mul_mem_mul hw hw
      have h9 : (9 : 𝓞 L) ∈ P ^ 2 := by
        rw [pow_two]
        convert Ideal.mul_mem_mul hpP hpP using 1 <;> norm_num
      rw [show (3 : 𝓞 L) = 2*9 + (-15) by norm_num]
      exact (P^2).add_mem ((P^2).mul_mem_left _ h9) h15
    have hz : (-3 + 3 * B + -1 * B ^ 2) ∈ P ^ 2 := by
      refine (P^2).add_mem ((P^2).add_mem ((P^2).neg_mem h3)
        ((P^2).mul_mem_right _ h3)) ((P^2).mul_mem_left _ ?_)
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul hB hB
    have hnorm := absNorm_bpoly (-3) 3 (-1) (-3) (by
      have h := cnormInt (-3) 3 (-1)
      norm_num [Algebra.smul_def, map_ofNat, map_neg] at h ⊢
      exact h)
    rw [square_eq_span P _ hz (by decide : 0 < 3)
      (by rw [hn]; exact Nat.le_pow hn0)
      (by simpa using hnorm)]
    infer_instance
  · letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hn1 : n = 1 := by
      by_contra h
      have := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ n by omega)
      omega
    obtain ⟨e⟩ := quotientEquiv P hpP (by simpa [hn, hn1])
    let f := e.toRingHom.comp (Ideal.Quotient.mk P)
    have hB5 : f B = 0 ∨ f B = 3 ∨ f B = 4 := by
      have h : (f B)^6 - 9*(f B)^5 + 33*(f B)^4 - 63*(f B)^3 +
          69*(f B)^2 - 45*(f B) + 15 = 0 := by
        simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg f B_eq
      exact (by decide : ∀ r : ZMod 5, r^6-9*r^5+33*r^4-63*r^3+69*r^2-45*r+15 = 0 →
        r = 0 ∨ r = 3 ∨ r = 4) _ h
    have h5 : (5 : 𝓞 L) ∈ P ^ 2 := by
      have hw : 2*WL-1 ∈ P := by
        apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
        apply e.injective
        change f (2*WL-1) = e 0
        rw [map_zero]
        apply eq_zero_of_pow_eq_zero (n := 2)
        rw [← map_pow, show (2*WL-1)^2 = -15 by linear_combination 4*WL_eq]
        rw [map_neg, map_ofNat]
        decide
      have h15 : (-15 : 𝓞 L) ∈ P ^ 2 := by
        rw [← show (2*WL-1)^2 = -15 by linear_combination 4*WL_eq, pow_two P, pow_two]
        exact Ideal.mul_mem_mul hw hw
      have h25 : (25 : 𝓞 L) ∈ P ^ 2 := by
        rw [pow_two]
        convert Ideal.mul_mem_mul hpP hpP using 1 <;> norm_num
      have he : (5 : 𝓞 L) = 3*(-15) + 2*25 := by norm_num
      rw [he]
      exact (P^2).add_mem ((P^2).mul_mem_left _ h15) ((P^2).mul_mem_left _ h25)
    have hs (r u v n : ℤ) (hr : f B = (r : ZMod 5))
        (hz : ∃ c : 𝓞 L, ((u : 𝓞 L) + (v : 𝓞 L)*B + (1 : 𝓞 L)*B^2) =
          (B-(r : 𝓞 L))^2 + 5*c)
        (hnorm : Algebra.intNorm (𝓞 K) (𝓞 L)
          ((u : 𝓞 L) + (v : 𝓞 L)*B + (1 : 𝓞 L)*B^2) = (n : 𝓞 K))
        (hn' : (n^2).natAbs = 25) : Submodule.IsPrincipal (P ^ 2) := by
      have hb : B - (r : 𝓞 L) ∈ P := by
        apply (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp
        apply e.injective
        change f (B-(r : 𝓞 L)) = e 0
        simp [hr]
      have hzy : ((u : 𝓞 L) + (v : 𝓞 L)*B + (1 : 𝓞 L)*B^2) ∈ P ^ 2 := by
        obtain ⟨c, hc⟩ := hz
        rw [hc]
        exact (P^2).add_mem (by simpa [pow_two] using Ideal.mul_mem_mul hb hb) ((P^2).mul_mem_right _ h5)
      rw [square_eq_span P _ hzy (by decide : 0 < 5)
        (by rw [hn]; exact Nat.le_pow hn0) (by simpa [hn'] using absNorm_bpoly u v 1 n (by simpa using hnorm))]
      infer_instance
    rcases hB5 with h | h | h
    · refine hs 0 5 (-5) 5 (by simpa using h) (by refine ⟨1-B, ?_⟩; push_cast; ring) ?_ (by decide)
      have h' := cnormInt 5 (-5) 1
      norm_num [Algebra.smul_def, map_ofNat, map_neg] at h' ⊢
      exact h'
    · refine hs 3 (-1) (-1) 5 (by simpa using h) (by refine ⟨B-2, ?_⟩; push_cast; ring) ?_ (by decide)
      have h' := cnormInt (-1) (-1) 1
      norm_num [Algebra.smul_def, map_ofNat, map_neg] at h' ⊢
      exact h'
    · refine hs 4 1 (-3) (-5) (by simpa using h) (by refine ⟨B-3, ?_⟩; push_cast; ring) ?_ (by decide)
      have h' := cnormInt 1 (-3) 1
      norm_num [Algebra.smul_def, map_ofNat, map_neg] at h' ⊢
      exact h'
  · exact (no_quadratic_small 7 n (hp := ⟨hp⟩) P hpP hn hn0 (by decide) hsmall (by decide +revert)).elim
  · exact (no_quadratic_small 11 n (hp := ⟨hp⟩) P hpP hn hn0 (by decide) hsmall (by decide +revert)).elim
  · exact (no_quadratic_small 13 n (hp := ⟨hp⟩) P hpP hn hn0 (by decide) hsmall (by decide +revert)).elim

open scoped Real in
private theorem minkowski_bound :
    (4 / π) ^ InfinitePlace.nrComplexPlaces L *
      ((Nat.factorial (Module.finrank ℚ L) : ℝ) / (Module.finrank ℚ L) ^ (Module.finrank ℚ L) *
        √|(NumberField.discr L : ℝ)|) < 17 := by
  have hrank : Module.finrank ℚ L = 6 := lBasis.finrank.trans ldim
  have hc : InfinitePlace.nrComplexPlaces L ≤ 3 := by
    have h := InfinitePlace.card_add_two_mul_card_eq_rank L
    rw [hrank] at h
    omega
  have hs : √|(NumberField.discr L : ℝ)| ≤ 523 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact (Nat.cast_le.mpr lorder.1).trans (by norm_num)
  have hpi : (157/50 : ℝ) ≤ π := by linarith [Real.pi_gt_d2]
  have hbase : 1 ≤ (4 / (157/50) : ℝ) := by norm_num
  have hpow : (4 / π) ^ InfinitePlace.nrComplexPlaces L ≤ (4 / (157/50)) ^ 3 := by
    calc
      _ ≤ (4 / (157/50)) ^ InfinitePlace.nrComplexPlaces L :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi) _
      _ ≤ _ := pow_le_pow_right₀ hbase hc
  have hf : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  rw [hrank, hf]
  calc
    _ ≤ (4 / (157/50) : ℝ)^3 * (720 / 6^6 * 523) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity)
    _ < 17 := by norm_num

private theorem small_square (I : Ideal (𝓞 L)) :
    absNorm I ≤ 16 → Submodule.IsPrincipal (I^2) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro _
    change Submodule.IsPrincipal ((0 : Ideal (𝓞 L)) ^ 2)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact bot_isPrincipal
  | h₂ I hI =>
    intro _
    obtain rfl : I = (1 : Ideal (𝓞 L)) := by simpa [Ideal.one_eq_top] using Ideal.isUnit_iff.mp hI
    change Submodule.IsPrincipal ((1 : Ideal (𝓞 L)) ^ 2)
    rw [one_pow, Ideal.one_eq_top]
    exact (top_isPrincipal : Submodule.IsPrincipal (⊤ : Ideal (𝓞 L)))
  | h₃ I P hI hP ih =>
    intro h
    have hp : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    have hpos : 0 < absNorm (P*I) := Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (mul_ne_zero hP.ne_zero hI))
    have h₁ : absNorm P ≤ 16 := by
      exact (Nat.le_of_dvd hpos
        (map_dvd absNorm (dvd_mul_right P I))).trans h
    have h₂ : absNorm I ≤ 16 := by
      exact (Nat.le_of_dvd hpos (map_dvd absNorm (dvd_mul_left I P))).trans h
    obtain ⟨a, ha⟩ := small_prime_square P h₁ |>.principal
    obtain ⟨b, hb⟩ := ih h₂ |>.principal
    change P ^ 2 = Ideal.span {a} at ha
    change I ^ 2 = Ideal.span {b} at hb
    rw [mul_pow, ha, hb, Ideal.span_singleton_mul_span_singleton]
    infer_instance

set_option maxHeartbeats 800000 in
open scoped Real in
private theorem square_principal {E : Type*} [Field E] [NumberField E]
    (bound : (4 / π) ^ InfinitePlace.nrComplexPlaces E *
      ((Nat.factorial (Module.finrank ℚ E) : ℝ) / (Module.finrank ℚ E) ^ (Module.finrank ℚ E) *
        √|(NumberField.discr E : ℝ)|) < 17)
    (small : ∀ I : Ideal (𝓞 E), absNorm I ≤ 16 → Submodule.IsPrincipal (I^2))
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) : Submodule.IsPrincipal (I^2) := by
  let i : (Ideal (𝓞 E))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  obtain ⟨J, hJ, hbound⟩ := NumberField.exists_ideal_in_class_of_norm_le (ClassGroup.mk0 i)
  have hsmall : absNorm (J : Ideal (𝓞 E)) ≤ 16 := by
    have h : (absNorm (J : Ideal (𝓞 E)) : ℝ) < 17 := hbound.trans_lt bound
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  have criterion (k : (Ideal (𝓞 E))⁰) :
      ClassGroup.mk0 k = 1 ↔ Submodule.IsPrincipal (k : Ideal (𝓞 E)) :=
    ClassGroup.mk0_eq_one_iff (R := 𝓞 E) (I := (k : Ideal (𝓞 E))) k.property
  have hJ' : Submodule.IsPrincipal (↑(J^2) : Ideal (𝓞 E)) := by
    rw [SubmonoidClass.coe_pow]
    exact small J hsmall
  have hj : ClassGroup.mk0 (J^2) = 1 := (criterion (J^2)).2 hJ'
  have hi : ClassGroup.mk0 (i^2) = 1 := by simpa only [map_pow, hJ] using hj
  have hI' := (criterion (i^2)).1 hi
  rwa [SubmonoidClass.coe_pow] at hI'

private theorem quadratic_root_five : ∀ r : ZMod 5, r^2-r+4 = 0 → r = 3 := by decide

private theorem relative_root_five :
    (0 : ZMod 5)^3-(3+4)*0^2+(3*3+3)*0+1-2*3=0 := by decide

private theorem rel_root {p : ℕ} [hp : Fact p.Prime] (h3 : p ≠ 3)
    {r t : ZMod p} (hr : r^2-r+4 = 0) (ht : t^3+3*t = 1) :
    ∃ b : ZMod p, b^3-(r+4)*b^2+(3*r+3)*b+1-2*r=0 := by
  by_cases h5 : p = 5
  · subst p
    have h : r = 3 := quadratic_root_five _ hr
    subst r
    exact ⟨0, relative_root_five⟩
  let d := 2*r - 1
  let A := t^2-2*t+r-1
  have hd : d ≠ 0 := by
    intro he
    have h : d^2 = -15 := by dsimp [d]; linear_combination 4*hr
    rw [he, zero_pow (by decide), eq_comm, neg_eq_zero] at h
    have hp15 : p ∣ 15 := (ZMod.natCast_eq_zero_iff 15 p).mp (by exact h)
    rcases hp.out.dvd_mul.mp (show p ∣ 3*5 from hp15) with hh | hh
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hh)
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hh)
  refine ⟨A / d + 1, ?_⟩
  have h : A^3-(r+1)*A^2*d+(r-2)*A*d^2+d^3=0 := by
    dsimp [A, d]
    linear_combination
      ((-2*t+8)*r^2 + (2*t-8)*r + (t^3-6*t^2+7*t+19))*ht +
      (2*r^2-2*r-9*t^2-12*t+5)*hr
  field_simp [hd]
  linear_combination h

private def delta (x y : ℤ) : 𝓞 K := (x+3*y) • 1 + (-x) • W

private def form (x y : ℤ) : ℤ := 4*x^2+3*x*y+9*y^2

private theorem delta_norm (x y : ℤ) : Algebra.norm ℤ (delta x y) = form x y := by
  rw [delta, qnormInt]
  unfold form
  ring

private theorem form_three {x y : ℤ} (hx : ¬ (3 : ℤ) ∣ x) : ¬ (3 : ℤ) ∣ form x y := by
  intro h
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (form x y) 3).mpr h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  unfold form at hh
  push_cast at hh
  have hs : (x : ZMod 3)^2 = 0 := by
    simpa [show (3 : ZMod 3)=0 by decide, show (4 : ZMod 3)=1 by decide,
      show (9 : ZMod 3)=0 by decide] using hh
  exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp (eq_zero_of_pow_eq_zero hs))

set_option maxHeartbeats 1500000 in
private theorem prime_norm_lift {x y : ℤ} (hxy : x.gcd y = 1)
    (h3 : ¬ (3 : ℤ) ∣ x)
    (hall : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ form x y → ∃ t : ZMod p, t^3+3*t=1)
    (Q : Ideal (𝓞 K)) [Q.IsMaximal] (hq : delta x y ∈ Q) :
    ∃ P : Ideal (𝓞 L), Ideal.relNorm (𝓞 K) P = Q := by
  obtain ⟨p, n, hn, hpq, hp, hnq⟩ := Ideal.exists_prime_and_absNorm_eq_pow Q
  have hdiv : (p : ℤ) ∣ form x y := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast, ← delta_norm, ← Ideal.absNorm_span_singleton]
    have h := absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem Q).mpr hq)
    rw [hnq] at h
    exact (dvd_pow_self p hn.ne').trans h
  have hp3 : p ≠ 3 := by rintro rfl; exact form_three h3 hdiv
  letI : Fact p.Prime := ⟨hp⟩
  letI := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  letI : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hpq)
  have hqeq : (x : 𝓞 K ⧸ Q) + 3*(y : 𝓞 K ⧸ Q) - x*q W = 0 := by
    have hh := (Ideal.Quotient.eq_zero_iff_mem (I := Q)).mpr hq
    simp only [delta, zsmul_eq_mul, mul_one, map_add, map_mul, map_neg, map_intCast, map_ofNat, Int.cast_add,
      Int.cast_mul, Int.cast_ofNat, Int.cast_neg] at hh
    change _ + 3 * _ - _ * q W = 0
    linear_combination hh
  have h3' : (3 : 𝓞 K ⧸ Q) ≠ 0 := by
    intro h
    apply hp3
    apply (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
    exact (CharP.cast_eq_zero_iff (𝓞 K ⧸ Q) p 3).mp h
  have hx : (x : 𝓞 K ⧸ Q) ≠ 0 := by
    intro hz
    have hy : (y : 𝓞 K ⧸ Q) = 0 := by simpa [hz, h3'] using hqeq
    have hd := Int.dvd_gcd ((CharP.intCast_eq_zero_iff _ p x).mp hz)
      ((CharP.intCast_eq_zero_iff _ p y).mp hy)
    exact hp.not_dvd_one (hxy ▸ hd)
  let f := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ Q)
  have hfW : f ((x+3*y : ℤ) / (x : ZMod p)) = q W := by
    rw [map_div₀, map_intCast, map_intCast]
    push_cast
    apply (div_eq_iff hx).mpr
    linear_combination hqeq
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨u,v,rfl⟩ := kcoords c
    refine ⟨(u : ZMod p) + (v : ZMod p) * ((x+3*y : ℤ) / (x : ZMod p)), ?_⟩
    simp only [map_add, map_mul, map_intCast, hfW, zsmul_eq_mul, mul_one, q]
  let e : (𝓞 K ⧸ Q) ≃+* ZMod p := (RingEquiv.ofBijective f ⟨f.injective,hfs⟩).symm
  let ψ : 𝓞 K →+* ZMod p := e.toRingHom.comp q
  have hQ : RingHom.ker ψ = Q := by
    ext z
    change e (q z) = 0 ↔ z ∈ Q
    rw [← map_zero e, e.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨t, ht⟩ := hall p hp hdiv
  obtain ⟨r, hr⟩ := rel_root hp3
    (by simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using congrArg ψ W_eq) ht
  obtain ⟨g, hg⟩ := ZCubicLift ψ r hr
  have hgs : Function.Surjective g := by
    intro z
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(k : 𝓞 L), map_intCast g k⟩
  let P := RingHom.ker g
  have hP : P.IsMaximal := RingHom.ker_isMaximal_of_surjective g hgs
  have hPQ : P.LiesOver Q := ⟨by rw [← hQ, ← hg]; rfl⟩
  have hnP : absNorm P = p := by
    change Nat.card (𝓞 L ⧸ P) = p
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hgs).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hnQ : absNorm Q = p := by
    change Nat.card (𝓞 K ⧸ Q) = p
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hrel := Ideal.relNorm_eq_pow_of_isMaximal P Q
  have hcard := congrArg absNorm hrel
  rw [absNorm_relNorm, map_pow, hnP, hnQ] at hcard
  have hdeg : P.inertiaDeg (𝓞 K) = 1 :=
    (Nat.pow_right_injective hp.one_lt) (by simpa using hcard.symm)
  exact ⟨P, by rw [hrel, hdeg, pow_one]⟩

private theorem ideal_norm_lift {x y : ℤ} (hxy : x.gcd y = 1)
    (h3 : ¬ (3 : ℤ) ∣ x)
    (hall : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ form x y → ∃ t : ZMod p, t^3+3*t=1)
    (I : Ideal (𝓞 K)) (hI : I ≠ 0) (hd : I ∣ Ideal.span {delta x y}) :
    ∃ J : Ideal (𝓞 L), Ideal.relNorm (𝓞 K) J = I := by
  revert hI hd
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h _ => (h rfl).elim
  | h₂ I hI =>
    intro _ _
    obtain rfl : I = 1 := by simpa [Ideal.one_eq_top] using Ideal.isUnit_iff.mp hI
    exact ⟨1, map_one _⟩
  | h₃ I P hI hP ih =>
    intro _ hd
    have hp : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    have hh : delta x y ∈ P :=
      (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp ((dvd_mul_right P I).trans hd))
    obtain ⟨U, hU⟩ := prime_norm_lift hxy h3 hall P hh
    obtain ⟨V, hV⟩ := ih hI ((dvd_mul_left I P).trans hd)
    exact ⟨U*V, by rw [map_mul,hU,hV]⟩

set_option maxHeartbeats 1200000 in
private theorem unit_sign (e : (𝓞 K)ˣ) : (e : 𝓞 K) = 1 ∨ (e : 𝓞 K) = -1 := by
  obtain ⟨u,v,he⟩ := kcoords (e : 𝓞 K)
  have hn : IsUnit (u ^ 2 + u*v + 4*v^2) := by
    rw [← qnormInt, ← he]
    exact e.isUnit.map (Algebra.norm ℤ)
  have hv : v = 0 := by
    by_contra hv
    have hs : 1 ≤ v^2 := (one_le_sq_iff_one_le_abs v).2 (by
      have hnon := abs_nonneg v
      have hne : |v| ≠ 0 := by
        intro he
        apply hv
        rcases abs_choice v with h | h <;> omega
      omega)
    rcases Int.isUnit_iff.mp hn with h | h <;> nlinarith [sq_nonneg (2*u+v)]
  subst v
  have hu : u = 1 ∨ u = -1 := by
    apply Int.isUnit_iff.mp
    apply isUnit_of_mul_isUnit_left (y := u)
    simpa [pow_two] using hn
  rcases hu with rfl | rfl <;> simp [he]

open scoped DualNumber

private abbrev D := DualNumber (ZMod 3)

private theorem dThree : (3 : D) = 0 := by apply TrivSqZeroExt.ext <;> decide

private theorem wDual : ((2 : D) + ε)^2 - (2 + ε) + 4 = 0 := by
  apply TrivSqZeroExt.ext <;> decide

private theorem reduction_exists : ∃ ρ : 𝓞 K →+* D, ρ W = 2 + ε :=
  ZQuadLift _ wDual

private theorem dual_cube (z : D) : (z^3).snd = 0 := by
  rw [TrivSqZeroExt.snd_pow, nsmul_eq_mul]
  change (3 : ZMod 3) * _ = 0
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

set_option maxHeartbeats 1500000 in
private theorem reduction_norm (ρ : 𝓞 K →+* D) (hρ : ρ W = 2 + ε) (z : 𝓞 L)
    (h : (ρ (Algebra.intNorm (𝓞 K) (𝓞 L) z)).fst ≠ 0) :
    (ρ (Algebra.intNorm (𝓞 K) (𝓞 L) z)).snd = 0 := by
  obtain ⟨u,v,s,rfl⟩ := lcoords z
  rw [cnormInt] at h ⊢
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at h ⊢
  generalize ρ u = U at h ⊢
  generalize ρ v = V at h ⊢
  generalize ρ s = S at h ⊢
  have he :
      U ^ 3 + (4*V + 6*S)*U^2 + (3*V^2 + 3*S*V - 3*S^2)*U -
        V^3 - 12*S*V^2 - 27*S^2*V - 15*S^3 +
        (((V+3*S)*U^2 + (3*V^2+12*S*V+9*S^2)*U + 2*V^3+9*S*V^2+9*S^2*V)*ρ W) =
        U^3 + (V*U^2-V^3)*ε := by
    have hw : (1 : D) + ρ W = ε := by
      rw [hρ, ← add_assoc, show (1 : D) + 2 = 3 by norm_num, dThree, zero_add]
    rw [← hw]
    linear_combination dThree *
      ((V+2*S)*U^2+(V^2+S*V-S^2)*U-4*S*V^2-9*S^2*V-5*S^3+
        (S*U^2+(V^2+4*S*V+3*S^2)*U+V^3+3*S*V^2+3*S^2*V)*ρ W)
  rw [he] at h ⊢
  have hu : U.fst ≠ 0 := by
    intro hz
    apply h
    simp only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add,
      DualNumber.fst_eps, mul_zero, add_zero, hz, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  have hv : V.fst * U.fst ^ 2 - V.fst ^ 3 = 0 :=
    (by decide : ∀ a b : ZMod 3, a ≠ 0 → b*a^2-b^3=0) _ _ hu
  rw [TrivSqZeroExt.snd_add, dual_cube, zero_add]
  simpa only [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.fst_sub, DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, mul_zero, add_zero] using hv

private theorem delta_reduction (ρ : 𝓞 K →+* D) (hρ : ρ W = 2 + ε) (x y : ℤ)
    (h3 : ¬ (3 : ℤ) ∣ x) :
    (ρ (delta x y ^ 2)).fst ≠ 0 ∧ (ρ (delta x y ^ 2)).snd ≠ 0 := by
  have hx : (x : ZMod 3) ≠ 0 := fun h =>
    h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)
  have h : ρ (delta x y ^ 2) = (x : D)^2 * (1 + 2*ε) := by
    have hs : (ε : D)^2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]
    simp only [delta, zsmul_eq_mul, mul_one, map_pow, map_add, map_neg, map_mul, map_intCast, hρ]
    push_cast
    linear_combination
      ((3 : D)*(y : D)^2 - 2*(x : D)*(y : D) -
        2*(x : D)*(y : D)*ε) * dThree + (x : D)^2 * hs
  rw [h]
  constructor
  · simpa only [pow_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, DualNumber.fst_eps,
      TrivSqZeroExt.fst_intCast, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_natCast,
      mul_zero, add_zero, mul_one] using mul_ne_zero hx hx
  · have hf : (2 : D).fst = (2 : ZMod 3) := by decide
    have hh : (x : ZMod 3)*(x : ZMod 3)*2 ≠ 0 := mul_ne_zero (mul_ne_zero hx hx) (by decide)
    simpa only [pow_two, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_intCast, TrivSqZeroExt.fst_intCast, TrivSqZeroExt.snd_one,
      TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_natCast, hf,
      DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_zero, zero_mul, mul_one, zero_add, add_zero] using hh

set_option maxHeartbeats 1200000 in
private theorem obstruction {x y : ℤ} (hxy : x.gcd y = 1)
    (h3 : ¬ (3 : ℤ) ∣ x) (h2 : ¬ (2 : ℤ) ∣ form x y)
    (hall : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ form x y → ∃ t : ZMod p, t^3+3*t=1) : False := by
  have hd : delta x y ≠ 0 := by
    intro h
    have hh := delta_norm x y
    rw [h, Algebra.norm_zero] at hh
    exact h2 (hh ▸ dvd_zero _)
  have hI : Ideal.span {delta x y} ≠ 0 := by simpa [Ideal.zero_eq_bot] using hd
  obtain ⟨J,hJ⟩ := ideal_norm_lift hxy h3 hall _ hI dvd_rfl
  have hJ0 : J ≠ ⊥ := by
    intro h
    exact hI (by simpa [h, Ideal.zero_eq_bot] using hJ.symm)
  obtain ⟨z,hz⟩ := (square_principal minkowski_bound small_square J hJ0).principal
  change J ^ 2 = Ideal.span {z} at hz
  have heq : Ideal.span {delta x y ^ 2} = Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 L) z} := by
    rw [← Ideal.relNorm_singleton, ← hz, map_pow, hJ, Ideal.span_singleton_pow]
  obtain ⟨e,he⟩ := Ideal.span_singleton_eq_span_singleton.mp heq
  obtain ⟨ρ,hρ⟩ := reduction_exists
  have ⟨hfst,hsnd⟩ := delta_reduction ρ hρ x y h3
  rcases unit_sign e with h | h
  · rw [h,mul_one] at he
    rw [he] at hfst hsnd
    exact hsnd (reduction_norm ρ hρ z hfst)
  · rw [h,mul_neg_one] at he
    have hn := congrArg ρ he
    rw [map_neg] at hn
    have hfst' : (ρ (Algebra.intNorm (𝓞 K) (𝓞 L) z)).fst ≠ 0 := by
      rw [← hn]
      simpa using hfst
    have hs := reduction_norm ρ hρ z hfst'
    rw [← hn] at hs
    exact hsnd (by simpa using hs)

end OMA.Mo185469H1

theorem OMA.Mo185469H1.primeObstruction : OMA.R_mo_185469_R1.H1 := by
  intro x y hxy h3 h2
  by_contra! h
  exact OMA.Mo185469H1.obstruction hxy h3 h2 h
end
end

/-!
An integral cubic norm identity for the representation problem MO 185469.
The multiplication formula is for theta^3 + 3 theta + m = 0.
-/
namespace Jagy

abbrev O := QuadraticAlgebra ℤ (-4) 1

def Q {K : Type} [CommRing K] (a b : K) : K := a^2 + a*b + 4*b^2
def G (x y : O) : ℤ := 2*x.re*y.re + x.re*y.im + x.im*y.re + 8*x.im*y.im

lemma norm_Q (x : O) : x.norm = Q x.re x.im := by
  rw [QuadraticAlgebra.norm_def]
  unfold Q
  ring

def cubic {K : Type} [CommRing K] (m x y z : K) : K :=
  x*(x-3*z)^2 + 3*x*y^2 + 3*m*x*y*z - 3*m*y*z^2 - m*y^3 + m^2*z^3

set_option maxHeartbeats 1200000 in
theorem cubic_mul {K : Type} [CommRing K] (m x y z a b c : K) :
    cubic m x y z * cubic m a b c =
      cubic m (x*a - m*(y*c + z*b))
        (x*b + y*a - 3*(y*c + z*b) - m*z*c)
        (x*c + z*a + y*b - 3*z*c) := by
  unfold cubic
  ring

lemma gg (x y : O) : (G x y : O) = x*star y + y*star x := by
  change (⟨G x y, 0⟩ : O) = _
  ext <;> simp [G] <;> ring

lemma nn (x : O) : (x.norm : O) = x*star x := by
  simpa only [Algebra.algebraMap_eq_smul_one, Int.smul_one_eq_cast] using
    QuadraticAlgebra.algebraMap_norm_eq_mul_star x

theorem norm_identity (m : ℤ) (P R T : O)
    (hr : G P R = -1 + 3 * G R T + m * T.norm)
    (ht : G P T = 3 * T.norm - R.norm) :
    (cubic (m : O) P R T).norm = (P.norm - m*G R T)^3 + 3*(P.norm - m*G R T) + m := by
  have h₁ := congrArg (fun z : ℤ => (z : O)) hr
  have h₂ := congrArg (fun z : ℤ => (z : O)) ht
  push_cast at h₁ h₂
  rw [gg, gg, nn] at h₁
  rw [gg, nn, nn] at h₂
  have ht' : P*star T + T*star P + R*star R - 3*T*star T = 0 := by
    linear_combination h₂
  have hr' : P*star R + R*star P - 3*(R*star T + T*star R) - (m:O)*T*star T = -1 := by
    linear_combination h₁
  have hs : star (cubic (m:O) P R T) = cubic (m:O) (star P) (star R) (star T) := by
    simp [cubic, star_mul', mul_comm, mul_left_comm, mul_assoc]
  have h : (((cubic (m:O) P R T).norm : ℤ) : O) =
      (((P.norm - m*G R T)^3 + 3*(P.norm - m*G R T) + m : ℤ) : O) := by
    push_cast
    rw [nn, hs, cubic_mul, ht', hr', nn, gg]
    unfold cubic
    ring
  exact congrArg QuadraticAlgebra.re h

def imageAt (p : ℕ) (v : ZMod p) (hv : v^2-v+4=0) : O →+* ZMod p where
  toFun x := x.re + v*x.im
  map_zero' := by simp
  map_one' := by
    change ((1 : ℤ) : ZMod p) + v*((0 : ℤ) : ZMod p) = 1
    simp
  map_add' := by intro x y; simp; ring
  map_mul' := by
    intro x y
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -((x.im : ZMod p)*y.im) * hv

lemma cubic_at {p : ℕ} {v : ZMod p} (hv : v^2-v+4=0)
    {P R T : O} {m : ℤ} {w : ZMod p}
    (hw : w^3+3*w+(m:ZMod p)=0)
    (hP : imageAt p v hv P = -w) (hR : imageAt p v hv R = 1)
    (hT : imageAt p v hv T = 0) :
    imageAt p v hv (cubic (m:O) P R T) = 0 := by
  simp only [cubic, map_add, map_mul, map_sub, map_pow, map_ofNat, map_intCast, hP, hR, hT]
  linear_combination -hw

end Jagy

namespace Jagy

variable {K : Type} [CommRing K]

def D (u v : K) := 1 - 2*v + 2*u*(v^2-v+4)
def H (u v : K) := 3*(v^2-v+4) - (1+u*(1-2*v)+u^2*(v^2-v+4))
def L (m u v : K) := -1 + 3*D u v + m*(v^2-v+4) - u*H u v
def J (m u v : K) := 2*H u v - (1-2*v)*L m u v

private lemma crt {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (a : ZMod 3) (b : ZMod 5) (c : ZMod p) :
    ∃ x : ℤ, (x : ZMod 3) = a ∧ (x : ZMod 5) = b ∧ (x : ZMod p) = c := by
  let n : ℤ := 10*a.val + 6*b.val
  have n3 : (n : ZMod 3) = a := by
    dsimp [n]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rw [show (10 : ZMod 3) = 1 by decide, show (6 : ZMod 3) = 0 by decide]
    ring
  have n5 : (n : ZMod 5) = b := by
    dsimp [n]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rw [show (10 : ZMod 5) = 0 by decide, show (6 : ZMod 5) = 1 by decide]
    ring
  have h15 : (15 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 15 := by
      intro h
      have h1 : p ∣ 3 ∨ p ∣ 5 := (Fact.out : p.Prime).dvd_mul.mp h
      rcases h1 with h1|h1 <;> have := Nat.le_of_dvd (by decide) h1 <;> omega
    exact_mod_cast (show ((15 : ℕ) : ZMod p) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 15 p).mp hn)
  let t := (c-(n:ZMod p))/15
  refine ⟨n+15*(t.val:ℤ),?_,?_,?_⟩
  · push_cast
    rw [n3,show (15 : ZMod 3) = 0 by decide]
    ring
  · push_cast
    rw [n5,show (15 : ZMod 5) = 0 by decide]
    ring
  · push_cast
    rw [ZMod.natCast_zmod_val]
    unfold t
    field_simp
    <;> ring

private lemma tab3 : ∀ m : ZMod 3,
    J m (-m-1) 0 = 0 ∧ ((L m (-m-1) 0)^2 - m*D (-m-1) 0) + m = 1 := by decide

private lemma tab5 : ∀ m : ZMod 5, ∃ u v : ZMod 5, J m u v = 0 := by decide

theorem choose {p : ℕ} [Fact p.Prime] (hp : 5 < p) (m : ℤ) (up vp : ZMod p) :
    ∃ u v : ℤ, (u : ZMod p) = up ∧ (v : ZMod p) = vp ∧
      15 ∣ J m u v ∧
      (((L m u v : ℤ) : ZMod 3)^2 - m*(D u v : ℤ)) + (m : ZMod 3) = 1 := by
  obtain ⟨u5,v5,h5⟩ := tab5 (m:ZMod 5)
  obtain ⟨u,hu3,hu5,hup⟩ := crt hp (-(m:ZMod 3)-1) u5 up
  obtain ⟨v,hv3,hv5,hvp⟩ := crt hp 0 v5 vp
  have h3 : (3 : ℤ) ∣ J m u v := by
    change ((3 : ℕ) : ℤ) ∣ J m u v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold J L H D
    push_cast
    rw [hu3,hv3]
    exact (tab3 _).1
  have h5' : (5 : ℤ) ∣ J m u v := by
    change ((5 : ℕ) : ℤ) ∣ J m u v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold J L H D
    push_cast
    rw [hu5,hv5]
    exact h5
  refine ⟨u,v,hup,hvp,?_,?_⟩
  · exact (show IsCoprime (3:ℤ) 5 from ⟨2,-1,by norm_num⟩).mul_dvd h3 h5'
  · unfold L H D
    push_cast
    rw [hu3,hv3]
    exact (tab3 _).2

def r (u v : ℤ) : O := ⟨1-u*v,u⟩
def t (v : ℤ) : O := ⟨-v,1⟩

theorem makeP (m u v : ℤ) (hj : 15 ∣ J m u v) :
    ∃ P : O, G P (r u v) = -1 + 3*G (r u v) (t v) + m * (t v).norm ∧
      G P (t v) = 3 * (t v).norm - (r u v).norm ∧ 2*P.re + P.im = L m u v := by
  obtain ⟨B,hB⟩ := hj
  let A := H u v + v*L m u v - 8*B
  have hA : 2*A + B = L m u v := by
    unfold A
    unfold J at hB
    linear_combination hB
  have hT : G (⟨A,B⟩ : O) (t v) = H u v := by
    simp only [G,t]
    unfold A at hA ⊢
    linear_combination -v * hA
  refine ⟨⟨A,B⟩,?_,?_,hA⟩
  · rw [norm_Q]
    simp only [G,r,t,Q] at hT ⊢
    unfold L D at hA
    linear_combination hA + u * hT
  · rw [hT,norm_Q,norm_Q]
    simp only [r,t,Q,H]
    ring

end Jagy

namespace Jagy

private lemma hp15 {p : ℕ} [Fact p.Prime] (hp : 5 < p) : (15 : ZMod p) ≠ 0 := by
  have hn : ¬ p ∣ 15 := by
    intro h
    have h1 : p ∣ 3 ∨ p ∣ 5 := (Fact.out : p.Prime).dvd_mul.mp h
    rcases h1 with h1|h1 <;> have := Nat.le_of_dvd (by decide) h1 <;> omega
  exact_mod_cast (show ((15 : ℕ) : ZMod p) ≠ 0 from
    mt (ZMod.natCast_eq_zero_iff 15 p).mp hn)

lemma split {p : ℕ} [Fact p.Prime] (hp : 5 < p) {a b : ℤ}
    (hq : Q a b = (p:ℤ)) (hb : (b : ZMod 3) ≠ 0) :
    ∃ v : ZMod p, v^2-v+4=0 ∧ (a:ZMod p) + v*b = 0 ∧ 1-2*v ≠ 0 := by
  have hb0 : b ≠ 0 := by intro h; exact hb (by simp [h])
  have hb' : (b : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h
    have hl' : l ≠ 0 := by intro hz; rw [hz, mul_zero] at hl; contradiction
    have hbl : (p:ℤ) ≤ |b| := by
      rw [hl,abs_mul,abs_of_nonneg (Int.natCast_nonneg p)]
      exact le_mul_of_one_le_right (by omega) (by have := abs_pos.mpr hl'; omega)
    unfold Q at hq
    have hsq := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ p) hbl 2
    rw [sq_abs] at hsq
    have : 6 ≤ (p:ℤ) := by omega
    nlinarith [sq_nonneg (2*a+b)]
  let v : ZMod p := -a / (b:ZMod p)
  have ha : (a : ZMod p)+v*b=0 := by unfold v; field_simp; ring
  have hg : (a : ZMod p)^2 + a*b + 4*(b:ZMod p)^2 = 0 := by
    have h : ((Q a b:ℤ):ZMod p) = 0 := by rw [hq]; simp
    unfold Q at h
    push_cast at h
    exact h
  have hv : v^2-v+4=0 := by
    rw [eq_neg_of_add_eq_zero_left ha] at hg
    apply mul_left_cancel₀ (pow_ne_zero 2 hb')
    linear_combination hg
  refine ⟨v,hv,ha,?_⟩
  intro h
  apply hp15 hp
  linear_combination 4 * hv - (1-2*v)*h

private theorem imageP {p : ℕ} [Fact p.Prime] {P : O} {u v : ℤ} {w : ZMod p}
    (hT : G P (t v) = 3 * (t v).norm - (r u v).norm)
    (hv : (v:ZMod p)^2-v+4=0) (ht : 1-2*(v:ZMod p) ≠ 0)
    (hu : (u:ZMod p) = w - (1-2*(v:ZMod p))⁻¹) :
    imageAt p v hv P = -w := by
  have h' : G P (t v) = H u v := by
    rw [hT,norm_Q,norm_Q]
    simp only [Q,H,r,t]
    ring
  have hh := congrArg (Int.cast : ℤ → ZMod p) h'
  simp only [G,t,H] at hh
  push_cast at hh
  rw [hv,hu] at hh
  change (P.re : ZMod p) + v*P.im = -w
  apply mul_left_cancel₀ ht
  have hi := mul_inv_cancel₀ ht
  linear_combination hh + hi - 2*(P.im:ZMod p)*hv

private lemma one3 (x y : ZMod 3) : Q x y = (2*x+y)^2 := by
  have h : ∀ a b : ZMod 3, Q a b = (2*a+b)^2 := by decide
  exact h _ _

theorem force {p : ℕ} [Fact p.Prime] (hp : 5 < p) (m : ℤ) (v w : ZMod p)
    (hv : v^2-v+4=0) (ht : 1-2*v ≠ 0) (hw : w^3+3*w+(m:ZMod p)=0) :
    ∃ A B z : ℤ, Q A B = z^3+3*z+m ∧ ((Q A B : ℤ) : ZMod 3)=1 ∧
      (A:ZMod p)+v*B=0 := by
  obtain ⟨u,V,hu,hv',hj,h3⟩ := choose hp m (w - (1-2*v)⁻¹) v
  subst v
  obtain ⟨P,hR,hT,hL⟩ := makeP m u V hj
  let W := cubic (m:O) P (r u V) (t V)
  let z := P.norm - m*G (r u V) (t V)
  have hnorm : Q W.re W.im = z^3+3*z+m := by
    rw [← norm_Q]
    exact norm_identity m P _ _ hR hT
  refine ⟨W.re,W.im,z,hnorm,?_,?_⟩
  · have hZ : (z:ZMod 3) = ((L m u V : ℤ):ZMod 3)^2 - (m:ZMod 3)*(D u V:ℤ) := by
      unfold z
      rw [norm_Q,← hL]
      have he : G (r u V) (t V) = D u V := by simp only [G,r,t,D]; ring
      rw [he]
      unfold Q
      push_cast
      rw [show (P.re:ZMod 3)^2 + P.re*P.im + 4*(P.im:ZMod 3)^2 =
        (2*P.re+P.im)^2 from one3 _ _]
    rw [hnorm]
    push_cast
    have hcube : ∀ x : ZMod 3, x^3 + 3*x = x := by decide
    rw [hcube,hZ]
    exact h3
  · have hr : imageAt p V hv (r u V) = 1 := by
      change ((1-u*V : ℤ):ZMod p) + V*u = 1
      push_cast
      ring
    have ht' : imageAt p V hv (t V) = 0 := by
      change ((-V : ℤ):ZMod p) + V*((1 : ℤ):ZMod p) = 0
      push_cast
      ring
    exact cubic_at hv hw (imageP hT hv ht hu) hr ht'

end Jagy

namespace Jagy

private theorem qmul (A B a b : ℤ) :
    Q (A*(a+b)+4*B*b) (B*a-A*b) = Q A B * Q a b := by
  unfold Q
  ring

private lemma finish3 (A B : ℤ) (hQ : ((Q A B : ℤ) : ZMod 3) = 1) (hb : (B : ZMod 3) ≠ 0) :
    ∃ x y : ℤ, 4*x^2+3*x*y+9*y^2=Q A B := by
  have aux : ∀ r s : ZMod 3, Q r s = 1 → s ≠ 0 → r = 0 ∨ r+s = 0 := by decide
  unfold Q at hQ
  push_cast at hQ
  rcases aux A B hQ hb with h|h
  · obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A 3).mp h
    refine ⟨B,y,?_⟩
    rw [hy]
    norm_num [Q]
    <;> ring
  · rw [← Int.cast_add] at h
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A+B) 3).mp h
    have he : A = 3*y-B := by omega
    refine ⟨-B,y,?_⟩
    rw [he]
    unfold Q
    ring

private lemma not_zero3 : ∀ a b A : ZMod 3, Q a b ≠ 0 → b ≠ 0 → Q A 0 = 1 →
    -b*(A*(a+b)) + a*(-A*b) ≠ 0 := by decide

/-- If the cubic norm is scalar modulo three, switch the chosen prime to its conjugate. -/
theorem rotate {p : ℕ} {a b A B : ℤ} {v : ZMod p}
    (hp : 0 < p) (hq : Q a b = (p:ℤ))
    (hp3 : ((Q a b : ℤ) : ZMod 3) ≠ 0) (hb : (b:ZMod 3) ≠ 0)
    (hv : v^2-v+4=0) (ha : (a:ZMod p)+v*b=0) (hA : (A:ZMod p)+v*B=0)
    (hQ : ((Q A B : ℤ) : ZMod 3) = 1) :
    ∃ x y : ℤ, 4*x^2+3*x*y+9*y^2=Q A B := by
  by_cases hB : (B:ZMod 3) ≠ 0
  · exact finish3 A B hQ hB
  push Not at hB
  have hu : (p : ℤ) ∣ A*(a+b)+4*B*b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq_neg_of_add_eq_zero_left hA, eq_neg_of_add_eq_zero_left ha]
    linear_combination ((B:ZMod p)*b)*hv
  have hw : (p : ℤ) ∣ B*a-A*b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq_neg_of_add_eq_zero_left hA, eq_neg_of_add_eq_zero_left ha]
    ring
  obtain ⟨U,hU⟩ := hu
  obtain ⟨V,hV⟩ := hw
  have hh := qmul A B a b
  rw [hU,hV,hq] at hh
  have hp0 : (p:ℤ) ≠ 0 := by omega
  have hUV : Q U V * (p:ℤ) = Q A B := by
    apply mul_left_cancel₀ hp0
    unfold Q at hh ⊢
    linear_combination hh
  have hnew : Q (U*(a+b)+4*V*b) (V*a-U*b) = Q A B := by
    rw [qmul,hq,hUV]
  have hn : ((V*a-U*b : ℤ) : ZMod 3) ≠ 0 := by
    have h1 := congrArg (fun x : ℤ => (x:ZMod 3)) hU
    have h2 := congrArg (fun x : ℤ => (x:ZMod 3)) hV
    change ((_ : ℤ) : ZMod 3) = ((_ : ℤ) : ZMod 3) at h1 h2
    unfold Q at hp3 hQ
    push_cast at h1 h2 hp3 hQ ⊢
    rw [hB] at h1 h2 hQ
    intro hc
    apply not_zero3 a b A hp3 hb hQ
    linear_combination - (b:ZMod 3)*h1 + (a:ZMod 3)*h2 + (p:ZMod 3)*hc
  rw [← hnew]
  exact finish3 _ _ (by rw [hnew]; exact hQ) hn

end Jagy

/-! A small positive multiple of a norm in each prescribed residue class. -/
namespace Jagy
namespace Oriented

def Good (n : ℕ) := n.Coprime 30
instance (n : ℕ) : Decidable (Good n) := inferInstanceAs (Decidable (n.Coprime 30))

variable {n : ℕ}

lemma Good.pos (hn : Good n) : 0 < n := by
  by_contra! h
  have : n = 0 := by omega
  subst n
  exact (by decide : ¬Good 0) hn

lemma Good.unit2 (hn : Good n) : IsUnit (2 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr
    (Nat.Coprime.symm <| Nat.Coprime.of_dvd_right (by decide : 2 ∣ 30) hn)

lemma Good.unit3 (hn : Good n) : IsUnit (3 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 3 n).mpr
    (Nat.Coprime.symm <| Nat.Coprime.of_dvd_right (by decide : 3 ∣ 30) hn)

lemma Good.n3 (hn : Good n) : (n : ZMod 3) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime n 3).mpr
    (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 30) hn)).ne_zero

lemma Good.odd (hn : Good n) : n % 2 = 1 := by
  have hu := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 30) (show n.Coprime 30 from hn)
  exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hu)

def root {R : Type} [CommRing R] (r : R) := r^2-r+4=0
instance {R : Type} [CommRing R] [DecidableEq R] (r : R) :
    Decidable (root r) := inferInstanceAs (Decidable (r^2-r+4=0))

lemma qBound (a b : ℤ) : 3*a^2 + 12*b^2 ≤ 4*Q a b := by
  unfold Q
  nlinarith [sq_nonneg (a+2*b)]

lemma qPos {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < Q a b := by
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, qBound a b]
  · nlinarith [sq_pos_of_ne_zero h, qBound a b]

private lemma box {c : ℕ} (x y : Fin (c.sqrt + 1)) :
    ((x.val:ℤ)-y.val)^2 ≤ c := by
  have h1 : (x.val:ℤ) - y.val ≤ c.sqrt := by omega
  have h2 : -(c.sqrt:ℤ) ≤ (x.val:ℤ) - y.val := by omega
  have H : (c.sqrt:ℤ) * c.sqrt ≤ c := by exact_mod_cast Nat.sqrt_le c
  nlinarith

private lemma size (n : ℕ) :
    n < ((2*n).sqrt+1) * ((n/2).sqrt+1) := by
  have ha := Nat.lt_succ_sqrt' (2*n)
  have hb : n/2 < ((n/2).sqrt+1)^2 := Nat.lt_succ_sqrt' (n/2)
  have hc : n < 2*((n/2).sqrt+1)^2 := by omega
  by_contra! h
  have h' := Nat.mul_le_mul h h
  nlinarith only [h', Nat.mul_lt_mul_of_lt_of_lt ha hc]

lemma dividesQ {r : ZMod n} (hr : root r) {a b : ℤ} (h : (a:ZMod n)+b*r=0) :
    (n:ℤ) ∣ Q a b := by
  unfold root at hr
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Q
  push_cast
  rw [eq_neg_of_add_eq_zero_left h]
  linear_combination (b:ZMod n)^2 * hr

lemma small (hn : Good n) {r : ZMod n} (hr : root r) :
    ∃ a b : ℤ, (a:ZMod n)+b*r=0 ∧
      (Q a b = n ∨ Q a b = 2*n ∨ Q a b = 3*n ∨ Q a b = 4*n) := by
  have hp := hn.pos
  let : NeZero n := ⟨hp.ne'⟩
  let f : Fin ((2*n).sqrt+1) × Fin ((n/2).sqrt+1) → ZMod n :=
    fun z => z.1.val + z.2.val * r
  obtain ⟨⟨i,j⟩,⟨k,l⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact size n)
  let a : ℤ := (i.val:ℤ)-k.val
  let b : ℤ := (j.val:ℤ)-l.val
  have hnz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hne
    dsimp [a,b] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  have hv : (a:ZMod n) + b*r = 0 := by
    dsimp [a,b]
    push_cast
    dsimp [f] at he
    linear_combination he
  have ha : a^2 ≤ 2*(n:ℤ) := by simpa [a] using box i k
  have hb : 4*b^2 < 2*(n:ℤ) := by
    have h : b^2 ≤ ((n/2 : ℕ) : ℤ) := box j l
    have := hn.odd
    omega
  have lo := qPos hnz
  have hi : Q a b < 5*(n:ℤ) := by
    unfold Q
    nlinarith [sq_nonneg (a-2*b)]
  obtain ⟨q,hq⟩ := dividesQ hr hv
  have hq1 : 0 < q := by nlinarith
  have hq2 : q < 5 := by nlinarith
  refine ⟨a,b,hv,?_⟩
  interval_cases q <;> omega

end Oriented
end Jagy

namespace Jagy.Oriented

def g (n : ℕ) : ℤ := if (n:ZMod 3) = 1 then 1 else 2

variable {n : ℕ} {r : ZMod n}

structure Rep (r : ZMod n) (a b : ℤ) : Prop where
  hv : (a:ZMod n)+b*r=0
  hq : Q a b = g n * (n:ℤ)
  hpar : g n ∣ a

lemma g_cases (n : ℕ) : g n = 1 ∨ g n = 2 := by unfold g; split <;> simp

lemma g_cast (hn : Good n) : ((g n:ℤ) : ZMod 3) = n := by
  have h : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → (2:ZMod 3) = x := by decide
  unfold g
  split
  · simp_all
  · simpa using h _ hn.n3 (by assumption)

lemma q3 (a b : ℤ) : ((Q a b:ℤ) : ZMod 3) = ((a:ZMod 3)-b)^2 := by
  unfold Q
  push_cast
  exact (by decide : ∀ x y : ZMod 3, x^2+x*y+4*y^2=(x-y)^2) a b

lemma q3_one {a b : ℤ} (h : ((Q a b:ℤ) : ZMod 3) ≠ 0) :
    ((Q a b:ℤ) : ZMod 3) = 1 := by
  rw [q3] at *
  exact (by decide : ∀ x : ZMod 3, x^2 ≠ 0 → x^2=1) _ h

lemma g_eq_one {a b : ℤ} (hn : Good n) (hq : Q a b = n) : g n = 1 := by
  have h := q3_one (a:=a) (b:=b) (by simpa [hq] using hn.n3)
  rw [hq, Int.cast_natCast] at h
  simp [g,h]

lemma g_eq_two {a b : ℤ} (hn : Good n) (hq : Q a b = 2*n) : g n = 2 := by
  have h0 : ((Q a b:ℤ) : ZMod 3) ≠ 0 := by
    rw [hq]
    push_cast
    exact mul_ne_zero (by decide) hn.n3
  have h := q3_one h0
  rw [hq] at h
  push_cast at h
  have hn1 : (n:ZMod 3) ≠ 1 := by intro he; rw [he] at h; exact (by decide : ¬ (2:ZMod 3)*1=1) h
  simp [g,hn1]

lemma at_one (hn : Good n) {a b : ℤ} (h : (a:ZMod n)+b*r=0) (hq : Q a b = n) :
    ∃ c d : ℤ, Rep r c d := by
  have hg := g_eq_one hn hq
  exact ⟨a,b,h,by rw [hg,one_mul,hq],by rw [hg];simp⟩

lemma at_two (hn : Good n) (hr : root r) {a b : ℤ}
    (h : (a:ZMod n)+b*r=0) (hq : Q a b = 2*n) :
    ∃ c d : ℤ, Rep r c d := by
  have hg := g_eq_two hn hq
  by_cases ha : 2 ∣ a
  · exact ⟨a,b,h,by rw [hg,hq],by rwa [hg]⟩
  have hab : 2 ∣ a+b := by
    have hh : ((Q a b:ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hq]
      exact dvd_mul_right _ _
    have h' : (a:ZMod 2) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ha
    have aux : ∀ x y : ZMod 2, Q x y = 0 → x ≠ 0 → x+y=0 := by decide
    unfold Q at hh
    push_cast at hh
    rw [← show ((2:ℕ):ℤ) = 2 from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add]
    exact aux _ _ hh h'
  obtain ⟨k,hk⟩ := hab
  have he : a = 2*k-b := by omega
  subst a
  refine ⟨-2*b,k,?_,?_,by rw [hg];omega⟩
  · apply hn.unit2.mul_right_inj.mp
    unfold root at hr
    push_cast at h ⊢
    linear_combination r*h - (b:ZMod n)*hr
  · unfold Q at hq ⊢
    rw [hg]
    linear_combination hq

lemma at_three (hn : Good n) (hr : root r) {a b : ℤ}
    (h : (a:ZMod n)+b*r=0) (hq : Q a b = 3*n) :
    ∃ c d : ℤ, Rep r c d := by
  have hh : ((Q a b:ℤ) : ZMod 3) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hq]
    exact dvd_mul_right _ _
  rw [q3, sq_eq_zero_iff, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  obtain ⟨k,hk⟩ := hh
  have he : a = b+3*k := by omega
  subst a
  apply at_two hn hr (a:=k-b) (b:=k+b)
  · apply hn.unit3.mul_right_inj.mp
    unfold root at hr
    push_cast at h ⊢
    linear_combination (1+r)*h - (b:ZMod n)*hr
  · unfold Q at hq ⊢
    linarith only [hq]

lemma at_four (hn : Good n) (hr : root r) {a b : ℤ}
    (h : (a:ZMod n)+b*r=0) (hq : Q a b = 4*n) :
    ∃ c d : ℤ, Rep r c d := by
  have hu : IsUnit (4:ZMod n) := by rw [show (4:ZMod n) = 2*2 by ring]; exact hn.unit2.mul hn.unit2
  have hd : (4:ℤ) ∣ a ∨ (4:ℤ) ∣ a+b ∨ (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b := by
    have hh : ((Q a b:ℤ) : ZMod 4) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hq]
      exact dvd_mul_right _ _
    have aux : ∀ x y : ZMod 4, Q x y = 0 →
        x = 0 ∨ x+y = 0 ∨ 2*x = 0 ∧ 2*y = 0 := by decide
    unfold Q at hh
    push_cast at hh
    have h' := aux _ _ hh
    rw [← Int.cast_add, ← show ((2:ℤ) : ZMod 4) = 2 from by norm_num,
        ← Int.cast_mul, ← Int.cast_mul] at h'
    simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    omega
  unfold root at hr
  rcases hd with ⟨k,hk⟩ | ⟨k,hk⟩ | ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  · subst a
    apply at_one hn (a:=k+b) (b:=-k)
    · apply hu.mul_right_inj.mp
      push_cast at h ⊢
      linear_combination (1-r)*h + (b:ZMod n)*hr
    · unfold Q at hq ⊢
      linarith only [hq]
  · have he : a = 4*k-b := by omega
    subst a
    apply at_one hn (a:=-b) (b:=k)
    · apply hu.mul_right_inj.mp
      push_cast at h ⊢
      linear_combination r*h - (b:ZMod n)*hr
    · unfold Q at hq ⊢
      linarith only [hq]
  · subst a b
    apply at_one hn (a:=k) (b:=l)
    · apply hn.unit2.mul_right_inj.mp
      push_cast at h ⊢
      linear_combination h
    · unfold Q at hq ⊢
      linarith only [hq]

theorem exists_rep (hn : Good n) (hr : root r) : ∃ a b : ℤ, Rep r a b := by
  obtain ⟨a,b,h,hq⟩ := small hn hr
  rcases hq with hq|hq|hq|hq
  · exact at_one hn h hq
  · exact at_two hn hr h hq
  · exact at_three hn hr h hq
  · exact at_four hn hr h hq

end Jagy.Oriented

/-! Uniqueness, and the direction in the ring of dual numbers modulo three. -/

namespace Jagy.Oriented

variable {n : ℕ} {r : ZMod n} {a b c d : ℤ}

lemma Rep.gpos (h : Rep r a b) (hn : Good n) : 0 < Q a b := by
  rw [h.hq]
  have hp := hn.pos
  rcases g_cases n with hg|hg <;> rw [hg] <;> positivity

lemma Rep.mod3 (h : Rep r a b) (hn : Good n) : ((Q a b:ℤ):ZMod 3) = 1 := by
  rw [h.hq, Int.cast_mul,g_cast hn, Int.cast_natCast]
  exact (by decide : ∀ x : ZMod 3, x ≠ 0 → x*x=1) _ hn.n3

lemma Rep.sgn (hn : Good n) (h : Rep r a b) (k : Rep r c d) :
    (a = c ∧ b = d) ∨ (a = -c ∧ b = -d) := by
  let U := a*(c+d)+4*b*d
  let V := b*c-a*d
  have hv : (n:ℤ) ∣ V := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    dsimp [V]
    push_cast
    linear_combination (b:ZMod n)*k.hv - (d:ZMod n)*h.hv
  have hq : Q U V = Q a b * Q c d := by unfold Q U V;ring
  have hh : Q a b = Q c d := by rw [h.hq,k.hq]
  have hp : (0:ℤ) < n := by exact_mod_cast hn.pos
  have hV : V = 0 := by
    have H := qBound U V
    rw [hq,h.hq,k.hq] at H
    obtain ⟨t,ht⟩ := hv
    rcases g_cases n with hg|hg
    · rw [hg] at H
      have he : t = 0 := by
        by_contra hn'
        have ht' : 1 ≤ t^2 := by nlinarith [sq_pos_of_ne_zero hn']
        rw [ht] at H
        nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg (n:ℤ))]
      rw [ht,he,mul_zero]
    · rw [hg] at H
      have h2 : 2 ∣ V := by
        have ha := h.hpar
        have hc := k.hpar
        rw [hg] at ha hc
        exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_left ha _)
      have ht' : t^2 < 4 := by
        by_contra! hc
        rw [ht] at H
        nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (n:ℤ))]
      have ht1 : -1 ≤ t := by nlinarith
      have ht2 : t ≤ 1 := by nlinarith
      have := hn.odd
      interval_cases t <;> omega
  have hu : U = Q c d ∨ U = -Q c d := by
    rw [hV,hh] at hq
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa [Q,pow_two] using hq
  have h1 : a*Q c d = c*U-4*d*V := by unfold Q U V;ring
  have h2 : b*Q c d = d*U+(c+d)*V := by unfold Q U V;ring
  rw [hV] at h1 h2
  have hnq := (k.gpos hn).ne'
  rcases hu with hu|hu
  · rw [hu] at h1 h2
    left
    exact ⟨mul_right_cancel₀ hnq (by simpa using h1),mul_right_cancel₀ hnq (by simpa using h2)⟩
  · rw [hu] at h1 h2
    right
    exact ⟨mul_right_cancel₀ hnq (by simpa using h1),mul_right_cancel₀ hnq (by simpa using h2)⟩

def delta (a b : ZMod 3) := b*(a-b)
def angle (n : ℕ) (a b : ℤ) := delta a b + 1 - (g n:ZMod 3)
def T (x : ZMod 3) : ℤ := if x = 0 then 2 else -1

lemma T_neg (x : ZMod 3) : T (-x) = T x := by simp [T]
lemma T_add : ∀ x y : ZMod 3, T (x+y) + T (x-y) = T x * T y := by decide

lemma angle_unique (hn : Good n) (h : Rep r a b) (k : Rep r c d) :
    angle n a b = angle n c d := by
  rcases Rep.sgn hn h k with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1,h2]
  · unfold angle delta
    rw [h1,h2]
    push_cast
    ring

noncomputable def rho (r : ZMod n) : ZMod 3 := by
  classical
  exact if h : ∃ a b : ℤ, Rep r a b then
    angle n h.choose h.choose_spec.choose else 0

lemma Rep.rho_eq (h : Rep r a b) (hn : Good n) : rho r = angle n a b := by
  have he : ∃ a b : ℤ, Rep r a b := ⟨a,b,h⟩
  rw [rho,dif_pos he]
  exact angle_unique hn he.choose_spec.choose_spec h

lemma Rep.angle_one (h : Rep r a b) (hn : Good n) (hg : g n = 1) :
    T (rho r) = T (b:ZMod 3) := by
  rw [h.rho_eq hn,angle,hg,Int.cast_one,add_sub_cancel_right]
  have hm := h.mod3 hn
  rw [q3] at hm
  exact (by decide : ∀ x y : ZMod 3, (x-y)^2=1 → T (delta x y)=T y) a b hm

end Jagy.Oriented

/-! The normalized direction respects the Chinese remainder theorem. -/
namespace Jagy.Oriented

variable {m n : ℕ} {a b c d : ℤ}

lemma good_mul : Good (m*n) ↔ Good m ∧ Good n := Nat.coprime_mul_iff_left

lemma g_mul (hm : Good m) (hn : Good n) :
    g (m*n) = if g m = g n then 1 else 2 := by
  have ht := g_cast (good_mul.mpr ⟨hm,hn⟩)
  rw [Nat.cast_mul, ← g_cast hm, ← g_cast hn] at ht
  rcases g_cases m with h|h <;> rcases g_cases n with k|k <;>
    rcases g_cases (m*n) with l|l <;>
    rw [h,k,l] at ht ⊢ <;> first | decide | revert ht; decide

lemma norm_mult (a b c d : ℤ) :
    Q (a*c-4*b*d) (a*d+b*c+b*d) = Q a b * Q c d := by unfold Q;ring

lemma direction_mult (a b c d : ℤ) (hu : ((Q a b:ℤ):ZMod 3)=1)
    (hv : ((Q c d:ℤ):ZMod 3)=1) :
    delta ((a*c-4*b*d:ℤ):ZMod 3) ((a*d+b*c+b*d:ℤ):ZMod 3) =
    delta a b + delta c d := by
  unfold Q at hu hv
  push_cast at hu hv ⊢
  exact (by decide : ∀ x y z t : ZMod 3, Q x y = 1 → Q z t = 1 →
    delta (x*z-4*y*t) (x*t+y*z+y*t) = delta x y + delta z t) a b c d hu hv

lemma direction_w (a b : ℤ) (h : ((Q a b:ℤ):ZMod 3)=1) :
    delta ((-4*b:ℤ):ZMod 3) ((a+b:ℤ):ZMod 3) = delta a b - 1 := by
  unfold Q at h
  push_cast at h ⊢
  exact (by decide : ∀ x y : ZMod 3, Q x y = 1 →
      delta (-4*y) (x+y) = delta x y - 1) a b h

lemma evalL {r : ZMod m} (hr : root r) (h : (a:ZMod m)+b*r=0) (c d : ℤ) :
    (((a*c-4*b*d:ℤ):ZMod m) + ((a*d+b*c+b*d:ℤ):ZMod m) * r) = 0 := by
  unfold root at hr
  push_cast
  linear_combination ((c:ZMod m)+d*r)*h - (b:ZMod m)*d*hr

lemma crt_product {r : ZMod (m*n)} (hr : root r) (h : m.Coprime n)
    (h₁ : Rep ((ZMod.chineseRemainder h) r).1 a b)
    (h₂ : Rep ((ZMod.chineseRemainder h) r).2 c d) :
    (((a*c-4*b*d:ℤ):ZMod (m*n)) + ((a*d+b*c+b*d:ℤ):ZMod (m*n)) * r) = 0 := by
  let f := ZMod.chineseRemainder h
  have he : root (f r) := by
    unfold root at *
    simpa [map_ofNat] using congrArg f hr
  have he₁ : root (f r).1 := by
    unfold root at *
    simpa using congrArg Prod.fst he
  have he₂ : root (f r).2 := by
    unfold root at *
    simpa using congrArg Prod.snd he
  apply f.injective
  rw [map_add,map_mul,map_intCast,map_intCast,map_zero]
  apply Prod.ext
  · exact evalL he₁ h₁.hv c d
  · have h' := evalL he₂ h₂.hv a b
    rw [show c*a-4*d*b = a*c-4*b*d by ring,
        show c*b+d*a+d*b = a*d+b*c+b*d by ring] at h'
    exact h'

lemma omega_cancel {r : ZMod n} (hn : Good n) (hr : root r) {x y : ℤ}
    (h : ((-4*y:ℤ):ZMod n)+((x+y:ℤ):ZMod n)*r=0) :
    (x:ZMod n) + (y:ZMod n)*r=0 := by
  have hu : IsUnit (4:ZMod n) := by
    rw [show (4:ZMod n) = 2*2 by ring]
    exact hn.unit2.mul hn.unit2
  apply hu.mul_right_inj.mp
  push_cast at h
  unfold root at hr
  linear_combination (1-r)*h + ((x:ZMod n)+y)*hr

lemma omega_norm (x y : ℤ) : Q (-4*y) (x+y) = 4*Q x y := by unfold Q;ring

lemma rho_mul_rep (hm : Good m) (hn : Good n) {r : ZMod (m*n)}
    (hr : root r) (h : m.Coprime n)
    (h₁ : Rep ((ZMod.chineseRemainder h) r).1 a b)
    (h₂ : Rep ((ZMod.chineseRemainder h) r).2 c d) :
    rho r = rho ((ZMod.chineseRemainder h) r).1 + rho ((ZMod.chineseRemainder h) r).2 := by
  have ht := good_mul.mpr ⟨hm,hn⟩
  have he := crt_product hr h h₁ h₂
  have hq := norm_mult a b c d
  rw [h₁.hq,h₂.hq] at hq
  have hd := direction_mult _ _ _ _ (h₁.mod3 hm) (h₂.mod3 hn)
  rw [h₁.rho_eq hm,h₂.rho_eq hn]
  have hg := g_mul hm hn
  have ha := h₁.hpar
  have hc := h₂.hpar
  by_cases htwo : g m = 2 ∧ g n = 2
  · obtain ⟨hg1,hg2⟩ := htwo
    rw [hg1] at ha
    rw [hg2] at hc
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hc
    let y := b*d-u*v
    let x := a*d+b*c+b*d-y
    have hX : a*c-4*b*d = -4*y := by rw [hu,hv];unfold y;ring
    have hY : a*d+b*c+b*d = x+y := by unfold x;ring
    rw [hX,hY] at he hd hq
    rw [omega_norm,hg1,hg2] at hq
    simp [hg1,hg2] at hg
    have hw : Rep r x y := by
      refine ⟨omega_cancel ht hr he,?_,by rw [hg];simp⟩
      rw [hg,Nat.cast_mul]
      linarith only [hq]
    rw [direction_w _ _ (hw.mod3 ht)] at hd
    rw [hw.rho_eq ht]
    unfold angle
    rw [hg,hg1,hg2]
    push_cast
    have ht3 : (3 : ZMod 3) = 0 := by decide
    linear_combination hd + ht3
  · have hf : g (m*n) = g m*g n ∧ g (m*n) = g m + g n - 1 := by
      rw [hg]
      rcases g_cases m with i|i <;> rcases g_cases n with j|j <;>
        rw [i,j] at htwo ⊢ <;> first | decide | exfalso; exact htwo (by decide)
    have hw : Rep r (a*c-4*b*d) (a*d+b*c+b*d) := by
      refine ⟨he,?_,?_⟩
      · rw [hq,hf.1,Nat.cast_mul]
        ring
      · rw [hf.1]
        apply dvd_sub (mul_dvd_mul ha hc)
        apply dvd_mul_of_dvd_left
        apply dvd_mul_of_dvd_left
        rw [← hf.1]
        rcases g_cases (m*n) with hi|hi <;> rw [hi] <;> decide
    rw [hw.rho_eq ht]
    unfold angle
    rw [hf.2,hd]
    push_cast
    ring

end Jagy.Oriented

/-! The real coefficient of an oriented root sum is multiplicative. -/

namespace Jagy.Oriented

variable {n m : ℕ} {r : ZMod n}

lemma root_compl (hr : root r) : root (1-r) := by
  unfold root at *
  linear_combination hr

lemma rho_compl (hn : Good n) (hr : root r) : rho (1-r) = -rho r := by
  obtain ⟨a,b,h⟩ := exists_rep hn hr
  have hq := h.hq
  have hu := h.mod3 hn
  have hv := h.hv
  rw [h.rho_eq hn]
  rcases g_cases n with hg|hg
  · have h' : Rep (1-r) (a+b) (-b) := by
      refine ⟨?_,?_,by rw [hg];simp⟩
      · push_cast
        linear_combination hv
      · unfold Q at hq ⊢
        linear_combination hq
    rw [h'.rho_eq hn]
    unfold angle
    unfold Q at hu
    rw [hg]
    push_cast at hu ⊢
    exact (by decide : ∀ x y : ZMod 3, Q x y = 1 →
      delta (x+y) (-y) + 1 - 1 = -(delta x y + 1 - 1)) a b hu
  · have ha := h.hpar
    rw [hg] at ha
    obtain ⟨k,hk⟩ := ha
    subst a
    have h' : Rep (1-r) (2*b) k := by
      refine ⟨?_,?_,by rw [hg];omega⟩
      · apply hn.unit2.mul_right_inj.mp
        push_cast at hv ⊢
        unfold root at hr
        linear_combination (1-r)*hv + (b:ZMod n)*hr
      · unfold Q at hq ⊢
        linear_combination hq
    rw [h'.rho_eq hn]
    unfold angle
    unfold Q at hu
    rw [hg]
    push_cast at hu ⊢
    exact (by decide : ∀ x y : ZMod 3, Q (2*x) y = 1 →
      delta (2*y) x + 1 - 2 = -(delta (2*x) y + 1 - 2)) k b hu

def Roots (n : ℕ) := {r : ZMod n // Good n ∧ root r}

instance (n : ℕ) : Fintype (Roots n) := by
  by_cases h : n = 0
  · subst n
    let : IsEmpty (Roots 0) := ⟨fun r => (by decide : ¬Good 0) r.2.1⟩
    exact Fintype.ofIsEmpty
  · let : NeZero n := ⟨h⟩
    unfold Roots
    infer_instance

def Roots.flip (r : Roots n) : Roots n := ⟨1-r.val,r.2.1,root_compl r.2.2⟩

def Roots.perm (n : ℕ) : Equiv.Perm (Roots n) :=
  Function.Involutive.toPerm Roots.flip (by
    intro r
    apply Subtype.ext
    exact sub_sub_cancel 1 r.val)

lemma root_crt (h : m.Coprime n) (r : ZMod (m*n)) :
    root r ↔ root ((ZMod.chineseRemainder h) r).1 ∧ root ((ZMod.chineseRemainder h) r).2 := by
  let f := ZMod.chineseRemainder h
  change root r ↔ root (f r).1 ∧ root (f r).2
  unfold root
  rw [← f.injective.eq_iff, map_add,map_sub,map_pow,map_ofNat,map_zero]
  exact Prod.ext_iff

def Roots.crt (h : m.Coprime n) : Roots (m*n) ≃ Roots m × Roots n where
  toFun r := (⟨((ZMod.chineseRemainder h) r.val).1,(good_mul.mp r.2.1).1,
      ((root_crt h _).mp r.2.2).1⟩,
      ⟨((ZMod.chineseRemainder h) r.val).2,(good_mul.mp r.2.1).2,
      ((root_crt h _).mp r.2.2).2⟩)
  invFun z := ⟨(ZMod.chineseRemainder h).symm (z.1.val,z.2.val),
      good_mul.mpr ⟨z.1.2.1,z.2.2.1⟩,by
        rw [root_crt h,RingEquiv.apply_symm_apply]
        exact ⟨z.1.2.2,z.2.2.2⟩⟩
  left_inv r := Subtype.ext <| (ZMod.chineseRemainder h).symm_apply_apply r.val
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (z.1.val,z.2.val))
    · exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (z.1.val,z.2.val))

lemma Roots.rho_mul (h : m.Coprime n) (r : Roots (m*n)) :
    rho r.val = rho ((Roots.crt h r).1.val) + rho ((Roots.crt h r).2.val) := by
  let x := (Roots.crt h r).1
  let y := (Roots.crt h r).2
  obtain ⟨a,b,hu⟩ := exists_rep x.2.1 x.2.2
  obtain ⟨c,d,hv⟩ := exists_rep y.2.1 y.2.2
  exact rho_mul_rep x.2.1 y.2.1 r.2.2 h hu hv

noncomputable def U (x : ZMod 3) : ℝ := (T x:ℝ)/2
noncomputable def A (n : ℕ) : ℝ := ∑ r : Roots n, U (rho r.val)

lemma U_add (x y : ZMod 3) : U (x+y)+U (x-y) = 2*(U x*U y) := by
  have ht := congrArg (fun k : ℤ => (k:ℝ)) (T_add x y)
  push_cast at ht
  unfold U
  linarith

lemma u_mean (x : ZMod 3) (n : ℕ) :
    ∑ r : Roots n, U (x+rho r.val) = ∑ r : Roots n, U x * U (rho r.val) := by
  have h : ∑ r : Roots n, U (x+rho r.val) = ∑ r : Roots n, U (x-rho r.val) := by
    apply Fintype.sum_equiv (Roots.perm n)
    intro r
    change U (x+rho r.val) = U (x-rho (1-r.val))
    rw [rho_compl r.2.1 r.2.2, sub_neg_eq_add]
  have hh : (∑ r : Roots n, U (x+rho r.val)) + (∑ r : Roots n, U (x-rho r.val)) =
      2 * ∑ r : Roots n, U x * U (rho r.val) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    exact U_add x (rho r.val)
  linarith

lemma A_mul (h : m.Coprime n) : A (m*n) = A m * A n := by
  calc
    _ = ∑ z : Roots m × Roots n, U (rho z.1.val+rho z.2.val) :=
      Fintype.sum_equiv (Roots.crt h) _ _ (fun r => congrArg U (Roots.rho_mul h r))
    _ = _ := by
      unfold A
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      exact u_mean (rho r.val) n

lemma A_bad (hn : ¬Good n) : A n = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  exact (hn r.2.1).elim

lemma A_one : A 1 = 1 := by
  let z : Roots 1 := ⟨0,by decide,by unfold root;exact Subsingleton.elim _ _⟩
  have h : Rep z.val 1 0 := ⟨by exact Subsingleton.elim _ _,by decide,by decide⟩
  have he : (Finset.univ : Finset (Roots 1)) = {z} := by
    ext x
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    exact Subtype.ext (Subsingleton.elim _ _)
  unfold A
  rw [he,Finset.sum_singleton,U,h.rho_eq z.2.1,show T (angle 1 1 0) = 2 by decide]
  norm_num

end Jagy.Oriented

namespace Jagy.Oriented

variable {p k n : ℕ}

lemma unit_pow {k : ℕ} (hp : p.Prime) (hk : 0 < k) (x : ZMod (p^k))
    (hx : ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : ¬p ∣ x.val := by
    intro hh
    apply hx
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hh
  have hc := (hp.coprime_iff_not_dvd.mpr h).symm.pow_right k
  simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc

lemma Roots.root_or (hp : p.Prime) (hk : 0 < k) (x y : Roots (p^k)) :
    x = y ∨ x = y.flip := by
  let f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hx := x.2.2
  have hy := y.2.2
  unfold root at hx hy
  have hprod : (x.val-y.val)*(x.val+y.val-1)=0 := by linear_combination hx - hy
  have hu : IsUnit (x.val-y.val) ∨ IsUnit (x.val+y.val-1) := by
    by_cases h : f (x.val-y.val) = 0
    · right
      apply unit_pow hp hk
      intro h0
      change f (x.val+y.val-1) = 0 at h0
      rw [map_sub] at h
      rw [map_sub,map_add,map_one] at h0
      have hq : (f x.val)^2 - f x.val + 4 = 0 := by simpa [map_ofNat] using congrArg f hx
      have hp0 : (15:ZMod p) = 0 := by
        linear_combination 4*hq - (2*f x.val - 1)*(h+h0)
      have hc : p.Coprime 15 :=
        Nat.Coprime.of_dvd_right (by decide : 15 ∣ 30)
          (Nat.Coprime.of_dvd_left (dvd_pow_self _ hk.ne') x.2.1)
      let : Fact p.Prime := ⟨hp⟩
      have h15 : IsUnit (15:ZMod p) := by simpa using (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
      exact h15.ne_zero hp0
    · exact Or.inl (unit_pow hp hk _ h)
  rcases hu with h|h
  · right
    have h' : x.val+y.val-1 = 0 := h.mul_right_inj.mp (by rw [mul_zero,hprod])
    apply Subtype.ext
    change x.val = 1-y.val
    linear_combination h'
  · left
    exact Subtype.ext (sub_eq_zero.mp (h.mul_left_inj.mp (by rw [zero_mul,hprod])))

lemma Roots.card_pow (hp : p.Prime) (hk : 0 < k) :
    Fintype.card (Roots (p^k)) ≤ 2 := by
  classical
  by_cases h : Nonempty (Roots (p^k))
  · obtain ⟨r⟩ := h
    have he : (Finset.univ : Finset (Roots (p^k))) ⊆ {r,r.flip} := by
      intro x _
      simpa using root_or hp hk x r
    exact (Finset.card_le_card he).trans Finset.card_le_two
  · have : IsEmpty (Roots (p^k)) := not_nonempty_iff.mp h
    simp

lemma U_bound (x : ZMod 3) : |U x| ≤ 1 := by unfold U T;split <;> norm_num

lemma A_le (n : ℕ) : |A n| ≤ (Fintype.card (Roots n) : ℝ) := by
  unfold A
  calc
    _ ≤ ∑ r : Roots n, |U (rho r.val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Roots n, (1:ℝ) := Finset.sum_le_sum fun _ _ => U_bound _
    _ = _ := by simp

lemma A_pow (hp : p.Prime) (hk : 0 < k) : |A (p^k)| ≤ 2 :=
  (A_le _).trans (by exact_mod_cast Roots.card_pow hp hk)

end Jagy.Oriented

/-! Absolute convergence and the Euler product for either of the real sums. -/
namespace Jagy.Oriented
open ArithmeticFunction

noncomputable def term (s : ℝ) (n : ℕ) := 1 / (n:ℝ)^s
noncomputable def L (f : ℕ → ℝ) (s : ℝ) := ∑' n, f n * term s n
noncomputable def E (f : ℕ → ℝ) (s : ℝ) (p : Nat.Primes) :=
  ∑' j : ℕ, f (p.val^j) * term s (p.val^j)

lemma term_nonneg (s : ℝ) (n : ℕ) : 0 ≤ term s n := by unfold term;positivity
lemma term_one (s : ℝ) : term s 1 = 1 := by simp [term]
lemma term_mul (s : ℝ) (m n : ℕ) : term s (m*n) = term s m * term s n := by
  unfold term
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  simp [mul_comm]
lemma term_pow (s : ℝ) (n j : ℕ) : term s (n^j) = (term s n)^j := by
  induction j with
  | zero => simp [term_one]
  | succ j ih => rw [pow_succ,term_mul,ih,pow_succ]

abbrev DIndex := Σ n : ℕ, ↥(n.divisors)
def dpair (x : DIndex) := (x.2.val,x.1/x.2.val)

lemma dpair_mul (x : DIndex) : (dpair x).1 * (dpair x).2 = x.1 :=
  Nat.mul_div_cancel' (Nat.mem_divisors.mp x.2.2).1

lemma dpair_inj : Function.Injective dpair := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  have he : n = m := (dpair_mul ⟨n,a⟩).symm.trans
    ((congrArg (fun z : ℕ × ℕ => z.1*z.2) h).trans (dpair_mul ⟨m,b⟩))
  subst m
  have hb : a = b := Subtype.ext (congrArg Prod.fst h)
  rw [hb]

lemma sum_term {s : ℝ} (hs : 1 < s) : Summable (term s) :=
  Real.summable_one_div_nat_rpow.mpr hs

lemma sum_tau {s : ℝ} (hs : 1 < s) : Summable fun n => (sigma 0 n:ℝ)*term s n := by
  have ht := sum_term hs
  have h := (ht.mul_of_nonneg ht (term_nonneg s) (term_nonneg s)).comp_injective dpair_inj
  have he : Summable (fun x : DIndex => term s x.1) := by
    refine h.congr fun x => ?_
    exact (term_mul s _ _).symm.trans (congrArg (term s) (dpair_mul x))
  refine he.sigma.congr fun n => ?_
  simp [tsum_fintype,sigma_zero_apply]

structure Coeff (f : ℕ → ℝ) : Prop where
  one : f 1 = 1
  mul : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m*f n
  bad : ∀ {n : ℕ}, ¬ Good n → f n = 0
  pow : ∀ {p k : ℕ}, p.Prime → 0 < k → |f (p^k)| ≤ 2

theorem coeff_A : Coeff A := ⟨A_one,A_mul,A_bad,A_pow⟩

namespace Coeff
variable {s : ℝ} {f : ℕ → ℝ}
lemma zero (h : Coeff f) : f 0 = 0 := h.bad (by decide)

lemma bound (h : Coeff f) (n : ℕ) : |f n| ≤ (sigma 0 n : ℝ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      rw [sigma_zero_apply_prime_pow hp]
      exact (h.pow hp hk).trans (by exact_mod_cast (show 2 ≤ k+1 by omega))
  | zero => simp [h.zero]
  | one => simp [h.one, sigma_zero_apply]
  | coprime m n _ _ hmn hm hn =>
      rw [h.mul hmn, abs_mul, isMultiplicative_sigma.map_mul_of_coprime hmn, Nat.cast_mul]
      exact mul_le_mul hm hn (abs_nonneg _) (by positivity)

lemma summable (h : Coeff f) (hs : 1 < s) : Summable fun n => f n * term s n := by
  refine (sum_tau hs).of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (term_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (h.bound n) (term_nonneg _ _)

lemma euler (h : Coeff f) (hs : 1 < s) : HasProd (E f s) (L f s) := by
  apply EulerProduct.eulerProduct_hasProd (f:=fun n => f n*term s n)
  · simp [h.one,term_one]
  · intro m n hmn
    rw [h.mul hmn,term_mul]
    ring
  · exact (h.summable hs).norm
  · simp [h.zero]

end Coeff
end Jagy.Oriented

namespace Jagy.Oriented
variable {s : ℝ} {p : Nat.Primes} {f : ℕ → ℝ}

lemma term_p_le (p : Nat.Primes) (hs : 1 < s) :
    term s p.val ≤ 1 / (p.val:ℝ) := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.2.one_lt
  exact one_div_le_one_div_of_le (by linarith) (Real.self_le_rpow_of_one_le hp.le hs.le)

lemma prime_seven (p : Nat.Primes) (hp : Good p.val) : 7 ≤ p.val := by
  have hx : ∀ k : Fin 7, k.val.Prime → ¬Good k.val := by decide
  by_contra! hh
  exact hx ⟨p.val,hh⟩ p.2 hp

lemma pterm_le (p : Nat.Primes) (hs : 1 < s) (hp : Good p.val) : term s p.val ≤ 1/7 := by
  have h : (7:ℝ) ≤ p.val := by exact_mod_cast prime_seven _ hp
  exact (term_p_le p hs).trans (one_div_le_one_div_of_le (by norm_num) h)

lemma Coeff.bad_E (hf : Coeff f) (p : Nat.Primes) (hp : ¬ Good p.val) (s : ℝ) :
    E f s p = 1 := by
  unfold E
  rw [tsum_eq_single 0]
  · simp [hf.one,term_one]
  · intro j hj
    have h : ¬Good (p.val^j) := fun H => hp (Nat.Coprime.of_dvd_left (dvd_pow_self _ hj) H)
    rw [hf.bad h,zero_mul]

lemma Coeff.E_expand (hf : Coeff f) (p : Nat.Primes) (hs : 1 < s) (hp : Good p.val) :
    |E f s p - 1 - f p.val * term s p.val| ≤ 3 * (term s p.val)^2 := by
  let t := term s p.val
  let F (j : ℕ) := f (p.val^j)*term s (p.val^j)
  have h0 : 0 ≤ t := term_nonneg _ _
  have hu : t ≤ 1/7 := pterm_le p hs hp
  have hl : t < 1 := by linarith
  have hg := summable_geometric_of_lt_one h0 hl
  have h2 := hg.mul_left (2*t^2)
  have hb : ∀ j : ℕ, ‖F (j+2)‖ ≤ 2*t^2 * t^j := by
    intro j
    rw [Real.norm_eq_abs]
    unfold F
    rw [abs_mul,abs_of_nonneg (term_nonneg _ _),term_pow]
    have hv := mul_le_mul_of_nonneg_right (hf.pow p.2 (by omega : 0 < j+2)) (pow_nonneg h0 (j+2))
    change |f (p.val^(j+2))| * t^(j+2) ≤ _
    rw [show 2*t^2*t^j = 2*t^(j+2) by rw [pow_add];ring]
    exact hv
  have hj : Summable fun j => F (j+2) := h2.of_norm_bounded hb
  have hF : Summable F := (summable_nat_add_iff 2).mp hj
  have hF1 : Summable fun j => F (j+1) := (summable_nat_add_iff 1).mpr hF
  have he : E f s p - 1 - f p.val * term s p.val = ∑' j, F (j+2) := by
    change (∑' j, F j) - 1 - _ = _
    rw [hF.tsum_eq_zero_add,hF1.tsum_eq_zero_add]
    have hx : F 0 = 1 := by simp [F,hf.one,term_one]
    have hy : F 1 = f p.val * term s p.val := by simp [F]
    rw [hx,hy]
    ring
  rw [he,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hj.norm).trans
  apply (hj.norm.tsum_le_tsum hb h2).trans
  rw [hg.tsum_mul_left,tsum_geometric_of_lt_one h0 hl,← div_eq_mul_inv]
  apply (div_le_iff₀ (by linarith : 0 < 1-t)).mpr
  change 2*t^2 ≤ 3*t^2*(1-t)
  nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1-3*t)]

lemma Coeff.E_close (hf : Coeff f) (p : Nat.Primes) (hs : 1 < s) (hp : Good p.val) :
    |E f s p - 1| ≤ 3*term s p.val := by
  let t := term s p.val
  have ht : 0 ≤ t := term_nonneg _ _
  have h := abs_le.mp (hf.E_expand p hs hp)
  have h' := hf.pow p.2 (by decide : 0 < 1)
  rw [pow_one] at h'
  have hx := mul_le_mul_of_nonneg_right h' ht
  have hy := pterm_le p hs hp
  have hm : 3*t^2 ≤ t := by change t ≤ _ at hy;nlinarith
  rw [abs_le]
  have hz : |f p.val * t| ≤ 2*t := by rwa [abs_mul,abs_of_nonneg ht]
  rw [abs_le] at hz
  dsimp [t] at *
  constructor <;> linarith

lemma Coeff.E_ge (hf : Coeff f) (p : Nat.Primes) (hs : 1 < s) : 1/2 ≤ E f s p := by
  by_cases h : Good p.val
  · linarith [(abs_le.mp (hf.E_close p hs h)).1,pterm_le p hs h]
  · rw [hf.bad_E _ h]
    norm_num

lemma Coeff.E_pos (hf : Coeff f) (p : Nat.Primes) (hs : 1 < s) : 0 < E f s p :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (hf.E_ge p hs)

lemma Coeff.L_nonneg (hf : Coeff f) (hs : 1 < s) : 0 ≤ L f s :=
  HasProd.nonneg (fun p => (hf.E_pos p hs).le) (hf.euler hs)

lemma lower_log {x : ℝ} (hx : 1/2 ≤ x) :
    x-1-2*(x-1)^2 ≤ Real.log x := by
  have hg : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hg)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hg.le
  rw [mul_sub,mul_inv_cancel₀ hg.ne'] at h'
  apply le_of_mul_le_mul_left _ hg
  nlinarith [mul_nonneg (sq_nonneg (x-1)) (by linarith : 0 ≤ 2*x-1)]

lemma Coeff.log_E (hf : Coeff f) (p : Nat.Primes) (hs : 1 < s) :
    |Real.log (E f s p) - f p.val * term s p.val| ≤ 21 * (1/(p.val:ℝ))^2 := by
  by_cases hp : Good p.val
  · have h₁ := abs_le.mp (hf.E_expand p hs hp)
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hf.E_close p hs hp) 2
    rw [sq_abs] at h₂
    have h₃ := pow_le_pow_left₀ (term_nonneg _ _) (term_p_le p hs) 2
    rw [abs_le]
    constructor
    · linarith [lower_log (hf.E_ge p hs)]
    · linarith [Real.log_le_sub_one_of_pos (hf.E_pos p hs)]
  · rw [hf.bad_E _ hp,hf.bad hp,Real.log_one,zero_mul,sub_zero,abs_zero]
    positivity

end Jagy.Oriented

/-! A comparison on finite sets of primes, with an error uniform in the exponent. -/
namespace Jagy.Oriented
open Filter Topology

abbrev PSet := Finset Nat.Primes

noncomputable def err (p : Nat.Primes) := (1/(p.val:ℝ))^2
noncomputable def R := ∑' p : Nat.Primes, err p

lemma err_sum : Summable err := by
  have h := (sum_term (by norm_num : (1:ℝ)<2)).subtype Nat.Prime
  refine h.congr fun p => ?_
  simp [Function.comp_def,term,err,Real.rpow_two]

lemma err_le (S : PSet) : ∑ p ∈ S, err p ≤ R :=
  err_sum.sum_le_tsum _ fun _ _ => sq_nonneg _

noncomputable def ps (f : ℕ → ℝ) (s : ℝ) (S : PSet) :=
  ∑ p ∈ S, f p.val * term s p.val

noncomputable def ep (f : ℕ → ℝ) (s : ℝ) (S : PSet) := ∏ p ∈ S, E f s p

variable {f : ℕ → ℝ} {s b : ℝ}

lemma Coeff.ep_pos (hf : Coeff f) (hs : 1 < s) (S : PSet) : 0 < ep f s S :=
  Finset.prod_pos (fun p _ => hf.E_pos p hs)

lemma Coeff.ep_limit (hf : Coeff f) (hs : 1 < s) :
    Tendsto (ep f s) atTop (𝓝 (L f s)) := hf.euler hs

lemma Coeff.ps_error (hf : Coeff f) (hs : 1 < s) (S : PSet) :
    |Real.log (ep f s S) - ps f s S| ≤ 21 * R := by
  unfold ep ps
  rw [Real.log_prod (fun p _ => (hf.E_pos p hs).ne'), ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (s:=S) (fun p _ => show _ ≤ 21 * err p from hf.log_E p hs)).trans <|
      by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (err_le S) (by norm_num)

lemma Coeff.upper (hf : Coeff f) (hs : 1 < s) (hb : L f s < b) :
    ∀ᶠ S : PSet in atTop, ps f s S ≤ Real.log b + 21*R := by
  filter_upwards [(hf.ep_limit hs).eventually_lt_const hb] with S h
  linarith [Real.log_lt_log (hf.ep_pos hs S) h, (abs_le.mp (hf.ps_error hs S)).1]

lemma Coeff.lower (hf : Coeff f) (hs : 1 < s) (hb : 0 < b) (hl : b < L f s) :
    ∀ᶠ S : PSet in atTop, Real.log b - 21*R ≤ ps f s S := by
  filter_upwards [(hf.ep_limit hs).eventually_const_lt hl] with S h
  linarith [Real.log_lt_log hb h,(abs_le.mp (hf.ps_error hs S)).2]

def BddL (f : ℕ → ℝ) := ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → L f s < B

lemma Coeff.bdd_ps (hf : Coeff f) (hb : BddL f) :
    ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ∀ᶠ S : PSet in atTop, ps f s S ≤ B := by
  obtain ⟨K,h⟩ := hb
  exact ⟨Real.log K + 21*R, fun s hs h2 => hf.upper hs (h s hs h2)⟩

lemma Coeff.bdd_L (hf : Coeff f)
    (h : ∃ B : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 → ∀ᶠ S : PSet in atTop, ps f s S ≤ B) :
    BddL f := by
  obtain ⟨B,hB⟩ := h
  refine ⟨Real.exp (B+21*R+1)+1,fun s hs h2 => ?_⟩
  by_contra! h
  have hl := hf.lower hs (Real.exp_pos (B+21*R+1)) (by linarith)
  obtain ⟨S,hS,hT⟩ := (hl.and (hB s hs h2)).exists
  rw [Real.log_exp] at hS
  linarith

theorem bdd_of_comparison {z x y u v w a b c d : ℕ → ℝ}
    (hz : Coeff z) (hx : Coeff x) (hy : Coeff y)
    (hu : Coeff u) (hv : Coeff v) (hw : Coeff w)
    (ha : Coeff a) (hb : Coeff b) (hc : Coeff c) (hd : Coeff d)
    (hX : BddL x) (hY : BddL y) (hA : BddL a) (hB : BddL b) (hC : BddL c) (hD : BddL d)
    (hU : ∀ s : ℝ, 1 < s → s ≤ 2 → 1/4 < L u s)
    (hV : ∀ s : ℝ, 1 < s → s ≤ 2 → 1/4 < L v s)
    (hW : ∀ s : ℝ, 1 < s → s ≤ 2 → 1/4 < L w s)
    (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ p : Nat.Primes, z p.val + u p.val + v p.val + w p.val ≤
      4*(x p.val + y p.val) + 3*(a p.val + b p.val + c p.val + d p.val) + K*(1/(p.val:ℝ))) :
    BddL z := by
  obtain ⟨X,hx'⟩ := hx.bdd_ps hX
  obtain ⟨Y,hy'⟩ := hy.bdd_ps hY
  obtain ⟨A',ha'⟩ := ha.bdd_ps hA
  obtain ⟨B',hb'⟩ := hb.bdd_ps hB
  obtain ⟨C',hc'⟩ := hc.bdd_ps hC
  obtain ⟨D',hd'⟩ := hd.bdd_ps hD
  apply hz.bdd_L
  refine ⟨4*(X+Y) + 3*(A'+B'+C'+D') + K*R - 3*(Real.log (1/4) - 21*R),?_⟩
  intro s hs h2
  filter_upwards [hx' s hs h2,hy' s hs h2,ha' s hs h2,hb' s hs h2,hc' s hs h2,
    hd' s hs h2,hu.lower hs (by norm_num) (hU s hs h2),hv.lower hs (by norm_num) (hV s hs h2),
    hw.lower hs (by norm_num) (hW s hs h2)] with S h1 h2' h3 h4 h5 h6 h7 h8 h9
  have hsum : ps z s S + ps u s S + ps v s S + ps w s S ≤
      4*(ps x s S+ps y s S) + 3*(ps a s S+ps b s S+ps c s S+ps d s S)
      + K*(∑ p ∈ S, err p) := by
    unfold ps
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h1' := mul_le_mul_of_nonneg_right (hp p) (term_nonneg s p.val)
    have h2'' := mul_le_mul_of_nonneg_left (term_p_le p hs)
        (by positivity : 0 ≤ K*(1/(p.val:ℝ)))
    unfold err
    linarith only [h1',h2'']
  linarith only [hsum,mul_le_mul_of_nonneg_left (err_le S) hK,h1,h2',h3,h4,h5,h6,h7,h8,h9]

end Jagy.Oriented

namespace Jagy.Oriented

open Finset

/-- Abel's inequality in a form which also handles signed coefficients. -/
lemma weighted_sum (a w : ℕ → ℝ) (C : ℝ) (ha : ∀ n, ∑ i ∈ range n, a i ≤ C)
    (hw : ∀ n, 0 ≤ w n) (hdec : ∀ n, w (n+1) ≤ w n) (n : ℕ) :
    ∑ i ∈ range n, a i*w i ≤ C*w 0 := by
  have aux (k : ℕ) :
      (∑ i ∈ range k, a i*w i) + (C - ∑ i ∈ range k, a i)*w k ≤ C*w 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := mul_le_mul_of_nonneg_left (hdec k) (sub_nonneg.mpr (ha (k+1)))
      rw [sum_range_succ] at ht
      rw [sum_range_succ,sum_range_succ]
      linarith only [ht,ih]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ha n)) (hw n))).trans (aux n)

lemma term_anti {s : ℝ} (hs : 1 < s) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    term s n ≤ term s m := by
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by linarith)

lemma period_sum_le {a : ℕ → ℝ} {q : ℕ} {C : ℝ} (hq : 0 < q)
    (hp : Function.Periodic a q) (hz : ∑ i ∈ range q, a i = 0)
    (hu : ∀ n < q, ∑ i ∈ range n, a i ≤ C) (N : ℕ) : ∑ i ∈ range N, a i ≤ C := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N < q
    · exact hu _ hn
    have hN : N = q+(N-q) := by omega
    conv_lhs => rw [hN, sum_range_add, hz, zero_add]
    have he : ∀ i : ℕ, a (q+i) = a i := fun i => by rw [add_comm];exact hp i
    simp_rw [he]
    exact ih (N-q) (by omega)

lemma shift_sum_zero {a : ℕ → ℝ} {q : ℕ} (hp : Function.Periodic a q)
    (hz : ∑ i ∈ range q, a i = 0) (k : ℕ) : ∑ i ∈ range q, a (i+k) = 0 := by
  have h : ∑ i ∈ range (k+q), a i = ∑ i ∈ range (q+k), a i := by rw [add_comm]
  rw [sum_range_add,sum_range_add a q k,hz,zero_add] at h
  have he : ∀ i : ℕ, a (q+i) = a i := fun i => by rw [add_comm];exact hp i
  simp_rw [he] at h
  simpa [add_comm] using (add_left_cancel (h.trans (add_zero _).symm))

lemma periodic_bounded {a : ℕ → ℝ} {q : ℕ} (ha : Coeff a) (hq : 0 < q)
    (hp : Function.Periodic a q) (hz : ∑ i ∈ range q, a i = 0) : BddL a := by
  let C := ∑ i ∈ range q, |a (i+1)|
  have hC (n : ℕ) : ∑ i ∈ range n, a (i+1) ≤ C := by
    have ht : Function.Periodic (fun i => a (i+1)) q := fun i => by
      dsimp
      rw [show i+q+1 = i+1+q by omega]
      exact hp _
    apply period_sum_le hq ht (shift_sum_zero hp hz 1) _ n
    intro m hm
    exact (sum_le_sum (s:=range m) (fun i _ => le_abs_self (a (i+1)))).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono hm.le) (fun _ _ _ => abs_nonneg _))
  refine ⟨C+1,fun s hs _ => ?_⟩
  have ht := ha.summable hs
  rw [L, ht.tsum_eq_zero_add, ha.zero, zero_mul, zero_add]
  apply lt_of_le_of_lt _ (by linarith : C < C+1)
  apply Summable.tsum_le_of_sum_range_le ((summable_nat_add_iff 1).mpr ht)
  intro n
  have hb := weighted_sum (fun i => a (i+1)) (fun i => term s (i+1)) C hC
    (fun _ => term_nonneg _ _) (fun _ => term_anti hs (by omega) (by omega)) n
  simpa [term_one] using hb

lemma fixed_lower {a : ℕ → ℝ} (ha : Coeff a)
    (hp : Function.Periodic a 30) (hz : ∑ i ∈ range 30, a i = 0)
    (hg : ∀ n < 30, -4 ≤ ∑ i ∈ range n, a (i+7))
    (hb : ∀ i < 7, i ≠ 1 → a i = 0) (s : ℝ) (hs : 1 < s) (_ : s ≤ 2) : 1/4 < L a s := by
  have ht := ha.summable hs
  have hp' : Function.Periodic (fun i => -a (i+7)) 30 := by
    intro i
    dsimp
    rw [show i+30+7=i+7+30 by omega,hp _]
  have hz' : ∑ i ∈ range 30, -a (i+7) = 0 := by rw [sum_neg_distrib,shift_sum_zero hp hz,neg_zero]
  have hu : ∀ n, ∑ i ∈ range n, -a (i+7) ≤ 4 := by
    apply period_sum_le (by decide) hp' hz'
    intro n hn
    rw [sum_neg_distrib]
    linarith [hg _ hn]
  have he : ∑ i ∈ range 7, a i * term s i = 1 := by
    rw [sum_eq_single 1,ha.one,term_one,one_mul]
    · exact fun i hi hn => by rw [hb i (mem_range.mp hi) hn,zero_mul]
    · simp
  have h7 : term s 7 ≤ 1/7 := by
    have h : (7:ℝ) ≤ 7^s := Real.self_le_rpow_of_one_le (by norm_num) hs.le
    simpa [term] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) h
  have h' := ((summable_nat_add_iff 7).mpr ht).neg
  have hl : ∑' i : ℕ, -(a (i+7)*term s (i+7)) ≤ 4*(1/7) := by
    apply h'.tsum_le_of_sum_range_le
    intro n
    have hw := weighted_sum (fun i => -a (i+7)) (fun i => term s (i+7)) 4 hu
      (fun _ => term_nonneg _ _) (fun _ => term_anti hs (by omega) (by omega)) n
    simp only [neg_mul,zero_add] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left h7 (by norm_num))
  rw [tsum_neg] at hl
  rw [L,← ht.sum_add_tsum_nat_add 7,he]
  linarith

end Jagy.Oriented

namespace Jagy.Oriented
lemma jacobi_progression (x : ℕ) {t u : ℕ} (h : t ≡ u [MOD x]) :
    jacobiSym x (1+4*t) = jacobiSym x (1+4*u) := by
  have he := (h.mul_left' 4).add_left 1
  rw [jacobiSym.mod_right _ (show Odd (1+4*t) from Nat.odd_iff.mpr (by omega)),
      jacobiSym.mod_right _ (show Odd (1+4*u) from Nat.odd_iff.mpr (by omega)), Int.natAbs_natCast]
  exact congrArg (jacobiSym x) he

lemma nrs {p : ℕ} (hp : p.Prime) :
    ∃ t : ℕ, jacobiSym p (1+4*t) = -1 := by
  by_cases h : p = 2
  · subst p
    exact ⟨1, by norm_num⟩
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  have h2 : (2:ZMod p) ≠ 0 := by
    have : ¬p ∣ 2 := fun d => h ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left hp.ne_one)
    exact_mod_cast (show ((2:ℕ):ZMod p) ≠ 0 from mt (ZMod.natCast_eq_zero_iff 2 p).mp this)
  let u := (a-1)/4
  refine ⟨u.val,?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two h) (by omega)]
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h4 : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero h2 h2
  rw [show 1+4*u=a by unfold u; field_simp; ring]
  exact ha

lemma nrs_mul (x y : ℕ) (h : x.Coprime y)
    (hx : ∃ t : ℕ, jacobiSym x (1+4*t) = -1) :
    ∃ t : ℕ, jacobiSym (↑(x*y) : ℤ) (1+4*t) = -1 := by
  obtain ⟨t,ht⟩ := hx
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder h t 0
  refine ⟨u,?_⟩
  rw [Nat.cast_mul,jacobiSym.mul_left,jacobi_progression x hu,
    jacobi_progression y hv,ht]
  simp [jacobiSym.one_right]

lemma jacobi_nontriv (x : ℕ) (hx : ¬IsSquare x) :
    ∃ t : ℕ, jacobiSym x (1+4*t) = -1 := by
  induction x using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hx ⟨0,by simp⟩).elim
  | one => exact (hx ⟨1,by simp⟩).elim
  | prime_pow p k hp hk =>
    have ho : Odd k := by
      by_contra! he
      obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp he
      exact hx ⟨p^j,by rw [hj,pow_add]⟩
    obtain ⟨t,ht⟩ := nrs hp
    exact ⟨t,by rw [Nat.cast_pow, jacobiSym.pow_left, ht, ho.neg_one_pow]⟩
  | coprime m n _ _ h hm hn =>
    by_cases hs : IsSquare m
    · rw [mul_comm]
      exact nrs_mul n m h.symm (hn fun e => hx (hs.mul e))
    · exact nrs_mul m n h (hm hs)

end Jagy.Oriented

namespace Jagy.Oriented

lemma extra_square {x : ℕ} (h : ¬ IsSquare x) : ¬ IsSquare (x*30^2) := by
  rintro ⟨y,hy⟩
  have d : ∀ p : ℕ, p.Prime → p ∣ 30 → p ∣ y := by
    intro p hp hd
    apply hp.dvd_of_dvd_pow (n:=2)
    rw [sq,← hy]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
  have h30 : 30 ∣ y := by
    have := d 2 (by decide) (by decide)
    have := d 3 (by decide) (by decide)
    have := d 5 (by decide) (by decide)
    omega
  obtain ⟨k,rfl⟩ := h30
  exact h ⟨k,by nlinarith⟩

lemma minus_witness (x : ℕ) (h : x ≠ 0) :
    ∃ t : ℕ, 0 < t ∧ jacobiSym (-(x:ℤ)) t = -1 := by
  let t := 4*x-1
  have ho : Odd t := Nat.odd_iff.mpr (by dsimp [t];omega)
  have h1 : jacobiSym ((4:ℤ)*x) t = 1 := by
    rw [show (4:ℤ)*x = 1+(t:ℤ) by dsimp [t];omega]
    rw [jacobiSym.mod_left' (a₂:=1) (by rw [Int.add_emod_right]),jacobiSym.one_left]
  rw [jacobiSym.mul_left,jacobiSym.at_four ho,one_mul] at h1
  refine ⟨t,by dsimp [t];omega,?_⟩
  rw [jacobiSym.neg _ ho, h1, ZMod.χ₄_nat_three_mod_four (by dsimp [t];omega),neg_mul,one_mul]

lemma raw_witness (x : ℤ) (h : ¬IsSquare x) :
    ∃ t : ℕ, 0 < t ∧ jacobiSym (x*30^2) t = -1 := by
  by_cases h0 : 0 ≤ x
  · have hn : ¬IsSquare x.natAbs := by
      rintro ⟨b,hb⟩
      apply h
      refine ⟨b,?_⟩
      conv_lhs => rw [← Int.natAbs_of_nonneg h0,hb]
      rw [Nat.cast_mul]
    obtain ⟨t,ht⟩ := jacobi_nontriv _ (extra_square hn)
    push_cast at ht
    rw [abs_of_nonneg h0] at ht
    exact ⟨1+4*t,by omega,ht⟩
  · obtain ⟨t,ht,h'⟩ := minus_witness (x.natAbs*30^2)
      (by have : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega); positivity)
    push_cast at h'
    rw [abs_of_neg (by omega : x<0),neg_mul,neg_neg] at h'
    exact ⟨_,ht,h'⟩

lemma unit_witness (x : ℤ) (h : ¬IsSquare x) :
    ∃ t : ℕ, Good t ∧ jacobiSym x t = -1 ∧ t.Coprime (30*(4*x.natAbs)) := by
  obtain ⟨t,ht,hs⟩ := raw_witness x h
  have hu : (x*30^2:ℤ).gcd t = 1 := by
    by_contra h0
    have he := jacobiSym.eq_zero_iff.mpr ⟨ht.ne',h0⟩
    omega
  rw [Int.gcd_def, Int.natAbs_mul,Int.natAbs_natCast] at hu
  change (x.natAbs*900).Coprime t at hu
  obtain ⟨hu,hv⟩ := Nat.coprime_mul_iff_left.mp hu
  have hg := (Nat.Coprime.of_dvd_left (by decide : 30 ∣ 900) hv).symm
  have h4 := (Nat.Coprime.of_dvd_left (by decide : 4 ∣ 900) hv).symm
  rw [jacobiSym.mul_left, jacobiSym.sq_one' (a:=30) (by
    rw [Int.gcd_def,Int.natAbs_natCast];exact hg.symm),mul_one] at hs
  exact ⟨t,hg,hs,hg.mul_right (h4.mul_right hu.symm)⟩

end Jagy.Oriented

namespace Jagy.Oriented
open Finset
noncomputable def ch (x : ℤ) (n : ℕ) : ℝ := if Good n then jacobiSym x n else 0

lemma ch_mul (x : ℤ) (n m : ℕ) : ch x (n*m) = ch x n * ch x m := by
  by_cases h : Good n ∧ Good m
  · simp only [ch, if_pos (good_mul.mpr h), if_pos h.1, if_pos h.2,
      jacobiSym.mul_right' x h.1.pos.ne' h.2.pos.ne', Int.cast_mul]
  · unfold ch
    rw [if_neg (mt good_mul.mp h)]
    by_cases hn : Good n
    · rw [if_neg (show ¬ Good m from fun hm => h ⟨hn,hm⟩),mul_zero]
    · rw [if_neg hn,zero_mul]

lemma ch_num (x y : ℤ) (n : ℕ) : ch (x*y) n = ch x n * ch y n := by
  by_cases h : Good n <;> simp [ch,h,jacobiSym.mul_left]

lemma ch_bound (x : ℤ) (n : ℕ) : |ch x n| ≤ 1 := by
  by_cases h : Good n
  · rcases jacobiSym.trichotomy x n with hh|hh|hh <;> norm_num [ch,h,hh]
  · simp [ch,h]

lemma ch_coeff (x : ℤ) : Coeff (ch x) :=
  ⟨by simp [ch,show Good 1 by decide, jacobiSym.one_right],
    fun {_ _} _ => ch_mul _ _ _, fun {n} h => if_neg h,fun {_ _} _ _ =>
      (ch_bound _ _).trans (by norm_num)⟩

lemma ch_twist (x : ℤ) : Coeff (fun n => A n*ch x n) := by
  refine ⟨by rw [A_one,(ch_coeff x).one,mul_one],?_,?_,?_⟩
  · intro m n h
    rw [A_mul h,ch_mul]
    ring
  · intro n hn
    rw [A_bad hn,zero_mul]
  · intro p k hp hk
    rw [abs_mul]
    simpa using mul_le_mul (A_pow hp hk) (ch_bound x (p^k)) (abs_nonneg _) (by norm_num)

lemma good_congr {m n : ℕ} (h : m ≡ n [MOD 30]) : Good m ↔ Good n := by
  unfold Good
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,h.gcd_eq]

lemma ch_congr (x : ℤ) {m n : ℕ} (h : m ≡ n [MOD 30*(4*x.natAbs)]) : ch x m = ch x n := by
  have hg := good_congr (h.of_dvd (dvd_mul_right _ _))
  by_cases hm : Good m
  · have hn := hg.mp hm
    rw [ch,ch,if_pos hm,if_pos hn,jacobiSym.mod_right x (Nat.odd_iff.mpr hm.odd),
      jacobiSym.mod_right x (Nat.odd_iff.mpr hn.odd)]
    exact congrArg (fun i => (jacobiSym x i:ℝ)) (h.of_dvd (dvd_mul_left _ _))
  · rw [ch,ch,if_neg hm,if_neg (mt hg.mpr hm)]

lemma sum_mod {q : ℕ} [NeZero q] (f : ℕ → ℝ) :
    ∑ i ∈ range q, f i = ∑ i : ZMod q, f i.val := by
  symm
  apply sum_nbij ZMod.val
  · intro i _
    exact mem_range.mpr (ZMod.val_lt _)
  · exact (ZMod.val_injective _).injOn
  · intro n hn
    exact ⟨n,mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hn)]⟩
  · intro _ _; rfl

lemma ch_bdd (x : ℤ) (hx : ¬ IsSquare x) : BddL (ch x) := by
  let q := 30*(4*x.natAbs)
  have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (fun h => hx ⟨0,by simp [h]⟩)
  have hq : 0 < q := by unfold q;positivity
  let : NeZero q := ⟨hq.ne'⟩
  apply periodic_bounded (ch_coeff x) hq
  · intro n
    exact ch_congr _ (Nat.add_mod_right n q)
  obtain ⟨t,ht,hneg,htq⟩ := unit_witness x hx
  have hu := (ZMod.isUnit_iff_coprime t q).mpr htq
  have he (i : ZMod q) : - ch x i.val = ch x ((Units.mulLeft hu.unit i).val) := by
    change _ = ch x (((t:ZMod q)*i).val)
    have hv : ((t:ZMod q)*i).val ≡ t*i.val [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [ch_congr x hv,ch_mul, show ch x t = -1 by simp [ch,ht,hneg],neg_one_mul]
  rw [sum_mod]
  have hs := Fintype.sum_equiv (Units.mulLeft hu.unit)
    (fun i => -ch x i.val) (fun i => ch x i.val) he
  rw [sum_neg_distrib] at hs
  linarith

end Jagy.Oriented

namespace Jagy.Oriented
open Finset
def s3 (n : ℕ) : ℤ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1
def s5 (n : ℕ) : ℤ := if n%5 = 0 then 0 else if n%5 = 1 ∨ n%5 = 4 then 1 else -1

lemma js3 (n : ℕ) : jacobiSym n 3 = s3 n := by
  have h := jacobiSym.mod_left (n:ℤ) 3
  rw [h]
  rw [show (n:ℤ) % (↑(3:ℕ):ℤ) = ↑(n%3) by omega]
  unfold s3
  have hu := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = u at *
  interval_cases u <;> norm_num

lemma js5 (n : ℕ) : jacobiSym n 5 = s5 n := by
  rw [jacobiSym.mod_left n 5,show (n:ℤ) % (↑(5:ℕ):ℤ) = ↑(n%5) by omega]
  unfold s5
  have hu := Nat.mod_lt n (by decide : 0 < 5)
  generalize n % 5 = u at *
  interval_cases u <;> norm_num

lemma ch3 {n : ℕ} (h : Good n) : ch (-3) n = (s3 n:ℝ) := by
  have ho := Nat.odd_iff.mpr h.odd
  rw [ch,if_pos h,← js3,jacobiSym.neg _ ho]
  rcases (show n%4 = 1 ∨ n%4 = 3 by have := h.odd;omega) with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1,one_mul]
    exact congrArg (fun z : ℤ => (z:ℝ))
      (jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h1)
  · rw [ZMod.χ₄_nat_three_mod_four h3]
    have he := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4=1+2) h3
    norm_num at he
    rw [he]
    ring

lemma ch5 {n : ℕ} (h : Good n) : ch 5 n = (s5 n:ℝ) := by
  rw [ch,if_pos h,← js5]
  exact congrArg (fun z : ℤ => (z:ℝ))
    (jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) (Nat.odd_iff.mpr h.odd))

lemma good3 {n : ℕ} (h : Good n) : n%3 ≠ 0 := by
  intro he
  have hx := Nat.Coprime.of_dvd_right (by decide : 3 ∣ 30) h
  have hh := Nat.Coprime.of_dvd_left (Nat.dvd_of_mod_eq_zero he) hx
  exact (by decide : ¬(3:ℕ).Coprime 3) hh

lemma good5 {n : ℕ} (h : Good n) : n%5 ≠ 0 := by
  intro he
  have hx := Nat.Coprime.of_dvd_right (by decide : 5 ∣ 30) h
  have hh := Nat.Coprime.of_dvd_left (Nat.dvd_of_mod_eq_zero he) hx
  exact (by decide : ¬(5:ℕ).Coprime 5) hh

lemma ch3_g {n : ℕ} (h : Good n) : ch (-3) n = if g n = 1 then 1 else -1 := by
  have hd : (n:ZMod 3)=1 ↔ n%3=1 := by
    simpa [Nat.ModEq] using ZMod.natCast_eq_natCast_iff n 1 3
  rw [ch3 h,s3,if_neg (good3 h)]
  unfold g
  by_cases he : n%3=1 <;> simp [hd,he]

def tb (x : ℤ) (n : ℕ) : ℤ :=
  if Good n then (if x = -3 then s3 n else if x = 5 then s5 n else s3 n*s5 n) else 0

lemma tb_ch {x : ℤ} (hx : x = -3 ∨ x = 5 ∨ x = -15) (n : ℕ) : ch x n = tb x n := by
  by_cases h : Good n
  · unfold tb
    rw [if_pos h]
    rcases hx with rfl|rfl|rfl
    · simpa using ch3 h
    · simpa using ch5 h
    · have he := ch_num (-3) 5 n
      rw [ch3 h,ch5 h] at he
      norm_num at he ⊢
      exact he
  · simp [tb,ch,h]

lemma tb_period (x : ℤ) : Function.Periodic (tb x) 30 := by
  intro n
  have h : Good (n+30) ↔ Good n := good_congr (Nat.add_mod_right n 30)
  simp [tb,s3,s5,h,show (n+30)%3=n%3 by omega, show (n+30)%5=n%5 by omega]

end Jagy.Oriented

namespace Jagy.Oriented
open Finset
def partialT (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => partialT x n + tb x (n+7)

lemma partialT_spec (x : ℤ) (n : ℕ) : (partialT x n:ℝ) = ∑ i ∈ range n, (tb x (i+7):ℝ) := by
  induction n with
  | zero => simp [partialT]
  | succ n ih => rw [partialT, Int.cast_add,ih,sum_range_succ]

def TabOK (x : ℤ) : Prop := partialT x 30 = 0 ∧ ∀ n : Fin 30, -4 ≤ partialT x n.val
instance (x : ℤ) : Decidable (TabOK x) := by unfold TabOK;infer_instance

set_option maxRecDepth 3000 in
lemma tabOK {x : ℤ} (hx : x = -3 ∨ x = 5 ∨ x = -15) : TabOK x := by
  rcases hx with rfl|rfl|rfl <;> decide +kernel

lemma ch_lower {x : ℤ} (hx : x = -3 ∨ x = 5 ∨ x = -15)
    (s : ℝ) (hs : 1 < s) (h2 : s ≤ 2) : 1/4 < L (ch x) s := by
  have hp : Function.Periodic (ch x) 30 := by
    intro n
    rw [tb_ch hx, tb_ch hx, tb_period x n]
  obtain ⟨hz,hb⟩ := tabOK hx
  have ht : ∀ n, ∑ i ∈ range n, ch x (i+7) = (partialT x n:ℝ) := by
    intro n
    rw [partialT_spec]
    exact sum_congr rfl fun i _ => tb_ch hx (i+7)
  apply fixed_lower (ch_coeff x) hp _ _ _ s hs h2
  · have hp' : Function.Periodic (fun i => ch x (i+7)) 30 := by
      intro i
      dsimp
      rw [show i+30+7=i+7+30 by omega,hp _]
    have hz' : ∑ i ∈ range 30, ch x (i+7) = 0 := by rw [ht,hz,Int.cast_zero]
    have he := shift_sum_zero hp' hz' 23
    simp only [add_assoc,show (23:ℕ)+7=30 by decide, hp _] at he
    exact he
  · intro n hn
    rw [ht]
    exact_mod_cast (show -4 ≤ partialT x n from hb ⟨n,hn⟩)
  · intro i hi hi'
    exact (ch_coeff x).bad (by interval_cases i <;> first | decide | contradiction)

end Jagy.Oriented

namespace Jagy.Oriented
open Finset Filter Topology
lemma ch_one (n : ℕ) : ch 1 n = if Good n then 1 else 0 := by
  simp [ch,jacobiSym.one_left]

lemma pole : ¬ BddL (ch 1) := by
  rintro ⟨B,hB⟩
  let r (i : ℕ) := 1+30*i
  have hg (i : ℕ) : Good (r i) := (Nat.coprime_add_mul_left_left 1 30 i).mpr (by decide)
  have hr : Function.Injective r := by intro i j h; unfold r at h; omega
  have aux (n : ℕ) : ∑ i ∈ range n, term 1 (r i) ≤ B := by
    have c : ContinuousAt (fun s => ∑ i ∈ range n, term s (r i)) (1:ℝ) := by
      unfold term
      apply tendsto_finsetSum (f:=fun i s => 1/(r i:ℝ)^s) (a:=fun i => 1/(r i:ℝ)^(1:ℝ)) (range n)
      intro i _
      have h : (r i:ℝ) ≠ 0 := by unfold r; positivity
      exact tendsto_const_nhds.div (Real.continuousAt_const_rpow h).tendsto
        (by simp [h])
    refine le_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (by norm_num : (1:ℝ)<2))] with s hs hs'
    have h1 : (1:ℝ) < s := hs
    have h2 : s ≤ 2 := (show s < 2 from hs').le
    have hu := ((ch_coeff 1).summable h1).sum_le_tsum ((range n).image r) (fun i _ =>
      mul_nonneg (show 0 ≤ ch 1 i by rw [ch_one];split <;> simp) (term_nonneg _ _))
    rw [sum_image hr.injOn] at hu
    have hu' := hu.trans (hB s h1 h2).le
    simpa only [ch_one,hg,if_true,one_mul] using hu'
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine summable_of_sum_range_le (c:=30*B) (fun i => by positivity) fun n => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (aux n) (by norm_num : (0:ℝ)≤30))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  simp only [term,Real.rpow_one,r,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  <;> linarith

end Jagy.Oriented

namespace Jagy.Oriented

lemma drop_nine (x : ℤ) (h : ¬IsSquare x) : ¬IsSquare (9*x) := by
  rintro ⟨y,hy⟩
  have hp : Prime (3:ℤ) := by norm_num
  have hd : 3 ∣ y := hp.dvd_of_dvd_pow (n:=2) (by rw [sq,←hy];exact ⟨3*x,by ring⟩)
  obtain ⟨z,rfl⟩ := hd
  exact h ⟨z, by nlinarith⟩

lemma no_square {m : ℤ} (hne : m ≠ 0) : ¬IsSquare (m^2+4) := by
  rintro ⟨y,hy⟩
  have h0 : 0 < |m| := abs_pos.mpr hne
  have h1 : |m|^2+4 = |y|^2 := by rw [sq_abs,sq_abs];nlinarith
  have h2 : |m|+1 ≤ |y| := by
    by_contra! he
    have hl : |y| ≤ |m| := by omega
    nlinarith [sq_le_sq' (by linarith [abs_nonneg y] : -|m| ≤ |y|) hl]
  have h3 : |m| = 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ |y|-(|m|+1))
      (by linarith : 0 ≤ |y|+(|m|+1))]
  rw [h3] at h1
  rcases (show |y| ≤ 2 ∨ 3 ≤ |y| by omega) with h|h
  · nlinarith [abs_nonneg y]
  · nlinarith

lemma no_five {m : ℤ} (hn : ¬ ∃ y : ℤ, m^2+4=5*y^2) :
    ¬IsSquare (5*(m^2+4)) := by
  rintro ⟨y,hy⟩
  have hp : Prime (5:ℤ) := by norm_num
  have hd : 5 ∣ y := hp.dvd_of_dvd_pow (n:=2) (by rw [sq,←hy];exact dvd_mul_right _ _)
  obtain ⟨z,rfl⟩ := hd
  exact hn ⟨z,by nlinarith⟩

def disc (m : ℤ) : ℤ := -3*(m^2+4)
lemma disc_neg (m : ℤ) : disc m < 0 := by unfold disc; nlinarith [sq_nonneg m]

def SplitPrime (d : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 5 < p ∧ ∃ a b : ℤ, Q a b = (p:ℤ) ∧
    (b:ZMod 3) ≠ 0 ∧ jacobiSym d p = -1

lemma must_split {m : ℤ} (h0 : m ≠ 0) (hn : ¬ ∃ y : ℤ, m^2+4=5*y^2)
    (hA : BddL A) (hAt : BddL (fun n => A n*ch (-3) n))
    (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ p : Nat.Primes, ch 1 p.val + ch (-3) p.val + ch 5 p.val + ch (-15) p.val ≤
        4*(A p.val + A p.val*ch (-3) p.val) +
        3*(ch (disc m) p.val + ch (disc m*(-3)) p.val +
           ch (disc m*5) p.val + ch (disc m*(-15)) p.val) + K*(1/(p.val:ℝ))) :
    False := by
  have hd := disc_neg m
  have h1 : ¬IsSquare (disc m) := fun h => hd.not_ge h.nonneg
  have h2 : ¬IsSquare (disc m*(-3)) := by
    rw [show disc m*(-3) = 9*(m^2+4) by unfold disc;ring]
    exact drop_nine _ (no_square h0)
  have h3 : ¬IsSquare (disc m*5) := fun h => by linarith [h.nonneg]
  have h4 : ¬IsSquare (disc m*(-15)) := by
    rw [show disc m*(-15) = 9*(5*(m^2+4)) by unfold disc;ring]
    exact drop_nine _ (no_five hn)
  exact pole (bdd_of_comparison (ch_coeff 1) coeff_A (ch_twist (-3))
    (ch_coeff (-3)) (ch_coeff 5) (ch_coeff (-15)) (ch_coeff _) (ch_coeff _) (ch_coeff _) (ch_coeff _)
    hA hAt (ch_bdd _ h1) (ch_bdd _ h2) (ch_bdd _ h3) (ch_bdd _ h4)
    (ch_lower (by simp)) (ch_lower (by simp)) (ch_lower (by simp)) K hK hp)

end Jagy.Oriented

namespace Jagy.Oriented

variable {p : ℕ}

lemma minus15 {p : ℕ} (h : Good p) (e : ch (-15) p = -1) : A p = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  rw [ch,if_pos h] at e
  have he : jacobiSym (-15) p = -1 := by exact_mod_cast e
  exfalso
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one he
  refine ⟨2*r.val-1,?_⟩
  have hx := r.2.2
  unfold root at hx
  push_cast
  linear_combination -4*hx

lemma prime_pair {p : ℕ} (hp : p.Prime) (h : Good p) (e : ch (-15) p = 1) :
    ∃ r : Roots p, A p = (T (rho r.val):ℝ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hu : (15:ZMod p) ≠ 0 := by
    have h15 : IsUnit (15:ZMod p) := by
      have ht : p.Coprime 15 := Nat.Coprime.of_dvd_right (by decide : 15 ∣ 30) h
      simpa using (ZMod.isUnit_iff_coprime _ _).mpr ht.symm
    exact h15.ne_zero
  rw [ch,if_pos h] at e
  have he : jacobiSym (-15) p = 1 := by exact_mod_cast e
  obtain ⟨x,hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one he
  push_cast at hx
  have h2 := h.unit2.ne_zero
  have hr : root ((1+x)/2) := by
    unfold root
    field_simp
    linear_combination -hx
  let r : Roots p := ⟨_,h,hr⟩
  have hd : r ≠ r.flip := by
    intro hrf
    have ha : (1+x)/2 = 1-(1+x)/2 := congrArg Subtype.val hrf
    have hx0 : x=0 := by
      apply h.unit2.mul_right_inj.mp
      field_simp at ha
      linear_combination ha
    rw [hx0] at hx
    exact hu (by linear_combination -hx)
  have ho : (Finset.univ : Finset (Roots p)) = {r,r.flip} := by
    have hc : Fintype.card (Roots p) ≤ 2 := by
      simpa using Roots.card_pow hp (by decide : 0 < 1)
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [hd] using hc
  refine ⟨r,?_⟩
  rw [A,ho,Finset.sum_pair hd]
  change U (rho r.val) + U (rho (1-r.val)) = _
  rw [rho_compl h r.2.2,U,U,T_neg]
  ring

lemma A_lower (hp : p.Prime) (h : Good p) (e : ch (-15) p = 1) : -1 ≤ A p := by
  obtain ⟨r,hr⟩ := prime_pair hp h e
  rw [hr,T]
  split <;> norm_num

lemma A_top (hp : p.Prime) (h : Good p) (e : ch (-15) p = 1) (hg : ch (-3) p = 1)
    {d : ℤ} (hd : ch d p = -1) (hno : ¬ SplitPrime d p) : A p = 2 := by
  have hg1 : g p = 1 := by
    rw [ch3_g h] at hg
    split at hg
    · assumption
    · norm_num at hg
  obtain ⟨r,hr⟩ := prime_pair hp h e
  obtain ⟨a,b,hb⟩ := exists_rep h r.2.2
  rw [hr,hb.angle_one h hg1]
  by_cases h3 : (b:ZMod 3) = 0
  · simp [h3,T]
  · exfalso
    rw [ch,if_pos h] at hd
    exact hno ⟨hp,by have : 7 ≤ p := prime_seven ⟨p,hp⟩ h; omega,
      a,b,by rw [hb.hq,hg1,one_mul],h3,by exact_mod_cast hd⟩

end Jagy.Oriented

namespace Jagy.Oriented

lemma ch_cases (x : ℤ) {p : ℕ} (hp : p.Prime) (h : Good p)
    (h' : ¬p ∣ x.natAbs) : ch x p = 1 ∨ ch x p = -1 := by
  have hx : x.gcd p = 1 := by
    rw [Int.gcd_def,Int.natAbs_natCast]; exact (hp.coprime_iff_not_dvd.mpr h').symm
  rw [ch,if_pos h]
  rcases jacobiSym.eq_one_or_neg_one hx with e|e <;> simp [e]

lemma prime_estimate (d : ℤ) (p : Nat.Primes) (h : Good p.val) (hno : ¬ SplitPrime d p.val)
    (hd : d.natAbs < p.val) :
    ch 1 p.val + ch (-3) p.val + ch 5 p.val + ch (-15) p.val ≤
      4*(A p.val + A p.val*ch (-3) p.val) +
      3*(ch d p.val + ch (d*(-3)) p.val + ch (d*5) p.val + ch (d*(-15)) p.val)
      ∨ d = 0 := by
  by_cases h0 : d = 0
  · exact Or.inr h0
  left
  have hg := prime_seven p h
  have hc := ch_cases (-3) p.2 h
    (fun he => (show (-3:ℤ).natAbs < p.val from lt_of_lt_of_le (by decide) hg).not_ge
      (Nat.le_of_dvd (by decide) he))
  have hf := ch_cases 5 p.2 h
    (fun he => (show (5:ℤ).natAbs < p.val from lt_of_lt_of_le (by decide) hg).not_ge
      (Nat.le_of_dvd (by decide) he))
  have ht := ch_cases d p.2 h
    (fun he => hd.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) he))
  have h15 : ch (-15) p.val = ch (-3) p.val * ch 5 p.val :=
    by rw [← ch_num]; norm_num
  rw [ch_num d (-15),ch_num d 5,ch_num d (-3),ch_one,if_pos h]
  rcases hc with h3|h3
  · rcases hf with h5|h5
    · have he : ch (-15) p.val = 1 := by rw [h15,h3,h5,one_mul]
      rcases ht with h1|h1
      · rw [h3,h5,he,h1]
        linarith [A_lower p.2 h he]
      · rw [A_top p.2 h he h3 h1 hno,h3,h5,he,h1]
        norm_num
    · have he : ch (-15) p.val = -1 := by rw [h15,h3,h5,one_mul]
      rw [minus15 h he,h3,h5,he]
      linarith
  · rw [h15,h3]
    ring_nf
    <;> exact le_rfl

lemma prime_exception (d : ℤ) (p : Nat.Primes) :
    ch 1 p.val + ch (-3) p.val + ch 5 p.val + ch (-15) p.val ≤
      4*(A p.val + A p.val*ch (-3) p.val) +
      3*(ch d p.val + ch (d*(-3)) p.val + ch (d*5) p.val + ch (d*(-15)) p.val) + 32 := by
  have ha : |A p.val| ≤ 2 := by simpa using A_pow p.2 (by decide : 0 < 1)
  have hb : |A p.val*ch (-3) p.val| ≤ 2 := by
    rw [abs_mul]
    simpa using mul_le_mul ha (ch_bound (-3) p.val) (abs_nonneg _) (by norm_num)
  linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp (ch_bound 1 p.val)).2,
    (abs_le.mp (ch_bound (-3) p.val)).2,(abs_le.mp (ch_bound 5 p.val)).2,
    (abs_le.mp (ch_bound (-15) p.val)).2,(abs_le.mp (ch_bound d p.val)).1,
    (abs_le.mp (ch_bound (d*(-3)) p.val)).1,(abs_le.mp (ch_bound (d*5) p.val)).1,
    (abs_le.mp (ch_bound (d*(-15)) p.val)).1]

theorem many_primes {m : ℤ} (h0 : m ≠ 0) (hn : ¬ ∃ y : ℤ, m^2+4=5*y^2)
    (hA : BddL A) (hAt : BddL (fun n => A n*ch (-3) n))
    (N : ℕ) : ∃ p : ℕ, N < p ∧ SplitPrime (disc m) p := by
  by_contra! hno
  let C := N + (disc m).natAbs
  apply must_split h0 hn hA hAt (32*(C:ℝ)) (by positivity)
  intro p
  have hy : 0 < (p.val:ℝ) := by exact_mod_cast p.2.pos
  by_cases he : p.val ≤ C
  · refine (prime_exception _ _).trans (add_le_add le_rfl ?_)
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ hy).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by norm_num))
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  by_cases hg : Good p.val
  · unfold C at he
    apply (prime_estimate (disc m) p hg (hno _ (by omega)) (by omega)).resolve_right
    exact (disc_neg m).ne
  · simp [A_bad hg, ch, hg]

end Jagy.Oriented

namespace Jagy.Oriented
open Polynomial

lemma cubic_root {F : Type} [Field F] [IsAlgClosed F] (b : F) :
    ∃ x : F, x^3+3*x+b = 0 := by
  let f : F[X] := X^3+C 3 * X + C b
  have hd : f.natDegree = 3 := by unfold f;compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f
    (Polynomial.degree_ne_of_natDegree_ne (n:=0) (by omega))
  exact ⟨x, by simpa [Polynomial.IsRoot, f] using hx⟩

lemma pair_zero {F : Type} [Field F] {b u v : F} (hu : u^3+3*u+b = 0)
    (hv : v^3+3*v+b = 0) (hne : u ≠ v) : u^2+u*v+v^2+3 = 0 := by
  have h : (u-v)*(u^2+u*v+v^2+3) = 0 := by linear_combination hu - hv
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)

lemma cubic_cycle {F : Type} [Field F] [IsAlgClosed F] (b : F) (f : F →+* F) (hb : f b = b)
    (hn : ∀ u : F, u^3+3*u+b = 0 → f u ≠ u) :
    ∃ z : F, f z = z ∧ -3*(b^2+4) = z*z := by
  obtain ⟨u,hu⟩ := cubic_root b
  let v := f u
  have hv : v^3+3*v+b=0 := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hb,map_zero] using congrArg f hu
  have h := pair_zero hu hv (hn u hu).symm
  let w := -u-v
  have hw : w^3+3*w+b=0 := by
    unfold w
    linear_combination hu - (2*u+v)*h
  have hfv : f v = w := by
    have t : f v ^ 3 + 3 * f v + b = 0 := by
      simpa only [map_add,map_mul,map_pow,map_ofNat,hb,map_zero] using congrArg f hv
    have h' := pair_zero hv t (hn v hv).symm
    have hz : (u-f v)*(u+v+f v)=0 := by linear_combination h-h'
    have hne : u-f v ≠ 0 := by
      intro he
      apply hn w hw
      unfold w
      rw [map_sub,map_neg, ← sub_eq_zero.mp he]
      change -v-u=_
      ring
    unfold w
    linear_combination (mul_eq_zero.mp hz).resolve_left hne
  have hfw : f w = u := by
    unfold w
    rw [map_sub,map_neg,hfv]
    unfold w v
    ring
  refine ⟨(v-w)*(u^2+1),?_,?_⟩
  · rw [map_mul,map_sub,map_add,map_pow,map_one,hfv,hfw]
    change (w-u)*(v^2+1) = _
    unfold w
    linear_combination -(u+v)*h
  · rw [show b = -(u^3+3*u) by linear_combination hu]
    unfold w
    linear_combination -4*(u^2+1)^2*h

lemma mod_cubic (m : ℤ) {p : ℕ} (hp : p.Prime) (hd : jacobiSym (disc m) p = -1) :
    ∃ w : ZMod p, w^3+3*w+(m:ZMod p)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  let f := frobenius F p
  let i : ZMod p →+* F := ZMod.castHom dvd_rfl F
  have down : ∀ u : F, f u = u → ∃ x : ZMod p, i x = u := by
    intro u hu
    have h := (Subfield.mem_bot_iff_pow_eq_self F p).mpr hu
    rw [← ZMod.fieldRange_castHom_eq_bot p] at h
    exact h
  by_contra! hn
  have hn' : ∀ u : F, u^3+3*u+(m:F)=0 → f u ≠ u := by
    intro u hu he
    obtain ⟨x,rfl⟩ := down u he
    apply hn x
    apply i.injective
    rw [map_add,map_add,map_mul,map_pow,map_ofNat,map_intCast,map_zero]
    exact hu
  obtain ⟨z,hz,hzz⟩ := cubic_cycle (m:F) f (map_intCast _ _) hn'
  obtain ⟨x,rfl⟩ := down z hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hd
  refine ⟨x,i.injective ?_⟩
  rw [map_intCast,map_mul]
  unfold disc
  push_cast
  exact hzz

end Jagy.Oriented

namespace Jagy.Oriented
variable {n : ℕ} {r : ZMod n} {a b : ℤ}

lemma Rep.primitive (h : Rep r a b) (hn : Good n) (hr : root r) (hg : g n = 1) :
    a.gcd b = 1 := by
  let : NeZero n := ⟨hn.pos.ne'⟩
  let t : ℤ := r.val
  have ht : (t:ZMod n) = r := by simp [t]
  obtain ⟨k,hk⟩ : (n:ℤ) ∣ a+b*t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht,h.hv]
  obtain ⟨j,hj⟩ : (n:ℤ) ∣ t^2-t+4 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ht]; exact hr
  have hq := h.hq
  rw [hg,one_mul] at hq
  unfold Q at hq
  apply Int.isCoprime_iff_gcd_eq_one.mp
  refine ⟨k,k*(1-t)+b*j,?_⟩
  apply mul_left_cancel₀ (by exact_mod_cast hn.pos.ne' : (n:ℤ) ≠ 0)
  linear_combination hq - (a+(1-t)*b)*hk - b^2*hj

lemma unit_b (hab : a.gcd b = 1) (hq : Q a b = (n:ℤ)) : IsUnit (b:ZMod n) := by
  have hu : IsCoprime b a := (Int.isCoprime_iff_gcd_eq_one.mpr hab).symm
  have hv : IsCoprime b (n:ℤ) := by
    rw [← hq, show Q a b = a^2+b*(a+4*b) by unfold Q;ring]
    exact hu.pow_right.add_mul_left_right _
  have hw : IsCoprime (b:ZMod n) 0 := by
    simpa using hv.map (Int.castRingHom (ZMod n))
  exact hw.isUnit_of_dvd (dvd_zero _)

lemma angle_of_Q {n : ℕ} (hn : Good n) (hq : Q a b = (n:ℤ)) : g n = 1 := by
  have ht : ((a:ZMod 3)-b)^2=(n:ZMod 3) := by rw [← q3,hq,Int.cast_natCast]
  have hu := hn.n3
  have he := (by decide : ∀ x y : ZMod 3, x^2=y → y≠0 → y=1) _ _ ht hu
  simp [g,he]

lemma primitive_root {n : ℕ} (hn : Good n) (hab : a.gcd b = 1) (hq : Q a b = (n:ℤ)) :
    ∃ r : Roots n, Rep r.val a b := by
  have hu := unit_b hab hq
  let r : ZMod n := (hu.unit⁻¹).val * (-a:ZMod n)
  have hr : (a:ZMod n)+b*r=0 := by
    unfold r
    rw [← mul_assoc,show (b:ZMod n)*(hu.unit⁻¹).val = 1 from hu.unit.val_inv,one_mul,add_neg_cancel]
  have hz : ((Q a b:ℤ):ZMod n)=0 := by rw [hq];simp
  unfold Q at hz
  push_cast at hz
  have hroot : root r := by
    apply (hu.pow 2).mul_right_inj.mp
    linear_combination hz - ((a:ZMod n)+b-b*r)*hr
  refine ⟨⟨r,hn,hroot⟩,hr,?_,?_⟩
  · rw [angle_of_Q hn hq,one_mul,hq]
  · rw [angle_of_Q hn hq]; simp

end Jagy.Oriented

namespace Jagy.Oriented

abbrev RootOne (n : ℕ) := {r : Roots n // g n = 1}
abbrev RI := Σ n, RootOne n
abbrev NZ := {d : ℤ // d ≠ 0}

noncomputable def pair (r : RI) : ℤ × ℤ :=
  let h := exists_rep r.2.val.2.1 r.2.val.2.2
  (h.choose,h.choose_spec.choose)

lemma pair_spec (r : RI) : Rep r.2.val.val (pair r).1 (pair r).2 :=
  (exists_rep r.2.val.2.1 r.2.val.2.2).choose_spec.choose_spec

lemma pair_norm (r : RI) : Q (pair r).1 (pair r).2 = (r.1:ℤ) := by
  rw [(pair_spec r).hq,r.2.2,one_mul]

lemma pair_gcd (r : RI) : (pair r).1.gcd (pair r).2 = 1 :=
  (pair_spec r).primitive r.2.val.2.1 r.2.val.2.2 r.2.2

lemma pair_nz (r : RI) : (pair r).1 ≠ 0 ∨ (pair r).2 ≠ 0 := by
  by_contra! h
  have hh := (Int.gcd_eq_zero_iff.mpr h)
  rw [pair_gcd] at hh
  contradiction

noncomputable def scale (t : NZ × RI) : ℤ × ℤ :=
  let z := pair t.2
  (t.1.val*z.1,t.1.val*z.2)

lemma scale_gcd (t : NZ × RI) : (scale t).1.gcd (scale t).2 = t.1.val.natAbs := by
  simp [scale,Int.gcd_mul_left,pair_gcd]

lemma scale_norm (t : NZ × RI) :
    Q (scale t).1 (scale t).2 = (t.1.val.natAbs:ℤ)^2*t.2.1 := by
  rw [Int.natAbs_sq,← pair_norm t.2]
  simp only [scale,Q]
  ring

lemma pair_inj {n : ℕ} {r s : RootOne n}
    (h : ((pair ⟨n,r⟩).1:ZMod n)+(pair ⟨n,r⟩).2*s.val.val=0) : r = s := by
  have hu := unit_b (pair_gcd ⟨n,r⟩) (pair_norm ⟨n,r⟩)
  apply Subtype.ext
  apply Subtype.ext
  apply hu.mul_right_inj.mp
  exact add_left_cancel ((pair_spec ⟨n,r⟩).hv.trans h.symm)

lemma scale_inj : Function.Injective scale := by
  rintro ⟨d,r⟩ ⟨e,s⟩ h
  have hd : d.val.natAbs = e.val.natAbs := by
    change ((d,r) : NZ × RI).1.val.natAbs = ((e,s) : NZ × RI).1.val.natAbs
    rw [← scale_gcd,← scale_gcd,h]
  have hn := scale_norm (d,r)
  rw [h,scale_norm] at hn
  simp only [hd] at hn
  have he : (s.1:ℤ)=r.1 := mul_left_cancel₀
    (pow_ne_zero 2 (by exact_mod_cast Int.natAbs_ne_zero.mpr e.2 : (e.val.natAbs:ℤ) ≠ 0)) hn
  have hn' : s.1=r.1 := by exact_mod_cast he
  rcases r with ⟨n,r⟩
  rcases s with ⟨m,s⟩
  change m=n at hn'
  subst m
  have hh := Prod.mk.inj (show (d.val*(pair ⟨n,r⟩).1,d.val*(pair ⟨n,r⟩).2) =
    (e.val*(pair ⟨n,s⟩).1,e.val*(pair ⟨n,s⟩).2) from h)
  have heq : r = s := by
    apply pair_inj
    have hs := (pair_spec ⟨n,s⟩).hv
    rcases Int.natAbs_eq_natAbs_iff.mp hd with h1|h1
    · rw [h1] at hh
      rw [mul_left_cancel₀ e.2 hh.1,mul_left_cancel₀ e.2 hh.2]
      exact hs
    · rw [h1,neg_mul,neg_mul,← mul_neg,← mul_neg] at hh
      have ha := congrArg Neg.neg (mul_left_cancel₀ e.2 hh.1)
      have hb := congrArg Neg.neg (mul_left_cancel₀ e.2 hh.2)
      simp only [neg_neg] at ha hb
      rw [ha,hb,Int.cast_neg,Int.cast_neg,neg_mul,← neg_add]
      exact neg_eq_zero.mpr hs
  subst s
  have ht : d = e := by
    apply Subtype.ext
    rcases pair_nz ⟨n,r⟩ with ha|hb
    · exact mul_right_cancel₀ ha hh.1
    · exact mul_right_cancel₀ hb hh.2
  rw [ht]

end Jagy.Oriented

namespace Jagy.Oriented

def qn (z : ℤ × ℤ) := (Q z.1 z.2).natAbs

lemma qn_eq (z : ℤ × ℤ) : (qn z:ℤ)=Q z.1 z.2 := by
  apply Int.natAbs_of_nonneg
  nlinarith [qBound z.1 z.2, sq_nonneg z.1,sq_nonneg z.2]

lemma qn_scale (t : NZ × RI) : qn (scale t) = t.1.val.natAbs^2*t.2.1 := by
  have ht := (qn_eq (scale t)).trans (scale_norm t)
  exact_mod_cast ht

lemma scale_range (z : ℤ × ℤ) (hz : Good (qn z)) : z ∈ Set.range scale := by
  rcases z with ⟨a,b⟩
  have hp : 0 < a.gcd b := by
    by_contra! he
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp (by omega : a.gcd b = 0)
    exact (by decide : ¬Good (qn (0,0))) hz
  let d := a.gcd b
  obtain ⟨c,t,hct,hc,ht⟩ := Int.exists_gcd_one hp
  let n := qn (c,t)
  have hq : Q c t = (n:ℤ) := (qn_eq (c,t)).symm
  have he : qn (a,b) = d^2*n := by
    have hi : (qn (a,b):ℤ) = (d:ℤ)^2*n := by
      rw [qn_eq,← hq]
      change Q a b = _
      rw [show a = c*d from hc,show b=t*d from ht]
      unfold Q
      ring
    exact_mod_cast hi
  rw [he] at hz
  have hn := (good_mul.mp hz).2
  have hd : (d:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨r,hr⟩ := primitive_root hn hct hq
  let s : RI := ⟨n,r,angle_of_Q hn hq⟩
  have hs : Rep r.val (pair s).1 (pair s).2 := pair_spec s
  rcases Rep.sgn hn hs hr with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨(⟨d,hd⟩,s),?_⟩
    change ((d:ℤ)*(pair s).1,(d:ℤ)*(pair s).2) = (a,b)
    rw [h1,h2,mul_comm (d:ℤ) c,mul_comm (d:ℤ) t]
    exact Prod.ext hc.symm ht.symm
  · refine ⟨(⟨-(d:ℤ),neg_ne_zero.mpr hd⟩,s),?_⟩
    change (-(d:ℤ)*(pair s).1,-(d:ℤ)*(pair s).2) = (a,b)
    rw [h1,h2,neg_mul_neg,neg_mul_neg,mul_comm (d:ℤ) c,mul_comm (d:ℤ) t]
    exact Prod.ext hc.symm ht.symm

lemma good_sq (m : ℕ) : Good (m^2) ↔ Good m := by
  rw [sq,good_mul,and_self]

lemma T_scale {d : ℤ} (hd : Good d.natAbs) (b : ℤ) : T ((d*b:ℤ):ZMod 3) = T (b:ZMod 3) := by
  have h0 : (d:ZMod 3) ≠ 0 := by
    intro h
    have h3 : (3:ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp h
    exact good3 hd (Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr h3))
  simp [T,h0]

end Jagy.Oriented

namespace Jagy.Oriented
open Finset
noncomputable def Cnt (n : ℕ) : ℝ := Fintype.card (Roots n)

lemma coeff_Cnt : Coeff Cnt := by
  refine ⟨?_,?_,?_,?_⟩
  · have h : Fintype.card (Roots 1) ≤ 1 := by
      have ha : Subsingleton (Roots 1) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr ha
    have ha := A_le 1
    rw [A_one, abs_one] at ha
    exact le_antisymm (by unfold Cnt;exact_mod_cast h) ha
  · intro m n h
    simp [Cnt,Fintype.card_congr (Roots.crt h),Fintype.card_prod]
  · intro n h
    let : IsEmpty (Roots n) := ⟨fun r => h r.2.1⟩
    simp [Cnt]
  · intro p k hp hk
    unfold Cnt
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Roots.card_pow hp hk

noncomputable def rootTerm (s : ℝ) (r : RI) := (T (rho r.2.val.val):ℝ) * term s r.1

lemma rootTerm_sum {s : ℝ} (hs : 1 < s) : Summable (rootTerm s) := by
  have h0 : Summable (fun r : RI => 2*term s r.1) := by
    apply (summable_sigma_of_nonneg (fun r => mul_nonneg (by norm_num) (term_nonneg _ _))).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    apply ((coeff_Cnt.summable hs).mul_left 2).of_norm_bounded
    intro n
    simp only [tsum_fintype,sum_const,card_univ,nsmul_eq_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := term_nonneg s n; positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by unfold Cnt;exact_mod_cast
        (Fintype.card_subtype_le (α:=Roots n) (fun _ => g n = 1))) (term_nonneg s _)) (by norm_num)
  apply h0.of_norm_bounded
  intro r
  rw [rootTerm,Real.norm_eq_abs,abs_mul,abs_of_nonneg (term_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (by unfold T;split <;> norm_num) (term_nonneg _ _)

lemma rootTerm_one (s : ℝ) (n : ℕ) :
    ∑' r : RootOne n, rootTerm s ⟨n,r⟩ =
      A n * term s n + A n * ch (-3) n * term s n := by
  rw [tsum_fintype]
  by_cases hn : Good n
  · rw [ch3_g hn]
    by_cases hg : g n = 1
    · rw [if_pos hg]
      have he : ∑ r : RootOne n, rootTerm s ⟨n,r⟩ =
          ∑ r : Roots n, (U (rho r.val) * (2*term s n)) := by
        apply Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hg))
        intro r
        change ((T (rho r.val.val)):ℝ)*term s n = U (rho r.val.val)*(2*term s n)
        unfold U
        ring
      rw [he,← sum_mul,← A]
      ring
    · let : IsEmpty (RootOne n) := ⟨fun r => hg r.2⟩
      rw [if_neg hg,Fintype.sum_empty]
      ring
  · let : IsEmpty (RootOne n) := ⟨fun r => hn r.val.2.1⟩
    simp [A_bad hn]

lemma rootTerm_L {s : ℝ} (hs : 1 < s) :
    ∑' r : RI, rootTerm s r = L A s + L (fun i => A i*ch (-3) i) s := by
  rw [(rootTerm_sum hs).tsum_sigma]
  simp_rw [rootTerm_one]
  exact (coeff_A.summable hs).tsum_add ((ch_twist (-3)).summable hs)

end Jagy.Oriented

namespace Jagy.Oriented

noncomputable def facT (s : ℝ) (d : NZ) : ℝ :=
  if Good d.val.natAbs then term s (d.val.natAbs^2) else 0

noncomputable def wt (x b : ℤ) : ℝ :=
  if Good (qn (x+b,b)) then T (b:ZMod 3) else 0
noncomputable def lat (s : ℝ) (z : ℤ × ℤ) : ℝ :=
  wt (z.1-z.2) z.2 * term s (qn z)

lemma facT_nonneg (s : ℝ) (d : NZ) : 0 ≤ facT s d := by
  unfold facT;split;apply term_nonneg;exact le_rfl

lemma term_le {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 0 < n) : term s n ≤ 1/(n:ℝ) :=
  one_div_le_one_div_of_le (by positivity) (Real.self_le_rpow_of_one_le
    (by exact_mod_cast hn : (1:ℝ) ≤ n) hs.le)

lemma facT_sum {s : ℝ} (hs : 1 < s) : Summable (facT s) := by
  refine ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).subtype
    (fun d : ℤ => d ≠ 0)).of_norm_bounded ?_
  intro d
  rw [Real.norm_eq_abs,abs_of_nonneg (facT_nonneg _ _)]
  change facT s d ≤ 1/(d.val:ℝ)^2
  unfold facT
  split
  · have hu : 0 < d.val.natAbs := Int.natAbs_pos.mpr d.2
    have he : ((d.val.natAbs^2:ℕ):ℝ) = (d.val:ℝ)^2 := by
      rw [←Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [← he]
    exact term_le hs (by positivity)
  · positivity

lemma facT_lb {s : ℝ} (hs : 1 < s) : 1 ≤ ∑' d, facT s d := by
  have he := (facT_sum hs).le_tsum ⟨1,by decide⟩ (fun _ _ => facT_nonneg _ _)
  simpa [facT,show Good 1 by decide,term_one] using he

lemma lat_scale (s : ℝ) (t : NZ × RI) : lat s (scale t) = facT s t.1 * rootTerm s t.2 := by
  unfold lat wt
  rw [sub_add_cancel,qn_scale,term_mul]
  have hg := t.2.2.val.2.1
  by_cases hd : Good t.1.val.natAbs
  · have hg' := good_mul.mpr ⟨(good_sq _).mpr hd,hg⟩
    rw [if_pos hg',facT,if_pos hd,rootTerm,(pair_spec t.2).angle_one hg t.2.2.2]
    rw [show (scale t).2 = t.1.val*(pair t.2).2 from rfl,T_scale hd]
    ring
  · have hg' : ¬Good (t.1.val.natAbs^2*t.2.1) :=
      fun h => hd ((good_sq _).mp (good_mul.mp h).1)
    rw [if_neg hg',facT,if_neg hd,zero_mul,zero_mul]

lemma lat_zero (s : ℝ) (z : ℤ × ℤ) (h : z ∉ Set.range scale) : lat s z = 0 := by
  rw [lat,wt,sub_add_cancel,if_neg (mt (scale_range z) h),zero_mul]

lemma lat_sum {s : ℝ} (hs : 1 < s) : Summable (lat s) := by
  apply (scale_inj.summable_iff (lat_zero s)).mp
  exact ((facT_sum hs).norm.mul_norm (rootTerm_sum hs).norm).of_norm.congr
    (fun t => (lat_scale s t).symm)

lemma lat_L {s : ℝ} (hs : 1 < s) :
    ∑' z, lat s z = (∑' d, facT s d) * (L A s + L (fun i => A i*ch (-3) i) s) := by
  have hw : Function.support (lat s) ⊆ Set.range scale :=
    fun z h => by by_contra he; exact h (lat_zero _ _ he)
  rw [← scale_inj.tsum_eq hw]
  simp_rw [lat_scale]
  have ht := ((facT_sum hs).norm.mul_norm (rootTerm_sum hs).norm).of_norm
  rw [ht.tsum_prod]
  simp only [tsum_mul_left,tsum_mul_right,rootTerm_L hs]

end Jagy.Oriented

namespace Jagy.Oriented
open Finset
def shape (x b : ℤ) := qn (x+b,b)

lemma shape_eq (x b : ℤ) : (shape x b:ℤ) = x^2+3*x*b+6*b^2 := by
  rw [shape,qn_eq]
  dsimp [Q]
  ring

lemma wt2 (x b : ℤ) : wt x b ≤ 2 := by
  unfold wt T
  split_ifs <;> norm_num

lemma shift10 (x b d : ℤ) : Good (shape x (b+10*d)) ↔ Good (shape x b) := by
  apply good_congr
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd,shape_eq,shape_eq]
  refine ⟨-(x*d+4*b*d+20*d^2),?_⟩
  norm_num
  ring

lemma wt30 (x b d : ℤ) : wt x (b+30*d)=wt x b := by
  have he : Good (qn (x+(b+30*d),b+30*d)) ↔ Good (qn (x+b,b)) := by
    rw [show (30:ℤ)*d=10*(3*d) by ring]
    exact shift10 x b (3*d)
  unfold wt
  simp only [he]
  push_cast
  rw [show (30:ZMod 3)=0 by decide,zero_mul,add_zero]

lemma wt_zero (x b d : ℤ) (hd : d=1 ∨ d= -1) :
    wt x b + wt x (b+10*d) + wt x (b+20*d) = 0 := by
  have ht : ∀ c u : ZMod 3, u=1 ∨ u= -1 →
      T c + T (c+10*u) + T (c+20*u) = 0 := by decide
  have hd' : (d:ZMod 3)=1 ∨ (d:ZMod 3)= -1 := by rcases hd with rfl|rfl <;> simp
  have he := congrArg (fun k : ℤ => (k:ℝ)) (ht b d hd')
  push_cast at he
  have hv : Good (shape x (b+20*d)) ↔ Good (shape x b) := by
    rw [show (20:ℤ)*d=10*(2*d) by ring]
    exact shift10 x b (2*d)
  unfold wt
  change (if Good (shape x b) then _ else _) +
    (if Good (shape x (b+10*d)) then _ else _) +
    (if Good (shape x (b+20*d)) then _ else _) = _
  simp only [shift10,hv]
  split
  · push_cast
    exact he
  · norm_num

def walk (b d : ℤ) (i : ℕ) := b+i*d
lemma walk_add (b d : ℤ) (i j : ℕ) : walk b d (i+j) = walk b d i+j*d := by
  unfold walk; push_cast; ring

lemma wt_sum (x b d : ℤ) (hd : d=1 ∨ d= -1) (N : ℕ) :
    ∑ i ∈ range N, wt x (walk b d i) ≤ 60 := by
  let f (i : ℕ) := wt x (walk b d i)
  have hp : Function.Periodic f 30 := by
    intro i
    dsimp [f]
    rw [walk_add]
    push_cast
    exact wt30 _ _ _
  have hz : ∑ i ∈ range 30, f i = 0 := by
    rw [show 30=10+10+10 from rfl, sum_range_add, sum_range_add f 10 10,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    dsimp [f]
    rw [add_comm 10 i,add_comm 20 i,walk_add,walk_add]
    exact wt_zero _ _ _ hd
  apply period_sum_le (by decide) hp hz _ N
  intro n hn
  apply le_trans (sum_le_sum (s:=range n) (fun i _ => show f i ≤ 2 from wt2 _ _))
  rw [sum_const,card_range,nsmul_eq_mul]
  have : (n:ℝ) < 30 := by exact_mod_cast hn
  linarith

end Jagy.Oriented

namespace Jagy.Oriented

lemma shape_lower (x b : ℤ) : x^2 ≤ 2*(shape x b:ℤ) := by
  rw [shape_eq]
  nlinarith [sq_nonneg (x+3*b),sq_nonneg b]

lemma shape_pos {x : ℤ} (hx : x ≠ 0) (b : ℤ) : 0 < shape x b := by
  have := shape_lower x b
  have h := sq_pos_of_ne_zero hx
  omega

lemma shape_incr (x b d : ℤ) (hd : d=1 ∨ d= -1) (hb : 0 ≤ d*(x+4*b)) (i : ℕ) :
    shape x (walk b d i) ≤ shape x (walk b d (i+1)) := by
  rw [← Int.ofNat_le, shape_eq,shape_eq]
  unfold walk
  push_cast
  rcases hd with rfl|rfl <;> nlinarith

noncomputable def lineT (s : ℝ) (x b : ℤ) := wt x b * term s (shape x b)

lemma ray {s : ℝ} (hs : 1 < s) {x : ℤ} (hx : x ≠ 0) (b d : ℤ)
    (hd : d=1 ∨ d= -1) (hb : 0 ≤ d*(x+4*b))
    (h : Summable (fun i => lineT s x (walk b d i))) :
    ∑' i, lineT s x (walk b d i) ≤ 120*(1/(x:ℝ)^2) := by
  apply h.tsum_le_of_sum_range_le
  intro n
  have hh := weighted_sum (fun i => wt x (walk b d i)) (fun i => term s (shape x (walk b d i)))
    60 (wt_sum _ _ _ hd) (fun _ => term_nonneg _ _)
    (fun i => term_anti hs (shape_pos hx _) (shape_incr _ _ _ hd hb i)) n
  apply hh.trans
  rw [show walk b d 0=b by simp [walk]]
  have ht := term_le hs (shape_pos hx b)
  have hv : (x:ℝ)^2 ≤ 2*(shape x b:ℝ) := by exact_mod_cast shape_lower x b
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 60)).trans
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  have hp : 0 < (shape x b:ℝ) := by exact_mod_cast shape_pos hx b
  rw [← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ hp (sq_pos_of_ne_zero hx')).mpr
  linarith

lemma line_zero (s : ℝ) (b : ℤ) : lineT s 0 b = 0 := by
  have hg : ¬ Good (shape 0 b) := by
    intro h
    apply good3 h
    have he : (shape 0 b:ℤ) = 6*b^2 := by rw [shape_eq];ring
    omega
  change (if Good (shape 0 b) then _ else _) * _ = _
  rw [if_neg hg,zero_mul]

end Jagy.Oriented

namespace Jagy.Oriented

def start (x : ℤ) := -(x/4)

def shear : Equiv.Perm (ℤ × ℤ) where
  toFun z := (z.1+(start z.1+z.2),start z.1+z.2)
  invFun z := (z.1-z.2,z.2-start (z.1-z.2))
  left_inv z := by simp
  right_inv z := by simp

lemma lat_shear (s : ℝ) (x b : ℤ) :
    lat s (shear (x,b)) = lineT s x (start x+b) := by
  simp [shear,lat,lineT,shape]

lemma line_bound {s : ℝ} (hs : 1 < s) (x : ℤ) :
    ∑' b : ℤ, lat s (shear (x,b)) ≤ 240*(1/(x:ℝ)^2) := by
  simp_rw [lat_shear]
  by_cases hx : x = 0
  · simp [hx,line_zero]
  let f := fun b => lineT s x (start x+b)
  have hf : Summable f := by
    simpa only [Function.comp_apply,lat_shear,f] using
      (shear.summable_iff.mpr (lat_sum hs)).prod_factor x
  have h1 : Summable (fun n : ℕ => f n) :=
    hf.comp_injective (show Function.Injective (fun i : ℕ => (i:ℤ)) from Nat.cast_injective)
  have h2 : Summable (fun n : ℕ => f (-(n+1:ℤ))) :=
    hf.comp_injective (show Function.Injective (fun i : ℕ => -((i:ℤ)+1)) by
      intro i j he; dsimp at he; omega)
  have hi : ∀ n : ℕ, f n = lineT s x (walk (start x) 1 n) := fun n => by simp [walk,f]
  have hj : ∀ n : ℕ, f (-((n:ℤ)+1)) = lineT s x (walk (start x-1) (-1) n) := by
    intro n; unfold f walk;congr 1;ring
  have hu := ray hs hx (start x) 1 (Or.inl rfl) (by unfold start;omega)
    (h1.congr hi)
  have hv := ray hs hx (start x-1) (-1) (Or.inr rfl) (by unfold start;omega)
    (h2.congr hj)
  change ∑' b, f b ≤ _
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  simp_rw [hi,hj]
  linarith

lemma line_total {s : ℝ} (hs : 1 < s) :
    ∑' z, lat s z ≤ ∑' x : ℤ, 240*(1/(x:ℝ)^2) := by
  have ht := shear.summable_iff.mpr (lat_sum hs)
  rw [← shear.tsum_eq (lat s)]
  change ∑' z, (lat s ∘ shear) z ≤ _
  rw [ht.tsum_prod]
  exact ht.prod.tsum_le_tsum (line_bound hs)
    ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left _)

lemma oriented_bounds : BddL A ∧ BddL (fun n => A n*ch (-3) n) := by
  let B := ∑' x : ℤ, 240*(1/(x:ℝ)^2)
  have ht (s : ℝ) (hs : 1 < s) : L A s + L (fun n => A n*ch (-3) n) s ≤ B := by
    have hl := line_total hs
    rw [lat_L hs] at hl
    exact le_trans (le_mul_of_one_le_left
      (add_nonneg (coeff_A.L_nonneg hs) ((ch_twist (-3)).L_nonneg hs)) (facT_lb hs)) hl
  exact ⟨⟨B+1,fun s hs _ => by linarith [ht s hs, (ch_twist (-3)).L_nonneg hs]⟩,
    ⟨B+1,fun s hs _ => by linarith [ht s hs, coeff_A.L_nonneg hs]⟩⟩

theorem prime_supply {m : ℤ} (h0 : m ≠ 0) (hn : ¬ ∃ y : ℤ, m^2+4=5*y^2)
    (N : ℕ) : ∃ p : ℕ, N < p ∧ p.Prime ∧ 5 < p ∧ ∃ a b : ℤ, Q a b = (p:ℤ) ∧
      (b:ZMod 3) ≠ 0 ∧ ∃ w : ZMod p, w^3 + 3*w + (m:ZMod p) = 0 := by
  obtain ⟨p,hN,hp,h5,a,b,hq,hb,hd⟩ :=
    many_primes h0 hn oriented_bounds.1 oriented_bounds.2 N
  exact ⟨p,hN,hp,h5,a,b,hq,hb,mod_cubic m hp hd⟩

end Jagy.Oriented

namespace Jagy
open OMA.S_mo_185469

def Certificate (m : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 < p ∧ ∃ a b : ℤ, Q a b = (p:ℤ) ∧
    (b : ZMod 3) ≠ 0 ∧ ∃ w : ZMod p, w^3 + 3*w + (m:ZMod p) = 0

theorem fromCertificate {m : ℤ} (h : Certificate m) : ∃ x y z : ℤ, f x y z = m := by
  obtain ⟨p,hp,h5,a,b,hq,hb,w,hw⟩ := h
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : ((Q a b : ℤ) : ZMod 3) ≠ 0 := by
    rw [hq]
    push_cast
    intro hh
    have hd := (ZMod.natCast_eq_zero_iff p 3).mp hh
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  obtain ⟨v,hv,ha,ht⟩ := Jagy.split h5 hq hb
  obtain ⟨A,B,z,he,h3,hA⟩ := force h5 m v w hv ht hw
  obtain ⟨x,y,hxy⟩ := rotate hp.pos hq hp3 hb hv ha hA h3
  refine ⟨x,y,-z,?_⟩
  unfold f
  linear_combination hxy + he

theorem remaining : OMA.R_mo_185469_R1.H2 := by
  intro m hn ht
  have hm : m ≠ 0 := fun he => ht 0 (by simp [he])
  obtain ⟨p,_,hp,h5,h⟩ := Oriented.prime_supply hm hn 0
  exact fromCertificate ⟨p,hp,h5,h⟩

end Jagy

theorem OMA.solution : type_of% @OMA.S_mo_185469.main :=
  OMA.R_mo_185469_R1.main OMA.Mo185469H1.primeObstruction Jagy.remaining
