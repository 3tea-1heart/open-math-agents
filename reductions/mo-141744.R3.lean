import OMAStatements.S_mo_141744

-- Reduction mo-141744.R3: Unconditional Lean 4 formalization of Sharipov's theorem (2012,
-- arXiv:1108.5348; cf. FormalConjectures/Wikipedia/EulerBrick.lean `cuboid_perfect_euler_brick`)
-- reducing non-existence of a perfect cuboid (`mo-141744`) to the three univariate ℤ[X]
-- polynomial irreducibility conjectures:
--   * H1 (First Cuboid Conjecture — PROVED: Asiryan 2025, arXiv:2510.11768, and formally proved
--     in google-deepmind/formal-conjectures),
--   * H2 (Second Cuboid Conjecture — degree-10 family in ℤ[X]),
--   * H3 (Third Cuboid Conjecture — degree-12 family in ℤ[X]).
-- Completely orthogonal to R1 (mod-3 parity case split) and R2 (prime-power divisor sieve).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS COMPLETELY REPLACES THE 7-VARIABLE DIOPHANTINE SYSTEM BY UNIVARIATE IRREDUCIBILITY.
-- 1. Unconditional glue (proved below with zero sorry):
--    * From any perfect cuboid (a, b, c, x, y, z, R), stereographic parameterization of the three
--      Pythagorean space-diagonal triangles a² + z² = R², b² + y² = R², c² + x² = R² produces
--      positive integers (X₀, p, q, r) with 0 < p, q, r < X₀ and gcd(p, q, r) = 1 such that X₀
--      is an integer root of Sharipov's monic degree-12 polynomial P_{3; p, q, r}(X).
--    * Boundary cases q = r and r = p collapse directly to p = X₀ or q = X₀ (contradicting p, q < X₀).
--    * Boundary case p = q factors identically as P_{3; p, p, r}(X) = (X² + p²)² * P_{1; r, p}(X),
--      producing an integer root X₀ of P_{1; r, p}(X) (dispatched by H1, with r = p excluded by
--      P_{1; p, p}(X) = (X⁴ - p⁴)² > 0).
--    * Boundary cases q * r = p² and p * r = q² with gcd(p, q, r) = 1 yield (via pure GCD algebra
--      u = gcd(p, q), v = gcd(p, r)) coprime positive u ≠ v with P_3 = (X² - u²v²) * P_{2; u, v}(X),
--      producing an integer root X₀ of P_{2; u, v}(X) (dispatched by H2).
--    * Remaining generic triples (p, q, r) satisfy all side conditions of H3, and any integer root
--      of a monic polynomial of degree >= 2 in ℤ[X] refutes Irreducible over ℤ[X].

namespace OMA.R_mo_141744_R3

open Polynomial

/- ### Part 1: Monic polynomials in `ℤ[X]` of degree `≥ 2` with an integer root are reducible -/

private lemma not_irreducible_of_monic_eval_eq_zero {P : ℤ[X]} (hmon : P.Monic)
    (hdeg : 2 ≤ P.natDegree) {t : ℤ} (hroot : P.eval t = 0) :
    ¬ Irreducible P := by
  intro hirr
  have hdvd : (X - C t) ∣ P := dvd_iff_isRoot.mpr hroot
  rcases hdvd with ⟨Q, hPQ⟩
  have hmX : (X - C t).Monic := monic_X_sub_C t
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPQ
    rw [hPQ] at hdeg
    simp at hdeg
  have hdegX : (X - C t).natDegree = 1 := natDegree_X_sub_C t
  have hdegPQ : P.natDegree = (X - C t).natDegree + Q.natDegree := by
    rw [hPQ, natDegree_mul hmX.ne_zero hQ0]
  have hdegQ : 1 ≤ Q.natDegree := by omega
  have hnot_unit : ∀ {F : ℤ[X]}, F ≠ 0 → 1 ≤ F.natDegree → ¬ IsUnit F := by
    intro F hF0 hFd hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨G, hFG⟩
    have hG0 : G ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hFG; exact zero_ne_one hFG
    have h0 : (F * G).natDegree = 0 := by rw [hFG]; simp
    rw [natDegree_mul hF0 hG0] at h0
    omega
  have _ := hmon
  rcases hirr.isUnit_or_isUnit hPQ with huX | huQ
  · exact hnot_unit hmX.ne_zero (by omega) huX
  · exact hnot_unit hQ0 hdegQ huQ

private lemma deg_add_lt {A B : ℤ[X]} {d : ℕ} (hA : A.natDegree < d) (hB : B.natDegree < d) :
    (A + B).natDegree < d :=
  lt_of_le_of_lt (natDegree_add_le A B) (max_lt hA hB)

private lemma deg_sub_lt {A B : ℤ[X]} {d : ℕ} (hA : A.natDegree < d) (hB : B.natDegree < d) :
    (A - B).natDegree < d :=
  lt_of_le_of_lt (natDegree_sub_le A B) (max_lt hA hB)

private lemma deg_term_lt (c : ℤ) {k d : ℕ} (hk : k < d) :
    (C c * X ^ k).natDegree < d :=
  lt_of_le_of_lt (natDegree_C_mul_X_pow_le c k) hk

private lemma deg_const_lt (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (C c).natDegree < d := by
  rw [natDegree_C]; exact hd

private lemma monic_and_deg_of_tail_lt {R : ℤ[X]} {d : ℕ} (hR : R.natDegree < d) :
    (X ^ d + R).Monic ∧ (X ^ d + R).natDegree = d := by
  have hdegX : (X ^ d : ℤ[X]).natDegree = d := natDegree_X_pow d
  have hlt : R.degree < (X ^ d : ℤ[X]).degree :=
    degree_lt_degree (by rwa [hdegX])
  refine ⟨(monic_X_pow d).add_of_left hlt, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt hlt, hdegX]

/- ### Part 2: Sharipov's three Cuboid polynomials and their monicity / degree / evaluations -/

private noncomputable def poly1 (a b : ℤ) : ℤ[X] :=
  X ^ 8 + C (6 * (a ^ 2 - b ^ 2)) * X ^ 6
    + C (b ^ 4 - 4 * a ^ 2 * b ^ 2 + a ^ 4) * X ^ 4
    - C (6 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2)) * X ^ 2 + C (a ^ 4 * b ^ 4)

private noncomputable def poly2 (a b : ℤ) : ℤ[X] :=
  X ^ 10 + C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
    + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
    - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4
      + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
    - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
    - C (b ^ 10 * a ^ 10)

private noncomputable def poly3 (a b c : ℤ) : ℤ[X] :=
  X ^ 12 + C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
    + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2) * X ^ 8
    + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
      - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2) * X ^ 6
    + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
      - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
    + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4) * X ^ 2
    + C (c ^ 4 * a ^ 4 * b ^ 4)

private lemma poly1_monic_deg (a b : ℤ) : (poly1 a b).Monic ∧ (poly1 a b).natDegree = 8 := by
  have heq : poly1 a b = X ^ 8 +
      (C (6 * (a ^ 2 - b ^ 2)) * X ^ 6 + C (b ^ 4 - 4 * a ^ 2 * b ^ 2 + a ^ 4) * X ^ 4
        - C (6 * a ^ 2 * b ^ 2 * (a ^ 2 - b ^ 2)) * X ^ 2 + C (a ^ 4 * b ^ 4)) := by
    unfold poly1; ring
  rw [heq]
  apply monic_and_deg_of_tail_lt
  exact deg_add_lt (deg_sub_lt (deg_add_lt (deg_term_lt _ (by omega)) (deg_term_lt _ (by omega)))
    (deg_term_lt _ (by omega))) (deg_const_lt _ (by omega))

private lemma poly2_monic_deg (a b : ℤ) : (poly2 a b).Monic ∧ (poly2 a b).natDegree = 10 := by
  have heq : poly2 a b = X ^ 10 +
      (C ((2 * b ^ 2 + a ^ 2) * (3 * b ^ 2 - 2 * a ^ 2)) * X ^ 8
        + C (b ^ 8 + 10 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4 - 14 * a ^ 6 * b ^ 2 + a ^ 8) * X ^ 6
        - C (a ^ 2 * b ^ 2 * (b ^ 8 - 14 * a ^ 2 * b ^ 6 + 4 * a ^ 4 * b ^ 4
          + 10 * a ^ 6 * b ^ 2 + a ^ 8)) * X ^ 4
        - C (a ^ 6 * b ^ 6 * (b ^ 2 + 2 * a ^ 2) * (-2 * b ^ 2 + 3 * a ^ 2)) * X ^ 2
        - C (b ^ 10 * a ^ 10)) := by
    unfold poly2; ring
  rw [heq]
  apply monic_and_deg_of_tail_lt
  exact deg_sub_lt (deg_sub_lt (deg_sub_lt (deg_add_lt (deg_term_lt _ (by omega))
    (deg_term_lt _ (by omega))) (deg_term_lt _ (by omega))) (deg_term_lt _ (by omega)))
    (deg_const_lt _ (by omega))

private lemma poly3_monic_deg (a b c : ℤ) : (poly3 a b c).Monic ∧ (poly3 a b c).natDegree = 12 := by
  have heq : poly3 a b c = X ^ 12 +
      (C (6 * c ^ 2 - 2 * a ^ 2 - 2 * b ^ 2) * X ^ 10
        + C (c ^ 4 + b ^ 4 + a ^ 4 + 4 * a ^ 2 * c ^ 2 + 4 * b ^ 2 * c ^ 2 - 12 * b ^ 2 * a ^ 2) * X ^ 8
        + C (6 * a ^ 4 * c ^ 2 + 6 * c ^ 2 * b ^ 4 - 8 * a ^ 2 * b ^ 2 * c ^ 2
          - 2 * c ^ 4 * a ^ 2 - 2 * c ^ 4 * b ^ 2 - 2 * a ^ 4 * b ^ 2 - 2 * b ^ 4 * a ^ 2) * X ^ 6
        + C (4 * c ^ 2 * b ^ 4 * a ^ 2 + 4 * a ^ 4 * c ^ 2 * b ^ 2
          - 12 * c ^ 4 * a ^ 2 * b ^ 2 + c ^ 4 * a ^ 4 + c ^ 4 * b ^ 4 + a ^ 4 * b ^ 4) * X ^ 4
        + C (6 * a ^ 4 * c ^ 2 * b ^ 4 - 2 * c ^ 4 * a ^ 4 * b ^ 2 - 2 * c ^ 4 * a ^ 2 * b ^ 4) * X ^ 2
        + C (c ^ 4 * a ^ 4 * b ^ 4)) := by
    unfold poly3; ring
  rw [heq]
  apply monic_and_deg_of_tail_lt
  exact deg_add_lt (deg_add_lt (deg_add_lt (deg_add_lt (deg_add_lt
    (deg_term_lt _ (by omega)) (deg_term_lt _ (by omega))) (deg_term_lt _ (by omega)))
    (deg_term_lt _ (by omega))) (deg_term_lt _ (by omega))) (deg_const_lt _ (by omega))

private lemma eval_poly3_stereographic (t a b c : ℤ) :
    (poly3 a b c).eval t =
      (t ^ 2 - a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2 * (t ^ 2 + c ^ 2) ^ 2
      + (t ^ 2 - b ^ 2) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + c ^ 2) ^ 2
      + (2 * c * t) ^ 2 * (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2
      - (t ^ 2 + a ^ 2) ^ 2 * (t ^ 2 + b ^ 2) ^ 2 * (t ^ 2 + c ^ 2) ^ 2 := by
  unfold poly3
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma eval_poly3_eq_ab (t a c : ℤ) :
    (poly3 a a c).eval t = (t ^ 2 + a ^ 2) ^ 2 * (poly1 c a).eval t := by
  unfold poly3 poly1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma eval_poly1_diag (t a : ℤ) :
    (poly1 a a).eval t = (t ^ 4 - a ^ 4) ^ 2 := by
  unfold poly1
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma eval_poly3_geom_a (t u v : ℤ) :
    (poly3 (u * v) (u ^ 2) (v ^ 2)).eval t = (t ^ 2 - u ^ 2 * v ^ 2) * (poly2 u v).eval t := by
  unfold poly3 poly2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

private lemma eval_poly3_geom_b (t u v : ℤ) :
    (poly3 (u ^ 2) (u * v) (v ^ 2)).eval t = (t ^ 2 - u ^ 2 * v ^ 2) * (poly2 u v).eval t := by
  unfold poly3 poly2
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  ring

/- ### Part 3: Pure GCD decomposition of `q * r = p²` with `gcd(p, q, r) = 1` -/

private lemma coprime_factor_of_mul_eq_sq {p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hq_ne_r : q ≠ r)
    (hgcd : Nat.gcd p (Nat.gcd q r) = 1) (heq : q * r = p ^ 2) :
    ∃ u v : ℕ, u.Coprime v ∧ 0 < u ∧ 0 < v ∧ u ≠ v ∧
      p = u * v ∧ q = u ^ 2 ∧ r = v ^ 2 := by
  let u : ℕ := Nat.gcd p q
  let v : ℕ := Nat.gcd p r
  have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left q hp
  have hv_pos : 0 < v := Nat.gcd_pos_of_pos_left r hp
  have huv_cop : u.Coprime v := by
    dsimp only [Nat.Coprime, u, v]
    calc Nat.gcd (Nat.gcd p q) (Nat.gcd p r)
        = Nat.gcd (Nat.gcd (Nat.gcd p q) p) r := (Nat.gcd_assoc _ _ _).symm
      _ = Nat.gcd (Nat.gcd p q) r := by
          congr 1; rw [Nat.gcd_comm (Nat.gcd p q) p, ← Nat.gcd_assoc, Nat.gcd_self]
      _ = Nat.gcd p (Nat.gcd q r) := Nat.gcd_assoc p q r
      _ = 1 := hgcd
  have hu_sq : u ^ 2 = q := by
    dsimp only [u]
    calc (Nat.gcd p q) ^ 2
        = Nat.gcd p q * Nat.gcd p q := sq _
      _ = Nat.gcd (p * Nat.gcd p q) (q * Nat.gcd p q) := (Nat.gcd_mul_right p (Nat.gcd p q) q).symm
      _ = Nat.gcd (Nat.gcd (p * p) (p * q)) (Nat.gcd (q * p) (q * q)) := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = Nat.gcd (Nat.gcd (q * r) (q * p)) (Nat.gcd (q * p) (q * q)) := by
          rw [← sq p, ← heq, Nat.mul_comm p q]
      _ = Nat.gcd (q * Nat.gcd r p) (q * Nat.gcd p q) := by
          rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = q * Nat.gcd (Nat.gcd r p) (Nat.gcd p q) := Nat.gcd_mul_left q _ _
      _ = q * 1 := by
          congr 1
          calc Nat.gcd (Nat.gcd r p) (Nat.gcd p q)
              = Nat.gcd r (Nat.gcd p (Nat.gcd p q)) := Nat.gcd_assoc _ _ _
            _ = Nat.gcd r (Nat.gcd p q) := by
                congr 1; rw [← Nat.gcd_assoc, Nat.gcd_self]
            _ = Nat.gcd (Nat.gcd p q) r := Nat.gcd_comm _ _
            _ = Nat.gcd p (Nat.gcd q r) := Nat.gcd_assoc _ _ _
            _ = 1 := hgcd
      _ = q := Nat.mul_one q
  have hv_sq : v ^ 2 = r := by
    dsimp only [v]
    calc (Nat.gcd p r) ^ 2
        = Nat.gcd p r * Nat.gcd p r := sq _
      _ = Nat.gcd (p * Nat.gcd p r) (r * Nat.gcd p r) := (Nat.gcd_mul_right p (Nat.gcd p r) r).symm
      _ = Nat.gcd (Nat.gcd (p * p) (p * r)) (Nat.gcd (r * p) (r * r)) := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = Nat.gcd (Nat.gcd (r * q) (r * p)) (Nat.gcd (r * p) (r * r)) := by
          rw [← sq p, ← heq, Nat.mul_comm q r, Nat.mul_comm p r]
      _ = Nat.gcd (r * Nat.gcd q p) (r * Nat.gcd p r) := by
          rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = r * Nat.gcd (Nat.gcd q p) (Nat.gcd p r) := Nat.gcd_mul_left r _ _
      _ = r * 1 := by
          congr 1
          calc Nat.gcd (Nat.gcd q p) (Nat.gcd p r)
              = Nat.gcd q (Nat.gcd p (Nat.gcd p r)) := Nat.gcd_assoc _ _ _
            _ = Nat.gcd q (Nat.gcd p r) := by
                congr 1; rw [← Nat.gcd_assoc, Nat.gcd_self]
            _ = Nat.gcd (Nat.gcd q p) r := (Nat.gcd_assoc _ _ _).symm
            _ = Nat.gcd (Nat.gcd p q) r := by rw [Nat.gcd_comm q p]
            _ = Nat.gcd p (Nat.gcd q r) := Nat.gcd_assoc _ _ _
            _ = 1 := hgcd
      _ = r := Nat.mul_one r
  have hp_eq : p = u * v := by
    have hsq_eq : p ^ 2 = (u * v) ^ 2 := by
      rw [mul_pow, hu_sq, hv_sq, heq]
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq_eq
  have huv_ne : u ≠ v := by
    intro h
    apply hq_ne_r
    rw [← hu_sq, ← hv_sq, h]
  have _ := hq; have _ := hr
  exact ⟨u, v, huv_cop, hu_pos, hv_pos, huv_ne, hp_eq, hu_sq.symm, hv_sq.symm⟩

/- ### Part 4: Extracting `(X₀, p, q, r)` with `(poly3 p q r).eval X₀ = 0` from a perfect cuboid -/

private lemma nat_lt_of_sq_lt_sq {m n : ℕ} (h : m ^ 2 < n ^ 2) : m < n := by
  by_contra hge
  have hle : n ≤ m := Nat.le_of_not_lt hge
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hle 2
  omega

private lemma poly3_root_of_ratios {R a b c X₀ p q r : ℤ}
    (hR : 0 < R) (habc : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2)
    (hrel1 : R * (X₀ ^ 2 - p ^ 2) = a * (X₀ ^ 2 + p ^ 2))
    (hrel2 : R * (X₀ ^ 2 - q ^ 2) = b * (X₀ ^ 2 + q ^ 2))
    (hrel3 : R * (2 * r * X₀) = c * (X₀ ^ 2 + r ^ 2)) :
    (poly3 p q r).eval X₀ = 0 := by
  have hR2_ne : R ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hR2_ne
  rw [mul_zero, eval_poly3_stereographic]
  calc R ^ 2 *
        ((X₀ ^ 2 - p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2
        + (X₀ ^ 2 - q ^ 2) ^ 2 * (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2
        + (2 * r * X₀) ^ 2 * (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2
        - (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2)
      = (R * (X₀ ^ 2 - p ^ 2)) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2
        + (R * (X₀ ^ 2 - q ^ 2)) ^ 2 * (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2
        + (R * (2 * r * X₀)) ^ 2 * (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2
        - R ^ 2 * (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2 := by ring
    _ = (a ^ 2 + b ^ 2 + c ^ 2 - R ^ 2) *
        (X₀ ^ 2 + p ^ 2) ^ 2 * (X₀ ^ 2 + q ^ 2) ^ 2 * (X₀ ^ 2 + r ^ 2) ^ 2 := by
        rw [hrel1, hrel2, hrel3]; ring
    _ = 0 := by rw [habc, sub_self, zero_mul, zero_mul, zero_mul]

private lemma gcd_three_eq_one_of_poly3_root {X₀ p q r : ℕ}
    (hgcd4 : Nat.gcd X₀ (Nat.gcd p (Nat.gcd q r)) = 1)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0) :
    Nat.gcd p (Nat.gcd q r) = 1 := by
  set d := Nat.gcd p (Nat.gcd q r)
  by_contra hd1
  obtain ⟨pr, hpr_prime, hpr_d⟩ := Nat.exists_prime_and_dvd hd1
  have hpr_p : (pr : ℤ) ∣ (p : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_trans hpr_d (Nat.gcd_dvd_left _ _))
  have hpr_q : (pr : ℤ) ∣ (q : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_trans hpr_d
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hpr_r : (pr : ℤ) ∣ (r : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_trans hpr_d
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  rcases hpr_p with ⟨kp, hkp⟩
  rcases hpr_q with ⟨kq, hkq⟩
  rcases hpr_r with ⟨kr, hkr⟩
  have hdvd_X12 : (pr : ℤ) ∣ (X₀ : ℤ) ^ 12 := by
    have hev := heval0
    unfold poly3 at hev
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hev
    rw [hkp, hkq, hkr] at hev
    refine ⟨-((6 * ((pr : ℤ) * kr ^ 2) - 2 * ((pr : ℤ) * kp ^ 2) - 2 * ((pr : ℤ) * kq ^ 2)) * (X₀ : ℤ) ^ 10
      + (pr : ℤ) ^ 3 * (kr ^ 4 + kq ^ 4 + kp ^ 4 + 4 * kp ^ 2 * kr ^ 2 + 4 * kq ^ 2 * kr ^ 2 - 12 * kq ^ 2 * kp ^ 2) * (X₀ : ℤ) ^ 8
      + (pr : ℤ) ^ 5 * (6 * kp ^ 4 * kr ^ 2 + 6 * kr ^ 2 * kq ^ 4 - 8 * kp ^ 2 * kq ^ 2 * kr ^ 2
        - 2 * kr ^ 4 * kp ^ 2 - 2 * kr ^ 4 * kq ^ 2 - 2 * kp ^ 4 * kq ^ 2 - 2 * kq ^ 4 * kp ^ 2) * (X₀ : ℤ) ^ 6
      + (pr : ℤ) ^ 7 * (4 * kr ^ 2 * kq ^ 4 * kp ^ 2 + 4 * kp ^ 4 * kr ^ 2 * kq ^ 2
        - 12 * kr ^ 4 * kp ^ 2 * kq ^ 2 + kr ^ 4 * kp ^ 4 + kr ^ 4 * kq ^ 4 + kp ^ 4 * kq ^ 4) * (X₀ : ℤ) ^ 4
      + (pr : ℤ) ^ 9 * (6 * kp ^ 4 * kr ^ 2 * kq ^ 4 - 2 * kr ^ 4 * kp ^ 4 * kq ^ 2 - 2 * kr ^ 4 * kp ^ 2 * kq ^ 4) * (X₀ : ℤ) ^ 2
      + (pr : ℤ) ^ 11 * (kr ^ 4 * kp ^ 4 * kq ^ 4)), ?_⟩
    linear_combination hev
  have hpr_X12_nat : pr ∣ X₀ ^ 12 := by exact_mod_cast hdvd_X12
  have hpr_X0 : pr ∣ X₀ := hpr_prime.dvd_of_dvd_pow hpr_X12_nat
  have hpr_1 : pr ∣ 1 := hgcd4 ▸ Nat.dvd_gcd hpr_X0 hpr_d
  exact hpr_prime.not_dvd_one hpr_1

private lemma cuboid_to_poly3_root {a b c x y z R : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ^ 2 + b ^ 2 = x ^ 2) (hac : a ^ 2 + c ^ 2 = y ^ 2)
    (hbc : b ^ 2 + c ^ 2 = z ^ 2) (habc : a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2) :
    ∃ X₀ p q r : ℕ,
      0 < p ∧ p < X₀ ∧ 0 < q ∧ q < X₀ ∧ 0 < r ∧ r < X₀ ∧
      Nat.gcd p (Nat.gcd q r) = 1 ∧
      (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0 := by
  have ha2 : 0 < a ^ 2 := Nat.pow_pos ha
  have hb2 : 0 < b ^ 2 := Nat.pow_pos hb
  have hc2 : 0 < c ^ 2 := Nat.pow_pos hc
  have hx_pos : 0 < x := nat_lt_of_sq_lt_sq (by omega : 0 ^ 2 < x ^ 2)
  have hy_pos : 0 < y := nat_lt_of_sq_lt_sq (by omega : 0 ^ 2 < y ^ 2)
  have hz_pos : 0 < z := nat_lt_of_sq_lt_sq (by omega : 0 ^ 2 < z ^ 2)
  have hR_pos : 0 < R := nat_lt_of_sq_lt_sq (by omega : 0 ^ 2 < R ^ 2)
  have haz : a ^ 2 + z ^ 2 = R ^ 2 := by omega
  have hby : b ^ 2 + y ^ 2 = R ^ 2 := by omega
  have hcx : c ^ 2 + x ^ 2 = R ^ 2 := by omega
  have ha_lt_R : a < R := nat_lt_of_sq_lt_sq (by omega : a ^ 2 < R ^ 2)
  have hb_lt_R : b < R := nat_lt_of_sq_lt_sq (by omega : b ^ 2 < R ^ 2)
  have hRa_lt_z : R - a < z := by
    apply nat_lt_of_sq_lt_sq
    have hZ : ((R : ℤ) - (a : ℤ)) ^ 2 < (z : ℤ) ^ 2 := by
      have hazZ : (a : ℤ) ^ 2 + (z : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast haz
      have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have haRZ : (a : ℤ) < (R : ℤ) := by exact_mod_cast ha_lt_R
      nlinarith
    have hsub : ((R - a : ℕ) : ℤ) = (R : ℤ) - (a : ℤ) := Nat.cast_sub ha_lt_R.le
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hRb_lt_y : R - b < y := by
    apply nat_lt_of_sq_lt_sq
    have hZ : ((R : ℤ) - (b : ℤ)) ^ 2 < (y : ℤ) ^ 2 := by
      have hbyZ : (b : ℤ) ^ 2 + (y : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast hby
      have hbZ : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
      have hbRZ : (b : ℤ) < (R : ℤ) := by exact_mod_cast hb_lt_R
      nlinarith
    have hsub : ((R - b : ℕ) : ℤ) = (R : ℤ) - (b : ℤ) := Nat.cast_sub hb_lt_R.le
    rw [← hsub] at hZ
    exact_mod_cast hZ
  have hc_lt_Rx : c < R + x := by
    have hc_lt_R : c < R := nat_lt_of_sq_lt_sq (by omega : c ^ 2 < R ^ 2)
    omega
  let Xraw : ℕ := z * y * (R + x)
  let Praw : ℕ := (R - a) * y * (R + x)
  let Qraw : ℕ := z * (R - b) * (R + x)
  let Rraw : ℕ := z * y * c
  have hPraw_pos : 0 < Praw := Nat.mul_pos (Nat.mul_pos (by omega) hy_pos) (by omega)
  have hQraw_pos : 0 < Qraw := Nat.mul_pos (Nat.mul_pos hz_pos (by omega)) (by omega)
  have hRraw_pos : 0 < Rraw := Nat.mul_pos (Nat.mul_pos hz_pos hy_pos) hc
  have hPraw_lt : Praw < Xraw :=
    Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hRa_lt_z hy_pos) (by omega)
  have hQraw_lt : Qraw < Xraw := by
    dsimp only [Qraw, Xraw]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hRb_lt_y hz_pos) (by omega)
  have hRraw_lt : Rraw < Xraw :=
    Nat.mul_lt_mul_of_pos_left hc_lt_Rx (Nat.mul_pos hz_pos hy_pos)
  let g : ℕ := Nat.gcd Xraw (Nat.gcd Praw (Nat.gcd Qraw Rraw))
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (lt_trans hPraw_pos hPraw_lt)
  have hgX : g ∣ Xraw := Nat.gcd_dvd_left _ _
  have hgP : g ∣ Praw := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have hgQ : g ∣ Qraw := Nat.dvd_trans (Nat.gcd_dvd_right _ _)
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hgR : g ∣ Rraw := Nat.dvd_trans (Nat.gcd_dvd_right _ _)
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let X₀ : ℕ := Xraw / g
  let p : ℕ := Praw / g
  let q : ℕ := Qraw / g
  let r : ℕ := Rraw / g
  have hXeq : g * X₀ = Xraw := Nat.mul_div_cancel' hgX
  have hpeq : g * p = Praw := Nat.mul_div_cancel' hgP
  have hqeq : g * q = Qraw := Nat.mul_div_cancel' hgQ
  have hreq : g * r = Rraw := Nat.mul_div_cancel' hgR
  have hp_pos : 0 < p := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hpeq; omega
  have hq_pos : 0 < q := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hqeq; omega
  have hr_pos : 0 < r := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hreq; omega
  have hp_lt : p < X₀ :=
    (Nat.mul_lt_mul_left hg_pos).mp (by rw [hpeq, hXeq]; exact hPraw_lt)
  have hq_lt : q < X₀ :=
    (Nat.mul_lt_mul_left hg_pos).mp (by rw [hqeq, hXeq]; exact hQraw_lt)
  have hr_lt : r < X₀ :=
    (Nat.mul_lt_mul_left hg_pos).mp (by rw [hreq, hXeq]; exact hRraw_lt)
  have hgcd4 : Nat.gcd X₀ (Nat.gcd p (Nat.gcd q r)) = 1 := by
    apply Nat.mul_left_cancel hg_pos
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
      hXeq, hpeq, hqeq, hreq, Nat.mul_one]
  have heval0 : (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0 := by
    have hazZ : (a : ℤ) ^ 2 + (z : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast haz
    have hbyZ : (b : ℤ) ^ 2 + (y : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast hby
    have hcxZ : (c : ℤ) ^ 2 + (x : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast hcx
    have habcZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = (R : ℤ) ^ 2 := by exact_mod_cast habc
    have hgZ_ne : (g : ℤ) ^ 2 ≠ 0 := by positivity
    have hRaZ : ((R - a : ℕ) : ℤ) = (R : ℤ) - (a : ℤ) := Nat.cast_sub ha_lt_R.le
    have hRbZ : ((R - b : ℕ) : ℤ) = (R : ℤ) - (b : ℤ) := Nat.cast_sub hb_lt_R.le
    have hXZ : (g : ℤ) * (X₀ : ℤ) = (z : ℤ) * (y : ℤ) * ((R : ℤ) + (x : ℤ)) := by
      have : (g : ℤ) * (X₀ : ℤ) = (Xraw : ℤ) := by exact_mod_cast hXeq
      simpa [Xraw] using this
    have hpZ : (g : ℤ) * (p : ℤ) = ((R : ℤ) - (a : ℤ)) * (y : ℤ) * ((R : ℤ) + (x : ℤ)) := by
      have : (g : ℤ) * (p : ℤ) = (Praw : ℤ) := by exact_mod_cast hpeq
      simpa [Praw, hRaZ] using this
    have hqZ : (g : ℤ) * (q : ℤ) = (z : ℤ) * ((R : ℤ) - (b : ℤ)) * ((R : ℤ) + (x : ℤ)) := by
      have : (g : ℤ) * (q : ℤ) = (Qraw : ℤ) := by exact_mod_cast hqeq
      simpa [Qraw, hRbZ] using this
    have hrZ : (g : ℤ) * (r : ℤ) = (z : ℤ) * (y : ℤ) * (c : ℤ) := by
      have : (g : ℤ) * (r : ℤ) = (Rraw : ℤ) := by exact_mod_cast hreq
      simpa [Rraw] using this
    have hrel1 : (R : ℤ) * ((X₀ : ℤ) ^ 2 - (p : ℤ) ^ 2) = (a : ℤ) * ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) := by
      apply mul_left_cancel₀ hgZ_ne
      calc (g : ℤ) ^ 2 * ((R : ℤ) * ((X₀ : ℤ) ^ 2 - (p : ℤ) ^ 2))
          = (R : ℤ) * (((g : ℤ) * (X₀ : ℤ)) ^ 2 - ((g : ℤ) * (p : ℤ)) ^ 2) := by ring
        _ = (a : ℤ) * (((g : ℤ) * (X₀ : ℤ)) ^ 2 + ((g : ℤ) * (p : ℤ)) ^ 2) := by
            rw [hXZ, hpZ]
            linear_combination (y : ℤ) ^ 2 * ((R : ℤ) + (x : ℤ)) ^ 2 * ((R : ℤ) - (a : ℤ)) * hazZ
        _ = (g : ℤ) ^ 2 * ((a : ℤ) * ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2)) := by ring
    have hrel2 : (R : ℤ) * ((X₀ : ℤ) ^ 2 - (q : ℤ) ^ 2) = (b : ℤ) * ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) := by
      apply mul_left_cancel₀ hgZ_ne
      calc (g : ℤ) ^ 2 * ((R : ℤ) * ((X₀ : ℤ) ^ 2 - (q : ℤ) ^ 2))
          = (R : ℤ) * (((g : ℤ) * (X₀ : ℤ)) ^ 2 - ((g : ℤ) * (q : ℤ)) ^ 2) := by ring
        _ = (b : ℤ) * (((g : ℤ) * (X₀ : ℤ)) ^ 2 + ((g : ℤ) * (q : ℤ)) ^ 2) := by
            rw [hXZ, hqZ]
            linear_combination (z : ℤ) ^ 2 * ((R : ℤ) + (x : ℤ)) ^ 2 * ((R : ℤ) - (b : ℤ)) * hbyZ
        _ = (g : ℤ) ^ 2 * ((b : ℤ) * ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2)) := by ring
    have hrel3 : (R : ℤ) * (2 * (r : ℤ) * (X₀ : ℤ)) = (c : ℤ) * ((X₀ : ℤ) ^ 2 + (r : ℤ) ^ 2) := by
      apply mul_left_cancel₀ hgZ_ne
      calc (g : ℤ) ^ 2 * ((R : ℤ) * (2 * (r : ℤ) * (X₀ : ℤ)))
          = (R : ℤ) * (2 * ((g : ℤ) * (r : ℤ)) * ((g : ℤ) * (X₀ : ℤ))) := by ring
        _ = (c : ℤ) * (((g : ℤ) * (X₀ : ℤ)) ^ 2 + ((g : ℤ) * (r : ℤ)) ^ 2) := by
            rw [hXZ, hrZ]
            linear_combination -(z : ℤ) ^ 2 * (y : ℤ) ^ 2 * (c : ℤ) * hcxZ
        _ = (g : ℤ) ^ 2 * ((c : ℤ) * ((X₀ : ℤ) ^ 2 + (r : ℤ) ^ 2)) := by ring
    exact poly3_root_of_ratios (by exact_mod_cast hR_pos) habcZ hrel1 hrel2 hrel3
  exact ⟨X₀, p, q, r, hp_pos, hp_lt, hq_pos, hq_lt, hr_pos, hr_lt,
    gcd_three_eq_one_of_poly3_root hgcd4 heval0, heval0⟩

/- ### Hypotheses H1, H2, H3: Sharipov's Three Univariate Polynomial Cuboid Conjectures -/

/-- **First Cuboid Conjecture (PROVED: Asiryan 2025, arXiv:2510.11768; formally proved in
`google-deepmind/formal-conjectures` `FormalConjectures/Wikipedia/EulerBrick.lean`).**
For all coprime positive integers `a ≠ b`, Sharipov's degree-8 polynomial `P_{1; a, b}(X) ∈ ℤ[X]`
is irreducible over `ℤ`. -/
def H1 : Prop :=
  ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    Irreducible (X ^ 8 + C (6 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 6
      + C ((b : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4) * X ^ 4
      - C (6 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) * X ^ 2
      + C ((a : ℤ) ^ 4 * (b : ℤ) ^ 4))

/-- **Second Cuboid Conjecture (OPEN: Sharipov 2012, arXiv:1108.5348; `EulerBrick.CuboidTwo`).**
For all coprime positive integers `a ≠ b`, Sharipov's degree-10 polynomial `P_{2; a, b}(X) ∈ ℤ[X]`
is irreducible over `ℤ`. -/
def H2 : Prop :=
  ∀ a b : ℕ, a.Coprime b → 0 < a → 0 < b → a ≠ b →
    Irreducible (X ^ 10
      + C ((2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 2) * (3 * (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2)) * X ^ 8
      + C ((b : ℤ) ^ 8 + 10 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6 + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4
        - 14 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8) * X ^ 6
      - C ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 * ((b : ℤ) ^ 8 - 14 * (a : ℤ) ^ 2 * (b : ℤ) ^ 6
        + 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4 + 10 * (a : ℤ) ^ 6 * (b : ℤ) ^ 2 + (a : ℤ) ^ 8)) * X ^ 4
      - C ((a : ℤ) ^ 6 * (b : ℤ) ^ 6 * ((b : ℤ) ^ 2 + 2 * (a : ℤ) ^ 2)
        * (-2 * (b : ℤ) ^ 2 + 3 * (a : ℤ) ^ 2)) * X ^ 2
      - C ((b : ℤ) ^ 10 * (a : ℤ) ^ 10))

/-- **Third Cuboid Conjecture (OPEN: Sharipov 2012, arXiv:1108.5348; `EulerBrick.CuboidThree`).**
For all pairwise distinct positive integers `a, b, c` with `gcd(a, b, c) = 1`, `b * c ≠ a²`, and
`a * c ≠ b²`, Sharipov's degree-12 polynomial `P_{3; a, b, c}(X) ∈ ℤ[X]` is irreducible over `ℤ`. -/
def H3 : Prop :=
  ∀ a b c : ℕ, Nat.gcd a (Nat.gcd b c) = 1 → 0 < a → 0 < b → 0 < c →
    a ≠ b → b ≠ c → c ≠ a → b * c ≠ a ^ 2 → a * c ≠ b ^ 2 →
    Irreducible (X ^ 12 + C (6 * (c : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2 - 2 * (b : ℤ) ^ 2) * X ^ 10
      + C ((c : ℤ) ^ 4 + (b : ℤ) ^ 4 + (a : ℤ) ^ 4 + 4 * (a : ℤ) ^ 2 * (c : ℤ) ^ 2
        + 4 * (b : ℤ) ^ 2 * (c : ℤ) ^ 2 - 12 * (b : ℤ) ^ 2 * (a : ℤ) ^ 2) * X ^ 8
      + C (6 * (a : ℤ) ^ 4 * (c : ℤ) ^ 2 + 6 * (c : ℤ) ^ 2 * (b : ℤ) ^ 4
        - 8 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 * (c : ℤ) ^ 2
        - 2 * (c : ℤ) ^ 4 * (a : ℤ) ^ 2 - 2 * (c : ℤ) ^ 4 * (b : ℤ) ^ 2
        - 2 * (a : ℤ) ^ 4 * (b : ℤ) ^ 2 - 2 * (b : ℤ) ^ 4 * (a : ℤ) ^ 2) * X ^ 6
      + C (4 * (c : ℤ) ^ 2 * (b : ℤ) ^ 4 * (a : ℤ) ^ 2 + 4 * (a : ℤ) ^ 4 * (c : ℤ) ^ 2 * (b : ℤ) ^ 2
        - 12 * (c : ℤ) ^ 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (c : ℤ) ^ 4 * (a : ℤ) ^ 4
        + (c : ℤ) ^ 4 * (b : ℤ) ^ 4 + (a : ℤ) ^ 4 * (b : ℤ) ^ 4) * X ^ 4
      + C (6 * (a : ℤ) ^ 4 * (c : ℤ) ^ 2 * (b : ℤ) ^ 4
        - 2 * (c : ℤ) ^ 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 2
        - 2 * (c : ℤ) ^ 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 4) * X ^ 2
      + C ((c : ℤ) ^ 4 * (a : ℤ) ^ 4 * (b : ℤ) ^ 4))

section Bridge

private lemma h1_poly1 (h1 : H1) {a b : ℕ} (hcop : a.Coprime b)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Irreducible (poly1 (a : ℤ) (b : ℤ)) :=
  h1 a b hcop ha hb hne

private lemma h2_poly2 (h2 : H2) {a b : ℕ} (hcop : a.Coprime b)
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Irreducible (poly2 (a : ℤ) (b : ℤ)) :=
  h2 a b hcop ha hb hne

private lemma h3_poly3 (h3 : H3) {a b c : ℕ} (hgcd : Nat.gcd a (Nat.gcd b c) = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : b * c ≠ a ^ 2) (h2 : a * c ≠ b ^ 2) :
    Irreducible (poly3 (a : ℤ) (b : ℤ) (c : ℤ)) :=
  h3 a b c hgcd ha hb hc hab hbc hca h1 h2

private lemma poly3_ne_bc {X₀ p q : ℕ} (hpX : p < X₀) (hq : 0 < q)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (q : ℤ)).eval (X₀ : ℤ) = 0) : False := by
  rw [eval_poly3_stereographic] at heval0
  have hsum_id :
      (((X₀ : ℤ) ^ 2 - (q : ℤ) ^ 2) ^ 2 + (2 * (q : ℤ) * (X₀ : ℤ)) ^ 2) =
      ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 2 := by ring
  have hcollapse :
      ((X₀ : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2 * ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 4 = 0 := by
    linear_combination heval0 + ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 2 * ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 2 * hsum_id
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hpos_q : (0 : ℤ) < ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 4 := by positivity
  have hpos_p : (0 : ℤ) < (X₀ : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have : (p : ℤ) < (X₀ : ℤ) := by exact_mod_cast hpX
    nlinarith
  exact (mul_pos (sq_pos_of_pos hpos_p) hpos_q).ne' hcollapse

private lemma poly3_ne_ca {X₀ p q : ℕ} (hqX : q < X₀) (hp : 0 < p)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (p : ℤ)).eval (X₀ : ℤ) = 0) : False := by
  rw [eval_poly3_stereographic] at heval0
  have hsum_id :
      (((X₀ : ℤ) ^ 2 - (p : ℤ) ^ 2) ^ 2 + (2 * (p : ℤ) * (X₀ : ℤ)) ^ 2) =
      ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 2 := by ring
  have hcollapse :
      ((X₀ : ℤ) ^ 2 - (q : ℤ) ^ 2) ^ 2 * ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 4 = 0 := by
    linear_combination heval0 + ((X₀ : ℤ) ^ 2 + (q : ℤ) ^ 2) ^ 2 * ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 2 * hsum_id
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hpos_p : (0 : ℤ) < ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 4 := by positivity
  have hpos_q : (0 : ℤ) < (X₀ : ℤ) ^ 2 - (q : ℤ) ^ 2 := by
    have : (q : ℤ) < (X₀ : ℤ) := by exact_mod_cast hqX
    nlinarith
  exact (mul_pos (sq_pos_of_pos hpos_q) hpos_p).ne' hcollapse

private lemma sq_sub_mul_sq_ne_zero {X₀ u v : ℕ} (hlt_nat : u * v < X₀) :
    (X₀ : ℤ) ^ 2 - (u : ℤ) ^ 2 * (v : ℤ) ^ 2 ≠ 0 := by
  have hlt : (u : ℤ) * (v : ℤ) < (X₀ : ℤ) := by exact_mod_cast hlt_nat
  have hnn : (0 : ℤ) ≤ (u : ℤ) * (v : ℤ) := by positivity
  have hpos : (0 : ℤ) < (X₀ : ℤ) ^ 2 - (u : ℤ) ^ 2 * (v : ℤ) ^ 2 := by nlinarith
  exact hpos.ne'

private lemma no_poly3_root_geom_a (h2 : H2) {X₀ p q r : ℕ}
    (hp : 0 < p) (hpX : p < X₀) (hq : 0 < q) (hr : 0 < r)
    (hqr_ne : q ≠ r) (hgcd : Nat.gcd p (Nat.gcd q r) = 1) (hbc_sq : q * r = p ^ 2)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0) : False := by
  obtain ⟨u, v, huv_cop, hu, hv, huv_ne, hp_eq, hq_eq, hr_eq⟩ :=
    coprime_factor_of_mul_eq_sq hp hq hr hqr_ne hgcd hbc_sq
  have hpZ : (p : ℤ) = (u : ℤ) * (v : ℤ) := by rw [hp_eq, Nat.cast_mul]
  have hqZ : (q : ℤ) = (u : ℤ) ^ 2 := by rw [hq_eq, Nat.cast_pow]
  have hrZ : (r : ℤ) = (v : ℤ) ^ 2 := by rw [hr_eq, Nat.cast_pow]
  have hev : (poly3 ((u : ℤ) * (v : ℤ)) ((u : ℤ) ^ 2) ((v : ℤ) ^ 2)).eval (X₀ : ℤ) = 0 := by
    rw [← hpZ, ← hqZ, ← hrZ]; exact heval0
  rw [eval_poly3_geom_a] at hev
  have huv_lt : u * v < X₀ := by rw [← hp_eq]; exact hpX
  have hp2_zero : (poly2 (u : ℤ) (v : ℤ)).eval (X₀ : ℤ) = 0 :=
    (mul_eq_zero.mp hev).resolve_left (sq_sub_mul_sq_ne_zero huv_lt)
  obtain ⟨hm2, hd2⟩ := poly2_monic_deg (u : ℤ) (v : ℤ)
  have hd2_ge : 2 ≤ (poly2 (u : ℤ) (v : ℤ)).natDegree := by omega
  exact not_irreducible_of_monic_eval_eq_zero hm2 hd2_ge hp2_zero
    (h2_poly2 h2 huv_cop hu hv huv_ne)

private lemma no_poly3_root_geom_b (h2 : H2) {X₀ p q r : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hqX : q < X₀) (hr : 0 < r)
    (hrp_ne : r ≠ p) (hgcd : Nat.gcd p (Nat.gcd q r) = 1) (hac_sq : p * r = q ^ 2)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0) : False := by
  have hgcd_swap : Nat.gcd q (Nat.gcd p r) = 1 := by
    rw [← Nat.gcd_assoc, Nat.gcd_comm q p, Nat.gcd_assoc, hgcd]
  obtain ⟨u, v, huv_cop, hu, hv, huv_ne, hq_eq, hp_eq, hr_eq⟩ :=
    coprime_factor_of_mul_eq_sq hq hp hr (Ne.symm hrp_ne) hgcd_swap hac_sq
  have hpZ : (p : ℤ) = (u : ℤ) ^ 2 := by rw [hp_eq, Nat.cast_pow]
  have hqZ : (q : ℤ) = (u : ℤ) * (v : ℤ) := by rw [hq_eq, Nat.cast_mul]
  have hrZ : (r : ℤ) = (v : ℤ) ^ 2 := by rw [hr_eq, Nat.cast_pow]
  have hev : (poly3 ((u : ℤ) ^ 2) ((u : ℤ) * (v : ℤ)) ((v : ℤ) ^ 2)).eval (X₀ : ℤ) = 0 := by
    rw [← hpZ, ← hqZ, ← hrZ]; exact heval0
  rw [eval_poly3_geom_b] at hev
  have huv_lt : u * v < X₀ := by rw [← hq_eq]; exact hqX
  have hp2_zero : (poly2 (u : ℤ) (v : ℤ)).eval (X₀ : ℤ) = 0 :=
    (mul_eq_zero.mp hev).resolve_left (sq_sub_mul_sq_ne_zero huv_lt)
  obtain ⟨hm2, hd2⟩ := poly2_monic_deg (u : ℤ) (v : ℤ)
  have hd2_ge : 2 ≤ (poly2 (u : ℤ) (v : ℤ)).natDegree := by omega
  exact not_irreducible_of_monic_eval_eq_zero hm2 hd2_ge hp2_zero
    (h2_poly2 h2 huv_cop hu hv huv_ne)

private lemma no_poly3_root (h1 : H1) (h2 : H2) (h3 : H3) {X₀ p q r : ℕ}
    (hp : 0 < p) (hpX : p < X₀) (hq : 0 < q) (hqX : q < X₀) (hr : 0 < r)
    (hgcd : Nat.gcd p (Nat.gcd q r) = 1)
    (heval0 : (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0) : False := by
  have hqr_ne : q ≠ r := by
    intro h
    have hev : (poly3 (p : ℤ) (q : ℤ) (q : ℤ)).eval (X₀ : ℤ) = 0 := by
      rw [← h] at heval0; exact heval0
    exact poly3_ne_bc hpX hq hev
  have hrp_ne : r ≠ p := by
    intro h
    have hev : (poly3 (p : ℤ) (q : ℤ) (p : ℤ)).eval (X₀ : ℤ) = 0 := by rw [h] at heval0; exact heval0
    exact poly3_ne_ca hqX hp hev
  by_cases hpq : p = q
  · have hev : (poly3 (p : ℤ) (p : ℤ) (r : ℤ)).eval (X₀ : ℤ) = 0 := by
      rw [← hpq] at heval0; exact heval0
    have hfac := eval_poly3_eq_ab (X₀ : ℤ) (p : ℤ) (r : ℤ)
    rw [hev] at hfac
    have hpos_xp : ((X₀ : ℤ) ^ 2 + (p : ℤ) ^ 2) ^ 2 ≠ 0 := by
      have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
      positivity
    have hp1_zero : (poly1 (r : ℤ) (p : ℤ)).eval (X₀ : ℤ) = 0 :=
      (mul_eq_zero.mp hfac.symm).resolve_left hpos_xp
    have hgcd_pp : Nat.gcd p (Nat.gcd p r) = 1 := by rw [← hpq] at hgcd; exact hgcd
    have hrp_cop : r.Coprime p := by
      dsimp only [Nat.Coprime]
      calc Nat.gcd r p = Nat.gcd p r := Nat.gcd_comm r p
        _ = Nat.gcd p (Nat.gcd p r) := by rw [← Nat.gcd_assoc, Nat.gcd_self]
        _ = 1 := hgcd_pp
    obtain ⟨hm1, hd1⟩ := poly1_monic_deg (r : ℤ) (p : ℤ)
    have hd1_ge : 2 ≤ (poly1 (r : ℤ) (p : ℤ)).natDegree := by omega
    exact not_irreducible_of_monic_eval_eq_zero hm1 hd1_ge hp1_zero
      (h1_poly1 h1 hrp_cop hr hp hrp_ne)
  · by_cases hbc_sq : q * r = p ^ 2
    · exact no_poly3_root_geom_a h2 hp hpX hq hr hqr_ne hgcd hbc_sq heval0
    · by_cases hac_sq : p * r = q ^ 2
      · exact no_poly3_root_geom_b h2 hp hq hqX hr hrp_ne hgcd hac_sq heval0
      · obtain ⟨hm3, hd3⟩ := poly3_monic_deg (p : ℤ) (q : ℤ) (r : ℤ)
        have hd3_ge : 2 ≤ (poly3 (p : ℤ) (q : ℤ) (r : ℤ)).natDegree := by omega
        exact not_irreducible_of_monic_eval_eq_zero hm3 hd3_ge heval0
          (h3_poly3 h3 hgcd hp hq hr hpq hqr_ne hrp_ne hbc_sq hac_sq)

end Bridge

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_141744.main := by
  rintro h1 h2 h3 ⟨a, b, c, x, y, z, R, ha, hb, hc, hab, hac, hbc, habc⟩
  obtain ⟨X₀, p, q, r, hp, hpX, hq, hqX, hr, _, hgcd, heval0⟩ :=
    cuboid_to_poly3_root ha hb hc hab hac hbc habc
  exact no_poly3_root h1 h2 h3 hp hpX hq hqX hr hgcd heval0

end OMA.R_mo_141744_R3
