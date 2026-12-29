import OMAReductions.R_oeis_a078615_R1_H1_R1

-- Reduction oeis-a078615.R1.H1.R1.H2.R1
-- Credit: @masmt555
-- Research candidate (not submitted). The product comparison of the sibling step
-- oeis-a078615.R1.H1.R1.H1 closes oeis-a078615.R1.H1.R1.H2 except for supply chains that end
-- in p + 1. Every prime q of B with q ∤ p + 1 joins the supplied part w, together with the
-- primes q of B with p ∣ q² + q + 1 (the prime 11 only when j ≠ 0: for j = 0 and 3² ∥ h,
-- σ(3⁴) = 11² is the coprime part). Each terminal prime t (t = y, or t = x when x is prime)
-- joins w or the coprime part; in w it has to avoid p + 1 and the factors q² + q + 1 of the
-- primes q ∈ B that divide p + 1 (or of q = 11, when j = 0). When x ≠ 1 the left side's
-- 3-adic valuation forces j odd, so there 11 joins w. When 5 joins w and j = 2, the factor 5 of
-- M = 15 moves to the high part. The cases p = 3, y = 7 (then x = 1 and p = 19) and x = 7,
-- p = 19 close by size and divisibility alone. Since t² + t + 1 ≡ 3 (mod 9) and the left side
-- has 3-adic valuation at most two, the children also receive the three-adic conditions on j,
-- p + 1, σ(h²) and K, and p ≡ 1 (mod 3). When no prime r ≠ 3 of h divides Φ(x) Φ(y), where
-- Φ(t) = t² + t + 1, the equation fixes Φ(x) and Φ(y) up to the primes p, x, y: then the chain
-- x ∣ p + 1 → y → p fails modulo x (Φ(x) = 3y), and when p ∣ Φ(x), p ∤ Φ(y), the factor
-- Φ(y) = 3x² rules out x ∣ q² + q + 1 and, modulo y, the chain ending in y ∣ p + 1.
-- Whatever the primes of h do, two terminal primes that supply each other (y ∣ Φ(x), x ∣ Φ(y))
-- satisfy x² + y² + x + y + 1 = 5xy (Vieta jumping), which with x ∣ p + 1 and p ∣ Φ(y) forces
-- p = 4x − 1 and then fails by size; and p ∣ Φ(x), y ∣ p + 1 leave no room for y ∣ Φ(x).
-- Since Φ(t) = 3n² forces n ≡ 1 (mod 4), Φ(t) ≠ 3p². When no prime r ≠ 3 of h divides
-- Φ(x) Φ(y) Φ(q): x = 1 with y ∣ Φ(q) forces Φ(q) = y, Φ(y) = 3p and then q ∣ 6; in the second
-- child, y ∣ Φ(q) forces Φ(q) = y, Φ(y) = 3x², Φ(x) = 3p^u d (d ∈ {1, y}), which fails modulo q
-- (q ∣ 72), by Φ(t) ≠ 3p² or by size. When only Φ(x) Φ(y) avoids such primes and p ∤ Φ(x), the
-- chain x → q leaves Φ(x) = 3y and Φ(y) = 3p.
-- In the second child x ∤ Φ(y) would give Φ(y) = 3R with R ∣ a(h²), so σ(h²) ≥ a(h²) R and
-- 7(p + 1) R < 4p², against 3p ≤ Φ(x) < Φ(y) = 3R: so x ∣ Φ(y) there, with no condition on h.
-- In H2c, when no prime r ≠ 3 of h divides Φ(x) Φ(y): Φ(y) = 3x² gives x ≡ 1 (mod 4) (Lemma Q),
-- so Φ(x) = 3p (≡ 1 mod 8) is impossible, Φ(x) = 3py gives y ∣ 3x + 4, Φ(x) = 3p² is Lemma Q and
-- Φ(x) = 3p²y fails by size; the primes of h in Φ(q) play no role. The σ bound: every divisor s of
-- a(h²) prime to 3 has 7(p + 1) s < 4p², so every prime r ≠ 3 of h has 7(p + 1) r² < 4p².
-- When y ∣ p + 1 and Φ(y) = 3x², write Φ(x) = 3pR and p + 1 = ty: then y ∣ 9R + 3x + 4 = ky with
-- 9tR = y + 1 + k, so k ≡ 1 (mod 3), and k = 1 or k ≥ 4 fails by size, whatever the primes of R.
-- This closes H2b, and H2c with y ∣ p + 1, when no prime r ≠ 3 of h divides Φ(y).
-- In the first child with p ∣ Φ(x), x ∣ Φ(q) and no prime r ≠ 3 of h in Φ(x) Φ(y), the shape
-- lemma gives Φ(x) = 3p and Φ(y) = x Φ(x); then (y - x)(y + x + 1) = 3p(x - 1), so p ≤ x + y + 1,
-- which fails for x ≥ 14, and x ≤ 13 is checked. In the second child the second p comes from Φ(x),
-- from σ(r^(2e)) for a prime r ≠ 3 of h, or from Φ(q) with q ∈ B: by reciprocity p ∤ M and
-- p ∤ σ(3^(2k)). In the shapes P1, P3 p² ∤ Φ(x).
-- Two roots s < t of t² + t + 1 modulo p give p ∣ (t - s)(t + s + 1); for s ≡ t ≡ 1 (mod 3) both
-- factors are multiples of 3, so 3p ≤ s + t + 1. In the first child p ∣ Φ(x) then forces x ∣ Φ(y):
-- otherwise Φ(y) = 3p R_y with 7 R_y < 4p, so 7y² < 12p², against 3p ≤ x + y + 1 ≤ 2y. And a prime
-- q ≥ 5 of p + 1 has p ∤ Φ(q): with p + 1 = qs, q and s are two roots modulo p, too small.
-- In the first child with p ∣ Φ(x): Φ(x) = 3pR_x and Φ(y) = 3p x^c R_y with 1 ≤ c ≤ 2
-- (y ∣ Φ(x) would put x, y on the Vieta chain x² + y² + x + y + 1 = 5xy, and then p ∣ 126),
-- y < 2x^c R_y, and with
-- c = 1 (forced when x ∣ Φ(q)) x < 4R_xR_y. In the second child the σ-branch prime r has r < p and
-- odd order ≥ 3 modulo p dividing 2e + 1, the Φ-branch prime q has order 3 and q² ∣ M σ(h²), and
-- p³ ∤ σ(h²) X_B Φ(x). In the first child with y ∣ Φ(x) and p ∤ Φ(x): Φ(x) = 3yR_x, and with
-- x ∣ Φ(y) the pair lies on the Vieta chain, 3R_x + y + 1 = 5x, with R_x > 1 (R_x = 1 gives
-- x = 13, y = 61, p = 97). In the first child with p ∣ Φ(x) the two roots give x + y + 1 = 3pm
-- or y = x + 3pm, with x ∣ m² ∓ mR_x + R_x², and x + y + 1 = 3p puts (x, R_x) on the chain
-- x² + R² + x − R + 1 = 3xR with Φ(y) = 3px. With p ∤ Φ(x), y ∣ Φ(x), x ∣ Φ(y) and x ∣ Φ(q) for a
-- q ∈ B, the Vieta chain gives 9pR_xR_y = xy + x + y + 6, R_y ∈ {1, 7} (p² ∣ Φ(y) leaves only
-- x = 13, y = 61), and its next term 3pR_y ≡ 3 (mod 24), so pR_y ≡ 1 (mod 8): impossible. In the
-- second child with p² ∤ Φ(x) the second p has exactly one source, of valuation one; a Φ-branch
-- prime q dividing M is ≡ 17, 23 (mod 24). In the first child with p ∤ Φ(x), Φ(x) = 3y and
-- Φ(y) = 3p, the prime q ∈ B with q ∣ p + 1, x ∣ Φ(q), p ∤ Φ(q) has a prime r ≠ 3 of h in Φ(q):
-- otherwise Φ(q) ∣ x²y, and modulo q (where y² + y + 4 = 3(p + 1) ≡ 0) Φ(q) = x, xy, x²y give
-- q ∣ 54, q ∣ 2²·3⁶·19 and q ∣ 2·3⁶·1787 (then x²Φ(x) = 3Φ(1787) has no solution), while
-- Φ(q) = x² is not a square. With p ∣ Φ(x) and x + y + 1 = 3p also y + R_x = 2x.
-- In the second child y ∤ Φ(x): with x ∣ Φ(y), Vieta gives Φ(x) = y(5x − y − 1) and
-- Φ(y) = x(5y − x − 1), against 7(p + 1)R_y < 4p² when x ∥ Φ(y), and x = 31, y = 331 when
-- x² ∣ Φ(y). A second p from Φ(q), q ∈ B, has q + x + 1 = p: Φ(x) = 3pR_x gives 7x² < 12p²,
-- (E) gives q < 4p, and q − x = kp (k ≡ 4 mod 6) or q + x + 1 = kp (k ≡ 1 mod 6). Then x ∣ Φ(q)
-- or y ∣ Φ(q): with Φ(x) = 3pR, Φ(q) = pQ, x − 3R = q − Q = t and 3RQ = Φ(t), and otherwise
-- RQ ∣ a(h²) gives −1 ≤ t ≤ 8. If y ∣ Φ(q), then y ∤ p + 1: else y = x + t + 2 and
-- p + 1 = y(Q' + 1) for Q = yQ'; Φ(y) = 3x²R_y gives R ∣ 7, and Φ(y) = 3xR_y with
-- 7(p + 1)RQ'R_y < 4p² gives R = 1 and y ∣ 19. If y ∣ Φ(q) and x² ∤ Φ(y), then Φ(x) = 3p:
-- Q < y², RQ'R_y ∣ a(h²) and p < y(Q' + 2) give 7RQ' < 12(Q' + 2), so R < 7 and R = 1.
-- And R = 1 fails: with u = 3Q', uy = Φ(x − 3) and x ∣ uΦ(y) give x ∣ u + 7y + 7 = nx; Φ(x) = 3p
-- gives x ≡ 7 (mod 8), then n ≡ 5 (mod 24), n ≥ 29 and y ≥ 4x, against 7uΦ(y) < 12xΦ(x). So
-- y ∣ Φ(q) gives x² ∣ Φ(y), and then no s ∈ B has x ∣ Φ(s) (x has weight 2 on the left).
-- And x ∣ Φ(q) fails: Φ(q) = xp gives p = 3x − 3R + 1; h2a_shape gives Φ(y) = 3xR_y and
-- 7(p + 1)RR_y < 4p², and 3R_y > x, so 7R(x + 1) < 12p and R ≤ 5; R = 1 gives x = 7, R = 2, 4
-- make Φ(x) even, 3 ∤ R and 5 ∤ Φ(x). So the second p from Φ(q) always comes with y ∣ Φ(q).
-- Chain 18: then the branch is empty. (I) needs x ∣ Φ(s), (III) needs y ∣ p + 1, and in (II),
-- with Φ(y) = 3x²S and Φ(q₁) = yW, (E) gives RSQ'W ∣ a(h²), and q₁ ≥ y − x gives 7W > y, so
-- RSQ'y < 4p; R = 1 gives y ≥ 4x and S ≥ 6, and R ≥ 7 forces R = 7, S = Q' = 1, against
-- Φ(y) = 3x² modulo 8. So the second p never comes from Φ(q) with q ∤ p + 1.
-- Chain 19: when p² ∣ Φ(x), write Φ(x) = 3p²R; then x > p. If x² ∤ Φ(y), Φ(y) = 3xS and (E) gives
-- RS ∣ a(h²), so 7S < 4p, against 3xS ≥ Φ(x + 2) and 3p² ≤ Φ(x). With the supplier q₁ ∣ p + 1 of y,
-- y² ∤ Φ(q₁); a second s ∈ B with y ∣ Φ(s) would give 7(p + 1)W₂ < 4p² for Φ(s) = yW₂, so
-- s = y − 1 − q₁ and W₂ ≥ y − p − 1, against y > √3 p − 1. So then y ∣ M σ(h²).

namespace OMA.R_oeis_a078615_R1_H1_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R1

/-- The larger terminal prime supplies `p` and is itself supplied by a prime `q` of `B` dividing
`p + 1`, and `x ≠ 1` or a prime `r ≠ 3` of `h` divides `Φ(x) Φ(y) Φ(q)`; or the smaller one
supplies `p` or `y` and is supplied by such a prime `q`, with a prime `r ≠ 3` of `h` in
`Φ(x) Φ(y)`, or in `Φ(q)` with `Φ(x) = 3 y` and `Φ(y) = 3 p` (when `x ≠ 1` and `p ∣ Φ(x)`, always
`x ∣ Φ(y)`, `Φ(x) = 3 p R_x`, `Φ(y) = 3 p x^c R_y`, and `x < 4 R_x R_y` when `c = 1`; when
`p ∤ Φ(x)` and `y ∣ Φ(x)`, `Φ(x) = 3 y R_x`, and with `x ∣ Φ(y)` also `3 R_x + y + 1 = 5 x`,
`R_x > 1`; when `p ∣ Φ(x)` the two roots give `x + y + 1 = 3 p m` or `y = x + 3 p m`, and
`y + R_x = 2 x` when `m = 1`); in the supplied branches, when `p ∤ Φ(x)`, `x ∤ Φ(y)`; or it
divides `p + 1`, is not supplied by `y`, and a prime `r ≠ 3` of `h` divides `Φ(x) Φ(y)`. -/
def H1 : Prop :=
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
    let D := (2^(j+2)-1) * sigma 1 (h^2)
    ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
      let b := ∏ q ∈ B, q
      let K := (p+1)*D * (∏ q ∈ B, (q^2+q+1))
      let A := 4 * a (h^2) * p^2 * b^2
      b^2 ∣ (p+1)*D → ∀ x : ℕ, (x = 1 ∨ (x.Prime ∧ x%3 = 1)) →
        let U := K * (if x = 1 then 1 else x^2+x+1)
        let y := 1 + U/(A*x^2-U)
        A*x^2 > U → x < y → y ∣ K → y.Prime → y%3 = 1 →
        h.Coprime (b*(x*y)) → ¬p ∣ (h*(b*(x*y)))^2 → 2 ≤ ((h*(b*(x*y)))^2).primeFactors.card →
        p ∣ y^2+y+1 → p ≠ 3 → p % 3 = 1 → y ≠ 7 → ¬ (x = 7 ∧ p = 19) → 3 ∣ h →
        (x ≠ 1 → j % 2 = 1 ∧ ¬ 3 ∣ p + 1 ∧ ¬ 3 ∣ sigma 1 (h^2)) →
        (x = 1 → 3 ∣ K ∧ ¬ 9 ∣ K) →
        (x ≠ 1 → p ∣ x^2+x+1 → x ∣ y^2+y+1 ∧ ¬ y ∣ p+1 ∧
          ∃ c Rx Ry : ℕ, x^2+x+1 = 3*p*Rx ∧ y^2+y+1 = 3*p*x^c*Ry ∧ 1 ≤ c ∧ c ≤ 2 ∧
            (∃ m, x+y+1 = 3*p*m ∧ x ∣ m^2+Rx^2-m*Rx ∨ y = x+3*p*m ∧ x ∣ m^2+m*Rx+Rx^2) ∧
            y < 2*x^c*Ry ∧ 7*(p+1)*(Rx*Ry) < 4*p^2 ∧ Rx*Ry ∣ a (h^2) ∧ ¬ 3 ∣ Rx*Ry ∧
            ¬ p ∣ Rx*Ry ∧ ¬ x ∣ Ry ∧ ((∃ q ∈ B, x ∣ q^2+q+1) → c = 1) ∧
            (x+y+1 = 3*p → c*Ry = 1 ∧ y+Rx = 2*x) ∧ (c = 1 → x < 4*Rx*Ry ∧ 1 < Rx*Ry)) →
        (x ≠ 1 → ¬ p ∣ x^2+x+1 → y ∣ x^2+x+1 → ∃ Rx : ℕ, x^2+x+1 = 3*y*Rx ∧ ¬ 3 ∣ Rx ∧
          Rx ∣ a (h^2) ∧ (x ∣ y^2+y+1 → 3*Rx + y + 1 = 5*x ∧ 1 < Rx)) →
        ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ y ∣ q^2+q+1 ∧
            (x ≠ 1 ∨ ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ (x^2+x+1)*(y^2+y+1)*(q^2+q+1))) ∨
          (x ≠ 1 ∧ (p ∣ x^2+x+1 ∨ y ∣ x^2+x+1 ∧ ¬ x ∣ y^2+y+1) ∧
            ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ x ∣ q^2+q+1 ∧ ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧
                (r ∣ (x^2+x+1)*(y^2+y+1) ∨ x^2+x+1 = 3*y ∧ y^2+y+1 = 3*p ∧ r ∣ q^2+q+1)) ∨
              (¬ p ∣ x^2+x+1 ∧ x ∣ p+1 ∧
                ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ (x^2+x+1)*(y^2+y+1))))) →
        A*(x*y)^2 ≠ U*(y^2+y+1)

/-- Only the smaller terminal prime supplies `p`, and it divides `Φ(y)` (and `y ∤ Φ(x)`); it is
supplied by a prime
of `B` dividing `p + 1` and a prime `r ≠ 3` of `h` divides `Φ(y)`; or `y` is supplied by such a
prime `q` of `B` and a prime `r ≠ 3` of `h` divides `Φ(y)`, or divides `Φ(x)` with `Φ(y) = 3 x²` and
`y ∤ p + 1`; or `y ∣ p + 1`, `y ∤ Φ(x)` and a prime `r ≠ 3` of `h` divides `Φ(y)`. Every such `r`
has `7 (p + 1) r² < 4 p²`. The second `p` comes from `Φ(x)` (then `x² ∣ Φ(y)` and
`y ∣ M σ(h²)`, `M = 2^(j+2) − 1`) or from `σ(r^(2e))` for a prime
`r ≠ 3` of `h` with `r^e ∥ h` (then `r < p` and the order of `r` modulo `p` is odd, at least `3`,
and divides `2e + 1`); `p³ ∤ σ(h²) X_B Φ(x)`, and
`p² ∤ σ(h²) X_B` when `p² ∤ Φ(x)` (one source, of valuation one); in the first and the
last branch
`p² ∤ Φ(x)`. -/
def H2 : Prop :=
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
  let D := (2^(j+2)-1) * sigma 1 (h^2)
  ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
  ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
  let b := ∏ q ∈ B, q
  let K := (p+1)*D * (∏ q ∈ B, (q^2+q+1))
  let A := 4 * a (h^2) * p^2 * b^2
  b^2 ∣ (p+1)*D → ∀ x : ℕ, (x = 1 ∨ (x.Prime ∧ x%3 = 1)) →
  let U := K * (if x = 1 then 1 else x^2+x+1)
  let y := 1 + U/(A*x^2-U)
  A*x^2 > U → x < y → y ∣ K → y.Prime → y%3 = 1 →
  h.Coprime (b*(x*y)) → ¬p ∣ (h*(b*(x*y)))^2 → 2 ≤ ((h*(b*(x*y)))^2).primeFactors.card →
  x ≠ 1 → ¬p ∣ y^2+y+1 → p ∣ x^2+x+1 → x ≠ 7 → 3 ∣ h → p % 3 = 1 →
  j % 2 = 1 → ¬ 3 ∣ p + 1 → ¬ 3 ∣ sigma 1 (h^2) →
  (x ∣ y^2+y+1 ∧ ¬ y ∣ x^2+x+1 ∧
    ((p^2 ∣ x^2+x+1 ∧ x^2 ∣ y^2+y+1 ∧ y ∣ (2^(j+2)-1) * sigma 1 (h^2)) ∨
      (∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ p ∣ sigma 1 (r^(2 * h.factorization r)) ∧ r < p ∧
        orderOf (r : ZMod p) ∣ 2 * h.factorization r + 1 ∧ orderOf (r : ZMod p) ∣ p / 2 ∧
        3 ≤ orderOf (r : ZMod p) ∧ IsSquare (r : ZMod p))) ∧
    ¬ p^3 ∣ sigma 1 (h^2) * (∏ q ∈ B, (q^2+q+1)) * (x^2+x+1) ∧
    (¬ p^2 ∣ x^2+x+1 → ¬ p^2 ∣ sigma 1 (h^2) * ∏ q ∈ B, (q^2+q+1)) ∧
    ((((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ x ∣ q^2+q+1) ∧
        ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ 7*(p+1)*r^2 < 4*p^2 ∧ r ∣ y^2+y+1) ∧
        ¬ p^2 ∣ x^2+x+1) ∨
      (∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ y ∣ q^2+q+1 ∧
          ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ 7*(p+1)*r^2 < 4*p^2 ∧
            (r ∣ y^2+y+1 ∨ (y^2+y+1 = 3*x^2 ∧ ¬ y ∣ p+1 ∧ r ∣ x^2+x+1))) ∨
      (y ∣ p+1 ∧ ¬ y ∣ x^2+x+1 ∧ ¬ p^2 ∣ x^2+x+1 ∧
          ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ 7*(p+1)*r^2 < 4*p^2 ∧ r ∣ y^2+y+1))) →
  A*(x*y)^2 ≠ U*(y^2+y+1)

-- ### Two supplier facts

/-- A prime `q ≡ 2 (mod 3)` divides no `x² + x + 1`. -/
lemma not_dvd_phi_of_mod_three_eq_two {q x : ℕ} (hq : q.Prime) (h2 : q % 3 = 2) :
    ¬ q ∣ x ^ 2 + x + 1 := by
  intro hd
  have : Fact q.Prime := ⟨hq⟩
  have hz : (x : ZMod q) ^ 2 + x + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr hd
  have hx0 : (x : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have h3 : (x : ZMod q) ^ 3 = 1 := by
    linear_combination ((x : ZMod q) - 1) * hz
  have hf : (x : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have hk : q - 1 = 3 * (q / 3) + 1 := by omega
  rw [hk, pow_succ, pow_mul, h3, one_pow, one_mul] at hf
  rw [hf] at hz
  have h30 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination hz
  have hd3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
  have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3
  omega

/-- If `p ≡ 3 (mod 8)` divides `q² + q + 1` with `q ≥ 5` prime, then `q ∤ p + 1`. -/
lemma not_dvd_succ_of_dvd_phi {p q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hp8 : p % 8 = 3)
    (hpq : p ∣ q ^ 2 + q + 1) : ¬ q ∣ p + 1 := by
  intro hqp
  obtain ⟨u, hu⟩ := hpq
  obtain ⟨s, hs⟩ := hqp
  have hodd : q % 2 = 1 := Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
  have hs4 : 4 ≤ s := by
    by_contra hlt
    have hlt' : s < 4 := by omega
    interval_cases s <;> omega
  have hp1 : 1 ≤ p := by omega
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hu
      omega
    · exact h0
  have hqu : q ∣ u + 1 := by
    have h1 : (p + 1) * u = q * (q + 1) + (u + 1) := by
      calc (p + 1) * u = p * u + u := by ring
        _ = q ^ 2 + q + 1 + u := by rw [← hu]
        _ = q * (q + 1) + (u + 1) := by ring
    have h2 : q ∣ (p + 1) * u := ⟨s * u, by rw [hs]; ring⟩
    rw [h1] at h2
    exact (Nat.dvd_add_right (dvd_mul_right q (q + 1))).1 h2
  obtain ⟨t, ht⟩ := hqu
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  have hA : 4 * q ≤ p + 1 := by
    rw [hs]
    calc 4 * q = q * 4 := by ring
      _ ≤ q * s := Nat.mul_le_mul_left q hs4
  have hB : q ≤ u + 1 := by
    rw [ht]
    exact Nat.le_mul_of_pos_right q ht1
  have hpu : p + u ≤ p * u + 1 := by nlinarith
  nlinarith [Nat.mul_le_mul hA hB, Nat.mul_le_mul_right q hq5]

-- ### The product comparison, without square roots

/-- The core inequality: `p² w² ∣ H X` and `n R_H² w² ≤ d H X` contradict the equation. -/
theorem core {p RH RC w v H C X Y n d : ℕ}
    (hp : 0 < p) (hRH : 0 < RH) (hw : 0 < w) (hv : 0 < v) (hHX : 0 < H * X)
    (e : p ^ 2 * RH * RC * w ^ 2 * v ^ 2 = (p + 1) * H * C * X * Y)
    (hdiv : p ^ 2 * w ^ 2 ∣ H * X)
    (hbHX : n * RH ^ 2 * w ^ 2 ≤ d * (H * X))
    (hY : v ^ 2 ≤ Y)
    (hineq : d * p ^ 2 * RC ^ 2 < n * (p + 1) ^ 2 * C ^ 2) : False := by
  have hP1 : p ^ 2 * w ^ 2 ≤ H * X := Nat.le_of_dvd hHX hdiv
  have h1 : (p + 1) * C * (H * X) ≤ p ^ 2 * RH * RC * w ^ 2 := by
    have hv2 : 0 < v ^ 2 := by positivity
    have : (p + 1) * C * (H * X) * v ^ 2 ≤ p ^ 2 * RH * RC * w ^ 2 * v ^ 2 := by
      calc (p + 1) * C * (H * X) * v ^ 2 ≤ (p + 1) * C * (H * X) * Y :=
            Nat.mul_le_mul_left _ hY
        _ = p ^ 2 * RH * RC * w ^ 2 * v ^ 2 := by rw [e]; ring
    exact Nat.le_of_mul_le_mul_right this hv2
  have h2 : n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2) ≤ d * (H * X) * (H * X) :=
    calc n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2) ≤ d * (H * X) * (p ^ 2 * w ^ 2) :=
          Nat.mul_le_mul_right _ hbHX
      _ ≤ d * (H * X) * (H * X) := Nat.mul_le_mul_left _ hP1
  have h3 : ((p + 1) * C * (H * X)) ^ 2 ≤ (p ^ 2 * RH * RC * w ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have h4 : (p ^ 2 * RH ^ 2 * w ^ 4) * (n * (p + 1) ^ 2 * C ^ 2) ≤
      (p ^ 2 * RH ^ 2 * w ^ 4) * (d * p ^ 2 * RC ^ 2) :=
    calc (p ^ 2 * RH ^ 2 * w ^ 4) * (n * (p + 1) ^ 2 * C ^ 2)
        = (n * RH ^ 2 * w ^ 2 * (p ^ 2 * w ^ 2)) * ((p + 1) ^ 2 * C ^ 2) := by ring
      _ ≤ (d * (H * X) * (H * X)) * ((p + 1) ^ 2 * C ^ 2) := Nat.mul_le_mul_right _ h2
      _ = d * ((p + 1) * C * (H * X)) ^ 2 := by ring
      _ ≤ d * (p ^ 2 * RH * RC * w ^ 2) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = (p ^ 2 * RH ^ 2 * w ^ 4) * (d * p ^ 2 * RC ^ 2) := by ring
  have hpos : 0 < p ^ 2 * RH ^ 2 * w ^ 4 := by positivity
  have := Nat.le_of_mul_le_mul_left h4 hpos
  omega

/-- The equation split as `4 A₃ A_m (w v)² p² = (p+1) M S₃ S_m X Y`, with the factors of
`4 A₃` and `M S₃` distributed between the high part and the part coprime to `p w`. -/
theorem mid {p A3 Am w v M S3 Sm X Y : ℕ} (hp : p.Prime)
    (e : 4 * (A3 * Am) * (w * v) ^ 2 * p ^ 2 = (p + 1) * (M * (S3 * Sm) * (X * Y)))
    (hSm : Am ^ 2 ≤ Sm) (hAm : 0 < Am) (hYv : v ^ 2 ≤ Y)
    (hw : 0 < w) (hv : 0 < v) (hX : 0 < X)
    (hc1 : Nat.Coprime (p * w) (p + 1)) (hcY : Nat.Coprime (p * w) Y) :
    ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 →
      False := by
  intro RH0 RC H0 C n d nX dX hsA hsS hbH hXw hH0 hRH0 hcC hineq
  have hSm0 : 0 < Sm := lt_of_lt_of_le (by positivity) hSm
  have e' : p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 = (p + 1) * (H0 * Sm) * C * X * Y := by
    calc p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 = (RH0 * RC) * Am * (w * v) ^ 2 * p ^ 2 := by
          ring
      _ = 4 * (A3 * Am) * (w * v) ^ 2 * p ^ 2 := by rw [← hsA]; ring
      _ = (p + 1) * (M * (S3 * Sm) * (X * Y)) := e
      _ = (p + 1) * ((M * S3) * Sm) * X * Y := by ring
      _ = (p + 1) * (H0 * Sm) * C * X * Y := by rw [hsS]; ring
  have hdiv : p ^ 2 * w ^ 2 ∣ (H0 * Sm) * X := by
    have hcop : Nat.Coprime (p ^ 2 * w ^ 2) ((p + 1) * C * Y) := by
      rw [← mul_pow]
      exact Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right (Nat.Coprime.mul_right hc1 hcC) hcY)
    apply hcop.dvd_of_dvd_mul_right
    refine ⟨RH0 * Am * RC * v ^ 2, ?_⟩
    calc (H0 * Sm) * X * ((p + 1) * C * Y) = (p + 1) * (H0 * Sm) * C * X * Y := by ring
      _ = p ^ 2 * (RH0 * Am) * RC * w ^ 2 * v ^ 2 := e'.symm
      _ = p ^ 2 * w ^ 2 * (RH0 * Am * RC * v ^ 2) := by ring
  have hbHX : (n * nX) * (RH0 * Am) ^ 2 * w ^ 2 ≤ (d * dX) * ((H0 * Sm) * X) := by
    have h1 : n * (RH0 * Am) ^ 2 ≤ d * (H0 * Sm) :=
      calc n * (RH0 * Am) ^ 2 = (n * RH0 ^ 2) * Am ^ 2 := by ring
        _ ≤ (d * H0) * Sm := Nat.mul_le_mul hbH hSm
        _ = d * (H0 * Sm) := by ring
    calc (n * nX) * (RH0 * Am) ^ 2 * w ^ 2 = (n * (RH0 * Am) ^ 2) * (nX * w ^ 2) := by ring
      _ ≤ (d * (H0 * Sm)) * (dX * X) := Nat.mul_le_mul h1 hXw
      _ = (d * dX) * ((H0 * Sm) * X) := by ring
  refine core hp.pos (by positivity) hw hv (by positivity) e' hdiv hbHX hYv ?_
  calc (d * dX) * p ^ 2 * RC ^ 2 = d * dX * p ^ 2 * RC ^ 2 := by ring
    _ < n * nX * (p + 1) ^ 2 * C ^ 2 := hineq
    _ = (n * nX) * (p + 1) ^ 2 * C ^ 2 := by ring

-- ### Splitting `B` and `h`

/-- Split `B` along `S = {q ∈ B : p ∣ q² + q + 1}`. -/
lemma split_B {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    ∃ S : Finset ℕ, ∃ v Y : ℕ,
      (∀ q ∈ S, q ∈ B ∧ p ∣ q ^ 2 + q + 1) ∧
      (∏ q ∈ B, q) = (∏ q ∈ S, q) * v ∧
      (∏ q ∈ B, (q ^ 2 + q + 1)) = (∏ q ∈ S, (q ^ 2 + q + 1)) * Y ∧
      0 < v ∧ v ^ 2 ≤ Y ∧
      Nat.Coprime (p * ∏ q ∈ S, q) Y ∧ Nat.Coprime (p * ∏ q ∈ S, q) (p + 1) := by
  refine ⟨B.filter (fun q => p ∣ q ^ 2 + q + 1),
    (∏ q ∈ B.filter (fun q => ¬ p ∣ q ^ 2 + q + 1), q),
    (∏ q ∈ B.filter (fun q => ¬ p ∣ q ^ 2 + q + 1), (q ^ 2 + q + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_filter.1 hq
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact Finset.prod_pos fun q hq => (hB q (Finset.mem_filter.1 hq).1).1.pos
  · rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  · apply Nat.Coprime.mul_left
    · exact Nat.Coprime.prod_right fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd hp).2 (Finset.mem_filter.1 hq).2
    · apply Nat.Coprime.prod_left
      intro q hq
      apply Nat.Coprime.prod_right
      intro q' _
      have hqB := hB q (Finset.mem_filter.1 hq).1
      exact (Nat.Prime.coprime_iff_not_dvd hqB.1).2
        (not_dvd_phi_of_mod_three_eq_two hqB.1 hqB.2.1)
  · apply Nat.Coprime.mul_left
    · simp
    · apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hqB, hpq⟩ := Finset.mem_filter.1 hq
      have hq' := hB q hqB
      exact (Nat.Prime.coprime_iff_not_dvd hq'.1).2
        (not_dvd_succ_of_dvd_phi hq'.1 hq'.2.2 hp8 hpq)

/-- Split `h = 3^k m` with `3 ∤ m`; every prime of `m` is repeated. -/
lemma split_h {h : ℕ} (hh : Odd h) (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) :
    ∃ k m : ℕ, h = 3 ^ k * m ∧ ¬ 3 ∣ m ∧ 0 < m ∧
      sigma 1 (h ^ 2) = sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) ∧
      a (h ^ 2) = a (3 ^ (2 * k)) * a (m ^ 2) ∧
      a (m ^ 2) ≤ m ∧ m ^ 2 ≤ sigma 1 (m ^ 2) ∧ 0 < a (m ^ 2) := by
  obtain ⟨k, m, hm3, hhm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh.pos.ne' 3 (by norm_num)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hhm
      exact absurd hhm hh.pos.ne'
    · exact h0
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3
  have hc2 : Nat.Coprime (3 ^ (2 * k)) (m ^ 2) := Nat.Coprime.pow _ _ hc
  have hh2 : h ^ 2 = 3 ^ (2 * k) * m ^ 2 := by rw [hhm]; ring
  refine ⟨k, m, hhm, hm3, hm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh2]
    exact isMultiplicative_sigma.map_mul_of_coprime hc2
  · rw [hh2]
    exact a_mul_of_coprime hc2
  · have heq : a (m ^ 2) = a m := by
      simp only [a, rad, Nat.primeFactors_pow _ (by norm_num : 2 ≠ 0)]
    rw [heq]
    apply Nat.le_of_dvd hm0
    apply a_dvd_of_no_simple_prime hm0.ne'
    intro l hl
    have hlp := Nat.prime_of_mem_primeFactors hl
    have hlm := Nat.dvd_of_mem_primeFactors hl
    have hlh : l ∈ h.primeFactors := by
      apply hlp.mem_primeFactors _ hh.pos.ne'
      rw [hhm]
      exact Dvd.dvd.mul_left hlm _
    rcases hshape l hlh with rfl | hl2
    · exact absurd hlm hm3
    · have hcl : Nat.Coprime (l ^ 2) (3 ^ k) := by
        apply Nat.Coprime.pow
        exact (Nat.coprime_primes hlp Nat.prime_three).2 (fun h3 => hm3 (h3 ▸ hlm))
      have hl2m : l ^ 2 ∣ m := by
        apply hcl.dvd_of_dvd_mul_left
        rw [← hhm]
        exact hl2
      have := (hlp.pow_dvd_iff_le_factorization hm0.ne').mp hl2m
      omega
  · rcases Nat.lt_or_ge 1 m with h1 | h1
    · exact (lt_sigma (by nlinarith)).le
    · have : m = 1 := by omega
      subst this
      simp
  · exact pow_pos (rad_pos _) 2

-- ### Small values

lemma a_three_zero : a (3 ^ (2 * 0)) = 1 := by simp [a, rad]

lemma sigma_three_zero : sigma 1 (3 ^ (2 * 0)) = 1 := by simp

lemma a_three_pos (k : ℕ) (hk : 1 ≤ k) : a (3 ^ (2 * k)) = 9 := by
  rw [a_prime_pow Nat.prime_three (by omega)]
  norm_num

lemma sigma_three_one : sigma 1 (3 ^ (2 * 1)) = 13 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

lemma sigma_three_two : sigma 1 (3 ^ (2 * 2)) = 121 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  simp [Finset.sum_range_succ]

lemma sigma_three_gt (k c : ℕ) (hk : c ≤ k) (hc : 1 ≤ c) : 3 ^ (2 * c) < sigma 1 (3 ^ (2 * k)) := by
  have h1 : 1 < 3 ^ (2 * k) := Nat.one_lt_pow (by omega) (by norm_num)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) (lt_sigma h1)

lemma sigma_three_ge81 (k : ℕ) (hk : 2 ≤ k) : 81 ≤ sigma 1 (3 ^ (2 * k)) := by
  have := sigma_three_gt k 2 hk (by norm_num)
  norm_num at this
  omega

lemma sigma_three_ge729 (k : ℕ) (hk : 3 ≤ k) : 729 ≤ sigma 1 (3 ^ (2 * k)) := by
  have := sigma_three_gt k 3 hk (by norm_num)
  norm_num at this
  omega

/-- The three possibilities for the factor of `3` in `h`. -/
lemma k_cases (k : ℕ) : (a (3 ^ (2 * k)) = 1 ∧ sigma 1 (3 ^ (2 * k)) = 1) ∨
    (a (3 ^ (2 * k)) = 9 ∧ sigma 1 (3 ^ (2 * k)) = 13) ∨
    (a (3 ^ (2 * k)) = 9 ∧ 81 ≤ sigma 1 (3 ^ (2 * k))) := by
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk
  · exact Or.inl ⟨a_three_zero, sigma_three_zero⟩
  · exact Or.inr (Or.inl ⟨a_three_pos 1 le_rfl, sigma_three_one⟩)
  · exact Or.inr (Or.inr ⟨a_three_pos k (by omega), sigma_three_ge81 k hk⟩)

lemma mersenne_ge {j : ℕ} (hj : 3 ≤ j) : 31 ≤ 2 ^ (j + 2) - 1 := by
  have : 32 ≤ 2 ^ (j + 2) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- `p w` is coprime to a prime `r` different from `p` and from every `q ∈ S`. -/
lemma coprime_pw_prime {p r : ℕ} {S : Finset ℕ} (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime)
    (hr : r.Prime) (hpr : p ≠ r) (hqr : ∀ q ∈ S, q ≠ r) : Nat.Coprime (p * ∏ q ∈ S, q) r :=
  Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).2 hpr)
    (Nat.Coprime.prod_left fun q hq => (Nat.coprime_primes (hS q hq) hr).2 (hqr q hq))

/-- `133 w² ≤ 121 X` when `11 ∈ S`. -/
lemma prod_bound_eleven {S : Finset ℕ} (h11 : 11 ∈ S) :
    133 * (∏ q ∈ S, q) ^ 2 ≤ 121 * ∏ q ∈ S, (q ^ 2 + q + 1) := by
  have e1 := Finset.mul_prod_erase S (fun q => q) h11
  have e2 := Finset.mul_prod_erase S (fun q => q ^ 2 + q + 1) h11
  have hle : (∏ q ∈ S.erase 11, q) ^ 2 ≤ ∏ q ∈ S.erase 11, (q ^ 2 + q + 1) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  rw [← e1, ← e2]
  nlinarith

/-- If `p ≡ 3 (mod 8)` is a prime divisor of `11² + 11 + 1 = 7 · 19`, then `p = 19`. -/
lemma p_eq_19 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : p ∣ 11 ^ 2 + 11 + 1) : p = 19 := by
  have h133 : p ∣ 7 * 19 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h133 with h7 | h19
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h7
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h19

/-- The equation for `p = 11`, `j = 0`, `h = 9 m` after cancelling `4 · 9 · 121 = 12 · 3 · 121`. -/
lemma eleven_reduce {A Sg b2 XB Am Sm : ℕ} (hA : A = 9 * Am) (hS : Sg = 121 * Sm)
    (e : 4 * A * b2 * 11 ^ 2 = (11 + 1) * ((2 ^ (0 + 2) - 1) * Sg * XB)) : Am * b2 = Sm * XB := by
  subst hA hS
  have : 4356 * (Am * b2) = 4356 * (Sm * XB) := by
    calc 4356 * (Am * b2) = 4 * (9 * Am) * b2 * 11 ^ 2 := by ring
      _ = (11 + 1) * ((2 ^ (0 + 2) - 1) * (121 * Sm) * XB) := e
      _ = 4356 * (Sm * XB) := by
          rw [show (2 : ℕ) ^ (0 + 2) - 1 = 3 by norm_num]
          ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

-- ### The cases

/-- The shape of the final inequality: `K₁ p² < K₂ (p+1)²` from `K₁ ≤ K₂`, `K₂ > 0`. -/
lemma ineq_shape {p d dX RC n nX C : ℕ} (hK : d * dX * RC ^ 2 ≤ n * nX * C ^ 2)
    (hK2 : 0 < n * nX * C ^ 2) : d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 := by
  have h1 : p ^ 2 < (p + 1) ^ 2 := Nat.pow_lt_pow_left (Nat.lt_succ_self p) (by norm_num)
  calc d * dX * p ^ 2 * RC ^ 2 = (d * dX * RC ^ 2) * p ^ 2 := by ring
    _ ≤ (n * nX * C ^ 2) * p ^ 2 := Nat.mul_le_mul_right _ hK
    _ < (n * nX * C ^ 2) * (p + 1) ^ 2 := mul_lt_mul_of_pos_left h1 hK2
    _ = n * nX * (p + 1) ^ 2 * C ^ 2 := by ring

/-- `j ∈ {1, 2}`: the factor `M ∈ {7, 15}` of the prime two is coprime to `p w`. -/
theorem case_low {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : 7 ≤ M) (cM : Nat.Coprime (p * w) M)
    (c13 : Nat.Coprime (p * w) 13)
    (hk : (A3 = 1 ∧ S3 = 1) ∨ (A3 = 9 ∧ S3 = 13) ∨ (A3 = 9 ∧ 81 ≤ S3)) : False := by
  have hM2 : 49 ≤ M ^ 2 := by nlinarith
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
  · exact key 1 4 1 M 1 1 1 1 (by norm_num) (by ring) (by norm_num) hXw (by norm_num)
      (by norm_num) cM (ineq_shape (by linarith) (by linarith))
  · exact key 1 36 1 (13 * M) 1 1 1 1 (by norm_num) (by ring) (by norm_num) hXw (by norm_num)
      (by norm_num) (Nat.Coprime.mul_right c13 cM) (ineq_shape (by nlinarith) (by nlinarith))
  · exact key 9 4 S3 M 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) cM (ineq_shape (by linarith) (by linarith))

/-- `j ≥ 3`: the factor `M ≥ 31` of the prime two joins the high part. -/
theorem case_high {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : 31 ≤ M) (c13 : Nat.Coprime (p * w) 13)
    (hk : (A3 = 1 ∧ S3 = 1) ∨ (A3 = 9 ∧ S3 = 13) ∨ (A3 = 9 ∧ 81 ≤ S3)) : False := by
  have c1 : Nat.Coprime (p * w) 1 := Nat.coprime_one_right _
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
  · exact key 4 1 M 1 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) c1 (ineq_shape (by norm_num) (by norm_num))
  · exact key 4 9 M 13 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
      (by norm_num) c13 (ineq_shape (by norm_num) (by norm_num))
  · have hMS : 31 * 81 ≤ M * S3 := Nat.mul_le_mul hM hS
    exact key 36 1 (M * S3) 1 1 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by linarith)
      (by norm_num) c1 (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3 ∥ h`: `C = 3 · 13` against `R_C = 4 · 9`. -/
theorem case_j0_k1 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 13)
    (c3 : Nat.Coprime (p * w) 3) (c13 : Nat.Coprime (p * w) 13) : False := by
  subst hM hA hS
  exact key 1 36 1 (3 * 13) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw (by norm_num)
    (by norm_num) (Nat.Coprime.mul_right c3 c13) (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3³ ∣ h`: the high factor `σ(3^(2k)) ≥ 9 · 81` gains a factor `9`. -/
theorem case_j0_k3 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : 729 ≤ S3)
    (c3 : Nat.Coprime (p * w) 3) : False := by
  subst hM hA
  exact key 9 4 S3 3 9 1 1 1 (by norm_num) (by ring) (by linarith) hXw (by omega)
    (by norm_num) c3 (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3² ∥ h`, `p ≠ 11`, `11 ∉ S`: `σ(3⁴) = 11²` is coprime to `p w`. -/
theorem case_j0_k2_far {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 121)
    (c3 : Nat.Coprime (p * w) 3) (c11 : Nat.Coprime (p * w) 11) : False := by
  subst hM hA hS
  exact key 1 36 1 (3 * (11 * 11)) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw
    (by norm_num) (by norm_num) (Nat.Coprime.mul_right c3 (Nat.Coprime.mul_right c11 c11))
    (ineq_shape (by norm_num) (by norm_num))

/-- `j = 0`, `3² ∥ h`, `11 ∈ S`, so `p = 19`: `81 (HX)² ≥ 133 p² R² w⁴` and `25 · 133 > 57²`. -/
theorem case_j0_k2_19 {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hX133 : 133 * w ^ 2 ≤ 121 * X) (hp : p = 19) (hM : M = 3) (hA : A3 = 9) (hS : S3 = 121)
    (c3 : Nat.Coprime (p * w) 3) : False := by
  subst hp hM hA hS
  exact key 9 4 121 3 121 81 133 121 (by norm_num) (by norm_num) (by norm_num) hX133
    (by norm_num) (by norm_num) c3 (by norm_num)

-- ### Terminal primes

/-- `t ≡ 1 (mod 3)` gives `3 ∣ t² + t + 1`. -/
lemma three_dvd_phi {t : ℕ} (ht : t % 3 = 1) : 3 ∣ t ^ 2 + t + 1 := by
  have e : t = 3 * (t / 3) + 1 := by omega
  rw [e]
  exact ⟨3 * (t / 3) ^ 2 + 3 * (t / 3) + 1, by ring⟩

/-- Three does not divide a product of primes `≡ 2 (mod 3)`. -/
lemma not_three_dvd_prodB {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    ¬ 3 ∣ ∏ q ∈ B, q := by
  intro hd
  obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hB q hq).1).1 h3q
  have := (hB q hq).2.1
  omega

/-- If three divides `a (h²) = rad(h)²`, then three divides `h`. -/
lemma three_dvd_of_three_dvd_a {h : ℕ} (hd : 3 ∣ a (h ^ 2)) : 3 ∣ h := by
  have h1 : 3 ∣ rad (h ^ 2) := Nat.prime_three.dvd_of_dvd_pow hd
  obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 h1
  have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hq)).1 h3q
  have h3 : 3 ∣ h ^ 2 := by
    rw [hq3]
    exact Nat.dvd_of_mem_primeFactors hq
  exact Nat.prime_three.dvd_of_dvd_pow h3

/-- The sentinel factor: `x² ≤ Φ'(x)`, and `p w` is coprime to it. -/
lemma sentinel_facts {p x : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1)) (hpx : x = 1 ∨ ¬ p ∣ x ^ 2 + x + 1) :
    x ^ 2 ≤ (if x = 1 then 1 else x ^ 2 + x + 1) ∧
      Nat.Coprime (p * ∏ q ∈ S, q) (if x = 1 then 1 else x ^ 2 + x + 1) := by
  by_cases h1 : x = 1
  · subst h1
    simp
  · rw [if_neg h1]
    refine ⟨by nlinarith, ?_⟩
    have hpx' : ¬ p ∣ x ^ 2 + x + 1 := by
      rcases hpx with h | h
      · exact absurd h h1
      · exact h
    apply Nat.Coprime.mul_left
    · exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpx'
    · exact Nat.Coprime.prod_left fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd (hS q hq).1).2
          (not_dvd_phi_of_mod_three_eq_two (hS q hq).1 (hS q hq).2.1)

/-- The case `p = 11`: `rad(m)² (b x y)² = σ(m²) X_B Φ'(x) Φ(y)` is impossible, since every
terminal factor exceeds its square. -/
lemma eleven_case_T {Am Sm b2 XB : ℕ} (hAS : Am ≤ Sm) (hb : b2 < XB) (hS0 : 0 < Sm)
    (e : Am * b2 = Sm * XB) : False := by
  have : Am * b2 < Sm * XB :=
    calc Am * b2 ≤ Sm * b2 := Nat.mul_le_mul_right _ hAS
      _ < Sm * XB := mul_lt_mul_of_pos_left hb hS0
  omega

-- ### No terminal prime supplies `p`

set_option maxHeartbeats 1000000 in
/-- If neither terminal prime supplies `p`, the equation of the step is impossible. -/
theorem caseI {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1))
    (hy : y.Prime) (hy3 : y % 3 = 1) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (hpx : x = 1 ∨ ¬ p ∣ x ^ 2 + x + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  set Px : ℕ := (if x = 1 then 1 else x ^ 2 + x + 1) with hPx
  have h3y : 3 ∣ y ^ 2 + y + 1 := three_dvd_phi hy3
  have hp3 : p ≠ 3 := fun h3 => hpy (h3 ▸ h3y)
  have hp11 : 11 ≤ p := by have := hp.two_le; omega
  -- three divides `h`
  have h3h : 3 ∣ h := by
    have hR : 3 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) *
        (∏ q ∈ B, (q ^ 2 + q + 1)) * Px * (y ^ 2 + y + 1) := Dvd.dvd.mul_left h3y _
    rw [← e] at hR
    have n4 : ¬ 3 ∣ 4 := by norm_num
    have np : ¬ 3 ∣ p ^ 2 := fun hd =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
        (Nat.prime_three.dvd_of_dvd_pow hd)).symm
    have nb : ¬ 3 ∣ (∏ q ∈ B, q) ^ 2 := fun hd =>
      not_three_dvd_prodB hB (Nat.prime_three.dvd_of_dvd_pow hd)
    have nxy : ¬ 3 ∣ (x * y) ^ 2 := by
      intro hd
      rcases (Nat.Prime.dvd_mul Nat.prime_three).1 (Nat.prime_three.dvd_of_dvd_pow hd) with
        h3 | h3
      · rcases hx with hx1 | ⟨-, hx3⟩
        · rw [hx1] at h3
          norm_num at h3
        · omega
      · omega
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
        · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
          · exact absurd hR n4
          · exact three_dvd_of_three_dvd_a hR
        · exact absurd hR np
      · exact absurd hR nb
    · exact absurd hR nxy
  obtain ⟨k, m, hhm, hm3, -, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hhm
    exact hm3 (hhm ▸ h3h)
  obtain ⟨S, v, Y, hS1, hb, hXY, hv0, hYv, hcY, hc1⟩ := split_B hp hp8 B hB
  have hSp : ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q := fun q hq => hB q (hS1 q hq).1
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => (hSp q hq).1
  have hw0 : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).1.pos
  have hX0 : 0 < ∏ q ∈ S, (q ^ 2 + q + 1) := Finset.prod_pos fun q _ => by positivity
  have hXw1 : 1 * (∏ q ∈ S, q) ^ 2 ≤ 1 * ∏ q ∈ S, (q ^ 2 + q + 1) := by
    rw [one_mul, one_mul, ← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ =>
      le_trans (Nat.le_add_right _ q) (Nat.le_add_right _ 1)
  obtain ⟨hPx2, hcPx⟩ := sentinel_facts hp hSp hx hpx
  rw [← hPx] at hPx2 hcPx
  have hy0 : 0 < y := hy.pos
  have hx0 : 0 < x := by
    rcases hx with rfl | ⟨hxp, -⟩
    · norm_num
    · exact hxp.pos
  have hcPy : Nat.Coprime (p * ∏ q ∈ S, q) (y ^ 2 + y + 1) := by
    apply Nat.Coprime.mul_left
    · exact (Nat.Prime.coprime_iff_not_dvd hp).2 hpy
    · exact Nat.Coprime.prod_left fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd (hSp q hq).1).2
          (not_dvd_phi_of_mod_three_eq_two (hSp q hq).1 (hSp q hq).2.1)
  -- the terminal primes join the coprime part
  have hYv' : (v * (x * y)) ^ 2 ≤ Y * (Px * (y ^ 2 + y + 1)) := by
    have hy2 : y ^ 2 ≤ y ^ 2 + y + 1 := le_trans (Nat.le_add_right _ y) (Nat.le_add_right _ 1)
    calc (v * (x * y)) ^ 2 = v ^ 2 * (x ^ 2 * y ^ 2) := by ring
      _ ≤ Y * (Px * (y ^ 2 + y + 1)) := Nat.mul_le_mul hYv (Nat.mul_le_mul hPx2 hy2)
  have hcY' : Nat.Coprime (p * ∏ q ∈ S, q) (Y * (Px * (y ^ 2 + y + 1))) :=
    Nat.Coprime.mul_right hcY (Nat.Coprime.mul_right hcPx hcPy)
  have hv0' : 0 < v * (x * y) := by positivity
  have e0 : 4 * a (h ^ 2) * ((∏ q ∈ B, q) * (x * y)) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) *
        ((∏ q ∈ B, (q ^ 2 + q + 1)) * (Px * (y ^ 2 + y + 1)))) := by
    calc 4 * a (h ^ 2) * ((∏ q ∈ B, q) * (x * y)) ^ 2 * p ^ 2
        = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
            Px * (y ^ 2 + y + 1) := e
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) *
            ((∏ q ∈ B, (q ^ 2 + q + 1)) * (Px * (y ^ 2 + y + 1)))) := by ring
  have e1 : 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * ((∏ q ∈ S, q) * (v * (x * y))) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
        ((∏ q ∈ S, (q ^ 2 + q + 1)) * (Y * (Px * (y ^ 2 + y + 1))))) := by
    calc 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * ((∏ q ∈ S, q) * (v * (x * y))) ^ 2 * p ^ 2
        = 4 * a (h ^ 2) * ((∏ q ∈ S, q) * v * (x * y)) ^ 2 * p ^ 2 := by rw [ha]; ring
      _ = 4 * a (h ^ 2) * ((∏ q ∈ B, q) * (x * y)) ^ 2 * p ^ 2 := by rw [← hb]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) *
            ((∏ q ∈ B, (q ^ 2 + q + 1)) * (Px * (y ^ 2 + y + 1)))) := e0
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) *
            ((∏ q ∈ S, (q ^ 2 + q + 1)) * Y * (Px * (y ^ 2 + y + 1)))) := by rw [hXY]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
            ((∏ q ∈ S, (q ^ 2 + q + 1)) * (Y * (Px * (y ^ 2 + y + 1))))) := by rw [hσ]; ring
  have hSm : a (m ^ 2) ^ 2 ≤ sigma 1 (m ^ 2) := le_trans (Nat.pow_le_pow_left ham 2) hsm
  have key := mid hp e1 hSm ham0 hYv' hw0 hv0' hX0 hc1 hcY'
  -- coprimality of `p w` with the small primes
  have hq3 : ∀ q ∈ S, q ≠ 3 := fun q hq h3 => by have := (hSp q hq).2.2; omega
  have hq7 : ∀ q ∈ S, q ≠ 7 := fun q hq h7 => by have := (hSp q hq).2.1; omega
  have hq13 : ∀ q ∈ S, q ≠ 13 := fun q hq h13 => by have := (hSp q hq).2.1; omega
  have hq5 : ∀ q ∈ S, q ≠ 5 := by
    intro q hq h5
    have hd := (hS1 q hq).2
    rw [h5] at hd
    have h31 : p ∣ 31 := by
      norm_num at hd
      exact hd
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h31
    omega
  have c3 : Nat.Coprime (p * ∏ q ∈ S, q) 3 :=
    coprime_pw_prime hp hSpr Nat.prime_three hp3 hq3
  have c5 : Nat.Coprime (p * ∏ q ∈ S, q) 5 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq5
  have c7 : Nat.Coprime (p * ∏ q ∈ S, q) 7 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq7
  have c13 : Nat.Coprime (p * ∏ q ∈ S, q) 13 :=
    coprime_pw_prime hp hSpr (by norm_num) (by omega) hq13
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · -- `j = 0`, `M = 3`, and three divides `h`
    have hM : (2 : ℕ) ^ (0 + 2) - 1 = 3 := by norm_num
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk
    · exact case_j0_k1 key hXw1 hM (a_three_pos 1 le_rfl) sigma_three_one c3 c13
    · by_cases hp11' : p = 11
      · subst hp11'
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0, mul_zero] at hhm
            exact absurd hhm hh.pos.ne'
          · exact h0
        have hXb : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := by
          rw [← Finset.prod_pow]
          exact Finset.prod_le_prod' fun q _ =>
      le_trans (Nat.le_add_right _ q) (Nat.le_add_right _ 1)
        have hlt : ((∏ q ∈ B, q) * (x * y)) ^ 2 <
            (∏ q ∈ B, (q ^ 2 + q + 1)) * (Px * (y ^ 2 + y + 1)) := by
          have hy2 : y ^ 2 < y ^ 2 + y + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ y)
          have hPx0 : 0 < Px := lt_of_lt_of_le (pow_pos hx0 2) hPx2
          have hXB0 : 0 < ∏ q ∈ B, (q ^ 2 + q + 1) := Finset.prod_pos fun q _ => by positivity
          calc ((∏ q ∈ B, q) * (x * y)) ^ 2 = (∏ q ∈ B, q) ^ 2 * x ^ 2 * y ^ 2 := by ring
            _ ≤ (∏ q ∈ B, (q ^ 2 + q + 1)) * Px * y ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul hXb hPx2)
            _ < (∏ q ∈ B, (q ^ 2 + q + 1)) * Px * (y ^ 2 + y + 1) :=
                mul_lt_mul_of_pos_left hy2 (Nat.mul_pos hXB0 hPx0)
            _ = (∏ q ∈ B, (q ^ 2 + q + 1)) * (Px * (y ^ 2 + y + 1)) := by ring
        have hmm : m ≤ m ^ 2 := by
          rw [pow_two]
          exact Nat.le_mul_self m
        have hAS : a (m ^ 2) ≤ sigma 1 (m ^ 2) := le_trans ham (le_trans hmm hsm)
        have hS0 : 0 < sigma 1 (m ^ 2) := lt_of_lt_of_le (pow_pos hm0 2) hsm
        refine eleven_case_T hAS hlt hS0 ?_
        refine eleven_reduce ?_ ?_ e0
        · rw [ha, a_three_pos 2 (by norm_num)]
        · rw [hσ, sigma_three_two]
      · by_cases h11 : 11 ∈ S
        · exact case_j0_k2_19 key (prod_bound_eleven h11) (p_eq_19 hp hp8 (hS1 11 h11).2) hM
            (a_three_pos 2 (by norm_num)) sigma_three_two c3
        · exact case_j0_k2_far key hXw1 hM (a_three_pos 2 (by norm_num)) sigma_three_two c3
            (coprime_pw_prime hp hSpr (by norm_num) hp11' (fun q hq hq11 => h11 (hq11 ▸ hq)))
    · exact case_j0_k3 key hXw1 hM (a_three_pos k (by omega)) (sigma_three_ge729 k hk) c3
  · -- `j = 1`, `M = 7`
    refine case_low key hXw1 (by norm_num) ?_ c13 (k_cases k)
    rw [show (2 : ℕ) ^ (1 + 2) - 1 = 7 by norm_num]
    exact c7
  · -- `j = 2`, `M = 15 = 3 · 5`
    refine case_low key hXw1 (by norm_num) ?_ c13 (k_cases k)
    rw [show (2 : ℕ) ^ (2 + 2) - 1 = 3 * 5 by norm_num]
    exact Nat.Coprime.mul_right c3 c5
  · -- `j ≥ 3`, `M ≥ 31`
    exact case_high key hXw1 (mersenne_ge hj) c13 (k_cases k)

-- ### Further cases

-- ### Small facts

/-- `y² + y + 1` is coprime to `y`. -/
lemma phi_coprime_self (y : ℕ) : Nat.Coprime (y ^ 2 + y + 1) y := by
  apply Nat.coprime_of_dvd
  intro k hk h1 h2
  have h3 : k ∣ y ^ 2 + y := by
    have e : y ^ 2 + y = y * (y + 1) := by ring
    rw [e]
    exact Dvd.dvd.mul_right h2 _
  exact hk.not_dvd_one ((Nat.dvd_add_right h3).mp h1)

/-- `t ≡ 1 (mod 3)` gives `t² + t + 1 ≡ 3 (mod 9)`. -/
lemma not_nine_dvd_phi {t : ℕ} (ht : t % 3 = 1) : ¬ 9 ∣ t ^ 2 + t + 1 := by
  intro hd
  obtain ⟨s, rfl⟩ : ∃ s, t = 3 * s + 1 := ⟨t / 3, by omega⟩
  have e2 : (3 * s + 1) ^ 2 + (3 * s + 1) + 1 = 9 * (s ^ 2 + s) + 3 := by ring
  rw [e2] at hd
  have h3 : 9 ∣ 3 := (Nat.dvd_add_right (Dvd.intro _ rfl)).mp hd
  norm_num at h3

/-- A prime dividing the product of `B` lies in `B`. -/
lemma prime_mem_of_dvd_prodB {r : ℕ} {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hr : r.Prime) (hd : r ∣ ∏ q ∈ B, q) : r ∈ B := by
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hr (hB q hq).1).1 hrq]
  exact hq

/-- A prime `r ≢ 2 (mod 3)` does not divide the product of `B`. -/
lemma not_dvd_prodB {r : ℕ} {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hr : r.Prime) (hr3 : r % 3 ≠ 2) : ¬ r ∣ ∏ q ∈ B, q := fun hd =>
  hr3 (hB r (prime_mem_of_dvd_prodB hB hr hd)).2.1

/-- A prime dividing `a n` has its square below `a n`. -/
lemma sq_le_a_of_dvd {r n : ℕ} (hr : r.Prime) (hd : r ∣ a n) : r ^ 2 ≤ a n := by
  have h1 : r ∣ rad n := hr.dvd_of_dvd_pow (show r ∣ rad n ^ 2 from hd)
  have h0 : 0 < a n := by
    unfold a rad
    exact pow_pos (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos) 2
  exact Nat.le_of_dvd h0 (show r ^ 2 ∣ rad n ^ 2 from pow_dvd_pow_of_dvd h1 2)

/-- `9 ∤ rad n`. -/
lemma not_nine_dvd_rad (n : ℕ) : ¬ 9 ∣ rad n := by
  intro h9
  unfold rad at h9
  have h3 : 3 ∣ ∏ q ∈ n.primeFactors, q := (show 3 ∣ 9 by norm_num).trans h9
  obtain ⟨q0, hq0, hd0⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 h3
  have hq03 : q0 = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (Nat.prime_of_mem_primeFactors hq0)).1 hd0).symm
  rw [hq03] at hq0
  rw [← Finset.mul_prod_erase _ (fun q => q) hq0] at h9
  have h9' : 3 * 3 ∣ 3 * ∏ q ∈ n.primeFactors.erase 3, q := h9
  have h3' : 3 ∣ ∏ q ∈ n.primeFactors.erase 3, q := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h9'
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).1 h3'
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).1 hdq
  exact Finset.ne_of_mem_erase hq this.symm

/-- `27 ∤ a n`. -/
lemma not_27_dvd_a (n : ℕ) : ¬ 27 ∣ a n := by
  intro h
  have h3 : 3 ∣ rad n :=
    Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ rad n ^ 2 from (show 3 ∣ 27 by norm_num).trans h)
  obtain ⟨r, hr⟩ := h3
  have h' : 9 * 3 ∣ 9 * r ^ 2 := by
    have e : a n = 9 * r ^ 2 := by
      show rad n ^ 2 = 9 * r ^ 2
      rw [hr]
      ring
    rw [← e]
    exact h
  have h3r : 3 ∣ r := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h')
  obtain ⟨s, hs⟩ := h3r
  exact not_nine_dvd_rad n ⟨s, by rw [hr, hs]; ring⟩

/-- A prime `y ≡ 1 (mod 3)` is at least `7`. -/
lemma ge7_of_prime_mod3 {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 1) : 7 ≤ y := by
  have := hy.two_le
  have h4 : y ≠ 4 := fun h4 => by
    rw [h4] at hy
    exact absurd hy (by decide)
  omega

lemma prodB_sq_le {B : Finset ℕ} :
    (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod' fun q _ => le_trans (Nat.le_add_right _ q) (Nat.le_add_right _ 1)

lemma prodB_pos {B : Finset ℕ} (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    0 < ∏ q ∈ B, q := Finset.prod_pos fun q hq => (hB q hq).1.pos

lemma phiB_pos {B : Finset ℕ} : 0 < ∏ q ∈ B, (q ^ 2 + q + 1) :=
  Finset.prod_pos fun q _ => by positivity

lemma mersenne_three_le (j : ℕ) : 3 ≤ 2 ^ (j + 2) - 1 := by
  have : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma mersenne_seven_le {j : ℕ} (hj : j ≠ 0) : 7 ≤ 2 ^ (j + 2) - 1 := by
  have : 8 ≤ 2 ^ (j + 2) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- For a prime `r ∤ c`, `r ∣ c * X` gives `r ∣ X`. -/
lemma dvd_of_dvd_coeff {r c X : ℕ} (hr : r.Prime) (hc : ¬ r ∣ c) (h : r ∣ c * X) : r ∣ X :=
  ((Nat.Prime.coprime_iff_not_dvd hr).2 hc).dvd_of_dvd_mul_left h

/-- For a prime `r ∤ c`, `r ∣ X * c` gives `r ∣ X`. -/
lemma dvd_of_dvd_coeff_right {r c X : ℕ} (hr : r.Prime) (hc : ¬ r ∣ c) (h : r ∣ X * c) : r ∣ X :=
  ((Nat.Prime.coprime_iff_not_dvd hr).2 hc).dvd_of_dvd_mul_right h

-- ### The three-adic conditions

/-- The left side `4 a(h²) p² b² (xy)²` is not divisible by `27`. -/
lemma lhs_not27 {h p x y : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1))
    (hy3 : y % 3 = 1) (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2) :
    ¬ 27 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
  intro h27
  have e' : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (a (h ^ 2) * p ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by ring
  rw [e'] at h27
  have c4 : ¬ 3 ∣ 4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
      · norm_num at hd
      · exact not_three_dvd_prodB hB (Nat.prime_three.dvd_of_dvd_pow hd)
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 (Nat.prime_three.dvd_of_dvd_pow hd) with
        hd | hd
      · rcases hx with hx1 | ⟨-, hx3⟩
        · rw [hx1] at hd
          norm_num at hd
        · omega
      · omega
  have c := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 c4
  have hc : Nat.Coprime (3 * 3 * 3) (4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left c c) c
  have h27' : 3 * 3 * 3 ∣ a (h ^ 2) * p ^ 2 := hc.dvd_of_dvd_mul_right h27
  by_cases hp3 : p = 3
  · subst hp3
    have h3h : ¬ 3 ∣ h := fun hd => hn (dvd_pow (Dvd.dvd.mul_right hd _) two_ne_zero)
    have h9 : 3 * 9 ∣ a (h ^ 2) * 9 := h27'
    exact h3h (three_dvd_of_three_dvd_a (Nat.dvd_of_mul_dvd_mul_right (by norm_num) h9))
  · have c3 := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
    have hcp : Nat.Coprime (3 * 3 * 3) (p ^ 2) :=
      Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left (Nat.Coprime.mul_left c3 c3) c3)
    exact not_27_dvd_a (h ^ 2) (hcp.dvd_of_dvd_mul_right h27')

/-- Two terminal primes: `3 ∤ K = (p+1) (2^(j+2)-1) σ(h²) X_B`. -/
theorem three_ndvd_K {h j p x y : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x.Prime) (hx3 : x % 3 = 1)
    (hy3 : y % 3 = 1) (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ¬ 3 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) := by
  intro hK
  apply lhs_not27 hp hB (Or.inr ⟨hx, hx3⟩) hy3 hn
  rw [e]
  exact mul_dvd_mul (mul_dvd_mul hK (three_dvd_phi hx3)) (three_dvd_phi hy3)

/-- The sentinel `x = 1`: `9 ∤ K`. -/
theorem nine_ndvd_K {h j p y : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hy3 : y % 3 = 1) (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (1 * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        1 * (y ^ 2 + y + 1)) :
    ¬ 9 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) := by
  intro hK
  apply lhs_not27 hp hB (Or.inl rfl) hy3 hn
  rw [e, mul_one]
  exact mul_dvd_mul hK (three_dvd_phi hy3)

/-- The sentinel `x = 1`: `3 ∣ K`. -/
theorem three_dvd_K {h j p y : ℕ} {B : Finset ℕ}
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hy3 : y % 3 = 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        1 * (y ^ 2 + y + 1)) :
    3 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) := by
  set K := (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) with hK
  -- three divides the left side, hence nine does
  have h3L : 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * y) ^ 2 := by
    rw [e]
    exact Dvd.dvd.mul_left (three_dvd_phi hy3) _
  have h9L : 9 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * y) ^ 2 := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3L with hd | hd
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
        · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
          · norm_num at hd
          · -- `3 ∣ a(h²) = rad(h²)²` gives `9 ∣ a(h²)`
            have h3r : 3 ∣ rad (h ^ 2) := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ rad (h ^ 2) ^ 2 from hd)
            have : 9 ∣ a (h ^ 2) := show 3 ^ 2 ∣ rad (h ^ 2) ^ 2 from pow_dvd_pow_of_dvd h3r 2
            exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right
              (Dvd.dvd.mul_left this _) _) _) _
        · have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hd
          have : 9 ∣ p ^ 2 := show 3 ^ 2 ∣ p ^ 2 from pow_dvd_pow_of_dvd h3p 2
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _) _
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (not_three_dvd_prodB hB)
    · rw [one_mul] at hd
      have := Nat.prime_three.dvd_of_dvd_pow hd
      omega
  rw [e, mul_one] at h9L
  obtain ⟨u, hu⟩ := three_dvd_phi hy3
  rw [hu] at h9L
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨s, rfl⟩
    exact not_nine_dvd_phi hy3 ⟨s, by rw [hu]; ring⟩
  have h9' : 3 * 3 ∣ 3 * (K * u) := by
    have : K * (3 * u) = 3 * (K * u) := by ring
    rw [← this]
    exact h9L
  have := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h9'
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 this with h | h
  · exact h
  · exact absurd h hu3

/-- `3 ∤ 2^(j+2) - 1` forces `j` odd. -/
lemma odd_of_three_ndvd_mersenne {j : ℕ} (h : ¬ 3 ∣ 2 ^ (j + 2) - 1) : j % 2 = 1 := by
  by_contra hj
  obtain ⟨t, rfl⟩ : 2 ∣ j := Nat.dvd_of_mod_eq_zero (by omega)
  apply h
  have h4 : 2 ^ (2 * t + 2) = 4 ^ (t + 1) := by
    rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul]
    norm_num
  rw [h4]
  simpa using Nat.sub_dvd_pow_sub_pow 4 1 (t + 1)

/-- The corollary for two terminal primes: `j` odd, `3 ∤ p + 1`, `3 ∤ σ(h²)`. -/
theorem two_terminal_conditions {h j p x y : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x.Prime) (hx3 : x % 3 = 1)
    (hy3 : y % 3 = 1) (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    j % 2 = 1 ∧ ¬ 3 ∣ p + 1 ∧ ¬ 3 ∣ sigma 1 (h ^ 2) := by
  have hK := three_ndvd_K hp hB hx hx3 hy3 hn e
  refine ⟨odd_of_three_ndvd_mersenne fun hd => hK ?_, fun hd => hK ?_, fun hd => hK ?_⟩
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right hd _) _) _
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left hd _) _) _

-- ### p = 3

/-- The size step for `p = 3`: `σ(h²) < 3 a(h²)`. -/
lemma p3_size {A Sg M XB Px Py b2 x2 y2 : ℕ}
    (e : 9 * A * (b2 * (x2 * y2)) = M * Sg * XB * Px * Py)
    (hM : 3 ≤ M) (hXB : b2 ≤ XB) (hPx : x2 ≤ Px) (hPy : y2 < Py) (hb2 : 0 < b2) (hx2 : 0 < x2)
    (hS : 0 < Sg) : Sg < 3 * A := by
  have h1 : 3 * Sg * (b2 * (x2 * y2)) < M * Sg * XB * Px * Py := by
    calc 3 * Sg * (b2 * (x2 * y2)) = (3 * Sg * b2 * x2) * y2 := by ring
      _ < (3 * Sg * b2 * x2) * Py :=
          mul_lt_mul_of_pos_left hPy (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hS) hb2) hx2)
      _ ≤ (M * Sg * XB * Px) * Py := by gcongr
      _ = M * Sg * XB * Px * Py := by ring
  rw [← e] at h1
  have h2 : (3 * Sg) * (b2 * (x2 * y2)) < (9 * A) * (b2 * (x2 * y2)) := by
    calc (3 * Sg) * (b2 * (x2 * y2)) = 3 * Sg * (b2 * (x2 * y2)) := by ring
      _ < 9 * A * (b2 * (x2 * y2)) := h1
  have h3 := Nat.lt_of_mul_lt_mul_right h2
  omega

/-- `p = 3`, `h = 1`, `B ≠ ∅` is impossible by size. -/
lemma p3_Bne {b M XB Px Py x2 y2 : ℕ} (e : 9 * b ^ 2 * (x2 * y2) = M * XB * Px * Py)
    (hbM : b ^ 2 ≤ M) (hXB : b ^ 2 ≤ XB) (hPx : x2 ≤ Px) (hPy : y2 < Py) (hb5 : 5 ≤ b)
    (hx2 : 0 < x2) (hPx0 : 0 < Px) : False := by
  have hb25 : 25 ≤ b ^ 2 := by nlinarith
  have hM0 : 0 < M := by omega
  have hXB0 : 0 < XB := by omega
  have h1 : 25 * (b ^ 2 * (x2 * y2)) < 9 * (b ^ 2 * (x2 * y2)) := by
    calc 25 * (b ^ 2 * (x2 * y2)) ≤ b ^ 2 * (b ^ 2 * (x2 * y2)) := Nat.mul_le_mul_right _ hb25
      _ = b ^ 2 * b ^ 2 * x2 * y2 := by ring
      _ ≤ M * XB * Px * y2 := by gcongr
      _ < M * XB * Px * Py := mul_lt_mul_of_pos_left hPy (Nat.mul_pos (Nat.mul_pos hM0 hXB0) hPx0)
      _ = 9 * (b ^ 2 * (x2 * y2)) := by rw [← e]; ring
  have h0 : 0 < b ^ 2 * (x2 * y2) := by
    rcases Nat.eq_zero_or_pos y2 with hy | hy
    · rw [hy] at h1
      simp at h1
    · have hb0 : 0 < b := by omega
      exact Nat.mul_pos (pow_pos hb0 2) (Nat.mul_pos hx2 hy)
  omega

/-- `p = 3`, `h = 1`, `B = ∅`, two terminal primes. -/
lemma p3_two {M x y : ℕ} (hM : M = 3 ∨ M = 7) (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime)
    (hy3 : y % 3 = 1) (hxy : x < y)
    (e : 9 * (x * y) ^ 2 = M * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hx7 := ge7_of_prime_mod3 hxp hx3
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hd : y ^ 2 + y + 1 ∣ 9 * x ^ 2 * y ^ 2 := by
    refine ⟨M * (x ^ 2 + x + 1), ?_⟩
    calc 9 * x ^ 2 * y ^ 2 = 9 * (x * y) ^ 2 := by ring
      _ = M * (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
      _ = (y ^ 2 + y + 1) * (M * (x ^ 2 + x + 1)) := by ring
  have hd2 : y ^ 2 + y + 1 ∣ 9 * x ^ 2 :=
    ((phi_coprime_self y).pow_right 2).dvd_of_dvd_mul_right hd
  obtain ⟨u, hu⟩ := three_dvd_phi hy3
  have hu3 : ¬ 3 ∣ u := by
    rintro ⟨s, rfl⟩
    exact not_nine_dvd_phi hy3 ⟨s, by rw [hu]; ring⟩
  have hu1 : u ∣ 3 * x ^ 2 := by
    obtain ⟨c, hc⟩ := hd2
    refine ⟨c, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by norm_num)
    calc 3 * (3 * x ^ 2) = 9 * x ^ 2 := by ring
      _ = (y ^ 2 + y + 1) * c := hc
      _ = 3 * (u * c) := by rw [hu]; ring
  have hu2 : u ∣ x ^ 2 :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hu3)).dvd_of_dvd_mul_left
      hu1
  obtain ⟨i, hi, hui⟩ := (Nat.dvd_prime_pow hxp).1 hu2
  interval_cases i
  · rw [pow_zero] at hui
    rw [hui] at hu
    nlinarith
  · rw [pow_one] at hui
    rw [hui] at hu
    nlinarith
  · rw [hui] at hu
    -- `3 y² = M Φ(x)`
    have e3 : 3 * y ^ 2 = M * (x ^ 2 + x + 1) := by
      have hx0 : 0 < 9 * x ^ 2 := by positivity
      apply Nat.eq_of_mul_eq_mul_left hx0
      calc 9 * x ^ 2 * (3 * y ^ 2) = 3 * (9 * (x * y) ^ 2) := by ring
        _ = 3 * (M * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) := by rw [e]
        _ = 9 * x ^ 2 * (M * (x ^ 2 + x + 1)) := by rw [hu]; ring
    rcases hM with rfl | rfl
    · nlinarith
    · have h7 : 7 ∣ 3 * y ^ 2 := ⟨x ^ 2 + x + 1, e3⟩
      have h7y : 7 ∣ y := (Nat.Prime.dvd_of_dvd_pow (by norm_num))
        (dvd_of_dvd_coeff (by norm_num) (by norm_num) h7)
      have hy7' : y = 7 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hy).1 h7y).symm
      rw [hy7'] at e3
      nlinarith

set_option maxHeartbeats 1000000 in
/-- The case `p = 3` of the step. -/
theorem caseP3 {h j x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hbd : (∏ q ∈ B, q) ^ 2 ∣ (3 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)))
    (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1)) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hn : ¬ 3 ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * 3 ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (3 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have h3h : ¬ 3 ∣ h := fun hd => hn (dvd_pow (Dvd.dvd.mul_right hd _) two_ne_zero)
  obtain ⟨k, m, hhm, -, -, -, -, ham, hsm, -⟩ := split_h hh hshape
  have hk : k = 0 := by
    by_contra hk
    exact h3h (hhm ▸ Dvd.dvd.mul_right (dvd_pow_self 3 hk) m)
  rw [hk, pow_zero, one_mul] at hhm
  rw [← hhm] at ham hsm
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hx0 : 0 < x := by
    rcases hx with h0 | ⟨hxp, -⟩
    · omega
    · exact hxp.pos
  have hPx2 : x ^ 2 ≤ (if x = 1 then 1 else x ^ 2 + x + 1) := by
    split_ifs with hx1
    · rw [hx1]
      norm_num
    · exact le_trans (Nat.le_add_right _ x) (Nat.le_add_right _ 1)
  have hPx0 : 0 < (if x = 1 then 1 else x ^ 2 + x + 1) := by
    split_ifs <;> positivity
  have hPy : y ^ 2 < y ^ 2 + y + 1 := by omega
  have hb0 := prodB_pos hB
  have hh0 : 0 < h := hh.pos
  have hS0 : 0 < sigma 1 (h ^ 2) := lt_of_lt_of_le (pow_pos hh0 2) hsm
  have e1 : 9 * a (h ^ 2) * ((∏ q ∈ B, q) ^ 2 * (x ^ 2 * y ^ 2)) =
      (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
    calc 4 * (9 * a (h ^ 2) * ((∏ q ∈ B, q) ^ 2 * (x ^ 2 * y ^ 2)))
        = 4 * a (h ^ 2) * 3 ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      _ = _ := e
      _ = _ := by ring
  have hlt := p3_size e1 (mersenne_three_le j) prodB_sq_le hPx2 hPy (pow_pos hb0 2)
    (pow_pos hx0 2) hS0
  have hh1 : h = 1 := by
    have h2 : h ^ 2 < 3 * h := lt_of_le_of_lt hsm (lt_of_lt_of_le hlt (by omega))
    have h3 : h < 3 := by nlinarith
    obtain ⟨t, ht⟩ := hh
    omega
  subst hh1
  have ha1 : a (1 ^ 2) = 1 := by simp [a, rad]
  have hs1 : sigma 1 (1 ^ 2) = 1 := by simp
  rw [ha1, hs1] at e
  rw [hs1, mul_one] at hbd
  -- `b² ∣ M`
  have hbM : (∏ q ∈ B, q) ^ 2 ∣ 2 ^ (j + 2) - 1 := by
    have hc : Nat.Coprime ((∏ q ∈ B, q) ^ 2) 4 := by
      have : Nat.Coprime (∏ q ∈ B, q) 2 := Nat.Coprime.prod_left fun q hq =>
        (Nat.coprime_primes (hB q hq).1 Nat.prime_two).2 (by have := (hB q hq).2.2; omega)
      exact Nat.Coprime.pow 2 2 this
    exact hc.dvd_of_dvd_mul_left hbd
  have hM0 : 0 < 2 ^ (j + 2) - 1 := by have := mersenne_three_le j; omega
  have e2 : 9 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y ^ 2) =
      (2 ^ (j + 2) - 1) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 by norm_num)
    calc 4 * (9 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y ^ 2))
        = 4 * 1 * 3 ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      _ = _ := e
      _ = _ := by ring
  -- `B = ∅`
  have hB0 : B = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hq5 : 5 ≤ ∏ q ∈ B, q :=
      le_trans (hB q hq).2.2 (Nat.le_of_dvd hb0 (Finset.dvd_prod_of_mem (fun q => q) hq))
    exact p3_Bne e2 (Nat.le_of_dvd hM0 hbM) prodB_sq_le hPx2 hPy hq5 (pow_pos hx0 2) hPx0
  subst hB0
  simp only [Finset.prod_empty, one_pow, mul_one] at e2
  -- `M < 9`
  have hM9 : 2 ^ (j + 2) - 1 < 9 := by
    by_contra hM9
    have h1 : 9 * (x ^ 2 * y ^ 2) < (2 ^ (j + 2) - 1) * (if x = 1 then 1 else x ^ 2 + x + 1) *
        (y ^ 2 + y + 1) := by
      calc 9 * (x ^ 2 * y ^ 2) = 9 * x ^ 2 * y ^ 2 := by ring
        _ ≤ (2 ^ (j + 2) - 1) * (if x = 1 then 1 else x ^ 2 + x + 1) * y ^ 2 := by
            gcongr
            omega
        _ < (2 ^ (j + 2) - 1) * (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) :=
            mul_lt_mul_of_pos_left hPy (Nat.mul_pos hM0 hPx0)
    omega
  have hM37 : 2 ^ (j + 2) - 1 = 3 ∨ 2 ^ (j + 2) - 1 = 7 := by
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
    · left; norm_num
    · right; norm_num
    · exfalso
      have : 16 ≤ 2 ^ (j + 2) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rcases hx with hx1 | ⟨hxp, hx3⟩
  · subst hx1
    rw [if_pos rfl] at e2
    rcases hM37 with hM | hM <;> rw [hM] at e2 <;> nlinarith
  · have hx1 : x ≠ 1 := hxp.one_lt.ne'
    rw [if_neg hx1] at e2
    exact p3_two hM37 hxp hx3 hy hy3 hxy (by rw [← e2]; ring)

-- ### y = 7 (so x = 1 and p = 19)

set_option maxHeartbeats 1000000 in
/-- `p = 19`, `x = 1`, `y = 7`. -/
theorem caseY7 {h j : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * 19 ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * 7) ^ 2 =
      (19 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        1 * (7 ^ 2 + 7 + 1)) : False := by
  obtain ⟨k, m, hhm, hm3, hm0, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  have e1 : 931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 =
      15 * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 76 by norm_num)
    calc 76 * (931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2)
        = 4 * a (h ^ 2) * 19 ^ 2 * (∏ q ∈ B, q) ^ 2 * (1 * 7) ^ 2 := by ring
      _ = _ := e
      _ = _ := by ring
  have h3a : 3 ∣ a (h ^ 2) := by
    have hd : 3 ∣ 931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 := by
      rw [e1]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
    · exact dvd_of_dvd_coeff Nat.prime_three (by norm_num) hd
    · exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (not_three_dvd_prodB hB)
  have h3h := three_dvd_of_three_dvd_a h3a
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hhm
    exact hm3 (hhm ▸ h3h)
  rw [ha, a_three_pos k (Nat.one_le_iff_ne_zero.2 hk0), hσ] at e1
  have hM3 := mersenne_three_le j
  have hb0 := prodB_pos hB
  have hmA : m * a (m ^ 2) ≤ sigma 1 (m ^ 2) :=
    le_trans (Nat.mul_le_mul_left m ham) (by rw [← pow_two]; exact hsm)
  have e2 : 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 =
      5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
        (∏ q ∈ B, (q ^ 2 + q + 1)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by norm_num)
    calc 3 * (2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2)
        = 931 * (9 * a (m ^ 2)) * (∏ q ∈ B, q) ^ 2 := by ring
      _ = _ := e1
      _ = _ := by ring
  have hsize : 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m ≤ 2793 := by
    have h1 : (5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m) * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2)
        ≤ 2793 * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2) := by
      calc (5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m) * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2)
          = 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * (m * a (m ^ 2)) *
              (∏ q ∈ B, q) ^ 2 := by ring
        _ ≤ 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
              (∏ q ∈ B, (q ^ 2 + q + 1)) := by
            gcongr
            exact prodB_sq_le
        _ = 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 := e2.symm
        _ = 2793 * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos ham0 (pow_pos hb0 2))
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk
  · rw [sigma_three_one] at e2 hsize
    have h13 : 13 ∣ 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 := by
      rw [e2]
      exact ⟨5 * (2 ^ (j + 2) - 1) * sigma 1 (m ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)), by ring⟩
    have h13A : 13 ∣ a (m ^ 2) := by
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 h13 with hd | hd
      · exact dvd_of_dvd_coeff (by norm_num) (by norm_num) hd
      · exact absurd ((Nat.Prime.dvd_of_dvd_pow (by norm_num)) hd)
          (not_dvd_prodB hB (by norm_num) (by norm_num))
    have h169 : 169 ≤ a (m ^ 2) := by simpa using sq_le_a_of_dvd (r := 13) (by norm_num) h13A
    have : 195 * m ≤ 2793 := by nlinarith [Nat.mul_le_mul_right m hM3]
    omega
  · rw [sigma_three_two] at e2 hsize
    have hm1 : m ≤ 1 := by nlinarith [Nat.mul_le_mul_right m hM3]
    have hm1' : m = 1 := by omega
    subst hm1'
    have hA1 : a (1 ^ 2) = 1 := by simp [a, rad]
    have hS1 : sigma 1 (1 ^ 2) = 1 := by simp
    rw [hA1, hS1] at e2
    have h5 : 5 ∣ ∏ q ∈ B, q := by
      have : 5 ∣ 2793 * 1 * (∏ q ∈ B, q) ^ 2 := by
        rw [e2]
        exact ⟨(2 ^ (j + 2) - 1) * 121 * 1 * (∏ q ∈ B, (q ^ 2 + q + 1)), by ring⟩
      exact (Nat.Prime.dvd_of_dvd_pow (by norm_num))
        (dvd_of_dvd_coeff (by norm_num) (by norm_num) this)
    have h5B : 5 ∈ B := prime_mem_of_dvd_prodB hB (by norm_num) h5
    have h31 : 31 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := by
      have := Finset.dvd_prod_of_mem (fun q => q ^ 2 + q + 1) h5B
      simpa using this
    have h31b : 31 ∣ ∏ q ∈ B, q := by
      have : 31 ∣ 2793 * 1 * (∏ q ∈ B, q) ^ 2 := by
        rw [e2]
        exact Dvd.dvd.mul_left h31 _
      exact (Nat.Prime.dvd_of_dvd_pow (by norm_num))
        (dvd_of_dvd_coeff (by norm_num) (by norm_num) this)
    exact not_dvd_prodB hB (by norm_num) (by norm_num) h31b
  · have hS := sigma_three_ge729 k hk
    have h1 : 3 * 729 * 1 ≤ (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hM3 hS) hm0
    nlinarith

-- ### x = 7 and p = 19

set_option maxHeartbeats 1000000 in
/-- `p = 19`, `x = 7`, with `j` odd from the three-adic condition. -/
theorem caseX7 {h j y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hM : ¬ 3 ∣ 2 ^ (j + 2) - 1)
    (e : 4 * a (h ^ 2) * 19 ^ 2 * (∏ q ∈ B, q) ^ 2 * (7 * y) ^ 2 =
      (19 + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (7 ^ 2 + 7 + 1) * (y ^ 2 + y + 1)) : False := by
  obtain ⟨k, m, hhm, hm3, hm0, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  have e1 : 931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 =
      15 * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (y ^ 2 + y + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 76 by norm_num)
    calc 76 * (931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2)
        = 4 * a (h ^ 2) * 19 ^ 2 * (∏ q ∈ B, q) ^ 2 * (7 * y) ^ 2 := by ring
      _ = _ := e
      _ = _ := by ring
  have h3a : 3 ∣ a (h ^ 2) := by
    have hd : 3 ∣ 931 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 := by
      rw [e1]
      exact Dvd.dvd.mul_left (three_dvd_phi hy3) _
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hd with hd | hd
      · exact dvd_of_dvd_coeff Nat.prime_three (by norm_num) hd
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (not_three_dvd_prodB hB)
    · have := Nat.prime_three.dvd_of_dvd_pow hd
      omega
  have h3h := three_dvd_of_three_dvd_a h3a
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hhm
    exact hm3 (hhm ▸ h3h)
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hM (by norm_num)
  have hM7 := mersenne_seven_le hj0
  rw [ha, a_three_pos k (Nat.one_le_iff_ne_zero.2 hk0), hσ] at e1
  have hb0 := prodB_pos hB
  have hy0 := hy.pos
  have hmA : m * a (m ^ 2) ≤ sigma 1 (m ^ 2) :=
    le_trans (Nat.mul_le_mul_left m ham) (by rw [← pow_two]; exact hsm)
  have e2 : 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 =
      5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
        (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by norm_num)
    calc 3 * (2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2)
        = 931 * (9 * a (m ^ 2)) * (∏ q ∈ B, q) ^ 2 * y ^ 2 := by ring
      _ = _ := e1
      _ = _ := by ring
  have hsize : 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m < 2793 := by
    have hpos : 0 < 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
        (∏ q ∈ B, (q ^ 2 + q + 1)) := by
      have : 0 < sigma 1 (3 ^ (2 * k)) := by
        rcases k_cases k with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega
      have hS0 : 0 < sigma 1 (m ^ 2) := lt_of_lt_of_le (by positivity) hsm
      have hM0 : 0 < 2 ^ (j + 2) - 1 := by omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hM0) this) hS0)
        phiB_pos
    have h1 : (5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m) *
        (a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) < 2793 * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) := by
      calc (5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m) *
            (a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2)
          = 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * (m * a (m ^ 2)) *
              (∏ q ∈ B, q) ^ 2 * y ^ 2 := by ring
        _ ≤ 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
              (∏ q ∈ B, (q ^ 2 + q + 1)) * y ^ 2 := by
            gcongr
            exact prodB_sq_le
        _ < 5 * (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2) *
              (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) :=
            mul_lt_mul_of_pos_left (by omega) hpos
        _ = 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 := e2.symm
        _ = 2793 * (a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk
  · rw [sigma_three_one] at e2 hsize
    have hm6 : m ≤ 6 := by nlinarith [Nat.mul_le_mul_right m hM7]
    have h13 : 13 ∣ 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 := by
      rw [e2]
      exact ⟨5 * (2 ^ (j + 2) - 1) * sigma 1 (m ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (y ^ 2 + y + 1), by ring⟩
    have hA13 : ¬ 13 ∣ a (m ^ 2) := fun hd => by
      have : 169 ≤ a (m ^ 2) := by simpa using sq_le_a_of_dvd (r := 13) (by norm_num) hd
      exact absurd (le_trans this (le_trans ham hm6)) (by norm_num)
    have hy13 : y = 13 := by
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 h13 with hd | hd
      · rcases (Nat.Prime.dvd_mul (by norm_num)).1 hd with hd | hd
        · exact absurd (dvd_of_dvd_coeff (by norm_num) (by norm_num) hd) hA13
        · exact absurd ((Nat.Prime.dvd_of_dvd_pow (by norm_num)) hd)
            (not_dvd_prodB hB (by norm_num) (by norm_num))
      · exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hy).1
          ((Nat.Prime.dvd_of_dvd_pow (by norm_num)) hd)).symm
    subst hy13
    have h61 : 61 ∣ 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 * 13 ^ 2 := by
      rw [e2]
      exact ⟨5 * (2 ^ (j + 2) - 1) * 13 * sigma 1 (m ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * 3,
        by ring⟩
    have h61' : 61 ∣ 2793 * a (m ^ 2) * (∏ q ∈ B, q) ^ 2 :=
      dvd_of_dvd_coeff_right (by norm_num) (by norm_num) h61
    rcases (Nat.Prime.dvd_mul (by norm_num)).1 h61' with hd | hd
    · have hd' := dvd_of_dvd_coeff (by norm_num) (by norm_num) hd
      have : 3721 ≤ a (m ^ 2) := by simpa using sq_le_a_of_dvd (r := 61) (by norm_num) hd'
      exact absurd (le_trans this (le_trans ham hm6)) (by norm_num)
    · exact absurd ((Nat.Prime.dvd_of_dvd_pow (by norm_num)) hd)
        (not_dvd_prodB hB (by norm_num) (by norm_num))
  · have hS := sigma_three_ge81 k hk
    have h1 : 7 * 81 * 1 ≤ (2 ^ (j + 2) - 1) * sigma 1 (3 ^ (2 * k)) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hM7 hS) hm0
    nlinarith

/-- `p ∣ 13² + 13 + 1` with `p ≡ 3 (mod 8)` forces `p = 3`. -/
lemma p_of_dvd_phi13 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : p ∣ 13 ^ 2 + 13 + 1) :
    p = 3 := by
  have h183 : p ∣ 3 * 61 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h183 with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
    omega

/-- `p ∣ 7² + 7 + 1` with `p ≡ 3 (mod 8)` forces `p = 3` or `p = 19`. -/
lemma p_of_dvd_phi7 {p : ℕ} (hp : p.Prime) (hd : p ∣ 7 ^ 2 + 7 + 1) : p = 3 ∨ p = 19 := by
  have h57 : p ∣ 3 * 19 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h57 with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h)

/-- `y ∣ 7² + 7 + 1` for a prime `y ≡ 1 (mod 3)` forces `y = 19`. -/
lemma y_of_dvd_phi7 {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 1) (hd : y ∣ 7 ^ 2 + 7 + 1) :
    y = 19 := by
  rcases p_of_dvd_phi7 hy hd with h | h
  · omega
  · exact h

/-- `y ∣ 13² + 13 + 1` for a prime `y ≡ 1 (mod 3)` forces `y = 61`. -/
lemma y_of_dvd_phi13 {y : ℕ} (hy : y.Prime) (hy3 : y % 3 = 1) (hd : y ∣ 13 ^ 2 + 13 + 1) :
    y = 61 := by
  have h183 : y ∣ 3 * 61 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hy).1 h183 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_three).1 h
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 h

/-- `p ∣ 19² + 19 + 1 = 3 · 127` with `p ≡ 3 (mod 8)` forces `p = 3`. -/
lemma p_of_dvd_phi19 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : p ∣ 19 ^ 2 + 19 + 1) :
    p = 3 := by
  have h : p ∣ 3 * 127 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
    omega

/-- `p ∣ 61² + 61 + 1 = 3 · 13 · 97` with `p ≡ 3 (mod 8)` forces `p = 3`. -/
lemma p_of_dvd_phi61 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : p ∣ 61 ^ 2 + 61 + 1) :
    p = 3 := by
  have h : p ∣ 3 * (13 * 97) := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
      omega

-- ### Every prime of B off p + 1 in the supplied part

/-- Split `B` along `S = {q ∈ B : p ∣ q² + q + 1 ∨ (q ∤ p + 1 ∧ q ≠ 11)}`. -/
lemma split_B2 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    ∃ S : Finset ℕ, ∃ v Y : ℕ,
      (∀ q ∈ S, q ∈ B ∧ (p ∣ q ^ 2 + q + 1 ∨ (¬ q ∣ p + 1 ∧ q ≠ 11))) ∧
      (∏ q ∈ B, q) = (∏ q ∈ S, q) * v ∧
      (∏ q ∈ B, (q ^ 2 + q + 1)) = (∏ q ∈ S, (q ^ 2 + q + 1)) * Y ∧
      0 < v ∧ v ^ 2 ≤ Y ∧
      Nat.Coprime (p * ∏ q ∈ S, q) Y ∧ Nat.Coprime (p * ∏ q ∈ S, q) (p + 1) ∧
      (∀ n, (∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
        Nat.Coprime n (q ^ 2 + q + 1)) → Nat.Coprime n Y) := by
  refine ⟨B.filter (fun q => p ∣ q ^ 2 + q + 1 ∨ (¬ q ∣ p + 1 ∧ q ≠ 11)),
    (∏ q ∈ B.filter (fun q => ¬ (p ∣ q ^ 2 + q + 1 ∨ (¬ q ∣ p + 1 ∧ q ≠ 11))), q),
    (∏ q ∈ B.filter (fun q => ¬ (p ∣ q ^ 2 + q + 1 ∨ (¬ q ∣ p + 1 ∧ q ≠ 11))), (q ^ 2 + q + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_filter.1 hq
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact Finset.prod_pos fun q hq => (hB q (Finset.mem_filter.1 hq).1).1.pos
  · rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  · apply Nat.Coprime.mul_left
    · exact Nat.Coprime.prod_right fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => (Finset.mem_filter.1 hq).2 (Or.inl hd)
    · apply Nat.Coprime.prod_left
      intro q hq
      apply Nat.Coprime.prod_right
      intro q' _
      have hqB := hB q (Finset.mem_filter.1 hq).1
      exact (Nat.Prime.coprime_iff_not_dvd hqB.1).2
        (not_dvd_phi_of_mod_three_eq_two hqB.1 hqB.2.1)
  · apply Nat.Coprime.mul_left
    · simp
    · apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hqB, hpq⟩ := Finset.mem_filter.1 hq
      have hq' := hB q hqB
      apply (Nat.Prime.coprime_iff_not_dvd hq'.1).2
      rcases hpq with hpq | ⟨hnd, -⟩
      · exact not_dvd_succ_of_dvd_phi hq'.1 hq'.2.2 hp8 hpq
      · exact hnd
  · intro n hn
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqB, hnot⟩ := Finset.mem_filter.1 hq
    refine hn q hqB (fun hd => hnot (Or.inl hd)) ?_
    by_contra hc
    exact hnot (Or.inr ⟨fun hd => hc (Or.inl hd), fun h11 => hc (Or.inr h11)⟩)

/-- `j = 2` with `5 ∈ w`: the factor `5` of `M = 15` joins the high part, and `C = 3` or
`C = 3 · 13` stays coprime to `p w`. -/
theorem case_j2_five {p A3 M S3 w X : ℕ}
    (key : ∀ RH0 RC H0 C n d nX dX : ℕ, 4 * A3 = RH0 * RC → M * S3 = H0 * C →
      n * RH0 ^ 2 ≤ d * H0 → nX * w ^ 2 ≤ dX * X → 0 < H0 → 0 < RH0 →
      Nat.Coprime (p * w) C → d * dX * p ^ 2 * RC ^ 2 < n * nX * (p + 1) ^ 2 * C ^ 2 → False)
    (hXw : 1 * w ^ 2 ≤ 1 * X) (hM : M = 15) (c3 : Nat.Coprime (p * w) 3)
    (c13 : Nat.Coprime (p * w) 13)
    (hk : (A3 = 1 ∧ S3 = 1) ∨ (A3 = 9 ∧ S3 = 13) ∨ (A3 = 9 ∧ 81 ≤ S3)) : False := by
  subst hM
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hS⟩
  · exact key 2 2 5 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw (by norm_num)
      (by norm_num) c3 (ineq_shape (by norm_num) (by norm_num))
  · exact key 2 18 5 (3 * 13) 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) hXw
      (by norm_num) (by norm_num) (Nat.Coprime.mul_right c3 c13)
      (ineq_shape (by norm_num) (by norm_num))
  · exact key 18 2 (5 * S3) 3 1 1 1 1 (by norm_num) (by ring) (by omega) hXw (by omega)
      (by norm_num) c3 (ineq_shape (by norm_num) (by norm_num))

set_option maxHeartbeats 1000000 in
/-- The product comparison with an arbitrary split of the terminal primes, where every prime of
`B` off `p + 1` (except `11`) joins `w`. A terminal prime in `w` has to avoid only the factors
`q² + q + 1` of the primes `q ∈ B` with `p ∤ q² + q + 1` and `q ∣ p + 1` or `q = 11`. -/
theorem closeW2 {h j p wT vT XT YT : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hp3 : p ≠ 3) (hp11 : p ≠ 11) (h3h : 3 ∣ h)
    (hwT0 : 0 < wT) (hvT0 : 0 < vT) (hXT0 : 0 < XT) (hwX : wT ^ 2 ≤ XT) (hvY : vT ^ 2 ≤ YT)
    (hc1 : Nat.Coprime wT (p + 1))
    (hcB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
      Nat.Coprime wT (q ^ 2 + q + 1))
    (hcYT : Nat.Coprime wT YT) (hpY : ¬ p ∣ YT)
    (hFY : ∀ q, q.Prime → q % 3 = 2 → Nat.Coprime q YT)
    (c3 : Nat.Coprime wT 3) (c5 : Nat.Coprime wT 5) (c7 : Nat.Coprime wT 7)
    (c11 : Nat.Coprime wT 11) (c13 : Nat.Coprime wT 13)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (wT * vT) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (XT * YT)) : False := by
  obtain ⟨k, m, hhm, hm3, -, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hhm
    exact hm3 (hhm ▸ h3h)
  obtain ⟨S, v, Y, hS1, hb, hXY, hv0, hYv, hcY, hc1S, hYn⟩ := split_B2 hp hp8 B hB
  have hSp : ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q := fun q hq => hB q (hS1 q hq).1
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => (hSp q hq).1
  have hw0 : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).1.pos
  have hX0 : 0 < ∏ q ∈ S, (q ^ 2 + q + 1) := Finset.prod_pos fun q _ => by positivity
  have hXw : (∏ q ∈ S, q) ^ 2 ≤ ∏ q ∈ S, (q ^ 2 + q + 1) := prodB_sq_le
  have hXw1 : 1 * ((∏ q ∈ S, q) * wT) ^ 2 ≤ 1 * ((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) := by
    rw [one_mul, one_mul, mul_pow]
    exact Nat.mul_le_mul hXw hwX
  have hcSYT : Nat.Coprime (p * ∏ q ∈ S, q) YT :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpY)
      (Nat.Coprime.prod_left fun q hq => hFY q (hSp q hq).1 (hSp q hq).2.1)
  have hwY : Nat.Coprime wT Y := hYn wT hcB
  have hc1' : Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) (p + 1) := by
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left hc1S hc1
  have hcY' : Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) (Y * YT) := by
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hcY hcSYT) (Nat.Coprime.mul_right hwY hcYT)
  have hYv' : (v * vT) ^ 2 ≤ Y * YT := by
    rw [mul_pow]
    exact Nat.mul_le_mul hYv hvY
  have hv0' : 0 < v * vT := Nat.mul_pos hv0 hvT0
  have hw0' : 0 < (∏ q ∈ S, q) * wT := Nat.mul_pos hw0 hwT0
  have hX0' : 0 < (∏ q ∈ S, (q ^ 2 + q + 1)) * XT := Nat.mul_pos hX0 hXT0
  have e1 : 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * (((∏ q ∈ S, q) * wT) * (v * vT)) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
        (((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) * (Y * YT))) := by
    calc 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * (((∏ q ∈ S, q) * wT) * (v * vT)) ^ 2 * p ^ 2
        = 4 * a (h ^ 2) * p ^ 2 * ((∏ q ∈ S, q) * v) ^ 2 * (wT * vT) ^ 2 := by rw [ha]; ring
      _ = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (wT * vT) ^ 2 := by rw [← hb]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
            (XT * YT) := e
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) *
            ((∏ q ∈ S, (q ^ 2 + q + 1)) * Y) * (XT * YT) := by rw [hXY]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
            (((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) * (Y * YT))) := by rw [hσ]; ring
  have hSm : a (m ^ 2) ^ 2 ≤ sigma 1 (m ^ 2) := le_trans (Nat.pow_le_pow_left ham 2) hsm
  have key := mid hp e1 hSm ham0 hYv' hw0' hv0' hX0' hc1' hcY'
  have hq3 : ∀ q ∈ S, q ≠ 3 := fun q hq h3 => by have := (hSp q hq).2.2; omega
  have hq7 : ∀ q ∈ S, q ≠ 7 := fun q hq h7 => by have := (hSp q hq).2.1; omega
  have hq13 : ∀ q ∈ S, q ≠ 13 := fun q hq h13 => by have := (hSp q hq).2.1; omega
  have hS11 : 11 ∈ S → p ∣ 11 ^ 2 + 11 + 1 := by
    intro h11
    rcases (hS1 11 h11).2 with hd | ⟨-, hne⟩
    · exact hd
    · exact absurd rfl hne
  have cc : ∀ r, r.Prime → p ≠ r → (∀ q ∈ S, q ≠ r) → Nat.Coprime wT r →
      Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) r := by
    intro r hr hpr hqr hw
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left (coprime_pw_prime hp hSpr hr hpr hqr) hw
  have cc3 := cc 3 Nat.prime_three hp3 hq3 c3
  have cc7 := cc 7 (by norm_num) (by omega) hq7 c7
  have cc13 := cc 13 (by norm_num) (by omega) hq13 c13
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · have hM : (2 : ℕ) ^ (0 + 2) - 1 = 3 := by norm_num
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk
    · exact case_j0_k1 key hXw1 hM (a_three_pos 1 le_rfl) sigma_three_one cc3 cc13
    · by_cases h11 : 11 ∈ S
      · have hX133 : 133 * ((∏ q ∈ S, q) * wT) ^ 2 ≤
            121 * ((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) := by
          have h0 := prod_bound_eleven h11
          calc 133 * ((∏ q ∈ S, q) * wT) ^ 2 = (133 * (∏ q ∈ S, q) ^ 2) * wT ^ 2 := by ring
            _ ≤ (121 * ∏ q ∈ S, (q ^ 2 + q + 1)) * XT := Nat.mul_le_mul h0 hwX
            _ = 121 * ((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) := by ring
        exact case_j0_k2_19 key hX133 (p_eq_19 hp hp8 (hS11 h11)) hM
          (a_three_pos 2 (by norm_num)) sigma_three_two cc3
      · have cc11 := cc 11 (by norm_num) hp11 (fun q hq hq11 => h11 (hq11 ▸ hq)) c11
        exact case_j0_k2_far key hXw1 hM (a_three_pos 2 (by norm_num)) sigma_three_two cc3 cc11
    · exact case_j0_k3 key hXw1 hM (a_three_pos k (by omega)) (sigma_three_ge729 k hk) cc3
  · refine case_low key hXw1 (by norm_num) ?_ cc13 (k_cases k)
    rw [show (2 : ℕ) ^ (1 + 2) - 1 = 7 by norm_num]
    exact cc7
  · by_cases h5 : 5 ∈ S
    · exact case_j2_five key hXw1 (by norm_num) cc3 cc13 (k_cases k)
    · have cc5 := cc 5 (by norm_num) (by omega) (fun q hq hq5 => h5 (hq5 ▸ hq)) c5
      refine case_low key hXw1 (by norm_num) ?_ cc13 (k_cases k)
      rw [show (2 : ℕ) ^ (2 + 2) - 1 = 3 * 5 by norm_num]
      exact Nat.Coprime.mul_right cc3 cc5
  · exact case_high key hXw1 (mersenne_ge hj) cc13 (k_cases k)

-- ### The reduction

/-- `3 ∣ h` once `p ≠ 3`. -/
lemma three_dvd_h {h j p x y : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1))
    (hy3 : y % 3 = 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : 3 ∣ h := by
  have hR : 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
    rw [e]
    exact Dvd.dvd.mul_left (three_dvd_phi hy3) _
  have np : ¬ 3 ∣ p ^ 2 := fun hd =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.prime_three.dvd_of_dvd_pow hd)).symm
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
  · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 hR with hR | hR
        · norm_num at hR
        · exact three_dvd_of_three_dvd_a hR
      · exact absurd hR np
    · exact absurd (Nat.prime_three.dvd_of_dvd_pow hR) (not_three_dvd_prodB hB)
  · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 (Nat.prime_three.dvd_of_dvd_pow hR) with h3 | h3
    · rcases hx with hx1 | ⟨-, hx3⟩
      · rw [hx1] at h3
        norm_num at h3
      · omega
    · omega

theorem closeP3 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hp3 : p = 3)
    (hbd : (∏ q ∈ B, q) ^ 2 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)))
    (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1)) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  subst hp3
  exact caseP3 hh hshape hB hbd hx hy hy3 hxy hn e

theorem closeY7 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1))
    (hxy : x < y) (hy7 : y = 7) (hp19 : p = 19)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hx1 : x = 1 := by
    rcases hx with h1 | ⟨hxp, hx3⟩
    · exact h1
    · have := ge7_of_prime_mod3 hxp hx3
      omega
  subst hx1 hy7 hp19
  rw [if_pos rfl] at e
  exact caseY7 hh hshape hB e

theorem closeX7 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hx7 : x = 7) (hp19 : p = 19) (hn : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  subst hx7 hp19
  rw [if_neg (by norm_num)] at e
  have hK := three_ndvd_K hp hB (by norm_num) (by norm_num) hy3 hn e
  have hM : ¬ 3 ∣ 2 ^ (j + 2) - 1 := fun hd =>
    hK (Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right hd _) _) _)
  exact caseX7 hh hshape hB hy hy3 hM e

/-- Split `B` along `S = {q ∈ B : p ∣ q² + q + 1 ∨ q ∤ p + 1}`. -/
lemma split_B3 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (B : Finset ℕ)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) :
    ∃ S : Finset ℕ, ∃ v Y : ℕ,
      (∀ q ∈ S, q ∈ B ∧ (p ∣ q ^ 2 + q + 1 ∨ ¬ q ∣ p + 1)) ∧
      (∏ q ∈ B, q) = (∏ q ∈ S, q) * v ∧
      (∏ q ∈ B, (q ^ 2 + q + 1)) = (∏ q ∈ S, (q ^ 2 + q + 1)) * Y ∧
      0 < v ∧ v ^ 2 ≤ Y ∧
      Nat.Coprime (p * ∏ q ∈ S, q) Y ∧ Nat.Coprime (p * ∏ q ∈ S, q) (p + 1) ∧
      (∀ n, (∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → q ∣ p + 1 →
        Nat.Coprime n (q ^ 2 + q + 1)) → Nat.Coprime n Y) := by
  refine ⟨B.filter (fun q => p ∣ q ^ 2 + q + 1 ∨ ¬ q ∣ p + 1),
    (∏ q ∈ B.filter (fun q => ¬ (p ∣ q ^ 2 + q + 1 ∨ ¬ q ∣ p + 1)), q),
    (∏ q ∈ B.filter (fun q => ¬ (p ∣ q ^ 2 + q + 1 ∨ ¬ q ∣ p + 1)), (q ^ 2 + q + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.mem_filter.1 hq
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact (Finset.prod_filter_mul_prod_filter_not B _ _).symm
  · exact Finset.prod_pos fun q hq => (hB q (Finset.mem_filter.1 hq).1).1.pos
  · rw [← Finset.prod_pow]
    exact Finset.prod_le_prod' fun q _ => by nlinarith
  · apply Nat.Coprime.mul_left
    · exact Nat.Coprime.prod_right fun q hq =>
        (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => (Finset.mem_filter.1 hq).2 (Or.inl hd)
    · apply Nat.Coprime.prod_left
      intro q hq
      apply Nat.Coprime.prod_right
      intro q' _
      have hqB := hB q (Finset.mem_filter.1 hq).1
      exact (Nat.Prime.coprime_iff_not_dvd hqB.1).2
        (not_dvd_phi_of_mod_three_eq_two hqB.1 hqB.2.1)
  · apply Nat.Coprime.mul_left
    · simp
    · apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hqB, hpq⟩ := Finset.mem_filter.1 hq
      have hq' := hB q hqB
      apply (Nat.Prime.coprime_iff_not_dvd hq'.1).2
      rcases hpq with hpq | hnd
      · exact not_dvd_succ_of_dvd_phi hq'.1 hq'.2.2 hp8 hpq
      · exact hnd
  · intro n hn
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqB, hnot⟩ := Finset.mem_filter.1 hq
    refine hn q hqB (fun hd => hnot (Or.inl hd)) ?_
    by_contra hc
    exact hnot (Or.inr hc)

set_option maxHeartbeats 1000000 in
/-- `closeW2` for `j ≠ 0`: the row `j = 0`, `3² ∥ h` (the only one that keeps `11` out of `w`) does
not occur, so every prime of `B` off `p + 1` joins `w`, `11` included. A terminal prime in `w` has
to avoid only the factors `q² + q + 1` of the primes `q ∈ B` with `p ∤ q² + q + 1` and `q ∣ p + 1`. -/
theorem closeW3 {h j p wT vT XT YT : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hp3 : p ≠ 3) (h3h : 3 ∣ h) (hj0 : j ≠ 0)
    (hwT0 : 0 < wT) (hvT0 : 0 < vT) (hXT0 : 0 < XT) (hwX : wT ^ 2 ≤ XT) (hvY : vT ^ 2 ≤ YT)
    (hc1 : Nat.Coprime wT (p + 1))
    (hcB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → q ∣ p + 1 →
      Nat.Coprime wT (q ^ 2 + q + 1))
    (hcYT : Nat.Coprime wT YT) (hpY : ¬ p ∣ YT)
    (hFY : ∀ q, q.Prime → q % 3 = 2 → Nat.Coprime q YT)
    (c3 : Nat.Coprime wT 3) (c5 : Nat.Coprime wT 5) (c7 : Nat.Coprime wT 7)
    (c13 : Nat.Coprime wT 13)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (wT * vT) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (XT * YT)) : False := by
  obtain ⟨k, m, hhm, hm3, -, hσ, ha, ham, hsm, ham0⟩ := split_h hh hshape
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hhm
    exact hm3 (hhm ▸ h3h)
  obtain ⟨S, v, Y, hS1, hb, hXY, hv0, hYv, hcY, hc1S, hYn⟩ := split_B3 hp hp8 B hB
  have hSp : ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q := fun q hq => hB q (hS1 q hq).1
  have hSpr : ∀ q ∈ S, q.Prime := fun q hq => (hSp q hq).1
  have hw0 : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (hSp q hq).1.pos
  have hX0 : 0 < ∏ q ∈ S, (q ^ 2 + q + 1) := Finset.prod_pos fun q _ => by positivity
  have hXw : (∏ q ∈ S, q) ^ 2 ≤ ∏ q ∈ S, (q ^ 2 + q + 1) := prodB_sq_le
  have hXw1 : 1 * ((∏ q ∈ S, q) * wT) ^ 2 ≤ 1 * ((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) := by
    rw [one_mul, one_mul, mul_pow]
    exact Nat.mul_le_mul hXw hwX
  have hcSYT : Nat.Coprime (p * ∏ q ∈ S, q) YT :=
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpY)
      (Nat.Coprime.prod_left fun q hq => hFY q (hSp q hq).1 (hSp q hq).2.1)
  have hwY : Nat.Coprime wT Y := hYn wT hcB
  have hc1' : Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) (p + 1) := by
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left hc1S hc1
  have hcY' : Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) (Y * YT) := by
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hcY hcSYT) (Nat.Coprime.mul_right hwY hcYT)
  have hYv' : (v * vT) ^ 2 ≤ Y * YT := by
    rw [mul_pow]
    exact Nat.mul_le_mul hYv hvY
  have hv0' : 0 < v * vT := Nat.mul_pos hv0 hvT0
  have hw0' : 0 < (∏ q ∈ S, q) * wT := Nat.mul_pos hw0 hwT0
  have hX0' : 0 < (∏ q ∈ S, (q ^ 2 + q + 1)) * XT := Nat.mul_pos hX0 hXT0
  have e1 : 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * (((∏ q ∈ S, q) * wT) * (v * vT)) ^ 2 * p ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
        (((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) * (Y * YT))) := by
    calc 4 * (a (3 ^ (2 * k)) * a (m ^ 2)) * (((∏ q ∈ S, q) * wT) * (v * vT)) ^ 2 * p ^ 2
        = 4 * a (h ^ 2) * p ^ 2 * ((∏ q ∈ S, q) * v) ^ 2 * (wT * vT) ^ 2 := by rw [ha]; ring
      _ = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (wT * vT) ^ 2 := by rw [← hb]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
            (XT * YT) := e
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) *
            ((∏ q ∈ S, (q ^ 2 + q + 1)) * Y) * (XT * YT) := by rw [hXY]
      _ = (p + 1) * ((2 ^ (j + 2) - 1) * (sigma 1 (3 ^ (2 * k)) * sigma 1 (m ^ 2)) *
            (((∏ q ∈ S, (q ^ 2 + q + 1)) * XT) * (Y * YT))) := by rw [hσ]; ring
  have hSm : a (m ^ 2) ^ 2 ≤ sigma 1 (m ^ 2) := le_trans (Nat.pow_le_pow_left ham 2) hsm
  have key := mid hp e1 hSm ham0 hYv' hw0' hv0' hX0' hc1' hcY'
  have hq3 : ∀ q ∈ S, q ≠ 3 := fun q hq h3 => by have := (hSp q hq).2.2; omega
  have hq7 : ∀ q ∈ S, q ≠ 7 := fun q hq h7 => by have := (hSp q hq).2.1; omega
  have hq13 : ∀ q ∈ S, q ≠ 13 := fun q hq h13 => by have := (hSp q hq).2.1; omega
  have cc : ∀ r, r.Prime → p ≠ r → (∀ q ∈ S, q ≠ r) → Nat.Coprime wT r →
      Nat.Coprime (p * ((∏ q ∈ S, q) * wT)) r := by
    intro r hr hpr hqr hw
    rw [← mul_assoc]
    exact Nat.Coprime.mul_left (coprime_pw_prime hp hSpr hr hpr hqr) hw
  have cc3 := cc 3 Nat.prime_three hp3 hq3 c3
  have cc7 := cc 7 (by norm_num) (by omega) hq7 c7
  have cc13 := cc 13 (by norm_num) (by omega) hq13 c13
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | rfl | hj
  · exact absurd rfl hj0
  · refine case_low key hXw1 (by norm_num) ?_ cc13 (k_cases k)
    rw [show (2 : ℕ) ^ (1 + 2) - 1 = 7 by norm_num]
    exact cc7
  · by_cases h5 : 5 ∈ S
    · exact case_j2_five key hXw1 (by norm_num) cc3 cc13 (k_cases k)
    · have cc5 := cc 5 (by norm_num) (by omega) (fun q hq hq5 => h5 (hq5 ▸ hq)) c5
      refine case_low key hXw1 (by norm_num) ?_ cc13 (k_cases k)
      rw [show (2 : ℕ) ^ (2 + 2) - 1 = 3 * 5 by norm_num]
      exact Nat.Coprime.mul_right cc3 cc5
  · exact case_high key hXw1 (mersenne_ge hj) cc13 (k_cases k)

/-- `t ≠ 7, 19` gives `gcd(t, 11² + 11 + 1) = gcd(t, 7 · 19) = 1` for a prime `t`. -/
lemma coprime_phi11 {t : ℕ} (ht : t.Prime) (h7 : t ≠ 7) (h19 : t ≠ 19) :
    Nat.Coprime t (11 ^ 2 + 11 + 1) := by
  rw [show (11 : ℕ) ^ 2 + 11 + 1 = 7 * 19 by norm_num]
  exact Nat.Coprime.mul_right ((Nat.coprime_primes ht (by norm_num)).2 h7)
    ((Nat.coprime_primes ht (by norm_num)).2 h19)

/-- `x ∣ 19² + 19 + 1 = 3 · 127` for a prime `x ≡ 1 (mod 3)` forces `x = 127`. -/
lemma t_of_dvd_phi19 {t : ℕ} (ht : t.Prime) (ht3 : t % 3 = 1) (hd : t ∣ 19 ^ 2 + 19 + 1) :
    t = 127 := by
  have h : t ∣ 3 * 127 := by
    norm_num at hd ⊢
    exact hd
  rcases (Nat.Prime.dvd_mul ht).1 h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).1 h
    omega
  · exact (Nat.prime_dvd_prime_iff_eq ht (by norm_num)).1 h

/-- `p ∣ t² + t + 1` and `p ≠ 3` give `p ≡ 1 (mod 3)`. -/
lemma p_mod_three {p t : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hd : p ∣ t ^ 2 + t + 1) : p % 3 = 1 := by
  have h2 : p % 3 ≠ 2 := fun h2 => not_dvd_phi_of_mod_three_eq_two hp h2 hd
  have h0 : p % 3 ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  omega

/-- Only `y` joins `w` (this replaces `caseIIself`). -/
theorem caseY2 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hx : x = 1 ∨ (x.Prime ∧ x % 3 = 1))
    (hy : y.Prime) (hy3 : y % 3 = 1) (hpy : p ∣ y ^ 2 + y + 1) (hp3 : p ≠ 3) (hy7 : y ≠ 7)
    (hyB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
      Nat.Coprime y (q ^ 2 + q + 1))
    (hpx : x = 1 ∨ ¬ p ∣ x ^ 2 + x + 1) (hyx : x = 1 ∨ ¬ y ∣ x ^ 2 + x + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hp11 : p ≠ 11 := fun h11 =>
    not_dvd_phi_of_mod_three_eq_two (by norm_num) (by norm_num) (h11 ▸ hpy)
  have h3h : 3 ∣ h := three_dvd_h hp hp3 hB hx hy3 e
  have hy5 : 5 ≤ y := by have := ge7_of_prime_mod3 hy hy3; omega
  have hy13 : y ≠ 13 := fun h13 => hp3 (p_of_dvd_phi13 hp hp8 (h13 ▸ hpy))
  have cy : ∀ r, r.Prime → y ≠ r → Nat.Coprime y r := fun r hr hyr =>
    (Nat.coprime_primes hy hr).2 hyr
  have hx0 : 0 < x := by
    rcases hx with h1 | ⟨hxp, -⟩
    · omega
    · exact hxp.pos
  refine closeW2 (j := j) (wT := y) (vT := x) (XT := y ^ 2 + y + 1)
    (YT := if x = 1 then 1 else x ^ 2 + x + 1) hh hshape hp hp8 hB hp3 hp11 h3h
    hy.pos hx0 (by positivity) (le_trans (Nat.le_add_right _ y) (Nat.le_add_right _ 1)) ?_
    ((Nat.Prime.coprime_iff_not_dvd hy).2 (not_dvd_succ_of_dvd_phi hy hy5 hp8 hpy)) hyB ?_ ?_ ?_
    (cy 3 Nat.prime_three (by omega)) (cy 5 (by norm_num) (by omega)) (cy 7 (by norm_num) hy7)
    (cy 11 (by norm_num) (by omega)) (cy 13 (by norm_num) hy13) ?_
  · by_cases hx1 : x = 1
    · rw [if_pos hx1, hx1]
      norm_num
    · rw [if_neg hx1]
      exact le_trans (Nat.le_add_right _ x) (Nat.le_add_right _ 1)
  · by_cases hx1 : x = 1
    · rw [if_pos hx1]
      exact Nat.coprime_one_right _
    · rw [if_neg hx1]
      exact (Nat.Prime.coprime_iff_not_dvd hy).2 (hyx.resolve_left hx1)
  · by_cases hx1 : x = 1
    · rw [if_pos hx1]
      exact Nat.Prime.not_dvd_one hp
    · rw [if_neg hx1]
      exact hpx.resolve_left hx1
  · intro q hq hq2
    by_cases hx1 : x = 1
    · rw [if_pos hx1]
      exact Nat.coprime_one_right _
    · rw [if_neg hx1]
      exact (Nat.Prime.coprime_iff_not_dvd hq).2 (not_dvd_phi_of_mod_three_eq_two hq hq2)
  · rw [mul_comm y x, e]
    ring

/-- Only `x` joins `w`. -/
theorem caseX2 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hpx : p ∣ x ^ 2 + x + 1) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (hx7 : x ≠ 7)
    (hxB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
      Nat.Coprime x (q ^ 2 + q + 1))
    (hxY : ¬ x ∣ y ^ 2 + y + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hp3 : p ≠ 3 := fun h3 => hpy (h3 ▸ three_dvd_phi hy3)
  have hp11 : p ≠ 11 := fun h11 =>
    not_dvd_phi_of_mod_three_eq_two (by norm_num) (by norm_num) (h11 ▸ hpx)
  have hx1 : x ≠ 1 := hxp.one_lt.ne'
  have h3h : 3 ∣ h := three_dvd_h hp hp3 hB (Or.inr ⟨hxp, hx3⟩) hy3
    (by rw [if_neg hx1]; exact e)
  have hx5 : 5 ≤ x := by have := ge7_of_prime_mod3 hxp hx3; omega
  have hx13 : x ≠ 13 := fun h13 => hp3 (p_of_dvd_phi13 hp hp8 (h13 ▸ hpx))
  have cx : ∀ r, r.Prime → x ≠ r → Nat.Coprime x r := fun r hr hxr =>
    (Nat.coprime_primes hxp hr).2 hxr
  refine closeW2 (j := j) (wT := x) (vT := y) (XT := x ^ 2 + x + 1) (YT := y ^ 2 + y + 1) hh
    hshape hp hp8 hB hp3 hp11 h3h hxp.pos hy.pos (by positivity)
    (le_trans (Nat.le_add_right _ x) (Nat.le_add_right _ 1))
    (le_trans (Nat.le_add_right _ y) (Nat.le_add_right _ 1))
    ((Nat.Prime.coprime_iff_not_dvd hxp).2 (not_dvd_succ_of_dvd_phi hxp hx5 hp8 hpx))
    hxB ((Nat.Prime.coprime_iff_not_dvd hxp).2 hxY) hpy
    (fun q hq hq2 => (Nat.Prime.coprime_iff_not_dvd hq).2 (not_dvd_phi_of_mod_three_eq_two hq hq2))
    (cx 3 Nat.prime_three (by omega)) (cx 5 (by norm_num) (by omega)) (cx 7 (by norm_num) hx7)
    (cx 11 (by norm_num) (by omega)) (cx 13 (by norm_num) hx13) ?_
  rw [e]
  ring

/-- Both terminal primes join `w`. -/
theorem caseXY2 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hp3 : p ≠ 3) (hp11 : p ≠ 11)
    (hx7 : x ≠ 7) (hy7 : y ≠ 7) (hx13 : x ≠ 13) (hy13 : y ≠ 13)
    (hxP : ¬ x ∣ p + 1) (hyP : ¬ y ∣ p + 1)
    (hxB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
      Nat.Coprime x (q ^ 2 + q + 1))
    (hyB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
      Nat.Coprime y (q ^ 2 + q + 1))
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hx1 : x ≠ 1 := hxp.one_lt.ne'
  have h3h : 3 ∣ h := three_dvd_h hp hp3 hB (Or.inr ⟨hxp, hx3⟩) hy3
    (by rw [if_neg hx1]; exact e)
  have cxy : ∀ r, r.Prime → x ≠ r → y ≠ r → Nat.Coprime (x * y) r := fun r hr hxr hyr =>
    Nat.Coprime.mul_left ((Nat.coprime_primes hxp hr).2 hxr) ((Nat.coprime_primes hy hr).2 hyr)
  have cop : ∀ n, ¬ x ∣ n → ¬ y ∣ n → Nat.Coprime (x * y) n := fun n h1 h2 =>
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hxp).2 h1)
      ((Nat.Prime.coprime_iff_not_dvd hy).2 h2)
  refine closeW2 (j := j) (wT := x * y) (vT := 1) (XT := (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (YT := 1) hh hshape hp hp8 hB hp3 hp11 h3h (Nat.mul_pos hxp.pos hy.pos) Nat.one_pos
    (by positivity)
    (by
      rw [mul_pow]
      exact Nat.mul_le_mul (le_trans (Nat.le_add_right _ x) (Nat.le_add_right _ 1))
        (le_trans (Nat.le_add_right _ y) (Nat.le_add_right _ 1)))
    (by norm_num) (cop _ hxP hyP)
    (fun q hq hpq hq1 => Nat.Coprime.mul_left (hxB q hq hpq hq1) (hyB q hq hpq hq1))
    (Nat.coprime_one_right _) (Nat.Prime.not_dvd_one hp) (fun q _ _ => Nat.coprime_one_right _)
    (cxy 3 Nat.prime_three (by omega) (by omega)) (cxy 5 (by norm_num) (by omega) (by omega))
    (cxy 7 (by norm_num) hx7 hy7) (cxy 11 (by norm_num) (by omega) (by omega))
    (cxy 13 (by norm_num) hx13 hy13) ?_
  rw [mul_one, mul_one, e]
  ring

/-- Both terminal primes join `w`, for `j ≠ 0` (then `11` joins `w` as well). -/
theorem caseXY3 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hp3 : p ≠ 3) (hj0 : j ≠ 0)
    (hx7 : x ≠ 7) (hy7 : y ≠ 7) (hx13 : x ≠ 13) (hy13 : y ≠ 13)
    (hxP : ¬ x ∣ p + 1) (hyP : ¬ y ∣ p + 1)
    (hxB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → q ∣ p + 1 →
      Nat.Coprime x (q ^ 2 + q + 1))
    (hyB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → q ∣ p + 1 →
      Nat.Coprime y (q ^ 2 + q + 1))
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hx1 : x ≠ 1 := hxp.one_lt.ne'
  have h3h : 3 ∣ h := three_dvd_h hp hp3 hB (Or.inr ⟨hxp, hx3⟩) hy3
    (by rw [if_neg hx1]; exact e)
  have cxy : ∀ r, r.Prime → x ≠ r → y ≠ r → Nat.Coprime (x * y) r := fun r hr hxr hyr =>
    Nat.Coprime.mul_left ((Nat.coprime_primes hxp hr).2 hxr) ((Nat.coprime_primes hy hr).2 hyr)
  have cop : ∀ n, ¬ x ∣ n → ¬ y ∣ n → Nat.Coprime (x * y) n := fun n h1 h2 =>
    Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hxp).2 h1)
      ((Nat.Prime.coprime_iff_not_dvd hy).2 h2)
  refine closeW3 (j := j) (wT := x * y) (vT := 1) (XT := (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (YT := 1) hh hshape hp hp8 hB hp3 h3h hj0 (Nat.mul_pos hxp.pos hy.pos) Nat.one_pos
    (by positivity)
    (by
      rw [mul_pow]
      exact Nat.mul_le_mul (le_trans (Nat.le_add_right _ x) (Nat.le_add_right _ 1))
        (le_trans (Nat.le_add_right _ y) (Nat.le_add_right _ 1)))
    (by norm_num) (cop _ hxP hyP)
    (fun q hq hpq hq1 => Nat.Coprime.mul_left (hxB q hq hpq hq1) (hyB q hq hpq hq1))
    (Nat.coprime_one_right _) (Nat.Prime.not_dvd_one hp) (fun q _ _ => Nat.coprime_one_right _)
    (cxy 3 Nat.prime_three (by omega) (by omega)) (cxy 5 (by norm_num) (by omega) (by omega))
    (cxy 7 (by norm_num) hx7 hy7) (cxy 13 (by norm_num) hx13 hy13) ?_
  rw [mul_one, mul_one, e]
  ring

-- ### Chains through p + 1 without a prime of h in Φ(x) Φ(y)

/-- A prime dividing `a (h²) = rad(h²)²` divides `h`. -/
lemma prime_dvd_h_of_dvd_a {r h : ℕ} (hr : r.Prime) (hd : r ∣ a (h ^ 2)) : r ∣ h := by
  have h1 : r ∣ rad (h ^ 2) := hr.dvd_of_dvd_pow hd
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 h1
  have hq' := (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hq)).1 hrq
  have h2 : r ∣ h ^ 2 := by
    rw [hq']
    exact Nat.dvd_of_mem_primeFactors hq
  exact hr.dvd_of_dvd_pow h2

/-- `t² + t + 1` is odd. -/
lemma two_not_dvd_phi (t : ℕ) : ¬ 2 ∣ t ^ 2 + t + 1 := by
  intro h
  have h2 : 2 ∣ t ^ 2 + t := by
    have e : t ^ 2 + t = t * (t + 1) := by ring
    rw [e]
    exact (Nat.even_mul_succ_self t).two_dvd
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h
  omega

/-- A prime `t` does not divide `t² + t + 1`. -/
lemma not_self_dvd_phi {t : ℕ} (ht : t.Prime) : ¬ t ∣ t ^ 2 + t + 1 := by
  intro h
  have h2 : t ∣ t ^ 2 + t := ⟨t + 1, by ring⟩
  exact ht.not_dvd_one ((Nat.dvd_add_right h2).mp h)

/-- If `Φ(t) ∣ Q R` with `t ≡ 1 (mod 3)`, and every prime dividing both `Φ(t)` and `Q` is `3`,
then `Φ(t) = 3 · (Φ(t) / 3)` and `Φ(t) / 3 ∣ R`. -/
lemma phi_part {t Q R : ℕ} (ht : t % 3 = 1) (hd : t ^ 2 + t + 1 ∣ Q * R)
    (hQ : ∀ r, r.Prime → r ∣ t ^ 2 + t + 1 → r ∣ Q → r = 3) :
    t ^ 2 + t + 1 = 3 * ((t ^ 2 + t + 1) / 3) ∧ (t ^ 2 + t + 1) / 3 ∣ R := by
  have h3 := three_dvd_phi ht
  have h9 := not_nine_dvd_phi ht
  have e : t ^ 2 + t + 1 = 3 * ((t ^ 2 + t + 1) / 3) := (Nat.mul_div_cancel' h3).symm
  refine ⟨e, ?_⟩
  have hcop : Nat.Coprime ((t ^ 2 + t + 1) / 3) Q := by
    apply Nat.coprime_of_dvd
    intro k hk hk1 hk2
    have hkF : k ∣ t ^ 2 + t + 1 := hk1.trans (Nat.div_dvd_of_dvd h3)
    have hk3 := hQ k hk hkF hk2
    subst hk3
    apply h9
    rw [e]
    calc (9 : ℕ) = 3 * 3 := by norm_num
      _ ∣ 3 * ((t ^ 2 + t + 1) / 3) := Nat.mul_dvd_mul_left 3 hk1
  exact hcop.dvd_of_dvd_mul_left ((Nat.div_dvd_of_dvd h3).trans hd)

/-- A prime dividing `2 ^ 2 = 4` is `2`. -/
lemma eq_two_of_dvd_four {r : ℕ} (hr : r.Prime) (h : r ∣ 4) : r = 2 :=
  (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by
    norm_num; exact h))

-- ### The congruences

/-- H1b: `27 p^a x^c = Φ(x)² + 3 Φ(x) + 9` and `x ∣ p + 1` are incompatible. -/
lemma h1b_arith {p x a c : ℕ} (hx : x.Prime) (hx3 : x % 3 = 1) (hp8 : p % 8 = 3)
    (hxp : x ∣ p + 1) (ha : a ≤ 2) (hc : c ≤ 2)
    (e : 27 * (p ^ a * x ^ c) = (x ^ 2 + x + 1) ^ 2 + 3 * (x ^ 2 + x + 1) + 9) : False := by
  have hx7 := ge7_of_prime_mod3 hx hx3
  have key : (x ^ 2 + x + 1) ^ 2 + 3 * (x ^ 2 + x + 1) + 9 =
      x * ((x + 1) * (x ^ 2 + x + 5)) + 13 := by ring
  rw [key] at e
  obtain ⟨t, ht⟩ := hxp
  -- `c ≥ 1`: `x ∣ 13`
  have case13 : 1 ≤ c → x = 13 := by
    intro hc1
    have h1 : x ∣ 27 * (p ^ a * x ^ c) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self x (by omega)) _) _
    rw [e] at h1
    have h13 : x ∣ 13 := (Nat.dvd_add_right (dvd_mul_right x _)).mp h1
    exact (Nat.prime_dvd_prime_iff_eq hx (by norm_num)).1 h13
  interval_cases c
  · simp only [pow_zero, mul_one] at e
    interval_cases a
    · simp only [pow_zero] at e
      nlinarith
    · -- `x ∣ 40`
      simp only [pow_one] at e
      have h2 : 27 * (x * t) = x * ((x + 1) * (x ^ 2 + x + 5)) + 40 := by
        rw [← ht]
        omega
      have h3 : x ∣ x * ((x + 1) * (x ^ 2 + x + 5)) + 40 := by
        rw [← h2]
        exact Dvd.dvd.mul_left (dvd_mul_right x t) 27
      have h40 : x ∣ 2 ^ 3 * 5 := by
        have := (Nat.dvd_add_right (dvd_mul_right x _)).mp h3
        norm_num
        exact this
      rcases (Nat.Prime.dvd_mul hx).1 h40 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 (hx.dvd_of_dvd_pow h)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hx (by norm_num)).1 h
        omega
    · -- `x ∣ 14`, so `x = 7` and `p² = 127`
      have h2 : 27 * (x * t) ^ 2 + 14 = x * ((x + 1) * (x ^ 2 + x + 5)) + 54 * (x * t) := by
        rw [← ht]
        ring_nf
        ring_nf at e
        omega
      have h3 : x ∣ 27 * (x * t) ^ 2 + 14 := by
        rw [h2]
        exact Nat.dvd_add (dvd_mul_right x _) (Dvd.dvd.mul_left (dvd_mul_right x t) 54)
      have h14 : x ∣ 2 * 7 := by
        have h4 : x ∣ 27 * (x * t) ^ 2 :=
          Dvd.dvd.mul_left (Dvd.dvd.pow (dvd_mul_right x t) (by norm_num)) 27
        have := (Nat.dvd_add_right h4).mp h3
        norm_num
        exact this
      rcases (Nat.Prime.dvd_mul hx).1 h14 with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).1 h
        omega
      · have hx7' := (Nat.prime_dvd_prime_iff_eq hx (by norm_num)).1 h
        subst hx7'
        norm_num at e
        have h5 : p < 12 := by nlinarith
        have h6 : 11 < p := by nlinarith
        omega
  · have hx13 := case13 (le_refl 1)
    subst hx13
    norm_num at e
    interval_cases a
    · norm_num at e
    · norm_num at e
      omega
    · have h5 : p < 10 := by nlinarith
      have h6 : 9 < p := by nlinarith
      omega
  · have hx13 := case13 (by norm_num)
    subst hx13
    norm_num at e
    interval_cases a
    · norm_num at e
    · norm_num at e
      omega
    · have h5 : p < 3 := by nlinarith
      have h6 : 2 < p := by nlinarith
      omega

/-- H2b: `Φ(y) = 3 x²`, `Φ(x) = 3 p^a y^β` and `y ∣ p + 1` are incompatible. -/
lemma h2b_arith {p x y a β : ℕ} (hy : y.Prime) (hy3 : y % 3 = 1) (hyp : y ∣ p + 1)
    (ha : a ≤ 2) (hβ : β ≤ 2)
    (ey : y ^ 2 + y + 1 = 3 * x ^ 2) (ex : x ^ 2 + x + 1 = 3 * (p ^ a * y ^ β)) : False := by
  have hy7 := ge7_of_prime_mod3 hy hy3
  obtain ⟨t, ht⟩ := hyp
  have ey' : (y : ℤ) ^ 2 + y + 1 = 3 * x ^ 2 := by exact_mod_cast ey
  have ht' : (p : ℤ) + 1 = y * t := by exact_mod_cast ht
  -- the prime `y` divides `13`, `166` or `22`
  have key : y ∣ 13 ∨ y ∣ 2 * 83 ∨ y ∣ 2 * 11 := by
    rcases Nat.eq_zero_or_pos β with hβ0 | hβ0
    · subst hβ0
      interval_cases a
      · exfalso
        simp only [pow_zero, mul_one] at ex
        nlinarith
      · right; left
        have ex' : (x : ℤ) ^ 2 + x + 1 = 3 * p := by
          have : x ^ 2 + x + 1 = 3 * p := by simpa using ex
          exact_mod_cast this
        have hu : (y : ℤ) * (9 * t - y - 1) = 3 * x + 13 := by
          linear_combination (-9) * ht' + (-3) * ex' + (-1) * ey'
        have h166 : (y : ℤ) * (3 * y + 3 - y * (9 * t - y - 1) ^ 2 + 26 * (9 * t - y - 1)) = 166 := by
          linear_combination 3 * ey' - (y * (9 * t - y - 1) + 3 * x - 13) * hu
        have hd : (y : ℤ) ∣ 166 := Dvd.intro _ h166
        have hd' : y ∣ 166 := by exact_mod_cast hd
        simpa using hd'
      · right; right
        have ex' : (x : ℤ) ^ 2 + x + 1 = 3 * p ^ 2 := by
          have : x ^ 2 + x + 1 = 3 * p ^ 2 := by simpa using ex
          exact_mod_cast this
        have hu : (y : ℤ) * (9 * y * t ^ 2 - 18 * t - y - 1) = 3 * x - 5 := by
          linear_combination (9 - 9 * y * t - 9 * p) * ht' + (-3) * ex' + (-1) * ey'
        have h22 : (y : ℤ) * (3 * y + 3 - 10 * (9 * y * t ^ 2 - 18 * t - y - 1) -
            y * (9 * y * t ^ 2 - 18 * t - y - 1) ^ 2) = 22 := by
          linear_combination 3 * ey' - (y * (9 * y * t ^ 2 - 18 * t - y - 1) + 3 * x + 5) * hu
        have hd : (y : ℤ) ∣ 22 := Dvd.intro _ h22
        have hd' : y ∣ 22 := by exact_mod_cast hd
        simpa using hd'
    · left
      obtain ⟨s, hs⟩ : y ∣ x ^ 2 + x + 1 := by
        rw [ex]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self y (by omega)) _) _
      have hs' : (x : ℤ) ^ 2 + x + 1 = y * s := by exact_mod_cast hs
      have hu : (y : ℤ) * (3 * s - y - 1) = 3 * x + 4 := by
        linear_combination (-3) * hs' + (-1) * ey'
      have h13 : (y : ℤ) * (3 * y + 3 + 8 * (3 * s - y - 1) - y * (3 * s - y - 1) ^ 2) = 13 := by
        linear_combination 3 * ey' - (3 * x + y * (3 * s - y - 1) - 4) * hu
      have hd : (y : ℤ) ∣ 13 := Dvd.intro _ h13
      exact_mod_cast hd
  rcases key with h | h | h
  · have hy13 := (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 h
    subst hy13
    have h5 : x < 8 := by nlinarith
    have h6 : 7 < x := by nlinarith
    omega
  · rcases (Nat.Prime.dvd_mul hy).1 h with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_two).1 h'
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 h'
      omega
  · rcases (Nat.Prime.dvd_mul hy).1 h with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_two).1 h'
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 h'
      omega

-- ### The factorizations from the equation

/-- H1b with no prime `r ≠ 3` of `h` dividing `Φ(x) Φ(y)` is impossible (`y ∣ Φ(x)` is not needed:
the factorization forces `Φ(x) = 3 y`). -/
theorem close_h1b {h p x y D XB : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpx : ¬ p ∣ x ^ 2 + x + 1) (hxp1 : x ∣ p + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * XB * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hx7 := ge7_of_prime_mod3 hxp hx3
  -- `Φ(x) = 3 y`
  have hdx : x ^ 2 + x + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * x ^ 2) * y ^ 2 :=
    ⟨(p + 1) * D * XB * (y ^ 2 + y + 1), by rw [show (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 *
      x ^ 2) * y ^ 2 = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQx : ∀ r, r.Prime → r ∣ x ^ 2 + x + 1 →
      r ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * x ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hx2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | hp2
        · rcases (Nat.Prime.dvd_mul hr).1 h3 with h4 | ha
          · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi x)
          · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
        · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hp2)
          exact absurd (this ▸ hrF) hpx
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 (hr.dvd_of_dvd_pow hx2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hxp)
  obtain ⟨ex, hFx⟩ := phi_part hx3 hdx hQx
  obtain ⟨i, hi, hiy⟩ := (Nat.dvd_prime_pow hy).1 hFx
  have hΦx : x ^ 2 + x + 1 = 3 * y := by
    interval_cases i
    · exfalso
      rw [hiy] at ex
      nlinarith
    · rw [hiy, pow_one] at ex
      exact ex
    · exfalso
      rw [hiy] at ex
      nlinarith
  -- `Φ(y) = 3 p^a x^c`
  have hdy : y ^ 2 + y + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) * (p ^ 2 * x ^ 2) :=
    ⟨(p + 1) * D * XB * (x ^ 2 + x + 1), by rw [show (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) *
      (p ^ 2 * x ^ 2) = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQy : ∀ r, r.Prime → r ∣ y ^ 2 + y + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hy2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi y)
        · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_right hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hy).1 (hr.dvd_of_dvd_pow hy2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hy)
  obtain ⟨ey, hFy⟩ := phi_part hy3 hdy hQy
  obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hFy
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow hxp).1 hd2
  have hΦy : y ^ 2 + y + 1 = 3 * (p ^ u * x ^ c) := by rw [hd]; exact ey
  apply h1b_arith hxp hx3 hp8 hxp1 hu hc
  calc 27 * (p ^ u * x ^ c) = 9 * (y ^ 2 + y + 1) := by rw [hΦy]; ring
    _ = (3 * y) ^ 2 + 3 * (3 * y) + 9 := by ring
    _ = (x ^ 2 + x + 1) ^ 2 + 3 * (x ^ 2 + x + 1) + 9 := by rw [hΦx]

/-- In H2 (`p ∤ Φ(y)`), if no prime `r ≠ 3` of `h` divides `Φ(y)`, then `Φ(y) = 3 x²`. -/
theorem phi_y_eq {h p x y D XB : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (hmy : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * XB * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : y ^ 2 + y + 1 = 3 * x ^ 2 := by
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hdy : y ^ 2 + y + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2) * x ^ 2 :=
    ⟨(p + 1) * D * XB * (x ^ 2 + x + 1), by rw [show (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 *
      y ^ 2) * x ^ 2 = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQ : ∀ r, r.Prime → r ∣ y ^ 2 + y + 1 →
      r ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hy2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | hp2
        · rcases (Nat.Prime.dvd_mul hr).1 h3 with h4 | ha
          · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi y)
          · exact hmy r hr (prime_dvd_h_of_dvd_a hr ha) hrF
        · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hp2)
          exact absurd (this ▸ hrF) hpy
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hy).1 (hr.dvd_of_dvd_pow hy2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hy)
  obtain ⟨ey, hF⟩ := phi_part hy3 hdy hQ
  obtain ⟨c, hc, hcx⟩ := (Nat.dvd_prime_pow hxp).1 hF
  rw [hcx] at ey
  interval_cases c
  · exfalso
    nlinarith
  · exfalso
    nlinarith
  · exact ey

/-- H2a: with `Φ(y) = 3 x²`, a factor `x` of some `Φ(q)` (`q ∈ B`) puts `x³` on the right. -/
theorem close_h2a {h p x y D : ℕ} {B : Finset ℕ}
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hxy : x < y) (hxpne : x ≠ p) (hp : p.Prime)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hΦy : y ^ 2 + y + 1 = 3 * x ^ 2) {q : ℕ} (hq : q ∈ B) (hxq : x ∣ q ^ 2 + q + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have h1 : x * x ^ 2 ∣ (q ^ 2 + q + 1) * (y ^ 2 + y + 1) :=
    Nat.mul_dvd_mul hxq ⟨3, by rw [hΦy]; ring⟩
  have h2 : (q ^ 2 + q + 1) * (y ^ 2 + y + 1) ∣
      (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2) * x ^ 2 := by
    rw [show (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2) * x ^ 2 =
      4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]
    have h3 : (q ^ 2 + q + 1) * (y ^ 2 + y + 1) ∣
        (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) :=
      Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem _ hq) _
    exact h3.trans ⟨(p + 1) * D * (x ^ 2 + x + 1), by ring⟩
  have h4 : x ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2 :=
    Nat.dvd_of_mul_dvd_mul_right (pow_pos hxp.pos 2) (h1.trans h2)
  have hx7 := ge7_of_prime_mod3 hxp hx3
  rcases (Nat.Prime.dvd_mul hxp).1 h4 with h5 | hy2
  · rcases (Nat.Prime.dvd_mul hxp).1 h5 with h6 | hb2
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | hp2
      · rcases (Nat.Prime.dvd_mul hxp).1 h7 with h8 | ha
        · have := eq_two_of_dvd_four hxp h8
          omega
        · have hxh := prime_dvd_h_of_dvd_a hxp ha
          have hc : Nat.Coprime h x :=
            Nat.Coprime.coprime_dvd_right (Dvd.dvd.mul_left (dvd_mul_right x y) _) hcop
          have := Nat.Coprime.eq_one_of_dvd hc.symm hxh
          omega
      · exact hxpne ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow hp2))
    · have hmem := prime_mem_of_dvd_prodB hB hxp (hxp.dvd_of_dvd_pow hb2)
      have := (hB x hmem).2.1
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow hy2)
    omega

/-- H2b with no prime `r ≠ 3` of `h` dividing `Φ(x) Φ(y)` is impossible. -/
theorem close_h2b {h p x y D XB : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1)
    (hΦy : y ^ 2 + y + 1 = 3 * x ^ 2) (hyp1 : y ∣ p + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * XB * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  have hdx : x ^ 2 + x + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y ^ 2) :=
    ⟨(p + 1) * D * XB * (y ^ 2 + y + 1), by rw [show (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) *
      (p ^ 2 * y ^ 2) = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQ : ∀ r, r.Prime → r ∣ x ^ 2 + x + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hx2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi x)
        · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 (hr.dvd_of_dvd_pow hx2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hxp)
  obtain ⟨ex, hF⟩ := phi_part hx3 hdx hQ
  obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hF
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow hy).1 hd2
  exact h2b_arith hy hy3 hyp1 hu hc hΦy (by rw [hd]; exact ex)

-- ### Terminal primes that supply each other

/-- Vieta jumping: `a² + b² + a + b + 1 = k a b` with `a, b > 0` forces `k = 5`. -/
theorem vieta_five : ∀ n a b k : ℕ, a + b ≤ n → 0 < a → 0 < b →
    a ^ 2 + b ^ 2 + a + b + 1 = k * a * b → k = 5 := by
  intro n
  induction n with
  | zero => intro a b k h ha hb _; omega
  | succ n ih =>
    have key : ∀ a b k : ℕ, a + b ≤ n + 1 → 0 < a → 0 < b → b ≤ a →
        a ^ 2 + b ^ 2 + a + b + 1 = k * a * b → k = 5 := by
      intro a b k hn ha hb hba e
      rcases eq_or_lt_of_le hba with hab | hab
      · -- `a = b`: then `b ∣ 1`
        rw [← hab] at e
        have h1 : b ∣ 1 := by
          have h2 : b ∣ b * (k * b) := dvd_mul_right b _
          have h3 : b * (k * b) = b * (2 * b + 2) + 1 := by
            calc b * (k * b) = k * b * b := by ring
              _ = b ^ 2 + b ^ 2 + b + b + 1 := e.symm
              _ = b * (2 * b + 2) + 1 := by ring
          rw [h3] at h2
          exact (Nat.dvd_add_right (dvd_mul_right b _)).1 h2
        have hb1 : b = 1 := Nat.dvd_one.1 h1
        subst hb1
        norm_num at e
        omega
      · -- `b < a`: jump to `(b, c)` with `a c = b² + b + 1`, `c < a`
        have hd : a ∣ b ^ 2 + b + 1 := by
          have h2 : a ∣ a * (k * b) := dvd_mul_right a _
          have h3 : a * (k * b) = a * (a + 1) + (b ^ 2 + b + 1) := by
            calc a * (k * b) = k * a * b := by ring
              _ = a ^ 2 + b ^ 2 + a + b + 1 := e.symm
              _ = a * (a + 1) + (b ^ 2 + b + 1) := by ring
          rw [h3] at h2
          exact (Nat.dvd_add_right (dvd_mul_right a _)).1 h2
        obtain ⟨c, hc⟩ := hd
        have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h, mul_zero] at hc
            omega
          · exact h
        have hca : c < a := by
          by_contra h0
          have h : a ≤ c := not_lt.mp h0
          have hab' : b + 1 ≤ a := Nat.lt_iff_add_one_le.mp hab
          have h1 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hab' hab'
          have h2 : a * a ≤ a * c := Nat.mul_le_mul_left a h
          nlinarith
        have hsum : a + c + 1 = k * b := by
          have h1 : a * (a + c + 1) = a * (k * b) := by
            calc a * (a + c + 1) = a ^ 2 + a + a * c := by ring
              _ = a ^ 2 + a + (b ^ 2 + b + 1) := by rw [hc]
              _ = a ^ 2 + b ^ 2 + a + b + 1 := by ring
              _ = k * a * b := e
              _ = a * (k * b) := by ring
          exact Nat.eq_of_mul_eq_mul_left ha h1
        have e' : b ^ 2 + c ^ 2 + b + c + 1 = k * b * c := by
          calc b ^ 2 + c ^ 2 + b + c + 1 = (b ^ 2 + b + 1) + c * c + c := by ring
            _ = a * c + c * c + c := by rw [hc]
            _ = c * (a + c + 1) := by ring
            _ = c * (k * b) := by rw [hsum]
            _ = k * b * c := by ring
        exact ih b c k (by omega) hb hc0 e'
    intro a b k hn ha hb e
    rcases le_total b a with hba | hab
    · exact key a b k hn ha hb hba e
    · refine key b a k (by omega) hb ha hab ?_
      calc b ^ 2 + a ^ 2 + b + a + 1 = a ^ 2 + b ^ 2 + a + b + 1 := by ring
        _ = k * a * b := e
        _ = k * b * a := by ring

/-- Two terminal primes that supply each other (`y ∣ Φ(x)`, `x ∣ Φ(y)`), with `x ∣ p + 1` and
`p ∣ Φ(y)`, are impossible: Vieta gives `Φ(x) = y t`, `Φ(y) = x z`, `t + y + 1 = 5 x`,
`z + x + 1 = 5 y`, so `z + 5 t + 6 = 24 x`, while `3 p ∣ z`, `0 < t ≤ x` and `4 x ∣ p + 1`. -/
theorem close_vieta {p x y : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hp3 : p ≠ 3)
    (hx : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hyx : y ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1) (hxp : x ∣ p + 1)
    (hpy : p ∣ y ^ 2 + y + 1) : False := by
  have hx0 := hx.pos
  have hy0 := hy.pos
  have hcop : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy.ne
  have hdx : x ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = x * (x + 1) + (y ^ 2 + y + 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_right x _) hxY
  have hdy : y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x + 1) + y * (y + 1) := by ring
    rw [h]
    exact dvd_add hyx (dvd_mul_right y _)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdx hdy
  have h5 : k = 5 := vieta_five (x + y) x y k le_rfl hx0 hy0 (by rw [hk]; ring)
  subst h5
  obtain ⟨z, hz⟩ := hxY
  obtain ⟨t, ht⟩ := hyx
  have e1 : z + x + 1 = 5 * y := by
    have h : x * (z + x + 1) = x * (5 * y) := by
      calc x * (z + x + 1) = x * z + x ^ 2 + x := by ring
        _ = (y ^ 2 + y + 1) + x ^ 2 + x := by rw [hz]
        _ = x ^ 2 + y ^ 2 + x + y + 1 := by ring
        _ = x * y * 5 := hk
        _ = x * (5 * y) := by ring
    exact Nat.eq_of_mul_eq_mul_left hx0 h
  have e2 : t + y + 1 = 5 * x := by
    have h : y * (t + y + 1) = y * (5 * x) := by
      calc y * (t + y + 1) = y * t + y ^ 2 + y := by ring
        _ = (x ^ 2 + x + 1) + y ^ 2 + y := by rw [ht]
        _ = x ^ 2 + y ^ 2 + x + y + 1 := by ring
        _ = x * y * 5 := hk
        _ = y * (5 * x) := by ring
    exact Nat.eq_of_mul_eq_mul_left hy0 h
  have hpx : p ≠ x := by
    intro h
    rw [h] at hxp
    have h1 : x ∣ 1 := (Nat.dvd_add_right (dvd_refl x)).1 hxp
    exact hx.one_lt.ne' (Nat.dvd_one.1 h1)
  have h3z : 3 ∣ z := by
    have h3 : 3 ∣ x * z := by
      rw [← hz]
      exact three_dvd_phi hy3
    exact Nat.Coprime.dvd_of_dvd_mul_left
      ((Nat.coprime_primes Nat.prime_three hx).2 (by omega)) h3
  have hpz : p ∣ z := by
    have h1 : p ∣ x * z := by
      rw [← hz]
      exact hpy
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hx).1 h) hpx
    · exact h
  have h3pz : 3 * p ∣ z := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)) h3z hpz
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · rw [h, mul_zero] at hz
      omega
    · exact h
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht
      omega
    · exact h
  have htx : t ≤ x := by
    by_contra h0
    have h : x < t := not_le.mp h0
    have h1 : (x + 1) * (x + 1) ≤ y * t :=
      Nat.mul_le_mul (Nat.lt_iff_add_one_le.mp hxy) (Nat.lt_iff_add_one_le.mp h)
    nlinarith
  have hz3p : 3 * p ≤ z := Nat.le_of_dvd hz0 h3pz
  have h4x : 4 * x ∣ p + 1 := by
    have hc4 : Nat.Coprime 4 x := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hx).2 (by omega))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc4 (Nat.dvd_of_mod_eq_zero (by omega)) hxp
  obtain ⟨m, hm⟩ := h4x
  obtain ⟨w, hw⟩ := h3pz
  rcases (show m = 0 ∨ m = 1 ∨ 2 ≤ m by omega) with rfl | rfl | hm2
  · omega
  · rcases (show w = 0 ∨ w = 1 ∨ 2 ≤ w by omega) with rfl | rfl | hw2
    · omega
    · omega
    · have h1 : 3 * p * 2 ≤ 3 * p * w := Nat.mul_le_mul_left _ hw2
      omega
  · have h1 : 4 * x * 2 ≤ 4 * x * m := Nat.mul_le_mul_left _ hm2
    omega

/-- In the second child (`p ∣ Φ(x)`), `y ∣ p + 1` leaves no room for `y ∣ Φ(x)`:
`3 p y ∣ Φ(x) < y²` while `p + 1 ≥ y`. -/
theorem close_h2b_size {p x y : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpx : p ∣ x ^ 2 + x + 1)
    (hyx : y ∣ x ^ 2 + x + 1) (hyp : y ∣ p + 1) : False := by
  have hpy : p ≠ y := by
    intro h
    rw [h] at hyp
    exact hy.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl y)).1 hyp))
  have h3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  have h3y : Nat.Coprime 3 y := (Nat.coprime_primes Nat.prime_three hy).2 (by omega)
  have hpyc : Nat.Coprime p y := (Nat.coprime_primes hp hy).2 hpy
  have h3pd : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd h3p (three_dvd_phi hx3) hpx
  have hd : 3 * p * y ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left h3y hpyc) h3pd hyx
  have hle : 3 * p * y ≤ x ^ 2 + x + 1 := Nat.le_of_dvd (by positivity) hd
  have hxy' : x + 1 ≤ y := Nat.lt_iff_add_one_le.mp hxy
  have h1 : (x + 1) * (x + 1) ≤ y * y := Nat.mul_le_mul hxy' hxy'
  have hyle : y ≤ p + 1 := Nat.le_of_dvd (by omega) hyp
  have h2 : y * y ≤ (p + 1) * y := Nat.mul_le_mul_right y hyle
  have h3 : 2 * y ≤ p * y := Nat.mul_le_mul_right y hp.two_le
  nlinarith

-- ### Φ(t) = 3 n² forces n ≡ 1 (mod 4)

/-- A product of two coprime naturals that is a square: the first factor is a square. -/
theorem sq_of_coprime_mul {a b c : ℕ} (hab : Nat.Coprime a b) (h : a * b = c ^ 2) :
    ∃ d, a = d ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hab) h

/-- Two naturals whose common divisors divide `2`, the second odd, are coprime. -/
theorem coprime_of_dvd_two {a b : ℕ} (h : ∀ g, g ∣ a → g ∣ b → g ∣ 2) (hb : b % 2 = 1) :
    Nat.Coprime a b := by
  have hg1 : Nat.gcd a b ∣ 2 := h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hg2 : ¬ 2 ∣ Nat.gcd a b := fun h2 => by
    have : 2 ∣ b := h2.trans (Nat.gcd_dvd_right a b)
    omega
  have hle : Nat.gcd a b ≤ 2 := Nat.le_of_dvd (by norm_num) hg1
  have hne : Nat.gcd a b ≠ 0 := fun h0 => by
    rw [h0] at hg1
    exact absurd (Nat.eq_zero_of_zero_dvd hg1) (by norm_num)
  unfold Nat.Coprime
  set g := Nat.gcd a b
  interval_cases g
  · exact absurd rfl hne
  · rfl
  · exact absurd (dvd_refl 2) hg2

/-- Lemma Q. -/
theorem lemmaQ {t n : ℕ} (e : t ^ 2 + t + 1 = 3 * n ^ 2) : n % 4 = 1 := by
  obtain ⟨s, hs⟩ : ∃ s, t = 3 * s + 1 := by
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h | h | h
    · exfalso
      obtain ⟨u, rfl⟩ : ∃ u, t = 3 * u := ⟨t / 3, by omega⟩
      have h1 : (3 * u) ^ 2 + 3 * u + 1 = 3 * (3 * u ^ 2 + u) + 1 := by ring
      omega
    · exact ⟨t / 3, by omega⟩
    · exfalso
      obtain ⟨u, rfl⟩ : ∃ u, t = 3 * u + 2 := ⟨t / 3, by omega⟩
      have h1 : (3 * u + 2) ^ 2 + (3 * u + 2) + 1 = 3 * (3 * u ^ 2 + 5 * u + 2) + 1 := by ring
      omega
  subst hs
  have hn2 : n ^ 2 = 3 * s ^ 2 + 3 * s + 1 := by
    have h1 : (3 * s + 1) ^ 2 + (3 * s + 1) + 1 = 3 * (3 * s ^ 2 + 3 * s + 1) := by ring
    omega
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · exfalso
    obtain ⟨u, rfl⟩ : ∃ u, n = 3 * u := ⟨n / 3, by omega⟩
    have h1 : (3 * u) ^ 2 = 3 * (3 * u ^ 2) := by ring
    omega
  · obtain ⟨u, rfl⟩ : ∃ u, n = 3 * u + 1 := ⟨n / 3, by omega⟩
    have key : (6 * u + 1) * (2 * u + 1) = (2 * s + 1) ^ 2 := by
      have h1 : (3 * u + 1) ^ 2 = 9 * u ^ 2 + 6 * u + 1 := by ring
      have h2 : (6 * u + 1) * (2 * u + 1) = 12 * u ^ 2 + 8 * u + 1 := by ring
      have h3 : (2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 := by ring
      omega
    have hcop : Nat.Coprime (6 * u + 1) (2 * u + 1) := by
      refine coprime_of_dvd_two (fun g ha hb => ?_) (by omega)
      have h1 : g ∣ (6 * u + 1) + 2 := by
        have : (6 * u + 1) + 2 = 3 * (2 * u + 1) := by ring
        rw [this]
        exact Dvd.dvd.mul_left hb 3
      exact (Nat.dvd_add_right ha).mp h1
    obtain ⟨d, hd⟩ := sq_of_coprime_mul hcop key
    have hdodd : d % 2 = 1 := by
      rcases (show d % 2 = 0 ∨ d % 2 = 1 by omega) with h0 | h0
      · obtain ⟨w, rfl⟩ : ∃ w, d = 2 * w := ⟨d / 2, by omega⟩
        have h1 : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
        omega
      · exact h0
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with hk | hk
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      have h1 : (2 * (2 * m) + 1) ^ 2 = 16 * m ^ 2 + 8 * m + 1 := by ring
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have h1 : (2 * (2 * m + 1) + 1) ^ 2 = 16 * m ^ 2 + 24 * m + 9 := by ring
      omega
  · exfalso
    obtain ⟨u, rfl⟩ : ∃ u, n = 3 * u + 2 := ⟨n / 3, by omega⟩
    have key : (6 * u + 5) * (2 * u + 1) = (2 * s + 1) ^ 2 := by
      have h1 : (3 * u + 2) ^ 2 = 9 * u ^ 2 + 12 * u + 4 := by ring
      have h2 : (6 * u + 5) * (2 * u + 1) = 12 * u ^ 2 + 16 * u + 5 := by ring
      have h3 : (2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 := by ring
      omega
    have hcop : Nat.Coprime (6 * u + 5) (2 * u + 1) := by
      refine coprime_of_dvd_two (fun g ha hb => ?_) (by omega)
      have h1 : g ∣ 3 * (2 * u + 1) := Dvd.dvd.mul_left hb 3
      have h2 : 6 * u + 5 = 3 * (2 * u + 1) + 2 := by ring
      rw [h2] at ha
      exact (Nat.dvd_add_right h1).mp ha
    obtain ⟨d, hd⟩ := sq_of_coprime_mul hcop key
    rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with h0 | h0 | h0
    · obtain ⟨w, rfl⟩ : ∃ w, d = 3 * w := ⟨d / 3, by omega⟩
      have h1 : (3 * w) ^ 2 = 9 * w ^ 2 := by ring
      omega
    · obtain ⟨w, rfl⟩ : ∃ w, d = 3 * w + 1 := ⟨d / 3, by omega⟩
      have h1 : (3 * w + 1) ^ 2 = 9 * w ^ 2 + 6 * w + 1 := by ring
      omega
    · obtain ⟨w, rfl⟩ : ∃ w, d = 3 * w + 2 := ⟨d / 3, by omega⟩
      have h1 : (3 * w + 2) ^ 2 = 9 * w ^ 2 + 12 * w + 4 := by ring
      omega

/-- `Φ(t) = 3 p²` is impossible for `p ≡ 3 (mod 8)`. -/
theorem phi_ne_three_sq {t p : ℕ} (hp8 : p % 8 = 3) : t ^ 2 + t + 1 ≠ 3 * p ^ 2 := fun e => by
  have := lemmaQ e
  omega

-- ### The decomposition when no prime r ≠ 3 of h divides Φ(x) Φ(y) Φ(q)

/-- `3 ∤ q² + q + 1` when `q ≡ 2 (mod 3)`. -/
lemma three_not_dvd_phi_of_two {q : ℕ} (hq : q % 3 = 2) : ¬ 3 ∣ q ^ 2 + q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have e : (3 * k + 2) ^ 2 + (3 * k + 2) + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by ring
  rw [e]
  omega

/-- A factor `Φ(q)` (`q ∈ B`, `p ∤ Φ(q)`) that no prime `r ≠ 3` of `h` divides is coprime to
`4 a(h²) p² b²`. -/
lemma phiq_dvd_of_dvd {h p q t : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hq : q ∈ B) (hpq : ¬ p ∣ q ^ 2 + q + 1)
    (hext : ∀ r, r.Prime → r ∣ h → r ∣ q ^ 2 + q + 1 → r = 3)
    (hd : q ^ 2 + q + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2) * t) :
    q ^ 2 + q + 1 ∣ t := by
  have hq3 := (hB q hq).2.1
  have hcop : Nat.Coprime (q ^ 2 + q + 1) (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2) := by
    apply Nat.coprime_of_dvd
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h2 | hb2
    · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | hp2
      · rcases (Nat.Prime.dvd_mul hr).1 h3 with h4 | ha
        · exact two_not_dvd_phi q (eq_two_of_dvd_four hr h4 ▸ hrF)
        · have h33 := hext r hr (prime_dvd_h_of_dvd_a hr ha) hrF
          rw [h33] at hrF
          exact three_not_dvd_phi_of_two hq3 hrF
      · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hp2)
        exact hpq (this ▸ hrF)
    · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
      exact not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1 hrF
  exact hcop.dvd_of_dvd_mul_left hd

/-- `Φ(q) ∣ y²` with `y` prime and `q ≥ 5` forces `Φ(q) = y`. -/
lemma phiq_eq_of_dvd_sq {q y : ℕ} (hy : y.Prime) (hq5 : 5 ≤ q) (hF : q ^ 2 + q + 1 ∣ y ^ 2) :
    q ^ 2 + q + 1 = y := by
  obtain ⟨i, hi, hiy⟩ := (Nat.dvd_prime_pow hy).1 hF
  interval_cases i
  · exfalso
    rw [pow_zero] at hiy
    nlinarith
  · rw [pow_one] at hiy
    exact hiy
  · exfalso
    rcases Nat.lt_or_ge q y with hlt | hge
    · have := Nat.mul_le_mul (Nat.lt_iff_add_one_le.mp hlt) (Nat.lt_iff_add_one_le.mp hlt)
      nlinarith
    · have := Nat.mul_le_mul hge hge
      nlinarith

/-- H1a with `x = 1`: if no prime `r ≠ 3` of `h` divides `Φ(y) Φ(q)`, then `Φ(q) = y`,
`Φ(y) = 3 p^u` (`u ≤ 2`), `u = 2` is Lemma Q and `u = 1` gives `q ∣ 6` modulo `q`. -/
theorem close_h1a1 {h p y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hy : y.Prime) (hy3 : y % 3 = 1)
    {q : ℕ} (hq : q ∈ B) (hpq : ¬ p ∣ q ^ 2 + q + 1) (hqp : q ∣ p + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (y ^ 2 + y + 1) * (q ^ 2 + q + 1) → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1)) : False := by
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hq5 := (hB q hq).2.2
  -- `Φ(y) = 3 p^u`
  have hdy : y ^ 2 + y + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) * p ^ 2 :=
    ⟨(p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)), by
      rw [show (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) * p ^ 2 =
        4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2 by ring, e]; ring⟩
  have hQy : ∀ r, r.Prime → r ∣ y ^ 2 + y + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hy2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi y)
        · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hy).1 (hr.dvd_of_dvd_pow hy2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hy)
  obtain ⟨ey, hFy⟩ := phi_part hy3 hdy hQy
  obtain ⟨u, hu, hpu⟩ := (Nat.dvd_prime_pow hp).1 hFy
  rw [hpu] at ey
  -- `Φ(q) = y`
  have hdq : q ^ 2 + q + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2) * y ^ 2 := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) _) _
  have hΦq : q ^ 2 + q + 1 = y := phiq_eq_of_dvd_sq hy hq5
    (phiq_dvd_of_dvd hp hB hq hpq (fun r hr hrh hrd => hm r hr hrh (dvd_mul_of_dvd_right hrd _))
      hdq)
  interval_cases u
  · rw [pow_zero] at ey
    nlinarith
  · rw [pow_one] at ey
    have h6 : q ∣ 6 := by
      have h1 : q ∣ 3 * (p + 1) := Dvd.dvd.mul_left hqp 3
      have h2 : 3 * (p + 1) = q * (q ^ 3 + 2 * q ^ 2 + 4 * q + 3) + 6 := by
        rw [show 3 * (p + 1) = 3 * p + 3 by ring, ← ey, ← hΦq]
        ring
      rw [h2] at h1
      exact (Nat.dvd_add_right (dvd_mul_right q _)).mp h1
    have hq6 : q ≤ 6 := Nat.le_of_dvd (by norm_num) h6
    have hqp' := (hB q hq).1
    interval_cases q
    · norm_num at h6
    · norm_num at hqp'
  · exact phi_ne_three_sq hp8 ey

/-- H2c: if no prime `r ≠ 3` of `h` divides `Φ(x) Φ(y) Φ(q)`, the branch is impossible. -/
theorem close_h2c {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hxpne : x ≠ p)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y))) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (hpx : p ∣ x ^ 2 + x + 1) {q : ℕ} (hq : q ∈ B) (hpq : ¬ p ∣ q ^ 2 + q + 1)
    (hqp : q ∣ p + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) * (q ^ 2 + q + 1) →
      r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    False := by
  have hx7 := ge7_of_prime_mod3 hxp hx3
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hq5 := (hB q hq).2.2
  have hqp' := (hB q hq).1
  have hp19 : 19 ≤ p := by
    have := hp.two_le
    omega
  have hmy : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 := fun r hr hrh hrd =>
    hm r hr hrh (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrd _) _)
  have hmxy : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3 :=
    fun r hr hrh hrd => hm r hr hrh (dvd_mul_of_dvd_left hrd _)
  have hmq : ∀ r, r.Prime → r ∣ h → r ∣ q ^ 2 + q + 1 → r = 3 := fun r hr hrh hrd =>
    hm r hr hrh (dvd_mul_of_dvd_right hrd _)
  have hΦy := phi_y_eq hp hB hxp hy hy3 hxy hpy hmy e
  -- `x ∤ Φ(q)`, then `Φ(q) = y`
  have hxq : ¬ x ∣ q ^ 2 + q + 1 := fun hxq =>
    close_h2a hB hxp hx3 hy hxy hxpne hp hcop hΦy hq hxq e
  have hdq : q ^ 2 + q + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2) * (x * y) ^ 2 := by
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq) _) _) _
  have hFq1 := phiq_dvd_of_dvd hp hB hq hpq hmq hdq
  have hcx : Nat.Coprime (q ^ 2 + q + 1) (x ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hxp).2 hxq))
  have hFq : q ^ 2 + q + 1 ∣ y ^ 2 := hcx.dvd_of_dvd_mul_left (by rw [← mul_pow]; exact hFq1)
  have hΦq : q ^ 2 + q + 1 = y := phiq_eq_of_dvd_sq hy hq5 hFq
  -- `Φ(x) = 3 p^u d` with `d ∣ y`
  have hyX : y ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := by
    rw [← hΦq]
    exact Finset.dvd_prod_of_mem _ hq
  obtain ⟨c0, hc0⟩ := hyX
  have hdx0 : y * (x ^ 2 + x + 1) ∣
      y * ((4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y)) := by
    refine ⟨(p + 1) * D * c0 * (y ^ 2 + y + 1), ?_⟩
    have e' := e
    rw [hc0] at e'
    calc y * ((4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y))
        = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      _ = (p + 1) * D * (y * c0) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e'
      _ = y * (x ^ 2 + x + 1) * ((p + 1) * D * c0 * (y ^ 2 + y + 1)) := by ring
  have hdx : x ^ 2 + x + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y) :=
    Nat.dvd_of_mul_dvd_mul_left hy.pos hdx0
  have hQx : ∀ r, r.Prime → r ∣ x ^ 2 + x + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hx2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi x)
        · exact hmxy r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 (hr.dvd_of_dvd_pow hx2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hxp)
  obtain ⟨ex, hF⟩ := phi_part hx3 hdx hQx
  obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hF
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
  have hd2' : d2 = 1 ∨ d2 = y := (Nat.dvd_prime hy).1 hd2
  have hΦx : x ^ 2 + x + 1 = 3 * (p ^ u * d2) := by rw [hd]; exact ex
  -- modulo `q`: `3 x² = 3 + q S`
  have h3x : 3 * x ^ 2 = q * (q ^ 3 + 2 * q ^ 2 + 4 * q + 3) + 3 := by
    rw [← hΦy, ← hΦq]
    ring
  have hq3 : Nat.Coprime q 3 := (Nat.coprime_primes hqp' Nat.prime_three).2 (by omega)
  have key72 : q ∣ x ^ 2 + x + 4 → False := by
    intro hq4
    have hq3x : q ∣ 3 * (x + 5) := by
      have k2 : 3 * (x ^ 2 + x + 4) + 3 = 3 * x ^ 2 + 3 * (x + 5) := by ring
      rw [h3x] at k2
      have k3 : 3 * (x ^ 2 + x + 4) = q * (q ^ 3 + 2 * q ^ 2 + 4 * q + 3) + 3 * (x + 5) := by
        omega
      have k4 : q ∣ q * (q ^ 3 + 2 * q ^ 2 + 4 * q + 3) + 3 * (x + 5) := by
        rw [← k3]
        exact Dvd.dvd.mul_left hq4 3
      exact (Nat.dvd_add_right (dvd_mul_right q _)).mp k4
    obtain ⟨V, hV⟩ := hq3.dvd_of_dvd_mul_left hq3x
    have k5 : 3 * x ^ 2 + 30 * (x + 5) = 3 * (x + 5) ^ 2 + 75 := by ring
    rw [hV, h3x] at k5
    have k6 : q * (q ^ 3 + 2 * q ^ 2 + 4 * q + 3) + 30 * (q * V) = 3 * (q * V) ^ 2 + 72 := by
      omega
    have h72 : q ∣ 72 := by
      have k7 : q ∣ 3 * (q * V) ^ 2 + 72 := by
        rw [← k6]
        exact dvd_add (dvd_mul_right q _) (Dvd.dvd.mul_left (dvd_mul_right q V) 30)
      exact (Nat.dvd_add_right
        (Dvd.dvd.mul_left (Dvd.dvd.pow (dvd_mul_right q V) two_ne_zero) 3)).mp k7
    have h72' : q ∣ 2 ^ 3 * 3 ^ 2 := by
      norm_num
      exact h72
    rcases (Nat.Prime.dvd_mul hqp').1 h72' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hqp' Nat.prime_two).1 (hqp'.dvd_of_dvd_pow h)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hqp' Nat.prime_three).1 (hqp'.dvd_of_dvd_pow h)
      omega
  interval_cases u
  · -- `u = 0` contradicts `p ∣ Φ(x)`
    rw [hΦx, pow_zero, one_mul] at hpx
    rcases (Nat.Prime.dvd_mul hp).1 hpx with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      omega
    · rcases hd2' with rfl | rfl
      · exact hp.one_lt.ne' (Nat.dvd_one.1 h)
      · exact hpq (by rw [hΦq]; exact h)
  · -- `u = 1`: `q ∣ x² + x + 4`
    apply key72
    rcases hd2' with rfl | rfl
    · have k : x ^ 2 + x + 4 = 3 * (p + 1) := by
        rw [show x ^ 2 + x + 4 = (x ^ 2 + x + 1) + 3 by ring, hΦx]
        ring
      rw [k]
      exact Dvd.dvd.mul_left hqp 3
    · have k : x ^ 2 + x + 4 + q * (3 * (q + 1)) = 3 * d2 * (p + 1) := by
        calc x ^ 2 + x + 4 + q * (3 * (q + 1)) = (x ^ 2 + x + 1) + 3 * (q ^ 2 + q + 1) := by
              ring
          _ = 3 * (p ^ 1 * d2) + 3 * d2 := by rw [hΦx, hΦq]
          _ = 3 * d2 * (p + 1) := by ring
      have k' : q ∣ x ^ 2 + x + 4 + q * (3 * (q + 1)) := by
        rw [k]
        exact dvd_mul_of_dvd_right hqp _
      exact (Nat.dvd_add_left (dvd_mul_right q _)).mp k'
  · -- `u = 2`: Lemma Q (`d = 1`) or size (`d = y`)
    rcases hd2' with rfl | rfl
    · exact phi_ne_three_sq hp8 (by rw [hΦx]; ring)
    · have hqle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqp
      have hyle : d2 ≤ p ^ 2 + 3 * p + 3 := by
        rw [← hΦq]
        nlinarith [Nat.mul_le_mul hqle hqle]
      have h1 : 3 * (x ^ 2 + x + 1) < (d2 + 2) ^ 2 := by nlinarith
      rw [hΦx] at h1
      have h3 : d2 * d2 ≤ d2 * (p ^ 2 + 3 * p + 3) := Nat.mul_le_mul_left d2 hyle
      have h4 : 19 * (p * d2) ≤ p * (p * d2) := Nat.mul_le_mul_right (p * d2) hp19
      have h5 : 19 * d2 ≤ p * d2 := Nat.mul_le_mul_right d2 hp19
      linarith

/-- H1c with `p ∤ Φ(x)`: if no prime `r ≠ 3` of `h` divides `Φ(x) Φ(y)`, then `Φ(x) = 3 y` and
`Φ(y) = 3 p` (`Φ(y) = 3 p²` is Lemma Q; `x ∣ Φ(y)` forces `x = 13`, `y = 61`, `p ∣ Φ(61)`). -/
theorem h1c_shape {h p x y D XB : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp3 : p ≠ 3) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpx : ¬ p ∣ x ^ 2 + x + 1) (hpy : p ∣ y ^ 2 + y + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * XB * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    x ^ 2 + x + 1 = 3 * y ∧ y ^ 2 + y + 1 = 3 * p := by
  have hx7 := ge7_of_prime_mod3 hxp hx3
  have hy7 := ge7_of_prime_mod3 hy hy3
  -- `Φ(x) = 3 y`
  have hdx : x ^ 2 + x + 1 ∣ (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * x ^ 2) * y ^ 2 :=
    ⟨(p + 1) * D * XB * (y ^ 2 + y + 1), by rw [show (4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 *
      x ^ 2) * y ^ 2 = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQx : ∀ r, r.Prime → r ∣ x ^ 2 + x + 1 →
      r ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * x ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hx2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | hp2
        · rcases (Nat.Prime.dvd_mul hr).1 h3 with h4 | ha
          · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi x)
          · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
        · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hp2)
          exact absurd (this ▸ hrF) hpx
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 (hr.dvd_of_dvd_pow hx2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hxp)
  obtain ⟨ex, hFx⟩ := phi_part hx3 hdx hQx
  obtain ⟨i, hi, hiy⟩ := (Nat.dvd_prime_pow hy).1 hFx
  have hΦx : x ^ 2 + x + 1 = 3 * y := by
    interval_cases i
    · exfalso
      rw [hiy] at ex
      nlinarith
    · rw [hiy, pow_one] at ex
      exact ex
    · exfalso
      rw [hiy] at ex
      nlinarith
  -- `Φ(y) = 3 p^u x^c`
  have hdy : y ^ 2 + y + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) * (p ^ 2 * x ^ 2) :=
    ⟨(p + 1) * D * XB * (x ^ 2 + x + 1), by rw [show (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2) *
      (p ^ 2 * x ^ 2) = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]; ring⟩
  have hQy : ∀ r, r.Prime → r ∣ y ^ 2 + y + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * y ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hy2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi y)
        · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_right hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hy).1 (hr.dvd_of_dvd_pow hy2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hy)
  obtain ⟨ey, hFy⟩ := phi_part hy3 hdy hQy
  obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hFy
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
  obtain ⟨c, hc, rfl⟩ := (Nat.dvd_prime_pow hxp).1 hd2
  have hΦy : y ^ 2 + y + 1 = 3 * (p ^ u * x ^ c) := by rw [hd]; exact ey
  rcases Nat.eq_zero_or_pos c with hc0 | hc0
  · rw [hc0, pow_zero, mul_one] at hΦy
    interval_cases u
    · rw [pow_zero] at hΦy
      nlinarith
    · exact ⟨hΦx, by rw [hΦy, pow_one]⟩
    · exact (phi_ne_three_sq hp8 hΦy).elim
  · exfalso
    have hxY : x ∣ y ^ 2 + y + 1 := by
      rw [hΦy]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_pow_self x hc0.ne') _) 3
    have h13 : x ∣ 13 := by
      have k : 9 * (y ^ 2 + y + 1) = x * (x ^ 3 + 2 * x ^ 2 + 6 * x + 5) + 13 := by
        have k1 : 9 * (y ^ 2 + y + 1) = (3 * y) ^ 2 + 3 * (3 * y) + 9 := by ring
        rw [k1, ← hΦx]
        ring
      have k2 : x ∣ x * (x ^ 3 + 2 * x ^ 2 + 6 * x + 5) + 13 := by
        rw [← k]
        exact Dvd.dvd.mul_left hxY 9
      exact (Nat.dvd_add_right (dvd_mul_right x _)).mp k2
    have hx13 : x = 13 := (Nat.prime_dvd_prime_iff_eq hxp (by norm_num)).1 h13
    rw [hx13] at hΦx
    norm_num at hΦx
    have hy61 : y = 61 := by omega
    rw [hy61] at hpy
    exact hp3 (p_of_dvd_phi61 hp hp8 hpy)

-- ### In the second child the smaller terminal prime divides Φ(y)

set_option maxHeartbeats 400000 in
/-- In the second child (`p ∣ Φ(x)`, `p ∤ Φ(y)`, `j` odd), the smaller terminal prime divides
`Φ(y)`. -/
theorem h2_x_dvd_phi_y {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : x ∣ y ^ 2 + y + 1 := by
  by_contra hxY
  have hx7 := ge7_of_prime_mod3 hxp hx3
  -- `Φ(y) = 3 R` with `R ∣ a(h²)`
  have hdy : y ^ 2 + y + 1 ∣ (4 * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) * a (h ^ 2) :=
    ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
      (x ^ 2 + x + 1), by
        rw [show (4 * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) * a (h ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 by ring, e]
        ring⟩
  have hQ : ∀ r, r.Prime → r ∣ y ^ 2 + y + 1 →
      r ∣ 4 * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hxy2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | hp2
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi y)
        · have := (Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow hp2)
          exact absurd (this ▸ hrF) hpy
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · rcases (Nat.Prime.dvd_mul hr).1 (hr.dvd_of_dvd_pow hxy2) with hx | hy'
      · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 hx
        exact absurd (this ▸ hrF) hxY
      · have := (Nat.prime_dvd_prime_iff_eq hr hy).1 hy'
        rw [this] at hrF
        exact absurd hrF (not_self_dvd_phi hy)
  obtain ⟨ey, hR⟩ := phi_part hy3 hdy hQ
  set R := (y ^ 2 + y + 1) / 3 with hRdef
  have h3R : ¬ 3 ∣ R := by
    intro h3
    apply not_nine_dvd_phi hy3
    rw [ey]
    calc (9 : ℕ) = 3 * 3 := by norm_num
      _ ∣ 3 * R := Nat.mul_dvd_mul_left 3 h3
  -- `σ(h²) ≥ a(h²) R`
  obtain ⟨k, m, -, -, -, hσ, ha, ham, hmσ, ha0⟩ := split_h hh hshape
  have hRm : R ∣ a (m ^ 2) := by
    rw [ha] at hR
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, one_mul] at hR
      exact hR
    · rw [h1] at hR
      have hc : Nat.Coprime R 9 := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
        exact Nat.Coprime.pow_right 2
          (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3R))
      exact hc.dvd_of_dvd_mul_left hR
    · rw [h1] at hR
      have hc : Nat.Coprime R 9 := by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
        exact Nat.Coprime.pow_right 2
          (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3R))
      exact hc.dvd_of_dvd_mul_left hR
  have hRle : R ≤ a (m ^ 2) := Nat.le_of_dvd ha0 hRm
  have hσm : a (m ^ 2) * R ≤ sigma 1 (m ^ 2) :=
    calc a (m ^ 2) * R ≤ m * m := Nat.mul_le_mul ham (le_trans hRle ham)
      _ = m ^ 2 := (sq m).symm
      _ ≤ sigma 1 (m ^ 2) := hmσ
  have hσ3 : a (3 ^ (2 * k)) ≤ sigma 1 (3 ^ (2 * k)) := by
    rcases k_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hAS : a (h ^ 2) * R ≤ sigma 1 (h ^ 2) := by
    rw [ha, hσ, mul_assoc]
    exact Nat.mul_le_mul hσ3 hσm
  -- `7 (p + 1) R < 4 p²`
  have hM : 7 ≤ 2 ^ (j + 2) - 1 := mersenne_seven_le (by omega)
  have hX : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := prodB_sq_le
  have hA0 : 0 < a (h ^ 2) := by
    rw [ha]
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> positivity
  have hb0 : 0 < (∏ q ∈ B, q) ^ 2 := pow_pos (prodB_pos hB) 2
  have hFx : x ^ 2 < x ^ 2 + x + 1 := by omega
  have hFy : y ^ 2 < y ^ 2 + y + 1 := by omega
  have hW0 : 0 < a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)) := by
    positivity
  have k1 : (7 * (p + 1) * R) *
        (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)))
      ≤ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    calc (7 * (p + 1) * R) *
          (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)))
        = (p + 1) * (7 * (a (h ^ 2) * R)) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 + x + 1) *
          (y ^ 2 + y + 1) := by ring
      _ ≤ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (x ^ 2 + x + 1) * (y ^ 2 + y + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hM hAS)) hX))
  have hxyF : (x * y) ^ 2 < (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    rw [mul_pow]
    exact Nat.mul_lt_mul'' hFx hFy
  have k3 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 <
      (4 * p ^ 2) * (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1))) := by
    have hpos : 0 < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 := by
      have := hp.pos
      positivity
    calc 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2
        < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :=
          mul_lt_mul_of_pos_left hxyF hpos
      _ = (4 * p ^ 2) * (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 *
          ((x ^ 2 + x + 1) * (y ^ 2 + y + 1))) := by ring
  rw [e] at k3
  have hineq : 7 * (p + 1) * R < 4 * p ^ 2 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt k1 k3)
  -- `3 p ≤ Φ(x) < Φ(y) = 3 R`
  have h3p : 3 * p ≤ x ^ 2 + x + 1 :=
    Nat.le_of_dvd (by positivity) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_three hp).2 (by omega)) (three_dvd_phi hx3) hpx)
  have hFxy : x ^ 2 + x + 1 < y ^ 2 + y + 1 := by
    have h1 := Nat.mul_lt_mul'' hxy hxy
    rw [← sq, ← sq] at h1
    omega
  have hpR : p + 1 ≤ R := by
    have h9 : 4 * p * (3 * p) < 4 * p * (3 * R) :=
      calc 4 * p * (3 * p) ≤ 4 * p * (x ^ 2 + x + 1) := Nat.mul_le_mul_left _ h3p
        _ < 4 * p * (y ^ 2 + y + 1) := mul_lt_mul_of_pos_left hFxy (by have := hp.pos; omega)
        _ = 4 * p * (3 * R) := by rw [← ey]
    have := Nat.lt_of_mul_lt_mul_left h9
    omega
  have h10 : 7 * (p + 1) * (p + 1) ≤ 7 * (p + 1) * R := Nat.mul_le_mul_left _ hpR
  have h11 : 7 * (p + 1) * (p + 1) = 4 * p ^ 2 + (3 * p ^ 2 + 14 * p + 7) := by ring
  omega

-- ### H2c without the condition on Φ(q), and the σ bound

set_option maxHeartbeats 400000 in
/-- H2c is impossible when no prime `r ≠ 3` of `h` divides `Φ(x) Φ(y)`. -/
theorem close_h2c_nomp {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) {q : ℕ} (hq : q ∈ B)
    (hpq : ¬ p ∣ q ^ 2 + q + 1) (hqp : q ∣ p + 1) (hyq : y ∣ q ^ 2 + q + 1)
    (hm : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    False := by
  have hx7 := ge7_of_prime_mod3 hxp hx3
  have hy7 := ge7_of_prime_mod3 hy hy3
  have hp19 : 19 ≤ p := by
    have := hp.two_le
    omega
  have hmy : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 := fun r hr hrh hrd =>
    hm r hr hrh (dvd_mul_of_dvd_right hrd _)
  have hΦy := phi_y_eq hp hB hxp hy hy3 hxy hpy hmy e
  have hx4 : x % 4 = 1 := lemmaQ hΦy
  -- `Φ(x) = 3 p^u d` with `d ∣ y`
  obtain ⟨c0, hc0⟩ : y ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := dvd_trans hyq (Finset.dvd_prod_of_mem _ hq)
  have hdx0 : y * (x ^ 2 + x + 1) ∣
      y * ((4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y)) := by
    refine ⟨(p + 1) * D * c0 * (y ^ 2 + y + 1), ?_⟩
    have e' := e
    rw [hc0] at e'
    calc y * ((4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y))
        = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      _ = (p + 1) * D * (y * c0) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e'
      _ = y * (x ^ 2 + x + 1) * ((p + 1) * D * c0 * (y ^ 2 + y + 1)) := by ring
  have hdx : x ^ 2 + x + 1 ∣ (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) * (p ^ 2 * y) :=
    Nat.dvd_of_mul_dvd_mul_left hy.pos hdx0
  have hQx : ∀ r, r.Prime → r ∣ x ^ 2 + x + 1 →
      r ∣ 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2 → r = 3 := by
    intro r hr hrF hrQ
    rcases (Nat.Prime.dvd_mul hr).1 hrQ with h1 | hx2
    · rcases (Nat.Prime.dvd_mul hr).1 h1 with h2 | hb2
      · rcases (Nat.Prime.dvd_mul hr).1 h2 with h4 | ha
        · exact absurd (eq_two_of_dvd_four hr h4 ▸ hrF) (two_not_dvd_phi x)
        · exact hm r hr (prime_dvd_h_of_dvd_a hr ha) (dvd_mul_of_dvd_left hrF _)
      · have hmem := prime_mem_of_dvd_prodB hB hr (hr.dvd_of_dvd_pow hb2)
        exact absurd hrF (not_dvd_phi_of_mod_three_eq_two hr (hB r hmem).2.1)
    · have := (Nat.prime_dvd_prime_iff_eq hr hxp).1 (hr.dvd_of_dvd_pow hx2)
      rw [this] at hrF
      exact absurd hrF (not_self_dvd_phi hxp)
  obtain ⟨ex, hF⟩ := phi_part hx3 hdx hQx
  obtain ⟨d1, d2, hd1, hd2, hd⟩ := Nat.dvd_mul.mp hF
  obtain ⟨u, hu, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd1
  have hd2' : d2 = 1 ∨ d2 = y := (Nat.dvd_prime hy).1 hd2
  have hΦx : x ^ 2 + x + 1 = 3 * (p ^ u * d2) := by rw [hd]; exact ex
  interval_cases u
  · -- `u = 0` contradicts `p ∣ Φ(x)`
    rw [hΦx, pow_zero, one_mul] at hpx
    rcases (Nat.Prime.dvd_mul hp).1 hpx with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
      omega
    · rcases hd2' with rfl | rfl
      · exact hp.one_lt.ne' (Nat.dvd_one.1 h)
      · exact hpq (dvd_trans h hyq)
  · rcases hd2' with rfl | rfl
    · -- `Φ(x) = 3 p ≡ 1 (mod 8)`, while `x ≡ 1 (mod 4)` gives `Φ(x) ≡ 3, 7 (mod 8)`
      rw [pow_one, mul_one] at hΦx
      obtain ⟨k, hk⟩ : ∃ k, x = 4 * k + 1 := ⟨x / 4, by omega⟩
      have e1 : x ^ 2 + x + 1 = 8 * (2 * k ^ 2 + k) + 4 * k + 3 := by
        rw [hk]
        ring
      omega
    · -- `Φ(x) = 3 p y`: `9 p y = y² + y + 3x + 4`, so `y ∣ 3x + 4`
      rw [pow_one] at hΦx
      have k1 : d2 ^ 2 + d2 + (3 * x + 4) = 9 * (p * d2) := by omega
      have hdiv : d2 ∣ 3 * x + 4 := by
        have h1 : d2 ∣ d2 ^ 2 + d2 + (3 * x + 4) := by
          rw [k1]
          exact Dvd.dvd.mul_left (dvd_mul_left d2 p) 9
        have h2 : d2 ∣ d2 ^ 2 + d2 := ⟨d2 + 1, by ring⟩
        exact (Nat.dvd_add_right h2).mp h1
      obtain ⟨k, hk⟩ := hdiv
      have hk4 : k < 4 := by
        by_contra hk4
        have := Nat.mul_le_mul_left d2 (not_lt.mp hk4)
        omega
      interval_cases k
      · omega
      · have hd : d2 = 3 * x + 4 := by omega
        rw [hd] at hΦy
        have e2 : (3 * x + 4) ^ 2 + (3 * x + 4) + 1 = 9 * x ^ 2 + 27 * x + 21 := by ring
        omega
      · have h2d : 2 * d2 = 3 * x + 4 := by omega
        have e2 : 4 * (d2 ^ 2 + d2 + 1) = (2 * d2) ^ 2 + 2 * (2 * d2) + 4 := by ring
        rw [hΦy, h2d] at e2
        have e3 : (3 * x + 4) ^ 2 + 2 * (3 * x + 4) + 4 = 9 * x ^ 2 + 30 * x + 28 := by ring
        omega
      · omega
  · -- `u = 2`: Lemma Q (`d = 1`) or size (`d = y`)
    rcases hd2' with rfl | rfl
    · exact phi_ne_three_sq hp8 (by rw [hΦx]; ring)
    · have hqle : q ≤ p + 1 := Nat.le_of_dvd (by omega) hqp
      have hyle : d2 ≤ p ^ 2 + 3 * p + 3 := by
        have h1 : d2 ≤ q ^ 2 + q + 1 := Nat.le_of_dvd (by positivity) hyq
        nlinarith [Nat.mul_le_mul hqle hqle]
      have h1 : 3 * (x ^ 2 + x + 1) < (d2 + 2) ^ 2 := by nlinarith
      rw [hΦx] at h1
      have h3 : d2 * d2 ≤ d2 * (p ^ 2 + 3 * p + 3) := Nat.mul_le_mul_left d2 hyle
      have h4 : 19 * (p * d2) ≤ p * (p * d2) := Nat.mul_le_mul_right (p * d2) hp19
      have h5 : 19 * d2 ≤ p * d2 := Nat.mul_le_mul_right d2 hp19
      linarith

set_option maxHeartbeats 400000 in
/-- The σ bound: in the second child every divisor `s` of `a(h²)` prime to 3 has
`7 (p + 1) s < 4 p²`. -/
theorem sigma_bound {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hj : j % 2 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    {s : ℕ} (hR : s ∣ a (h ^ 2)) (h3R : ¬ 3 ∣ s) : 7 * (p + 1) * s < 4 * p ^ 2 := by
  obtain ⟨k, m, -, -, -, hσ, ha, ham, hmσ, ha0⟩ := split_h hh hshape
  have hRm : s ∣ a (m ^ 2) := by
    rw [ha] at hR
    have hc : Nat.Coprime s 9 := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]
      exact Nat.Coprime.pow_right 2
        (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3R))
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1, one_mul] at hR
      exact hR
    · rw [h1] at hR
      exact hc.dvd_of_dvd_mul_left hR
    · rw [h1] at hR
      exact hc.dvd_of_dvd_mul_left hR
  have hRle : s ≤ a (m ^ 2) := Nat.le_of_dvd ha0 hRm
  have hσm : a (m ^ 2) * s ≤ sigma 1 (m ^ 2) :=
    calc a (m ^ 2) * s ≤ m * m := Nat.mul_le_mul ham (le_trans hRle ham)
      _ = m ^ 2 := (sq m).symm
      _ ≤ sigma 1 (m ^ 2) := hmσ
  have hσ3 : a (3 ^ (2 * k)) ≤ sigma 1 (3 ^ (2 * k)) := by
    rcases k_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hAS : a (h ^ 2) * s ≤ sigma 1 (h ^ 2) := by
    rw [ha, hσ, mul_assoc]
    exact Nat.mul_le_mul hσ3 hσm
  have hM : 7 ≤ 2 ^ (j + 2) - 1 := mersenne_seven_le (by omega)
  have hX : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := prodB_sq_le
  have hA0 : 0 < a (h ^ 2) := by
    rw [ha]
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> positivity
  have hb0 : 0 < (∏ q ∈ B, q) ^ 2 := pow_pos (prodB_pos hB) 2
  have hFx : x ^ 2 < x ^ 2 + x + 1 := by omega
  have hFy : y ^ 2 < y ^ 2 + y + 1 := by omega
  have k1 : (7 * (p + 1) * s) *
        (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)))
      ≤ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    calc (7 * (p + 1) * s) *
          (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)))
        = (p + 1) * (7 * (a (h ^ 2) * s)) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 + x + 1) *
          (y ^ 2 + y + 1) := by ring
      _ ≤ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (x ^ 2 + x + 1) * (y ^ 2 + y + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hM hAS)) hX))
  have hxyF : (x * y) ^ 2 < (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
    rw [mul_pow]
    exact Nat.mul_lt_mul'' hFx hFy
  have k3 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 <
      (4 * p ^ 2) * (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1))) := by
    have hpos : 0 < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 := by
      have := hp.pos
      positivity
    calc 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2
        < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :=
          mul_lt_mul_of_pos_left hxyF hpos
      _ = (4 * p ^ 2) * (a (h ^ 2) * (∏ q ∈ B, q) ^ 2 *
          ((x ^ 2 + x + 1) * (y ^ 2 + y + 1))) := by ring
  rw [e] at k3
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt k1 k3)

/-- A prime `r` of `h` has `r² ∣ a(h²)`. -/
lemma sq_dvd_a_of_dvd {r h : ℕ} (hr : r.Prime) (hrh : r ∣ h) (hh : h ≠ 0) :
    r ^ 2 ∣ a (h ^ 2) := by
  have hmem : r ∈ (h ^ 2).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hr, dvd_pow hrh two_ne_zero, pow_ne_zero 2 hh⟩
  have h1 : r ∣ rad (h ^ 2) := by
    unfold rad
    exact Finset.dvd_prod_of_mem (fun p => p) hmem
  exact show r ^ 2 ∣ rad (h ^ 2) ^ 2 from pow_dvd_pow_of_dvd h1 2

/-- In the second child every prime `r ≠ 3` of `h` has `7 (p + 1) r² < 4 p²`. -/
theorem witness_bound {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hj : j % 2 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    {r : ℕ} (hr : r.Prime) (hrh : r ∣ h) (hr3 : r ≠ 3) : 7 * (p + 1) * r ^ 2 < 4 * p ^ 2 :=
  sigma_bound hh hshape hp hj hB e (sq_dvd_a_of_dvd hr hrh hh.pos.ne') fun h3 =>
    hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1
      (Nat.prime_three.dvd_of_dvd_pow h3)).symm

-- ### `y ∣ p + 1` against `Φ(y) = 3x²`

/-- `Φ(y) = 3 x²` and `y ∣ p + 1` leave no room for a prime `p ≠ 3` dividing `Φ(x)`, whatever the
other prime factors of `Φ(x)` are. -/
theorem close_pell_yp1 {p x y : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hx3 : x % 3 = 1) (hx7 : 7 ≤ x)
    (hy3 : y % 3 = 1) (hΦy : y ^ 2 + y + 1 = 3 * x ^ 2) (hyp : y ∣ p + 1)
    (hpx : p ∣ x ^ 2 + x + 1) : False := by
  have h3 : 3 ∣ x ^ 2 + x + 1 := three_dvd_phi hx3
  have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 := hcop.mul_dvd_of_dvd_of_dvd h3 hpx
  obtain ⟨t, ht⟩ := hyp
  have hy1 : 1 ≤ y := by omega
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · rw [h0, mul_zero] at ht
      omega
    · exact h0
  -- `9 p R = y² + y + 3x + 4`
  have e1 : 9 * (p * R) = y ^ 2 + y + 3 * x + 4 := by
    have : 9 * (p * R) = 3 * (3 * p * R) := by ring
    rw [this, ← hR]
    omega
  -- `9 t y R = y² + y + 3x + 4 + 9R`
  have e2 : 9 * (t * y * R) = y ^ 2 + y + 3 * x + 4 + 9 * R := by
    have h' : (p + 1) * R = y * t * R := by rw [ht]
    have : 9 * (t * y * R) = 9 * (p * R) + 9 * R := by
      calc 9 * (t * y * R) = 9 * (y * t * R) := by ring
        _ = 9 * ((p + 1) * R) := by rw [h']
        _ = 9 * (p * R) + 9 * R := by ring
    rw [this, e1]
  -- `y ∣ 9R + 3x + 4`
  have hdvd : y ∣ 9 * R + 3 * x + 4 := by
    have h1 : y ∣ (y ^ 2 + y) + (9 * R + 3 * x + 4) :=
      ⟨9 * t * R, by
        have : (y ^ 2 + y) + (9 * R + 3 * x + 4) = y ^ 2 + y + 3 * x + 4 + 9 * R := by ring
        rw [this, ← e2]
        ring⟩
    have h2 : y ∣ y ^ 2 + y := ⟨y + 1, by ring⟩
    exact (Nat.dvd_add_right h2).mp h1
  obtain ⟨k, hk⟩ := hdvd
  -- `9 t R = y + 1 + k`
  have e3 : 9 * (t * R) = y + 1 + k := by
    have h4 : y * (9 * (t * R)) = y * (y + 1 + k) := by
      have : y * (9 * (t * R)) = 9 * (t * y * R) := by ring
      rw [this, e2]
      have : y * (y + 1 + k) = y ^ 2 + y + y * k := by ring
      rw [this, ← hk]
      ring
    exact Nat.eq_of_mul_eq_mul_left hy1 h4
  have hk3 : k % 3 = 1 := by
    have : 3 ∣ y + 1 + k := ⟨3 * (t * R), by rw [← e3]; ring⟩
    omega
  rcases (by omega : k = 1 ∨ 4 ≤ k) with rfl | hk4
  · -- `y = 9R + 3x + 4 ≥ 3x + 4`, so `y² > 3x²`
    have hy' : 3 * x + 4 ≤ y := by omega
    nlinarith [hy', hΦy]
  · -- `9R ≤ 9tR`, so `y k ≤ y + k + 3x + 5`, so `y ≤ x + 3`
    have hR9 : 9 * R ≤ 9 * (t * R) := by nlinarith [ht1, Nat.zero_le R]
    have hyk : y * k ≤ y + k + 3 * x + 5 := by omega
    have hyx : y ≤ x + 3 := by nlinarith [hyk, hk4, hy1]
    nlinarith [hΦy, hyx, hx7]

-- ### Chain 9: shape lemmas, the curve C1 and the second factor `p`

/-- A prime `s ≠ 2` that divides neither `h` nor `c` does not divide `4 a(h²) c`. -/
lemma not_dvd_four_a_mul {s h c : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hsh : ¬ s ∣ h)
    (hsc : ¬ s ∣ c) : ¬ s ∣ 4 * a (h ^ 2) * c := by
  intro hd
  rcases (Nat.Prime.dvd_mul hs).1 hd with h1 | h1
  · rcases (Nat.Prime.dvd_mul hs).1 h1 with h2 | h2
    · exact hs2 (eq_two_of_dvd_four hs h2)
    · exact hsh (prime_dvd_h_of_dvd_a hs h2)
  · exact hsc h1

/-- Such a prime has `s³ ∤ s² · 4 a(h²) c`. -/
lemma not_cube_dvd {s h c : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hsh : ¬ s ∣ h) (hsc : ¬ s ∣ c) :
    ¬ s ^ 3 ∣ s ^ 2 * (4 * a (h ^ 2) * c) := by
  intro hd
  have h1 : s ^ 2 * s ∣ s ^ 2 * (4 * a (h ^ 2) * c) := by
    have : s ^ 2 * s = s ^ 3 := by ring
    rw [this]
    exact hd
  exact not_dvd_four_a_mul hs hs2 hsh hsc (Nat.dvd_of_mul_dvd_mul_left (pow_pos hs.pos 2) h1)

/-- The prime factor shape of `Φ(x)` and `Φ(y)` in the second child. All hypotheses are explicit:
`p`, `x`, `y` are primes with `p ≡ x ≡ y ≡ 1 (mod 3)`, `x < y`, `p ∤ Φ(y)`, `p ∣ Φ(x)`, `x ∣ Φ(y)`,
`h` is prime to `b x y`, `p ∤ (h b x y)²` and the equation holds (for any `D`). -/
theorem h2_shape {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp31 : p % 3 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ u d c Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * (p ^ u * (y ^ d * Rx)) ∧
      y ^ 2 + y + 1 = 3 * (x ^ c * Ry) ∧ 1 ≤ u ∧ u ≤ 2 ∧ d ≤ 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧
      ¬ p ∣ Rx ∧ ¬ y ∣ Rx ∧ ¬ x ∣ Ry ∧ ¬ 3 ∣ Rx * Ry ∧ Rx * Ry ∣ a (h ^ 2) := by
  set b := ∏ q ∈ B, q with hb
  have hx2 : x ≠ 2 := by omega
  have hy2 : y ≠ 2 := by omega
  have hp2 : p ≠ 2 := by omega
  have hph : ¬ p ∣ h := fun hd => hnp (hd.trans ⟨h * (b * (x * y)) ^ 2, by ring⟩)
  have hcopy : ∀ s, s.Prime → s ∣ b * (x * y) → ¬ s ∣ h := fun s hs hsw hsh =>
    hs.ne_one ((Nat.coprime_self s).1 (Nat.Coprime.coprime_dvd_right hsw
      (Nat.Coprime.coprime_dvd_left hsh hcop)))
  have hxh : ¬ x ∣ h := hcopy x hxp (Dvd.dvd.mul_left (dvd_mul_right x y) b)
  have hyh : ¬ y ∣ h := hcopy y hy (Dvd.dvd.mul_left (dvd_mul_left y x) b)
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hpy' : p ≠ y := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_left y x) _) _) two_ne_zero)
  have hxb : ¬ x ∣ b := not_dvd_prodB hB hxp (by omega)
  have hyb : ¬ y ∣ b := not_dvd_prodB hB hy (by omega)
  have hpb : ¬ p ∣ b := not_dvd_prodB hB hp (by omega)
  have hdiv : (x ^ 2 + x + 1) * (y ^ 2 + y + 1) ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    ⟨(p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)), by rw [e]; ring⟩
  have hFxd : x ^ 2 + x + 1 ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    (dvd_mul_right _ _).trans hdiv
  have hFyd : y ^ 2 + y + 1 ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    (dvd_mul_left _ _).trans hdiv
  -- the decompositions
  obtain ⟨Fx, hFx⟩ := three_dvd_phi hx3
  obtain ⟨Fy, hFy⟩ := three_dvd_phi hy3
  have hFx0 : Fx ≠ 0 := by rintro rfl; omega
  have hFy0 : Fy ≠ 0 := by rintro rfl; omega
  obtain ⟨u, Gx, hGx, hFxG⟩ := Nat.exists_eq_pow_mul_and_not_dvd hFx0 p hp.ne_one
  have hGx0 : Gx ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hFxG
    exact hFx0 hFxG
  obtain ⟨d, Rx, hRx, hGxR⟩ := Nat.exists_eq_pow_mul_and_not_dvd hGx0 y hy.ne_one
  obtain ⟨c, Ry, hRy, hFyR⟩ := Nat.exists_eq_pow_mul_and_not_dvd hFy0 x hxp.ne_one
  have ex : x ^ 2 + x + 1 = 3 * (p ^ u * (y ^ d * Rx)) := by rw [hFx, hFxG, hGxR]
  have ey : y ^ 2 + y + 1 = 3 * (x ^ c * Ry) := by rw [hFy, hFyR]
  have hpRx : ¬ p ∣ Rx := fun hd => hGx (by rw [hGxR]; exact Dvd.dvd.mul_left hd _)
  have hRxF : Rx ∣ x ^ 2 + x + 1 := ⟨3 * (p ^ u * y ^ d), by rw [ex]; ring⟩
  have hRyF : Ry ∣ y ^ 2 + y + 1 := ⟨3 * x ^ c, by rw [ey]; ring⟩
  -- the exponents
  have hu2 : u ≤ 2 := by
    by_contra hu
    have h3 : p ^ 3 ∣ x ^ 2 + x + 1 := by
      rw [ex]
      exact Dvd.dvd.mul_left ((pow_dvd_pow p (by omega)).mul_right _) 3
    have h4 := h3.trans hFxd
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      p ^ 2 * (4 * a (h ^ 2) * (b ^ 2 * (x * y) ^ 2)) by ring] at h4
    refine not_cube_dvd hp hp2 hph ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h6 | h6
    · exact hpb (hp.dvd_of_dvd_pow h6)
    · rcases (Nat.Prime.dvd_mul hp).1 (hp.dvd_of_dvd_pow h6) with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hp hxp).1 h7)
      · exact hpy' ((Nat.prime_dvd_prime_iff_eq hp hy).1 h7)
  have hd2 : d ≤ 2 := by
    by_contra hd'
    have h3 : y ^ 3 ∣ x ^ 2 + x + 1 := by
      rw [ex]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((pow_dvd_pow y (by omega)).mul_right _) _) 3
    have h4 := h3.trans hFxd
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      y ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * b ^ 2 * x ^ 2)) by ring] at h4
    refine not_cube_dvd hy hy2 hyh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hy).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hy).1 h6 with h7 | h7
      · exact hpy' ((Nat.prime_dvd_prime_iff_eq hy hp).1 (hy.dvd_of_dvd_pow h7)).symm
      · exact hyb (hy.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hy hxp).1 (hy.dvd_of_dvd_pow h6)
      omega
  have hc2 : c ≤ 2 := by
    by_contra hc'
    have h3 : x ^ 3 ∣ y ^ 2 + y + 1 := by
      rw [ey]
      exact Dvd.dvd.mul_left ((pow_dvd_pow x (by omega)).mul_right _) 3
    have h4 := h3.trans hFyd
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * b ^ 2 * y ^ 2)) by ring] at h4
    refine not_cube_dvd hxp hx2 hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact hxb (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at ex
      rw [ex] at hpx
      rcases (Nat.Prime.dvd_mul hp).1 hpx with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1
        omega
      · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · exact hpy' ((Nat.prime_dvd_prime_iff_eq hp hy).1 (hp.dvd_of_dvd_pow h2))
        · exact hpRx h2
    · exact h0
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at ey
      rw [ey] at hxY
      rcases (Nat.Prime.dvd_mul hxp).1 hxY with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq hxp Nat.prime_three).1 h1
        omega
      · exact hRy h1
    · exact h0
  have h3R : ¬ 3 ∣ Rx * Ry := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · apply not_nine_dvd_phi hx3
      rw [ex, show (9 : ℕ) = 3 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 3 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h1 _) _)
    · apply not_nine_dvd_phi hy3
      rw [ey, show (9 : ℕ) = 3 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 3 (Dvd.dvd.mul_left h1 _)
  have hRR : Rx * Ry ∣ a (h ^ 2) := by
    have h1 := (Nat.mul_dvd_mul hRxF hRyF).trans hdiv
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      a (h ^ 2) * (4 * p ^ 2 * b ^ 2 * (x * y) ^ 2) by ring] at h1
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    apply Nat.coprime_of_dvd
    intro k hk hk1 hk2
    have hkF : k ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := hk1.trans (Nat.mul_dvd_mul hRxF hRyF)
    rcases (Nat.Prime.dvd_mul hk).1 hk2 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hk).1 h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hk).1 h3 with h4 | h4
        · have hk2' := eq_two_of_dvd_four hk h4
          subst hk2'
          rcases (Nat.Prime.dvd_mul hk).1 hkF with h5 | h5
          · exact two_not_dvd_phi x h5
          · exact two_not_dvd_phi y h5
        · have hkp := (Nat.prime_dvd_prime_iff_eq hk hp).1 (hk.dvd_of_dvd_pow h4)
          subst hkp
          rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
          · exact hpRx h5
          · exact hpy (h5.trans hRyF)
      · have hkB := prime_mem_of_dvd_prodB hB hk (hk.dvd_of_dvd_pow h3)
        have hk32 := (hB k hkB).2.1
        rcases (Nat.Prime.dvd_mul hk).1 hkF with h5 | h5
        · exact not_dvd_phi_of_mod_three_eq_two hk hk32 h5
        · exact not_dvd_phi_of_mod_three_eq_two hk hk32 h5
    · rcases (Nat.Prime.dvd_mul hk).1 (hk.dvd_of_dvd_pow h2) with h3 | h3
      · have hkx := (Nat.prime_dvd_prime_iff_eq hk hxp).1 h3
        subst hkx
        rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
        · exact not_self_dvd_phi hk (h5.trans hRxF)
        · exact hRy h5
      · have hky := (Nat.prime_dvd_prime_iff_eq hk hy).1 h3
        subst hky
        rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
        · exact hRx h5
        · exact not_self_dvd_phi hk (h5.trans hRyF)
  exact ⟨u, d, c, Rx, Ry, ex, ey, hu1, hu2, hd2, hc1, hc2, hpRx, hRx, hRy, h3R, hRR⟩

/-- P3: when `y ∣ p + 1` and `y ∤ Φ(x)`, `Φ(x) = 3 p R_x`, `Φ(y) = 3 x^c R_y` and `4y ≤ p + 1`. -/
theorem h2b_shape {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hyp : y ∣ p + 1) (hyx : ¬ y ∣ x ^ 2 + x + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ c Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * (p * Rx) ∧ y ^ 2 + y + 1 = 3 * (x ^ c * Ry) ∧
      1 ≤ c ∧ c ≤ 2 ∧ ¬ p ∣ Rx ∧ ¬ y ∣ Rx ∧ ¬ x ∣ Ry ∧ ¬ 3 ∣ Rx * Ry ∧ Rx * Ry ∣ a (h ^ 2) ∧
      4 * y ≤ p + 1 := by
  obtain ⟨u, d, c, Rx, Ry, ex, ey, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3R, hRR⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hd0 : d = 0 := by
    by_contra hd0
    apply hyx
    rw [ex]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((dvd_pow_self y hd0).mul_right _) _) 3
  subst hd0
  have hy4 : 4 * y ≤ p + 1 := by
    obtain ⟨t, ht⟩ := hyp
    have hyodd : y % 2 = 1 := hy.eq_two_or_odd.resolve_left (by omega)
    have ht4 : 4 ≤ t := by
      by_contra ht4
      interval_cases t <;> omega
    calc 4 * y ≤ y * t := by nlinarith
      _ = p + 1 := ht.symm
  have hRx0 : 0 < Rx := by
    rcases Nat.eq_zero_or_pos Rx with h0 | h0
    · rw [h0, mul_zero, mul_zero, mul_zero] at ex
      omega
    · exact h0
  have hu : u = 1 := by
    by_contra hu
    have hu' : u = 2 := by omega
    rw [hu', pow_zero, one_mul] at ex
    have h1 : 3 * p ^ 2 ≤ x ^ 2 + x + 1 := by rw [ex]; nlinarith [hRx0]
    have h2 : x ^ 2 + x + 1 < y ^ 2 + y + 1 := by nlinarith [hxy]
    nlinarith [hy4, h1, h2, hp.two_le]
  subst hu
  exact ⟨c, Rx, Ry, by rw [ex]; ring, ey, hc1, hc2, hpRx, hyRx, hxRy, h3R, hRR, hy4⟩

/-- P1: when `x ∣ Φ(q)` for some `q ∈ B`: `Φ(x) = 3 p R_x`, `Φ(y) = 3 x R_y`, `R_y > 1`,
`7 (p + 1) R_x R_y < 4 p²` and `7 y < 12 p`. -/
theorem h2a_shape {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2) {q : ℕ} (hq : q ∈ B)
    (hxq : x ∣ q ^ 2 + q + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * (p * Rx) ∧ y ^ 2 + y + 1 = 3 * (x * Ry) ∧ ¬ p ∣ Rx ∧
      ¬ y ∣ Rx ∧ ¬ x ∣ Ry ∧ 1 < Ry ∧ ¬ 3 ∣ Rx * Ry ∧ Rx * Ry ∣ a (h ^ 2) ∧
      7 * (p + 1) * (Rx * Ry) < 4 * p ^ 2 ∧ 7 * y < 12 * p := by
  obtain ⟨u, d, c, Rx, Ry, ex, ey, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3R, hRR⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hbd := sigma_bound hh hshape hp hj hB e hRR h3R
  have hy7 := ge7_of_prime_mod3 hy hy3
  -- `c = 1`: otherwise `x³ ∣ X_B Φ(y)`
  have hc : c = 1 := by
    by_contra hc
    have hc' : c = 2 := by omega
    rw [hc'] at ey
    have hxX : x ∣ ∏ q ∈ B, (q ^ 2 + q + 1) :=
      hxq.trans (Finset.dvd_prod_of_mem (fun q => q ^ 2 + q + 1) hq)
    have h3 : x ^ 3 ∣ (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) := by
      have : x ^ 3 = x * x ^ 2 := by ring
      rw [this, ey]
      exact Nat.mul_dvd_mul hxX (Dvd.dvd.mul_left (dvd_mul_right _ _) 3)
    have h4 : x ^ 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 :=
      h3.trans ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (x ^ 2 + x + 1), by
        rw [e]; ring⟩
    rw [show 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2)) by ring] at h4
    have hxh : ¬ x ∣ h := fun hd => hxp.ne_one ((Nat.coprime_self x).1
      (Nat.Coprime.coprime_dvd_right (Dvd.dvd.mul_left (dvd_mul_right x y) _)
        (Nat.Coprime.coprime_dvd_left hd hcop)))
    have hpx' : p ≠ x := fun h' => hnp (by
      rw [h']
      exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _)
        two_ne_zero)
    refine not_cube_dvd hxp (by omega) hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact not_dvd_prodB hB hxp (by omega) (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  subst hc
  clear e
  have ey1 : y ^ 2 + y + 1 = 3 * (x * Ry) := by rw [ey, pow_one]
  have hRx0 : 0 < Rx := by
    rcases Nat.eq_zero_or_pos Rx with h0 | h0
    · rw [h0, mul_zero, mul_zero, mul_zero] at ex
      omega
    · exact h0
  have hRy1 : 1 < Ry := by
    by_contra hR
    have h1 : y ^ 2 + y + 1 ≤ 3 * x := by rw [ey1]; nlinarith
    nlinarith [hxy]
  have s1 : 7 * (p + 1) * Ry ≤ 7 * (p + 1) * (Rx * Ry) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Ry hRx0)
  have hRyp : 7 * Ry < 4 * p := by
    by_contra hc
    push_neg at hc
    have h1 := Nat.mul_le_mul_left p hc
    nlinarith [s1, hbd]
  have hy12 : 7 * y < 12 * p := by
    have s3 : 7 * (y ^ 2 + y + 1) < 12 * p * x := by
      rw [ey1]
      calc 7 * (3 * (x * Ry)) = (3 * x) * (7 * Ry) := by ring
        _ < (3 * x) * (4 * p) := Nat.mul_lt_mul_of_pos_left hRyp (by have := hxp.pos; omega)
        _ = 12 * p * x := by ring
    by_contra hc
    push_neg at hc
    have h1 := Nat.mul_le_mul_right y hc
    have h2 : 12 * p * x < 12 * p * y :=
      Nat.mul_lt_mul_of_pos_left hxy (by have := hp.pos; omega)
    linarith [s3, h1, h2]
  have hd0 : d = 0 := by
    by_contra hd0
    have s4 : 3 * (p * y) ≤ x ^ 2 + x + 1 := by
      rw [ex]
      have h1 : p ≤ p ^ u := Nat.le_self_pow (by omega) p
      have h2 : y ≤ y ^ d := Nat.le_self_pow hd0 y
      have h3 : p * y ≤ p ^ u * (y ^ d * Rx) :=
        calc p * y ≤ p ^ u * y ^ d := Nat.mul_le_mul h1 h2
          _ ≤ p ^ u * (y ^ d * Rx) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hRx0)
      exact Nat.mul_le_mul_left 3 h3
    have s5 : x ^ 2 + x + 1 < 3 * (x * Ry) := by rw [← ey1]; nlinarith [hxy]
    have s6 : p * y < x * Ry := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt s4 s5)
    have s7 : 7 * (x * Ry) < 4 * p * x := by nlinarith [hRyp, hxp.pos]
    have h2 : p * x < p * y := mul_lt_mul_of_pos_left hxy hp.pos
    nlinarith [s6, s7, h2]
  have hu : u = 1 := by
    by_contra hu
    have hu' : u = 2 := by omega
    rw [hu', hd0, pow_zero, one_mul] at ex
    have hΦlt : x ^ 2 + x + 1 < y ^ 2 + y + 1 := by
      have := Nat.pow_lt_pow_left hxy (n := 2) (by norm_num)
      omega
    have s4 : 3 * p ^ 2 ≤ x ^ 2 + x + 1 := by
      rw [ex]
      exact Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_right _ hRx0)
    have s5 : x ^ 2 + x + 1 < 3 * (x * Ry) := by rw [← ey1]; exact hΦlt
    have s6 : p ^ 2 < x * Ry := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt s4 s5)
    have s7 : 7 * (x * Ry) < 4 * p * x :=
      calc 7 * (x * Ry) = x * (7 * Ry) := by ring
        _ < x * (4 * p) := Nat.mul_lt_mul_of_pos_left hRyp hxp.pos
        _ = 4 * p * x := by ring
    have s8 : 7 * p < 4 * x := by
      have h7 : 7 * p ^ 2 < 7 * (x * Ry) := by omega
      have h8 : p * (7 * p) < p * (4 * x) :=
        calc p * (7 * p) = 7 * p ^ 2 := by ring
          _ < 7 * (x * Ry) := h7
          _ < 4 * p * x := s7
          _ = p * (4 * x) := by ring
      exact Nat.lt_of_mul_lt_mul_left h8
    omega
  refine ⟨Rx, Ry, by rw [ex, hu, hd0]; ring, ey1, hpRx, hyRx, hxRy, hRy1, h3R, hRR, hbd, hy12⟩

theorem two_shape {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp31 : p % 3 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ u v d c Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * (p ^ u * (y ^ d * Rx)) ∧
      y ^ 2 + y + 1 = 3 * (p ^ v * (x ^ c * Ry)) ∧ u + v ≤ 2 ∧ d ≤ 2 ∧ c ≤ 2 ∧
      ¬ p ∣ Rx ∧ ¬ p ∣ Ry ∧ ¬ y ∣ Rx ∧ ¬ x ∣ Ry ∧ ¬ 3 ∣ Rx * Ry ∧ Rx * Ry ∣ a (h ^ 2) := by
  set b := ∏ q ∈ B, q with hb
  have hx2 : x ≠ 2 := by omega
  have hy2 : y ≠ 2 := by omega
  have hp2 : p ≠ 2 := by omega
  have hph : ¬ p ∣ h := fun hd => hnp (hd.trans ⟨h * (b * (x * y)) ^ 2, by ring⟩)
  have hcopy : ∀ s, s.Prime → s ∣ b * (x * y) → ¬ s ∣ h := fun s hs hsw hsh =>
    hs.ne_one ((Nat.coprime_self s).1 (Nat.Coprime.coprime_dvd_right hsw
      (Nat.Coprime.coprime_dvd_left hsh hcop)))
  have hxh : ¬ x ∣ h := hcopy x hxp (Dvd.dvd.mul_left (dvd_mul_right x y) b)
  have hyh : ¬ y ∣ h := hcopy y hy (Dvd.dvd.mul_left (dvd_mul_left y x) b)
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hpy' : p ≠ y := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_left y x) _) _) two_ne_zero)
  have hxb : ¬ x ∣ b := not_dvd_prodB hB hxp (by omega)
  have hyb : ¬ y ∣ b := not_dvd_prodB hB hy (by omega)
  have hpb : ¬ p ∣ b := not_dvd_prodB hB hp (by omega)
  have hdiv : (x ^ 2 + x + 1) * (y ^ 2 + y + 1) ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    ⟨(p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)), by rw [e]; ring⟩
  have hFxd : x ^ 2 + x + 1 ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    (dvd_mul_right _ _).trans hdiv
  have hFyd : y ^ 2 + y + 1 ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 :=
    (dvd_mul_left _ _).trans hdiv
  -- the decompositions
  obtain ⟨Fx, hFx⟩ := three_dvd_phi hx3
  obtain ⟨Fy, hFy⟩ := three_dvd_phi hy3
  have hFx0 : Fx ≠ 0 := by rintro rfl; omega
  have hFy0 : Fy ≠ 0 := by rintro rfl; omega
  obtain ⟨u, Gx, hGx, hFxG⟩ := Nat.exists_eq_pow_mul_and_not_dvd hFx0 p hp.ne_one
  have hGx0 : Gx ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hFxG
    exact hFx0 hFxG
  obtain ⟨d, Rx, hRx, hGxR⟩ := Nat.exists_eq_pow_mul_and_not_dvd hGx0 y hy.ne_one
  obtain ⟨v, Gy, hGy, hFyG⟩ := Nat.exists_eq_pow_mul_and_not_dvd hFy0 p hp.ne_one
  have hGy0 : Gy ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hFyG
    exact hFy0 hFyG
  obtain ⟨c, Ry, hRy, hGyR⟩ := Nat.exists_eq_pow_mul_and_not_dvd hGy0 x hxp.ne_one
  have ex : x ^ 2 + x + 1 = 3 * (p ^ u * (y ^ d * Rx)) := by rw [hFx, hFxG, hGxR]
  have ey : y ^ 2 + y + 1 = 3 * (p ^ v * (x ^ c * Ry)) := by rw [hFy, hFyG, hGyR]
  have hpRx : ¬ p ∣ Rx := fun hd => hGx (by rw [hGxR]; exact Dvd.dvd.mul_left hd _)
  have hpRy : ¬ p ∣ Ry := fun hd => hGy (by rw [hGyR]; exact Dvd.dvd.mul_left hd _)
  have hRxF : Rx ∣ x ^ 2 + x + 1 := ⟨3 * (p ^ u * y ^ d), by rw [ex]; ring⟩
  have hRyF : Ry ∣ y ^ 2 + y + 1 := ⟨3 * (p ^ v * x ^ c), by rw [ey]; ring⟩
  -- the exponents
  have huv : u + v ≤ 2 := by
    by_contra huv
    have h3 : p ^ 3 ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
      rw [ex, ey]
      have h5 : p ^ 3 ∣ p ^ u * p ^ v := by
        rw [← pow_add]
        exact pow_dvd_pow p (by omega)
      exact h5.trans ⟨9 * (y ^ d * Rx) * (x ^ c * Ry), by ring⟩
    have h4 := h3.trans hdiv
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      p ^ 2 * (4 * a (h ^ 2) * (b ^ 2 * (x * y) ^ 2)) by ring] at h4
    refine not_cube_dvd hp hp2 hph ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h6 | h6
    · exact hpb (hp.dvd_of_dvd_pow h6)
    · rcases (Nat.Prime.dvd_mul hp).1 (hp.dvd_of_dvd_pow h6) with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hp hxp).1 h7)
      · exact hpy' ((Nat.prime_dvd_prime_iff_eq hp hy).1 h7)
  have hd2 : d ≤ 2 := by
    by_contra hd'
    have h3 : y ^ 3 ∣ x ^ 2 + x + 1 := by
      rw [ex]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((pow_dvd_pow y (by omega)).mul_right _) _) 3
    have h4 := h3.trans hFxd
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      y ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * b ^ 2 * x ^ 2)) by ring] at h4
    refine not_cube_dvd hy hy2 hyh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hy).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hy).1 h6 with h7 | h7
      · exact hpy' ((Nat.prime_dvd_prime_iff_eq hy hp).1 (hy.dvd_of_dvd_pow h7)).symm
      · exact hyb (hy.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hy hxp).1 (hy.dvd_of_dvd_pow h6)
      omega
  have hc2 : c ≤ 2 := by
    by_contra hc'
    have h3 : x ^ 3 ∣ y ^ 2 + y + 1 := by
      rw [ey]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((pow_dvd_pow x (by omega)).mul_right _) _) 3
    have h4 := h3.trans hFyd
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * b ^ 2 * y ^ 2)) by ring] at h4
    refine not_cube_dvd hxp hx2 hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact hxb (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  have h3R : ¬ 3 ∣ Rx * Ry := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · apply not_nine_dvd_phi hx3
      rw [ex, show (9 : ℕ) = 3 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 3 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h1 _) _)
    · apply not_nine_dvd_phi hy3
      rw [ey, show (9 : ℕ) = 3 * 3 by norm_num]
      exact Nat.mul_dvd_mul_left 3 (Dvd.dvd.mul_left (Dvd.dvd.mul_left h1 _) _)
  have hRR : Rx * Ry ∣ a (h ^ 2) := by
    have h1 := (Nat.mul_dvd_mul hRxF hRyF).trans hdiv
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      a (h ^ 2) * (4 * p ^ 2 * b ^ 2 * (x * y) ^ 2) by ring] at h1
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    apply Nat.coprime_of_dvd
    intro k hk hk1 hk2
    have hkF : k ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := hk1.trans (Nat.mul_dvd_mul hRxF hRyF)
    rcases (Nat.Prime.dvd_mul hk).1 hk2 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hk).1 h2 with h3 | h3
      · rcases (Nat.Prime.dvd_mul hk).1 h3 with h4 | h4
        · have hk2' := eq_two_of_dvd_four hk h4
          subst hk2'
          rcases (Nat.Prime.dvd_mul hk).1 hkF with h5 | h5
          · exact two_not_dvd_phi x h5
          · exact two_not_dvd_phi y h5
        · have hkp := (Nat.prime_dvd_prime_iff_eq hk hp).1 (hk.dvd_of_dvd_pow h4)
          subst hkp
          rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
          · exact hpRx h5
          · exact hpRy h5
      · have hkB := prime_mem_of_dvd_prodB hB hk (hk.dvd_of_dvd_pow h3)
        have hk32 := (hB k hkB).2.1
        rcases (Nat.Prime.dvd_mul hk).1 hkF with h5 | h5
        · exact not_dvd_phi_of_mod_three_eq_two hk hk32 h5
        · exact not_dvd_phi_of_mod_three_eq_two hk hk32 h5
    · rcases (Nat.Prime.dvd_mul hk).1 (hk.dvd_of_dvd_pow h2) with h3 | h3
      · have hkx := (Nat.prime_dvd_prime_iff_eq hk hxp).1 h3
        subst hkx
        rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
        · exact not_self_dvd_phi hk (h5.trans hRxF)
        · exact hRy h5
      · have hky := (Nat.prime_dvd_prime_iff_eq hk hy).1 h3
        subst hky
        rcases (Nat.Prime.dvd_mul hk).1 hk1 with h5 | h5
        · exact hRx h5
        · exact not_self_dvd_phi hk (h5.trans hRyF)
  exact ⟨u, v, d, c, Rx, Ry, ex, ey, huv, hd2, hc2, hpRx, hpRy, hRx, hRy, h3R, hRR⟩

/-- The first child (`p ∣ Φ(y)`): `v ≥ 1`; if moreover `p ∣ Φ(x)`, then `u = v = 1`, so the two
factors `p` of the left side both come from `Φ(x) Φ(y)`. -/
theorem h1_shape {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp31 : p % 3 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : p ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ u v d c Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * (p ^ u * (y ^ d * Rx)) ∧
      y ^ 2 + y + 1 = 3 * (p ^ v * (x ^ c * Ry)) ∧ 1 ≤ v ∧ u + v ≤ 2 ∧ d ≤ 2 ∧ c ≤ 2 ∧
      ¬ p ∣ Rx ∧ ¬ p ∣ Ry ∧ ¬ y ∣ Rx ∧ ¬ x ∣ Ry ∧ ¬ 3 ∣ Rx * Ry ∧ Rx * Ry ∣ a (h ^ 2) ∧
      (p ∣ x ^ 2 + x + 1 → u = 1 ∧ v = 1) := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, ey, huv, hd2, hc2, hpRx, hpRy, hRx, hRy, h3R, hRR⟩ :=
    two_shape hp hp31 hB hxp hx3 hy hy3 hxy hcop hnp e
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hpy' : p ≠ y := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_left y x) _) _) two_ne_zero)
  have hp3 : p ≠ 3 := by omega
  -- a prime `p` dividing `3 p^w s^k R` with `p ∤ R`, `p ≠ 3`, `p ≠ s` forces `w ≥ 1`
  have key : ∀ (w k R s : ℕ), s.Prime → p ≠ s → ¬ p ∣ R → p ∣ 3 * (p ^ w * (s ^ k * R)) →
      1 ≤ w := by
    intro w k R s hs hps hpR hd
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at hd
      rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h1)
      · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
        · exact hps ((Nat.prime_dvd_prime_iff_eq hp hs).1 (hp.dvd_of_dvd_pow h2))
        · exact hpR h2
    · exact h0
  have hv1 : 1 ≤ v := key v c Ry x hxp hpx' hpRy (ey ▸ hpy)
  refine ⟨u, v, d, c, Rx, Ry, ex, ey, hv1, huv, hd2, hc2, hpRx, hpRy, hRx, hRy, h3R, hRR, ?_⟩
  intro hpx
  have hu1 : 1 ≤ u := key u d Rx y hy hpy' hpRx (ex ▸ hpx)
  omega

theorem h1c_curve {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp31 : p % 3 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : p ∣ y ^ 2 + y + 1)
    (hpx : p ∣ x ^ 2 + x + 1) (hqx : ∃ q ∈ B, x ∣ q ^ 2 + q + 1)
    (hnmp : ∀ r, r.Prime → r ∣ h → r ≠ 3 → ¬ r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    x ^ 2 + x + 1 = 3 * p ∧ y ^ 2 + y + 1 = x * (x ^ 2 + x + 1) := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, ey, -, -, hd2, hc2, -, -, -, -, h3R, hRR, h11⟩ :=
    h1_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hcop hnp e
  obtain ⟨hu, hv⟩ := h11 hpx
  subst hu hv
  set b := ∏ q ∈ B, q with hb
  have hx2 : x ≠ 2 := by omega
  have hcopy : ∀ s, s.Prime → s ∣ b * (x * y) → ¬ s ∣ h := fun s hs hsw hsh =>
    hs.ne_one ((Nat.coprime_self s).1 (Nat.Coprime.coprime_dvd_right hsw
      (Nat.Coprime.coprime_dvd_left hsh hcop)))
  have hxh : ¬ x ∣ h := hcopy x hxp (Dvd.dvd.mul_left (dvd_mul_right x y) b)
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hxb : ¬ x ∣ b := not_dvd_prodB hB hxp (by omega)
  -- `R_x = R_y = 1`: their primes would be primes `r ≠ 3` of `h` in `Φ(x) Φ(y)`
  have hR1 : ∀ R, R ∣ Rx * Ry → R ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → R = 1 := by
    intro R hR hRF
    by_contra hne
    obtain ⟨r, hr, hrR⟩ := Nat.exists_prime_and_dvd hne
    have hrh : r ∣ h := prime_dvd_h_of_dvd_a hr ((hrR.trans hR).trans hRR)
    have hr3 : r ≠ 3 := by
      rintro rfl
      exact h3R (hrR.trans hR)
    exact hnmp r hr hrh hr3 (hrR.trans hRF)
  have hRxF : Rx ∣ x ^ 2 + x + 1 := ⟨3 * (p ^ 1 * y ^ d), by rw [ex]; ring⟩
  have hRyF : Ry ∣ y ^ 2 + y + 1 := ⟨3 * (p ^ 1 * x ^ c), by rw [ey]; ring⟩
  have hRx1 : Rx = 1 := hR1 Rx (dvd_mul_right _ _) (hRxF.mul_right _)
  have hRy1 : Ry = 1 := hR1 Ry (dvd_mul_left _ _) (hRyF.mul_left _)
  subst hRx1 hRy1
  -- `c ≤ 1`: the prime `q` supplies one more `x`, and `x` has weight `2`
  have hc1 : c ≤ 1 := by
    by_contra hc
    obtain ⟨q, hq, hxq⟩ := hqx
    have h3 : x ^ 3 ∣ (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) := by
      have hxX : x ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := hxq.trans (Finset.dvd_prod_of_mem _ hq)
      have hx2y : x ^ 2 ∣ y ^ 2 + y + 1 := by
        rw [ey]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((pow_dvd_pow x (by omega)).mul_right _) _) 3
      rw [show x ^ 3 = x * x ^ 2 by ring]
      exact Nat.mul_dvd_mul hxX hx2y
    have h4 : x ^ 3 ∣ 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 := by
      rw [e]
      exact h3.trans ⟨(p + 1) * D * (x ^ 2 + x + 1), by ring⟩
    rw [show 4 * a (h ^ 2) * p ^ 2 * b ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * b ^ 2 * y ^ 2)) by ring] at h4
    refine not_cube_dvd hxp hx2 hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact hxb (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  -- `Φ(x) < Φ(y)` gives `y^d < x^c`, so `c = 1` and `d = 0`
  have hlt : x ^ 2 + x + 1 < y ^ 2 + y + 1 := by
    have := Nat.pow_lt_pow_left hxy (two_ne_zero : (2 : ℕ) ≠ 0)
    omega
  have hlt' : y ^ d < x ^ c := by
    have h5 : 3 * p * y ^ d < 3 * p * x ^ c := by
      calc 3 * p * y ^ d = x ^ 2 + x + 1 := by rw [ex]; ring
        _ < y ^ 2 + y + 1 := hlt
        _ = 3 * p * x ^ c := by rw [ey]; ring
    exact Nat.lt_of_mul_lt_mul_left h5
  have hc : c = 1 := by
    rcases Nat.lt_or_ge c 1 with h0 | h0
    · exfalso
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero] at hlt'
      have := pow_pos hy.pos d
      omega
    · omega
  subst hc
  have hd : d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact h0
    · exfalso
      rw [pow_one] at hlt'
      have := Nat.le_self_pow (by omega : d ≠ 0) y
      omega
  subst hd
  constructor
  · rw [ex]; ring
  · rw [ey, ex]; ring

theorem c1_x_le {p x y : ℕ} (hp : p.Prime) (hxy : x < y) (hx : x ^ 2 + x + 1 = 3 * p)
    (hy : y ^ 2 + y + 1 = x * (x ^ 2 + x + 1)) : x ≤ 13 := by
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
  have hd : 0 < d := by omega
  have hy' : (x ^ 2 + x + 1) + d * (2 * x + d + 1) = x * (x ^ 2 + x + 1) := by
    rw [← hy]; ring
  rw [hx] at hy'
  have key : d * (2 * x + d + 1) + 3 * p = 3 * p * x := by linarith
  have hdiv : p ∣ d * (2 * x + d + 1) := by
    have h1 : p ∣ d * (2 * x + d + 1) + 3 * p := by
      rw [key]; exact Dvd.dvd.mul_right (dvd_mul_left p 3) x
    exact (Nat.dvd_add_left (dvd_mul_left p 3)).1 h1
  have hple : p ≤ 2 * x + d + 1 := by
    rcases (Nat.Prime.dvd_mul hp).1 hdiv with h1 | h1
    · have := Nat.le_of_dvd hd h1; omega
    · exact Nat.le_of_dvd (by omega) h1
  by_contra hx13
  push_neg at hx13
  have h1 : x ^ 2 ≤ 5 * x + 3 * d + 2 := by omega
  have hy2 : (x + d) ^ 2 + (x + d) + 1 = x * (x ^ 2 + x + 1) := hy
  have hX : (14 : ℤ) ≤ x := by exact_mod_cast hx13
  have hD : (0 : ℤ) ≤ d := by positivity
  have h1z : (x : ℤ) ^ 2 ≤ 5 * x + 3 * d + 2 := by exact_mod_cast h1
  have hyz : ((x : ℤ) + d) ^ 2 + (x + d) + 1 = x * (x ^ 2 + x + 1) := by exact_mod_cast hy2
  have hW : (0 : ℤ) ≤ 3 * (x + d) - (x ^ 2 - 2 * x - 2) := by linarith
  have hW' : (0 : ℤ) ≤ 3 * (x + d) + (x ^ 2 - 2 * x - 2) := by nlinarith
  have h9 : ((x : ℤ) ^ 2 - 2 * x - 2) ^ 2 ≤ 9 * (x + d) ^ 2 := by nlinarith [mul_nonneg hW hW']
  have h10 : 9 * ((x : ℤ) + d) ^ 2 < 9 * (x ^ 3 + x ^ 2 + x) := by nlinarith
  have h11 : (0 : ℤ) ≤ x ^ 3 * (x - 14) := mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  have h12 : (0 : ℤ) ≤ x ^ 2 * (x - 14) := mul_nonneg (pow_nonneg (by linarith) 2) (by linarith)
  have h13 : (0 : ℤ) ≤ x * (x - 14) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h9, h10, h11, h12, h13]

/-- **C1 is empty.** No `x ≥ 2`, `y > x` has `Φ(x) = 3 p` with `p` prime and `Φ(y) = x Φ(x)`. -/
theorem close_c1 {p x y : ℕ} (hp : p.Prime) (hxy : x < y) (hx2 : 2 ≤ x)
    (hx : x ^ 2 + x + 1 = 3 * p) (hy : y ^ 2 + y + 1 = x * (x ^ 2 + x + 1)) : False := by
  have hx13 := c1_x_le hp hxy hx hy
  have hy48 : y ≤ 48 := by
    have h1 : x * (x ^ 2 + x + 1) ≤ 13 * (13 ^ 2 + 13 + 1) :=
      Nat.mul_le_mul hx13
        (Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left hx13 2) hx13) 1)
    rw [← hy] at h1
    by_contra h2
    have h3 : 49 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h1 h3
    omega
  interval_cases x <;> interval_cases y <;> norm_num at hy

/-- The first child, branch H1c with `p ∣ Φ(x)`, `x ∣ Φ(q)` for some `q ∈ B` and no prime `r ≠ 3`
of `h` dividing `Φ(x) Φ(y)`, is impossible. -/
theorem close_h1c_px {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp31 : p % 3 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hx3 : x % 3 = 1)
    (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : p ∣ y ^ 2 + y + 1)
    (hpx : p ∣ x ^ 2 + x + 1) (hqx : ∃ q ∈ B, x ∣ q ^ 2 + q + 1)
    (hnmp : ∀ r, r.Prime → r ∣ h → r ≠ 3 → ¬ r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  obtain ⟨h1, h2⟩ := h1c_curve hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hqx hnmp hcop hnp e
  exact close_c1 hp hxy hxp.two_le h1 h2

/-- Every prime factor of `2^n − 1` with `n` odd is `≡ ±1 (mod 8)`: `2 = 2^(n+1)` is a square. -/
theorem mod_eight_of_dvd_two_pow_odd {ℓ n : ℕ} (hℓ : ℓ.Prime) (hn : n % 2 = 1)
    (hd : ℓ ∣ 2 ^ n - 1) : ℓ % 8 = 1 ∨ ℓ % 8 = 7 := by
  haveI := Fact.mk hℓ
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    generalize 2 ^ n = N at h1 h2 hd
    omega
  have hpow : (2 : ZMod ℓ) ^ n = 1 := by
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ ℓ).mpr hd
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hsq : IsSquare (2 : ZMod ℓ) := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    refine ⟨2 ^ (k + 1), ?_⟩
    calc (2 : ZMod ℓ) = 2 * 2 ^ n := by rw [hpow, mul_one]
      _ = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [hk]; ring
  exact (ZMod.exists_sq_eq_two_iff hℓ2).1 hsq

/-- `p ≡ 3 (mod 8)` never divides `M = 2^(j+2) − 1` with `j` odd. -/
theorem not_dvd_mersenne {p j : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hj : j % 2 = 1) :
    ¬ p ∣ 2 ^ (j + 2) - 1 := fun hd => by
  have := mod_eight_of_dvd_two_pow_odd hp (by omega) hd
  omega

/-- A prime `p ≡ 3 (mod 4)` with `p ≡ 1 (mod 3)` never divides `σ(3^(2k))`: it would make `3` a
square modulo `p`, against quadratic reciprocity. -/
theorem not_dvd_sigma_three {p : ℕ} (k : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) (hp3 : p % 3 = 1) :
    ¬ p ∣ sigma 1 (3 ^ (2 * k)) := by
  intro hd
  haveI := Fact.mk hp
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [sigma_one_apply_prime_pow Nat.prime_three] at hd
  have h0 : ((∑ i ∈ Finset.range (2 * k + 1), 3 ^ i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at h0
  have hpow : (3 : ZMod p) ^ (2 * k + 1) = 1 := by
    have h2 := geom_sum_mul (3 : ZMod p) (2 * k + 1)
    rw [h0, zero_mul] at h2
    exact sub_eq_zero.mp h2.symm
  have hsq : IsSquare ((3 : ℕ) : ZMod p) := by
    refine ⟨3 ^ (k + 1), ?_⟩
    push_cast
    calc (3 : ZMod p) = 3 * 3 ^ (2 * k + 1) := by rw [hpow, mul_one]
      _ = 3 ^ (k + 1) * 3 ^ (k + 1) := by ring
  have hp3' : p ≠ 3 := by omega
  have hn := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp4 (by norm_num) hp3').1 hsq
  apply hn
  have h1 : ((p : ℕ) : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, hp3]
    simp
  rw [h1]
  exact ⟨1, by ring⟩

/-- `p² ∤ 3 p R` when `p ∤ R` and `p ≠ 3`. -/
lemma not_sq_dvd_three_mul {p R : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hpR : ¬ p ∣ R) :
    ¬ p ^ 2 ∣ 3 * (p * R) := by
  intro hd
  have h1 : p * p ∣ p * (3 * R) := by
    rw [← pow_two, show p * (3 * R) = 3 * (p * R) by ring]
    exact hd
  rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h1) with h2 | h2
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h2)
  · exact hpR h2

/-- In the second child the second factor `p` of the left side comes from `Φ(x)` (`p² ∣ Φ(x)`), from
`σ(r^(2e))` for a prime `r ≠ 3` of `h` with `e = v_r(h)`, or from `Φ(q)` for some `q ∈ B`: neither
`p + 1`, `M` (`p ≡ 3 mod 8`), `σ(3^(2k))` (`p ≡ 7 mod 12`) nor `Φ(y)` can carry it. -/
theorem p_supply {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hpy : ¬ p ∣ y ^ 2 + y + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    p ^ 2 ∣ x ^ 2 + x + 1 ∨
      (∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ p ∣ sigma 1 (r ^ (2 * h.factorization r))) ∨
      ∃ q ∈ B, p ∣ q ^ 2 + q + 1 := by
  have hp2 : p ^ 2 ∣ ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) *
      (sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1)) := by
    refine ⟨4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2, ?_⟩
    calc ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) *
          (sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1))
        = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by ring
      _ = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := e.symm
      _ = p ^ 2 * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by ring
  have hpp1 : ¬ p ∣ p + 1 := fun hd =>
    hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl p)).1 hd))
  have hpM := not_dvd_mersenne hp hp8 hj
  have hc1 : Nat.Coprime (p ^ 2) ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact hpp1 h2
      · exact hpM h2
    · exact hpy h1
  have hp2' := hc1.dvd_of_dvd_mul_left hp2
  by_cases hx2 : p ^ 2 ∣ x ^ 2 + x + 1
  · exact Or.inl hx2
  right
  have hp1 : p ∣ sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) := by
    by_contra hnd
    have hc : Nat.Coprime (p ^ 2) (sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1))) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
    exact hx2 (hc.dvd_of_dvd_mul_left hp2')
  rcases (Nat.Prime.dvd_mul hp).1 hp1 with hs | hX
  · left
    have hh0 : h ≠ 0 := by
      obtain ⟨k, hk⟩ := hh
      omega
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (sigma 1)
      ArithmeticFunction.isMultiplicative_sigma (pow_ne_zero 2 hh0), Finsupp.prod] at hs
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hs
    rw [Nat.support_factorization] at hr
    have hr' := Nat.mem_primeFactors.1 hr
    have hrh : r ∣ h := hr'.1.dvd_of_dvd_pow hr'.2.1
    have h5 : (h ^ 2).factorization r = 2 * h.factorization r := by
      simp [Nat.factorization_pow]
    have hrd' : p ∣ sigma 1 (r ^ (2 * h.factorization r)) := by
      rw [← h5]
      exact hrd
    refine ⟨r, hr'.1, hrh, ?_, hrd'⟩
    rintro rfl
    exact not_dvd_sigma_three _ hp (by omega) hp31 hrd'
  · right
    exact (Prime.dvd_finset_prod_iff hp.prime _).1 hX

-- ### Chain 9: two roots of t² + t + 1 modulo p

theorem two_roots_dvd {p s t : ℕ} (hst : s < t) (hs : p ∣ s ^ 2 + s + 1)
    (ht : p ∣ t ^ 2 + t + 1) : p ∣ (t - s) * (t + s + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = s + d := ⟨t - s, by omega⟩
  have e : (s + d) ^ 2 + (s + d) + 1 = (s ^ 2 + s + 1) + (s + d - s) * (s + d + s + 1) := by
    rw [show s + d - s = d by omega]; ring
  rw [e] at ht
  exact (Nat.dvd_add_right hs).1 ht

theorem two_roots {p s t : ℕ} (hp : p.Prime) (hst : s < t) (hs : p ∣ s ^ 2 + s + 1)
    (ht : p ∣ t ^ 2 + t + 1) : p ≤ s + t + 1 := by
  rcases (Nat.Prime.dvd_mul hp).1 (two_roots_dvd hst hs ht) with h1 | h1
  · have := Nat.le_of_dvd (by omega) h1; omega
  · have := Nat.le_of_dvd (by omega) h1; omega

theorem two_roots_three {p s t : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hst : s < t) (hs3 : s % 3 = 1)
    (ht3 : t % 3 = 1) (hs : p ∣ s ^ 2 + s + 1) (ht : p ∣ t ^ 2 + t + 1) : 3 * p ≤ s + t + 1 := by
  have hcop : Nat.Coprime 3 p :=
    (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  rcases (Nat.Prime.dvd_mul hp).1 (two_roots_dvd hst hs ht) with h1 | h1
  · have h3 : 3 ∣ t - s := by omega
    have h3p : 3 * p ∣ t - s := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 h1
    have := Nat.le_of_dvd (by omega) h3p
    omega
  · have h3 : 3 ∣ t + s + 1 := by omega
    have h3p : 3 * p ∣ t + s + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 h1
    have := Nat.le_of_dvd (by omega) h3p
    omega

theorem not_dvd_phi_of_dvd_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q ∣ p + 1) : ¬ p ∣ q ^ 2 + q + 1 := by
  intro hpq
  obtain ⟨s, hs⟩ := hqp
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · exfalso
      interval_cases s
      · omega
      · rw [mul_one] at hs
        rcases hp.eq_two_or_odd with h2 | h2
        · omega
        · rcases hq.eq_two_or_odd with h3 | h3 <;> omega
    · exact h
  -- `p ∣ Φ(s)`: `s² Φ(q) = (q s)² + (q s) s + s² = p (p + 2 + s) + Φ(s)`
  have hps : p ∣ s ^ 2 + s + 1 := by
    have e : s ^ 2 * (q ^ 2 + q + 1) = p * (p + 2 + s) + (s ^ 2 + s + 1) := by
      have : s ^ 2 * (q ^ 2 + q + 1) = (q * s) ^ 2 + (q * s) * s + s ^ 2 := by ring
      rw [this, ← hs]; ring
    have h1 : p ∣ s ^ 2 * (q ^ 2 + q + 1) := Dvd.dvd.mul_left hpq _
    rw [e] at h1
    exact (Nat.dvd_add_right (dvd_mul_right p _)).1 h1
  have h1 : q * 2 ≤ q * s := Nat.mul_le_mul_left q hs2
  have h2 : 5 * s ≤ q * s := Nat.mul_le_mul_right s hq5
  rcases lt_trichotomy s q with hsq | hsq | hsq
  · have := two_roots hp hsq hps hpq
    omega
  · subst hsq
    -- `p + 1 = s²`, so `p = (s - 1)(s + 1)`
    have hp' : p = (s - 1) * (s + 1) := by
      have : (s - 1) * (s + 1) + 1 = s * s := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have hd : s - 1 ∣ p := ⟨s + 1, hp'⟩
    rcases (Nat.dvd_prime hp).1 hd with h3 | h3
    · omega
    · have : (s - 1) * 1 < (s - 1) * (s + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  · have := two_roots hp hsq hpq hps
    omega

/-- The first child with `p ∣ Φ(x)` and `x ∤ Φ(y)` is impossible (any primes of `h`). -/
theorem close_h1_px_nxY {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : p ∣ y ^ 2 + y + 1)
    (hpx : p ∣ x ^ 2 + x + 1) (hxY : ¬ x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, ey, -, -, -, -, -, -, -, -, h3R, hRR, h11⟩ :=
    h1_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hcop hnp e
  obtain ⟨-, hv⟩ := h11 hpx
  subst hv
  have hc : c = 0 := by
    by_contra hc
    apply hxY
    rw [ey]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((dvd_pow_self x hc).mul_right _) _) 3
  subst hc
  have hbd := sigma_bound hh hshape hp hj hB e hRR h3R
  have hRx0 : 0 < Rx := by
    rcases Nat.eq_zero_or_pos Rx with h0 | h0
    · rw [h0, mul_zero, mul_zero, mul_zero] at ex
      omega
    · exact h0
  have hRy : 7 * (p + 1) * Ry < 4 * p ^ 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Ry hRx0)) hbd
  have h7 : 7 * Ry < 4 * p := by
    by_contra h8
    push_neg at h8
    have : 4 * p ^ 2 ≤ 7 * (p + 1) * Ry := by nlinarith
    omega
  have ey' : y ^ 2 + y + 1 = 3 * (p * Ry) := by rw [ey]; ring
  have h3p := two_roots_three hp (by omega) hxy hx3 hy3 hpx hpy
  have hy2 : 7 * y ^ 2 < 12 * p ^ 2 := by nlinarith
  nlinarith

-- ### Chain 10: orders in the supply of p, the first child with p ∣ Φ(x), the valuation of p

theorem sigma_supply_square {p r e : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hr : r.Prime)
    (hrp : r < p) (hd : p ∣ sigma 1 (r ^ (2 * e))) :
    IsSquare (r : ZMod p) ∧ (r : ZMod p) ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu0 : (r : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hr.pos ((ZMod.natCast_eq_zero_iff r p).mp h0)
    omega
  have hu1 : (r : ZMod p) ≠ 1 := by
    intro h1
    have h2 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hp.one_lt] at h2
    exact hr.one_lt.ne' h2
  refine ⟨?_, hu1⟩
  have hs : (∑ k ∈ Finset.range (2 * e + 1), (r : ZMod p) ^ k) = 0 := by
    have h0 : ((sigma 1 (r ^ (2 * e)) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    rw [sigma_one_apply_prime_pow hr] at h0
    push_cast at h0
    exact h0
  have hpow : (r : ZMod p) ^ (2 * e + 1) = 1 := by
    have h1 := geom_sum_mul (r : ZMod p) (2 * e + 1)
    rw [hs, zero_mul] at h1
    exact (sub_eq_zero.1 h1.symm)
  have hf : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have ho1 := orderOf_dvd_of_pow_eq_one hpow
  have ho2 := orderOf_dvd_of_pow_eq_one hf
  have hc : Nat.Coprime (2 * e + 1) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))
  have hodd : Nat.Coprime (orderOf (r : ZMod p)) 2 := Nat.Coprime.coprime_dvd_left ho1 hc
  have hp1 : p - 1 = 2 * (p / 2) := by omega
  rw [hp1] at ho2
  have ho3 : orderOf (r : ZMod p) ∣ p / 2 := hodd.dvd_of_dvd_mul_left ho2
  exact (ZMod.euler_criterion p hu0).2 (orderOf_dvd_iff_pow_eq_one.1 ho3)

theorem phi_supply_order {p q : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hd : p ∣ q ^ 2 + q + 1) :
    orderOf (q : ZMod p) = 3 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : (q : ZMod p) ^ 2 + q + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hd
  have h3 : (q : ZMod p) ^ 3 = 1 := by
    have h1 : (q : ZMod p) ^ 3 - 1 = ((q : ZMod p) - 1) * ((q : ZMod p) ^ 2 + q + 1) := by ring
    rw [hz, mul_zero] at h1
    exact sub_eq_zero.1 h1
  have h1 : (q : ZMod p) ≠ 1 := by
    intro h1
    rw [h1] at hz
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) ^ 2 + 1 + 1 = ((3 : ℕ) : ZMod p) := by push_cast; ring
      rw [← this]; exact hz
    have hd3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd3)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime h3 h1

theorem sigma_branch_square {h j p x y r : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp2 : p % 2 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hr : r.Prime) (hrh : r ∣ h) (hr3 : r ≠ 3) (hd : p ∣ sigma 1 (r ^ (2 * h.factorization r))) :
    r < p ∧ IsSquare (r : ZMod p) ∧ (r : ZMod p) ≠ 1 := by
  have hb := witness_bound hh hshape hp hj hB e hr hrh hr3
  have hrp : r < p := by
    by_contra hc
    push_neg at hc
    have : p ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hc 2
    nlinarith
  exact ⟨hrp, sigma_supply_square hp hp2 hr hrp hd⟩

theorem phi_branch_q {h j p q : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hb : (∏ q ∈ B, q) ^ 2 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1) :
    ¬ q ∣ p + 1 ∧ orderOf (q : ZMod p) = 3 ∧ q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) := by
  have hqp : ¬ q ∣ p + 1 := fun hqp =>
    not_dvd_phi_of_dvd_succ hp (hB q hq).1 (hB q hq).2.2 hqp hpq
  refine ⟨hqp, phi_supply_order hp hp3 hpq, ?_⟩
  have h1 : q ^ 2 ∣ (∏ q ∈ B, q) ^ 2 :=
    pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun q => q) hq) 2
  have hc : Nat.Coprime (q ^ 2) (p + 1) :=
    Nat.Coprime.pow_left 2 (((hB q hq).1.coprime_iff_not_dvd).2 hqp)
  exact hc.dvd_of_dvd_mul_left (h1.trans hb)

theorem vieta_two_roots {p x y : ℕ} (hp : p.Prime) (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hyx : y ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hpy : p ∣ y ^ 2 + y + 1) (hpx' : ¬ p ∣ x) (hpy' : ¬ p ∣ y) : p ∣ 126 := by
  have hx0 := hx.pos
  have hy0 := hy.pos
  have hcop : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy.ne
  have hdx : x ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = x * (x + 1) + (y ^ 2 + y + 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_right x _) hxY
  have hdy : y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x + 1) + y * (y + 1) := by ring
    rw [h]
    exact dvd_add hyx (dvd_mul_right y _)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdx hdy
  have h5 : k = 5 := vieta_five (x + y) x y k le_rfl hx0 hy0 (by rw [hk]; ring)
  subst h5
  haveI : Fact p.Prime := ⟨hp⟩
  have hX : (x : ZMod p) ^ 2 + (x : ZMod p) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hpx
  have hY : (y : ZMod p) ^ 2 + (y : ZMod p) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hpy
  have hN : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 + x + y + 1 = 5 * x * y := by
    have h1 : ((x ^ 2 + y ^ 2 + x + y + 1 : ℕ) : ZMod p) = ((x * y * 5 : ℕ) : ZMod p) := by
      rw [hk]
    push_cast at h1
    linear_combination h1
  have hx0' : (x : ZMod p) ≠ 0 := fun h => hpx' ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hy0' : (y : ZMod p) ≠ 0 := fun h => hpy' ((ZMod.natCast_eq_zero_iff y p).mp h)
  -- `Φ(x) = y (5x − y − 1)` and `Φ(y) = x (5y − x − 1)`
  have hA : 5 * (x : ZMod p) - y - 1 = 0 := by
    have h : (y : ZMod p) * (5 * x - y - 1) = 0 := by linear_combination hX - hN
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hy0'
    · exact h
  have hB : 5 * (y : ZMod p) - x - 1 = 0 := by
    have h : (x : ZMod p) * (5 * y - x - 1) = 0 := by linear_combination hY - hN
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hx0'
    · exact h
  -- `126 = 96 Φ(x) − (4x + 5)(24x − 6)` and `24x − 6 = 5 (5x − y − 1) + (5y − x − 1)`
  have h126 : ((126 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination 96 * hX - (4 * (x : ZMod p) + 5) * (5 * hA + hB)
  exact (ZMod.natCast_eq_zero_iff 126 p).mp h126

lemma seven_le_of_prime_mod_three {x : ℕ} (hx : x.Prime) (hx3 : x % 3 = 1) : 7 ≤ x := by
  have h2 := hx.two_le
  rcases (by omega : x = 4 ∨ 7 ≤ x) with h | h
  · subst h
    norm_num at hx
  · exact h

lemma not_dvd_126 {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hp31 : p % 3 = 1) : ¬ p ∣ 126 := by
  intro hd
  have h1 : p ∣ 2 * (7 * 3 ^ 2) := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2
    omega
  · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1 h3
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h3)
      omega

/-- The first child with `p ∣ Φ(x)` and `x ∣ Φ(y)`. -/
theorem h1_px_shape {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    3 * p ≤ x + y + 1 ∧ ¬ y ∣ p + 1 ∧
      ∃ c Rx Ry : ℕ, x ^ 2 + x + 1 = 3 * p * Rx ∧ y ^ 2 + y + 1 = 3 * p * x ^ c * Ry ∧
        1 ≤ c ∧ c ≤ 2 ∧ y < 2 * x ^ c * Ry ∧ 7 * (p + 1) * (Rx * Ry) < 4 * p ^ 2 ∧
        Rx * Ry ∣ a (h ^ 2) ∧ ¬ 3 ∣ Rx * Ry ∧ ¬ p ∣ Rx * Ry ∧ ¬ x ∣ Ry ∧
        ((∃ q ∈ B, x ∣ q ^ 2 + q + 1) → c = 1) ∧
        (c = 1 → x < 4 * Rx * Ry ∧ 1 < Rx * Ry) := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, ey, -, -, -, hc2, hpRx, hpRy, -, hxRy, h3R, hRR, h11⟩ :=
    h1_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hcop hnp e
  obtain ⟨hu, hv⟩ := h11 hpx
  subst hu hv
  have hp3 : p ≠ 3 := by omega
  have hx7 := seven_le_of_prime_mod_three hxp hx3
  have hy7 := seven_le_of_prime_mod_three hy hy3
  have hx2 : x ≠ 2 := by omega
  have hcopy : ∀ s, s.Prime → s ∣ (∏ q ∈ B, q) * (x * y) → ¬ s ∣ h := fun s hs hsw hsh =>
    hs.ne_one ((Nat.coprime_self s).1 (Nat.Coprime.coprime_dvd_right hsw
      (Nat.Coprime.coprime_dvd_left hsh hcop)))
  have hxh : ¬ x ∣ h := hcopy x hxp (Dvd.dvd.mul_left (dvd_mul_right x y) _)
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hpy' : p ≠ y := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_left y x) _) _) two_ne_zero)
  have hxb : ¬ x ∣ ∏ q ∈ B, q := not_dvd_prodB hB hxp (by omega)
  have h3p : 3 * p ≤ x + y + 1 := two_roots_three hp hp3 hxy hx3 hy3 hpx hpy
  -- `c ≥ 1`: `x ∣ Φ(y)` and `x ∤ 3 p R_y`
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso
      rw [h0, pow_zero, one_mul] at ey
      rw [ey] at hxY
      rcases (Nat.Prime.dvd_mul hxp).1 hxY with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1
        omega
      · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
        · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h2)).symm
        · exact hxRy h2
    · exact h0
  -- `d = 0`: otherwise `y ∣ Φ(x)` and `x ∣ Φ(y)`, and Vieta gives `p ∣ 126`
  have hd0 : d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact h0
    · exfalso
      have hyx : y ∣ x ^ 2 + x + 1 := by
        rw [ex]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left ((dvd_pow_self y h0.ne').mul_right _) _) 3
      have hpx0 : ¬ p ∣ x := fun h1 => hpx' ((Nat.prime_dvd_prime_iff_eq hp hxp).1 h1)
      have hpy0 : ¬ p ∣ y := fun h1 => hpy' ((Nat.prime_dvd_prime_iff_eq hp hy).1 h1)
      exact not_dvd_126 hp hp8 hp31 (vieta_two_roots hp hxp hy hxy hyx hxY hpx hpy hpx0 hpy0)
  subst hd0
  have ex' : x ^ 2 + x + 1 = 3 * p * Rx := by rw [ex]; ring
  have ey' : y ^ 2 + y + 1 = 3 * p * x ^ c * Ry := by rw [ey]; ring
  -- `y < 2 x^c R_y`: `y² < Φ(y) = 3 p x^c R_y ≤ (x + y + 1) x^c R_y ≤ 2 y x^c R_y`
  have hyb : y < 2 * x ^ c * Ry := by
    by_contra hc
    push_neg at hc
    have h1 : 3 * p * (x ^ c * Ry) ≤ (x + y + 1) * (x ^ c * Ry) := Nat.mul_le_mul_right _ h3p
    have h2 : (x + y + 1) * (x ^ c * Ry) ≤ (2 * y) * (x ^ c * Ry) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : y * (2 * x ^ c * Ry) ≤ y * y := Nat.mul_le_mul_left _ hc
    have h5 : y ^ 2 + y + 1 ≤ y ^ 2 := by
      calc y ^ 2 + y + 1 = 3 * p * (x ^ c * Ry) := by rw [ey']; ring
        _ ≤ (x + y + 1) * (x ^ c * Ry) := h1
        _ ≤ (2 * y) * (x ^ c * Ry) := h2
        _ = y * (2 * x ^ c * Ry) := by ring
        _ ≤ y * y := h4
        _ = y ^ 2 := by ring
    omega
  have hbd := sigma_bound hh hshape hp hj hB e hRR h3R
  have hyp1 : ¬ y ∣ p + 1 := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hpR : ¬ p ∣ Rx * Ry := fun hd => by
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · exact hpRx h1
    · exact hpRy h1
  -- `c = 1` when a prime `q ∈ B` has `x ∣ Φ(q)`: `x` has weight `2` on the left
  have hcq : (∃ q ∈ B, x ∣ q ^ 2 + q + 1) → c = 1 := by
    intro hqx
    by_contra hc
    have hc2' : 2 ≤ c := by omega
    obtain ⟨q, hq, hxq⟩ := hqx
    have h3 : x ^ 3 ∣ (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) := by
      have hxX : x ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := hxq.trans (Finset.dvd_prod_of_mem _ hq)
      have hx2y : x ^ 2 ∣ y ^ 2 + y + 1 := by
        rw [ey']
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow x hc2') (3 * p)) Ry
      rw [show x ^ 3 = x * x ^ 2 by ring]
      exact Nat.mul_dvd_mul hxX hx2y
    have h4 : x ^ 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
      rw [e]
      exact h3.trans ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (x ^ 2 + x + 1),
        by ring⟩
    rw [show 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2)) by ring] at h4
    refine not_cube_dvd hxp hx2 hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact hxb (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  refine ⟨h3p, hyp1, c, Rx, Ry, ex', ey', hc1, hc2, hyb, hbd, hRR, h3R, hpR, hxRy, hcq, ?_⟩
  intro hc
  subst hc
  have hyb1 : y ≤ 2 * x * Ry := by
    have := hyb
    rw [pow_one] at this
    exact this.le
  -- `x < 4 R_x R_y`: `x² < Φ(x) = 3 p R_x ≤ (x + y + 1) R_x ≤ 2 y R_x ≤ 4 x R_x R_y`
  have hx4 : x < 4 * Rx * Ry := by
    by_contra hc
    push_neg at hc
    have h1 : 3 * p * Rx ≤ (x + y + 1) * Rx := Nat.mul_le_mul_right _ h3p
    have h2 : (x + y + 1) * Rx ≤ (2 * y) * Rx := Nat.mul_le_mul_right _ (by omega)
    have h3 : (2 * y) * Rx ≤ (2 * (2 * x * Ry)) * Rx :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hyb1)
    have h4 : x * (4 * Rx * Ry) ≤ x * x := Nat.mul_le_mul_left _ hc
    have h5 : x ^ 2 + x + 1 ≤ x ^ 2 := by
      calc x ^ 2 + x + 1 = 3 * p * Rx := ex'
        _ ≤ (x + y + 1) * Rx := h1
        _ ≤ (2 * y) * Rx := h2
        _ ≤ (2 * (2 * x * Ry)) * Rx := h3
        _ = x * (4 * Rx * Ry) := by ring
        _ ≤ x * x := h4
        _ = x ^ 2 := by ring
    omega
  refine ⟨hx4, ?_⟩
  by_contra h1
  push_neg at h1
  have h2 : 4 * Rx * Ry ≤ 4 := by
    have := Nat.mul_le_mul_left 4 h1
    calc 4 * Rx * Ry = 4 * (Rx * Ry) := by ring
      _ ≤ 4 * 1 := this
      _ = 4 := by ring
  omega

/-- The σ-branch of the supply of `p`: order facts. -/
theorem sigma_supply_order {p r e : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hr : r.Prime)
    (hrp : r < p) (hd : p ∣ sigma 1 (r ^ (2 * e))) :
    orderOf (r : ZMod p) ∣ 2 * e + 1 ∧ orderOf (r : ZMod p) ∣ p / 2 ∧
      3 ≤ orderOf (r : ZMod p) ∧ IsSquare (r : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hu0 : (r : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hr.pos ((ZMod.natCast_eq_zero_iff r p).mp h0)
    omega
  have hu1 : (r : ZMod p) ≠ 1 := (sigma_supply_square hp hp2 hr hrp hd).2
  have hs : (∑ k ∈ Finset.range (2 * e + 1), (r : ZMod p) ^ k) = 0 := by
    have h0 : ((sigma 1 (r ^ (2 * e)) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
    rw [sigma_one_apply_prime_pow hr] at h0
    push_cast at h0
    exact h0
  have hpow : (r : ZMod p) ^ (2 * e + 1) = 1 := by
    have h1 := geom_sum_mul (r : ZMod p) (2 * e + 1)
    rw [hs, zero_mul] at h1
    exact (sub_eq_zero.1 h1.symm)
  have hf : (r : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have ho1 := orderOf_dvd_of_pow_eq_one hpow
  have ho2 := orderOf_dvd_of_pow_eq_one hf
  have hc : Nat.Coprime (2 * e + 1) 2 :=
    Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).2 (by omega))
  have hodd : Nat.Coprime (orderOf (r : ZMod p)) 2 := Nat.Coprime.coprime_dvd_left ho1 hc
  have hp1 : p - 1 = 2 * (p / 2) := by omega
  rw [hp1] at ho2
  have ho3 : orderOf (r : ZMod p) ∣ p / 2 := hodd.dvd_of_dvd_mul_left ho2
  have hn2 : ¬ 2 ∣ orderOf (r : ZMod p) :=
    (Nat.prime_two.coprime_iff_not_dvd).1 hodd.symm
  have hne1 : orderOf (r : ZMod p) ≠ 1 := fun h1 => hu1 (orderOf_eq_one_iff.1 h1)
  have hne0 : orderOf (r : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at ho1
    have := Nat.eq_zero_of_zero_dvd ho1
    omega
  refine ⟨ho1, ho3, by omega, (sigma_supply_square hp hp2 hr hrp hd).1⟩

/-- The total valuation of `p` in `σ(h²) X_B Φ(x)` is below `3`. -/
theorem p_total_val {h j p x y : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ¬ p ^ 3 ∣ sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) := by
  intro hd
  have h1 : p ^ 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
    rw [e]
    exact hd.trans ⟨(p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1), by ring⟩
  rw [show 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
    p ^ 2 * (4 * a (h ^ 2) * ((∏ q ∈ B, q) * (x * y)) ^ 2) by ring] at h1
  have hph : ¬ p ∣ h := fun hd' => hnp (Dvd.dvd.pow (hd'.mul_right _) two_ne_zero)
  refine not_cube_dvd hp hp2 hph ?_ h1
  intro hd'
  exact hnp (Dvd.dvd.pow ((hp.dvd_of_dvd_pow hd').mul_left h) two_ne_zero)

-- ### Chain 10: the first child with y ∣ Φ(x) and p ∤ Φ(x)

theorem h1_yx_shape {h p x y D : ℕ} {B : Finset ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y) (hpy : p ∣ y ^ 2 + y + 1)
    (hpx : ¬ p ∣ x ^ 2 + x + 1) (hyx : y ∣ x ^ 2 + x + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ Rx : ℕ, x ^ 2 + x + 1 = 3 * y * Rx ∧ ¬ 3 ∣ Rx ∧ Rx ∣ a (h ^ 2) ∧
      (x ∣ y ^ 2 + y + 1 → 3 * Rx + y + 1 = 5 * x ∧ 1 < Rx) := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, -, -, -, -, -, -, -, hyRx, -, h3R, hRR, -⟩ :=
    h1_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hcop hnp e
  have hx7 := seven_le_of_prime_mod_three hxp hx3
  have hy7 := seven_le_of_prime_mod_three hy hy3
  have hu : u = 0 := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · exact h0
    · exfalso
      apply hpx
      rw [ex]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self p h0.ne') _) 3
  subst hu
  have hRx0 : 1 ≤ Rx := by
    rcases Nat.eq_zero_or_pos Rx with h0 | h0
    · rw [h0, mul_zero, mul_zero, mul_zero] at ex
      omega
    · exact h0
  have hlt : x ^ 2 + x + 1 < y ^ 2 := by nlinarith
  have hd : d = 1 := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with h0 | h0 | h0
    · exfalso
      rw [h0, pow_zero, pow_zero, one_mul, one_mul] at ex
      rw [ex] at hyx
      rcases (Nat.Prime.dvd_mul hy).1 hyx with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1
        omega
      · exact hyRx h1
    · exact h0
    · exfalso
      have h1 : y ^ 2 ≤ y ^ d := Nat.pow_le_pow_right hy.pos h0
      have h2 : y ^ d ≤ y ^ d * Rx := Nat.le_mul_of_pos_right _ hRx0
      have h3 : x ^ 2 + x + 1 = 3 * (y ^ d * Rx) := by rw [ex]; ring
      omega
  subst hd
  have ex' : x ^ 2 + x + 1 = 3 * y * Rx := by rw [ex]; ring
  refine ⟨Rx, ex', fun h3 => h3R (h3.mul_right Ry), (dvd_mul_right Rx Ry).trans hRR, ?_⟩
  intro hxY
  have hx0 := hxp.pos
  have hy0 := hy.pos
  have hcxy : Nat.Coprime x y := (Nat.coprime_primes hxp hy).2 hxy.ne
  have hdx : x ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = x * (x + 1) + (y ^ 2 + y + 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_right x _) hxY
  have hdy : y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x + 1) + y * (y + 1) := by ring
    rw [h]
    exact dvd_add hyx (dvd_mul_right y _)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcxy hdx hdy
  have h5 : k = 5 := vieta_five (x + y) x y k le_rfl hx0 hy0 (by rw [hk]; ring)
  subst h5
  have hR : 3 * Rx + y + 1 = 5 * x := by
    have h : y * (3 * Rx + y + 1) = y * (5 * x) := by
      calc y * (3 * Rx + y + 1) = 3 * y * Rx + y ^ 2 + y := by ring
        _ = (x ^ 2 + x + 1) + y ^ 2 + y := by rw [ex']
        _ = x ^ 2 + y ^ 2 + x + y + 1 := by ring
        _ = x * y * 5 := hk
        _ = y * (5 * x) := by ring
    exact Nat.eq_of_mul_eq_mul_left hy0 h
  refine ⟨hR, ?_⟩
  by_contra h1
  have hR1 : Rx = 1 := by omega
  subst hR1
  -- `y = 5x − 4`, and Vieta gives `(x − 1)(x − 13) = 0`
  have hx13 : x = 13 := by
    have hyz : (y : ℤ) = 5 * x - 4 := by omega
    have hN : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + x + y + 1 = x * y * 5 := by exact_mod_cast hk
    rw [hyz] at hN
    have h2 : ((x : ℤ) - 1) * ((x : ℤ) - 13) = 0 := by linear_combination hN
    rcases mul_eq_zero.1 h2 with h3 | h3
    · omega
    · omega
  subst hx13
  have hy61 : y = 61 := by omega
  subst hy61
  have h3 : p ∣ 3 * (13 * 97) := by norm_num at hpy ⊢; exact hpy
  rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4
    omega
  · rcases (Nat.Prime.dvd_mul hp).1 h4 with h5 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).1 h5
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 97)).1 h5
      omega

-- ### Chain 11: the two roots, the Vieta chain modulo 24, and the unique supplier of p

theorem vieta_three : ∀ n a b k : ℕ, a + b ≤ n → 0 < a → 0 < b →
    a ^ 2 + b ^ 2 + a + 1 = k * a * b + b → k = 3 := by
  intro n
  induction n with
  | zero => intro a b k h ha hb _; omega
  | succ n ih =>
    intro a b k hn ha hb e
    rcases lt_trichotomy a b with hab | hab | hab
    · -- `a < b`: `b c = a² + a + 1`, `c < b`, `b + c = k a + 1`
      have hd : b ∣ a ^ 2 + a + 1 := by
        have h2 : b ∣ b * (k * a + 1) := dvd_mul_right b _
        have h3 : b * (k * a + 1) = b * b + (a ^ 2 + a + 1) := by
          calc b * (k * a + 1) = k * a * b + b := by ring
            _ = a ^ 2 + b ^ 2 + a + 1 := e.symm
            _ = b * b + (a ^ 2 + a + 1) := by ring
        rw [h3] at h2
        exact (Nat.dvd_add_right (dvd_mul_right b _)).1 h2
      obtain ⟨c, hc⟩ := hd
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h, mul_zero] at hc
          omega
        · exact h
      have hcb : c < b := by
        by_contra h0
        have h : b ≤ c := not_lt.mp h0
        have hab' : a + 1 ≤ b := hab
        have h1 : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hab' hab'
        have h2 : b * b ≤ b * c := Nat.mul_le_mul_left b h
        nlinarith
      have hsum : b + c = k * a + 1 := by
        have h1 : b * (b + c) = b * (k * a + 1) := by
          calc b * (b + c) = b ^ 2 + b * c := by ring
            _ = b ^ 2 + (a ^ 2 + a + 1) := by rw [hc]
            _ = a ^ 2 + b ^ 2 + a + 1 := by ring
            _ = k * a * b + b := e
            _ = b * (k * a + 1) := by ring
        exact Nat.eq_of_mul_eq_mul_left hb h1
      have e' : a ^ 2 + c ^ 2 + a + 1 = k * a * c + c := by
        calc a ^ 2 + c ^ 2 + a + 1 = (a ^ 2 + a + 1) + c * c := by ring
          _ = b * c + c * c := by rw [hc]
          _ = c * (b + c) := by ring
          _ = c * (k * a + 1) := by rw [hsum]
          _ = k * a * c + c := by ring
      exact ih a c k (by omega) ha hc0 e'
    · -- `a = b`: `a ∣ 1`
      subst hab
      have h3 : a * (k * a) + a = a * (2 * a) + 1 + a := by
        calc a * (k * a) + a = k * a * a + a := by ring
          _ = a ^ 2 + a ^ 2 + a + 1 := e.symm
          _ = a * (2 * a) + 1 + a := by ring
      have h4 : a * (k * a) = a * (2 * a) + 1 := by omega
      have h1 : a ∣ 1 := by
        have h2 : a ∣ a * (k * a) := dvd_mul_right a _
        rw [h4] at h2
        exact (Nat.dvd_add_right (dvd_mul_right a _)).1 h2
      have ha1 : a = 1 := Nat.dvd_one.1 h1
      subst ha1
      norm_num at e
      omega
    · -- `b < a`: `a c + b = b² + 1`, `c < a`, `a + c + 1 = k b`
      have hbb : b ≤ b ^ 2 := by nlinarith
      obtain ⟨s, hs⟩ : ∃ s, s + b = b ^ 2 + 1 := ⟨b ^ 2 + 1 - b, by omega⟩
      have hd : a ∣ s := by
        have h2 : a ∣ a * (k * b) := dvd_mul_right a _
        have h3 : a * (k * b) = a * (a + 1) + s := by
          have h4 : a * (k * b) + b = a * (a + 1) + s + b := by
            calc a * (k * b) + b = k * a * b + b := by ring
              _ = a ^ 2 + b ^ 2 + a + 1 := e.symm
              _ = a * (a + 1) + (b ^ 2 + 1) := by ring
              _ = a * (a + 1) + s + b := by rw [← hs]; ring
          omega
        rw [h3] at h2
        exact (Nat.dvd_add_right (dvd_mul_right a _)).1 h2
      obtain ⟨c, hc⟩ := hd
      have hs1 : 1 ≤ s := by omega
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h, mul_zero] at hc
          omega
        · exact h
      have hca : c < a := by
        by_contra h0
        have h : a ≤ c := not_lt.mp h0
        have hab' : b + 1 ≤ a := hab
        have h1 : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hab' hab'
        have h2 : a * a ≤ a * c := Nat.mul_le_mul_left a h
        nlinarith
      have hsum : a + c + 1 = k * b := by
        have h1 : a * (a + c + 1) = a * (k * b) := by
          have h4 : a * (a + c + 1) + b = a * (k * b) + b := by
            calc a * (a + c + 1) + b = a ^ 2 + a + (a * c + b) := by ring
              _ = a ^ 2 + a + (s + b) := by rw [hc]
              _ = a ^ 2 + b ^ 2 + a + 1 := by rw [hs]; ring
              _ = k * a * b + b := e
              _ = a * (k * b) + b := by ring
          omega
        exact Nat.eq_of_mul_eq_mul_left ha h1
      have e' : c ^ 2 + b ^ 2 + c + 1 = k * c * b + b := by
        calc c ^ 2 + b ^ 2 + c + 1 = c * (c + 1) + (s + b) := by rw [hs]; ring
          _ = c * (c + 1) + a * c + b := by rw [hc]; ring
          _ = c * (a + c + 1) + b := by ring
          _ = c * (k * b) + b := by rw [hsum]
          _ = k * c * b + b := by ring
      exact ih c b k (by omega) hc0 hb e'

/-- The two roots `x < y` of `t² + t + 1` modulo `p` with `Φ(x) = 3 p R`, `Φ(y) = 3 p x S`. -/
theorem h1_split {p x y R S : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hx0 : 0 < x) (hx3 : x % 3 = 1)
    (hy3 : y % 3 = 1) (hxy : x < y) (ex : x ^ 2 + x + 1 = 3 * p * R)
    (ey : y ^ 2 + y + 1 = 3 * p * x * S) :
    ∃ m K : ℕ, 0 < m ∧ 0 < K ∧
      ((x + y + 1 = 3 * p * m ∧ m * y + R = x * S + m * x ∧ x * K + m * R = m ^ 2 + R ^ 2 ∧
          R * S + 2 * m * R = m ^ 2 * x + m ^ 2 + K) ∨
        (y = x + 3 * p * m ∧ x * S = R + m * (y + x + 1) ∧ x * K = m ^ 2 + m * R + R ^ 2 ∧
          R * S = m ^ 2 * x + m ^ 2 + 2 * m * R + K)) := by
  have hpx : p ∣ x ^ 2 + x + 1 := ⟨3 * R, by rw [ex]; ring⟩
  have hpy : p ∣ y ^ 2 + y + 1 := ⟨3 * x * S, by rw [ey]; ring⟩
  have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hx0' : (0 : ℤ) < x := by exact_mod_cast hx0
  have hX : (x : ℤ) ^ 2 + x + 1 = 3 * p * R := by exact_mod_cast ex
  have hY : (y : ℤ) ^ 2 + y + 1 = 3 * p * x * S := by exact_mod_cast ey
  rcases (Nat.Prime.dvd_mul hp).1 (two_roots_dvd hxy hpx hpy) with h1 | h1
  · -- `p ∣ y − x`
    have h3 : 3 ∣ y - x := by omega
    obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 h1
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm
        omega
      · exact h0
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hyA : y = x + 3 * p * m := by omega
    have hA : (y : ℤ) = x + 3 * p * m := by exact_mod_cast hyA
    have h3S : (3 * p : ℤ) * (x * S) = 3 * p * (R + m * (2 * x + 1) + 3 * p * m ^ 2) := by
      linear_combination (-1 : ℤ) * hY + hX + ((y : ℤ) + x + 1 + 3 * p * m) * hA
    have hXS : (x : ℤ) * S = R + m * (2 * x + 1) + 3 * p * m ^ 2 :=
      mul_left_cancel₀ (by positivity) h3S
    have hK : (x : ℤ) * ((R : ℤ) * S - m ^ 2 * x - m ^ 2 - 2 * m * R) = m ^ 2 + m * R + R ^ 2 := by
      linear_combination (R : ℤ) * hXS - (m : ℤ) ^ 2 * hX
    have hK0 : (0 : ℤ) < (R : ℤ) * S - m ^ 2 * x - m ^ 2 - 2 * m * R := by
      have h5 : (0 : ℤ) < (m : ℤ) ^ 2 + m * R + R ^ 2 := by positivity
      rw [← hK] at h5
      by_contra hn
      push_neg at hn
      nlinarith
    obtain ⟨K, hKn⟩ := Int.eq_ofNat_of_zero_le hK0.le
    refine ⟨m, K, hm0, ?_, Or.inr ⟨hyA, ?_, ?_, ?_⟩⟩
    · have : (0 : ℤ) < K := by rw [← hKn]; exact hK0
      exact_mod_cast this
    · have : (x : ℤ) * S = R + m * (y + x + 1) := by linear_combination hXS - (m : ℤ) * hA
      exact_mod_cast this
    · have : (x : ℤ) * K = m ^ 2 + m * R + R ^ 2 := by rw [← hKn]; exact hK
      exact_mod_cast this
    · have : (R : ℤ) * S = m ^ 2 * x + m ^ 2 + 2 * m * R + K := by rw [← hKn]; ring
      exact_mod_cast this
  · -- `p ∣ y + x + 1`
    have h3 : 3 ∣ y + x + 1 := by omega
    obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h3 h1
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm
        omega
      · exact h0
    have hm0' : (0 : ℤ) < m := by exact_mod_cast hm0
    have hyB : x + y + 1 = 3 * p * m := by omega
    have hB : (x : ℤ) + y + 1 = 3 * p * m := by exact_mod_cast hyB
    have h3S : (3 * p : ℤ) * (x * S) = 3 * p * (3 * p * m ^ 2 - m * (2 * x + 1) + R) := by
      linear_combination (-1 : ℤ) * hY + hX + ((y : ℤ) - x + 3 * p * m) * hB
    have hXS : (x : ℤ) * S = 3 * p * m ^ 2 - m * (2 * x + 1) + R :=
      mul_left_cancel₀ (by positivity) h3S
    have hK : (x : ℤ) * ((R : ℤ) * S + 2 * m * R - m ^ 2 * x - m ^ 2) = m ^ 2 - m * R + R ^ 2 := by
      linear_combination (R : ℤ) * hXS - (m : ℤ) ^ 2 * hX
    have hK0 : (0 : ℤ) < (R : ℤ) * S + 2 * m * R - m ^ 2 * x - m ^ 2 := by
      have h5 : (0 : ℤ) < (m : ℤ) ^ 2 - m * R + R ^ 2 := by
        nlinarith [sq_nonneg ((m : ℤ) - R), sq_nonneg (R : ℤ), mul_pos hm0' hm0']
      rw [← hK] at h5
      by_contra hn
      push_neg at hn
      nlinarith
    obtain ⟨K, hKn⟩ := Int.eq_ofNat_of_zero_le hK0.le
    refine ⟨m, K, hm0, ?_, Or.inl ⟨hyB, ?_, ?_, ?_⟩⟩
    · have : (0 : ℤ) < K := by rw [← hKn]; exact hK0
      exact_mod_cast this
    · have : (m : ℤ) * y + R = x * S + m * x := by
        linear_combination (-1 : ℤ) * hXS + (m : ℤ) * hB
      exact_mod_cast this
    · have : (x : ℤ) * K + m * R = m ^ 2 + R ^ 2 := by rw [← hKn]; linear_combination hK
      exact_mod_cast this
    · have : (R : ℤ) * S + 2 * m * R = m ^ 2 * x + m ^ 2 + K := by rw [← hKn]; ring
      exact_mod_cast this

/-- `x + y + 1 = 3 p`: then `x ∣ R² − R + 1` and `R ∣ Φ(x)` put `(x, R)` on the chain
`x² + R² + x − R + 1 = 3 x R`, and `S = 1`. -/
theorem h1_split_one {p x y R S K : ℕ} (hxp : x.Prime) (ex : x ^ 2 + x + 1 = 3 * p * R)
    (hy : y + R = x * S + x) (hK : x * K + R = 1 + R ^ 2) (hRS : R * S + 2 * R = x + 1 + K) :
    S = 1 ∧ y + R = 2 * x ∧ 3 * p + R = 3 * x + 1 ∧ x ^ 2 + R ^ 2 + x + 1 = 3 * x * R + R := by
  have hx0 := hxp.pos
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0, mul_zero] at ex
      omega
    · exact h0
  have hxR : ¬ x ∣ R := by
    intro hd
    have h1 : x ∣ x ^ 2 + x + 1 := by rw [ex]; exact Dvd.dvd.mul_left hd _
    have h2 : x ∣ 1 := by
      have h3 : x ^ 2 + x + 1 = x * (x + 1) + 1 := by ring
      rw [h3] at h1
      exact (Nat.dvd_add_right (dvd_mul_right x _)).1 h1
    exact hxp.one_lt.ne' (Nat.dvd_one.1 h2)
  have hcop : Nat.Coprime x R := (Nat.Prime.coprime_iff_not_dvd hxp).2 hxR
  have hN : R * (3 * p + R) = x * (x + 1 + K) + R := by
    calc R * (3 * p + R) = (x ^ 2 + x + 1) + R ^ 2 := by rw [ex]; ring
      _ = x ^ 2 + x + (1 + R ^ 2) := by ring
      _ = x ^ 2 + x + (x * K + R) := by rw [hK]
      _ = x * (x + 1 + K) + R := by ring
  have hRd : R ∣ x * (x + 1 + K) := by
    have h1 : R ∣ x * (x + 1 + K) + R := ⟨3 * p + R, hN.symm⟩
    exact (Nat.dvd_add_left (dvd_refl R)).1 h1
  have hxd : x ∣ x * (x + 1 + K) := dvd_mul_right x _
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hxd hRd
  have e3 : x ^ 2 + R ^ 2 + x + 1 = k * x * R + R := by
    calc x ^ 2 + R ^ 2 + x + 1 = (x ^ 2 + x + 1) + R ^ 2 := by ring
      _ = 3 * p * R + R ^ 2 := by rw [ex]
      _ = R * (3 * p + R) := by ring
      _ = x * (x + 1 + K) + R := hN
      _ = k * x * R + R := by rw [hk]; ring
  have hk3 : k = 3 := vieta_three (x + R) x R k le_rfl hx0 hR0 e3
  subst hk3
  have h1 : x + 1 + K = 3 * R := by
    have : x * (x + 1 + K) = x * (3 * R) := by rw [hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hx0 this
  have h2 : 3 * p + R = 3 * x + 1 := by
    have : R * (3 * p + R) = R * (3 * x + 1) := by rw [hN, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hR0 this
  have hS : S = 1 := by
    have : R * S = R * 1 := by omega
    exact Nat.eq_of_mul_eq_mul_left hR0 this
  subst hS
  exact ⟨rfl, by omega, h2, e3⟩

/-- On the Vieta chain `x² + y² + x + y + 1 = 5 x y` with `3 R_x = 5x − y − 1` and
`Φ(y) = 3 p^v x S`: `3 p^v S = 5y − x − 1` and `9 p^v R_x S = x y + x + y + 6`. -/
theorem yx_vieta {p x y v Rx S : ℕ} (hx0 : 0 < x) (hV : x ^ 2 + y ^ 2 + x + y + 1 = x * y * 5)
    (hR : 3 * Rx + y + 1 = 5 * x) (ey : y ^ 2 + y + 1 = 3 * p ^ v * x * S) :
    3 * p ^ v * S + x + 1 = 5 * y ∧ 9 * p ^ v * (Rx * S) = x * y + x + y + 6 := by
  have h1 : 3 * p ^ v * S + x + 1 = 5 * y := by
    have : x * (3 * p ^ v * S + x + 1) = x * (5 * y) := by
      calc x * (3 * p ^ v * S + x + 1) = 3 * p ^ v * x * S + x ^ 2 + x := by ring
        _ = y ^ 2 + y + 1 + x ^ 2 + x := by rw [← ey]
        _ = x ^ 2 + y ^ 2 + x + y + 1 := by ring
        _ = x * y * 5 := hV
        _ = x * (5 * y) := by ring
    exact Nat.eq_of_mul_eq_mul_left hx0 this
  refine ⟨h1, ?_⟩
  have hR' : (3 * Rx : ℤ) + y + 1 = 5 * x := by exact_mod_cast hR
  have h1' : (3 * p ^ v * S : ℤ) + x + 1 = 5 * y := by exact_mod_cast h1
  have hV' : (x : ℤ) ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 := by exact_mod_cast hV
  have : (9 * p ^ v * (Rx * S) : ℤ) = x * y + x + y + 6 := by
    linear_combination (3 * p ^ v * S : ℤ) * hR' + (5 * (x : ℤ) - y - 1) * h1' - 5 * hV'
  exact_mod_cast this

/-- `v = 1`: the σ bound leaves `S ≤ 8`. -/
theorem vieta_bound_one {p x y Rx S : ℕ} (hp : 0 < p) (hx0 : 0 < x) (hy0 : 0 < y)
    (hyx : y < 5 * x) (h1 : 3 * p * S + x + 1 = 5 * y)
    (hW : 9 * p * (Rx * S) = x * y + x + y + 6) (hσ : 7 * (p + 1) * (Rx * S) < 4 * p ^ 2) :
    S ≤ 8 := by
  have hA : 7 * (p + 1) * (x * y + x + y + 6) < 36 * p ^ 3 := by
    calc 7 * (p + 1) * (x * y + x + y + 6) = 7 * (p + 1) * (9 * p * (Rx * S)) := by rw [hW]
      _ = 9 * p * (7 * (p + 1) * (Rx * S)) := by ring
      _ < 9 * p * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hσ (by omega)
      _ = 36 * p ^ 3 := by ring
  have hB : p * (7 * (x * y)) < p * (36 * p ^ 2) := by
    have : p * (7 * (x * y)) ≤ 7 * (p + 1) * (x * y + x + y + 6) := by nlinarith
    calc p * (7 * (x * y)) ≤ 7 * (p + 1) * (x * y + x + y + 6) := this
      _ < 36 * p ^ 3 := hA
      _ = p * (36 * p ^ 2) := by ring
  have hB' : 7 * (x * y) < 36 * p ^ 2 := Nat.lt_of_mul_lt_mul_left hB
  have hC : 3 * p * S < 5 * y := by omega
  have hC2 : (3 * p * S) * (3 * p * S) < (5 * y) * (5 * y) := Nat.mul_self_lt_mul_self hC
  have hD : y * (7 * x * (S * S)) < y * (100 * y) := by
    have h2 : 7 * (x * y) * (S * S) ≤ 36 * p ^ 2 * (S * S) :=
      Nat.mul_le_mul_right _ hB'.le
    have h3 : 36 * p ^ 2 * (S * S) = 4 * ((3 * p * S) * (3 * p * S)) := by ring
    calc y * (7 * x * (S * S)) = 7 * (x * y) * (S * S) := by ring
      _ ≤ 36 * p ^ 2 * (S * S) := h2
      _ = 4 * ((3 * p * S) * (3 * p * S)) := h3
      _ < 4 * ((5 * y) * (5 * y)) := by omega
      _ = y * (100 * y) := by ring
  have hE : 7 * x * (S * S) < 100 * y := Nat.lt_of_mul_lt_mul_left hD
  have hF : x * (7 * (S * S)) < x * 500 := by
    calc x * (7 * (S * S)) = 7 * x * (S * S) := by ring
      _ < 100 * y := hE
      _ < 100 * (5 * x) := by omega
      _ = x * 500 := by ring
  have hG : 7 * (S * S) < 500 := Nat.lt_of_mul_lt_mul_left hF
  by_contra hS
  have h9 : 9 ≤ S := by omega
  have : 81 ≤ S * S := by nlinarith
  omega

/-- `v = 2`: the σ bound leaves `p ≤ 70`. -/
theorem vieta_bound_two {p x y Rx S : ℕ} (hp : 0 < p) (hx0 : 0 < x) (hy0 : 0 < y)
    (hyx : y < 5 * x) (hS0 : 0 < S) (h1 : 3 * p ^ 2 * S + x + 1 = 5 * y)
    (hW : 9 * p ^ 2 * (Rx * S) = x * y + x + y + 6) (hσ : 7 * (p + 1) * (Rx * S) < 4 * p ^ 2) :
    p ≤ 70 := by
  have hA : 7 * (p + 1) * (x * y + x + y + 6) < 36 * (p ^ 2 * p ^ 2) := by
    calc 7 * (p + 1) * (x * y + x + y + 6) = 7 * (p + 1) * (9 * p ^ 2 * (Rx * S)) := by rw [hW]
      _ = 9 * p ^ 2 * (7 * (p + 1) * (Rx * S)) := by ring
      _ < 9 * p ^ 2 * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hσ (by positivity)
      _ = 36 * (p ^ 2 * p ^ 2) := by ring
  have hC : 3 * p ^ 2 < 5 * y := by
    have : 3 * p ^ 2 ≤ 3 * p ^ 2 * S := Nat.le_mul_of_pos_right _ hS0
    omega
  have hC2 : (3 * p ^ 2) * (3 * p ^ 2) < (5 * y) * (5 * y) := Nat.mul_self_lt_mul_self hC
  have hD : y * (7 * (p + 1) * x) < y * (100 * y) := by
    have h2 : 7 * (p + 1) * (x * y) ≤ 7 * (p + 1) * (x * y + x + y + 6) := by nlinarith
    calc y * (7 * (p + 1) * x) = 7 * (p + 1) * (x * y) := by ring
      _ ≤ 7 * (p + 1) * (x * y + x + y + 6) := h2
      _ < 36 * (p ^ 2 * p ^ 2) := hA
      _ = 4 * ((3 * p ^ 2) * (3 * p ^ 2)) := by ring
      _ < 4 * ((5 * y) * (5 * y)) := by omega
      _ = y * (100 * y) := by ring
  have hE : 7 * (p + 1) * x < 100 * y := Nat.lt_of_mul_lt_mul_left hD
  have hF : x * (7 * (p + 1)) < x * 500 := by
    calc x * (7 * (p + 1)) = 7 * (p + 1) * x := by ring
      _ < 100 * y := hE
      _ < 100 * (5 * x) := by omega
      _ = x * 500 := by ring
  have hG : 7 * (p + 1) < 500 := Nat.lt_of_mul_lt_mul_left hF
  omega

/-- The Vieta chain below `2484`: if `x < y` and `x² + y² + x + y + 1 = 5 x y`, then `x` is one of
`1, 3, 13, 61, 291, 1393` (descent `(x, y) ↦ (5x − y − 1, x)`). -/
theorem vieta_small : ∀ x y : ℕ, x < y → x ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 → x ≤ 2484 →
    x = 1 ∨ x = 3 ∨ x = 13 ∨ x = 61 ∨ x = 291 ∨ x = 1393 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hxy hV hx
    rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with h0 | h1 | h2
    · subst h0
      simp at hV
    · exact Or.inl h1
    · have hy5 : y < 5 * x := by nlinarith
      obtain ⟨z, hz⟩ : ∃ z, z + y + 1 = 5 * x := ⟨5 * x - y - 1, by omega⟩
      have h3 : y * (z + y + 1) = y * (5 * x) := by rw [hz]
      have hzy : z * y = x ^ 2 + x + 1 := by linarith [h3, hV]
      have hz0 : 0 < z := by
        rcases Nat.eq_zero_or_pos z with h | h
        · rw [h, zero_mul] at hzy
          omega
        · exact h
      have hzx : z < x := by
        by_contra h0
        rcases eq_or_lt_of_le (not_lt.mp h0) with h | h
        · rw [← h] at hzy
          have h4 : x ∣ 1 := by
            have h5 : x ∣ x * y := dvd_mul_right x y
            rw [hzy, show x ^ 2 + x + 1 = x * (x + 1) + 1 by ring] at h5
            exact (Nat.dvd_add_right (dvd_mul_right x _)).1 h5
          have := Nat.le_of_dvd (by norm_num) h4
          omega
        · have h5 : (x + 1) * (x + 1) ≤ z * y := Nat.mul_le_mul h hxy
          nlinarith
      have h4 : z * (z + y + 1) = z * (5 * x) := by rw [hz]
      have hV' : z ^ 2 + x ^ 2 + z + x + 1 = z * x * 5 := by linarith [h4, hzy]
      have hzl := ih z hzx x hzx hV' (by omega)
      have hV'' : ((z : ℕ) : ℤ) ^ 2 + (x : ℤ) ^ 2 + z + x + 1 = z * x * 5 := by exact_mod_cast hV'
      rcases hzl with rfl | rfl | rfl | rfl | rfl | rfl
      · have h5 : ((x : ℤ) - 1) * ((x : ℤ) - 3) = 0 := by push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega
      · have h5 : ((x : ℤ) - 1) * ((x : ℤ) - 13) = 0 := by
          push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega
      · have h5 : ((x : ℤ) - 3) * ((x : ℤ) - 61) = 0 := by
          push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega
      · have h5 : ((x : ℤ) - 13) * ((x : ℤ) - 291) = 0 := by
          push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega
      · have h5 : ((x : ℤ) - 61) * ((x : ℤ) - 1393) = 0 := by
          push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega
      · have h5 : ((x : ℤ) - 291) * ((x : ℤ) - 6673) = 0 := by
          push_cast at hV''; linear_combination hV''
        rcases mul_eq_zero.1 h5 with h | h <;> omega

/-- The first child with `p ∤ Φ(x)`, `y ∣ Φ(x)`, `x ∣ Φ(y)` and `x ∣ Φ(q)` for some `q ∈ B`:
`Φ(y) = 3 p x R_y` (`v = 2` is impossible: `p ≤ 70` forces `x ≤ 2484`, and on the Vieta chain
only `(13, 61)` remains, with `Φ(61) = 3 · 13 · 97`), `9 p R_x R_y = x y + x + y + 6` and
`R_y ∈ {1, 7}`. -/
theorem h1_yx_vieta {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : p ∣ y ^ 2 + y + 1) (hpx : ¬ p ∣ x ^ 2 + x + 1) (hyx : y ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hqx : ∃ q ∈ B, x ∣ q ^ 2 + q + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ Rx Ry : ℕ, 3 * Rx + y + 1 = 5 * x ∧ y ^ 2 + y + 1 = 3 * p * x * Ry ∧
      3 * p * Ry + x + 1 = 5 * y ∧ 9 * p * (Rx * Ry) = x * y + x + y + 6 ∧ (Ry = 1 ∨ Ry = 7) := by
  obtain ⟨u, v, d, c, Rx, Ry, ex, ey, hv1, huv, hd2, hc2, -, hpRy, hyRx, hxRy, h3R, hRR, -⟩ :=
    h1_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hcop hnp e
  have hx7 := seven_le_of_prime_mod_three hxp hx3
  have hy7 := seven_le_of_prime_mod_three hy hy3
  have hx2 : x ≠ 2 := by omega
  have hx0 := hxp.pos
  have hy0 := hy.pos
  have hcopy : ∀ s, s.Prime → s ∣ (∏ q ∈ B, q) * (x * y) → ¬ s ∣ h := fun s hs hsw hsh =>
    hs.ne_one ((Nat.coprime_self s).1 (Nat.Coprime.coprime_dvd_right hsw
      (Nat.Coprime.coprime_dvd_left hsh hcop)))
  have hxh : ¬ x ∣ h := hcopy x hxp (Dvd.dvd.mul_left (dvd_mul_right x y) _)
  have hpx' : p ≠ x := fun h' => hnp (by
    rw [h']
    exact Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero)
  have hxb : ¬ x ∣ ∏ q ∈ B, q := not_dvd_prodB hB hxp (by omega)
  -- `u = 0`, `d = 1`
  have hu : u = 0 := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · exact h0
    · exfalso
      apply hpx
      rw [ex]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self p h0.ne') _) 3
  subst hu
  have hRx0 : 1 ≤ Rx := by
    rcases Nat.eq_zero_or_pos Rx with h0 | h0
    · rw [h0, mul_zero, mul_zero, mul_zero] at ex
      omega
    · exact h0
  have hlt : x ^ 2 + x + 1 < y ^ 2 := by nlinarith
  have hd : d = 1 := by
    rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with h0 | h0 | h0
    · exfalso
      rw [h0, pow_zero, pow_zero, one_mul, one_mul] at ex
      rw [ex] at hyx
      rcases (Nat.Prime.dvd_mul hy).1 hyx with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1
        omega
      · exact hyRx h1
    · exact h0
    · exfalso
      have h1 : y ^ 2 ≤ y ^ d := Nat.pow_le_pow_right hy.pos h0
      have h2 : y ^ d ≤ y ^ d * Rx := Nat.le_mul_of_pos_right _ hRx0
      have h3 : x ^ 2 + x + 1 = 3 * (y ^ d * Rx) := by rw [ex]; ring
      omega
  subst hd
  have ex' : x ^ 2 + x + 1 = 3 * y * Rx := by rw [ex]; ring
  -- `c = 1`
  have hc1 : 1 ≤ c := by
    by_contra hc0
    have hc : c = 0 := by omega
    rw [hc, pow_zero, one_mul] at ey
    rw [ey] at hxY
    rcases (Nat.Prime.dvd_mul hxp).1 hxY with h1 | h1
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
    · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h2)).symm
      · exact hxRy h2
  have hc : c = 1 := by
    by_contra hc
    have hc2' : 2 ≤ c := by omega
    obtain ⟨q, hq, hxq⟩ := hqx
    have h3 : x ^ 3 ∣ (∏ q ∈ B, (q ^ 2 + q + 1)) * (y ^ 2 + y + 1) := by
      have hxX : x ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := hxq.trans (Finset.dvd_prod_of_mem _ hq)
      have hx2y : x ^ 2 ∣ y ^ 2 + y + 1 := by
        rw [ey]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow x hc2') Ry) _) 3
      rw [show x ^ 3 = x * x ^ 2 by ring]
      exact Nat.mul_dvd_mul hxX hx2y
    have h4 : x ^ 3 ∣ 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
      rw [e]
      exact h3.trans ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (x ^ 2 + x + 1),
        by ring⟩
    rw [show 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      x ^ 2 * (4 * a (h ^ 2) * (p ^ 2 * (∏ q ∈ B, q) ^ 2 * y ^ 2)) by ring] at h4
    refine not_cube_dvd hxp hx2 hxh ?_ h4
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h6 | h6
    · rcases (Nat.Prime.dvd_mul hxp).1 h6 with h7 | h7
      · exact hpx' ((Nat.prime_dvd_prime_iff_eq hxp hp).1 (hxp.dvd_of_dvd_pow h7)).symm
      · exact hxb (hxp.dvd_of_dvd_pow h7)
    · have := (Nat.prime_dvd_prime_iff_eq hxp hy).1 (hxp.dvd_of_dvd_pow h6)
      omega
  subst hc
  have ey' : y ^ 2 + y + 1 = 3 * p ^ v * x * Ry := by rw [ey]; ring
  -- Vieta
  have hcxy : Nat.Coprime x y := (Nat.coprime_primes hxp hy).2 hxy.ne
  have hdx : x ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = x * (x + 1) + (y ^ 2 + y + 1) := by ring
    rw [h]
    exact dvd_add (dvd_mul_right x _) hxY
  have hdy : y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    have h : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x + 1) + y * (y + 1) := by ring
    rw [h]
    exact dvd_add hyx (dvd_mul_right y _)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcxy hdx hdy
  have h5 : k = 5 := vieta_five (x + y) x y k le_rfl hx0 hy0 (by rw [hk]; ring)
  subst h5
  have hV : x ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 := by rw [hk]
  have hR : 3 * Rx + y + 1 = 5 * x := by
    have h : y * (3 * Rx + y + 1) = y * (5 * x) := by
      calc y * (3 * Rx + y + 1) = 3 * y * Rx + y ^ 2 + y := by ring
        _ = (x ^ 2 + x + 1) + y ^ 2 + y := by rw [ex']
        _ = x ^ 2 + y ^ 2 + x + y + 1 := by ring
        _ = x * y * 5 := hV
        _ = y * (5 * x) := by ring
    exact Nat.eq_of_mul_eq_mul_left hy0 h
  obtain ⟨h1, hW⟩ := yx_vieta hx0 hV hR ey'
  have hσ := sigma_bound hh hshape hp hj hB e hRR h3R
  have hyx5 : y < 5 * x := by omega
  have hRy0 : 0 < Ry := by
    rcases Nat.eq_zero_or_pos Ry with h0 | h0
    · rw [h0, mul_zero] at ey'
      omega
    · exact h0
  have hv2 : v = 1 ∨ v = 2 := by omega
  rcases hv2 with hv | hv
  · subst hv
    rw [pow_one] at h1 hW ey'
    refine ⟨Rx, Ry, hR, ey', h1, hW, ?_⟩
    have h8 := vieta_bound_one hp.pos hx0 hy0 hyx5 h1 hW hσ
    have hRyd : Ry ∣ y ^ 2 + y + 1 := ⟨3 * p * x, by rw [ey']; ring⟩
    have hodd : ¬ 2 ∣ Ry := by
      intro h2
      have h3 : 2 ∣ y ^ 2 + y + 1 := h2.trans hRyd
      have h4 : y ^ 2 + y + 1 = y * (y + 1) + 1 := by ring
      rw [h4] at h3
      have h5 : 2 ∣ y * (y + 1) := even_iff_two_dvd.1 (Nat.even_mul_succ_self y)
      omega
    have h3 : ¬ 3 ∣ Ry := fun h3 => h3R (h3.mul_left Rx)
    have h5 : ¬ 5 ∣ Ry := fun h5 =>
      not_dvd_phi_of_mod_three_eq_two (by norm_num : Nat.Prime 5) (by norm_num) (h5.trans hRyd)
    interval_cases Ry <;> omega
  · -- `v = 2` is impossible: `p ≤ 70`, so `x ≤ 2484`, and the Vieta chain leaves `(13, 61)`
    exfalso
    subst hv
    have hp70 := vieta_bound_two hp.pos hx0 hy0 hyx5 hRy0 h1 hW hσ
    have hp19 : 19 ≤ p := by omega
    have hA : 7 * (p + 1) * (x * y + x + y + 6) < 36 * (p ^ 2 * p ^ 2) := by
      calc 7 * (p + 1) * (x * y + x + y + 6) = 7 * (p + 1) * (9 * p ^ 2 * (Rx * Ry)) := by
            rw [hW]
        _ = 9 * p ^ 2 * (7 * (p + 1) * (Rx * Ry)) := by ring
        _ < 9 * p ^ 2 * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hσ (by positivity)
        _ = 36 * (p ^ 2 * p ^ 2) := by ring
    have h2 : p ^ 2 ≤ 4900 := by
      calc p ^ 2 = p * p := by ring
        _ ≤ 70 * 70 := Nat.mul_le_mul hp70 hp70
        _ = 4900 := by norm_num
    have hp4 : p ^ 2 * p ^ 2 ≤ 24010000 := by
      calc p ^ 2 * p ^ 2 ≤ 4900 * 4900 := Nat.mul_le_mul h2 h2
        _ = 24010000 := by norm_num
    have hxy2 : 140 * (x * y) < 864360000 := by
      have h3 : 140 * (x * y) ≤ 7 * (p + 1) * (x * y + x + y + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      calc 140 * (x * y) ≤ 7 * (p + 1) * (x * y + x + y + 6) := h3
        _ < 36 * (p ^ 2 * p ^ 2) := hA
        _ ≤ 36 * 24010000 := Nat.mul_le_mul_left 36 hp4
        _ = 864360000 := by norm_num
    have hxx : x * x < x * y := Nat.mul_lt_mul_of_pos_left hxy hx0
    have hx2484 : x ≤ 2484 := by
      by_contra hc
      have h5 : 2485 * 2485 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
      omega
    rcases vieta_small x y hxy hV hx2484 with h | h | h | h | h | h <;> subst h
    · exact absurd hxp (by norm_num)
    · omega
    · have hV' : ((13 : ℕ) : ℤ) ^ 2 + (y : ℤ) ^ 2 + 13 + y + 1 = 13 * y * 5 := by exact_mod_cast hV
      have h5 : ((y : ℤ) - 3) * ((y : ℤ) - 61) = 0 := by push_cast at hV'; linear_combination hV'
      have hy61 : y = 61 := by rcases mul_eq_zero.1 h5 with h | h <;> omega
      subst hy61
      obtain ⟨k, hk⟩ := hpy
      norm_num at hk
      have : p = 19 ∨ p = 43 ∨ p = 67 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    · have hV' : ((61 : ℕ) : ℤ) ^ 2 + (y : ℤ) ^ 2 + 61 + y + 1 = 61 * y * 5 := by exact_mod_cast hV
      have h5 : ((y : ℤ) - 13) * ((y : ℤ) - 291) = 0 := by
        push_cast at hV'; linear_combination hV'
      rcases mul_eq_zero.1 h5 with h | h <;> omega
    · omega
    · exact absurd hxp (by norm_num)

/-- Every solution `x < y` of `x² + y² + x + y + 1 = 5 x y` is `≡ (1, 1), (1, 3), (3, 1), (3, 13),
(13, 3)` or `(13, 13)` modulo `24` (the chain `1, 1, 3, 13, 61, 291, …` has period `6`
modulo `24`). -/
theorem vieta_mod24 : ∀ x y : ℕ, x < y → x ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 →
    (x % 24 = 1 ∧ y % 24 = 1) ∨ (x % 24 = 1 ∧ y % 24 = 3) ∨ (x % 24 = 3 ∧ y % 24 = 1) ∨
      (x % 24 = 3 ∧ y % 24 = 13) ∨ (x % 24 = 13 ∧ y % 24 = 3) ∨
        (x % 24 = 13 ∧ y % 24 = 13) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hxy hV
    rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with h0 | h1 | h2
    · subst h0
      simp at hV
    · subst h1
      have hV' : ((1 : ℕ) : ℤ) ^ 2 + (y : ℤ) ^ 2 + 1 + y + 1 = 1 * y * 5 := by exact_mod_cast hV
      have h5 : ((y : ℤ) - 1) * ((y : ℤ) - 3) = 0 := by push_cast at hV'; linear_combination hV'
      rcases mul_eq_zero.1 h5 with h | h <;> omega
    · have hy5 : y < 5 * x := by nlinarith
      obtain ⟨z, hz⟩ : ∃ z, z + y + 1 = 5 * x := ⟨5 * x - y - 1, by omega⟩
      have h3 : y * (z + y + 1) = y * (5 * x) := by rw [hz]
      have hzy : z * y = x ^ 2 + x + 1 := by linarith [h3, hV]
      have hz0 : 0 < z := by
        rcases Nat.eq_zero_or_pos z with h | h
        · rw [h, zero_mul] at hzy
          omega
        · exact h
      have hzx : z < x := by
        by_contra h0
        rcases eq_or_lt_of_le (not_lt.mp h0) with h | h
        · rw [← h] at hzy
          have h4 : x ∣ 1 := by
            have h5 : x ∣ x * y := dvd_mul_right x y
            rw [hzy, show x ^ 2 + x + 1 = x * (x + 1) + 1 by ring] at h5
            exact (Nat.dvd_add_right (dvd_mul_right x _)).1 h5
          have := Nat.le_of_dvd (by norm_num) h4
          omega
        · have h5 : (x + 1) * (x + 1) ≤ z * y := Nat.mul_le_mul h hxy
          nlinarith
      have h4 : z * (z + y + 1) = z * (5 * x) := by rw [hz]
      have hV' : z ^ 2 + x ^ 2 + z + x + 1 = z * x * 5 := by linarith [h4, hzy]
      rcases ih z hzx x hzx hV' with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ |
          ⟨h1, h3⟩
      · exact Or.inr (Or.inl ⟨h3, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩)))
      · exact Or.inl ⟨h3, by omega⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by omega⟩))))

/-- The first child with `p ∤ Φ(x)`, `y ∣ Φ(x)`, `x ∣ Φ(y)` and `x ∣ Φ(q)` for a `q ∈ B` is
impossible: the next term `3 p R_y = 5 y − x − 1` of the Vieta chain is `≡ 3 (mod 24)`, so
`p R_y ≡ 1 (mod 8)`, while `p ≡ 3 (mod 8)` and `R_y ∈ {1, 7}`. -/
theorem close_h1_yx_vieta {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : p ∣ y ^ 2 + y + 1) (hpx : ¬ p ∣ x ^ 2 + x + 1) (hyx : y ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hqx : ∃ q ∈ B, x ∣ q ^ 2 + q + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : False := by
  obtain ⟨Rx, Ry, -, ey, h1, -, hRy⟩ := h1_yx_vieta hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3
    hxy hpy hpx hyx hxY hqx hcop hnp e
  have h5 : x * (3 * p * Ry + x + 1) = x * (5 * y) := by rw [h1]
  have hV : x ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 := by
    calc x ^ 2 + y ^ 2 + x + y + 1 = (y ^ 2 + y + 1) + x * x + x := by ring
      _ = 3 * p * x * Ry + x * x + x := by rw [ey]
      _ = x * (3 * p * Ry + x + 1) := by ring
      _ = x * (5 * y) := h5
      _ = x * y * 5 := by ring
  have hm := vieta_mod24 x y hxy hV
  rcases hRy with rfl | rfl <;> omega

theorem sigma_sq_split {h r : ℕ} (hr : r.Prime) (hh0 : h ≠ 0) :
    sigma 1 (h ^ 2) = sigma 1 (r ^ (2 * h.factorization r)) *
      sigma 1 ((h / r ^ h.factorization r) ^ 2) := by
  have h2 : h ^ 2 = r ^ (2 * h.factorization r) * (h / r ^ h.factorization r) ^ 2 := by
    calc h ^ 2 = (r ^ h.factorization r * (h / r ^ h.factorization r)) ^ 2 := by
          rw [Nat.ordProj_mul_ordCompl_eq_self]
      _ = r ^ (2 * h.factorization r) * (h / r ^ h.factorization r) ^ 2 := by ring
  have hc : Nat.Coprime (r ^ (2 * h.factorization r)) ((h / r ^ h.factorization r) ^ 2) :=
    Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hr hh0))
  rw [h2]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc

theorem p_supply_one {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hpx2 : ¬ p ^ 2 ∣ x ^ 2 + x + 1) (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    (¬ p ∣ ∏ q ∈ B, (q ^ 2 + q + 1) ∧ ¬ p ^ 2 ∣ sigma 1 (h ^ 2) ∧
        ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ p ∣ sigma 1 (r ^ (2 * h.factorization r)) ∧
          ¬ p ^ 2 ∣ sigma 1 (r ^ (2 * h.factorization r)) ∧
          ¬ p ∣ sigma 1 ((h / r ^ h.factorization r) ^ 2)) ∨
      (¬ p ∣ sigma 1 (h ^ 2) ∧ ¬ p ^ 2 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) ∧
        ∃ q ∈ B, p ∣ q ^ 2 + q + 1 ∧ ¬ p ^ 2 ∣ q ^ 2 + q + 1 ∧
          ¬ p ∣ ∏ q' ∈ B.erase q, (q' ^ 2 + q' + 1)) := by
  have hp2 : p ^ 2 ∣ ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) *
      (sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1)) := by
    refine ⟨4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2, ?_⟩
    calc ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) *
          (sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1))
        = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by ring
      _ = 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := e.symm
      _ = p ^ 2 * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by ring
  have hpp1 : ¬ p ∣ p + 1 := fun hd =>
    hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl p)).1 hd))
  have hpM := not_dvd_mersenne hp hp8 hj
  have hc1 : Nat.Coprime (p ^ 2) ((p + 1) * (2 ^ (j + 2) - 1) * (y ^ 2 + y + 1)) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact hpp1 h2
      · exact hpM h2
    · exact hpy h1
  have hp2' := hc1.dvd_of_dvd_mul_left hp2
  have hp3 := p_total_val hp (by omega) hnp e
  obtain ⟨w, hw⟩ := hpx
  have hpw : ¬ p ∣ w := by
    rintro ⟨w', rfl⟩
    exact hpx2 ⟨w', by rw [hw]; ring⟩
  set T := sigma 1 (h ^ 2) * (∏ q ∈ B, (q ^ 2 + q + 1)) with hT
  have hT1 : p ∣ T := by
    have h1 : p * p ∣ p * (T * w) := by
      have : p * (T * w) = T * (x ^ 2 + x + 1) := by rw [hw]; ring
      rw [this, ← pow_two]
      exact hp2'
    have h2 : p ∣ T * w := Nat.dvd_of_mul_dvd_mul_left hp.pos h1
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 hpw
  have hT2 : ¬ p ^ 2 ∣ T := by
    intro hd
    apply hp3
    have : T * (x ^ 2 + x + 1) = T * w * p := by rw [hw]; ring
    rw [this, pow_succ]
    exact Nat.mul_dvd_mul (Dvd.dvd.mul_right hd w) (dvd_refl p)
  have hh0 : h ≠ 0 := by
    obtain ⟨k, hk⟩ := hh
    omega
  by_cases hs : p ∣ sigma 1 (h ^ 2)
  · left
    have hX : ¬ p ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := fun hX => hT2 (by
      rw [hT, pow_two]
      exact Nat.mul_dvd_mul hs hX)
    have hs2 : ¬ p ^ 2 ∣ sigma 1 (h ^ 2) := fun hd => hT2 (Dvd.dvd.mul_right hd _)
    refine ⟨hX, hs2, ?_⟩
    have hs' := hs
    rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization (sigma 1)
      ArithmeticFunction.isMultiplicative_sigma (pow_ne_zero 2 hh0), Finsupp.prod] at hs'
    obtain ⟨r, hr, hrd⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hs'
    rw [Nat.support_factorization] at hr
    have hr' := Nat.mem_primeFactors.1 hr
    have hrh : r ∣ h := hr'.1.dvd_of_dvd_pow hr'.2.1
    have h5 : (h ^ 2).factorization r = 2 * h.factorization r := by
      simp [Nat.factorization_pow]
    have hrd' : p ∣ sigma 1 (r ^ (2 * h.factorization r)) := by
      rw [← h5]
      exact hrd
    have hsp := sigma_sq_split hr'.1 hh0
    refine ⟨r, hr'.1, hrh, ?_, hrd', ?_, ?_⟩
    · rintro rfl
      exact not_dvd_sigma_three _ hp (by omega) hp31 hrd'
    · intro hd
      apply hs2
      rw [hsp]
      exact Dvd.dvd.mul_right hd _
    · intro hd
      apply hs2
      rw [hsp, pow_two]
      exact Nat.mul_dvd_mul hrd' hd
  · right
    have hX : p ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := by
      rcases (Nat.Prime.dvd_mul hp).1 hT1 with h1 | h1
      · exact absurd h1 hs
      · exact h1
    have hX2 : ¬ p ^ 2 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := fun hd => hT2 (Dvd.dvd.mul_left hd _)
    refine ⟨hs, hX2, ?_⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).1 hX
    have hsplit := Finset.mul_prod_erase B (fun q => q ^ 2 + q + 1) hq
    refine ⟨q, hq, hpq, ?_, ?_⟩
    · intro hd
      apply hX2
      rw [← hsplit]
      exact Dvd.dvd.mul_right hd _
    · intro hd
      apply hX2
      rw [← hsplit, pow_two]
      exact Nat.mul_dvd_mul hpq hd

theorem mersenne_mod24 {q j : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) (hj : j % 2 = 1)
    (hd : q ∣ 2 ^ (j + 2) - 1) : q % 24 = 17 ∨ q % 24 = 23 := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
    omega
  haveI := Fact.mk hq
  have h2 : ((2 : ℕ) : ZMod q) ^ (j + 2) = 1 := by
    have h3 : ((2 ^ (j + 2) - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    have h4 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h4] at h3
    linear_combination h3
  have hsq : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ ((j + 3) / 2), ?_⟩
    have h5 : j + 3 = 2 * ((j + 3) / 2) := by omega
    have h6 : (2 : ZMod q) ^ (j + 3) = 2 := by
      have : (2 : ZMod q) ^ (j + 3) = 2 ^ (j + 2) * 2 := by ring
      rw [this]
      push_cast at h2
      rw [h2, one_mul]
    rw [← pow_two, ← pow_mul, mul_comm, ← h5, h6]
  have h7 := (ZMod.exists_sq_eq_two_iff hq2).1 hsq
  omega

-- ### Chain 12: the non-MP shape of branch H1c(ii) and the prime q

/-- Resultant of `X - 1` and `Φ(X)² + 3 Φ(X) + 36`. -/
theorem res_x {R : Type*} [CommRing R] {X Y : R} (h1 : X = 1) (hY : 3 * Y = X ^ 2 + X + 1)
    (h4 : Y ^ 2 + Y + 4 = 0) : (2 ^ 1 * 3 ^ 3 * 1 : R) = 0 := by
  linear_combination (-14 - 9 * X - 3 * X ^ 2 - X ^ 3) * h1 +
    (-(3 * Y + (X ^ 2 + X + 1) + 3)) * hY + 9 * h4

/-- Resultant of `X Φ(X) - 3` and `Φ(X)² + 3 Φ(X) + 36`. -/
theorem res_xy {R : Type*} [CommRing R] {X Y : R} (h1 : X * Y = 1) (hY : 3 * Y = X ^ 2 + X + 1)
    (h4 : Y ^ 2 + Y + 4 = 0) : (2 ^ 2 * 3 ^ 6 * 19 : R) = 0 := by
  linear_combination (3 * (-108 - 621 * X + 351 * X ^ 2 + 135 * X ^ 3)) * h1 +
    (-X * (-108 - 621 * X + 351 * X ^ 2 + 135 * X ^ 3) -
      (1377 - 216 * X - 135 * X ^ 2) * (3 * Y + (X ^ 2 + X + 1) + 3)) * hY +
    (9 * (1377 - 216 * X - 135 * X ^ 2)) * h4

/-- Resultant of `X² Φ(X) - 3` and `Φ(X)² + 3 Φ(X) + 36`. -/
theorem res_x2y {R : Type*} [CommRing R] {X Y : R} (h1 : X ^ 2 * Y = 1)
    (hY : 3 * Y = X ^ 2 + X + 1) (h4 : Y ^ 2 + Y + 4 = 0) : (2 ^ 1 * 3 ^ 6 * 1787 : R) = 0 := by
  linear_combination (3 * (-27162 + 17685 * X + 8289 * X ^ 2 + 945 * X ^ 3)) * h1 +
    (-X ^ 2 * (-27162 + 17685 * X + 8289 * X ^ 2 + 945 * X ^ 3) -
      (63099 - 6561 * X - 7344 * X ^ 2 - 945 * X ^ 3) * (3 * Y + (X ^ 2 + X + 1) + 3)) * hY +
    (9 * (63099 - 6561 * X - 7344 * X ^ 2 - 945 * X ^ 3)) * h4

/-- Modulo a prime `q ∣ p + 1`, with `Φ(x) = 3 y` and `Φ(y) = 3 p`: `3 y = Φ(x)` and
`y² + y + 4 = 0`. -/
theorem nomp_mod_q {p q x y : ℕ} (hqp : q ∣ p + 1) (hFx : x ^ 2 + x + 1 = 3 * y)
    (hFy : y ^ 2 + y + 1 = 3 * p) :
    (3 : ZMod q) * y = (x : ZMod q) ^ 2 + x + 1 ∧ (y : ZMod q) ^ 2 + y + 4 = 0 := by
  constructor
  · have h := congrArg (Nat.cast : ℕ → ZMod q) hFx
    push_cast at h
    exact h.symm
  · have h4 : y ^ 2 + y + 4 = 3 * (p + 1) := by omega
    have hd : q ∣ y ^ 2 + y + 4 := h4 ▸ Dvd.dvd.mul_left hqp 3
    have h := (ZMod.natCast_eq_zero_iff (y ^ 2 + y + 4) q).2 hd
    push_cast at h
    exact h

/-- `Φ(q) ≡ 1 (mod q)`, cast to `ZMod q`. -/
theorem phi_cast_one {q n : ℕ} (hg : q ^ 2 + q + 1 = n) : (n : ZMod q) = 1 := by
  rw [← hg]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- A prime `q ≥ 5` dividing `2^u 3^v c` divides `c`. -/
theorem dvd_of_dvd_two_three {q u v c : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hd : q ∣ 2 ^ u * 3 ^ v * c) : q ∣ c := by
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h2 | h3
    · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h2)
      omega
    · have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h3)
      omega
  · exact h

/-- `Φ(q) = x` is impossible: modulo `q`, `x ≡ 1` gives `q ∣ 54`. -/
theorem nomp_case_x {p q x y : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q ∣ p + 1)
    (hFx : x ^ 2 + x + 1 = 3 * y) (hFy : y ^ 2 + y + 1 = 3 * p) (hg : q ^ 2 + q + 1 = x) :
    False := by
  obtain ⟨hY, h4⟩ := nomp_mod_q hqp hFx hFy
  have h0 : ((2 ^ 1 * 3 ^ 3 * 1 : ℕ) : ZMod q) = 0 := by
    have h := res_x (phi_cast_one hg) hY h4
    norm_num at h ⊢
    exact h
  have hd := dvd_of_dvd_two_three hq hq5 ((ZMod.natCast_eq_zero_iff _ q).1 h0)
  exact hq.one_lt.ne' (Nat.dvd_one.1 hd)

/-- `Φ(q) = x y` is impossible: modulo `q` this gives `q ∣ 2²·3⁶·19`, but `19 ≢ 2 (mod 3)`. -/
theorem nomp_case_xy {p q x y : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2)
    (hqp : q ∣ p + 1) (hFx : x ^ 2 + x + 1 = 3 * y) (hFy : y ^ 2 + y + 1 = 3 * p)
    (hg : q ^ 2 + q + 1 = x * y) : False := by
  obtain ⟨hY, h4⟩ := nomp_mod_q hqp hFx hFy
  have h1 : (x : ZMod q) * y = 1 := by
    have h := phi_cast_one hg
    push_cast at h
    exact h
  have h0 : ((2 ^ 2 * 3 ^ 6 * 19 : ℕ) : ZMod q) = 0 := by
    have h := res_xy h1 hY h4
    norm_num at h ⊢
    exact h
  have hd := dvd_of_dvd_two_three hq hq5 ((ZMod.natCast_eq_zero_iff _ q).1 h0)
  have h19 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
  omega

/-- `Φ(q) = x²` is impossible: `q² < Φ(q) < (q + 1)²`. -/
theorem nomp_case_x2 {q x : ℕ} (hq1 : 1 ≤ q) (hg : q ^ 2 + q + 1 = x ^ 2) : False := by
  rcases le_or_gt x q with h | h
  · have : x ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · have h' : q + 1 ≤ x := h
    have : (q + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h' 2
    nlinarith

/-- `Φ(q) = x² y` is impossible: modulo `q` this gives `q ∣ 2·3⁶·1787`, so `q = 1787`, and then
`x² Φ(x) = 3 Φ(1787) = 9585471` has no solution. -/
theorem nomp_case_x2y {p q x y : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q ∣ p + 1)
    (hFx : x ^ 2 + x + 1 = 3 * y) (hFy : y ^ 2 + y + 1 = 3 * p)
    (hg : q ^ 2 + q + 1 = x ^ 2 * y) : False := by
  obtain ⟨hY, h4⟩ := nomp_mod_q hqp hFx hFy
  have h1 : (x : ZMod q) ^ 2 * y = 1 := by
    have h := phi_cast_one hg
    push_cast at h
    exact h
  have h0 : ((2 ^ 1 * 3 ^ 6 * 1787 : ℕ) : ZMod q) = 0 := by
    have h := res_x2y h1 hY h4
    norm_num at h ⊢
    exact h
  have hd := dvd_of_dvd_two_three hq hq5 ((ZMod.natCast_eq_zero_iff _ q).1 h0)
  have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hd
  subst hq'
  have h3 : x ^ 2 * (x ^ 2 + x + 1) = 9585471 := by
    have e : x ^ 2 * (x ^ 2 + x + 1) = 3 * (x ^ 2 * y) := by rw [hFx]; ring
    rw [e, ← hg]
    norm_num
  rcases le_or_gt x 55 with h | h
  · have hx2 : x ^ 2 ≤ 55 ^ 2 := Nat.pow_le_pow_left h 2
    have hF : x ^ 2 + x + 1 ≤ 55 ^ 2 + 55 + 1 := by omega
    have := Nat.mul_le_mul hx2 hF
    norm_num at this
    omega
  · have h' : 56 ≤ x := h
    have hx2 : 56 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h' 2
    have hF : 56 ^ 2 + 56 + 1 ≤ x ^ 2 + x + 1 := by omega
    have := Nat.mul_le_mul hx2 hF
    norm_num at this
    omega

/-- **Branch H1c(ii) without MP.** With `Φ(x) = 3 y`, `Φ(y) = 3 p` and a prime `q ∈ B` with
`q ∣ p + 1`, `x ∣ Φ(q)`, `p ∤ Φ(q)`, a prime `r ≠ 3` of `h` divides `Φ(q)`. -/
theorem nomp_q_witness {h p x y q D : ℕ} {B : Finset ℕ} (hp : p.Prime)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hq : q ∈ B) (hqp : q ∣ p + 1) (hxq : x ∣ q ^ 2 + q + 1) (hpq : ¬ p ∣ q ^ 2 + q + 1)
    (hFx : x ^ 2 + x + 1 = 3 * y) (hFy : y ^ 2 + y + 1 = 3 * p)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * D * (∏ q ∈ B, (q ^ 2 + q + 1)) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ q ^ 2 + q + 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  have hgX : q ^ 2 + q + 1 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) :=
    Finset.dvd_prod_of_mem (fun t => t ^ 2 + t + 1) hq
  have hdiv : (y * p) * (9 * (q ^ 2 + q + 1)) ∣
      (y * p) * ((4 * a (h ^ 2) * p * (∏ q ∈ B, q) ^ 2) * (x ^ 2 * y)) := by
    have h1 : (q ^ 2 + q + 1) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1) ∣
        4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by
      rw [e]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Dvd.dvd.mul_left hgX _) dvd_rfl) dvd_rfl
    rw [hFx, hFy] at h1
    have e1 : (q ^ 2 + q + 1) * (3 * y) * (3 * p) = (y * p) * (9 * (q ^ 2 + q + 1)) := by ring
    have e2 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
        (y * p) * ((4 * a (h ^ 2) * p * (∏ q ∈ B, q) ^ 2) * (x ^ 2 * y)) := by ring
    rw [e1, e2] at h1
    exact h1
  have hg9 := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hy.pos hp.pos) hdiv
  have hgW : q ^ 2 + q + 1 ∣ (4 * a (h ^ 2) * p * (∏ q ∈ B, q) ^ 2) * (x ^ 2 * y) :=
    (dvd_mul_left _ 9).trans hg9
  have hcopW : Nat.Coprime (q ^ 2 + q + 1) (4 * a (h ^ 2) * p * (∏ q ∈ B, q) ^ 2) := by
    apply Nat.coprime_of_dvd
    intro k hk hkg hkW
    rcases (Nat.Prime.dvd_mul hk).1 hkW with h1 | hb
    · rcases (Nat.Prime.dvd_mul hk).1 h1 with h2 | hkp
      · rcases (Nat.Prime.dvd_mul hk).1 h2 with h4 | ha
        · have h22 : k ∣ 2 ^ 2 := by norm_num; exact h4
          have hk2 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_two).1 (hk.dvd_of_dvd_pow h22)
          rw [hk2] at hkg
          exact two_not_dvd_phi q hkg
        · have hkh := prime_dvd_h_of_dvd_a hk ha
          by_cases hk3 : k = 3
          · rw [hk3] at hkg
            exact three_not_dvd_phi_of_two hq3 hkg
          · exact hno k hk hkh hk3 hkg
      · rw [(Nat.prime_dvd_prime_iff_eq hk hp).1 hkp] at hkg
        exact hpq hkg
    · have hkB := prime_mem_of_dvd_prodB hB hk (hk.dvd_of_dvd_pow hb)
      exact not_dvd_phi_of_mod_three_eq_two hk (hB k hkB).2.1 hkg
  have hgxy : q ^ 2 + q + 1 ∣ x ^ 2 * y := hcopW.dvd_of_dvd_mul_left hgW
  obtain ⟨g1, g2, hg1, hg2, hgeq⟩ := exists_dvd_and_dvd_of_dvd_mul hgxy
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hxp).1 hg1
  rcases (Nat.dvd_prime hy).1 hg2 with rfl | rfl
  · rw [mul_one] at hgeq
    interval_cases i
    · rw [pow_zero] at hgeq
      rw [hgeq] at hxq
      exact hxp.one_lt.ne' (Nat.dvd_one.1 hxq)
    · rw [pow_one] at hgeq
      exact nomp_case_x hqP hq5 hqp hFx hFy hgeq
    · exact nomp_case_x2 (by omega) hgeq
  · interval_cases i
    · rw [pow_zero, one_mul] at hgeq
      rw [hgeq] at hxq
      exact absurd ((Nat.prime_dvd_prime_iff_eq hxp hy).1 hxq) hxy.ne
    · rw [pow_one] at hgeq
      exact nomp_case_xy hqP hq5 hq3 hqp hFx hFy hgeq
    · exact nomp_case_x2y hqP hq5 hqp hFx hFy hgeq

-- ### Chain 13: the unique q of H2 modulo p

/-- **H2's `q` modulo `p`.** -/
theorem h2_q_cases {p x q : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hp3 : p % 3 = 1)
    (hx2 : x % 2 = 1) (hx3 : x % 3 = 1) (hq2 : q % 2 = 1) (hq3 : q % 3 = 2)
    (hpx : p ∣ x ^ 2 + x + 1) (hpq : p ∣ q ^ 2 + q + 1) :
    (∃ k : ℤ, (q : ℤ) - x = k * p ∧ k % 6 = 4) ∨
      (∃ k : ℤ, 0 < k ∧ (q : ℤ) + x + 1 = k * p ∧ k % 6 = 1) := by
  have h1 : (p : ℤ) ∣ (q : ℤ) ^ 2 + q + 1 := by exact_mod_cast hpq
  have h2 : (p : ℤ) ∣ (x : ℤ) ^ 2 + x + 1 := by exact_mod_cast hpx
  have hdiv : (p : ℤ) ∣ ((q : ℤ) - x) * ((q : ℤ) + x + 1) := by
    have e : ((q : ℤ) - x) * ((q : ℤ) + x + 1) = ((q : ℤ) ^ 2 + q + 1) - ((x : ℤ) ^ 2 + x + 1) := by
      ring
    rw [e]
    exact dvd_sub h1 h2
  have hp6 : (p : ℤ) % 6 = 1 := by omega
  have hmod : ∀ k : ℤ, ((p : ℤ) * k) % 6 = k % 6 := fun k => by
    rw [Int.mul_emod, hp6, one_mul, Int.emod_emod_of_dvd k (dvd_refl 6)]
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.1 hdiv with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine Or.inl ⟨k, by rw [hk]; ring, ?_⟩
    have h6 := hmod k
    rw [← hk] at h6
    omega
  · have hk0 : 0 < k := by
      by_contra hc
      push Not at hc
      have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
      linarith [hk, Int.natCast_nonneg q, Int.natCast_nonneg x]
    refine Or.inr ⟨k, hk0, by rw [hk]; ring, ?_⟩
    have h6 := hmod k
    rw [← hk] at h6
    omega

-- ### Chain 14: no mutual supply in H2, and q + x + 1 = p

set_option maxHeartbeats 400000 in
/-- **Mutual supply is impossible in H2**: `y ∤ Φ(x)`. -/
theorem h2_mutual_false {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hyx : y ∣ x ^ 2 + x + 1) : False := by
  obtain ⟨u, d, c, Rx, Ry, ex, ey, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3R, hRR⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hx7 := ge7_of_prime_mod3 hxp hx3
  have hpy' : p ≠ y := by
    intro hpy0
    apply hnp
    rw [hpy0]
    exact dvd_pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_left y x) _) _) two_ne_zero
  have hcopxy : Nat.Coprime x y := (Nat.coprime_primes hxp hy).2 hxy.ne
  have hdxy : x * y ∣ x ^ 2 + y ^ 2 + x + y + 1 := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopxy
    · have h1 : x ^ 2 + y ^ 2 + x + y + 1 = x * (x + 1) + (y ^ 2 + y + 1) := by ring
      rw [h1]
      exact dvd_add (dvd_mul_right x _) hxY
    · have h1 : x ^ 2 + y ^ 2 + x + y + 1 = (x ^ 2 + x + 1) + y * (y + 1) := by ring
      rw [h1]
      exact dvd_add hyx (dvd_mul_right y _)
  obtain ⟨k, hk⟩ := hdxy
  have hk5 : k = 5 := vieta_five (x + y) x y k le_rfl hxp.pos hy.pos (by rw [hk]; ring)
  subst hk5
  obtain ⟨P, hP⟩ : ∃ P, P = p ^ u := ⟨_, rfl⟩
  rw [← hP] at ex
  have hP1 : p ≤ P := by rw [hP]; exact Nat.le_self_pow (by omega) p
  have hk' : (x : ℤ) ^ 2 + y ^ 2 + x + y + 1 = x * y * 5 := by exact_mod_cast hk
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · -- `y ∣ 3 P R_x` is impossible
    rw [pow_zero, one_mul] at ex
    rw [ex] at hyx
    rcases (Nat.Prime.dvd_mul hy).1 hyx with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_three).1 h3
      omega
    · rcases (Nat.Prime.dvd_mul hy).1 h3 with h4 | h4
      · rw [hP] at h4
        exact hpy' ((Nat.prime_dvd_prime_iff_eq hy hp).1 (hy.dvd_of_dvd_pow h4)).symm
      · exact hyRx h4
  · rw [pow_one] at ex
    have ex' : (x : ℤ) ^ 2 + x + 1 = 3 * (P * (y * Rx)) := by exact_mod_cast ex
    have L1 : (y : ℤ) * (5 * x - y - 1 - 3 * P * Rx) = 0 := by linear_combination ex' - hk'
    have hy0 : (y : ℤ) ≠ 0 := by exact_mod_cast hy.ne_zero
    have L1' : (5 * x - y - 1 : ℤ) = 3 * P * Rx := by
      have := (mul_eq_zero.1 L1).resolve_left hy0
      linarith
    have hR1 : 1 ≤ Rx := by
      rcases Nat.eq_zero_or_pos Rx with h0 | h0
      · rw [h0] at ex
        simp at ex
      · exact h0
    have hxyz : (x : ℤ) < y := by exact_mod_cast hxy
    rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
    · -- `c = 1`
      rw [pow_one] at ey
      have ey' : (y : ℤ) ^ 2 + y + 1 = 3 * (x * Ry) := by exact_mod_cast ey
      have L2 : (x : ℤ) * (5 * y - x - 1 - 3 * Ry) = 0 := by linear_combination ey' - hk'
      have hx0 : (x : ℤ) ≠ 0 := by exact_mod_cast hxp.ne_zero
      have L2' : (5 * y - x - 1 : ℤ) = 3 * Ry := by
        have := (mul_eq_zero.1 L2).resolve_left hx0
        linarith
      have hsR : 7 * (p + 1) * Ry < 4 * p ^ 2 :=
        sigma_bound hh hshape hp hj hB e ((dvd_mul_left Ry Rx).trans hRR)
          (fun h3 => h3R (h3.mul_left Rx))
      have hsR' : (7 : ℤ) * (p + 1) * Ry < 4 * p ^ 2 := by exact_mod_cast hsR
      have hPR : (p : ℤ) ≤ P * Rx := by
        have h1 : (p : ℤ) ≤ P := by exact_mod_cast hP1
        have h2 : (1 : ℤ) ≤ Rx := by exact_mod_cast hR1
        nlinarith
      have hpR : (p : ℤ) < Ry := by linarith
      have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
      nlinarith
    · -- `c = 2`: `x = 31`
      have ey' : (y : ℤ) ^ 2 + y + 1 = 3 * (x ^ 2 * Ry) := by exact_mod_cast ey
      have L2 : (x : ℤ) * (5 * y - x - 1 - 3 * x * Ry) = 0 := by linear_combination ey' - hk'
      have hx0 : (x : ℤ) ≠ 0 := by exact_mod_cast hxp.ne_zero
      have L2' : (5 * y - x - 1 : ℤ) = 3 * x * Ry := by
        have := (mul_eq_zero.1 L2).resolve_left hx0
        linarith
      have h31 : (x : ℤ) ∣ 31 :=
        ⟨75 * x * Ry - (3 * Ry + 1) * (5 * y + 6),
          by linear_combination 25 * ey' - (5 * y + 6) * L2'⟩
      have h31' : x ∣ 31 := by exact_mod_cast h31
      have hx31 : x = 31 := (Nat.prime_dvd_prime_iff_eq hxp (by norm_num)).1 h31'
      subst hx31
      have hy993 : y ∣ 3 * 331 := by norm_num at hyx ⊢; exact hyx
      rcases (Nat.Prime.dvd_mul hy).1 hy993 with h3 | h3
      · have := (Nat.prime_dvd_prime_iff_eq hy Nat.prime_three).1 h3
        omega
      · have hy331 := (Nat.prime_dvd_prime_iff_eq hy (by norm_num)).1 h3
        subst hy331
        norm_num at hxY
  · -- `y² ∣ Φ(x)` is too large
    have hR1 : 1 ≤ Rx := by
      rcases Nat.eq_zero_or_pos Rx with h0 | h0
      · rw [h0] at ex
        simp at ex
      · exact h0
    have hP0 : 0 < P := lt_of_lt_of_le hp.pos hP1
    have h1a : y ^ 2 ≤ y ^ 2 * Rx := Nat.le_mul_of_pos_right _ hR1
    have h1b : y ^ 2 * Rx ≤ P * (y ^ 2 * Rx) := Nat.le_mul_of_pos_left _ hP0
    have h2 : (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hxy 2
    have h3 : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
    omega

set_option maxHeartbeats 400000 in
/-- **Sizes in the second child**: `(p + 1) M σ(h²) < 4 a(h²) p²`, `a(h²) ≤ σ(h²)`, `a(h²) > 0`
and `7 (p + 1) a(h²) < 36 p²`. -/
theorem h2_sizes {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hj : j % 2 = 1)
    (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :
    (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) < 4 * a (h ^ 2) * p ^ 2 ∧
      a (h ^ 2) ≤ sigma 1 (h ^ 2) ∧ 0 < a (h ^ 2) ∧ 7 * (p + 1) * a (h ^ 2) < 36 * p ^ 2 := by
  obtain ⟨k, m, -, hm3, -, hσ, ha, ham, hmσ, ha0⟩ := split_h hh hshape
  have hA0 : 0 < a (h ^ 2) := by
    rw [ha]
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;>
      exact Nat.mul_pos (by norm_num) ha0
  have hAS : a (h ^ 2) ≤ sigma 1 (h ^ 2) := by
    have hσ3 : a (3 ^ (2 * k)) ≤ sigma 1 (3 ^ (2 * k)) := by
      rcases k_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hσm : a (m ^ 2) ≤ sigma 1 (m ^ 2) :=
      le_trans ham (le_trans (Nat.le_self_pow (by norm_num) m) hmσ)
    rw [ha, hσ]
    exact Nat.mul_le_mul hσ3 hσm
  have h3m : ¬ 3 ∣ a (m ^ 2) := fun h3 => hm3 (three_dvd_of_three_dvd_a h3)
  have hmd : a (m ^ 2) ∣ a (h ^ 2) := by
    rw [ha]
    exact dvd_mul_left _ _
  have hs := sigma_bound hh hshape hp hj hB e hmd h3m
  have ha9 : a (h ^ 2) ≤ 9 * a (m ^ 2) := by
    rw [ha]
    rcases k_cases k with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> omega
  refine ⟨?_, hAS, hA0, ?_⟩
  · have hX : (∏ q ∈ B, q) ^ 2 ≤ ∏ q ∈ B, (q ^ 2 + q + 1) := prodB_sq_le
    have hb0 : 0 < (∏ q ∈ B, q) ^ 2 := pow_pos (prodB_pos hB) 2
    have hxyF : (x * y) ^ 2 < (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
      rw [mul_pow]
      exact Nat.mul_lt_mul'' (by omega) (by omega)
    by_contra hcon
    push Not at hcon
    have hpos : 0 < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hA0) (pow_pos hp.pos 2)) hb0
    have hlt : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 <
        (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by
      calc 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2
          < 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :=
            mul_lt_mul_of_pos_left hxyF hpos
        _ ≤ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
            ((x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hcon hX)
        _ = _ := by ring
    exact absurd e (ne_of_lt hlt)
  · calc 7 * (p + 1) * a (h ^ 2) ≤ 9 * (7 * (p + 1) * a (m ^ 2)) := by nlinarith [ha9]
      _ < 9 * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hs (by norm_num)
      _ = 36 * p ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- **The unique `q` of H2**: `q + x + 1 = p`. -/
theorem h2_q0_eq {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) : q + x + 1 = p := by
  have hyx : ¬ y ∣ x ^ 2 + x + 1 := fun hyx =>
    h2_mutual_false hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hyx
  obtain ⟨u, d, c, Rx, Ry, ex, ey, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3R, hRR⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  -- `d = 0`
  have hd0 : d = 0 := by
    by_contra hd
    apply hyx
    rw [ex]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    exact ⟨3 * (p ^ u * (y ^ d' * Rx)), by ring⟩
  -- `u = 1`: otherwise `p³ ∣ σ(h²) X_B Φ(x)`
  have hu : u = 1 := by
    by_contra hu
    have hu2' : u = 2 := by omega
    apply p_total_val hp (by omega) hnp e
    have hpX : p ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := hpq.trans (Finset.dvd_prod_of_mem _ hq)
    have hp2x : p ^ 2 ∣ x ^ 2 + x + 1 := by
      rw [ex, hu2']
      exact ⟨3 * (y ^ d * Rx), by ring⟩
    rw [mul_assoc, show p ^ 3 = p * p ^ 2 by ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpX hp2x) _
  subst hd0
  subst hu
  rw [pow_zero, one_mul, pow_one] at ex
  -- `x < 2 p`
  have hsR : 7 * (p + 1) * Rx < 4 * p ^ 2 :=
    sigma_bound hh hshape hp hj hB e ((dvd_mul_right Rx Ry).trans hRR)
      (fun h3 => h3R (h3.mul_right Ry))
  have t1 : 7 * (p + 1) * (x ^ 2 + x + 1) < 12 * p ^ 3 := by
    rw [ex]
    calc 7 * (p + 1) * (3 * (p * Rx)) = 3 * p * (7 * (p + 1) * Rx) := by ring
      _ < 3 * p * (4 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hsR (by have := hp.pos; omega)
      _ = 12 * p ^ 3 := by ring
  have t2 : 7 * x ^ 2 * (p + 1) < 12 * p ^ 2 * (p + 1) := by nlinarith [t1]
  have t3 : 7 * x ^ 2 < 12 * p ^ 2 := Nat.lt_of_mul_lt_mul_right t2
  have hx2p : x < 2 * p := by nlinarith [t3]
  -- `q < 4 p`
  obtain ⟨hD, hAS, hA0, hA⟩ := h2_sizes (x := x) (y := y) hh hshape hp hj hB e
  have hM7 : 7 ≤ 2 ^ (j + 2) - 1 := mersenne_seven_le (by omega)
  have hσ0 : 0 < sigma 1 (h ^ 2) := lt_of_lt_of_le hA0 hAS
  have hq4 : q < 4 * p := by
    by_cases hqM' : q ∣ 2 ^ (j + 2) - 1
    · have hqle : q ≤ 2 ^ (j + 2) - 1 := Nat.le_of_dvd (by omega) hqM'
      have h3 : ((2 ^ (j + 2) - 1) * (p + 1)) * sigma 1 (h ^ 2) <
          (4 * p ^ 2) * sigma 1 (h ^ 2) := by
        calc ((2 ^ (j + 2) - 1) * (p + 1)) * sigma 1 (h ^ 2)
            = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) := by ring
          _ < 4 * a (h ^ 2) * p ^ 2 := hD
          _ ≤ 4 * sigma 1 (h ^ 2) * p ^ 2 :=
            Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 4 hAS)
          _ = (4 * p ^ 2) * sigma 1 (h ^ 2) := by ring
      have h1 : (2 ^ (j + 2) - 1) * (p + 1) < 4 * p ^ 2 := Nat.lt_of_mul_lt_mul_right h3
      have h4 : q * (p + 1) < 4 * p * (p + 1) := by nlinarith [h1, hqle]
      exact Nat.lt_of_mul_lt_mul_right h4
    · have hcq : Nat.Coprime (q ^ 2) (2 ^ (j + 2) - 1) :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hqP).2 hqM')
      have hqσ : q ^ 2 ∣ sigma 1 (h ^ 2) := hcq.dvd_of_dvd_mul_left hqM
      have hqle : q ^ 2 ≤ sigma 1 (h ^ 2) := Nat.le_of_dvd hσ0 hqσ
      have s1 : 7 * (p + 1) * sigma 1 (h ^ 2) < 4 * a (h ^ 2) * p ^ 2 := by
        have := Nat.mul_le_mul_right ((p + 1) * sigma 1 (h ^ 2)) hM7
        calc 7 * (p + 1) * sigma 1 (h ^ 2) = 7 * ((p + 1) * sigma 1 (h ^ 2)) := by ring
          _ ≤ (2 ^ (j + 2) - 1) * ((p + 1) * sigma 1 (h ^ 2)) := this
          _ = (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) := by ring
          _ < 4 * a (h ^ 2) * p ^ 2 := hD
      have s2 : 7 * (p + 1) * (7 * (p + 1) * sigma 1 (h ^ 2)) < 144 * p ^ 4 :=
        calc 7 * (p + 1) * (7 * (p + 1) * sigma 1 (h ^ 2))
            < 7 * (p + 1) * (4 * a (h ^ 2) * p ^ 2) := Nat.mul_lt_mul_of_pos_left s1 (by omega)
          _ = 4 * p ^ 2 * (7 * (p + 1) * a (h ^ 2)) := by ring
          _ < 4 * p ^ 2 * (36 * p ^ 2) :=
            Nat.mul_lt_mul_of_pos_left hA (by have := hp.pos; positivity)
          _ = 144 * p ^ 4 := by ring
      have s3 : (7 * (p + 1) * q) ^ 2 < (12 * p ^ 2) ^ 2 := by
        have := Nat.mul_le_mul_left (49 * (p + 1) ^ 2) hqle
        nlinarith [s2, this]
      have s4 : 7 * (p + 1) * q < 12 * p ^ 2 := by
        by_contra hc
        push Not at hc
        have := Nat.pow_le_pow_left hc 2
        omega
      have s5 : 7 * q * (p + 1) < 14 * p * (p + 1) := by nlinarith [s4]
      have s6 : 7 * q < 14 * p := Nat.lt_of_mul_lt_mul_right s5
      omega
  -- the two cases of `h2_q_cases`
  have hx2 : x % 2 = 1 := hxp.eq_two_or_odd.resolve_left (by omega)
  have hq2 : q % 2 = 1 := hqP.eq_two_or_odd.resolve_left (by omega)
  have hq4' : (q : ℤ) < 4 * p := by exact_mod_cast hq4
  have hx2p' : (x : ℤ) < 2 * p := by exact_mod_cast hx2p
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hq0 : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  rcases h2_q_cases hp (by omega) hp31 hx2 hx3 hq2 hq3 hpx hpq with ⟨k, hk, hk6⟩ | ⟨k, hk0, hk, hk6⟩
  · exfalso
    rcases (by omega : 4 ≤ k ∨ k ≤ -2) with h4 | h2
    · have := mul_le_mul_of_nonneg_right h4 hp0
      linarith
    · have := mul_le_mul_of_nonneg_right h2 hp0
      linarith
  · rcases (by omega : k = 1 ∨ 7 ≤ k) with h1 | h7
    · subst h1
      have : (q : ℤ) + x + 1 = p := by linarith
      exact_mod_cast this
    · exfalso
      have := mul_le_mul_of_nonneg_right h7 hp0
      linarith

-- ### Chain 14: x or y divides Φ(q)

/-- The size step: `t` is small. -/
theorem q0_t_small {t R Q p : ℤ} (hR : 1 ≤ R) (hQ : 3 ≤ Q) (hp0 : 0 < p)
    (hp : p = 2 * t + 3 * R + Q + 1) (hΦ : 3 * (R * Q) = t ^ 2 + t + 1)
    (hs : 7 * (p + 1) * (R * Q) < 4 * p ^ 2) : -1 ≤ t ∧ t ≤ 8 := by
  have h1 : 3 * (3 * R + Q) ≤ 3 * (R * Q) + 9 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hQ)]
  have h2 : 3 * p ≤ t ^ 2 + 7 * t + 13 := by linarith
  have hs3 : 7 * (p + 1) * (t ^ 2 + t + 1) < 12 * p ^ 2 := by
    have : 7 * (p + 1) * (t ^ 2 + t + 1) = 3 * (7 * (p + 1) * (R * Q)) := by rw [← hΦ]; ring
    linarith
  have h3 : 7 * (t ^ 2 + t + 1) < 12 * p := by
    by_contra hc
    push Not at hc
    have h4 : 12 * p * (p + 1) ≤ 7 * (t ^ 2 + t + 1) * (p + 1) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    nlinarith
  have h5 : 7 * (t ^ 2 + t + 1) < 4 * (t ^ 2 + 7 * t + 13) := by linarith
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ -t - 2) (by linarith : (0 : ℤ) ≤ 9 - t)]
  · by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ t - 9) (by linarith : (0 : ℤ) ≤ t + 2)]

set_option maxHeartbeats 800000 in
/-- **The unique `q` of H2 needs `x` or `y`**: `x ∣ Φ(q)` or `y ∣ Φ(q)`. -/
theorem h2_q0_xy {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) :
    x ∣ q ^ 2 + q + 1 ∨ y ∣ q ^ 2 + q + 1 := by
  have hqx := h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hq
    hpq hqM
  have hyx : ¬ y ∣ x ^ 2 + x + 1 := fun hyx =>
    h2_mutual_false hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hyx
  by_contra hc
  push Not at hc
  obtain ⟨hxq, hyq⟩ := hc
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  have hx7' := ge7_of_prime_mod3 hxp hx3
  have hp3 : p ≠ 3 := by omega
  have hcp3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp3 (three_dvd_phi hx3) hpx
  obtain ⟨Q, hQ⟩ := hpq
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p, by rw [hR]; ring⟩
  have hQq : Q ∣ q ^ 2 + q + 1 := ⟨p, by rw [hQ]; ring⟩
  have hXB : q ^ 2 + q + 1 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := Finset.dvd_prod_of_mem _ hq
  -- `3 ∤ R Q`
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p * k, by rw [hR]; ring⟩)
  have h3q : ¬ 3 ∣ q ^ 2 + q + 1 := by
    intro h3
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
    have : q ^ 2 + q + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have h3RQ : ¬ 3 ∣ R * Q := fun h3 => by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
    · exact h3R h
    · exact h3q (h.trans hQq)
  -- `R Q ∣ a(h²)`
  have hRQ : R * Q ∣ a (h ^ 2) := by
    obtain ⟨W, hW⟩ := hXB
    have hdv : p ^ 2 * (3 * (R * Q)) ∣
        p ^ 2 * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * W * (y ^ 2 + y + 1), ?_⟩
      have e2 : p ^ 2 * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hW, hQ, hR]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hdv
    have h1d : R * Q ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
          a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) := by ring
      rw [← e3]
      exact (dvd_mul_left (R * Q) 3).trans h3d
    have hc2 : Nat.Coprime (R * Q) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
      · exact two_not_dvd_phi x (h.trans hRx)
      · exact two_not_dvd_phi q (h.trans hQq)
    have hcB : Nat.Coprime (R * Q) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases (Nat.Prime.dvd_mul hrP).1 hd with h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 (h.trans hRx)
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 (h.trans hQq)
    have hxx : ¬ x ∣ x ^ 2 + x + 1 := by
      intro hd
      have h1 : x ∣ 1 := (Nat.dvd_add_right ⟨x + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcx : Nat.Coprime (R * Q) x := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hxp).2
      intro hd
      rcases (Nat.Prime.dvd_mul hxp).1 hd with h | h
      · exact hxx (h.trans hRx)
      · exact hxq (h.trans hQq)
    have hcy : Nat.Coprime (R * Q) y := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hy).2
      intro hd
      rcases (Nat.Prime.dvd_mul hy).1 hd with h | h
      · exact hyx (h.trans hRx)
      · exact hyq (h.trans hQq)
    have h4 : Nat.Coprime (R * Q) 4 := Nat.Coprime.pow_right 2 hc2
    have hcall : Nat.Coprime (R * Q) (4 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB))
        (Nat.Coprime.pow_right 2 (Nat.Coprime.mul_right hcx hcy))
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * Q) < 4 * p ^ 2 := sigma_bound hh hshape hp hj hB e hRQ h3RQ
  -- `Q ≥ 3` and `R ≥ 1`
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    simp at hQ
  have hQ2 : Q ≠ 2 := by
    rintro rfl
    exact two_not_dvd_phi q ⟨p, by rw [hQ]; ring⟩
  have hQ1 : Q ≠ 1 := by
    rintro rfl
    have hxq2 : x = q ^ 2 := by omega
    have hqd : q ∣ x := ⟨q, by rw [hxq2]; ring⟩
    rcases (Nat.dvd_prime hxp).1 hqd with h1 | h1
    · omega
    · rw [← h1] at hxq2
      nlinarith
  have hQ3 : 3 ≤ Q := by omega
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  -- the integer `t`
  have hR' : (x : ℤ) ^ 2 + x + 1 = 3 * p * R := by exact_mod_cast hR
  have hQ' : (q : ℤ) ^ 2 + q + 1 = p * Q := by exact_mod_cast hQ
  have hqx' : (q : ℤ) + x + 1 = p := by exact_mod_cast hqx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht2 : (x : ℤ) - 3 * R = q - Q := by
    have h0 : (p : ℤ) * ((x - 3 * R) - (q - Q)) = 0 := by
      linear_combination hR' - hQ' + ((q : ℤ) - x) * hqx'
    have := (mul_eq_zero.1 h0).resolve_left hp0
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (x : ℤ) - 3 * R := ⟨_, rfl⟩
  have hΦ : 3 * ((R : ℤ) * Q) = T ^ 2 + T + 1 := by
    rw [hT]
    linear_combination (-1 : ℤ) * hR' + 3 * (R : ℤ) * ht2 + 3 * (R : ℤ) * hqx'
  have hpT : (p : ℤ) = 2 * T + 3 * R + Q + 1 := by
    rw [hT]
    linarith
  have hs' : 7 * ((p : ℤ) + 1) * ((R : ℤ) * Q) < 4 * (p : ℤ) ^ 2 := by exact_mod_cast hsb
  obtain ⟨hT1, hT8⟩ := q0_t_small (by exact_mod_cast hR1) (by exact_mod_cast hQ3)
    (by exact_mod_cast hp.pos) hpT hΦ hs'
  have hRQ9 : (9 : ℤ) ≤ 3 * ((R : ℤ) * Q) := by
    have h1 : (1 : ℤ) ≤ R := by exact_mod_cast hR1
    have h2 : (3 : ℤ) ≤ Q := by exact_mod_cast hQ3
    nlinarith
  have hxT : (x : ℤ) = T + 3 * R := by linarith
  have hT47 : T = 4 ∨ T = 7 := by
    interval_cases T <;> norm_num at hΦ ⊢ <;> omega
  rcases hT47 with rfl | rfl
  · have hRQ7 : R * Q = 7 := by
      have : (R : ℤ) * Q = 7 := by linarith
      exact_mod_cast this
    have hR2 : R ≤ 2 := by nlinarith
    interval_cases R
    · exact hx7 (by omega)
    · omega
  · have hRQ19 : R * Q = 19 := by
      have : (R : ℤ) * Q = 19 := by linarith
      exact_mod_cast this
    have hR6 : R ≤ 6 := by nlinarith
    interval_cases R
    · have hx10 : x = 10 := by omega
      rw [hx10] at hxp
      norm_num at hxp
    all_goals omega

-- ### Chain 14: x ∣ Φ(q) in the branch q + x + 1 = p is the Vieta chain

/-- **`x ∣ Φ(q)` forces `Φ(q) = x p`.** -/
theorem h2_q0_vieta {p x q : ℕ} (hp : p.Prime) (hxp : x.Prime) (hqx : q + x + 1 = p)
    (hpq : p ∣ q ^ 2 + q + 1) (hxq : x ∣ q ^ 2 + q + 1) : q ^ 2 + q + 1 = x * p := by
  have hxpne : x ≠ p := by omega
  have hcop : Nat.Coprime x p := (Nat.coprime_primes hxp hp).2 hxpne
  obtain ⟨m, hm⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hxq hpq
  have e : x ^ 2 + p ^ 2 + x + 1 = (m + 2) * x * p + p := by
    subst hqx
    linarith [hm]
  have hk := vieta_three (x + p) x p (m + 2) le_rfl hxp.pos hp.pos e
  have hm1 : m = 1 := by omega
  rw [hm, hm1, mul_one]

/-- With `Φ(x) = 3 p R` and `Φ(q) = x p`: `3 R + q = 2 x`. -/
theorem h2_q0_vieta_R {p x q R : ℕ} (hp : 0 < p) (hqx : q + x + 1 = p)
    (hR : x ^ 2 + x + 1 = 3 * p * R) (hq : q ^ 2 + q + 1 = x * p) : 3 * R + q = 2 * x := by
  have hR' : (x : ℤ) ^ 2 + x + 1 = 3 * p * R := by exact_mod_cast hR
  have hq' : (q : ℤ) ^ 2 + q + 1 = x * p := by exact_mod_cast hq
  have hqx' : (q : ℤ) + x + 1 = p := by exact_mod_cast hqx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have h0 : (p : ℤ) * (3 * R + q - 2 * x) = 0 := by
    linear_combination (-1 : ℤ) * hR' + hq' + ((x : ℤ) - q) * hqx'
  have := (mul_eq_zero.1 h0).resolve_left hp0
  have h1 : (3 * R + q : ℤ) = 2 * x := by linarith
  exact_mod_cast h1

-- ### Chain 15: y ∣ Φ(q) in the branch q + x + 1 = p excludes y ∣ p + 1

/-- `x² + 343 = 74 x` has no integer root. -/
lemma q0_no_root74 {x : ℤ} (h : x * x + 343 = 74 * x) : False := by
  have h0 : 0 < x := by nlinarith [sq_nonneg x]
  have h74 : x < 74 := by
    by_contra hc
    push Not at hc
    have h1 := mul_le_mul_of_nonneg_left hc h0.le
    linarith
  interval_cases x <;> omega

set_option maxHeartbeats 1600000 in
/-- The arithmetic of the branch `q + x + 1 = p`, `y ∣ Φ(q)`, `y ∣ p + 1`. -/
theorem q0_y_arith {x y p q R Q' P1 Ry : ℤ} {c : ℕ} (hx13 : 13 ≤ x) (hxy : x < y) (hq5 : 5 ≤ q)
    (hR1 : 1 ≤ R) (hR2 : R ≠ 2) (hQ1 : 1 ≤ Q') (hRy : 1 ≤ Ry)
    (hR : x ^ 2 + x + 1 = 3 * p * R) (hQ : q ^ 2 + q + 1 = p * (y * Q'))
    (hqx : q + x + 1 = p) (hP1 : p + 1 = y * P1) (hc : c = 1 ∨ c = 2)
    (hΦy : y ^ 2 + y + 1 = 3 * (x ^ c * Ry))
    (hsb : 7 * (p + 1) * (R * Q' * Ry) < 4 * p ^ 2) : False := by
  have hp0 : 0 < p := by linarith
  have hy0 : 0 < y := by linarith
  have hpT : p * (x - 3 * R) = x * q - 1 := by linear_combination hR - x * hqx
  have hT1 : 1 ≤ x - 3 * R := by
    by_contra hcon
    push Not at hcon
    have h1 : p * (x - 3 * R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith)
    have h2 : 13 * 5 ≤ x * q := mul_le_mul hx13 hq5 (by norm_num) (by linarith)
    linarith
  have ht2 : x - 3 * R = q - y * Q' := by
    have h0 : p * ((x - 3 * R) - (q - y * Q')) = 0 := by
      linear_combination hR - hQ + (q - x) * hqx
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hΦT : 3 * (R * (y * Q')) = (x - 3 * R) ^ 2 + (x - 3 * R) + 1 := by
    linear_combination (-1 : ℤ) * hR + 3 * R * ht2 + 3 * R * hqx
  have hpT2 : p = 2 * (x - 3 * R) + 3 * R + y * Q' + 1 := by linarith
  have hk : y * (P1 - Q') = 2 * x - 3 * R + 2 := by linear_combination -hP1 + hpT2
  have hk1 : P1 - Q' = 1 := by
    have h1 : 0 < y * (P1 - Q') := by linarith
    have h2 : y * (P1 - Q') < y * 2 := by linarith
    have h3 : 0 < P1 - Q' := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos hy0.le hcon
      linarith
    have h4 : P1 - Q' < 2 := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon hy0.le
      linarith
    omega
  have hy' : y = 2 * x - 3 * R + 2 := by
    rw [hk1, mul_one] at hk
    exact hk
  rcases hc with rfl | rfl
  · -- `c = 1`: the size bound
    simp only [pow_one] at hΦy
    have hp1 : p + 1 = y * (Q' + 1) := by linear_combination hP1 + y * hk1
    have hs0 : 0 ≤ R * Q' * Ry := by positivity
    have h7s : 7 * (R * Q' * Ry) < 4 * p := by
      by_contra hcon
      push Not at hcon
      have := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℤ) ≤ p + 1)
      linarith
    have h8 : 7 * (R * Ry) < 8 * y := by
      have h1 : 7 * (R * Q' * Ry) < 4 * (y * (Q' + 1)) := by linarith
      have h2 : 4 * (y * (Q' + 1)) ≤ 8 * y * Q' := by
        have := mul_nonneg hy0.le (by linarith : (0 : ℤ) ≤ Q' - 1)
        linarith
      have h3 : Q' * (7 * (R * Ry)) < Q' * (8 * y) := by
        have e1 : Q' * (7 * (R * Ry)) = 7 * (R * Q' * Ry) := by ring
        have e2 : Q' * (8 * y) = 8 * y * Q' := by ring
        rw [e1, e2]
        linarith
      exact lt_of_mul_lt_mul_left h3 (by linarith)
    have h24 : 7 * R * y < 24 * x := by
      by_contra hcon
      push Not at hcon
      have e1 : 7 * R * (y ^ 2 + y + 1) = 3 * x * (7 * (R * Ry)) := by rw [hΦy]; ring
      have e2 : 3 * x * (7 * (R * Ry)) < 3 * x * (8 * y) :=
        mul_lt_mul_of_pos_left h8 (by linarith)
      have e3 : 24 * x * y ≤ 7 * R * y * y := mul_le_mul_of_nonneg_right hcon hy0.le
      have e4 : 0 < R * y := mul_pos (by linarith) hy0
      linarith
    rcases (show R = 1 ∨ 3 ≤ R by omega) with hR1' | hR3
    · subst hR1'
      have e4 : y * (12 * Q' - 2 * (x - 3) + 3) = 19 := by
        linear_combination 4 * hΦT - (2 * x - 9) * hy'
      have hk0 : 0 < 12 * Q' - 2 * (x - 3) + 3 := by
        by_contra hcon
        push Not at hcon
        have := mul_nonpos_of_nonneg_of_nonpos hy0.le hcon
        linarith
      have hk2 : 1 ≤ 12 * Q' - 2 * (x - 3) + 3 := by omega
      have := mul_le_mul_of_nonneg_left hk2 hy0.le
      linarith
    · rw [hy'] at h24
      have P1 := mul_nonneg (by linarith : (0 : ℤ) ≤ R - 3) (by linarith : (0 : ℤ) ≤ x - 3 * R - 1)
      have P2 := mul_nonneg (by linarith : (0 : ℤ) ≤ R - 3) (by linarith : (0 : ℤ) ≤ R - 3)
      linarith
  · -- `c = 2`: `R_y = 1` and `R ∣ 7`
    have hy2 : y ≤ 2 * x - 1 := by rw [hy']; linarith
    have hRy1 : Ry = 1 := by
      by_contra hcon
      have h2 : 2 ≤ Ry := by omega
      have Pa := mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * x - 1 - y)
        (by linarith : (0 : ℤ) ≤ 2 * x - 1 + y)
      have Pb := mul_nonneg (sq_nonneg x) (by linarith : (0 : ℤ) ≤ Ry - 2)
      have Pc := sq_nonneg x
      linarith
    subst hRy1
    obtain ⟨K, hK⟩ : ∃ K : ℤ, K = 4 * x + 5 - 3 * R - p := ⟨_, rfl⟩
    have h37' : 3 * (3 * x + 2) = 3 * (R * K) := by
      rw [hK]
      linear_combination hΦy - (y + (2 * x - 3 * R + 2) + 1) * hy' - hR
    have h37 : 3 * x + 2 = R * K := by linarith
    obtain ⟨M7, hM7⟩ : ∃ M7 : ℤ, M7 = 27 * p - R * K ^ 2 + K := ⟨_, rfl⟩
    have h7 : 7 = R * M7 := by
      rw [hM7]
      linear_combination 9 * hR - (3 * x + 1 + R * K) * h37
    have hM0 : 0 < M7 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ R) hcon
      linarith
    have hM1 : 1 ≤ M7 := by omega
    have hR7 : R ≤ 7 := by
      have := mul_le_mul_of_nonneg_left hM1 (by linarith : (0 : ℤ) ≤ R)
      linarith
    clear hsb hQ hP1 hk hpT ht2 hΦT hpT2 hK hM7 h37' h37
    interval_cases R
    · rw [hy'] at hΦy
      have := mul_nonneg (by linarith : (0 : ℤ) ≤ x - 13) (by linarith : (0 : ℤ) ≤ x - 13)
      linarith
    · exact hR2 rfl
    all_goals try omega
    rw [hy'] at hΦy
    exact q0_no_root74 (x := x) (by linarith)

set_option maxHeartbeats 1600000 in
/-- **In the branch `q + x + 1 = p`, `y ∣ Φ(q)` excludes `y ∣ p + 1`.** -/
theorem h2_q0_y_not {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) (hyq : y ∣ q ^ 2 + q + 1) :
    ¬ y ∣ p + 1 := by
  intro hyp
  have hqx := h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hq
    hpq hqM
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  have hyp1 : y ≠ p := by
    intro hyp0
    rw [hyp0] at hyp
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 hyp
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hx13 : 13 ≤ x := by
    have h7 := ge7_of_prime_mod3 hxp hx3
    by_contra hc
    have h10 : x = 10 := by omega
    rw [h10] at hxp
    norm_num at hxp
  have hxq : ¬ x ∣ q ^ 2 + q + 1 := by
    intro hxq
    have hΦ := h2_q0_vieta hp hxp hqx hpq hxq
    rw [hΦ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hy hxp).1 h1
      omega
    · exact hyp1 ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1)
  obtain ⟨u, d, c, Rx, Ry, hΦx, hΦy, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3RR, hRRa⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hp3 : p ≠ 3 := by omega
  have hcp3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp3 (three_dvd_phi hx3) hpx
  have hXB : q ^ 2 + q + 1 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := Finset.dvd_prod_of_mem _ hq
  obtain ⟨Q, hQ⟩ := hpq
  have hyQ : y ∣ Q := by
    rw [hQ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1) hyp1
    · exact h1
  obtain ⟨Q', hQ'⟩ := hyQ
  obtain ⟨P1, hP1⟩ := hyp
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p, by rw [hR]; ring⟩
  have hQq : Q' ∣ q ^ 2 + q + 1 := ⟨p * y, by rw [hQ, hQ']; ring⟩
  have hRyy : Ry ∣ y ^ 2 + y + 1 := ⟨3 * x ^ c, by rw [hΦy]; ring⟩
  -- `3 ∤ R Q' R_y`
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p * k, by rw [hR]; ring⟩)
  have h3q : ¬ 3 ∣ q ^ 2 + q + 1 := by
    intro h3
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
    have : q ^ 2 + q + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have h3Ry : ¬ 3 ∣ Ry := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x ^ c * k, by rw [hΦy]; ring⟩)
  have h3S : ¬ 3 ∣ R * Q' * Ry := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h1 with h2 | h2
      · exact h3R h2
      · exact h3q (h2.trans hQq)
    · exact h3Ry h1
  -- `R Q' R_y ∣ a(h²)`
  have hS : R * Q' * Ry ∣ a (h ^ 2) := by
    obtain ⟨W, hW⟩ := hXB
    have hdv : (p ^ 2 * y ^ 2) * (9 * (R * Q' * Ry)) ∣
        (p ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) := by
      refine ⟨P1 * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * W * x ^ c, ?_⟩
      have e2 : (p ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hW, hQ, hQ', hR, hΦy, hP1]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hy.pos 2)) hdv
    have h1d : R * Q' * Ry ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * x ^ 2) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x ^ 2 =
          a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * x ^ 2) := by ring
      rw [← e3]
      exact (dvd_mul_left (R * Q' * Ry) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * Q' * Ry →
        l ∣ x ^ 2 + x + 1 ∨ l ∣ q ^ 2 + q + 1 ∨ l ∣ y ^ 2 + y + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
        · exact Or.inl (h2.trans hRx)
        · exact Or.inr (Or.inl (h2.trans hQq))
      · exact Or.inr (Or.inr (h1.trans hRyy))
    have hc2' : Nat.Coprime (R * Q' * Ry) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi q h
      · exact two_not_dvd_phi y h
    have hcB : Nat.Coprime (R * Q' * Ry) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have hxx : ¬ x ∣ x ^ 2 + x + 1 := by
      intro hd
      have h1 : x ∣ 1 := (Nat.dvd_add_right ⟨x + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcx : Nat.Coprime (R * Q' * Ry) x := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hxp).2
      intro hd
      rcases (Nat.Prime.dvd_mul hxp).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
        · exact hxx (h2.trans hRx)
        · exact hxq (h2.trans hQq)
      · exact hxRy h1
    have h4 : Nat.Coprime (R * Q' * Ry) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * Q' * Ry) (4 * (∏ q ∈ B, q) ^ 2 * x ^ 2) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB))
        (Nat.Coprime.pow_right 2 hcx)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * Q' * Ry) < 4 * p ^ 2 := sigma_bound hh hshape hp hj hB e hS h3S
  -- positivity of the cofactors
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have hR2 : R ≠ 2 := by
    rintro rfl
    exact two_not_dvd_phi x ⟨3 * p, by rw [hR]; ring⟩
  have hQ1 : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | h0
    · rw [hQ', h0] at hQ
      simp at hQ
    · exact h0
  have hRy1 : 1 ≤ Ry := by
    rcases Nat.eq_zero_or_pos Ry with h0 | h0
    · rw [h0] at hΦy
      simp at hΦy
    · exact h0
  have hQ'' : q ^ 2 + q + 1 = p * (y * Q') := by rw [hQ, hQ']
  exact q0_y_arith (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ)) (R := (R : ℤ))
    (Q' := (Q' : ℤ)) (P1 := (P1 : ℤ)) (Ry := (Ry : ℤ)) (c := c)
    (by exact_mod_cast hx13) (by exact_mod_cast hxy) (by exact_mod_cast hq5)
    (by exact_mod_cast hR1) (by exact_mod_cast hR2) (by exact_mod_cast hQ1) (by exact_mod_cast hRy1)
    (by exact_mod_cast hR) (by exact_mod_cast hQ'') (by exact_mod_cast hqx) (by exact_mod_cast hP1)
    (by omega) (by exact_mod_cast hΦy) (by exact_mod_cast hsb)

-- ### Chain 15: y ∣ Φ(q) and x ∥ Φ(y) give Φ(x) = 3p

/-- `Q < y²` in the branch `q + x + 1 = p`. -/
theorem q0_Q_lt_sq {x y p q R Q : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hq5 : 5 ≤ q) (hR1 : 1 ≤ R)
    (hQ0 : 0 ≤ Q) (hR : x ^ 2 + x + 1 = 3 * p * R) (hQ : q ^ 2 + q + 1 = p * Q)
    (hqx : q + x + 1 = p) : Q < y ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hpT : p * (x - 3 * R) = x * q - 1 := by linear_combination hR - x * hqx
  have hT1 : 1 ≤ x - 3 * R := by
    by_contra hcon
    push Not at hcon
    have h1 : p * (x - 3 * R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (by linarith)
    have h2 : 13 * 5 ≤ x * q := mul_le_mul hx13 hq5 (by norm_num) (by linarith)
    linarith
  have ht2 : x - 3 * R = q - Q := by
    have h0 : p * ((x - 3 * R) - (q - Q)) = 0 := by
      linear_combination hR - hQ + (q - x) * hqx
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hΦT : 3 * (R * Q) = (x - 3 * R) ^ 2 + (x - 3 * R) + 1 := by
    linear_combination (-1 : ℤ) * hR + 3 * R * ht2 + 3 * R * hqx
  have hA := mul_nonneg (by linarith : (0 : ℤ) ≤ y - 1 - (x - 3 * R))
    (by linarith : (0 : ℤ) ≤ y - 1 + (x - 3 * R))
  have hB := mul_nonneg (by linarith : (0 : ℤ) ≤ 3 * R - 1) hQ0
  linarith

set_option maxHeartbeats 1600000 in
/-- The size step: `R < 7`. -/
theorem q0_yR_arith {x y p q R Q' Ry : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hq5 : 5 ≤ q)
    (hR1 : 1 ≤ R) (hQ1 : 1 ≤ Q') (hRy : 1 ≤ Ry)
    (hR : x ^ 2 + x + 1 = 3 * p * R) (hQ : q ^ 2 + q + 1 = p * (y * Q'))
    (hqx : q + x + 1 = p) (hΦy : y ^ 2 + y + 1 = 3 * (x * Ry))
    (hsb : 7 * (p + 1) * (R * Q' * Ry) < 4 * p ^ 2) : R < 7 := by
  have hp0 : 0 < p := by linarith
  have hy0 : 0 < y := by linarith
  have ht2 : x - 3 * R = q - y * Q' := by
    have h0 : p * ((x - 3 * R) - (q - y * Q')) = 0 := by
      linear_combination hR - hQ + (q - x) * hqx
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hpy : p < y * (Q' + 2) := by linarith
  have hs0 : 0 ≤ R * Q' * Ry := by positivity
  have h7s : 7 * (R * Q' * Ry) < 4 * p := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℤ) ≤ p + 1)
    linarith
  have h1 : 7 * (R * Q' * Ry) < 4 * (y * (Q' + 2)) := by linarith
  have e1 : 7 * (R * Q') * (y ^ 2 + y + 1) = 3 * x * (7 * (R * Q' * Ry)) := by rw [hΦy]; ring
  have e2 : 3 * x * (7 * (R * Q' * Ry)) < 3 * x * (4 * (y * (Q' + 2))) :=
    mul_lt_mul_of_pos_left h1 (by linarith)
  have hRQ : 0 < R * Q' := mul_pos (by linarith) (by linarith)
  have h2 : 7 * (R * Q') * y < 12 * x * (Q' + 2) := by
    by_contra hcon
    push Not at hcon
    have e3 := mul_le_mul_of_nonneg_right hcon hy0.le
    have e4 : 0 < R * Q' * y := mul_pos hRQ hy0
    linarith
  have h3 : 12 * x * (Q' + 2) < 12 * y * (Q' + 2) := by
    have := mul_lt_mul_of_pos_right hxy (by linarith : (0 : ℤ) < Q' + 2)
    linarith
  have h4 : y * (7 * (R * Q')) < y * (12 * (Q' + 2)) := by
    have e5 : y * (7 * (R * Q')) = 7 * (R * Q') * y := by ring
    have e6 : y * (12 * (Q' + 2)) = 12 * y * (Q' + 2) := by ring
    rw [e5, e6]
    linarith
  have h5 := lt_of_mul_lt_mul_left h4 hy0.le
  by_contra hcon
  push Not at hcon
  have := mul_le_mul_of_nonneg_right hcon (by linarith : (0 : ℤ) ≤ Q')
  linarith

set_option maxHeartbeats 1600000 in
/-- **In the branch `q + x + 1 = p`, `y ∣ Φ(q)` and `x² ∤ Φ(y)` give `Φ(x) = 3p`.** -/
theorem h2_q0_y_R1 {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) (hyq : y ∣ q ^ 2 + q + 1)
    (hxc : ¬ x ^ 2 ∣ y ^ 2 + y + 1) : x ^ 2 + x + 1 = 3 * p := by
  have hqx := h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hq
    hpq hqM
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  have hyp1 : y ≠ p := by
    intro hyp0
    apply hnp
    rw [← hyp0]
    exact dvd_pow (((dvd_mul_left y x).mul_left _).mul_left _) two_ne_zero
  have hyx : ¬ y ∣ x ^ 2 + x + 1 := fun hyx =>
    h2_mutual_false hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hyx
  have hx13 : 13 ≤ x := by
    have h7 := ge7_of_prime_mod3 hxp hx3
    by_contra hc
    have h10 : x = 10 := by omega
    rw [h10] at hxp
    norm_num at hxp
  have hxq : ¬ x ∣ q ^ 2 + q + 1 := by
    intro hxq
    have hΦ := h2_q0_vieta hp hxp hqx hpq hxq
    rw [hΦ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hy hxp).1 h1
      omega
    · exact hyp1 ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1)
  obtain ⟨u, d, c, Rx, Ry, hΦx, hΦy, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3RR, hRRa⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hp3 : p ≠ 3 := by omega
  have hcp3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp3 (three_dvd_phi hx3) hpx
  have hXB : q ^ 2 + q + 1 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := Finset.dvd_prod_of_mem _ hq
  obtain ⟨Q, hQ⟩ := hpq
  have hyQ : y ∣ Q := by
    rw [hQ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1) hyp1
    · exact h1
  obtain ⟨Q', hQ'⟩ := hyQ
  have hc : c = 1 := by
    by_contra hc0
    have hc2' : c = 2 := by omega
    exact hxc ⟨3 * Ry, by rw [hΦy, hc2']; ring⟩
  subst hc
  -- `y ∤ Q'`: `Q < y²`
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have hQy : ¬ y ∣ Q' := by
    rintro ⟨k, hk⟩
    have hk0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hQ', hk, h0] at hQ
        simp at hQ
      · exact h0
    have hlt := q0_Q_lt_sq (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ))
      (R := (R : ℤ)) (Q := (Q : ℤ)) (by exact_mod_cast hx13) (by exact_mod_cast hxy)
      (by exact_mod_cast hq5) (by exact_mod_cast hR1) (by positivity) (by exact_mod_cast hR)
      (by exact_mod_cast hQ) (by exact_mod_cast hqx)
    have hQk : (Q : ℤ) = y * (y * k) := by rw [hQ', hk]; push_cast; ring
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk0
    have hy0 : (0 : ℤ) ≤ y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg hy0 hy0)]
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p, by rw [hR]; ring⟩
  have hQq : Q' ∣ q ^ 2 + q + 1 := ⟨p * y, by rw [hQ, hQ']; ring⟩
  have hRyy : Ry ∣ y ^ 2 + y + 1 := ⟨3 * x ^ 1, by rw [hΦy]; ring⟩
  -- `3 ∤ R Q' R_y`
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p * k, by rw [hR]; ring⟩)
  have h3q : ¬ 3 ∣ q ^ 2 + q + 1 := by
    intro h3
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
    have : q ^ 2 + q + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have h3Ry : ¬ 3 ∣ Ry := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x ^ 1 * k, by rw [hΦy]; ring⟩)
  have h3S : ¬ 3 ∣ R * Q' * Ry := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h1 with h2 | h2
      · exact h3R h2
      · exact h3q (h2.trans hQq)
    · exact h3Ry h1
  -- `R Q' R_y ∣ a(h²)`
  have hS : R * Q' * Ry ∣ a (h ^ 2) := by
    obtain ⟨W, hW⟩ := hXB
    have hdv : (p ^ 2 * y) * (9 * (R * Q' * Ry)) ∣
        (p ^ 2 * y) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * W * x, ?_⟩
      have e2 : (p ^ 2 * y) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hW, hQ, hQ', hR, hΦy]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pow_pos hp.pos 2) hy.pos) hdv
    have h1d : R * Q' * Ry ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y) =
          a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by ring
      rw [← e3]
      exact (dvd_mul_left (R * Q' * Ry) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * Q' * Ry →
        l ∣ x ^ 2 + x + 1 ∨ l ∣ q ^ 2 + q + 1 ∨ l ∣ y ^ 2 + y + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
        · exact Or.inl (h2.trans hRx)
        · exact Or.inr (Or.inl (h2.trans hQq))
      · exact Or.inr (Or.inr (h1.trans hRyy))
    have hc2' : Nat.Coprime (R * Q' * Ry) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi q h
      · exact two_not_dvd_phi y h
    have hcB : Nat.Coprime (R * Q' * Ry) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have hxx : ¬ x ∣ x ^ 2 + x + 1 := by
      intro hd
      have h1 : x ∣ 1 := (Nat.dvd_add_right ⟨x + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcx : Nat.Coprime (R * Q' * Ry) x := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hxp).2
      intro hd
      rcases (Nat.Prime.dvd_mul hxp).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
        · exact hxx (h2.trans hRx)
        · exact hxq (h2.trans hQq)
      · exact hxRy h1
    have hyy : ¬ y ∣ y ^ 2 + y + 1 := by
      intro hd
      have h1 : y ∣ 1 := (Nat.dvd_add_right ⟨y + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcy : Nat.Coprime (R * Q' * Ry) y := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hy).2
      intro hd
      rcases (Nat.Prime.dvd_mul hy).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hy).1 h1 with h2 | h2
        · exact hyx (h2.trans hRx)
        · exact hQy h2
      · exact hyy (h1.trans hRyy)
    have h4 : Nat.Coprime (R * Q' * Ry) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * Q' * Ry) (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB))
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 hcx) hcy)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * Q' * Ry) < 4 * p ^ 2 := sigma_bound hh hshape hp hj hB e hS h3S
  -- positivity of the cofactors
  have hQ1 : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | h0
    · rw [hQ', h0] at hQ
      simp at hQ
    · exact h0
  have hRy1 : 1 ≤ Ry := by
    rcases Nat.eq_zero_or_pos Ry with h0 | h0
    · rw [h0] at hΦy
      simp at hΦy
    · exact h0
  have hQ'' : q ^ 2 + q + 1 = p * (y * Q') := by rw [hQ, hQ']
  have hΦy' : y ^ 2 + y + 1 = 3 * (x * Ry) := by rw [hΦy, pow_one]
  have h7 := q0_yR_arith (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ)) (R := (R : ℤ))
    (Q' := (Q' : ℤ)) (Ry := (Ry : ℤ))
    (by exact_mod_cast hx13) (by exact_mod_cast hxy) (by exact_mod_cast hq5)
    (by exact_mod_cast hR1) (by exact_mod_cast hQ1) (by exact_mod_cast hRy1)
    (by exact_mod_cast hR) (by exact_mod_cast hQ'') (by exact_mod_cast hqx)
    (by exact_mod_cast hΦy') (by exact_mod_cast hsb)
  have h7' : R < 7 := by exact_mod_cast h7
  interval_cases R
  · rw [hR]
    ring
  · exact absurd ⟨3 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)
  · exact absurd (dvd_refl 3) h3R
  · exact absurd ⟨6 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)
  · exact absurd ⟨3 * p, by rw [hR]; ring⟩
      (not_dvd_phi_of_mod_three_eq_two (q := 5) (x := x) Nat.prime_five (by norm_num))
  · exact absurd ⟨9 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)

-- ### Chains 16–17: the family R = 1 is empty, so y ∣ Φ(q) gives x² ∣ Φ(y)

set_option maxHeartbeats 1600000 in
/-- The integer core of the `R = 1` family (chain 16, theorem 16): with `n = (u + 7y + 7)/x`,
`n ≡ 2 (mod 3)`, `n ≡ 5 (mod 8)` and `n > 7`, so `n ≥ 29` and `y ≥ 4x`, against the sigma bound. -/
theorem q0_R1_vieta {x y u : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hx8 : x % 8 = 7) (hx3 : x % 3 = 1)
    (hy3 : y % 3 = 1) (hy2 : y % 2 = 1) (hu3 : u % 3 = 0) (hu1 : 1 ≤ u)
    (huy : u * y = x ^ 2 - 5 * x + 7) (hxu : x ∣ u + 7 * y + 7)
    (hsb : 7 * u * (y ^ 2 + y + 1) < 12 * x * (x ^ 2 + x + 1)) : False := by
  obtain ⟨n, hn⟩ := hxu
  have hy0 : 0 < y := by linarith
  have hux : u < x := by
    by_contra hcon
    push Not at hcon
    have h1 : x * y ≤ u * y := mul_le_mul_of_nonneg_right hcon hy0.le
    have h2 : x * x < x * y := mul_lt_mul_of_pos_left hxy (by linarith)
    have h3 : x ^ 2 = x * x := by ring
    linarith
  have hn3 : n % 3 = 2 := by
    have h1 : (x * n) % 3 = 2 := by rw [← hn]; omega
    have h2 := Int.mul_emod x n 3
    rw [hx3] at h2
    omega
  have key : x * (n * y) = x * x - 5 * x + 7 + 7 * (y * y) + 7 * y := by
    linear_combination (-y) * hn + huy
  have hn8 : n % 8 = 5 := by
    have f1 := Int.mul_emod x (n * y) 8
    rw [hx8] at f1
    have f2 := Int.mul_emod n y 8
    have f3 := Int.mul_emod y y 8
    have f4 := Int.mul_emod x x 8
    rw [hx8] at f4
    have hr0 : 0 ≤ y % 8 := Int.emod_nonneg y (by norm_num)
    have hr1 : y % 8 < 8 := Int.emod_lt_of_pos y (by norm_num)
    have hs0 : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
    have hs1 : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
    have hyr : y % 2 = (y % 8) % 2 := by omega
    generalize hr : y % 8 = r at f2 f3 hr0 hr1 hyr
    generalize hs : n % 8 = s at f2 hs0 hs1 ⊢
    interval_cases r <;> interval_cases s <;> omega
  have hn7 : 7 < n := by
    by_contra hcon
    push Not at hcon
    have h1 : x * n ≤ x * 7 := mul_le_mul_of_nonneg_left hcon (by linarith)
    linarith
  have hn29 : 29 ≤ n := by omega
  have hy4 : 4 * x ≤ y := by
    have h1 : x * 29 ≤ x * n := mul_le_mul_of_nonneg_left hn29 (by linarith)
    have h2 : 28 * x - 7 < 7 * y := by linarith
    omega
  have hpos : 0 < x ^ 2 - 5 * x + 7 := by rw [← huy]; exact mul_pos (by linarith) hy0
  have e1 : 7 * u * (y ^ 2 + y + 1) = 7 * (x ^ 2 - 5 * x + 7) * (y + 1) + 7 * u := by
    linear_combination 7 * (y + 1) * huy
  have hmul : (x ^ 2 - 5 * x + 7) * (4 * x + 1) ≤ (x ^ 2 - 5 * x + 7) * (y + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have hx2 : 0 ≤ x ^ 2 * (16 * x - 145) := mul_nonneg (sq_nonneg x) (by linarith)
  linarith

set_option maxHeartbeats 1600000 in
/-- **The `R = 1` family is empty** (chain 16, theorem 16): `Φ(x) = 3p`, `Φ(q) = p y Q'`,
`q + x + 1 = p`, `Φ(y) = 3 x R_y` and `7(p + 1) Q' R_y < 4p²` give the hypotheses of `q0_R1_vieta`
with `u = 3Q'`: `u y = Φ(x − 3)`, `x ∣ u + 7y + 7` (from `x ∣ u Φ(y)`), `x ≡ 7 (mod 8)` (from
`Φ(x) = 3p ≡ 1`) and `7 u Φ(y) < 12 x Φ(x)` (from `7 Q' R_y < 4p`). -/
theorem q0_R1_false {p x y q Q' Ry : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hx2 : x % 2 = 1)
    (hy2 : y % 2 = 1) (hp8 : p % 8 = 3) (hx3 : x % 3 = 1) (hy3 : y % 3 = 1) (hQ1 : 1 ≤ Q')
    (hR : x ^ 2 + x + 1 = 3 * p) (hQ : q ^ 2 + q + 1 = p * (y * Q'))
    (hqx : q + x + 1 = p) (hΦy : y ^ 2 + y + 1 = 3 * (x * Ry))
    (hsb : 7 * (p + 1) * (Q' * Ry) < 4 * p ^ 2) : False := by
  have hp0 : 0 < p := by nlinarith [sq_nonneg x]
  have hyQ : y * Q' = p - 2 * x + 2 := by
    have h0 : p * (y * Q' - (p - 2 * x + 2)) = 0 := by
      linear_combination (-1 : ℤ) * hQ + (q + p - x) * hqx + hR
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have huy : 3 * Q' * y = x ^ 2 - 5 * x + 7 := by linear_combination 3 * hyQ - hR
  have hxu : x ∣ 3 * Q' + 7 * y + 7 := by
    have e1 : 3 * Q' + 7 * y + 7 = 3 * Q' * (y ^ 2 + y + 1) - x * (x * y - 5 * y + x - 5) := by
      linear_combination (-(y + 1)) * huy
    rw [e1, hΦy]
    exact dvd_sub ⟨3 * Q' * 3 * Ry, by ring⟩ (dvd_mul_right x _)
  have hx8 : x % 8 = 7 := by
    have h1 : (x * x + x + 1) % 8 = 1 := by
      have e2 : x * x + x + 1 = 3 * p := by linear_combination hR
      rw [e2]
      omega
    have h2 := Int.mul_emod x x 8
    have hr0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
    have hr1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
    generalize hr : x % 8 = r at h2 hr0 hr1 ⊢
    interval_cases r <;> omega
  have h7s : 7 * (Q' * Ry) < 4 * p := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℤ) ≤ p + 1)
    linarith
  have hsig : 7 * (3 * Q') * (y ^ 2 + y + 1) < 12 * x * (x ^ 2 + x + 1) := by
    have e3 : 7 * (3 * Q') * (y ^ 2 + y + 1) = 9 * x * (7 * (Q' * Ry)) := by rw [hΦy]; ring
    have e4 : 12 * x * (x ^ 2 + x + 1) = 9 * x * (4 * p) := by rw [hR]; ring
    rw [e3, e4]
    exact mul_lt_mul_of_pos_left h7s (by linarith)
  exact q0_R1_vieta (u := 3 * Q') hx13 hxy hx8 hx3 hy3 hy2 (by omega) (by linarith) huy hxu hsig

set_option maxHeartbeats 1600000 in
/-- **In the branch `q + x + 1 = p`, `y ∣ Φ(q)` gives `x² ∣ Φ(y)`.** Otherwise the proof of
`h2_q0_y_R1` gives `Φ(x) = 3p` and then `q0_R1_false`. -/
theorem h2_q0_y_c2 {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) (hyq : y ∣ q ^ 2 + q + 1) :
    x ^ 2 ∣ y ^ 2 + y + 1 := by
  by_contra hxc
  have hqx := h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hq
    hpq hqM
  obtain ⟨hqP, hq3, hq5⟩ := hB q hq
  have hyp1 : y ≠ p := by
    intro hyp0
    apply hnp
    rw [← hyp0]
    exact dvd_pow (((dvd_mul_left y x).mul_left _).mul_left _) two_ne_zero
  have hyx : ¬ y ∣ x ^ 2 + x + 1 := fun hyx =>
    h2_mutual_false hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hyx
  have hx13 : 13 ≤ x := by
    have h7 := ge7_of_prime_mod3 hxp hx3
    by_contra hc
    have h10 : x = 10 := by omega
    rw [h10] at hxp
    norm_num at hxp
  have hxq : ¬ x ∣ q ^ 2 + q + 1 := by
    intro hxq
    have hΦ := h2_q0_vieta hp hxp hqx hpq hxq
    rw [hΦ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hy hxp).1 h1
      omega
    · exact hyp1 ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1)
  obtain ⟨u, d, c, Rx, Ry, hΦx, hΦy, hu1, hu2, hd2, hc1, hc2, hpRx, hyRx, hxRy, h3RR, hRRa⟩ :=
    h2_shape hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e
  have hp3 : p ≠ 3 := by omega
  have hcp3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp3 (three_dvd_phi hx3) hpx
  have hXB : q ^ 2 + q + 1 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := Finset.dvd_prod_of_mem _ hq
  obtain ⟨Q, hQ⟩ := hpq
  have hyQ : y ∣ Q := by
    rw [hQ] at hyq
    rcases (Nat.Prime.dvd_mul hy).1 hyq with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1) hyp1
    · exact h1
  obtain ⟨Q', hQ'⟩ := hyQ
  have hc : c = 1 := by
    by_contra hc0
    have hc2' : c = 2 := by omega
    exact hxc ⟨3 * Ry, by rw [hΦy, hc2']; ring⟩
  subst hc
  -- `y ∤ Q'`: `Q < y²`
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have hQy : ¬ y ∣ Q' := by
    rintro ⟨k, hk⟩
    have hk0 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hQ', hk, h0] at hQ
        simp at hQ
      · exact h0
    have hlt := q0_Q_lt_sq (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ))
      (R := (R : ℤ)) (Q := (Q : ℤ)) (by exact_mod_cast hx13) (by exact_mod_cast hxy)
      (by exact_mod_cast hq5) (by exact_mod_cast hR1) (by positivity) (by exact_mod_cast hR)
      (by exact_mod_cast hQ) (by exact_mod_cast hqx)
    have hQk : (Q : ℤ) = y * (y * k) := by rw [hQ', hk]; push_cast; ring
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk0
    have hy0 : (0 : ℤ) ≤ y := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg hy0 hy0)]
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p, by rw [hR]; ring⟩
  have hQq : Q' ∣ q ^ 2 + q + 1 := ⟨p * y, by rw [hQ, hQ']; ring⟩
  have hRyy : Ry ∣ y ^ 2 + y + 1 := ⟨3 * x ^ 1, by rw [hΦy]; ring⟩
  -- `3 ∤ R Q' R_y`
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p * k, by rw [hR]; ring⟩)
  have h3q : ¬ 3 ∣ q ^ 2 + q + 1 := by
    intro h3
    obtain ⟨k, hk⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
    have : q ^ 2 + q + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have h3Ry : ¬ 3 ∣ Ry := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x ^ 1 * k, by rw [hΦy]; ring⟩)
  have h3S : ¬ 3 ∣ R * Q' * Ry := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h1 with h2 | h2
      · exact h3R h2
      · exact h3q (h2.trans hQq)
    · exact h3Ry h1
  -- `R Q' R_y ∣ a(h²)`
  have hS : R * Q' * Ry ∣ a (h ^ 2) := by
    obtain ⟨W, hW⟩ := hXB
    have hdv : (p ^ 2 * y) * (9 * (R * Q' * Ry)) ∣
        (p ^ 2 * y) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * W * x, ?_⟩
      have e2 : (p ^ 2 * y) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hW, hQ, hQ', hR, hΦy]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pow_pos hp.pos 2) hy.pos) hdv
    have h1d : R * Q' * Ry ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y) =
          a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) := by ring
      rw [← e3]
      exact (dvd_mul_left (R * Q' * Ry) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * Q' * Ry →
        l ∣ x ^ 2 + x + 1 ∨ l ∣ q ^ 2 + q + 1 ∨ l ∣ y ^ 2 + y + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
        · exact Or.inl (h2.trans hRx)
        · exact Or.inr (Or.inl (h2.trans hQq))
      · exact Or.inr (Or.inr (h1.trans hRyy))
    have hc2' : Nat.Coprime (R * Q' * Ry) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi q h
      · exact two_not_dvd_phi y h
    have hcB : Nat.Coprime (R * Q' * Ry) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have hxx : ¬ x ∣ x ^ 2 + x + 1 := by
      intro hd
      have h1 : x ∣ 1 := (Nat.dvd_add_right ⟨x + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcx : Nat.Coprime (R * Q' * Ry) x := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hxp).2
      intro hd
      rcases (Nat.Prime.dvd_mul hxp).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hxp).1 h1 with h2 | h2
        · exact hxx (h2.trans hRx)
        · exact hxq (h2.trans hQq)
      · exact hxRy h1
    have hyy : ¬ y ∣ y ^ 2 + y + 1 := by
      intro hd
      have h1 : y ∣ 1 := (Nat.dvd_add_right ⟨y + 1, by ring⟩).1 hd
      have := Nat.le_of_dvd one_pos h1
      omega
    have hcy : Nat.Coprime (R * Q' * Ry) y := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hy).2
      intro hd
      rcases (Nat.Prime.dvd_mul hy).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hy).1 h1 with h2 | h2
        · exact hyx (h2.trans hRx)
        · exact hQy h2
      · exact hyy (h1.trans hRyy)
    have h4 : Nat.Coprime (R * Q' * Ry) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * Q' * Ry) (4 * (∏ q ∈ B, q) ^ 2 * (x ^ 2 * y)) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB))
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 hcx) hcy)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * Q' * Ry) < 4 * p ^ 2 := sigma_bound hh hshape hp hj hB e hS h3S
  -- positivity of the cofactors
  have hQ1 : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | h0
    · rw [hQ', h0] at hQ
      simp at hQ
    · exact h0
  have hRy1 : 1 ≤ Ry := by
    rcases Nat.eq_zero_or_pos Ry with h0 | h0
    · rw [h0] at hΦy
      simp at hΦy
    · exact h0
  have hQ'' : q ^ 2 + q + 1 = p * (y * Q') := by rw [hQ, hQ']
  have hΦy' : y ^ 2 + y + 1 = 3 * (x * Ry) := by rw [hΦy, pow_one]
  have h7 := q0_yR_arith (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ)) (R := (R : ℤ))
    (Q' := (Q' : ℤ)) (Ry := (Ry : ℤ))
    (by exact_mod_cast hx13) (by exact_mod_cast hxy) (by exact_mod_cast hq5)
    (by exact_mod_cast hR1) (by exact_mod_cast hQ1) (by exact_mod_cast hRy1)
    (by exact_mod_cast hR) (by exact_mod_cast hQ'') (by exact_mod_cast hqx)
    (by exact_mod_cast hΦy') (by exact_mod_cast hsb)
  have h7' : R < 7 := by exact_mod_cast h7
  interval_cases R
  · have hR' : x ^ 2 + x + 1 = 3 * p := by rw [hR]; ring
    have hsb' : 7 * (p + 1) * (Q' * Ry) < 4 * p ^ 2 := by rw [one_mul] at hsb; exact hsb
    have hx2n : x % 2 = 1 := Nat.odd_iff.mp (hxp.odd_of_ne_two (by omega))
    have hy2n : y % 2 = 1 := Nat.odd_iff.mp (hy.odd_of_ne_two (by omega))
    exact q0_R1_false (p := (p : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (q := (q : ℤ))
      (Q' := (Q' : ℤ)) (Ry := (Ry : ℤ)) (by exact_mod_cast hx13) (by exact_mod_cast hxy)
      (by exact_mod_cast hx2n) (by exact_mod_cast hy2n) (by exact_mod_cast hp8)
      (by exact_mod_cast hx3) (by exact_mod_cast hy3) (by exact_mod_cast hQ1)
      (by exact_mod_cast hR') (by exact_mod_cast hQ'') (by exact_mod_cast hqx)
      (by exact_mod_cast hΦy') (by exact_mod_cast hsb')
  · exact absurd ⟨3 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)
  · exact absurd (dvd_refl 3) h3R
  · exact absurd ⟨6 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)
  · exact absurd ⟨3 * p, by rw [hR]; ring⟩
      (not_dvd_phi_of_mod_three_eq_two (q := 5) (x := x) Nat.prime_five (by norm_num))
  · exact absurd ⟨9 * p, by rw [hR]; ring⟩ (two_not_dvd_phi x)

/-- **With `x² ∣ Φ(y)`, no prime `s ∈ B` has `x ∣ Φ(s)`**: otherwise `h2a_shape` (where `x` has
weight `2` on the left) gives `Φ(y) = 3 x R_y` with `x ∤ R_y`. This excludes the branch (I) of
`H2`. -/
theorem h2_c2_not_xq {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1) (hxY : x ∣ y ^ 2 + y + 1)
    (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hx2 : x ^ 2 ∣ y ^ 2 + y + 1) : ∀ s ∈ B, ¬ x ∣ s ^ 2 + s + 1 := by
  intro s hs hxs
  obtain ⟨Rx, Ry, -, ey, -, -, hxRy, -⟩ :=
    h2a_shape hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp hs hxs e
  rw [ey] at hx2
  have h1 : x * x ∣ x * (3 * Ry) := by
    have e1 : x * x = x ^ 2 := by ring
    have e2 : x * (3 * Ry) = 3 * (x * Ry) := by ring
    rw [e1, e2]
    exact hx2
  have h2 : x ∣ 3 * Ry := Nat.dvd_of_mul_dvd_mul_left hxp.pos h1
  rcases (Nat.Prime.dvd_mul hxp).1 h2 with h3 | h3
  · have h4 := Nat.le_of_dvd (by norm_num) h3
    have h5 := ge7_of_prime_mod3 hxp hx3
    omega
  · exact hxRy h3

-- ### Chain 17: the side x ∣ Φ(q) of the branch q + x + 1 = p is empty

set_option maxHeartbeats 1600000 in
/-- The integer step of the side `x ∣ Φ(q)`: `2 ≤ R ≤ 5`. -/
theorem q0_x_R_range {x y p q R Ry : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hR1 : 1 ≤ R)
    (hR : x ^ 2 + x + 1 = 3 * (p * R)) (hΦy : y ^ 2 + y + 1 = 3 * (x * Ry))
    (hqx : q + x + 1 = p) (hΦq : q ^ 2 + q + 1 = x * p)
    (hsb : 7 * (p + 1) * (R * Ry) < 4 * p ^ 2) : 2 ≤ R ∧ R ≤ 5 := by
  have hp0 : 0 < p := by nlinarith [sq_nonneg x]
  have hq2 : q = 2 * x - 3 * R := by
    have h0 : p * (q - (2 * x - 3 * R)) = 0 := by
      linear_combination (-1 : ℤ) * hR + hΦq - (q - x) * hqx
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hp3 : p = 3 * x - 3 * R + 1 := by linarith
  have h7s : 7 * (R * Ry) < 4 * p := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon (by linarith : (0 : ℤ) ≤ p + 1)
    linarith
  have hRy3 : x < 3 * Ry := by
    by_contra hcon
    push Not at hcon
    have h1 : x * (3 * Ry) ≤ x * x := mul_le_mul_of_nonneg_left hcon (by linarith)
    nlinarith [mul_pos (by linarith : (0 : ℤ) < y - x) (by linarith : (0 : ℤ) < y + x)]
  constructor
  · by_contra hcon
    push Not at hcon
    have hR' : R = 1 := by omega
    subst hR'
    nlinarith
  · by_contra hcon
    push Not at hcon
    have h3 : 7 * R * (x + 1) ≤ 7 * R * (3 * Ry) :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    have h4 : 6 * x ≤ R * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **In the branch `q + x + 1 = p`, `x ∤ Φ(q)`**: the Lucas side closes by the sigma bound. -/
theorem h2_q0_x_false {h j p x y q : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpy : ¬ p ∣ y ^ 2 + y + 1) (hpx : p ∣ x ^ 2 + x + 1)
    (hxY : x ∣ y ^ 2 + y + 1) (hcop : h.Coprime ((∏ q ∈ B, q) * (x * y)))
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1)
    (hqM : q ^ 2 ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) : ¬ x ∣ q ^ 2 + q + 1 := by
  intro hxq
  have hqx := h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e hq
    hpq hqM
  have hΦ := h2_q0_vieta hp hxp hqx hpq hxq
  obtain ⟨R, Ry, ex, ey, -, -, -, -, h3R, -, hsb, -⟩ :=
    h2a_shape hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp hq hxq e
  have hx13 : 13 ≤ x := by
    have h7 := ge7_of_prime_mod3 hxp hx3
    by_contra hc
    have h10 : x = 10 := by omega
    rw [h10] at hxp
    norm_num at hxp
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at ex
      simp at ex
    · exact h0
  obtain ⟨hR2, hR5⟩ := q0_x_R_range (x := (x : ℤ)) (y := (y : ℤ)) (p := (p : ℤ)) (q := (q : ℤ))
    (R := (R : ℤ)) (Ry := (Ry : ℤ)) (by exact_mod_cast hx13) (by exact_mod_cast hxy)
    (by exact_mod_cast hR1) (by exact_mod_cast ex) (by exact_mod_cast ey)
    (by exact_mod_cast hqx) (by exact_mod_cast hΦ) (by exact_mod_cast hsb)
  have hR2' : 2 ≤ R := by exact_mod_cast hR2
  have hR5' : R ≤ 5 := by exact_mod_cast hR5
  interval_cases R
  · exact two_not_dvd_phi x ⟨3 * p, by rw [ex]; ring⟩
  · exact h3R ⟨Ry, by ring⟩
  · exact two_not_dvd_phi x ⟨6 * p, by rw [ex]; ring⟩
  · exact not_dvd_phi_of_mod_three_eq_two (q := 5) (x := x) Nat.prime_five (by norm_num)
      ⟨3 * p, by rw [ex]; ring⟩

-- ### Chain 18: with q₁ ∣ p + 1 supplying y, the branch q + x + 1 = p is empty

set_option maxHeartbeats 1600000 in
/-- The first half of `q0_R1_vieta`: with `n = (u + 7y + 7)/x`, `n ≡ 2 (mod 3)`,
`n ≡ 5 (mod 8)` and `n > 7`, so `n ≥ 29` and `y ≥ 4x`. -/
theorem q0_R1_y4 {x y u : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hx8 : x % 8 = 7) (hx3 : x % 3 = 1)
    (hy3 : y % 3 = 1) (hy2 : y % 2 = 1) (hu3 : u % 3 = 0) (hu1 : 1 ≤ u)
    (huy : u * y = x ^ 2 - 5 * x + 7) (hxu : x ∣ u + 7 * y + 7) : 4 * x ≤ y := by
  obtain ⟨n, hn⟩ := hxu
  have hy0 : 0 < y := by linarith
  have hux : u < x := by
    by_contra hcon
    push Not at hcon
    have h1 : x * y ≤ u * y := mul_le_mul_of_nonneg_right hcon hy0.le
    have h2 : x * x < x * y := mul_lt_mul_of_pos_left hxy (by linarith)
    have h3 : x ^ 2 = x * x := by ring
    linarith
  have hn3 : n % 3 = 2 := by
    have h1 : (x * n) % 3 = 2 := by rw [← hn]; omega
    have h2 := Int.mul_emod x n 3
    rw [hx3] at h2
    omega
  have key : x * (n * y) = x * x - 5 * x + 7 + 7 * (y * y) + 7 * y := by
    linear_combination (-y) * hn + huy
  have hn8 : n % 8 = 5 := by
    have f1 := Int.mul_emod x (n * y) 8
    rw [hx8] at f1
    have f2 := Int.mul_emod n y 8
    have f3 := Int.mul_emod y y 8
    have f4 := Int.mul_emod x x 8
    rw [hx8] at f4
    have hr0 : 0 ≤ y % 8 := Int.emod_nonneg y (by norm_num)
    have hr1 : y % 8 < 8 := Int.emod_lt_of_pos y (by norm_num)
    have hs0 : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
    have hs1 : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
    have hyr : y % 2 = (y % 8) % 2 := by omega
    generalize hr : y % 8 = r at f2 f3 hr0 hr1 hyr
    generalize hs : n % 8 = s at f2 hs0 hs1 ⊢
    interval_cases r <;> interval_cases s <;> omega
  have hn7 : 7 < n := by
    by_contra hcon
    push Not at hcon
    have h1 : x * n ≤ x * 7 := mul_le_mul_of_nonneg_left hcon (by linarith)
    linarith
  have hn29 : 29 ≤ n := by omega
  have h1 : x * 29 ≤ x * n := mul_le_mul_of_nonneg_left hn29 (by linarith)
  have h2 : 28 * x - 7 < 7 * y := by linarith
  omega

set_option maxHeartbeats 1600000 in
/-- **Integer core of chain 18.** `Φ(x) = 3pR` with `R = 1` or `R ≥ 7`, `Φ(q) = p y Q'`,
`q + x + 1 = p`, `Φ(y) = 3x²S`, `Φ(q₁) = y W` with `q₁ ≡ 2 (mod 3)`, and
`7(p + 1) R S Q' W < 4p²` are incompatible. -/
theorem q0_c2_core {p x y q q1 R Q' S W : ℤ} (hx13 : 13 ≤ x) (hxy : x < y) (hx2 : x % 2 = 1)
    (hy2 : y % 2 = 1) (hp8 : p % 8 = 3) (hx3 : x % 3 = 1) (hy3 : y % 3 = 1) (hyP : Prime y)
    (hq5 : 5 ≤ q) (hq10 : 0 ≤ q1) (hq13 : q1 % 3 = 2) (hR17 : R = 1 ∨ 7 ≤ R)
    (hRo : R % 2 = 1) (hQ1 : 1 ≤ Q') (hS1 : 1 ≤ S)
    (hR : x ^ 2 + x + 1 = 3 * (p * R)) (hQ : q ^ 2 + q + 1 = p * (y * Q'))
    (hqx : q + x + 1 = p) (hΦy : y ^ 2 + y + 1 = 3 * (x ^ 2 * S))
    (hW : q1 ^ 2 + q1 + 1 = y * W)
    (hsb : 7 * (p + 1) * (R * S * Q' * W) < 4 * p ^ 2) : False := by
  have hR1 : 1 ≤ R := by rcases hR17 with h | h <;> linarith
  have hp0 : 0 < p := by linarith
  have hy0 : 0 < y := by linarith
  -- `y Q' = q − x + 3R` and `Φ(x − 3R) = 3R y Q'`
  have hyQ : y * Q' = q - x + 3 * R := by
    have h0 : p * (y * Q' - (q - x + 3 * R)) = 0 := by
      linear_combination (-1 : ℤ) * hQ + hR + (q - x) * hqx
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have hT : (x - 3 * R) ^ 2 + (x - 3 * R) + 1 = y * (3 * R * Q') := by
    linear_combination hR - 3 * R * hqx - 3 * R * hyQ
  have h3Rx : 3 * R < x := by
    by_contra hc
    push Not at hc
    have h1 : p * x ≤ p * (3 * R) := mul_le_mul_of_nonneg_left hc hp0.le
    have h2 : x * (x + 6) ≤ x * p := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  -- `q₁ ≥ y − x`: the roots of `Φ` modulo `y` are `t = x − 3R` and `y − 1 − t`
  have hq1x : y ≤ q1 + x := by
    by_contra hc
    push Not at hc
    have hdvd : y ∣ (q1 - (x - 3 * R)) * (q1 + (x - 3 * R) + 1) :=
      ⟨W - 3 * R * Q', by linear_combination hW - hT⟩
    rcases hyP.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · have : y * k ≤ y * (-1) := mul_le_mul_of_nonneg_left (by linarith) hy0.le
          linarith
        · exact h
        · have : y * 1 ≤ y * k := mul_le_mul_of_nonneg_left (by linarith) hy0.le
          linarith
      rw [hk0, mul_zero] at hk
      omega
    · have hk1 : 1 ≤ k := by
        by_contra hk'
        push Not at hk'
        have : y * k ≤ y * 0 := mul_le_mul_of_nonneg_left (by linarith) hy0.le
        linarith
      have : y * 1 ≤ y * k := mul_le_mul_of_nonneg_left hk1 hy0.le
      linarith
  -- `21x ≤ 13y` from `3x² ≤ Φ(y)`
  have hyS : 3 * x ^ 2 ≤ y ^ 2 + y + 1 := by
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℤ) ≤ 3 * x ^ 2)
    nlinarith
  have h13 : 21 * x ≤ 13 * y := by
    by_contra hc
    push Not at hc
    have h1 : 0 < (21 * x - 13 * y) * (21 * x + 13 * y) :=
      mul_pos (by linarith) (by linarith)
    have h2 : x * 13 ≤ x * x := mul_le_mul_of_nonneg_left hx13 (by linarith)
    nlinarith
  -- `7W > y`
  have hW7 : y < 7 * W := by
    have hq1 : y - x ≤ q1 := by linarith
    have hyx0 : 0 ≤ y - x := by linarith
    have hsq : (y - x) * (y - x) ≤ q1 * q1 := mul_le_mul hq1 hq1 hyx0 hq10
    have h8 : 8 * y ≤ 21 * (y - x) := by linarith
    have h64 : (8 * y) * (8 * y) ≤ (21 * (y - x)) * (21 * (y - x)) :=
      mul_le_mul h8 h8 (by linarith) (by linarith)
    by_contra hc
    push Not at hc
    have h1 : y * (7 * W) ≤ y * y := mul_le_mul_of_nonneg_left hc hy0.le
    nlinarith [sq_nonneg y]
  -- the budget: `R S Q' y < 4p`
  have hRSQ0 : 0 < R * S * Q' := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hRSQ : 0 < (p + 1) * (R * S * Q') := mul_pos (by linarith) hRSQ0
  have hB2 : (p + 1) * (R * S * Q') * y < 4 * p ^ 2 := by
    have := mul_lt_mul_of_pos_left hW7 hRSQ
    nlinarith
  have hB3 : R * S * Q' * y < 4 * p := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℤ) ≤ p + 1)
    nlinarith
  have hpe : p = 2 * x - 3 * R + 1 + y * Q' := by linarith
  have hQy0 : 0 ≤ Q' * y := mul_nonneg (by linarith) hy0.le
  rcases hR17 with hR1' | hR7
  · -- `R = 1`: `y ≥ 4x` gives `S ≥ 6`, against `S Q' y < 4p`
    subst hR1'
    have hx8 : x % 8 = 7 := by
      have h1 : (x * x + x + 1) % 8 = 1 := by
        have e2 : x * x + x + 1 = 3 * p := by linear_combination hR
        rw [e2]
        omega
      have h2 := Int.mul_emod x x 8
      have hr0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
      have hr1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
      generalize hr : x % 8 = r at h2 hr0 hr1 ⊢
      interval_cases r <;> omega
    have huy : 3 * Q' * y = x ^ 2 - 5 * x + 7 := by
      linear_combination 3 * hyQ + 3 * hqx - hR
    have hxu : x ∣ 3 * Q' + 7 * y + 7 := by
      have e1 : 3 * Q' + 7 * y + 7 = 3 * Q' * (y ^ 2 + y + 1) - x * (x * y - 5 * y + x - 5) := by
        linear_combination (-(y + 1)) * huy
      rw [e1, hΦy]
      exact dvd_sub ⟨3 * Q' * 3 * x * S, by ring⟩ (dvd_mul_right x _)
    have hy4 := q0_R1_y4 (u := 3 * Q') hx13 hxy hx8 hx3 hy3 hy2 (by omega) (by linarith) huy hxu
    have hS6 : 6 ≤ S := by
      by_contra hc
      push Not at hc
      have h1 : 4 * x * (4 * x) ≤ y * y := mul_le_mul hy4 hy4 (by linarith) (by linarith)
      have h2 : x ^ 2 * S ≤ x ^ 2 * 5 := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg x)
      nlinarith [sq_nonneg x]
    have h6 : 6 * (Q' * y) ≤ S * (Q' * y) := mul_le_mul_of_nonneg_right hS6 hQy0
    have hQy : 1 * y ≤ Q' * y := mul_le_mul_of_nonneg_right hQ1 hy0.le
    nlinarith
  · -- `R ≥ 7`: `R = 7`, `S = Q' = 1`, then a contradiction modulo `8`
    have hK : 7 * (Q' * y) ≤ R * S * (Q' * y) := by
      have h1 : 7 ≤ R * S := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 hQy0
    have h58 : 8 * x ≤ 5 * y := by linarith
    have hQ'1 : Q' = 1 := by
      by_contra hc
      have hQ2 : 2 ≤ Q' := by omega
      have : 2 * y ≤ Q' * y := mul_le_mul_of_nonneg_right hQ2 hy0.le
      nlinarith
    subst hQ'1
    have hRS : R * S ≤ 8 := by
      by_contra hc
      push Not at hc
      have h9 : 9 * y ≤ R * S * y := mul_le_mul_of_nonneg_right (by omega) hy0.le
      nlinarith
    have hS1' : S = 1 := by
      by_contra hc
      have : 2 ≤ S := by omega
      nlinarith
    subst hS1'
    have hR7' : R = 7 := by omega
    subst hR7'
    have hx8 : x % 8 = 5 := by
      have h1 : (x * x + x + 1) % 8 = 7 := by
        have e2 : x * x + x + 1 = 21 * p := by linear_combination hR
        rw [e2]
        omega
      have h2 := Int.mul_emod x x 8
      have hr0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
      have hr1 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
      generalize hr : x % 8 = r at h2 hr0 hr1 ⊢
      interval_cases r <;> omega
    have hy8 : y % 8 = 5 := by omega
    have h3 : (y * y + y + 1) % 8 = (3 * (x * x)) % 8 := by
      have e3 : y * y + y + 1 = 3 * (x * x) := by linear_combination hΦy
      rw [e3]
    have f1 := Int.mul_emod y y 8
    have f2 := Int.mul_emod x x 8
    rw [hy8] at f1
    rw [hx8] at f2
    omega

/-- `R ∣ Φ(x)/3` with `2, 3, 5 ∤ R` is `1` or at least `7`. -/
theorem R_one_or_ge7 {R : ℕ} (h1 : 1 ≤ R) (h2 : ¬ 2 ∣ R) (h3 : ¬ 3 ∣ R) (h5 : ¬ 5 ∣ R) :
    (R = 1 ∨ 7 ≤ R) ∧ R % 2 = 1 := by
  refine ⟨?_, Nat.two_dvd_ne_zero.mp h2⟩
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases R <;> omega

set_option maxHeartbeats 1600000 in
/-- **The branch (II) of the second `p` from `Φ(q)` is empty.** With `q ∈ B`, `p ∣ Φ(q)`,
`q ∤ p + 1`, `q + x + 1 = p`, `y ∣ Φ(q)`, `x² ∣ Φ(y)` and a prime `q₁ ∈ B` with
`q₁ ∣ p + 1` and `y ∣ Φ(q₁)`, the equation (E) fails: it gives `R S Q' W ∣ a(h²)` and then
`q0_c2_core`. -/
theorem h2_q0_II_false {h j p x y q q1 : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hx7 : x ≠ 7) (hy : y.Prime) (hy3 : y % 3 = 1)
    (hxy : x < y) (hpx : p ∣ x ^ 2 + x + 1)
    (hnp : ¬ p ∣ (h * ((∏ q ∈ B, q) * (x * y))) ^ 2)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq : q ∈ B) (hpq : p ∣ q ^ 2 + q + 1) (hqp : ¬ q ∣ p + 1) (hqx : q + x + 1 = p)
    (hyq : y ∣ q ^ 2 + q + 1) (hc2 : x ^ 2 ∣ y ^ 2 + y + 1)
    (hq1 : q1 ∈ B) (hq1p : q1 ∣ p + 1) (hyq1 : y ∣ q1 ^ 2 + q1 + 1) : False := by
  obtain ⟨-, hq3, hq5⟩ := hB q hq
  obtain ⟨-, hq13, -⟩ := hB q1 hq1
  have hne : q ≠ q1 := by
    rintro rfl
    exact hqp hq1p
  have hyp1 : y ≠ p := by
    intro hyp0
    apply hnp
    rw [← hyp0]
    exact dvd_pow (((dvd_mul_left y x).mul_left _).mul_left _) two_ne_zero
  have hx13 : 13 ≤ x := by
    have h7 := ge7_of_prime_mod3 hxp hx3
    by_contra hc
    have h10 : x = 10 := by omega
    rw [h10] at hxp
    norm_num at hxp
  have hp3 : p ≠ 3 := by omega
  have hcp3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
  obtain ⟨R, hR⟩ : 3 * p ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp3 (three_dvd_phi hx3) hpx
  obtain ⟨Q, hQ⟩ := hpq
  have hyQ : y ∣ Q := by
    have hyq' := hyq
    rw [hQ] at hyq'
    rcases (Nat.Prime.dvd_mul hy).1 hyq' with h1 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hy hp).1 h1) hyp1
    · exact h1
  obtain ⟨Q', hQ'⟩ := hyQ
  have hx3n : x ≠ 3 := by omega
  have hc3x : Nat.Coprime 3 (x ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_three hxp).2 (Ne.symm hx3n))
  obtain ⟨S, hS⟩ : 3 * x ^ 2 ∣ y ^ 2 + y + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc3x (three_dvd_phi hy3) hc2
  obtain ⟨W, hW⟩ := hyq1
  -- `R = 1` or `R ≥ 7`
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p * k, by rw [hR]; ring⟩)
  have h2R : ¬ 2 ∣ R := fun h2 => two_not_dvd_phi x (by
    obtain ⟨k, rfl⟩ := h2
    exact ⟨3 * p * k, by rw [hR]; ring⟩)
  have h5R : ¬ 5 ∣ R := fun h5 =>
    not_dvd_phi_of_mod_three_eq_two (q := 5) (x := x) Nat.prime_five (by norm_num) (by
      obtain ⟨k, rfl⟩ := h5
      exact ⟨3 * p * k, by rw [hR]; ring⟩)
  obtain ⟨hR17, hRo⟩ := R_one_or_ge7 hR1 h2R h3R h5R
  have hS1 : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [h0] at hS
      simp at hS
    · exact h0
  have hQ1 : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with h0 | h0
    · rw [hQ', h0] at hQ
      simp at hQ
    · exact h0
  -- `3 ∤ R S Q' W`
  have h3S : ¬ 3 ∣ S := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x ^ 2 * k, by rw [hS]; ring⟩)
  have h3q : ∀ s : ℕ, s % 3 = 2 → ¬ 3 ∣ s ^ 2 + s + 1 := by
    intro s hs h3
    obtain ⟨k, hk⟩ : ∃ k, s = 3 * k + 2 := ⟨s / 3, by omega⟩
    have : s ^ 2 + s + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p, by rw [hR]; ring⟩
  have hSy : S ∣ y ^ 2 + y + 1 := ⟨3 * x ^ 2, by rw [hS]; ring⟩
  have hQq : Q' ∣ q ^ 2 + q + 1 := ⟨p * y, by rw [hQ, hQ']; ring⟩
  have hWq : W ∣ q1 ^ 2 + q1 + 1 := ⟨y, by rw [hW]; ring⟩
  have h3all : ¬ 3 ∣ R * S * Q' * W := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h2 with h4 | h4
        · exact h3R h4
        · exact h3S h4
      · exact h3q q hq3 (h2.trans hQq)
    · exact h3q q1 hq13 (h1.trans hWq)
  -- `R S Q' W ∣ a(h²)`: cancel `p² x² y²` in (E)
  have hsub : ({q, q1} : Finset ℕ) ⊆ B := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs'
    · exact hq
    · rw [Finset.mem_singleton.1 hs']
      exact hq1
  obtain ⟨V, hV⟩ : (q ^ 2 + q + 1) * (q1 ^ 2 + q1 + 1) ∣ ∏ s ∈ B, (s ^ 2 + s + 1) := by
    have := Finset.prod_dvd_prod_of_subset {q, q1} B (fun s => s ^ 2 + s + 1) hsub
    rwa [Finset.prod_pair hne] at this
  have hRSQW : R * S * Q' * W ∣ a (h ^ 2) := by
    have hdv : (p ^ 2 * x ^ 2 * y ^ 2) * (9 * (R * S * Q' * W)) ∣
        (p ^ 2 * x ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * V, ?_⟩
      have e2 : (p ^ 2 * x ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hV, hQ, hQ', hW, hR, hS]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hxp.pos 2)) (pow_pos hy.pos 2)) hdv
    have h1d : R * S * Q' * W ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 = a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2) := by
        ring
      rw [← e3]
      exact (dvd_mul_left (R * S * Q' * W) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * S * Q' * W →
        l ∣ x ^ 2 + x + 1 ∨ l ∣ y ^ 2 + y + 1 ∨ l ∣ q ^ 2 + q + 1 ∨
          l ∣ q1 ^ 2 + q1 + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hl).1 h2 with h4 | h4
          · exact Or.inl (h4.trans hRx)
          · exact Or.inr (Or.inl (h4.trans hSy))
        · exact Or.inr (Or.inr (Or.inl (h2.trans hQq)))
      · exact Or.inr (Or.inr (Or.inr (h1.trans hWq)))
    have hc2' : Nat.Coprime (R * S * Q' * W) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h | h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi y h
      · exact two_not_dvd_phi q h
      · exact two_not_dvd_phi q1 h
    have hcB : Nat.Coprime (R * S * Q' * W) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h | h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have h4 : Nat.Coprime (R * S * Q' * W) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * S * Q' * W) (4 * (∏ q ∈ B, q) ^ 2) :=
      Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * S * Q' * W) < 4 * p ^ 2 :=
    sigma_bound hh hshape hp hj hB e hRSQW h3all
  -- the integer core
  have hx2n : x % 2 = 1 := Nat.odd_iff.mp (hxp.odd_of_ne_two (by omega))
  have hy2n : y % 2 = 1 := Nat.odd_iff.mp (hy.odd_of_ne_two (by omega))
  have hR' : x ^ 2 + x + 1 = 3 * (p * R) := by rw [hR]; ring
  have hQ'' : q ^ 2 + q + 1 = p * (y * Q') := by rw [hQ, hQ']
  have hS' : y ^ 2 + y + 1 = 3 * (x ^ 2 * S) := by rw [hS]; ring
  have hR17' : (R : ℤ) = 1 ∨ 7 ≤ (R : ℤ) := by
    rcases hR17 with h | h
    · left
      exact_mod_cast h
    · right
      exact_mod_cast h
  exact q0_c2_core (p := (p : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (q := (q : ℤ))
    (q1 := (q1 : ℤ)) (R := (R : ℤ)) (Q' := (Q' : ℤ)) (S := (S : ℤ)) (W := (W : ℤ))
    (by exact_mod_cast hx13) (by exact_mod_cast hxy) (by exact_mod_cast hx2n)
    (by exact_mod_cast hy2n) (by exact_mod_cast hp8) (by exact_mod_cast hx3)
    (by exact_mod_cast hy3) (Nat.prime_iff_prime_int.mp hy) (by exact_mod_cast hq5)
    (by positivity) (by exact_mod_cast hq13) hR17' (by exact_mod_cast hRo)
    (by exact_mod_cast hQ1) (by exact_mod_cast hS1) (by exact_mod_cast hR')
    (by exact_mod_cast hQ'') (by exact_mod_cast hqx) (by exact_mod_cast hS')
    (by exact_mod_cast hW) (by exact_mod_cast hsb)

-- ### Chain 19: when p² ∣ Φ(x), then x² ∣ Φ(y) and y ∣ M σ(h²)

set_option maxHeartbeats 1600000 in
/-- Integer core of `alpha_c2`: `Φ(x) = 3p²R`, `Φ(y) = 3xS`, `x + 2 ≤ y` and
`7(p + 1)RS < 4p²` are incompatible. -/
theorem alpha_c1_core {p x y R S : ℤ} (hp : 0 < p) (hx : 0 < x) (hxy : x + 2 ≤ y) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (hRx : x ^ 2 + x + 1 = 3 * (p ^ 2 * R)) (hSy : y ^ 2 + y + 1 = 3 * (x * S))
    (hsb : 7 * (p + 1) * (R * S) < 4 * p ^ 2) : False := by
  have hRS : S ≤ R * S := by nlinarith
  have hb1 : 7 * (p + 1) * S < 4 * p ^ 2 := by
    have := mul_le_mul_of_nonneg_left hRS (by linarith : (0 : ℤ) ≤ 7 * (p + 1))
    linarith
  have h1 : 7 * S < 4 * p := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hp.le
    nlinarith
  have h2 : 3 * p ^ 2 ≤ x ^ 2 + x + 1 := by
    have := mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℤ) ≤ 3 * p ^ 2)
    nlinarith
  have h3 : x ^ 2 + 5 * x + 7 ≤ y ^ 2 + y + 1 := by
    have h0 : 0 ≤ x + 2 := by linarith
    have := mul_le_mul hxy hxy h0 (by linarith)
    nlinarith
  have h4 : 7 * x ^ 2 + 35 * x + 49 < 12 * x * p := by
    have := mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℤ) < 3 * x)
    nlinarith
  have h5 : (7 * x ^ 2 + 35 * x + 49) * (7 * x ^ 2 + 35 * x + 49) <
      (12 * x * p) * (12 * x * p) :=
    mul_self_lt_mul_self (by nlinarith) h4
  have h6 : (12 * x * p) * (12 * x * p) ≤ 48 * x ^ 2 * (x ^ 2 + x + 1) := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ 48 * x ^ 2)
    nlinarith
  nlinarith [pow_pos hx 2, pow_pos hx 3, pow_pos hx 4]

set_option maxHeartbeats 1600000 in
/-- Integer core of `alpha_y_supply`: two roots `q₁ ≠ s` of `Φ` modulo the prime `y`, with
`2q₁ ≤ p + 1`, `Φ(q₁) = yW`, `Φ(s) = yW₂`, `7(p + 1)W₂ < 4p²`, `3p² ≤ Φ(x)` and `x < y`, are
incompatible. -/
theorem alpha_s_core {p x y q1 s W W2 : ℤ} (hp19 : 19 ≤ p) (hx : 0 < x) (hxy : x < y)
    (hq10 : 0 ≤ q1) (hs0 : 0 ≤ s) (hq1p : 2 * q1 ≤ p + 1) (hsq : s ≠ q1) (hyP : Prime y)
    (h3p : 3 * p ^ 2 ≤ x ^ 2 + x + 1) (hW : q1 ^ 2 + q1 + 1 = y * W) (hW1 : 1 ≤ W)
    (hW2 : s ^ 2 + s + 1 = y * W2) (hsb : 7 * (p + 1) * W2 < 4 * p ^ 2) : False := by
  have hxp : p + 1 ≤ x := by
    by_contra hc
    push Not at hc
    have h1 : x * x ≤ p * p := mul_le_mul (by omega) (by omega) hx.le (by linarith)
    nlinarith
  have hy0 : 0 < y := by linarith
  have hyp2 : p + 2 ≤ y := by omega
  have hq1y : q1 + 1 ≤ y := by omega
  have hsy : s + 1 ≤ y := by
    by_contra hc
    push Not at hc
    have hc' : y ≤ s := by omega
    have h1 : y * y ≤ s * s := mul_le_mul hc' hc' hy0.le hs0
    have h2 : y * y < y * W2 := by nlinarith
    have h3 : y < W2 := lt_of_mul_lt_mul_left h2 hy0.le
    have h4 : 7 * (p + 1) * (p + 3) ≤ 7 * (p + 1) * W2 :=
      mul_le_mul_of_nonneg_left (by omega) (by linarith)
    nlinarith
  have hdvd : y ∣ (s - q1) * (s + q1 + 1) := ⟨W2 - W, by linear_combination hW2 - hW⟩
  have hsum : s + q1 + 1 = y := by
    rcases hyP.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with h | h | h
        · have : y * k ≤ y * (-1) := mul_le_mul_of_nonneg_left (by omega) hy0.le
          linarith
        · exact h
        · have : y * 1 ≤ y * k := mul_le_mul_of_nonneg_left (by omega) hy0.le
          linarith
      rw [hk0, mul_zero] at hk
      exact hsq (by linarith)
    · have hk1 : k = 1 := by
        rcases lt_trichotomy k 1 with h | h | h
        · have : y * k ≤ y * 0 := mul_le_mul_of_nonneg_left (by omega) hy0.le
          linarith
        · exact h
        · have : y * 2 ≤ y * k := mul_le_mul_of_nonneg_left (by omega) hy0.le
          linarith
      rw [hk1, mul_one] at hk
      exact hk
  have hW2e : W2 = y - 2 * q1 - 1 + W := by
    have h0 : y * (W2 - (y - 2 * q1 - 1 + W)) = 0 := by
      linear_combination (-1 : ℤ) * hW2 + hW + (s - q1 + y) * hsum
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · linarith
  have h7 : 7 * (y - p - 1) < 4 * p := by
    by_contra hc
    push Not at hc
    have h1 : y - p - 1 ≤ W2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℤ) ≤ 7 * (p + 1))
    have h3 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℤ) ≤ p + 1)
    nlinarith
  have hxy1 : x + 1 ≤ y := by omega
  have h7x : 7 * x < 11 * p := by linarith
  have h49 : 49 * x ^ 2 < 121 * p ^ 2 := by
    have := mul_self_lt_mul_self (by linarith) h7x
    nlinarith
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **(α) forces `x² ∣ Φ(y)`.** If `p² ∣ Φ(x)`, then (E) fails unless `x² ∣ Φ(y)`. -/
theorem alpha_c2 {h j p x y : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp31 : p % 3 = 1)
    (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q) (hxp : x.Prime)
    (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hxY : x ∣ y ^ 2 + y + 1) (hyx : ¬ y ∣ x ^ 2 + x + 1) (hp2 : p ^ 2 ∣ x ^ 2 + x + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) : x ^ 2 ∣ y ^ 2 + y + 1 := by
  by_contra hc
  have hp3 : p ≠ 3 := by omega
  have hx3n : x ≠ 3 := by omega
  have hcp : Nat.Coprime 3 (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3))
  have hcx : Nat.Coprime 3 x := (Nat.coprime_primes Nat.prime_three hxp).2 (Ne.symm hx3n)
  obtain ⟨R, hR⟩ : 3 * p ^ 2 ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp (three_dvd_phi hx3) hp2
  obtain ⟨S, hS⟩ : 3 * x ∣ y ^ 2 + y + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcx (three_dvd_phi hy3) hxY
  have hxS : ¬ x ∣ S := by
    rintro ⟨k, rfl⟩
    exact hc ⟨3 * k, by rw [hS]; ring⟩
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have hS1 : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [h0] at hS
      simp at hS
    · exact h0
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p ^ 2 * k, by rw [hR]; ring⟩)
  have h3S : ¬ 3 ∣ S := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x * k, by rw [hS]; ring⟩)
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p ^ 2, by rw [hR]; ring⟩
  have hSy : S ∣ y ^ 2 + y + 1 := ⟨3 * x, by rw [hS]; ring⟩
  have hxΦ : ¬ x ∣ x ^ 2 + x + 1 := by
    intro hd
    have e1 : x ^ 2 + x + 1 = x * (x + 1) + 1 := by ring
    rw [e1] at hd
    exact hxp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right x (x + 1))).mp hd))
  have hyΦ : ¬ y ∣ y ^ 2 + y + 1 := by
    intro hd
    have e1 : y ^ 2 + y + 1 = y * (y + 1) + 1 := by ring
    rw [e1] at hd
    exact hy.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right y (y + 1))).mp hd))
  have h3RS : ¬ 3 ∣ R * S := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · exact h3R h1
    · exact h3S h1
  -- `R S ∣ a(h²)`: cancel `p² x` in (E)
  have hRS : R * S ∣ a (h ^ 2) := by
    have hdv : (p ^ 2 * x) * (9 * (R * S)) ∣
        (p ^ 2 * x) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x * y ^ 2) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)), ?_⟩
      have e2 : (p ^ 2 * x) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x * y ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hR, hS]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pow_pos hp.pos 2) hxp.pos) hdv
    have h1d : R * S ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * x * y ^ 2) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 * x * y ^ 2 =
          a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2 * x * y ^ 2) := by ring
      rw [← e3]
      exact (dvd_mul_left (R * S) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * S → l ∣ x ^ 2 + x + 1 ∨ l ∣ y ^ 2 + y + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · exact Or.inl (h1.trans hRx)
      · exact Or.inr (h1.trans hSy)
    have hc2' : Nat.Coprime (R * S) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi y h
    have hcB : Nat.Coprime (R * S) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have hcx' : Nat.Coprime (R * S) x := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hxp).2
      intro hd
      rcases (Nat.Prime.dvd_mul hxp).1 hd with h1 | h1
      · exact hxΦ (h1.trans hRx)
      · exact hxS h1
    have hcy : Nat.Coprime (R * S) y := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hy).2
      intro hd
      rcases (Nat.Prime.dvd_mul hy).1 hd with h1 | h1
      · exact hyx (h1.trans hRx)
      · exact hyΦ (h1.trans hSy)
    have h4 : Nat.Coprime (R * S) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * S) (4 * (∏ q ∈ B, q) ^ 2 * x * y ^ 2) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right h4
        (Nat.Coprime.pow_right 2 hcB)) hcx') (Nat.Coprime.pow_right 2 hcy)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * S) < 4 * p ^ 2 := sigma_bound hh hshape hp hj hB e hRS h3RS
  have hx2 : x % 2 = 1 := Nat.odd_iff.mp (hxp.odd_of_ne_two (by omega))
  have hy2 : y % 2 = 1 := Nat.odd_iff.mp (hy.odd_of_ne_two (by omega))
  have hxy2 : x + 2 ≤ y := by omega
  have hR' : x ^ 2 + x + 1 = 3 * (p ^ 2 * R) := by rw [hR]; ring
  have hS' : y ^ 2 + y + 1 = 3 * (x * S) := by rw [hS]; ring
  exact alpha_c1_core (p := (p : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (R := (R : ℤ))
    (S := (S : ℤ)) (by exact_mod_cast hp.pos) (by exact_mod_cast hxp.pos)
    (by exact_mod_cast hxy2) (by exact_mod_cast hR1) (by exact_mod_cast hS1)
    (by exact_mod_cast hR') (by exact_mod_cast hS') (by exact_mod_cast hsb)

set_option maxHeartbeats 1600000 in
/-- **(α) with the supplier (II) needs a second `y` from `M σ(h²)`.** If `p² ∣ Φ(x)` and a
prime `q₁ ∈ B` with `q₁ ∣ p + 1` has `y ∣ Φ(q₁)`, then (E) fails unless `y ∣ M σ(h²)`. -/
theorem alpha_y_supply {h j p x y q1 : ℕ} {B : Finset ℕ} (hh : Odd h)
    (hshape : ∀ q ∈ h.primeFactors, q = 3 ∨ q ^ 2 ∣ h) (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp31 : p % 3 = 1) (hj : j % 2 = 1) (hB : ∀ q ∈ B, q.Prime ∧ q % 3 = 2 ∧ 5 ≤ q)
    (hxp : x.Prime) (hx3 : x % 3 = 1) (hy : y.Prime) (hy3 : y % 3 = 1) (hxy : x < y)
    (hxY : x ∣ y ^ 2 + y + 1) (hyx : ¬ y ∣ x ^ 2 + x + 1) (hp2 : p ^ 2 ∣ x ^ 2 + x + 1)
    (e : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (x ^ 2 + x + 1) * (y ^ 2 + y + 1))
    (hq1 : q1 ∈ B) (hq1p : q1 ∣ p + 1) (hyq1 : y ∣ q1 ^ 2 + q1 + 1) :
    y ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) := by
  have hc2 := alpha_c2 hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hxY hyx hp2 e
  by_contra hn
  obtain ⟨hq1P, hq13, hq15⟩ := hB q1 hq1
  have hp3 : p ≠ 3 := by omega
  have hp19 : 19 ≤ p := by
    have := hp.two_le
    omega
  have hx3n : x ≠ 3 := by omega
  have hcp : Nat.Coprime 3 (p ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3))
  have hcx : Nat.Coprime 3 (x ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.coprime_primes Nat.prime_three hxp).2 (Ne.symm hx3n))
  obtain ⟨R, hR⟩ : 3 * p ^ 2 ∣ x ^ 2 + x + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp (three_dvd_phi hx3) hp2
  obtain ⟨S, hS⟩ : 3 * x ^ 2 ∣ y ^ 2 + y + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcx (three_dvd_phi hy3) hc2
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · rw [h0] at hR
      simp at hR
    · exact h0
  have hS1 : 1 ≤ S := by
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [h0] at hS
      simp at hS
    · exact h0
  -- sizes: `3p² ≤ Φ(x)`, `x > p`, `2q₁ ≤ p + 1`
  have h3p : 3 * p ^ 2 ≤ x ^ 2 + x + 1 := by
    rw [hR]
    exact Nat.le_mul_of_pos_right _ hR1
  have hpx1 : p + 1 ≤ x := by
    by_contra hc
    push Not at hc
    have : x ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hq1o : q1 % 2 = 1 := Nat.odd_iff.mp (hq1P.odd_of_ne_two (by omega))
  have hq1p2 : 2 * q1 ≤ p + 1 := by
    obtain ⟨k, hk⟩ := hq1p
    have hk2 : 2 ≤ k := by
      by_contra hc
      push Not at hc
      interval_cases k <;> omega
    have := Nat.mul_le_mul_left q1 hk2
    omega
  have hyp1 : ¬ y ∣ p + 1 := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hyΦ : ¬ y ∣ y ^ 2 + y + 1 := by
    intro hd
    have e1 : y ^ 2 + y + 1 = y * (y + 1) + 1 := by ring
    rw [e1] at hd
    exact hy.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_right y (y + 1))).mp hd))
  -- `y² ∣ X_B`
  have hXB : y ^ 2 ∣ ∏ q ∈ B, (q ^ 2 + q + 1) := by
    have hy2 : y ^ 2 ∣ ((p + 1) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) *
        ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1)) := by
      refine ⟨4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * x ^ 2, ?_⟩
      have e2 : ((p + 1) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) *
          ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1)) =
          (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
            (x ^ 2 + x + 1) * (y ^ 2 + y + 1) := by ring
      rw [e2, ← e]
      ring
    have hcy1 : Nat.Coprime (y ^ 2) ((p + 1) * (x ^ 2 + x + 1) * (y ^ 2 + y + 1)) :=
      Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right (Nat.Coprime.mul_right
        ((Nat.Prime.coprime_iff_not_dvd hy).2 hyp1) ((Nat.Prime.coprime_iff_not_dvd hy).2 hyx))
        ((Nat.Prime.coprime_iff_not_dvd hy).2 hyΦ))
    have h1 := hcy1.dvd_of_dvd_mul_left hy2
    have hcy2 : Nat.Coprime (y ^ 2) ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hy).2 hn)
    exact hcy2.dvd_of_dvd_mul_left h1
  -- `y² ∤ Φ(q₁)`, so `y ∣ Φ(s)` for another `s ∈ B`
  have hq1y : ¬ y ^ 2 ∣ q1 ^ 2 + q1 + 1 := by
    intro hd
    have h1 := Nat.le_of_dvd (by positivity) hd
    have h2 : 2 * q1 * (2 * q1) ≤ (p + 1) * (p + 1) := Nat.mul_le_mul hq1p2 hq1p2
    have h3 : (p + 2) * (p + 2) ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hXB' : y ^ 2 ∣ (q1 ^ 2 + q1 + 1) * ∏ q ∈ B.erase q1, (q ^ 2 + q + 1) := by
    rw [Finset.mul_prod_erase B (fun q => q ^ 2 + q + 1) hq1]
    exact hXB
  have hV : y ∣ ∏ q ∈ B.erase q1, (q ^ 2 + q + 1) := by
    by_contra hc
    have hcV : Nat.Coprime (y ^ 2) (∏ q ∈ B.erase q1, (q ^ 2 + q + 1)) :=
      Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hy).2 hc)
    exact hq1y (hcV.dvd_of_dvd_mul_right hXB')
  obtain ⟨s, hsE, hys⟩ := (Prime.dvd_finset_prod_iff (Nat.Prime.prime hy) _).1 hV
  have hys' : y ∣ s ^ 2 + s + 1 := hys
  obtain ⟨hsq, hs⟩ := Finset.mem_erase.1 hsE
  obtain ⟨-, hs3, -⟩ := hB s hs
  have hne : q1 ≠ s := fun h0 => hsq h0.symm
  -- the budget `7 (p + 1) R S W W₂ < 4p²`
  have hsub : ({q1, s} : Finset ℕ) ⊆ B := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht'
    · exact hq1
    · rw [Finset.mem_singleton.1 ht']
      exact hs
  obtain ⟨V, hV2⟩ : (q1 ^ 2 + q1 + 1) * (s ^ 2 + s + 1) ∣ ∏ t ∈ B, (t ^ 2 + t + 1) := by
    have := Finset.prod_dvd_prod_of_subset {q1, s} B (fun t => t ^ 2 + t + 1) hsub
    rwa [Finset.prod_pair hne] at this
  obtain ⟨W, hW⟩ := hyq1
  obtain ⟨W2, hW2⟩ := hys'
  have hW1 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h0 | h0
    · rw [h0] at hW
      simp at hW
    · exact h0
  have h3q : ∀ t : ℕ, t % 3 = 2 → ¬ 3 ∣ t ^ 2 + t + 1 := by
    intro t ht h3
    obtain ⟨k, hk⟩ : ∃ k, t = 3 * k + 2 := ⟨t / 3, by omega⟩
    have : t ^ 2 + t + 1 = 3 * (3 * k ^ 2 + 5 * k + 2) + 1 := by rw [hk]; ring
    omega
  have h3R : ¬ 3 ∣ R := fun h3 => not_nine_dvd_phi hx3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨p ^ 2 * k, by rw [hR]; ring⟩)
  have h3S : ¬ 3 ∣ S := fun h3 => not_nine_dvd_phi hy3 (by
    obtain ⟨k, rfl⟩ := h3
    exact ⟨x ^ 2 * k, by rw [hS]; ring⟩)
  have hRx : R ∣ x ^ 2 + x + 1 := ⟨3 * p ^ 2, by rw [hR]; ring⟩
  have hSy : S ∣ y ^ 2 + y + 1 := ⟨3 * x ^ 2, by rw [hS]; ring⟩
  have hWq : W ∣ q1 ^ 2 + q1 + 1 := ⟨y, by rw [hW]; ring⟩
  have hW2s : W2 ∣ s ^ 2 + s + 1 := ⟨y, by rw [hW2]; ring⟩
  have h3all : ¬ 3 ∣ R * S * W * W2 := by
    intro h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h1 | h1
    · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h2 with h4 | h4
        · exact h3R h4
        · exact h3S h4
      · exact h3q q1 hq13 (h2.trans hWq)
    · exact h3q s hs3 (h1.trans hW2s)
  have hall : R * S * W * W2 ∣ a (h ^ 2) := by
    have hdv : (p ^ 2 * x ^ 2 * y ^ 2) * (9 * (R * S * W * W2)) ∣
        (p ^ 2 * x ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) := by
      refine ⟨(p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * V, ?_⟩
      have e2 : (p ^ 2 * x ^ 2 * y ^ 2) * (4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2) =
          4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 := by ring
      rw [e2, e, hV2, hW, hW2, hR, hS]
      ring
    have h3d := Nat.dvd_of_mul_dvd_mul_left
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hxp.pos 2)) (pow_pos hy.pos 2)) hdv
    have h1d : R * S * W * W2 ∣ a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2) := by
      have e3 : 4 * a (h ^ 2) * (∏ q ∈ B, q) ^ 2 = a (h ^ 2) * (4 * (∏ q ∈ B, q) ^ 2) := by
        ring
      rw [← e3]
      exact (dvd_mul_left (R * S * W * W2) 9).trans h3d
    have hsplit : ∀ l : ℕ, l.Prime → l ∣ R * S * W * W2 →
        l ∣ x ^ 2 + x + 1 ∨ l ∣ y ^ 2 + y + 1 ∨ l ∣ q1 ^ 2 + q1 + 1 ∨
          l ∣ s ^ 2 + s + 1 := by
      intro l hl hd
      rcases (Nat.Prime.dvd_mul hl).1 hd with h1 | h1
      · rcases (Nat.Prime.dvd_mul hl).1 h1 with h2 | h2
        · rcases (Nat.Prime.dvd_mul hl).1 h2 with h4 | h4
          · exact Or.inl (h4.trans hRx)
          · exact Or.inr (Or.inl (h4.trans hSy))
        · exact Or.inr (Or.inr (Or.inl (h2.trans hWq)))
      · exact Or.inr (Or.inr (Or.inr (h1.trans hW2s)))
    have hc2' : Nat.Coprime (R * S * W * W2) 2 := by
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      intro h2
      rcases hsplit 2 Nat.prime_two h2 with h | h | h | h
      · exact two_not_dvd_phi x h
      · exact two_not_dvd_phi y h
      · exact two_not_dvd_phi q1 h
      · exact two_not_dvd_phi s h
    have hcB : Nat.Coprime (R * S * W * W2) (∏ q ∈ B, q) := by
      apply Nat.Coprime.prod_right
      intro r hr
      obtain ⟨hrP, hr3, -⟩ := hB r hr
      apply Nat.Coprime.symm
      apply (Nat.Prime.coprime_iff_not_dvd hrP).2
      intro hd
      rcases hsplit r hrP hd with h | h | h | h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
      · exact not_dvd_phi_of_mod_three_eq_two hrP hr3 h
    have h4 : Nat.Coprime (R * S * W * W2) 4 := Nat.Coprime.pow_right 2 hc2'
    have hcall : Nat.Coprime (R * S * W * W2) (4 * (∏ q ∈ B, q) ^ 2) :=
      Nat.Coprime.mul_right h4 (Nat.Coprime.pow_right 2 hcB)
    exact hcall.dvd_of_dvd_mul_right h1d
  have hsb : 7 * (p + 1) * (R * S * W * W2) < 4 * p ^ 2 :=
    sigma_bound hh hshape hp hj hB e hall h3all
  have hsb2 : 7 * (p + 1) * W2 < 4 * p ^ 2 := by
    have h1 : W2 ≤ R * S * W * W2 :=
      Nat.le_mul_of_pos_left W2 (Nat.mul_pos (Nat.mul_pos hR1 hS1) hW1)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) hsb
  exact alpha_s_core (p := (p : ℤ)) (x := (x : ℤ)) (y := (y : ℤ)) (q1 := (q1 : ℤ))
    (s := (s : ℤ)) (W := (W : ℤ)) (W2 := (W2 : ℤ)) (by exact_mod_cast hp19)
    (by exact_mod_cast hxp.pos) (by exact_mod_cast hxy) (by positivity) (by positivity)
    (by exact_mod_cast hq1p2) (by exact_mod_cast hsq) (Nat.prime_iff_prime_int.mp hy)
    (by exact_mod_cast h3p) (by exact_mod_cast hW) (by exact_mod_cast hW1)
    (by exact_mod_cast hW2) (by exact_mod_cast hsb2)

/-- The new first child gives the first child of the second version. -/
theorem lift1 (hn : H1) :
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
    let D := (2^(j+2)-1) * sigma 1 (h^2)
    ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
      let b := ∏ q ∈ B, q
      let K := (p+1)*D * (∏ q ∈ B, (q^2+q+1))
      let A := 4 * a (h^2) * p^2 * b^2
      b^2 ∣ (p+1)*D → ∀ x : ℕ, (x = 1 ∨ (x.Prime ∧ x%3 = 1)) →
        let U := K * (if x = 1 then 1 else x^2+x+1)
        let y := 1 + U/(A*x^2-U)
        A*x^2 > U → x < y → y ∣ K → y.Prime → y%3 = 1 →
        h.Coprime (b*(x*y)) → ¬p ∣ (h*(b*(x*y)))^2 → 2 ≤ ((h*(b*(x*y)))^2).primeFactors.card →
        p ∣ y^2+y+1 → p ≠ 3 → p % 3 = 1 → y ≠ 7 → ¬ (x = 7 ∧ p = 19) → 3 ∣ h →
        (x ≠ 1 → j % 2 = 1 ∧ ¬ 3 ∣ p + 1 ∧ ¬ 3 ∣ sigma 1 (h^2)) →
        (x = 1 → 3 ∣ K ∧ ¬ 9 ∣ K) →
        ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ y ∣ q^2+q+1) ∨
          (x ≠ 1 ∧ (p ∣ x^2+x+1 ∨ y ∣ x^2+x+1) ∧
            ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ x ∣ q^2+q+1) ∨
              (¬ p ∣ x^2+x+1 ∧ x ∣ p+1)))) →
        A*(x*y)^2 ≠ U*(y^2+y+1) := by
  intro h j hh hshape D p hp hp8 hbound B hB b K A hbd x hx U y hAU hxy hyK hy hy3 hcop hnp hcard
    hpy hp3 hp31 hy7 hx719 h3h hT hS hres e
  have hPX0 : x ≠ 1 → p ∣ x ^ 2 + x + 1 → x ∣ y ^ 2 + y + 1 := by
    intro hx1 hpx
    by_contra hxY
    obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    have e1 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
        (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
    rw [if_neg hx1] at e1
    exact close_h1_px_nxY hh hshape hp hp31 (hT hx1).1 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp
      e1
  have hPX : x ≠ 1 → p ∣ x^2+x+1 → x ∣ y^2+y+1 ∧ ¬ y ∣ p+1 ∧
        ∃ c Rx Ry : ℕ, x^2+x+1 = 3*p*Rx ∧ y^2+y+1 = 3*p*x^c*Ry ∧ 1 ≤ c ∧ c ≤ 2 ∧
          (∃ m, x+y+1 = 3*p*m ∧ x ∣ m^2+Rx^2-m*Rx ∨ y = x+3*p*m ∧ x ∣ m^2+m*Rx+Rx^2) ∧
          y < 2*x^c*Ry ∧ 7*(p+1)*(Rx*Ry) < 4*p^2 ∧ Rx*Ry ∣ a (h^2) ∧ ¬ 3 ∣ Rx*Ry ∧
          ¬ p ∣ Rx*Ry ∧ ¬ x ∣ Ry ∧ ((∃ q ∈ B, x ∣ q^2+q+1) → c = 1) ∧
          (x+y+1 = 3*p → c*Ry = 1 ∧ y+Rx = 2*x) ∧ (c = 1 → x < 4*Rx*Ry ∧ 1 < Rx*Ry) := by
    intro hx1 hpx
    obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    have e1 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
        (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
    rw [if_neg hx1] at e1
    have hxY := hPX0 hx1 hpx
    obtain ⟨-, hy1, c, Rx, Ry, ex, ey, hc1, hc2, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      h1_px_shape hh hshape hp hp8 hp31 (hT hx1).1 hB hxp hx3 hy hy3 hxy hpy hpx hxY hcop hnp e1
    have ey' : y ^ 2 + y + 1 = 3 * p * x * (x ^ (c - 1) * Ry) := by
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [ey, Nat.add_sub_cancel]
      ring
    obtain ⟨m, k, hm0, -, hcase⟩ := h1_split hp hp3 hxp.pos hx3 hy3 hxy ex ey'
    have hsplit : ∃ m, x+y+1 = 3*p*m ∧ x ∣ m^2+Rx^2-m*Rx ∨ y = x+3*p*m ∧ x ∣ m^2+m*Rx+Rx^2 := by
      rcases hcase with ⟨hB1, -, hB3, -⟩ | ⟨hA1, -, hA3, -⟩
      · exact ⟨m, Or.inl ⟨hB1, k, by omega⟩⟩
      · exact ⟨m, Or.inr ⟨hA1, k, hA3.symm⟩⟩
    have hone : x+y+1 = 3*p → c*Ry = 1 ∧ y+Rx = 2*x := by
      intro h3p
      have hpm : 3 * p ≤ 3 * p * m := Nat.le_mul_of_pos_right (3 * p) hm0
      rcases hcase with ⟨hB1, hB2, hB3, hB4⟩ | ⟨hA1, -⟩
      · have hm1 : m = 1 := by
          have : 3 * p * m = 3 * p * 1 := by omega
          exact Nat.eq_of_mul_eq_mul_left (by have := hp.pos; omega) this
        subst hm1
        rw [one_mul, one_mul] at hB2
        rw [one_mul, one_pow] at hB3
        rw [mul_one, one_pow, one_mul] at hB4
        obtain ⟨hS, hyR, -⟩ := h1_split_one (S := x ^ (c - 1) * Ry) (K := k) hxp ex hB2 hB3 hB4
        have hRy : Ry = 1 := Nat.eq_one_of_mul_eq_one_left hS
        have hxc : x ^ (c - 1) = 1 := Nat.eq_one_of_mul_eq_one_right hS
        rcases (Nat.pow_eq_one.1 hxc) with hx' | hc'
        · exact absurd hx' hxp.one_lt.ne'
        · rw [hRy]
          exact ⟨by omega, hyR⟩
      · omega
    exact ⟨hxY, hy1, c, Rx, Ry, ex, ey, hc1, hc2, hsplit, r1, r2, r3, r4, r5, r6, r7, hone, r8⟩
  have hYX : (x ≠ 1 → ¬ p ∣ x^2+x+1 → y ∣ x^2+x+1 → ∃ Rx : ℕ, x^2+x+1 = 3*y*Rx ∧ ¬ 3 ∣ Rx ∧
        Rx ∣ a (h^2) ∧ (x ∣ y^2+y+1 → 3*Rx + y + 1 = 5*x ∧ 1 < Rx)) := by
    intro hx1 hpx hyx
    obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    have e1 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
        (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
    rw [if_neg hx1] at e1
    exact h1_yx_shape hp hp8 hp31 hB hxp hx3 hy hy3 hxy hpy hpx hyx hcop hnp e1
  have hYV : x ≠ 1 → ¬ p ∣ x^2+x+1 → y ∣ x^2+x+1 → (∃ q ∈ B, x ∣ q^2+q+1) →
      ¬ x ∣ y^2+y+1 := by
    intro hx1 hpx hyx hqx hxY
    obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    have e1 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
        (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
          (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
    rw [if_neg hx1] at e1
    exact close_h1_yx_vieta hh hshape hp hp8 hp31 (hT hx1).1 hB hxp hx3 hy hy3 hxy hpy hpx hyx
      hxY hqx hcop hnp e1
  have hsupV : x ≠ 1 → (p ∣ x^2+x+1 ∨ y ∣ x^2+x+1) →
      (∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ x ∣ q^2+q+1) →
      (p ∣ x^2+x+1 ∨ y ∣ x^2+x+1 ∧ ¬ x ∣ y^2+y+1) := by
    rintro hx1 hsup ⟨q, hq, -, -, hxq⟩
    by_cases hpx : p ∣ x ^ 2 + x + 1
    · exact Or.inl hpx
    · exact Or.inr ⟨hsup.resolve_left hpx, hYV hx1 hpx (hsup.resolve_left hpx) ⟨q, hq, hxq⟩⟩
  by_cases hm : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1)
  · refine hn h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hnp hcard hpy
      hp3 hp31 hy7 hx719 h3h hT hS hPX hYX ?_ e
    rcases hres with ⟨q, hq, hq1, hq2, hq3⟩ | ⟨hx1, hsup, h2 | h3⟩
    · obtain ⟨r, hr, hrh, hr3, hrd⟩ := hm
      exact Or.inl ⟨q, hq, hq1, hq2, hq3, Or.inr ⟨r, hr, hrh, hr3, dvd_mul_of_dvd_left hrd _⟩⟩
    · obtain ⟨q, hq, hq1, hq2, hq3⟩ := h2
      obtain ⟨r, hr, hrh, hr3, hrd⟩ := hm
      exact Or.inr ⟨hx1, hsupV hx1 hsup ⟨q, hq, hq1, hq2, hq3⟩,
        Or.inl ⟨q, hq, hq1, hq2, hq3, r, hr, hrh, hr3, Or.inl hrd⟩⟩
    · by_cases hxY : x ∣ y ^ 2 + y + 1
      · obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
        exact absurd (close_vieta hp hp8 hp3 hxp hx3 hy hy3 hxy (hsup.resolve_left h3.1) hxY h3.2
          hpy) not_false
      · exact Or.inr ⟨hx1, Or.inr ⟨hsup.resolve_left h3.1, hxY⟩, Or.inr ⟨h3.1, h3.2, hm⟩⟩
  have hm' : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3 :=
    fun r hr hrh hrd => by
      by_contra hne
      exact hm ⟨r, hr, hrh, hne, hrd⟩
  have e0 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
  rcases hres with ⟨q, hq, hq1, hq2, hq3⟩ | ⟨hx1, hsup, h2 | ⟨hpx, hxp1⟩⟩
  · by_cases hx1 : x = 1
    · by_cases hext : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧
          r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) * (q ^ 2 + q + 1)
      · exact hn h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hnp hcard hpy
          hp3 hp31 hy7 hx719 h3h hT hS hPX hYX (Or.inl ⟨q, hq, hq1, hq2, hq3, Or.inr hext⟩) e
      · have hm1 : ∀ r, r.Prime → r ∣ h → r ∣ (y ^ 2 + y + 1) * (q ^ 2 + q + 1) → r = 3 :=
          fun r hr hrh hrd => by
            by_contra hne
            apply hext
            refine ⟨r, hr, hrh, hne, ?_⟩
            have h4 := Dvd.dvd.mul_left hrd (x ^ 2 + x + 1)
            rwa [← mul_assoc] at h4
        rw [if_pos hx1, hx1, one_mul, mul_one] at e0
        exact close_h1a1 hp hp8 hB hy hy3 hq hq1 hq2 hm1 e0
    · exact hn h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hnp hcard hpy
        hp3 hp31 hy7 hx719 h3h hT hS hPX hYX (Or.inl ⟨q, hq, hq1, hq2, hq3, Or.inl hx1⟩) e
  · obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    rw [if_neg hx1] at e0
    by_cases hpx : p ∣ x ^ 2 + x + 1
    · obtain ⟨q, hq, -, -, hxq⟩ := h2
      exact close_h1c_px hp hp31 hB hxp hx3 hy hy3 hxy hpy hpx ⟨q, hq, hxq⟩
        (fun r hr hrh hr3 hrd => hm ⟨r, hr, hrh, hr3, hrd⟩) hcop hnp e0
    · obtain ⟨q, hq, hq1, hq2, hq3⟩ := h2
      have hsh := h1c_shape hp hp8 hp3 hB hxp hx3 hy hy3 hxy hpx hpy hm' e0
      obtain ⟨r, hr, hrh, hr3, hrq⟩ :=
        nomp_q_witness hp hB hxp hy hxy hq hq2 hq3 hq1 hsh.1 hsh.2 e0
      exact hn h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hnp hcard hpy
        hp3 hp31 hy7 hx719 h3h hT hS hPX hYX (Or.inr ⟨hx1, hsupV hx1 hsup ⟨q, hq, hq1, hq2, hq3⟩,
          Or.inl ⟨q, hq, hq1, hq2, hq3, r, hr, hrh, hr3, Or.inr ⟨hsh.1, hsh.2, hrq⟩⟩⟩) e
  · obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    rw [if_neg hx1] at e0
    exact close_h1b hp hp8 hB hxp hx3 hy hy3 hxy hpx hxp1 hm' e0

/-- The new second child gives the second child of the second version. -/
theorem lift2 (hn : H2) :
  ∀ h j : ℕ, Odd h → (∀ q ∈ h.primeFactors, q = 3 ∨ q^2 ∣ h) →
    let D := (2^(j+2)-1) * sigma 1 (h^2)
    ∀ p : ℕ, p.Prime → p%8 = 3 → p^13 * a (h^2)^14 ≤ 2*D^15 →
    ∀ B : Finset ℕ, (∀ q ∈ B, q.Prime ∧ q%3 = 2 ∧ 5 ≤ q) →
      let b := ∏ q ∈ B, q
      let K := (p+1)*D * (∏ q ∈ B, (q^2+q+1))
      let A := 4 * a (h^2) * p^2 * b^2
      b^2 ∣ (p+1)*D → ∀ x : ℕ, (x = 1 ∨ (x.Prime ∧ x%3 = 1)) →
        let U := K * (if x = 1 then 1 else x^2+x+1)
        let y := 1 + U/(A*x^2-U)
        A*x^2 > U → x < y → y ∣ K → y.Prime → y%3 = 1 →
        h.Coprime (b*(x*y)) → ¬p ∣ (h*(b*(x*y)))^2 → 2 ≤ ((h*(b*(x*y)))^2).primeFactors.card →
        x ≠ 1 → ¬p ∣ y^2+y+1 → p ∣ x^2+x+1 → x ≠ 7 → 3 ∣ h → p % 3 = 1 →
        j % 2 = 1 → ¬ 3 ∣ p + 1 → ¬ 3 ∣ sigma 1 (h^2) →
        ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ x ∣ q^2+q+1) ∨
          (x ∣ y^2+y+1 ∧
            ((∃ q ∈ B, ¬ p ∣ q^2+q+1 ∧ q ∣ p+1 ∧ y ∣ q^2+q+1) ∨ y ∣ p+1))) →
        A*(x*y)^2 ≠ U*(y^2+y+1) := by
  intro h j hh hshape D p hp hp8 hbound B hB b K A hbd x hx U y hAU hxy hyK hy hy3 hcop hnp hcard
    hx1 hpy hpx hx7 h3h hp31 hj hp1 hσ hres e
  obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
  have e0 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
  rw [if_neg hx1] at e0
  have hxY0 : x ∣ y ^ 2 + y + 1 :=
    h2_x_dvd_phi_y hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx e0
  have hyx0 : ¬ y ∣ x ^ 2 + x + 1 := fun hyx =>
    h2_mutual_false hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hcop hnp e0 hyx
  have hwb : ∀ r, r.Prime → r ∣ h → r ≠ 3 → 7 * (p + 1) * r ^ 2 < 4 * p ^ 2 :=
    fun r hr hrh hr3 => witness_bound hh hshape hp hj hB e0 hr hrh hr3
  have hyX : y ∣ p + 1 → ¬ y ∣ x ^ 2 + x + 1 := fun hyp hyx =>
    close_h2b_size hp (by omega) hx3 hy hy3 hxy hpx hyx hyp
  have hxpne : x ≠ p := by
    intro hxp'
    have hxd : x ∣ (h * (b * (x * y))) ^ 2 :=
      Dvd.dvd.pow (Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right x y) _) _) two_ne_zero
    exact hnp (by rw [← hxp']; exact hxd)
  have hsup2 : (p ^ 2 ∣ x ^ 2 + x + 1 ∧ x ^ 2 ∣ y ^ 2 + y + 1 ∧
        y ∣ (2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) ∨
      (∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ p ∣ sigma 1 (r ^ (2 * h.factorization r)) ∧ r < p ∧
        orderOf (r : ZMod p) ∣ 2 * h.factorization r + 1 ∧ orderOf (r : ZMod p) ∣ p / 2 ∧
        3 ≤ orderOf (r : ZMod p) ∧ IsSquare (r : ZMod p)) := by
    have hbd' : (∏ q ∈ B, q) ^ 2 ∣ (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) := hbd
    rcases p_supply hh hp hp8 hp31 hj hpy e0 with h1 | ⟨r, hr, hrh, hr3, hpr⟩ | ⟨q, hq, hpq⟩
    · refine Or.inl ⟨h1, alpha_c2 hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hxY0 hyx0 h1
        e0, ?_⟩
      rcases hres with ⟨s, hs, -, -, hxs⟩ | ⟨-, ⟨q1, hq1, -, hq1p, hyq1⟩ | hyp⟩
      · have hn2 : ¬ p ^ 2 ∣ x ^ 2 + x + 1 := by
          obtain ⟨Rx, Ry, ex, -, hpRx, -⟩ :=
            h2a_shape hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hcop hnp hs hxs e0
          rw [ex]
          exact not_sq_dvd_three_mul hp (by omega) hpRx
        exact absurd h1 hn2
      · exact alpha_y_supply hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hxY0 hyx0 h1 e0 hq1
          hq1p hyq1
      · have hn2 : ¬ p ^ 2 ∣ x ^ 2 + x + 1 := by
          obtain ⟨c, Rx, Ry, ex, -, -, -, hpRx, -⟩ :=
            h2b_shape hp hp8 hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hyp (hyX hyp) hcop hnp e0
          rw [ex]
          exact not_sq_dvd_three_mul hp (by omega) hpRx
        exact absurd h1 hn2
    · obtain ⟨hrp, -, -⟩ := sigma_branch_square hh hshape hp (by omega) hj hB e0 hr hrh hr3 hpr
      obtain ⟨ho1, ho2, ho3, hsq⟩ := sigma_supply_order hp (by omega) hr hrp hpr
      exact Or.inr ⟨r, hr, hrh, hr3, hpr, hrp, ho1, ho2, ho3, hsq⟩
    · obtain ⟨hqp, -, hq2⟩ := phi_branch_q hp (by omega) hB hbd' hq hpq
      have hyq := (h2_q0_xy hh hshape hp hp8 hp31 hj hB hxp hx3 hx7 hy hy3 hxy hpy hpx hxY0 hcop
        hnp e0 hq hpq hq2).resolve_left (h2_q0_x_false hh hshape hp hp8 hp31 hj hB hxp hx3 hx7 hy
          hy3 hxy hpy hpx hxY0 hcop hnp e0 hq hpq hq2)
      have hc2 := h2_q0_y_c2 hh hshape hp hp8 hp31 hj hB hxp hx3 hx7 hy hy3 hxy hpy hpx hxY0 hcop
        hnp e0 hq hpq hq2 hyq
      exfalso
      rcases hres with ⟨s, hs, -, -, hxs⟩ | ⟨-, ⟨q1, hq1, -, hq1p, hyq1⟩ | hyp⟩
      · exact h2_c2_not_xq hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hcop hnp e0
          hc2 s hs hxs
      · exact h2_q0_II_false hh hshape hp hp8 hp31 hj hB hxp hx3 hx7 hy hy3 hxy hpx hnp e0 hq
          hpq hqp (h2_q0_eq hh hshape hp hp8 hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hcop hnp
            e0 hq hpq hq2) hyq hc2 hq1 hq1p hyq1
      · exact h2_q0_y_not hh hshape hp hp8 hp31 hj hB hxp hx3 hx7 hy hy3 hxy hpy hpx hxY0 hcop
          hnp e0 hq hpq hq2 hyq hyp
  have hval := p_total_val hp (by omega) hnp e0
  have hU : ¬ p ^ 2 ∣ x ^ 2 + x + 1 → ¬ p ^ 2 ∣ sigma 1 (h ^ 2) * ∏ q ∈ B, (q ^ 2 + q + 1) := by
    intro hpx2 hd
    rcases p_supply_one hh hp hp8 hp31 hj hpy hpx hpx2 hnp e0 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · have hc := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h1)
      exact h2 (hc.dvd_of_dvd_mul_right hd)
    · have hc := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h1)
      exact h2 (hc.dvd_of_dvd_mul_left hd)
  by_cases hm : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1)
  · obtain ⟨r, hr, hrh, hr3, hrd⟩ := hm
    refine hn h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hnp hcard hx1
      hpy hpx hx7 h3h hp31 hj hp1 hσ ⟨hxY0, hyx0, hsup2, hval, hU, ?_⟩ e
    rcases hres with h1 | ⟨-, ⟨q, hq, hq1, hq2, hq3⟩ | h3⟩
    · by_cases hmy : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ y ^ 2 + y + 1
      · obtain ⟨r', hr', hrh', hr3', hrd'⟩ := hmy
        have hnp2 : ¬ p ^ 2 ∣ x ^ 2 + x + 1 := by
          obtain ⟨q, hq, -, -, hxq⟩ := h1
          obtain ⟨Rx, Ry, ex, -, hpRx, -⟩ :=
            h2a_shape hh hshape hp hp31 hj hB hxp hx3 hy hy3 hxy hpy hpx hxY0 hcop hnp hq hxq e0
          rw [ex]
          exact not_sq_dvd_three_mul hp (by omega) hpRx
        exact Or.inl ⟨⟨h1, r', hr', hrh', hr3', hwb r' hr' hrh' hr3', hrd'⟩, hnp2⟩
      · have hmy' : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 :=
          fun r hr hrh hrd => by
            by_contra hne
            exact hmy ⟨r, hr, hrh, hne, hrd⟩
        obtain ⟨q, hq, -, -, hxq⟩ := h1
        exact (close_h2a hB hxp hx3 hy hxy hxpne hp hcop (phi_y_eq hp hB hxp hy hy3 hxy hpy hmy' e0)
          hq hxq e0).elim
    · by_cases hmy : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ y ^ 2 + y + 1
      · obtain ⟨r', hr', hrh', hr3', hrd'⟩ := hmy
        exact Or.inr (Or.inl ⟨q, hq, hq1, hq2, hq3, r', hr', hrh', hr3', hwb r' hr' hrh' hr3',
          Or.inl hrd'⟩)
      · have hmy' : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 :=
          fun r hr hrh hrd => by
            by_contra hne
            exact hmy ⟨r, hr, hrh, hne, hrd⟩
        have hΦy := phi_y_eq hp hB hxp hy hy3 hxy hpy hmy' e0
        by_cases hyp : y ∣ p + 1
        · exact (close_pell_yp1 hp (by omega) hx3 (ge7_of_prime_mod3 hxp hx3) hy3 hΦy hyp
            hpx).elim
        · have hrx : r ∣ x ^ 2 + x + 1 := by
            rcases (Nat.Prime.dvd_mul hr).1 hrd with h1 | h1
            · exact h1
            · exact absurd (hmy' r hr hrh h1) hr3
          exact Or.inr (Or.inl ⟨q, hq, hq1, hq2, hq3, r, hr, hrh, hr3, hwb r hr hrh hr3,
            Or.inr ⟨hΦy, hyp, hrx⟩⟩)
    · by_cases hmy : ∃ r, r.Prime ∧ r ∣ h ∧ r ≠ 3 ∧ r ∣ y ^ 2 + y + 1
      · obtain ⟨r', hr', hrh', hr3', hrd'⟩ := hmy
        have hnp2 : ¬ p ^ 2 ∣ x ^ 2 + x + 1 := by
          obtain ⟨c, Rx, Ry, ex, -, -, -, hpRx, -⟩ :=
            h2b_shape hp hp8 hp31 hB hxp hx3 hy hy3 hxy hpy hpx hxY0 h3 (hyX h3) hcop hnp e0
          rw [ex]
          exact not_sq_dvd_three_mul hp (by omega) hpRx
        exact Or.inr (Or.inr ⟨h3, hyX h3, hnp2, r', hr', hrh', hr3', hwb r' hr' hrh' hr3',
          hrd'⟩)
      · have hmy' : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 :=
          fun r hr hrh hrd => by
            by_contra hne
            exact hmy ⟨r, hr, hrh, hne, hrd⟩
        exact (close_pell_yp1 hp (by omega) hx3 (ge7_of_prime_mod3 hxp hx3) hy3
          (phi_y_eq hp hB hxp hy hy3 hxy hpy hmy' e0) h3 hpx).elim
  have hm' : ∀ r, r.Prime → r ∣ h → r ∣ (x ^ 2 + x + 1) * (y ^ 2 + y + 1) → r = 3 :=
    fun r hr hrh hrd => by
      by_contra hne
      exact hm ⟨r, hr, hrh, hne, hrd⟩
  have hmy' : ∀ r, r.Prime → r ∣ h → r ∣ y ^ 2 + y + 1 → r = 3 := fun r hr hrh hrd =>
    hm' r hr hrh (dvd_mul_of_dvd_right hrd _)
  have hΦy := phi_y_eq hp hB hxp hy hy3 hxy hpy hmy' e0
  rcases hres with ⟨q, hq, -, -, hxq⟩ | ⟨-, ⟨q, hq, hq1, hq2, hq3⟩ | hyp1⟩
  · exact close_h2a hB hxp hx3 hy hxy hxpne hp hcop hΦy hq hxq e0
  · exact close_h2c_nomp hp hp8 hp31 hB hxp hx3 hy hy3 hxy hpy hpx hq hq1 hq2 hq3 hm' e0
  · exact close_h2b hp hB hxp hx3 hy hy3 hΦy hyp1 hm' e0

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a078615_R1_H1_R1.H2 := by
  intro h1n h2n h j hh hshape D p hp hp8 hbound B hB b K A hbd x hx U y hAU hxy hyK hy hy3
    hcop hn hcard e
  have h1 := lift1 h1n
  have h2 := lift2 h2n
  have e0 : 4 * a (h ^ 2) * p ^ 2 * (∏ q ∈ B, q) ^ 2 * (x * y) ^ 2 =
      (p + 1) * ((2 ^ (j + 2) - 1) * sigma 1 (h ^ 2)) * (∏ q ∈ B, (q ^ 2 + q + 1)) *
        (if x = 1 then 1 else x ^ 2 + x + 1) * (y ^ 2 + y + 1) := e
  -- `p = 3`
  by_cases hp3 : p = 3
  · exact closeP3 hh hshape hB hp3 hbd hx hy hy3 hxy hn e0
  have h3h : 3 ∣ h := three_dvd_h hp hp3 hB hx hy3 e0
  -- the three-adic conditions
  have hT : x ≠ 1 → j % 2 = 1 ∧ ¬ 3 ∣ p + 1 ∧ ¬ 3 ∣ sigma 1 (h ^ 2) := by
    intro hx1
    rcases hx with h0 | ⟨hxp, hx3⟩
    · exact absurd h0 hx1
    · have e1 := e0
      rw [if_neg hx1] at e1
      exact two_terminal_conditions hp hB hxp hx3 hy3 hn e1
  have hS : x = 1 → 3 ∣ K ∧ ¬ 9 ∣ K := by
    intro hx1
    have e1 := e0
    have hn1 := hn
    rw [hx1] at e1 hn1
    rw [if_pos rfl] at e1
    exact ⟨three_dvd_K hB hy3 e1, nine_ndvd_K hp hB hy3 hn1 e1⟩
  -- `y = 7`
  by_cases hy7 : y = 7
  · have hx1 : x = 1 := by
      rcases hx with h1 | ⟨hxp, hx3⟩
      · exact h1
      · have := ge7_of_prime_mod3 hxp hx3
        omega
    by_cases hpy : p ∣ y ^ 2 + y + 1
    · rw [hy7] at hpy
      rcases p_of_dvd_phi7 hp hpy with h3 | h19
      · exact hp3 h3
      · exact closeY7 hh hshape hB hx hxy hy7 h19 e0
    · exact caseI hh hshape hp hp8 hB hx hy hy3 hpy (Or.inl hx1) e0
  have hp11 : ∀ t, p ∣ t ^ 2 + t + 1 → p ≠ 11 := fun t ht h11 =>
    not_dvd_phi_of_mod_three_eq_two (by norm_num) (by norm_num) (h11 ▸ ht)
  by_cases hpy : p ∣ y ^ 2 + y + 1
  · -- `y` supplies `p`
    have hy13 : y ≠ 13 := fun h13 => hp3 (p_of_dvd_phi13 hp hp8 (h13 ▸ hpy))
    have hy19 : y ≠ 19 := fun h19 => hp3 (p_of_dvd_phi19 hp hp8 (h19 ▸ hpy))
    by_cases hx719 : x = 7 ∧ p = 19
    · exact closeX7 hh hshape hp hB hy hy3 hx719.1 hx719.2 hn e0
    by_cases hres : (∃ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 ∧ q ∣ p + 1 ∧ y ∣ q ^ 2 + q + 1) ∨
        (x ≠ 1 ∧ (p ∣ x ^ 2 + x + 1 ∨ y ∣ x ^ 2 + x + 1) ∧
          ((∃ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 ∧ q ∣ p + 1 ∧ x ∣ q ^ 2 + q + 1) ∨
            (¬ p ∣ x ^ 2 + x + 1 ∧ x ∣ p + 1)))
    · exact h1 h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hn hcard hpy
        hp3 (p_mod_three hp hp3 hpy) hy7 hx719 h3h hT hS hres e
    have hyB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
        Nat.Coprime y (q ^ 2 + q + 1) := by
      intro q hq hpq hq1
      rcases hq1 with hq1 | rfl
      · exact (Nat.Prime.coprime_iff_not_dvd hy).2 fun hd => hres (Or.inl ⟨q, hq, hpq, hq1, hd⟩)
      · exact coprime_phi11 hy hy7 hy19
    by_cases hself : (x = 1 ∨ ¬ p ∣ x ^ 2 + x + 1) ∧ (x = 1 ∨ ¬ y ∣ x ^ 2 + x + 1)
    · exact caseY2 hh hshape hp hp8 hB hx hy hy3 hpy hp3 hy7 hyB hself.1 hself.2 e0
    -- now `x` is a prime that supplies `p` or `y`
    have hx1 : x ≠ 1 := fun h0 => hself ⟨Or.inl h0, Or.inl h0⟩
    obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hx1
    have hsup : p ∣ x ^ 2 + x + 1 ∨ y ∣ x ^ 2 + x + 1 := by
      by_contra hc
      exact hself ⟨Or.inr fun hd => hc (Or.inl hd), Or.inr fun hd => hc (Or.inr hd)⟩
    have hxB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → q ∣ p + 1 →
        Nat.Coprime x (q ^ 2 + q + 1) := by
      intro q hq hpq hq1
      exact (Nat.Prime.coprime_iff_not_dvd hxp).2 fun hd =>
        hres (Or.inr ⟨hx1, hsup, Or.inl ⟨q, hq, hpq, hq1, hd⟩⟩)
    have hxP : ¬ x ∣ p + 1 := by
      intro hd
      by_cases hpx : p ∣ x ^ 2 + x + 1
      · exact not_dvd_succ_of_dvd_phi hxp
          (by have := ge7_of_prime_mod3 hxp hx3; omega) hp8 hpx hd
      · exact hres (Or.inr ⟨hx1, hsup, Or.inr ⟨hpx, hd⟩⟩)
    have hx7 : x ≠ 7 := by
      intro h7
      rcases hsup with hd | hd
      · rw [h7] at hd
        rcases p_of_dvd_phi7 hp hd with h3 | h19
        · exact hp3 h3
        · exact hx719 ⟨h7, h19⟩
      · rw [h7] at hd
        have h19 := y_of_dvd_phi7 hy hy3 hd
        rw [h19] at hpy
        exact hp3 (p_of_dvd_phi19 hp hp8 hpy)
    have hx13 : x ≠ 13 := by
      intro h13
      rcases hsup with hd | hd
      · rw [h13] at hd
        exact hp3 (p_of_dvd_phi13 hp hp8 hd)
      · rw [h13] at hd
        have h61 := y_of_dvd_phi13 hy hy3 hd
        rw [h61] at hpy
        exact hp3 (p_of_dvd_phi61 hp hp8 hpy)
    have hyP : ¬ y ∣ p + 1 :=
      not_dvd_succ_of_dvd_phi hy (by have := ge7_of_prime_mod3 hy hy3; omega) hp8 hpy
    have e1 := e0
    rw [if_neg hx1] at e1
    exact caseXY3 hh hshape hp hp8 hB hxp hx3 hy hy3 hp3 (by have := (hT hx1).1; omega) hx7 hy7
      hx13 hy13 hxP hyP hxB (fun q hq hpq hq1 => hyB q hq hpq (Or.inl hq1)) e1
  · -- `y` does not supply `p`
    by_cases hpx : x ≠ 1 ∧ p ∣ x ^ 2 + x + 1
    · obtain ⟨hxp, hx3⟩ : x.Prime ∧ x % 3 = 1 := hx.resolve_left hpx.1
      have hx7 : x ≠ 7 := by
        intro h7
        have hd := hpx.2
        rw [h7] at hd
        rcases p_of_dvd_phi7 hp hd with h3 | h19
        · exact hp3 h3
        · exact closeX7 hh hshape hp hB hy hy3 h7 h19 hn e0
      have hx19 : x ≠ 19 := fun h19 => hp3 (p_of_dvd_phi19 hp hp8 (h19 ▸ hpx.2))
      obtain ⟨hj, hp1, hσ⟩ := hT hpx.1
      by_cases hres : (∃ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 ∧ q ∣ p + 1 ∧ x ∣ q ^ 2 + q + 1) ∨
          (x ∣ y ^ 2 + y + 1 ∧
            ((∃ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 ∧ q ∣ p + 1 ∧ y ∣ q ^ 2 + q + 1) ∨ y ∣ p + 1))
      · exact h2 h j hh hshape p hp hp8 hbound B hB hbd x hx hAU hxy hyK hy hy3 hcop hn hcard
          hpx.1 hpy hpx.2 hx7 h3h (p_mod_three hp hp3 hpx.2) hj hp1 hσ hres e
      have hxB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
          Nat.Coprime x (q ^ 2 + q + 1) := by
        intro q hq hpq hq1
        rcases hq1 with hq1 | rfl
        · exact (Nat.Prime.coprime_iff_not_dvd hxp).2 fun hd =>
            hres (Or.inl ⟨q, hq, hpq, hq1, hd⟩)
        · exact coprime_phi11 hxp hx7 hx19
      have e1 := e0
      rw [if_neg hpx.1] at e1
      by_cases hxY : x ∣ y ^ 2 + y + 1
      · have hy19 : y ≠ 19 := by
          intro h19
          rw [h19] at hxY
          have h127 := t_of_dvd_phi19 hxp hx3 hxY
          omega
        have hyB : ∀ q ∈ B, ¬ p ∣ q ^ 2 + q + 1 → (q ∣ p + 1 ∨ q = 11) →
            Nat.Coprime y (q ^ 2 + q + 1) := by
          intro q hq hpq hq1
          rcases hq1 with hq1 | rfl
          · exact (Nat.Prime.coprime_iff_not_dvd hy).2 fun hd =>
              hres (Or.inr ⟨hxY, Or.inl ⟨q, hq, hpq, hq1, hd⟩⟩)
          · exact coprime_phi11 hy hy7 hy19
        have hyP : ¬ y ∣ p + 1 := fun hd => hres (Or.inr ⟨hxY, Or.inr hd⟩)
        have hy13 : y ≠ 13 := by
          intro h13
          rw [h13] at hxY
          have h61 := y_of_dvd_phi13 hxp hx3 hxY
          omega
        have hx13 : x ≠ 13 := fun h13 => hp3 (p_of_dvd_phi13 hp hp8 (h13 ▸ hpx.2))
        exact caseXY2 hh hshape hp hp8 hB hxp hx3 hy hy3 hp3 (hp11 x hpx.2) hx7 hy7 hx13 hy13
          (not_dvd_succ_of_dvd_phi hxp (by have := ge7_of_prime_mod3 hxp hx3; omega) hp8 hpx.2)
          hyP hxB hyB e1
      · exact caseX2 hh hshape hp hp8 hB hxp hx3 hy hy3 hpx.2 hpy hx7 hxB hxY e1
    · have hpx' : x = 1 ∨ ¬ p ∣ x ^ 2 + x + 1 := by
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr fun hd => hpx ⟨hx1, hd⟩
      exact caseI hh hshape hp hp8 hB hx hy hy3 hpy hpx' e0

end OMA.R_oeis_a078615_R1_H1_R1_H2_R1
