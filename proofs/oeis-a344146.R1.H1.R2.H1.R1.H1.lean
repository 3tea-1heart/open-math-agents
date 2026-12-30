import OMAReductions.R_oeis_a344146_R1_H1_R2_H1_R1

-- Step oeis-a344146.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a344146.R1.H1.R2.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (n : Nat), n ≤ 10 → 4 ≤ n → n < 2541 → 4 ≤ n → n ≤ 5000 →      ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧      Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

-- Degrees 4 to 10. The witnesses are
--   X^4 + X^3 + X^2 + X + 1,   X^5 + X^3 + X^2 + X + 1,   X^6 + X^4 + X^2 + X + 1,
--   X^7 + X^3 + X^2 + X + 1,   X^8 + X^4 + X^3 + X + 1,   X^9 + X^4 + X^2 + X + 1,
--   X^10 + X^3 + X^2 + X + 1.
-- Each row below is a certificate for Rabin's irreducibility criterion, in the format of the
-- checker of the reduction oeis-a344146.R1.H1.R2 (by its authors): for every prime q dividing n
-- a frame (k, y, u, v) with k = n / q, y the bit code of X^(2^k) reduced modulo the pentanomial f,
-- and u * (y + X) + v * f = 1 over GF(2). The checker recomputes the Frobenius powers, checks the
-- Bezout identities and checks that X^(2^n) = X modulo f.
theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H1_R1.H1 :=
  λ n h i _ _ j ↦
    OMAPentanomialCertificate.verifyChunk_sound (start := 4)
      (rows := [((3, 2, 1), [(2, 15, 12, 7)]),
                ((3, 2, 1), [(1, 4, 13, 1)]),
                ((4, 2, 1), [(2, 16, 32, 11), (3, 11, 23, 2)]),
                ((3, 2, 1), [(1, 4, 61, 1)]),
                ((4, 3, 1), [(4, 94, 81, 19)]),
                ((4, 2, 1), [(3, 256, 208, 107)]),
                ((3, 2, 1), [(2, 16, 660, 11), (5, 29, 952, 11)])])
      (by decide +kernel) n i (Nat.lt_succ_of_le h) i j
