import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H1.R1.H1
-- Credit: @survexman

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H1_R1

theorem seq_eq_of_hecke (a b c : ℕ → ℂ) (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (ham : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hbm : ∀ m n : ℕ, m.Coprime n → b (m * n) = b m * b n)
    (hp : ∀ p : ℕ, p.Prime → a p = b p)
    (har : ∀ p : ℕ, p.Prime → ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c p * a (p ^ k))
    (hbr : ∀ p : ℕ, p.Prime → ∀ k : ℕ, b (p ^ (k + 2)) = b p * b (p ^ (k + 1)) - c p * b (p ^ k)) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  have hpow : ∀ p : ℕ, p.Prime → ∀ k : ℕ, a (p ^ k) = b (p ^ k) ∧ a (p ^ (k + 1)) = b (p ^ (k + 1)) := by
    intro p hpr k
    induction k with
    | zero => exact ⟨by simp [ha1, hb1], by simpa using hp p hpr⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [har p hpr k, hbr p hpr k, ih.1, ih.2, hp p hpr]
  intro n hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hpr hk => exact (hpow p hpr k).1
  | zero => omega
  | one => rw [ha1, hb1]
  | coprime m n hm hn hmn ihm ihn =>
    rw [ham m n hmn, hbm m n hmn, ihm (by omega), ihn (by omega)]

-- Modular side (Wiles, Taylor-Wiles, BCDT): the newform of E is a normalized Hecke eigenform on
-- Gamma0(N) of weight 2. Its coefficients are 1 at n = 1, multiplicative, equal to the a_p of E at
-- primes, and obey the Hecke recursion at prime powers. The factor L(p)^2 - L(p^2) is p for good
-- reduction and 0 for bad reduction, i.e. the trivial character mod N times p.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
          (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → (UpperHalfPlane.qExpansion 1 f).coeff p = (E.LFunction p : ℂ)) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 2)) =
          (UpperHalfPlane.qExpansion 1 f).coeff p * (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) -
            ((E.LFunction p : ℂ) ^ 2 - (E.LFunction (p ^ 2) : ℂ)) *
              (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k))

-- L-function side (elementary, from the Euler product of local factors 1 / (1 - a T + q T^2)):
-- L(1) = 1, L is multiplicative, and at each prime power it obeys the same recursion.
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.LFunction 1 = 1 ∧
    (∀ m n : ℕ, m.Coprime n → E.LFunction (m * n) = E.LFunction m * E.LFunction n) ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, E.LFunction (p ^ (k + 2)) =
      E.LFunction p * E.LFunction (p ^ (k + 1)) -
        (E.LFunction p ^ 2 - E.LFunction (p ^ 2)) * E.LFunction (p ^ k))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 E _
  obtain ⟨N, hN, f, hf1, hfm, hfp, hfr⟩ := h1 E
  obtain ⟨hL1, hLm, hLr⟩ := h2 E
  refine ⟨N, hN, f, ?_⟩
  refine seq_eq_of_hecke (fun n => (UpperHalfPlane.qExpansion 1 f).coeff n)
    (fun n => (E.LFunction n : ℂ))
    (fun p => (E.LFunction p : ℂ) ^ 2 - (E.LFunction (p ^ 2) : ℂ)) hf1 ?_ hfm ?_ hfp hfr ?_
  · simp [hL1]
  · intro m n hmn
    simp only [hLm m n hmn, Int.cast_mul]
  · intro p hpr k
    simp only [hLr p hpr k]
    push_cast
    ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1_H1_R1_H1_R1
