import OMAReductions.R_mo_495145_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_495145_R2_H2_R1

open OMA.S_mo_495145

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (q : MvPolynomial ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℤ),
    ∃ B b : ℕ, ∀ H : ℕ, B ≤ H → ∀ z : Fin n → ℂ,
      (∀ i, |(z i).im| ≤ (2 : ℝ) ^ H) → (∀ i, |(z i).re| ≤ 1) →
      ∀ u v s t : Fin n → ℝ,
      q.eval₂ (Int.castRingHom ℝ) (Sum.elim (Sum.elim u v) (Sum.elim s t)) = 0 →
      (∀ i, |u i - (z i).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |v i - (Complex.exp (z i)).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |s i - (z i).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |t i - (Complex.exp (z i)).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      ∃ w : Fin n → ℂ, q.eval₂ (Int.castRingHom ℝ)
        (Sum.elim (Sum.elim (fun i => (w i).im) (fun i => (Complex.exp (w i)).im))
          (Sum.elim (fun i => (w i).re) (fun i => (Complex.exp (w i)).re))) = 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (q : MvPolynomial ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) ℤ),
    ∃ B b : ℕ, ∀ H : ℕ, B ≤ H → ∀ z : Fin n → ℂ,
      (∀ i, |(z i).im| ≤ (2 : ℝ) ^ H) → (∀ i, |(z i).re| ≤ 1) →
      ∀ u v s t : Fin n → ℝ,
      q.eval₂ (Int.castRingHom ℝ) (Sum.elim (Sum.elim u v) (Sum.elim s t)) = 0 →
      (∀ i, |u i - (z i).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |v i - (Complex.exp (z i)).im| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |s i - (z i).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      (∀ i, |t i - (Complex.exp (z i)).re| ≤ 1 / (3 : ℝ) ^ (H ^ b)) →
      ∃ w : Fin n → ℂ, q.eval₂ (Int.castRingHom ℝ)
        (Sum.elim (Sum.elim (fun i => (w i).im) (fun i => (Complex.exp (w i)).im))
          (Sum.elim (fun i => (w i).re) (fun i => (Complex.exp (w i)).re))) = 0

theorem main : H1 → H2 → OMA.R_mo_495145_R2.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_495145_R2_H2_R1
