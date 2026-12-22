import OMAReductions.R_mo_190646_R1_H2_R1

/-!
# Telescoping Highest-Weight Lower Bound `2 * (n - 1) ≤ lam 0` for mo-190646.R1.H2.R1.H2

For any `2`-separated weight `lam : Fin n → ℕ` (`∀ i j, j.val = i.val + 1 → lam j + 2 ≤ lam i`)
with `6 ≤ n`, telescoping across indices yields `lam r + 2 * r.val ≤ lam 0` for all `r : Fin n`,
and in particular `2 * (n - 1) ≤ lam 0` and `10 ≤ lam 0`.
-/

namespace OMA.R_mo_190646_R1_H2_R1_H2_R1

open MvPolynomial

/-- Telescoping lower bound `lam r + 2 * r.val ≤ lam 0` and `10 ≤ lam 0` for `6 ≤ n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 6 ≤ n) (lam : Fin n → ℕ),
    (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    (∀ r : Fin n, lam r + 2 * r.val ≤ lam ⟨0, by omega⟩) ∧
      2 * (n - 1) ≤ lam ⟨0, by omega⟩ ∧ 10 ≤ lam ⟨0, by omega⟩

/-- Hall-Littlewood positivity at `-t` (`6 ≤ n`, non-`(n-2)`-separated) equipped with `2*(n-1) ≤ lam 0`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 6 ≤ n) (lam : Fin n → ℕ),
    (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
    2 * (n - 1) ≤ lam ⟨0, by omega⟩ →
    10 ≤ lam ⟨0, by omega⟩ →
    (∃ i j : Fin n, j.val = i.val + 1 ∧ lam i < lam j + (n - 2)) →
    ∀ P : MvPolynomial (Option (Fin n)) ℤ,
      P * OMA.S_mo_190646.vandermonde n = OMA.S_mo_190646.antisym n lam →
      ∀ m, 0 ≤ P.coeff m

theorem main : H1 → H2 → OMA.R_mo_190646_R1_H2_R1.H2 := by
  intro h1 h2 n hn lam hsep hgap P hP m
  obtain ⟨_, h2n, h10⟩ := h1 n hn lam hsep
  exact h2 n hn lam hsep h2n h10 hgap P hP m

end OMA.R_mo_190646_R1_H2_R1_H2_R1
