import OMAReductions.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1

-- The open windows lie inside the first period, with 2*r < q.
-- The closed case covers every window crossing a period boundary and
-- every window whose endpoint sum reaches the modulus.
def H1 : Prop :=
  let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
  ∀ (q r b : ℕ) (S : Finset ℕ), 0 < q → 0 < r → r ∈ S → b ∈ S → 5 ≤ S.card →
    (∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ Nat.Coprime q x ∧ x*x ≡ r*r [MOD q]) →
    r+b < q →
    q*P (S.card-1) ≤ 2*(b*b-r*r)

def H2 : Prop :=
  let P := fun j : ℕ => if j % 2 = 0 then j/2 * (3*(j/2)+1) else (j/2+1) * (3*(j/2)+2)
  ∀ (q r b : ℕ) (S : Finset ℕ), 0 < q → 0 < r → r ∈ S → b ∈ S → 5 ≤ S.card →
    (∀ x ∈ S, r ≤ x ∧ x ≤ b ∧ Nat.Coprime q x ∧ x*x ≡ r*r [MOD q]) →
    b < r+q → q ≤ r+b →
    q*P (S.card-1) ≤ 2*(b*b-r*r)

theorem main : H1 → H2 → OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2.H1 := by
  intro near far
  unfold OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2.H1
  intro P₀ q r b S hq hr hrs hbs hs geom _ hshort
  by_cases h : r+b < q
  · exact near q r b S hq hr hrs hbs hs geom h
  · exact far q r b S hq hr hrs hbs hs geom hshort (Nat.le_of_not_gt h)

end OMA.R_RudinsConjecture_rudins_conjecture_strong_R1_H2_R2_H1_R1
